package lower

import (
	"os"
	"path/filepath"
	"regexp"
	"strings"
	"testing"

	"bravac/check"
)

// cellLayoutProgram has a group, a class-free variant list and a member
// union whose fields have narrow storages and mixed alignments.
const cellLayoutProgram = `use Io

type Small is 0..200
type Signed is -100..100
type Mid is 0..60000
type Wide is -40000..40000

group Ball is Equatable
    flag: Boolean
    px: Mid
    name: String
    py: Signed
    big: Count
    neg: Wide
end Ball

type Shape is (Circle(rad: Small, label: String, dd: Signed), Dot)

function make(a: Mid, b: Signed) return Ball require none ensure none is
    return Ball(flag = TRUE, px = a, name = "n", py = b, big = 5, neg = -3)
end make

function read_py(bb: Ball) return Signed require none ensure none is
    return bb.py
end read_py

function circle(a: Small) return Shape require none ensure none is
    return Circle(rad = a, label = "c", dd = -1)
end circle

function main() require none ensure none is
    Io.print_line(to_string(read_py(make(3, -4))))
end main
`

// TestCellLayoutOrderAndWidths: a cell holds its fields at their storage,
// ordered by decreasing alignment (declaration order among equals), and a
// variant's payload follows its tag the same way (value-representation
// step 4); a narrow field is extended where it is read and truncated
// where it is written.
func TestCellLayoutOrderAndWidths(t *testing.T) {
	ir := compileSource(t, cellLayoutProgram)
	if dir := os.Getenv("BRAVA_CELL_LAYOUT_DUMP"); dir != "" {
		_ = os.WriteFile(filepath.Join(dir, "cell_layout.ll"), []byte(ir), 0o644)
	}
	for _, want := range []string{
		"%Ball = type { ptr, i64, i32, i16, i1, i8 }",
		"%Shape_Circle_var = type { i8, ptr, i8, i8 }",
	} {
		if !strings.Contains(ir, want) {
			t.Errorf("missing %q", want)
		}
	}
	fns := irFunctions(ir)
	read := fns["brava_read_py"]
	if !regexp.MustCompile(`load i8, ptr %[-\w.$]+`).MatchString(read) || !strings.Contains(read, "sext i8 ") {
		t.Errorf("read_py: the Signed field is not loaded as i8 and sign-extended:\n%s", read)
	}
	mk := fns["brava_make"]
	if !strings.Contains(mk, "trunc i64 ") || !regexp.MustCompile(`store i8 `).MatchString(mk) {
		t.Errorf("make: the narrow fields are not truncated and stored as i8:\n%s", mk)
	}
}

// TestSinkOptionsRegisteredRecord: SinkOptions.priority is a SinkPriority
// (R-15-REG-2), a narrow range, so check.CellLayoutOf puts the wider budget
// first and stores priority as i16. The runtime reads the options through the
// registered record (preregister.go): two i64 words, priority then budget,
// which the lowerer builds and reads (the fixture
// R-15-REG-2/run_options_reach_runtime_in_own_fields registers distinct values
// and checks the runtime orders by the priority). The test pins both: the cell
// layout holds the same fields as the declaration, and the program's
// %SinkOptions is the registered record, never the cell.
func TestSinkOptionsRegisteredRecord(t *testing.T) {
	ti := check.UniverseSinkRecord("SinkOptions")
	if ti == nil || len(ti.Fields) != 2 || ti.Fields[0].Name != "priority" || ti.Fields[1].Name != "budget" {
		t.Fatalf("SinkOptions is not (priority, budget): %+v", ti)
	}
	lay := check.CellLayoutOf(ti, cellTarget)
	got := map[string]bool{}
	for _, c := range lay.Components {
		got[c.Name] = true
	}
	if len(lay.Components) != 2 || !got["priority"] || !got["budget"] {
		t.Errorf("SinkOptions cell components %v, want priority and budget", lay.Components)
	}
	ir := compileSource(t, `use Panic

function main() require none ensure none is
    options: SinkOptions = SinkOptions(priority = 7)
    if options.priority == 7
        assert TRUE
    end if
end main
`)
	if !strings.Contains(ir, "%SinkOptions = type { i64, i64 }") {
		t.Errorf("the program's SinkOptions is not the registered two-word record:\n%s", ir)
	}
}

// TestCellLayoutRuntimeRecords: the universe records whose layout the
// runtime builds at fixed offsets (registerBuiltinLayouts; the runtime's
// RA_* and PanicInfo words) are laid out by check.CellLayoutOf in
// declaration order at their working types, so the fixed offsets are the
// layout function's.
func TestCellLayoutRuntimeRecords(t *testing.T) {
	types := check.BuiltinTypes()
	for _, name := range []string{"PanicInfo", "PanicRecord", "PanicRecordInfo", "PanicSuppressed", "SinkResult", "SinkOptions"} {
		ti := types[name]
		if ti == nil {
			ti = check.UniverseSinkRecord(name)
		}
		if ti == nil || len(ti.Fields) == 0 {
			t.Errorf("%s: no universe type", name)
			continue
		}
		if name == "SinkOptions" {
			continue // TestSinkOptionsRegisteredRecord
		}
		lay := check.CellLayoutOf(ti, cellTarget)
		for i, c := range lay.Components {
			if c.Name != ti.Fields[i].Name {
				t.Errorf("%s: component %d is %s, declared %s", name, i, c.Name, ti.Fields[i].Name)
			}
			f := ti.Fields[i]
			if st, _ := cellStoreType(f.Type, "i64"); st != "i64" && check.IsScalarType(f.Type) {
				t.Errorf("%s.%s: stored as %s", name, f.Name, st)
			}
		}
	}
	for _, name := range []string{"IndexOutOfRange", "EmptyCollection", "RangeOverflow", "DivisionByZero", "SinkTimeout", "Deadlock"} {
		ti := check.PanicCatalogueValueForm(name)
		if ti == nil {
			continue
		}
		lay := check.CellLayoutOf(ti, cellTarget)
		for i, c := range lay.Components {
			if c.Name != ti.Fields[i].Name {
				t.Errorf("%s: component %d is %s, declared %s", name, i, c.Name, ti.Fields[i].Name)
			}
		}
	}
}

// TestCellLayoutSingleAccessPath: every address of a group's, class's or
// variant's field is computed through the cell layout (fieldGEP,
// variantGEP, their text forms, or a GEP whose index is slot(i)), so a
// new site cannot index a cell by declaration position. The tag (index 0)
// and the inline blocks after the declared fields are the exceptions.
func TestCellLayoutSingleAccessPath(t *testing.T) {
	files, err := filepath.Glob("*.go")
	if err != nil {
		t.Fatal(err)
	}
	raw := regexp.MustCompile(`getelementptr.*i32 0, i32 %d.*(gl|vl|layout|entry\.layout|nv\.vl)\.typeName`)
	for _, f := range files {
		if strings.HasSuffix(f, "_test.go") || f == "cell_layout.go" {
			continue
		}
		src, err := os.ReadFile(f)
		if err != nil {
			t.Fatal(err)
		}
		for n, line := range strings.Split(string(src), "\n") {
			if !raw.MatchString(line) {
				continue
			}
			if strings.Contains(line, "slot(") || strings.HasSuffix(strings.TrimSpace(line), ", at)") {
				continue
			}
			t.Errorf("%s:%d: a field address by declaration position: %s", f, n+1, strings.TrimSpace(line))
		}
	}
}

// TestCellLayoutStoreType: the storage a field takes in a cell.
func TestCellLayoutStoreType(t *testing.T) {
	rng := func(lo, hi int64) *check.TypeInfo {
		return &check.TypeInfo{Kind: check.TkRange, Low: lo, High: hi, BoundsExact: true, Named: true}
	}
	for _, c := range []struct {
		ti      *check.TypeInfo
		working string
		store   string
		signed  bool
	}{
		{rng(0, 200), "i64", "i8", false},
		{rng(-100, 100), "i64", "i8", true},
		{rng(0, 60000), "i64", "i16", false},
		{rng(-40000, 40000), "i64", "i32", true},
		{rng(0, 1<<40), "i64", "i64", false},
		{&check.TypeInfo{Kind: check.TkBoolean}, "i1", "i1", false},
		{&check.TypeInfo{Kind: check.TkChar}, "i64", "i32", false},
		{&check.TypeInfo{Kind: check.TkCountable}, "i64", "i64", false},
		{&check.TypeInfo{Kind: check.TkString}, "ptr", "ptr", false},
		{nil, "i64", "i64", false},
	} {
		st, sg := cellStoreType(c.ti, c.working)
		if st != c.store || sg != c.signed {
			t.Errorf("%v as %s: stored as %s signed=%v, want %s signed=%v", c.ti, c.working, st, sg, c.store, c.signed)
		}
	}
}

// genericLayoutProgram has a generic group, a generic class and Core's
// Result instantiated over arguments of different storages.
const genericLayoutProgram = `use Io

type Small is 0..200
type Signed is -100..100

group Pair(A, B) is
    first: A
    second: B
end Pair

class Box(T) is
public
    function get(b: Box(T)) return T require none ensure none is
        return b.item
    end get
    function box_of(x: T) return Box(T) require none ensure none is
        return Box(x)
    end box_of
private
    constructor Box(v: T) require none is
        item = v
    end Box
    item: T
end Box

function first_small(pr: Pair(Boolean, Small)) return Small require none ensure none is
    return pr.second
end first_small

function made() return Result(Signed, String) require none ensure none is
    return Result.Ok(value = Signed(-3))
end made

function main() require none ensure none is
    big: Pair(Count, Boolean) = Pair(first = 7, second = TRUE)
    small: Pair(Boolean, Small) = Pair(first = FALSE, second = 9)
    boxed: Box(Small) = box_of(Small(5))
    Io.print_line(f"{big.first} {first_small(small)} {get(boxed)}")
    rs: Result(Signed, String) = made()
    case rs is
        when Ok
            Io.print_line(f"{rs.value}")
        when Err
            Io.print_line(rs.error)
    end case
end main
`

// TestCellLayoutGenericInstances: each instance of a generic group or
// class, and of Core's Result, has a cell of its own laid out over its
// substituted field types (value-representation step 5): narrow storage,
// decreasing alignment; the declaration's uniform slots are never
// addressed.
func TestCellLayoutGenericInstances(t *testing.T) {
	ir := compileSource(t, genericLayoutProgram)
	if dir := os.Getenv("BRAVA_CELL_LAYOUT_DUMP"); dir != "" {
		_ = os.WriteFile(filepath.Join(dir, "generic_layout.ll"), []byte(ir), 0o644)
	}
	for _, want := range []*regexp.Regexp{
		regexp.MustCompile(`(?m)^%Pair\.\w*Count\w*_Boolean = type \{ i64, i1 \}$`),
		regexp.MustCompile(`(?m)^%Pair\.Boolean_Small = type \{ i1, i8 \}$`),
		regexp.MustCompile(`(?m)^%Box\.Small = type \{ i8 \}$`),
		regexp.MustCompile(`(?m)^%Result_Ok_var\.Signed_\w+ = type \{ i8, i8 \}$`),
		regexp.MustCompile(`(?m)^%Result_Err_var\.Signed_\w+ = type \{ i8, ptr \}$`),
	} {
		if !want.MatchString(ir) {
			t.Errorf("missing %s", want)
		}
	}
	fns := irFunctions(ir)
	read := fns["brava_first_small"]
	if !regexp.MustCompile(`getelementptr inbounds %Pair\.Boolean_Small, ptr %[-\w.$]+, i32 0, i32 1`).MatchString(read) ||
		!regexp.MustCompile(`load i8, ptr %[-\w.$]+`).MatchString(read) || !strings.Contains(read, "zext i8 ") {
		t.Errorf("first_small: the Small field is not read as an i8 of Pair(Boolean, Small):\n%s", read)
	}
	for name, body := range fns {
		if regexp.MustCompile(`getelementptr inbounds %(Pair|Box|Result_Ok_var|Result_Err_var), `).MatchString(body) {
			t.Errorf("%s addresses a field through a generic declaration's layout:\n%s", name, body)
		}
	}
	mk := fns["brava_made"]
	if !strings.Contains(mk, "trunc i64 ") || !regexp.MustCompile(`store i8 `).MatchString(mk) {
		t.Errorf("made: the Signed payload is not truncated and stored as i8:\n%s", mk)
	}
}

// TestCellLayoutOptionalAndRangeFields: an optional scalar field is held
// in its cell in its layout (plan step 7, design 2.2): NONE in a niche
// (a Boolean's 2, a range's first value past its high bound) or, for a
// type with no spare pattern, after a presence byte; a Range value field
// is its two bounds at the element's storage. The working `{i1, T}` and
// `{i64, i64}` are rebuilt on the read.
func TestCellLayoutOptionalAndRangeFields(t *testing.T) {
	ir := compileSource(t, `use Io
use Memory
type Small is 0..10
type Full is -9_223_372_036_854_775_808..9_223_372_036_854_775_807
group Opt is
    flag: @Boolean
    small: @Small
    any: @Full
    span: Range(Small)
end Opt
function small_of(o: Opt) return Small require none ensure none is
    if o.small?
        return o.small
    end if
    return 0
end small_of
function main() require none ensure none is
    opt: Opt = Opt(flag = TRUE, small = NONE, any = 3, span = 1..4)
    Io.print_line(f"{small_of(opt)}")
end main
`)
	for _, want := range []string{"{ i8, i64 }", "{ i8, i8 }"} {
		if !regexp.MustCompile(`%Opt = type \{[^\n]*` + regexp.QuoteMeta(want)).MatchString(ir) {
			t.Errorf("%%Opt holds no %s field:\n%s", want, ir)
		}
	}
	read := irFunctions(ir)["brava_small_of"]
	if !regexp.MustCompile(`icmp ne i8 %[-\w.$]+, 11`).MatchString(read) {
		t.Errorf("small_of: the optional Small is not read through its niche 11:\n%s", read)
	}
}
