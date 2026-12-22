package core

import (
	"math/big"
	"os"
	"path/filepath"
	"strconv"
	"strings"
	"testing"

	"bravac/check"
	"bravac/diag"
	"bravac/parse"
	"bravac/prove"
)

func TestGuardedFieldInvalidatedByNestedReceiver(t *testing.T) {
	receiver := &parse.MemberExpr{
		Object: &parse.IdentExpr{Name: parse.Ident{Name: "item"}},
		Member: parse.Ident{Name: "nested"},
	}
	call := &parse.CallExpr{
		Func: &parse.MemberExpr{Object: receiver, Member: parse.Ident{Name: "replace"}},
	}
	if !assignsIn("item.nested.field", call) {
		t.Fatal("a call on a nested receiver must invalidate the guarded root")
	}
	if assignsIn("other.nested.field", call) {
		t.Fatal("a call must preserve a guarded field of an unrelated root")
	}
}

// proveSrc runs the proof-mode translation and the prover over one source
// file (no standard library): the failures as "line: message".
func proveSrc(t *testing.T, src string) []string {
	t.Helper()
	f, pd := parse.Parse([]byte(src), "t.brava")
	if diag.HasErrors(pd) {
		t.Fatal(diag.Report(pd, []byte(src)))
	}
	cr := check.NewCheckResult()
	unit := parse.ProgramUnitPackage(f, "", "t")
	sc, rd := check.Resolve(unit, check.BuildUniverse(), cr)
	if diag.HasErrors(rd) {
		t.Fatal(diag.Report(rd, []byte(src)))
	}
	if cd := check.Check(unit, sc, cr); diag.HasErrors(cd) {
		t.Fatal(diag.Report(cd, []byte(src)))
	}
	prog, err := prove.Decode(TranslateForProof(unit.Synthesize(), cr, nil))
	if err != nil {
		t.Fatal(err)
	}
	var out []string
	for _, fl := range prove.ProveProgram(prog) {
		line := "?"
		if n, err := strconv.Atoi(fl.Err.At); err == nil {
			line = strconv.Itoa(1 + strings.Count(src[:n], "\n"))
		}
		out = append(out, line+": "+fl.Err.Msg)
	}
	return out
}

// TestProveLoopInvariants: `invariant` clauses (R-10-INVARIANT-2/-3) are
// checked on entry and after each iteration, and assumed at the loop head.
// The rejected programs run without a run-time check, so they live here
// until `--prove` is on by default (#427 stage e moves them to fixtures).
func TestProveLoopInvariants(t *testing.T) {
	for _, c := range []struct{ file, want string }{
		{"invariant_neg_entry.brava", "17: AssertError: invariant (value_n <= 3) on loop entry"},
		{"invariant_neg_preserved.brava", "17: AssertError: invariant (value_n <= 10) after an iteration"},
		{"../../../verification/tests/core/10_statements/R-10-INVARIANT-2/pos.brava", ""},
		{"../../../verification/tests/core/10_statements/R-10-INVARIANT-2/run_for_invariant.brava", ""},
	} {
		b, err := os.ReadFile(filepath.Join("testdata", c.file))
		if err != nil {
			t.Fatal(err)
		}
		// no standard library here: drop `use Io` and the print line
		var keep []string
		for _, l := range strings.Split(string(b), "\n") {
			if strings.HasPrefix(l, "use ") || strings.Contains(l, "Io.print_line") {
				keep = append(keep, "#")
				continue
			}
			keep = append(keep, l)
		}
		got := strings.Join(proveSrc(t, strings.Join(keep, "\n")), " | ")
		if got != c.want {
			t.Errorf("%s: got %q, want %q", c.file, got, c.want)
		}
	}
}

func TestProveLoopInvariantAfterOptionGuard(t *testing.T) {
	src := `use Memory

group Reading is
    level: Byte
end Reading

function main() return ExitCode is
    reading: @Reading = Reading(level = 7)
    if not reading?
        return 1
    end if
    while FALSE invariant reading? and reading.level == 7
        return 2
    end while
    return 0
end main
`
	if got := proveSrc(t, src); len(got) != 0 {
		t.Fatalf("guarded Option field invariant: %v", got)
	}
	invalid := strings.Replace(src, "reading.level == 7", "reading.level == 8", 1)
	if got := strings.Join(proveSrc(t, invalid), " | "); !strings.Contains(got, "AssertError: invariant") {
		t.Fatalf("incorrect invariant after Option guard: %s", got)
	}
}

func TestProveReadOnlyLoanKeepsOldListCount(t *testing.T) {
	src := `use Collections

group Reading is
    levels: List(Byte)
end Reading

function inspect(mutable reading: Reading) return Byte
    require count(reading.levels) == 1
    ensure count(reading'old.levels) == 1
is
    replacement: List(Byte) = List(9, 8)
    if count(replacement) == 2
        return 7
    end if
    return 7
end inspect

function main() return ExitCode is
    return 0
end main
`
	for _, fixture := range []struct{ name, source, oldField, replacement string }{
		{"direct", src, "reading'old.levels", "Reading(levels = replacement)"},
		{"nested", strings.NewReplacer(
			"function inspect(mutable reading: Reading)", "group Sample is\n    inside: Reading\nend Sample\n\nfunction inspect(mutable reading: Sample)",
			"reading.levels", "reading.inside.levels", "reading'old.levels", "reading'old.inside.levels",
		).Replace(src), "reading'old.inside.levels", "Sample(inside = Reading(levels = replacement))"},
	} {
		t.Run(fixture.name, func(t *testing.T) {
			if got := proveSrc(t, fixture.source); len(got) != 0 {
				t.Fatalf("read-only loan count: %v", got)
			}
			changed := strings.Replace(fixture.source, "        return 7", "        reading = "+fixture.replacement+"\n        return 7", 1)
			if got := proveSrc(t, changed); len(got) != 0 {
				t.Fatalf("entry length after a write through the loan: %v", got)
			}
			wrong := strings.Replace(changed, "count("+fixture.oldField+") == 1", "count("+fixture.oldField+") == 2", 1)
			if got := strings.Join(proveSrc(t, wrong), " | "); !strings.Contains(got, "AssertError: ensure") {
				t.Fatalf("an entry invariant was proven from the new value: %s", got)
			}
		})
	}
}

// TestProveExplicitLogicPanic: R-15-CAT-6 — a logic panic is never raised in
// an accepted program, so an explicit `panic` of a logic catalogue group is an
// obligation: accepted only where the prover shows it unreachable.
func TestProveExplicitLogicPanic(t *testing.T) {
	const head = "use Panic\n\ntype Small is 0..10\n\n"
	for _, c := range []struct{ body, want string }{
		{`function func_f(n: Small) return Small require none ensure none is
    if n >= 10
        panic Panic.RangeOverflow(value = "11", target_type = "Small")
    end if
    return n + 1
end func_f
`, "7: RangeOverflow: explicit panic of a logic catalogue group is reachable (R-15-CAT-6)"},
		{`function func_f(n: Small) return Small require n < 5 ensure none is
    if n >= 10
        panic Panic.RangeOverflow(value = "11", target_type = "Small")
    end if
    return n + 1
end func_f
`, ""},
		{`function func_f(n: Small) return Small require none ensure none is
    if n >= 10
        panic "user payload"
    end if
    return n + 1
end func_f
`, ""},
	} {
		got := strings.Join(proveSrc(t, head+c.body), " | ")
		if got != c.want {
			t.Errorf("got %q, want %q\n%s", got, c.want, c.body)
		}
	}
}

// TestProveTypeAttrFacts (#775): a condition over `T'last` / `T'first` of a
// range type (constants, R-02-ATTR) yields facts like one over the literal.
func TestProveTypeAttrFacts(t *testing.T) {
	const src = `type Small is 0..10

function func_f(n: Small) return Small require n < Small'last ensure none is
    return n + 1
end func_f

function func_g(n: Small) return Small require none ensure none is
    if n >= Small'last
        return Small'first
    end if
    return n + 1
end func_g
`
	if got := strings.Join(proveSrc(t, src), " | "); got != "" {
		t.Errorf("got %q, want none", got)
	}
}

// TestProveWideGuardBothBranches (finding #825): a guard over a wide
// range's 'last or over a literal power narrows the then-branch as well as
// the fall-through (Bits add_with_carry); a guard that does not hold for the
// branch's arithmetic still leaves an obligation.
func TestProveWideGuardBothBranches(t *testing.T) {
	const src = `type Word is 0..2 ** 64 - 1
type WordSum is 0..2 ** 65 - 1

function func_f(a: Word, b: Word) return Word require none ensure none is
    total: WordSum = a + b
    if total > Word'last
        high: Word = total - 2 ** 64
        return high
    end if
    low: Word = total
    return low
end func_f

function func_g(a: Word, b: Word) return Word require none ensure none is
    total: WordSum = a + b
    if total >= 2 ** 64
        high: Word = total - 2 ** 64
        return high
    end if
    low: Word = total
    return low
end func_g

function func_h(a: Word, b: Word) return Word require none ensure none is
    total: WordSum = a + b
    if total >= 2 ** 63
        high: Word = total - 2 ** 63
        return high
    end if
    return 0
end func_h
`
	got := proveSrc(t, src)
	if len(got) != 1 || !strings.HasPrefix(got[0], "27: ") {
		t.Errorf("got %q, want one failure at line 27 (h)", got)
	}
}

// TestProveInvariantEntryFacts (#774): an invariant on loop entry is proven
// from the facts in scope (`k = a` gives `a <= k`), not from intervals alone.
func TestProveInvariantEntryFacts(t *testing.T) {
	for _, c := range []struct{ inv, want string }{
		{"a <= value_k", ""},
		{"a < value_k", "3: AssertError: invariant (a < value_k) on loop entry"},
	} {
		src := `function func_f(a: Num) return Num require none ensure none is
    value_k: Num = a
    while value_k < 10
        invariant ` + c.inv + `
        exit
    end while
    return value_k
end func_f
type Num is -(2 ** 63) .. 2 ** 63 - 1
`
		if got := strings.Join(proveSrc(t, src), " | "); got != c.want {
			t.Errorf("%s: got %q, want %q", c.inv, got, c.want)
		}
	}
}

// TestProveScalarClassFields: a class whose fields are scalars is the record
// of its fields in proof mode (fields are immutable after construction,
// R-07-IMMUT-1), so a `require` over a field bounds the body's use of it
// and a constructor's value is its fields'.
func TestProveScalarClassFields(t *testing.T) {
	src := func(req string) string {
		return `type Count1k is 0..1000

class Span
public
    function plus(a: Span, b: Span) return Span
        require ` + req + ` ensure none is
        return Span(Count1k(a.count_field + b.count_field))
    end plus
private
    constructor Span(value: Count1k)
        require none
    is
        count_field = value
    end Span

    count_field: Count1k
end Span

function main() require none ensure none is
end main
`
	}
	if got := strings.Join(proveSrc(t, src("a.count_field + b.count_field <= 1000")), " | "); got != "" {
		t.Errorf("accept: got %q", got)
	}
	got := strings.Join(proveSrc(t, src("none")), " | ")
	// the conversion is the binding to the constructor's parameter (f(T(e)), core argExpr)
	if !strings.Contains(got, "RangeOverflow at argument value of new_Span") {
		t.Errorf("reject: got %q", got)
	}
}

// TestProvePredicateContracts: a contract or a condition through a Boolean
// predicate function is read as the predicate's condition with the argument
// variables for its parameters (finding #803; Proof.lean `expandC`, proven
// sound in PredSound.lean, R-11-REQUIRE-1, R-02-CONV-2). A predicate
// may call another predicate (finding #1340), and a call with a computed
// argument is not read through one.
func TestProvePredicateContracts(t *testing.T) {
	const head = "type Small is 0..10\n\n" +
		"function below(n: Small) return Boolean require none ensure none is\n    return n < 10\nend below\n\n" +
		"function below2(n: Small) return Boolean require none ensure none is\n    return below(n)\nend below2\n\n"
	for _, c := range []struct{ body, want string }{
		{`function inc(n: Small) return Small require below(n) ensure none is
    return n + 1
end inc
`, ""},
		{`function inc(n: Small) return Small require below2(n) ensure none is
    return n + 1
end inc
`, ""},
		{`function inc(n: Small) return Small require below(n) ensure none is
    return n + 1
end inc

function use_inc(m: Small) return Small require m <= 5 ensure none is
    return inc(m)
end use_inc
`, ""},
		{`function inc(n: Small) return Small require below(n) ensure none is
    return n + 1
end inc

function use_inc(m: Small) return Small require none ensure none is
    return inc(m)
end use_inc
`, "16: AssertError: require below(n) of inc at this call"},
		{`function pick(m: Small) return Small require none ensure none is
    if below(m)
        return m + 1
    end if
    return 0
end pick
`, ""},
		{`function pick(m: Small) return Small require none ensure none is
    if below(m - 0)
        return m + 1
    end if
    return 0
end pick
`, "13: RangeOverflow at return: computed 1..11 against 0..10"},
	} {
		got := strings.Join(proveSrc(t, head+c.body), " | ")
		if got != c.want {
			t.Errorf("got %q, want %q\n%s", got, c.want, c.body)
		}
	}
}

// TestReprBits (#816): `T'bits` of an instance's type, as R-02-ATTR-13 and
// the lowerer state it; a range bound the checker did not fold has none.
func TestReprBits(t *testing.T) {
	wideNegative := new(big.Int).Neg(new(big.Int).Lsh(big.NewInt(1), 100))
	cases := []struct {
		ti   *check.TypeInfo
		want int64
		ok   bool
	}{
		{&check.TypeInfo{Kind: check.TkByte}, 8, true},
		{&check.TypeInfo{Kind: check.TkRange, Low: 0, High: 1, BoundsExact: true}, 1, true},
		{&check.TypeInfo{Kind: check.TkRange, Low: 0, High: 4294967295, BoundsExact: true}, 32, true},
		{&check.TypeInfo{Kind: check.TkRange, Low: -128, High: 127, BoundsExact: true}, 8, true},
		{&check.TypeInfo{Kind: check.TkRange, Low: -129, High: 127, BoundsExact: true}, 9, true},
		{&check.TypeInfo{Kind: check.TkIntegral, HwBits: 128, HwSigned: true, WideLow: wideNegative, WideHigh: wideNegative}, 101, true},
		{&check.TypeInfo{Kind: check.TkIntegral, HwBits: 64}, 64, true},
		{&check.TypeInfo{Kind: check.TkRange}, 0, false},
		{&check.TypeInfo{Kind: check.TkIntegral}, 0, false},
	}
	for i, c := range cases {
		if got, ok := reprBits(c.ti); got != c.want || ok != c.ok {
			t.Errorf("case %d: reprBits = %d, %v; want %d, %v", i, got, ok, c.want, c.ok)
		}
	}
	f, pd := parse.Parse([]byte(`function shift_up(a: T: Discrete, n: Integral) return T
    require n >= 0 and n < T'bits ensure none is
    return a
end shift_up
`), "t.brava")
	if diag.HasErrors(pd) {
		t.Fatal(diag.Report(pd, nil))
	}
	for _, d := range f.Decls {
		if fd, ok := d.(*parse.FunctionDecl); ok {
			if got := bitsParams(fd); len(got) != 1 || got[0] != "T" {
				t.Errorf("bitsParams = %v, want [T]", got)
			}
			if got := constrainedName(fd.Params[0].Typ); got != "T" {
				t.Errorf("constrainedName = %q, want T", got)
			}
		}
	}
}

// TestProveReversePositions (#818): over `xs'range` the loop variable is a
// Position(xs) whatever the step (R-10-LOOP-5), so with `step -1` too a read
// xs[x] needs no proof (R-02-POS-5); another step keeps the opaque loop.
func TestProveReversePositions(t *testing.T) {
	const head = "type Small is 0..100\n\n"
	for _, c := range []struct{ body, want string }{
		{`function last_big(xs: List(Small)) return Small require none ensure none is
    for x in xs'range step -1
        if xs[x] > 10
            return xs[x]
        end if
    end for
    return 0
end last_big
`, ""},
		{`function sum_back(xs: List(Small)) return Small require count(xs) <= 1 ensure none is
    value_s: Small = 0
    for x in 1..count(xs) step -1
        value_s = xs[x]
    end for
    return value_s
end sum_back
`, ""},
	} {
		got := strings.Join(proveSrc(t, head+c.body), " | ")
		if got != c.want {
			t.Errorf("got %q, want %q\n%s", got, c.want, c.body)
		}
	}
}

// TestProveGenericConversion (findings #830, #831): `N(x)` converts to the
// type parameter N, a binding to N (R-02-CONV-2), and `field(e)` calls the
// function-valued parameter: neither is a call of the enclosing function,
// whose own require used to be reported as unmapped. Every instance
// range-checks a binding to N, so the binding needs a value already of N:
// `N(0)` is out of an instance like 5..10 and stays unproven (#831). A generic
// is proven per instance (R-00-VERIFY-6): main creates the instance N = Score.
func TestProveGenericConversion(t *testing.T) {
	const src = `type Small is 0..10
type Score is 5..10

function score_of(x: Small) return Score require none ensure none is
    return 5
end score_of

function mean(xs: List(Small), field: function(Small) return N: Numeric) return N require count(xs) >= 1 ensure none is
    total: N = N(0)
    for x in xs
        total = total + field(x)
    end for
    return total / N(count(xs)) * N'unit
end mean

function main() require none ensure none is
    items: List(Small) = List(Small(1))
    value_m: Score = mean(items, score_of)
    _ = value_m
end main
`
	if got := strings.Join(proveSrc(t, src), " | "); !strings.Contains(got, "18: RangeOverflow at conversion to Score") {
		t.Errorf("got %q, want the conversion N(0) unproven at the creating call", got)
	}
	const ok = `function first(a: N, b: N) return N: Numeric require none ensure none is
    value_r: N = a
    value_r = b
    return value_r
end first

type Small is 0..10

function main() require none ensure none is
    value_f: Small = first(Small(1), Small(2))
    _ = value_f
end main
`
	if got := strings.Join(proveSrc(t, ok), " | "); got != "" {
		t.Errorf("got %q, want none", got)
	}
}

// TestProveGenericListClassFields: a generic class whose fields are Lists and
// type parameters is the record of its fields too (finding #814 (c)(1)), so
// `b.items` is a field path and `count(b.items)` its length atom.
func TestProveGenericListClassFields(t *testing.T) {
	src := func(req string) string {
		return `class Bag(T: Comparable)
public
    function bag_of(xs: List(T)) return Bag(T)
        require none ensure none is
        return Bag(xs)
    end bag_of
    function first(b: Bag(T)) return T
        require ` + req + ` ensure none is
        return b.items[1]
    end first
private
    constructor Bag(xs: List(T))
        require none
    is
        items = xs
    end Bag

    items: List(T)
end Bag

type Small is 0..10

function main() require none ensure none is
    items: List(Small) = List(Small(1))
    bag: Bag(Small) = bag_of(items)
    value_f: Small = first(bag)
    _ = value_f
end main
`
	}
	if got := strings.Join(proveSrc(t, src("count(b.items) > 0")), " | "); !strings.Contains(got, "require") || strings.Contains(got, "IndexOutOfRange") {
		t.Errorf("accept: got %q", got)
	}
	if got := strings.Join(proveSrc(t, src("none")), " | "); !strings.Contains(got, "IndexOutOfRange") {
		t.Errorf("reject: got %q", got)
	}
}

// TestProveRequireFieldPathLength: a callee's require over the length of a
// field path of a parameter renames to the caller's argument (finding #814
// (c)(2), Lean renAtom with Ty.atPath, ExprT7.conf_path: binding a record
// keeps each field's length).
func TestProveRequireFieldPathLength(t *testing.T) {
	src := func(guard string) string {
		return `type Small is 0..100

group Bag is
    items: List(Small)
end Bag

function first(b: Bag) return Small require count(b.items) > 0 ensure none is
    return b.items[1]
end first

function pick(c: Bag) return Small require none ensure none is
    if ` + guard + `
        return first(c)
    end if
    return 0
end pick

function main() require none ensure none is
end main
`
	}
	if got := strings.Join(proveSrc(t, src("count(c.items) > 0")), " | "); got != "" {
		t.Errorf("accept: got %q", got)
	}
	if got := strings.Join(proveSrc(t, src("count(c.items) >= 0")), " | "); !strings.Contains(got, "require") {
		t.Errorf("reject: got %q", got)
	}
}

// TestProveEqEnsureGenericClass: an `==` ensure over a generic class's field
// path (finding #814 (c)(3)): `size` proves `size'result == count(b.items)`
// at `return count(b.items)` (Lean retFacts, eqSplit), and `first` reads the
// length of `b.items` from `require size(b) > 0` (condF `.eq` at the call
// atom). Not when `size` returns 0.
func TestProveEqEnsureGenericClass(t *testing.T) {
	src := func(ret string) string {
		return `class Bag(T: Comparable)
public
    function bag_of(xs: List(T)) return Bag(T)
        require none ensure none is
        return Bag(xs)
    end bag_of
    function size(b: Bag(T)) return Integral
        require none ensure size'result == count(b.items) is
        return ` + ret + `
    end size
    function first(b: Bag(T)) return T
        require size(b) > 0 ensure none is
        return b.items[1]
    end first
private
    constructor Bag(xs: List(T))
        require none
    is
        items = xs
    end Bag

    items: List(T)
end Bag

type Small is 0..10

function main() require none ensure none is
    items: List(Small) = List(Small(1))
    bag: Bag(Small) = bag_of(items)
    value_f: Small = first(bag)
    _ = value_f
end main
`
	}
	// main's call cannot prove first's require (nothing bounds bag's items):
	// that obligation is main's; the instances' bodies prove
	if got := strings.Join(proveSrc(t, src("count(b.items)")), " | "); got != "30: AssertError: require not (size'Small(b) <= 0) of first'Small at this call" {
		t.Errorf("accept: got %q", got)
	}
	if got := strings.Join(proveSrc(t, src("0")), " | "); !strings.Contains(got, "ensure") {
		t.Errorf("reject: got %q", got)
	}
}

func TestRunListRangeSnapshotInvariants(t *testing.T) {
	tests := []struct {
		name       string
		loopRange  string
		body       string
		check      string
		invariants int
	}{
		{"stable", "values'range", "assert values[i] <= Small(9)", "assert count(values) == 2", 2},
		{"growing", "values'range", "values = append(values, Small(9))", "assert count(values) == 4", 0},
		{"count", "1..count(values)", "assert values[i] <= Small(9)", "assert count(values) == 2", 2},
		{"growing count", "1..count(values)", "values = append(values, Small(9))", "assert count(values) == 4", 1},
	}
	for _, tt := range tests {
		t.Run(tt.name, func(t *testing.T) {
			src := `type Small is 0..9
function main() require none ensure none is
    mutable values: List(Small) = List(Small(1), Small(2))
    for i in ` + tt.loopRange + `
        ` + tt.body + `
    end for
    ` + tt.check + `
end main
`
			assertRangeSnapshotInvariants(t, src, tt.invariants)
		})
	}
}

func TestRunCountedRangeWithUserCount(t *testing.T) {
	assertRangeSnapshotInvariants(t, `type Small is 0..9
function count(values: List(Small)) return Small require none ensure none is
    _ = values
    return 1
end count

function main() require none ensure none is
    values: List(Small) = List(Small(1), Small(2))
    mutable seen: Small = 0
    for i in 1..count(values)
        _ = i
        seen = seen + 1
    end for
    assert seen == 1
end main
`, 1)
}

func assertRangeSnapshotInvariants(t *testing.T, src string, want int) {
	t.Helper()
	out, ds := translateSrc(t, src)
	if diag.HasErrors(ds) {
		t.Fatal(diag.Report(ds, []byte(src)))
	}
	p, err := prove.DecodeJSON([]byte(out))
	if err != nil {
		t.Fatal(err)
	}
	for _, fn := range p.Fns {
		if fn.Name != p.Main {
			continue
		}
		for _, stmt := range fn.Body {
			if stmt.K != prove.SCond {
				continue
			}
			for _, step := range stmt.Then {
				if step.K == prove.SWhile {
					if len(step.Invs) != want {
						t.Fatalf("got %d snapshot invariants, want %d", len(step.Invs), want)
					}
					runLean(t, out, "returned none")
					return
				}
			}
		}
	}
	t.Fatal("range loop did not translate to a snapshot loop")
}

func TestRunRangeConverterKeepsValue(t *testing.T) {
	const src = `type Small is 0..10
function narrow(n: Integral) return Small
    require n >= 1 and n <= 10
    ensure narrow'result >= 1
is
    return Small(n)
end narrow

function main() require none ensure none is
    _ = narrow(1)
end main
`
	translate := func(t *testing.T, input string) *prove.Program {
		t.Helper()
		out, ds := translateSrc(t, input)
		if diag.HasErrors(ds) {
			t.Fatal(diag.Report(ds, []byte(input)))
		}
		p, err := prove.DecodeJSON([]byte(out))
		if err != nil {
			t.Fatal(err)
		}
		return p
	}
	if failures := prove.ProveProgram(translate(t, src)); len(failures) != 0 {
		t.Fatalf("valid narrowing: %v", failures)
	}
	outside := strings.Replace(src, "n >= 1 and n <= 10", "n >= -1 and n <= 10", 1)
	failures := prove.ProveProgram(translate(t, outside))
	if len(failures) != 1 || !strings.Contains(failures[0].String(), "conv'Small") {
		t.Fatalf("want the conversion bound to remain a proof obligation, got %v", failures)
	}
}
