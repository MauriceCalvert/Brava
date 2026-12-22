package core

import (
	"encoding/json"
	"math/big"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"testing"

	"bravac/check"
	"bravac/diag"
	"bravac/parse"
)

// translateSrc parses, checks and translates one program unit.
func translateSrc(t *testing.T, src string) (string, []diag.Diagnostic) {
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
	term, ds := Translate(unit.Synthesize(), cr)
	if term == nil {
		return "", ds
	}
	out, err := Encode(term)
	if err != nil {
		t.Fatal(err)
	}
	return string(out), ds
}

func TestTranslateSample(t *testing.T) {
	src, err := os.ReadFile(filepath.Join("testdata", "sample.brava"))
	if err != nil {
		t.Fatal(err)
	}
	out, ds := translateSrc(t, string(src))
	if diag.HasErrors(ds) {
		t.Fatal(diag.Report(ds, src))
	}
	if d := os.Getenv("CORE_DUMP"); d != "" {
		os.WriteFile(d, []byte(out), 0o644)
	}
	for _, want := range []string{`"main": "main"`, `"loanCall"`, `"while"`, `"lit"`} {
		if !strings.Contains(out, want) {
			t.Errorf("missing %s in\n%s", want, out)
		}
	}
}

// TestTranslateUnsupported: a construct outside the fragment is reported,
// never dropped, and no program is produced.
func TestTranslateUnsupported(t *testing.T) {
	// A Range of an enumeration subset is outside the supported fragment.
	out, ds := translateSrc(t, "type Day is Comparable (Mon, Tue, Wed)\ntype Weekend is Tue..Wed\nfunction main() is\n    span: Range(Weekend) = Weekend'range\nend main\n")
	if out != "" || !diag.HasErrors(ds) || ds[0].Code != CodeUnsupported {
		t.Fatalf("want %s and no output, got %q %v", CodeUnsupported, out, ds)
	}
}

// TestTranslateRunIntToFloat: `T(n)` of a bounded integer to a float type is exact within the
// format's significand (R-02-CONV-3); the Lean run reads the converted values.
func TestTranslateRunIntToFloat(t *testing.T) {
	out, ds := translateSrc(t, "type Pixel is digits 4 -8192.0..8192.0\ntype Small is -100..100\nfunction conv(n: Small) return Pixel is\n    return Pixel(n)\nend conv\nfunction main() is\n    assert conv(3) > 2.5 and conv(3) < 3.5\n    assert conv(-7) > -7.5 and conv(-7) < -6.5\n    assert conv(0) > -0.5 and conv(0) < 0.5\n    assert conv(100) > 99.5 and conv(100) < 100.5\nend main\n")
	if diag.HasErrors(ds) {
		t.Fatal(diag.Report(ds, nil))
	}
	runLean(t, out, "returned none")
}

// TestTranslateDeadCode: an unsupported construct in a function main never
// calls does not block the export.
func TestTranslateDeadCode(t *testing.T) {
	_, ds := translateSrc(t, "function unused() is\n    value_s: String = f\"hi {1}\"\n    assert value_s == \"hi 1\"\nend unused\nfunction main() is\n    assert TRUE\nend main\n")
	if diag.HasErrors(ds) {
		t.Fatal(diag.Report(ds, nil))
	}
}

// A computed zero stride raises StepZero before iterating even an empty range.
func TestTranslateOrdinalStepThatCanBeZero(t *testing.T) {
	out, ds := translateSrc(t, `type Day is (Monday, Tuesday, Wednesday)
type PossibleStep is -2..2
function visit(stride: PossibleStep) require none ensure none is
    for d in Wednesday..Monday step stride
        _ = d
    end for
end visit
function main() require none ensure none is
    visit(0)
end main
`)
	if diag.HasErrors(ds) {
		t.Fatal(diag.Report(ds, nil))
	}
	if !strings.Contains(out, `"g": "stepZero"`) {
		t.Fatal("missing StepZero guard")
	}
	runLean(t, out, "panicked Core.Panic.runtime (Core.Catalogue.stepZero)")
}

// TestTranslateFor: the range-for shape, with an exit test before the increment,
// so the variable never leaves lo..hi, written `hi - k < i` so the proof
// layer can narrow i (and prove the increment in range).
func TestTranslateFor(t *testing.T) {
	out, ds := translateSrc(t, `type Small is 0..100
function main() return Small is
    value_s: Small = 0
    for i in 1..10 step 3
        value_s = value_s + i
    end for
    return value_s
end main
`)
	if diag.HasErrors(ds) {
		t.Fatal(diag.Report(ds, nil))
	}
	compact := strings.Join(strings.Fields(out), "")
	for _, want := range []string{
		`{"cond":{"c":{"prim":{"args":[{"prim":{"args":[{"val":{"v":{"int":{"n":10}}}},{"val":{"v":{"int":{"n":3}}}}],"op":"sub"}},{"var":{"x":"i"}}],"op":"lt"}},"elseBranch":[],"thenBranch":["exit"]}}`,
		`{"assign":{"e":{"prim":{"args":[{"var":{"x":"i"}},{"val":{"v":{"int":{"n":3}}}}],"op":"add"}},"x":"i"}}`,
		`"ty":{"range":{"except":[],"hi":10,"lo":1,"name":"","sup":[]}}`,
	} {
		if !strings.Contains(compact, want) {
			t.Errorf("missing %s in\n%s", want, out)
		}
	}
}

// TestTranslateNextInFor checks that next skips the rest of the body
// and still advances a stepped range, including on its last iteration.
func TestTranslateNextInFor(t *testing.T) {
	out, ds := translateSrc(t, `type Small is 0..100
function main() return Small is
    total: Small = 0
    for i in 1..7 step 2
        next when i == 3 or i == 7
        total = total + i
    end for
    return total
end main
`)
	if diag.HasErrors(ds) {
		t.Fatal(diag.Report(ds, nil))
	}
	compact := strings.Join(strings.Fields(out), "")
	advance := `{"assign":{"e":{"prim":{"args":[{"var":{"x":"i"}},{"val":{"v":{"int":{"n":2}}}}],"op":"add"}},"x":"i"}},"next"`
	if !strings.Contains(compact, advance) {
		t.Fatalf("the next path must advance before branching:\n%s", out)
	}
	runLean(t, out, "returned some (Core.Val.int 6)")
}

// TestTranslateRunsInLean decodes and runs the sample in the Lean reference
// interpreter when FEATHERWEIGHT_EXE names lean/featherweight's binary
// (the Lean project is not part of CI).
func TestTranslateRunsInLean(t *testing.T) {
	exe := os.Getenv("FEATHERWEIGHT_EXE")
	if exe == "" {
		t.Skip("FEATHERWEIGHT_EXE not set") // law: BL-4 opt-in: the Lean interpreter is not part of CI
	}
	src, _ := os.ReadFile(filepath.Join("testdata", "sample.brava"))
	out, ds := translateSrc(t, string(src))
	if diag.HasErrors(ds) {
		t.Fatal(diag.Report(ds, src))
	}
	p := filepath.Join(t.TempDir(), "sample.json")
	os.WriteFile(p, []byte(out), 0o644)
	res, err := exec.Command(exe, "run", p).CombinedOutput()
	if err != nil {
		t.Fatalf("%v\n%s", err, res)
	}
	for _, want := range []string{"check: accepted", "returned some (Core.Val.int 1)"} {
		if !strings.Contains(string(res), want) {
			t.Errorf("missing %q in\n%s", want, res)
		}
	}
}

// TestTranslateSay: `say(x)` is x; a quiet `say` statement disappears; one
// whose argument may panic keeps the evaluation as a hidden binding.
func TestTranslateSay(t *testing.T) {
	out, ds := translateSrc(t, `type Small is 0..100
function main() return Small is
    xs: List(Small) = List(1, 2)
    value_x: Small = say(3)
    say(f"x={value_x}")
    say(xs[2])
    return say(value_x)
end main
`)
	if diag.HasErrors(ds) {
		t.Fatal(diag.Report(ds, nil))
	}
	compact := strings.Join(strings.Fields(out), "")
	if strings.Contains(compact, `"say"`) || strings.Contains(compact, `x=`) {
		t.Errorf("say not erased:\n%s", out)
	}
	for _, want := range []string{
		`{"decl":{"e":{"val":{"v":{"int":{"n":3}}}},"ty":{"range":{"except":[],"hi":100,"lo":0,"name":"Small","sup":[]}},"x":"value_x"}}`,
		`"x":"say__1"`,
		`{"ret":{"e":{"var":{"x":"value_x"}}}}`,
	} {
		if !strings.Contains(compact, want) {
			t.Errorf("missing %s in\n%s", want, out)
		}
	}
}

// TestTranslateCleanNames: the core names the translation makes up are ones
// T5's premise allows (Deloan.lean, `NameOK`: no `#`, no `'`, not `result`):
// overloads get `__k`, a user's `result` becomes `result_` (finding #475).
func TestTranslateCleanNames(t *testing.T) {
	out, ds := translateSrc(t, `type Small is 0..100
function pick(x: Small) return Small is
    return x
end pick
function pick(x: Boolean) return Small is
    return 1
end pick
function main() return Small is
    result: Small = pick(1)
    result = pick(TRUE)
    return result
end main
`)
	if diag.HasErrors(ds) {
		t.Fatal(diag.Report(ds, nil))
	}
	compact := strings.Join(strings.Fields(out), "")
	for _, want := range []string{`"name":"pick__2"`, `"x":"result_"`} {
		if !strings.Contains(compact, want) {
			t.Errorf("missing %s in\n%s", want, out)
		}
	}
	for _, bad := range []string{`#`, `"x":"result"`} {
		if strings.Contains(compact, bad) {
			t.Errorf("%s in\n%s", bad, out)
		}
	}
}

// wantUnsupported: no program, and an E_CORE_UNSUPPORTED whose message
// contains want.
func wantUnsupported(t *testing.T, src, want string) {
	t.Helper()
	out, ds := translateSrc(t, src)
	if out != "" {
		t.Fatalf("want no program, got\n%s", out)
	}
	for _, d := range ds {
		if d.Code == CodeUnsupported && strings.Contains(d.Message, want) {
			return
		}
	}
	t.Fatalf("want %s mentioning %q, got %v", CodeUnsupported, want, ds)
}

// runLean runs a translated program in the Lean reference interpreter when
// FEATHERWEIGHT_EXE is set and checks the outcome line.
func runLean(t *testing.T, out, want string) {
	t.Helper()
	exe := os.Getenv("FEATHERWEIGHT_EXE")
	if exe == "" {
		return
	}
	p := filepath.Join(t.TempDir(), "p.json")
	os.WriteFile(p, []byte(out), 0o644)
	res, _ := exec.Command(exe, "run", p).CombinedOutput()
	if !strings.Contains(string(res), want) {
		t.Errorf("want %q from featherweight run, got\n%s", want, res)
	}
}

// TestTranslateDiscard: `_ = e` is no assignment to `_` (R-01-DISCARD-2):
// e's evaluation is kept as a hidden binding; a simple e is dropped, but
// still translated, so a package constant (whose read runs its initialiser)
// is rejected rather than silently dropped.
func TestTranslateDiscard(t *testing.T) {
	out, ds := translateSrc(t, `type Small is 0..100
function pick(xs: List(Small)) return Small require count(xs) >= 2 ensure none is
    return xs[2]
end pick
function main() is
    xs: List(Small) = List(1, 2)
    _ = pick(xs)
    _ = xs
end main
`)
	if diag.HasErrors(ds) {
		t.Fatal(diag.Report(ds, nil))
	}
	compact := strings.Join(strings.Fields(out), "")
	if strings.Contains(compact, `"x":"_"`) {
		t.Errorf("assignment to _ survived:\n%s", out)
	}
	if want := `{"decl":{"e":{"call":{"args":[{"var":{"x":"xs"}}],"fn":"pick"}},"ty":{"range":{"except":[],"hi":100,"lo":0,"name":"Small","sup":[]}},"x":"discard__1"}}`; !strings.Contains(compact, want) {
		t.Errorf("missing %s in\n%s", want, out)
	}
	if strings.Contains(compact, "discard__2") {
		t.Errorf("the simple discard `_ = xs` should be dropped:\n%s", out)
	}
	runLean(t, out, "returned")

}

// TestTranslateInlinedConstant: a read of a constant of the unit is its
// initialiser, evaluated at the read (R-12-CONST-1): `LIMIT + 1` is `5 + 1`.
func TestTranslateInlinedConstant(t *testing.T) {
	out, ds := translateSrc(t, `type Small is 0..100
LIMIT: Small = 5
function main() return Small is
    value_x: Small = LIMIT + 1
    return value_x
end main
`)
	if diag.HasErrors(ds) {
		t.Fatal(diag.Report(ds, nil))
	}
	if strings.Contains(out, `"x":"LIMIT"`) {
		t.Errorf("the constant should be inlined, not bound:\n%s", out)
	}
	runLean(t, out, "returned")
}

// TestTranslateFString: an f-string of Strings is their concatenation; one
// interpolating another type stays unsupported (the core has no text primitive).
func TestTranslateFString(t *testing.T) {
	out, ds := translateSrc(t, `function main() return String is
    name: String = "Brava"
    return f"hello {name}!"
end main
`)
	if diag.HasErrors(ds) {
		t.Fatal(diag.Report(ds, nil))
	}
	if !strings.Contains(strings.Join(strings.Fields(out), ""), `"concat"`) {
		t.Errorf("an f-string should be a concat:\n%s", out)
	}
	runLean(t, out, "returned")
	out, ds = translateSrc(t, `type Small is 0..100
function main() return String is
    value_n: Small = 3
    return f"n = {value_n}"
end main
`)
	if diag.HasErrors(ds) {
		t.Fatal(diag.Report(ds, nil))
	}
	runLean(t, out, "returned")
}

// TestTranslateDerivedOrder: `<` `<=` `>` `>=` on a group with a derived
// `Comparable(...)` call the generated `lt'G` / `le'G` (R-04-CONTRACT-6,
// finding #477), lexicographic over the listed fields in the listed order; a
// nested derived group is compared by its own generated function. The core
// record lays the listed fields out first, so a Set or Map keyed by the group
// is ordered by the core's own record order; a key whose `Comparable` list
// leaves a field out is rejected. Derived `==` is the core's structural `eq`
// (R-04-CONTRACT-5: each member compared for equality).
func TestTranslateDerivedOrder(t *testing.T) {
	const pair = `group Pair is Equatable, Comparable(second, first)
    first: Byte
    second: Byte
end Pair
`
	out, ds := translateSrc(t, pair+`function main() is
    value_a: Pair = Pair(first = 1, second = 2)
    value_b: Pair = Pair(first = 2, second = 1)
    value_c: Pair = Pair(first = 3, second = 1)
    assert value_b < value_a and value_b <= value_a and value_a > value_b and value_a >= value_b and value_b < value_c and not (value_c < value_b)
    assert value_b <= value_b and value_b >= value_b and not (value_b < value_b) and not (value_b > value_b)
end main
`)
	if diag.HasErrors(ds) {
		t.Fatal(diag.Report(ds, nil))
	}
	compact := strings.Join(strings.Fields(out), "")
	for _, want := range []string{
		`"fn":"lt'Pair"`, `"fn":"le'Pair"`, `"name":"lt'Pair"`, `"name":"le'Pair"`,
		// the record lays out `second` (the first compared field) first
		`{"record":{"fields":[["second",{"range":{"except":[],"hi":255,"lo":0,"name":"Byte","sup":[]}}],["first",`,
		// `a > b` is `not (a <= b)`: the operands keep their order
		`{"prim":{"args":[{"call":{"args":[{"var":{"x":"value_a"}},{"var":{"x":"value_b"}}],"fn":"le'Pair"}}],"op":"not"}}`,
	} {
		if !strings.Contains(compact, want) {
			t.Errorf("missing %s in\n%s", want, out)
		}
	}
	runLean(t, out, "check: accepted")
	runLean(t, out, "returned")

	// a nested derived group, and a Set keyed by a group
	out, ds = translateSrc(t, pair+`group Seg is Equatable, Comparable(tail, head)
    head: Pair
    tail: Pair
end Seg
function main() is
    value_p: Pair = Pair(first = 1, second = 2)
    value_q: Pair = Pair(first = 2, second = 1)
    value_x: Seg = Seg(head = value_p, tail = value_q)
    value_y: Seg = Seg(head = value_q, tail = value_p)
    assert value_x < value_y and not (value_y <= value_x)
    value_s: Set(Pair) = Set(value_p, value_q, value_p)
    assert count(value_s) == 2 and contains(value_s, value_q) and contains(value_s, value_p)
    value_s = Set(value_q)
    assert count(value_s) == 1 and contains(value_s, value_q)
    value_l: List(Pair) = List(value_q, value_p)
    assert first(value_l) < last(value_l)
end main
`)
	if diag.HasErrors(ds) {
		t.Fatal(diag.Report(ds, nil))
	}
	compact = strings.Join(strings.Fields(out), "")
	for _, want := range []string{`"name":"lt'Seg"`, `"fn":"lt'Pair"`, `"set":{"elem":{"record"`,
		// an assigned literal chain is built in a hidden binding
		`"x":"lit__`} {
		if !strings.Contains(compact, want) {
			t.Errorf("missing %s in\n%s", want, out)
		}
	}
	// the `Set(p, q, p)` insert chain is seeded by the declaration (seededDecl)
	runLean(t, out, "check: accepted")
	runLean(t, out, "returned")

	// first/last of a Set read it as the List of its elements in ascending order
	out, ds = translateSrc(t, pair+`function main() is
    value_s: Set(Pair) = Set(Pair(first = 1, second = 2))
    assert first(value_s) <= last(value_s)
end main
`)
	if diag.HasErrors(ds) {
		t.Fatal(diag.Report(ds, nil))
	}
	runLean(t, out, "returned")

	// a failing assert on the derived order panics
	out, ds = translateSrc(t, pair+`function main() is
    value_a: Pair = Pair(first = 1, second = 2)
    value_b: Pair = Pair(first = 2, second = 1)
    assert value_a < value_b
end main
`)
	if diag.HasErrors(ds) {
		t.Fatal(diag.Report(ds, nil))
	}
	runLean(t, out, "assertError")

	wantUnsupported(t, `group Part is Equatable(key), Comparable(key)
    key: Byte
    tag: Byte
end Part
function main() is
    value_s: Set(Part) = Set(Part(key = 1, tag = 2))
    assert count(value_s) == 1
end main
`, "a Set or Map keyed by Part")

	out, ds = translateSrc(t, pair+`function main() is
    value_a: Pair = Pair(first = 1, second = 2)
    value_b: Pair = Pair(first = 1, second = 2)
    assert value_a == value_b and "a" < "b"
end main
`)
	if diag.HasErrors(ds) {
		t.Fatal(diag.Report(ds, nil))
	}
	if !strings.Contains(out, `"eq"`) {
		t.Errorf("want structural eq on records in\n%s", out)
	}
	runLean(t, out, "returned")
}

// TestTranslateTemplate: `G(from tmpl, f = e)` copies every unnamed field from
// tmpl (R-04-TEMPLATE-1); a template that is not a variable is rejected (the
// core has no `let` to evaluate it once).
func TestTranslateTemplate(t *testing.T) {
	const pair = `group Pair is Equatable
    first: Byte
    second: Byte
end Pair
`
	out, ds := translateSrc(t, pair+`function main() is
    value_a: Pair = Pair(first = 1, second = 2)
    value_b: Pair = Pair(from value_a, second = 9)
    assert value_b.first == 1 and value_b.second == 9 and value_a <> value_b
end main
`)
	if diag.HasErrors(ds) {
		t.Fatal(diag.Report(ds, nil))
	}
	compact := strings.Join(strings.Fields(out), "")
	want := `{"record":{"fields":[["first",{"field":{"e":{"var":{"x":"value_a"}},"name":"first"}}],["second",{"val":{"v":{"int":{"n":9}}}}]],"name":"Pair"}}`
	if !strings.Contains(compact, want) {
		t.Errorf("missing %s in\n%s", want, out)
	}
	runLean(t, out, "returned")

	wantUnsupported(t, pair+`function make() return Pair is
    return Pair(first = 1, second = 2)
end make
function main() is
    value_b: Pair = Pair(from make(), second = 9)
    assert value_b.first == 1
end main
`, "a constructor template that is not a variable")
}

// TestTranslateGenericGroup: a generic group's instance has no core name of
// its own that its constructor would share, so both are rejected.
func TestTranslateGenericGroup(t *testing.T) {
	out, ds := translateSrc(t, `type Quantity is 0..1000
group Bounded(T) is Equatable
    low: T
    high: T
end Bounded
function main() is
    limits: Bounded(Quantity) = Bounded(low = 1, high = 100)
    assert limits.low == 1
end main
`)
	if diag.HasErrors(ds) {
		t.Fatal(diag.Report(ds, nil))
	}
	runLean(t, out, "returned")
}

// TestTranslateForProves: the range-for's exit test lets the proof layer
// bound the increment, so a loop over a literal range proves (going up and
// going down) with no trip-count rule.
func TestTranslateForProves(t *testing.T) {
	for _, step := range []string{"", " step 2", " step -1"} {
		out, ds := translateSrc(t, "function main() is\n    for i in 1..9"+step+"\n        assert i > 0\n    end for\nend main\n")
		if diag.HasErrors(ds) {
			t.Fatal(diag.Report(ds, nil))
		}
		runLean(t, out, "proof: proven")
		runLean(t, out, "returned")
	}
}

// TestTranslateFloats (finding #1391): `digits` and `delta` types, their
// literals, `+ - * /`, negation, comparison and the named roundings translate
// in the run mode, with no opaque node, and run in the Lean interpreter.
func TestTranslateFloats(t *testing.T) {
	out, ds := translateSrc(t, `type Pixel is digits 4 -8192.0..8192.0
type Money is delta 0.01 0.0..1000.0
type Rate is delta 0.001 0.0..10.0

function main() is
    value_p: Pixel = 1.0
    value_q: Pixel = -value_p * 2.5 / 4.0 + 0.5
    value_m: Money = 10.00
    value_r: Rate = 1.500
    value_s: Money = value_m + 5.00
    value_d: Money = value_s - Money(2.00)
    assert value_p < 2.0 and value_q <= 0.0
    assert value_s == 15.00 and value_d == 13.00 and value_r > 1.0
end main
`)
	if diag.HasErrors(ds) {
		t.Fatal(diag.Report(ds, nil))
	}
	if strings.Contains(out, `"opaque"`) {
		t.Errorf("an opaque node in a run-mode term:\n%s", out)
	}
	runLean(t, out, "returned")
}

// TestTranslateRunUnions: a union of existing types, a literal bound to it, and a case over
// it are run-mode terms (finding #1393).
func TestTranslateRunUnions(t *testing.T) {
	out, ds := translateSrc(t, `type Tally is 0..1_000
type Voltage is delta 0.001 0.0..5.0
type Measure is Tally | Voltage

function describe(m: Measure) return Tally require none ensure none is
    case m is
        when Tally
            return m
        when Voltage
            return 0
    end case
end describe

function main() is
    value_a: Measure = 5
    value_b: Measure = Voltage(2.5)
    value_t: Tally = describe(value_a)
    value_u: Tally = describe(value_b)
    assert value_t == 5 and value_u == 0
end main
`)
	if diag.HasErrors(ds) {
		t.Fatal(diag.Report(ds, nil))
	}
	if strings.Contains(out, `"opaque"`) {
		t.Errorf("an opaque node in a run-mode term:\n%s", out)
	}
	runLean(t, out, "returned")
}

// TestTranslateRunFunctionValues: a function used as a value is a closure of a generated
// wrapper, and a call through it is `callValue` (finding #1393).
func TestTranslateRunFunctionValues(t *testing.T) {
	out, ds := translateSrc(t, `type Small is 0..1_000
function inc(x: Small) return Small require x < 1_000 ensure none is
    return x + 1
end inc
function apply(f: function(Small) return Small, x: Small) return Small require x < 999 ensure none is
    return f(x)
end apply
function main() is
    value_r: Small = apply(inc, 5)
    assert value_r == 6
end main
`)
	if diag.HasErrors(ds) {
		t.Fatal(diag.Report(ds, nil))
	}
	if !strings.Contains(out, "callValue") || !strings.Contains(out, "closure") {
		t.Errorf("no closure or callValue in\n%s", out)
	}
	runLean(t, out, "returned")
}

// TestTranslateForEach: `for` over a List is a hidden iterator advanced by
// a loaned `next` (R-10-LOOP-4, findings #448, #482), nested loops each with
// their own; `exit` and `next` in the body keep their meaning. The outer loop
// is counted by a hidden counter (finding #483), its `NONE` arm unreachable;
// the inner one has a `next`, which would skip the counter, so it is not. The
// program is accepted and clean (T5's premise), and runs to the expected sum.
// (Sets and Maps iterate the same way, in ascending order, R-07-COLL-4; their
// iteration is exercised in Featherweight/Examples.lean.)
func TestTranslateForEach(t *testing.T) {
	out, ds := translateSrc(t, `type Small is 0..1000
function main() return Small is
    xs: List(Small) = List(3, 1, 2)
    ys: List(Small) = List(30, 10, 20)
    value_s: Small = 0
    for x in xs
        for y in ys
            next when y == 10
            value_s = value_s + y
        end for
        exit when x == 1
        value_s = value_s + x
    end for
    return value_s
end main
`)
	if diag.HasErrors(ds) {
		t.Fatal(diag.Report(ds, nil))
	}
	compact := strings.Join(strings.Fields(out), "")
	for _, want := range []string{
		`{"decl":{"e":{"var":{"x":"xs"}},"ty":{"list":{"elem":{"range":{"except":[],"hi":1000,"lo":0,"name":"Small","sup":[]}}}},"x":"src__1"}}`,
		`{"decl":{"e":{"prim":{"args":[{"var":{"x":"src__1"}}],"op":"iterOf"}},"ty":{"iter":{"elem":{"range":{"except":[],"hi":1000,"lo":0,"name":"Small","sup":[]}}}},"x":"it__1"}}`,
		`{"decl":{"e":{"val":{"v":{"int":{"n":1}}}},"ty":"integral","x":"k__1"}}`,
		// the panic's message is a string literal, the list of its code points ("for" is 102, 111, 114)
		`{"case":{"arms":[["none",[{"panic":{"e":{"val":{"v":{"list":{"elems":[{"int":{"n":102}},{"int":{"n":111}},{"int":{"n":114}},`,
		`"record":"'ended"}}]],[{"some":{"binder":"elem__1"}},[{"decl":{"e":{"var":{"x":"elem__1"}},"ty":{"range":{"except":[],"hi":1000,"lo":0,"name":"Small","sup":[]}},"x":"x"}}`,
		`{"cond":{"c":{"prim":{"args":[{"prim":{"args":[{"prim":{"args":[{"var":{"x":"src__1"}}],"op":"count"}},{"val":{"v":{"int":{"n":1}}}}],"op":"sub"}},{"var":{"x":"k__1"}}],"op":"lt"}},"elseBranch":[],"thenBranch":["exit"]}}`,
		`{"decl":{"e":{"prim":{"args":[{"var":{"x":"ys"}}],"op":"iterOf"}},"ty":{"iter":{"elem":{"range":{"except":[],"hi":1000,"lo":0,"name":"Small","sup":[]}}}},"x":"it__2"}}`,
		`{"decl":{"e":{"val":{"v":"none"}},"ty":{"opt":{"elem":{"range":{"except":[],"hi":1000,"lo":0,"name":"Small","sup":[]}}}},"x":"item__2"}}`,
		`{"loanCall":{"args":[{"loan":{"x":"it__1"}},{"loan":{"x":"item__1"}}],"fn":"next'1"}}`,
		`"name":"next'2"`,
		`{"assign":{"e":{"prim":{"args":[{"var":{"x":"it"}}],"op":"iterNext"}},"x":"item"}}`,
		`{"assign":{"e":{"prim":{"args":[{"var":{"x":"it"}}],"op":"iterAdvance"}},"x":"it"}}`,
		`{"case":{"arms":[["none",["exit"]],[{"some":{"binder":"elem__2"}},[{"decl":{"e":{"var":{"x":"elem__2"}},"ty":{"range":{"except":[],"hi":1000,"lo":0,"name":"Small","sup":[]}},"x":"y"}}`,
	} {
		if !strings.Contains(compact, want) {
			t.Errorf("missing %s in\n%s", want, out)
		}
	}
	runLean(t, out, "check: accepted")
	runLean(t, out, "clean: yes")
	// x = 3: 30 + 20 + 3; x = 1: 30 + 20, then exit
	runLean(t, out, "returned some (Core.Val.int 103)")
}

// TestTranslateForEachTripCount: the trip count of a counted `for` over a
// parameter is its `require`'s (R-10-INVARIANT-1, finding #483): with `require
// count(xs) <= 100` and `>= 3`, a tally of the elements is proven to end in
// 3..100 (the least count needs the `NONE` arm never to exit); without the
// lower bound it may be 0, without the upper one MAX_LENGTH. The return's
// conversion to AtLeast is the call of the generated conv'AtLeast, whose
// range is its `require`: the obligation is tally's, at that call.
func TestTranslateForEachTripCount(t *testing.T) {
	prog := func(require string) string {
		return `type Small is 0..100
type AtLeast is 3..100
function tally(xs: List(String)) return AtLeast
` + require + `is
    count_total: Small = 0
    for x in xs
        count_total = count_total + 1
    end for
    return count_total + 0  # an Integral intermediate: Small does not bind to AtLeast (R-02-COUNT-8)
end tally
function main() return AtLeast is
    return tally(List("a", "b", "c"))
end main
`
	}
	for _, c := range []struct{ require, want string }{
		{"    require count(xs) >= 3\n    require count(xs) <= 100\n", "proof: proven"},
		{"    require count(xs) <= 100\n", `proof: not proven: tally: E_UNPROVEN: AssertError: require Core.Expr.prim (Core.Prim.le) [Core.Expr.val (Core.Val.int 3), Core.Expr.var "x"] of conv'AtLeast at this call`},
		{"    require count(xs) >= 3\n", "proof: not proven: tally: E_UNPROVEN: RangeOverflow at assignment to count_total"},
	} {
		out, ds := translateSrc(t, prog(c.require))
		if diag.HasErrors(ds) {
			t.Fatal(diag.Report(ds, nil))
		}
		if strings.Contains(out, "src__") {
			t.Fatalf("a parameter is iterated directly, its `require` naming it:\n%s", out)
		}
		runLean(t, out, "check: accepted")
		runLean(t, out, "clean: yes")
		runLean(t, out, c.want)
		runLean(t, out, "returned some (Core.Val.int 3)")
	}
}

// TestTranslateForEachLiteralTripCount: over a local the trip count is
// MAX_LENGTH (R-10-INVARIANT-1 takes it from a `require` only, R-00-VERIFY-7),
// though the analysis knows the literal's length: the tally is not proven to
// stay in Small, and runs to 3.
func TestTranslateForEachLiteralTripCount(t *testing.T) {
	out, ds := translateSrc(t, `type Small is 0..100
function main() return Small is
    ys: List(String) = List("a", "b", "c")
    value_n: Small = 0
    for y in ys
        value_n = value_n + 1
    end for
    return value_n
end main
`)
	if diag.HasErrors(ds) {
		t.Fatal(diag.Report(ds, nil))
	}
	if !strings.Contains(out, "src__") {
		t.Fatalf("a local is iterated through a copy:\n%s", out)
	}
	runLean(t, out, "check: accepted")
	// the Lean prover reads the literal's three elements as the trip count, so 0 + 3 stays in
	// Small (the earlier expectation, "not proven", predates that reading and was never run
	// without FEATHERWEIGHT_EXE, which skips every runLean check)
	runLean(t, out, "proof: proven (T7 applies)")
	runLean(t, out, "returned some (Core.Val.int 3)")
}

// TestTranslateGlyphSubset: a glyph subset of CodePoint (R-02-SUBSET-1) is a
// range with its holes excluded (R-02-EXCEPT-1), widening to CodePoint.
func TestTranslateGlyphSubset(t *testing.T) {
	out, ds := translateSrc(t, `type Digit is "0".."9" except "5"
function main() is
    ds: List(Digit) = List()
    for d in ds
        assert TRUE
    end for
end main
`)
	if diag.HasErrors(ds) {
		t.Fatal(diag.Report(ds, nil))
	}
	want := `"range":{"except":[[53,53]],"hi":57,"lo":48,"name":"Digit","sup":["CodePoint"]}`
	if !strings.Contains(strings.Join(strings.Fields(out), ""), want) {
		t.Fatalf("missing %s in\n%s", want, out)
	}
}

// TestTranslateStringForEach: a String is a List(CodePoint) (R-03-STRING-1), so
// `for c in s` iterates its code points; "héllo" has five (R-03-STRING, R-17-LIST-10).
// The loop is counted by `count(s)` like a list's.
func TestTranslateStringForEach(t *testing.T) {
	out, ds := translateSrc(t, `type Small is 0..100
function count_code_points(s: String) return Small
    require count(s) <= 100
is
    value_n: Small = 0
    for c in s
        value_n = value_n + keep(c)
    end for
    return value_n
end count_code_points

function keep(c: CodePoint) return Small is
    return 1
end keep

function main() return Small is
    return count_code_points("héllo")
end main
`)
	if diag.HasErrors(ds) {
		t.Fatal(diag.Report(ds, nil))
	}
	compact := strings.Join(strings.Fields(out), "")
	for _, want := range []string{`"op":"iterOf"`, `"name":"CodePoint"`, `"hi":1114111`} {
		if !strings.Contains(compact, want) {
			t.Errorf("missing %s in\n%s", want, out)
		}
	}
	runLean(t, out, "check: accepted")
	runLean(t, out, "clean: yes")
	runLean(t, out, "returned some (Core.Val.int 5)")
}

// TestTranslateMapForEach: a Map literal with distinct literal keys, `for k, v
// in m` in ascending key order by its entries (R-07-COLL-4, R-17-MAP-9), and
// the persistent `append` (finding #448).
func TestTranslateMapForEach(t *testing.T) {
	out, ds := translateSrc(t, `type Small is 0..1000
function main() return Small is
    value_m: Map(Small, Small) = Map(2 = 20, 1 = 10)
    value_s: Small = 0
    for k, v in value_m
        assert v == k * 10
        value_s = value_s * 10 + k
    end for
    xs: List(Small) = List()
    xs = append(xs, 5)
    for x in xs
        value_s = value_s + x
    end for
    return value_s
end main
`)
	if diag.HasErrors(ds) {
		t.Fatal(diag.Report(ds, nil))
	}
	compact := strings.Join(strings.Fields(out), "")
	for _, want := range []string{`"name":"KeyValue"`, `"x":"entry__1"`, `"op":"append"`} {
		if !strings.Contains(compact, want) {
			t.Errorf("missing %s in\n%s", want, out)
		}
	}
	runLean(t, out, "clean: yes")
	runLean(t, out, "returned some (Core.Val.int 17)")
}

// TestTranslateOptional: a T value stored, returned or passed as @T is the
// core primitive `some` (R-08-PROMOTE-1, #691); a `?` guard is a case on
// the optional whose `some` binder is the narrowed read (R-08-CHECK-1,
// R-08-CHECK-4).
func TestTranslateOptional(t *testing.T) {
	out, ds := translateSrc(t, `use Memory

type Small is 0..100

function or_zero(r: @Small) return Small require none ensure none is
    if not r?
        return 0
    end if
    return r + 1
end or_zero

function wrap(v: Small) return @Small require none ensure none is
    return v
end wrap

function main() return Small require none ensure none is
    value_k: Small = 40
    value_a: @Small = value_k
    value_s: Small = 0
    if value_a? and value_a > 30
        value_s = value_a
    end if
    return value_s + or_zero(wrap(2)) + or_zero(5)
end main
`)
	if diag.HasErrors(ds) {
		t.Fatal(diag.Report(ds, nil))
	}
	compact := strings.Join(strings.Fields(out), "")
	for _, want := range []string{
		`{"decl":{"e":{"var":{"x":"value_k"}},"ty":{"range":{"except":[],"hi":100,"lo":0,"name":"Small","sup":[]}},"x":"some__`,
		`"op":"some"`,
		`{"val":{"v":{"some":{"v":{"int":{"n":5}}}}}}`,
		`{"case":{"arms":[["none",[{"ret":`,
		`{"some":{"binder":"value_a__some_`,
	} {
		if !strings.Contains(compact, want) {
			t.Errorf("missing %s in\n%s", want, out)
		}
	}
	runLean(t, out, "check: accepted")
	runLean(t, out, "clean: yes")
	// 40 + (2 + 1) + (5 + 1)
	runLean(t, out, "returned some (Core.Val.int 49)")
}

// TestTranslateBindingConversion: `x: T = T(e)` is the binding `decl x T e`
// (R-02-CONV-2); a conversion anywhere else stays outside the core.
func TestTranslateBindingConversion(t *testing.T) {
	out, ds := translateSrc(t, `type Small is 0..100
type Big is 0..1000
function main() return Small is
    value_b: Big = 7
    value_x: Small = Small(value_b)
    return value_x
end main
`)
	if diag.HasErrors(ds) {
		t.Fatal(diag.Report(ds, nil))
	}
	compact := strings.Join(strings.Fields(out), "")
	if want := `{"decl":{"e":{"call":{"args":[{"var":{"x":"value_b"}}],"fn":"conv'Small"}},"ty":{"range":{"except":[],"hi":100,"lo":0,"name":"Small","sup":[]}},"x":"value_x"}}`; !strings.Contains(compact, want) {
		t.Errorf("missing %s in\n%s", want, out)
	}
	_, ds = translateSrc(t, `type Small is 0..100
type Big is 0..1000
function main() return Small is
    value_b: Big = 7
    return Small(value_b)
end main
`)
	// outside a declaration of its own type it is a call of the generated
	// `conv'Small`, whose result check is the conversion's range check
	if diag.HasErrors(ds) {
		t.Fatal(diag.Report(ds, nil))
	}
}

// TestTranslateDoubledQuote: a doubled quote in a string literal is one
// quote of the value (R-03-LITERAL-3).
func TestTranslateDoubledQuote(t *testing.T) {
	out, ds := translateSrc(t, "function main() is\n    value_s: String = \"a\"\"b\"\n    assert value_s == \"a\"\"b\"\nend main\n")
	if diag.HasErrors(ds) {
		t.Fatal(diag.Report(ds, nil))
	}
	// the literal is the list of its code points: a (97), a quote (34), b (98)
	compact := strings.Join(strings.Fields(out), "")
	if !strings.Contains(compact, `{"int":{"n":97}},{"int":{"n":34}},{"int":{"n":98}}`) || strings.Contains(compact, `{"n":34}},{"int":{"n":34}}`) {
		t.Fatalf("want the value a\"b as its code points, got %s", out)
	}
}

// TestTranslateTry: `try … when panic(e)` is the core's `try`; a `case e`
// handler gives one arm per `when` (R-15-TRY-1..4).
func TestTranslateTry(t *testing.T) {
	// The body raises Oops, so `when Oops` names a member (R-10-CASE-5).
	out, ds := translateSrc(t, "type Small is 0..100\ngroup Oops is Formattable\n    field_n: Small\nend Oops\nfunction raise_it(n: Small) is\n    if n > 50\n        panic Oops(field_n = n)\n    end if\nend raise_it\nfunction main() is\n    try\n        raise_it(1)\n    when panic(e)\n        case e is\n            when Oops\n                assert TRUE\n            when others\n                assert TRUE\n        end case\n    end try\nend main\n")
	if diag.HasErrors(ds) {
		t.Fatal(diag.Report(ds, nil))
	}
	if !strings.Contains(out, `"try"`) || !strings.Contains(out, `"payload"`) || !strings.Contains(out, `"others"`) {
		t.Fatalf("want a core try with a payload and an others arm, got %s", out)
	}
}

// TestTranslateReleasableClass (#520 stage 3, finding #807): a Releasable
// class is a record with a hidden handle from its acquire gateway, its
// declared `release` the record's release function; `with` over a
// construction, a call, a constructor taking a Releasable argument
// (inlined) and a List of owners translate to the core's `with`, `move`
// and `release`.
func TestTranslateReleasableClass(t *testing.T) {
	src := `type Small is 0..100
class Res is Releasable
public
    function make(n: Small) return Res require none ensure none is
        return Res(n)
    end make
    function release(r: Res) require none ensure none is
        assert r.field_n <= 100
    end release
private
    constructor Res(v: Small)
        require none
    is
        field_n = v
    end Res
    field_n: Small
end Res
class Two is Releasable
public
    constructor Two(a: Res, b: Res)
        require none
    is
        left = a
        right = b
    end Two
    function release(t: Two) require none ensure none is
        release(t.right)
        release(t.left)
    end release
private
    left: Res
    right: Res
end Two
function main() require none ensure none is
    with x: Res = make(1)
        with two: Two = Two(x, make(2))
            with rs: List(Res) = List(make(3))
                assert TRUE
            end with
        end with
    end with
end main
`
	out, ds := translateSrc(t, src)
	if diag.HasErrors(ds) {
		t.Fatal(diag.Report(ds, []byte(src)))
	}
	for _, want := range []string{`"Res'acquire"`, `"Two'acquire"`, `"releases": "Two"`, `"rel__h"`, `"move"`, `"release"`} {
		if !strings.Contains(out, want) {
			t.Errorf("missing %s in %s", want, out)
		}
	}
	runLean(t, out, "returned none")
	// `with mutable` over a Releasable value is the core's `with` owner
	out, ds = translateSrc(t, strings.Replace(src, "with rs: List(Res)", "with mutable rs: List(Res)", 1))
	if diag.HasErrors(ds) {
		t.Fatal(diag.Report(ds, nil))
	}
	runLean(t, out, "returned none")
	// a `with mutable` owner lent to a `mutable` parameter of its exact type (#811)
	lend := strings.Replace(src, "function main() require none ensure none is",
		"function touch(mutable r: Res) require none ensure none is\n    assert TRUE\nend touch\nfunction main() require none ensure none is", 1)
	lend = strings.Replace(lend, "    with x: Res = make(1)\n", "    with mutable y: Res = make(4)\n        touch(mutable y)\n    end with\n    with x: Res = make(1)\n", 1)
	out, ds = translateSrc(t, lend)
	if diag.HasErrors(ds) {
		t.Fatal(diag.Report(ds, []byte(lend)))
	}
	if !strings.Contains(out, `"loanCall"`) {
		t.Errorf("missing the loan in %s", out)
	}
	runLean(t, out, "returned none")
}

// TestTranslateRunResult: the prelude's `Result(T, E)` with its `Ok` / `Err` variants, a
// `case` over it and the payload read of an arm are run-mode terms (finding #1393).
func TestTranslateRunResult(t *testing.T) {
	out, ds := translateSrc(t, `type Small is 0..1_000
function safe(x: Small) return Result(Small, String) require none ensure none is
    if x > 500
        return Err("big")
    end if
    return Ok(x)
end safe

function main() is
    value_r: Result(Small, String) = safe(7)
    case value_r is
        when Ok
            assert value_r.value == 7
        when Err
            panic "no"
    end case
end main
`)
	if diag.HasErrors(ds) {
		t.Fatal(diag.Report(ds, nil))
	}
	runLean(t, out, "returned")
}

func TestTranslateReturnOwningResult(t *testing.T) {
	out, ds := translateSrc(t, `class Handle is Releasable
public
    function release(h: Handle) require none ensure none is
    end release
end Handle
function make_handle(ok_value: Boolean, direct: Boolean) return Result(Handle, Boolean) is
    if not ok_value
        return Err(error = FALSE)
    end if
    if direct
        return Ok(Handle())
    end if
    with resource: Handle = Handle()
        return Result.Ok(value = resource)
    end with
end make_handle
function main() return Result(Handle, Boolean) is
    return make_handle(TRUE, FALSE)
end main
`)
	if diag.HasErrors(ds) {
		t.Fatal(diag.Report(ds, nil))
	}
	compact := strings.Join(strings.Fields(out), "")
	for _, want := range []string{`"inject":{"payload":{"record":{"fields":[["value",{"var":{"x":"resource"}}]]`,
		`"tag":"Ok"`, `"tag":"Err"`, `"move":{"dst":"ret__`, `"call":{"args":[{"val":{"v":{"bool":{"b":true}}}},{"val":{"v":{"bool":{"b":false}}}}],"fn":"make_handle"}`} {
		if !strings.Contains(compact, want) {
			t.Errorf("missing %s in\n%s", want, out)
		}
	}

	// Use Core's ordinary owner scopes as a caller. The source-level
	// success and failure arms still need a consuming match.
	var program map[string]T
	if err := json.Unmarshal([]byte(out), &program); err != nil {
		t.Fatal(err)
	}
	functions := program["fns"].([]T)
	forward := functions[0].(map[string]T)
	if forward["name"] != "main" {
		t.Fatalf("want the translated entry function first, got %v", forward["name"])
	}
	forward["name"] = "forward_result"
	result := forward["result"]
	program["fns"] = append(functions, fn("main", nil, nil, nil, nil, []T{
		sWith("success", result, eCall("forward_result", nil), nil),
		sWith("acquired", result, eCall("make_handle", []T{eVal(valBool(true)), eVal(valBool(true))}), nil),
		sWith("failure", result, eCall("make_handle", []T{eVal(valBool(false)), eVal(valBool(false))}), nil),
	}))
	encoded, err := Encode(program)
	if err != nil {
		t.Fatal(err)
	}
	for _, want := range []string{"check: accepted", "proof: proven", "returned none"} {
		runLean(t, string(encoded), want)
	}
}

func TestTranslateReturnOwningOptionalNone(t *testing.T) {
	out, ds := translateSrc(t, `use Memory

type Number is 0..10
class Handle is Releasable
public
    function release(h: Handle) require none ensure none is
    end release
end Handle

function absent() return @Handle require none ensure none is
    return NONE
end absent

function forward() return @Handle require none ensure none is
    return absent()
end forward

function main() return Number require none ensure none is
    with resource: Handle = forward()
        return 1
    when NONE
        return 7
    end with
end main
`)
	if diag.HasErrors(ds) {
		t.Fatal(diag.Report(ds, nil))
	}
	compact := strings.Join(strings.Fields(out), "")
	for _, want := range []string{
		`"move":{"dst":"ret__`, `"fn":"absent"`, `"withMatch"`,
	} {
		if !strings.Contains(compact, want) {
			t.Errorf("missing %s in\n%s", want, out)
		}
	}
	for _, want := range []string{"check: accepted", "proof: proven", "returned some (Core.Val.int 7)"} {
		runLean(t, out, want)
	}
}

func TestTranslateFallibleOwnerBranches(t *testing.T) {
	out, ds := translateSrc(t, `type Number is 0..10
type Total is 0..20
class Handle is Releasable
public
    function release(h: Handle) require none ensure none is
    end release
end Handle
function make_handle(present: Boolean) return Result(Handle, Boolean) is
    if present
        return Ok(Handle())
    end if
    return Err(error = TRUE)
end make_handle
function outcome(present: Boolean) return Number is
    with resource: Handle = make_handle(present)
        release(resource)
        return 3
    when Err(code)
        if code
            return 4
        end if
        return 5
    end with
end outcome
function main() return Total is
    return outcome(TRUE) + outcome(FALSE)
end main
`)
	if diag.HasErrors(ds) {
		t.Fatal(diag.Report(ds, nil))
	}
	if !strings.Contains(out, `"withMatch"`) {
		t.Fatalf("missing the consuming match in\n%s", out)
	}
	for _, want := range []string{"check: accepted", "proof: proven", "returned some (Core.Val.int 7)"} {
		runLean(t, out, want)
	}
}

// TestTranslateRunGenericGroup: an instance of a generic group is a record of its own, named
// by its type arguments; its constructor, a generic function over it and a read of its field
// run (finding #1392).
func TestTranslateRunGenericGroup(t *testing.T) {
	out, ds := translateSrc(t, `type Small is 0..1_000
group Box(T) is
    item: T
end Box

function unbox(b: Box(T)) return T require none ensure none is
    return b.item
end unbox

function main() is
    value_b: Box(Small) = Box(item = 7)
    value_s: Small = unbox(value_b)
    value_c: Box(String) = Box(item = "hi")
    assert value_s == 7 and value_c.item == "hi"
end main
`)
	if diag.HasErrors(ds) {
		t.Fatal(diag.Report(ds, nil))
	}
	runLean(t, out, "returned")
}

// TestTranslateRunMethodCall: a method call `x.f(args)` is the call `f(x, args)` (finding #1392).
func TestTranslateRunMethodCall(t *testing.T) {
	out, ds := translateSrc(t, `type Small is 0..1_000
class Cell is
public
    constructor Cell(a: Small, b: Small) require none is
        left_part = a
        right_part = b
    end Cell
    function first_item(c: Cell) return Small require none ensure none is
        return c.left_part
    end first_item
    function sum_with(c: Cell, extra: Small) return Small require c.left_part + c.right_part + extra <= 1_000 ensure none is
        return c.left_part + c.right_part + extra
    end sum_with
private
    left_part: Small
    right_part: Small
end Cell

function main() is
    value_c: Cell = Cell(3, 4)
    value_s: Small = value_c.first_item()
    value_t: Small = value_c.sum_with(10)
    assert value_s == 3 and value_t == 17
end main
`)
	if diag.HasErrors(ds) {
		t.Fatal(diag.Report(ds, nil))
	}
	runLean(t, out, "returned")
}

// TestTranslateRunFormat: the default text of a group and of a List, and a triple-quoted
// string, are run-mode terms whose output the Lean interpreter computes (finding #1396).
func TestTranslateRunFormat(t *testing.T) {
	out, ds := translateSrc(t, `type Small is 0..1_000
group Point is Formattable
    east: Small
    name: String
    marks: List(Small)
end Point

function main() is
    value_p: Point = Point(east = 7, name = "ab", marks = List(1, 2, 3))
    value_t: String = """
        one
          two
        """
    assert f"{value_p}" == "Point(east = 7, name = ab, marks = List(1, 2, 3))"
    assert count(value_t) == 9
end main
`)
	if diag.HasErrors(ds) {
		t.Fatal(diag.Report(ds, nil))
	}
	runLean(t, out, "returned")
}

// TestTranslateRunNestedFunction: a nested function that reads nothing of its enclosing
// function is a function of the program; one that does is a closure the run mode rejects
// (finding #1395).
func TestTranslateRunNestedFunction(t *testing.T) {
	out, ds := translateSrc(t, `type Small is 0..1_000
function main() is
    function double(x: Small) return Small require x <= 500 ensure none is
        return x + x
    end double
    value_a: Small = double(21)
    assert value_a == 42
end main
`)
	if diag.HasErrors(ds) {
		t.Fatal(diag.Report(ds, nil))
	}
	runLean(t, out, "returned")
	// a capture is read when the function is called (R-11-NEST-6): 3, then 10
	out, ds = translateSrc(t, `type Small is 0..1_000
function main() return Small is
    base: Small = 3
    function plus(x: Small) return Small require x <= 500 ensure none is
        return x + base
    end plus
    function twice(x: Small) return Small require x <= 400 ensure none is
        return plus(plus(x))
    end twice
    value_a: Small = plus(4)
    assert value_a == 7
    base = 10
    value_b: Small = twice(1)
    return value_b
end main
`)
	if diag.HasErrors(ds) {
		t.Fatal(diag.Report(ds, nil))
	}
	runLean(t, out, "returned some (Core.Val.int 21)")
	wantUnsupported(t, `type Small is 0..1_000
type Op is function(x: Small) return Small
function apply(f: Op, x: Small) return Small require none ensure none is
    return f(x)
end apply
function main() is
    base: Small = 3
    function plus(x: Small) return Small require x <= 500 ensure none is
        return x + base
    end plus
    value_a: Small = apply(plus, 4)
    assert value_a == 7
end main
`, "enclosing function used as a value")
}

// TestTranslateRunCollectionMethods: `items.count()` and `items.contains(x)` of a built-in
// collection are the method forms of `count(items)` and `contains(items, x)` (#1390).
func TestTranslateRunCollectionMethods(t *testing.T) {
	out, ds := translateSrc(t, `type Small is 0..1_000
function main() is
    items: Set(Small) = Set(3, 5, 7)
    size_a: Small = items.count()
    assert size_a == 3
    assert items.contains(5)
    values: List(Small) = List(3, 4)
    size_b: Small = values.count()
    assert size_b == 2
    assert values.first() == 3
end main
`)
	if diag.HasErrors(ds) {
		t.Fatal(diag.Report(ds, nil))
	}
	runLean(t, out, "returned")
}

// TestTranslateForEachLiteralTripCountOverflow: the same loop over three literal elements into
// a range of 0..2 is not proven (the third step leaves the range), so the "proven" of
// TestTranslateForEachLiteralTripCount comes from the literal's count, not from a lax prover.
func TestTranslateForEachLiteralTripCountOverflow(t *testing.T) {
	out, ds := translateSrc(t, `type Small is 0..2
function main() return Small is
    ys: List(String) = List("a", "b", "c")
    value_n: Small = 0
    for y in ys
        value_n = value_n + 1
    end for
    return value_n
end main
`)
	if diag.HasErrors(ds) {
		t.Fatal(diag.Report(ds, nil))
	}
	runLean(t, out, "proof: not proven")
}

// TestTranslateRunYield: a yield function is the body re-run to the k-th `yield`
// (yield.go): an infinite generator is consumed lazily, a `for` leaving early never reaches
// a panic past the element it stopped at, and a yield call bound as a List collects it.
func TestTranslateRunYield(t *testing.T) {
	out, ds := translateSrc(t, `type Small is 0..1_000
type Big is 0..1_000_000_000_000

function naturals() yield Big require none ensure none is
    value_c: Big = 0
    while TRUE
        yield value_c
        value_c = value_c + 1
    end while
end naturals

function head(count_n: Small) yield Small require none ensure none is
    for value_i in 1..count_n
        yield value_i
    end for
end head

function main() return Small is
    value_total: Small = 0
    for value_n in naturals()
        exit when value_n > 3
        value_total = value_total + 1
    end for
    ys: List(Small) = head(5)
    for value_y in ys
        value_total = value_total + 1
    end for
    for value_z in head(3)
        value_total = value_total + value_z
    end for
    return value_total
end main
`)
	if diag.HasErrors(ds) {
		t.Fatal(diag.Report(ds, nil))
	}
	runLean(t, out, "returned some (Core.Val.int 15)")
}

// TestTranslateRunSliceWithBounded: a slice of a List (R-17-LIST-13), and a `with` of a value that
// owns no resource.
func TestTranslateRunSliceWithBounded(t *testing.T) {
	out, ds := translateSrc(t, `type Small is 0..1_000
function main() return Small is
    values: List(Small) = List(10, 20, 30, 40)
    middle: List(Small) = slice(values, 2..3)
    with copy: List(Small) = middle
        assert count(copy) == 2
        assert copy[1] == 20
    end with
    word: String = "hello"
    assert slice(word, 2..4) == "ell"
    return values[4]
end main
`)
	if diag.HasErrors(ds) {
		t.Fatal(diag.Report(ds, nil))
	}
	runLean(t, out, "returned some (Core.Val.int 40)")
}

// TestTranslateRunListContainsYieldFrom: List.contains is a scan (R-17-LIST-8), a `for` bound
// that is a call is evaluated once, and `yield from` (R-11-YIELD-6) and a multi-value yield
// (R-11-YIELD-2) are re-executed like any yield.
func TestTranslateRunListContainsYieldFrom(t *testing.T) {
	out, ds := translateSrc(t, `type Small is 0..1_000
function limit(x: Small) return Small require none ensure none is
    return x + 1
end limit

function evens(count_n: Small) yield Small require none ensure none is
    for value_i in 1..count_n
        yield value_i + value_i
    end for
end evens

function both(count_n: Small) yield Small require none ensure none is
    yield 1
    yield from evens(count_n)
    yield 9
end both

function pairs_of(count_n: Small) yield Small, Small require none ensure none is
    for value_i in 1..count_n
        yield value_i, value_i + 1
    end for
end pairs_of

function main() return Small is
    values: List(Small) = List(3, 5, 7)
    assert values.contains(5)
    assert not values.contains(6)
    value_total: Small = 0
    for value_i in 1..limit(2)
        value_total = value_total + value_i
    end for
    for value_b in both(2)
        value_total = value_total + value_b
    end for
    for value_a, value_c in pairs_of(2)
        value_total = value_total + value_a + value_c
    end for
    return value_total
end main
`)
	if diag.HasErrors(ds) {
		t.Fatal(diag.Report(ds, nil))
	}
	runLean(t, out, "returned some (Core.Val.int 30)")
}

// TestTranslateRunSourceOrderAndDefaults: named arguments are evaluated in the written order
// (R-11-ARGORDER-1), a `case` over a call evaluates the subject once, a group field takes its
// declared default (R-04-DEF-1), a `for` bound that is a call runs once, and a `return` of a
// call of a several-result function passes its results on (R-11-RET-4).
func TestTranslateRunSourceOrderAndDefaults(t *testing.T) {
	out, ds := translateSrc(t, `type Amount is 0..1_000
type Total is 0..2_000

group Config is Formattable
    width: Amount = 7
    height: Amount
end Config

function mark(n: Amount) return Amount require none ensure none is
    return n
end mark

function combine(first: Amount, second: Amount) return Total require none ensure none is
    return first + second
end combine

function pair(n: Amount) return Amount, Amount require none ensure none is
    return n, n
end pair

function again(n: Amount) return Amount, Amount require none ensure none is
    return pair(n)
end again

function main() return Total require none ensure none is
    total: Total = combine(second = mark(2), first = mark(1))
    cfg: Config = Config(height = 3)
    left: Amount, right: Amount = again(5)
    value_sum: Total = total + cfg.width + cfg.height + left + right
    case mark(4) is
        when 4
            value_sum = value_sum + 100
        when others
            value_sum = 0
    end case
    for value_i in 1..mark(2)
        value_sum = value_sum + value_i
    end for
    return value_sum
end main
`)
	if diag.HasErrors(ds) {
		t.Fatal(diag.Report(ds, nil))
	}
	runLean(t, out, "returned some (Core.Val.int 126)")
}

// TestTranslateRunSubscriptStoreKeySlice: `a[i][j] = v` and `m[k] = v` (also under a List,
// `ms[i][k] = v`) rebuild each container (R-07-COLL-3), `slice(c, lo, hi)` of a Set or Map keeps
// the keys lo <= k <= hi (R-09-IDX-12), `for i in xs'range` visits 1..count(xs) (also with
// `step -1`), `contains` of a List of optionals is a scan.
func TestTranslateRunSubscriptStoreKeySlice(t *testing.T) {
	out, ds := translateSrc(t, `use Collections
use Memory
type Small is 0..1_000
function main() return Small is
    rows: List(List(Small)) = List(List(1, 2), List(3, 4))
    rows[2][1] = 30
    table: Map(Small, Small) = Map(1 = 10, 2 = 20, 3 = 30)
    table[2] = 21
    table[7] = 70
    tables: List(Map(Small, Small)) = List(table)
    tables[1][3] = 31
    keys: Set(Small) = Set(1, 3, 5, 7, 9)
    window: Set(Small) = slice(keys, 3, 7)
    part: Map(Small, Small) = slice(tables[1], 2, 5)
    value_total: Small = rows[2][1] + table[2] + table[7] + tables[1][3] + count(window) + count(part)
    first_row: List(Small) = rows[1]
    for i in first_row'range
        value_total = value_total + i
    end for
    xs: List(Small) = List(5, 6, 7)
    for p in xs'range step -1
        value_total = value_total + p
    end for
    maybe: List(@Small) = List(1, NONE, 3)
    absent: @Small = NONE
    assert maybe.contains(absent)
    return value_total
end main
`)
	if diag.HasErrors(ds) {
		t.Fatal(diag.Report(ds, nil))
	}
	runLean(t, out, "returned some (Core.Val.int 166)")
}

// TestTranslateRunClassTemplate: `Counter(from old, n = v)` copies every field the constructor
// does not assign from the template (R-07-TEMPLATE-1).
func TestTranslateRunClassTemplate(t *testing.T) {
	out, ds := translateSrc(t, `type Small is 0..1_000
class Counter is
public
    constructor Counter(a: Small, b: Small) require none is
        left = a
        right = b
    end Counter
    constructor Counter(from old: Counter, n: Small) require none is
        right = n
    end Counter
    function total(c: Counter) return Small require none ensure none is
        return c.left + c.right
    end total
private
    left: Small
    right: Small
end Counter

function main() return Small is
    first: Counter = Counter(3, 4)
    second: Counter = Counter(from first, 10)
    return total(second) + total(first)
end main
`)
	if diag.HasErrors(ds) {
		t.Fatal(diag.Report(ds, nil))
	}
	runLean(t, out, "returned some (Core.Val.int 20)")
}

// A host gateway (`is separate`) with one result is one step of a named gateway: the call
// translates, declares the gateway, and the CLI oracle answers it with the default value of its
// result type (here 0, `hostDefault`; rationale 27 section 8, "Default host answers").
func TestTranslateRunHostGatewayStep(t *testing.T) {
	out, ds := translateSrc(t, `type Small is 0..255

function host_answer(value: Small) return Small panics none require none ensure none is separate

function main() return Small is
    return host_answer(7)
end main
`)
	if diag.HasErrors(ds) {
		t.Fatal(diag.Report(ds, nil))
	}
	if !strings.Contains(out, "host_answer") {
		t.Errorf("no gateway host_answer in\n%s", out)
	}
	runLean(t, out, "returned some (Core.Val.int 0)")
}

// A gateway's `is external` binding is one gateway step `Gateway.f` with its `ensure`; a bodied
// function of the gateway is a function of the program (finding #2034).
func TestTranslateRunGatewayExternalBinding(t *testing.T) {
	out, ds := translateSrc(t, `gateway ProcGw is
    use Hardware

    function current_process_id() return Hardware.Uint32
        ensure current_process_id'result <> 0
        is external "" "brava_rt_probe_pid"

    function has_process_id() return Boolean require none ensure none is
        return current_process_id() <> 0
    end has_process_id
end ProcGw

function main() require none ensure none is
    ok: Boolean = ProcGw.has_process_id()
end main
`)
	if out == "" {
		t.Fatalf("want a program, got %v", ds)
	}
	compact := strings.Join(strings.Fields(out), "")
	for _, want := range []string{`"ProcGw.current_process_id"`, `"ProcGw.has_process_id"`, `"pnames"`, `"ensure":[{"prim"`} {
		if !strings.Contains(compact, want) {
			t.Errorf("program lacks %s", want)
		}
	}
	// the default answer 0 breaks the binding's `ensure` (result <> 0), which the guard refuses: ForeignFault
	runLean(t, out, "foreignFault")
}

func TestIntegerCancellationKeepsCheckedNarrowing(t *testing.T) {
	narrow := tyRange("Narrow", big.NewInt(0), big.NewInt(100))
	literal := eVal(valInt(big.NewInt(101)))
	checked := eConv(narrow, literal, 0)
	product := ePrim("mul", eVar("x"), checked)
	if sameTotalIntegerTerm(checked, checked) || sameTotalIntegerTerm(product, product) {
		t.Fatal("a repeated checked narrowing still has to validate its operand")
	}
	if sameTotalIntegerTerm(literal, checked) || sameTotalIntegerTerm(checked, literal) {
		t.Fatal("a direct literal cannot replace a checked narrowing")
	}
}
