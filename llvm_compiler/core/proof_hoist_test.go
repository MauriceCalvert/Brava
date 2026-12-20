package core

import (
	"strings"
	"testing"

	"bravac/check"
	"bravac/diag"
	"bravac/parse"
)

func proofJSON(t *testing.T, src string) string {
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
	out, err := Encode(TranslateForProof(unit.Synthesize(), cr, nil))
	if err != nil {
		t.Fatal(err)
	}
	return strings.Join(strings.Fields(string(out)), "")
}

// TestHoistConversion (finding #814 (b), R-02-CONV-2): the first conversion a
// `return` evaluates, of a variable or literal, becomes a binding before it;
// a conversion evaluated after another operand stays where it is.
func TestHoistConversion(t *testing.T) {
	out := proofJSON(t, `type Big is 0..1000000
function func_f(n: Integer) return Big is
    return Big(n) * 2
end func_f
`)
	if want := `"e":{"var":{"x":"n"}},"ty":{"range":{"except":[],"hi":1000000,"lo":0,"name":"Big","sup":[]}},"x":"conv__1"}`; !strings.Contains(out, want) {
		t.Errorf("missing hoisted %s in\n%s", want, out)
	}
	if !strings.Contains(out, `"x":"conv__`) {
		t.Errorf("no conv__ binding in\n%s", out)
	}
	out = proofJSON(t, `type Big is 0..1000000
function func_f(n: Integer, m: Big) return Big is
    return m + Big(n)
end func_f
`)
	if strings.Contains(out, `conv__`) {
		t.Errorf("a conversion after another operand was hoisted:\n%s", out)
	}
}

// TestFieldPathLength (finding #814 (c)): count(r.xs) is an atom, so a
// require over it proves the subscript r.xs[1]; without it the index fails.
func TestFieldPathLength(t *testing.T) {
	src := `type Small is 0..9

group Bag is
    xs: List(Small)
end Bag

function first(b: Bag) return Small require count(b.xs) >= 1 ensure none is
    return b.xs[1]
end first
`
	if fs := proveSrc(t, src); len(fs) != 0 {
		t.Errorf("unexpected failures %v", fs)
	}
	src = strings.Replace(src, "require count(b.xs) >= 1", "require none", 1)
	if fs := proveSrc(t, src); len(fs) == 0 {
		t.Error("an unbounded subscript was proven")
	}
}

// TestHoistEnsuringCall (finding #1333, R-00-VERIFY-5): a call of a function
// with an `ensure`, on variables, that a `return` evaluates first becomes a
// binding before it; a call after another operand, a call of a function with no
// `ensure` and a call that is the whole expression stay where they are.
func TestHoistEnsuringCall(t *testing.T) {
	const defs = `type Small is 0..100
function bounded(k: Small) return Small
    require none
    ensure bounded'result <= k
is
    return k
end bounded
function plain(k: Small) return Small is
    return k
end plain
`
	out := proofJSON(t, defs+`function func_f(k: Small) return Boolean is
    return bounded(k) == 3
end func_f
`)
	if !strings.Contains(out, `"x":"call__`) {
		t.Errorf("no call__ binding in\n%s", out)
	}
	for _, body := range []string{
		"return k + bounded(k) == 3",
		"return plain(k) == 3",
		"return plain(bounded(k)) == 3",
	} {
		out = proofJSON(t, defs+"function func_f(k: Small) return Boolean is\n    "+body+"\nend func_f\n")
		if strings.Contains(out, `call__`) {
			t.Errorf("%q was hoisted:\n%s", body, out)
		}
	}
	out = proofJSON(t, defs+`function func_f(k: Small) return Small is
    return bounded(k)
end func_f
`)
	if strings.Contains(out, `call__`) {
		t.Errorf("a call that is the whole return was hoisted:\n%s", out)
	}
}
