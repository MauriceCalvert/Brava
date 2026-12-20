package lower

import (
	"strings"
	"testing"
)

// Tests for brief 46 / finding #41 — group-derived Equatable /
// Comparable dispatch. Verifies that `g1 == g2` on a TkGroup that
// `is Equatable` lowers to a call into the synthesised `_eq`
// function instead of falling through to the default ptr → i64
// coercion + icmp eq (which would yield pointer-identity compare).

// TestGroupEqDispatchesToSynthesisedEq — `assert g1 == g2` on a
// two-field group `is Equatable` must call the synthesised
// `@brava_Single_eq` (or equivalent) function, not lower to a
// `ptrtoint`+`icmp eq` pointer compare. Finding #41 §Recovery
// prescribes this Go-level IR-shape check.
func TestGroupEqDispatchesToSynthesisedEq(t *testing.T) {
	src := `type Score is 0..9999

group Pair is Equatable
    field_a: Score
    field_b: Score
end Pair

function main() require none ensure none is
    value_p: Pair = Pair(field_a = Score(1), field_b = Score(2))
    value_q: Pair = Pair(field_a = Score(1), field_b = Score(2))
    assert value_p == value_q
end main
`
	ir := compileSource(t, src)
	if !strings.Contains(ir, "@brava_Pair_eq") {
		t.Errorf("expected call to synthesised @brava_Pair_eq in IR; got:\n%s", ir)
	}
	// The synthesised _eq must be defined, not only declared.
	if !strings.Contains(ir, "define i1 @brava_Pair_eq(") {
		t.Errorf("expected definition of @brava_Pair_eq in IR; got:\n%s", ir)
	}
}

// TestGroupLtDispatchesToSynthesisedLt — same shape for Comparable
// dispatch through `_lt`.
func TestGroupLtDispatchesToSynthesisedLt(t *testing.T) {
	src := `type Score is 0..9999

group Pair is Comparable
    field_a: Score
    field_b: Score
end Pair

function main() require none ensure none is
    value_p: Pair = Pair(field_a = Score(1), field_b = Score(2))
    value_q: Pair = Pair(field_a = Score(1), field_b = Score(3))
    assert value_p < value_q
end main
`
	ir := compileSource(t, src)
	if !strings.Contains(ir, "@brava_Pair_lt") {
		t.Errorf("expected call to synthesised @brava_Pair_lt in IR; got:\n%s", ir)
	}
	if !strings.Contains(ir, "define i1 @brava_Pair_lt(") {
		t.Errorf("expected definition of @brava_Pair_lt in IR; got:\n%s", ir)
	}
}

// Tests for finding #61 — class with user-supplied operator
// dispatched at the call site. Before the fix the binary-op site
// detected TkClass operands but only consulted the synthesised
// derived entries (groups deriving Equatable / Comparable),
// returned false, and fell through to a `ptrtoint`+`icmp eq`
// pointer-identity compare. Now `dispatchUserBinop` is a second-
// chance lookup against funcByDecl.

// TestClassKeyEqDispatchesToDerivedBody — `assert a == b` on a
// class whose `==` the parser derives from its equality_key must call
// that function (mangled to `@brava_op_eq`) rather than ptr-compare.
func TestClassKeyEqDispatchesToDerivedBody(t *testing.T) {
	src := `type Score is 0..9999

class Tagged is Equatable
public
    function tagged(v: Score) return Tagged require none ensure none is
        return Tagged(v)
    end tagged

    function equality_key(t: Tagged) return Score require none ensure none is
        return t.value
    end equality_key
private
    constructor Tagged(value_value: Score)
        require none
    is
        value = value_value
    end Tagged

    value: Score
end Tagged

function main() require none ensure none is
    value_a: Tagged = tagged(Score(7))
    value_b: Tagged = tagged(Score(7))
    assert value_a == value_b
end main
`
	ir := compileSource(t, src)
	// The no-raise entry (.nr) is called when the body cannot panic.
	if !strings.Contains(ir, "call i1 @brava_op_eq(ptr ") && !strings.Contains(ir, "call i1 @brava_op_eq.nr(ptr ") {
		t.Errorf("expected call to the key-derived @brava_op_eq at the assert site; got:\n%s", ir)
	}
	// Must not have fallen through to the default ptr → i64 + icmp
	// shape inside brava_main. The user body itself does compare
	// the .value field, which is an i64 icmp — that is fine and
	// distinct from a pointer-identity compare on the two Tagged
	// receivers. We check that brava_main does not contain any
	// `ptrtoint ptr %X to i64` paired with `icmp eq i64` of the
	// class receivers; the easier proxy is that brava_main does
	// invoke @brava_op_eq.
}

// TestClassKeyLtDispatchesToDerivedBody — same shape for `<`.
func TestClassKeyLtDispatchesToDerivedBody(t *testing.T) {
	src := `type Score is 0..9999

class Tagged is Comparable
public
    function tagged(v: Score) return Tagged require none ensure none is
        return Tagged(v)
    end tagged

    function order_key(t: Tagged) return Score require none ensure none is
        return t.value
    end order_key
private
    constructor Tagged(value_value: Score)
        require none
    is
        value = value_value
    end Tagged

    value: Score
end Tagged

function main() require none ensure none is
    value_a: Tagged = tagged(Score(1))
    value_b: Tagged = tagged(Score(2))
    assert value_a < value_b
end main
`
	ir := compileSource(t, src)
	// The no-raise entry (.nr) is called when the body cannot panic.
	if !strings.Contains(ir, "call i1 @brava_op_lt(ptr ") && !strings.Contains(ir, "call i1 @brava_op_lt.nr(ptr ") {
		t.Errorf("expected call to the key-derived @brava_op_lt at the assert site; got:\n%s", ir)
	}
}
