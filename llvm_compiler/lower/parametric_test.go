// Tests for brief 53 / finding #50 — parametric class field read.
//
// Stage 2 covers the parametric-layout extension: preregisterClass
// no longer skips classes with type parameters; instead it builds a
// single layout whose TkTypeParam-shaped fields use the uniform-ptr
// parametric slot width. Stage 3 covers the field read/write
// coercion: lowerMember's fast path coerces a ptr-shaped load to
// the resolved field type at the use site, and lowerCall coerces
// arguments and returns at the parametric boundary.

package lower

import (
	"strings"
	"testing"
)

// TestPreregisterParametricClass — a class with type parameters is
// now registered in groupLayouts and emits an LLVM struct type
// declaration. The parametric field lowers to a ptr slot (the
// uniform parametric receiver width).
func TestPreregisterParametricClass(t *testing.T) {
	src := `type Score is 0..1000

class Holder(T) is
public
    function make_holder(v: T) return Holder(T) require none ensure none is
        return Holder(v)
    end make_holder
private
    constructor Holder(value_value: T)
        require none
    is
        value = value_value
    end Holder

    value: T
end Holder

function main() require none ensure none is
end main
`
	l := lowererForSource(t, src)
	gl, ok := l.groupLayouts["Holder"]
	if !ok {
		t.Fatalf("Holder layout not registered (parametric classes should not be skipped)")
	}
	if len(gl.fieldNames) != 1 {
		t.Fatalf("fieldNames length: got %d want 1", len(gl.fieldNames))
	}
	if gl.fieldNames[0] != "value" {
		t.Errorf("field 0 name: got %q want %q", gl.fieldNames[0], "value")
	}
	if gl.fieldTypes[0] != "ptr" {
		t.Errorf("field 0 LLVM slot type: got %q want %q (uniform parametric ptr)",
			gl.fieldTypes[0], "ptr")
	}
}

// TestPreregisterParametricGroup — same coverage for groups.
// Groups bind their type-param scope before resolving fields, so
// the layout slot comes from LLVMType(TkTypeParam) directly.
func TestPreregisterParametricGroup(t *testing.T) {
	src := `group Pair(T) is
    first: T
    second: T
end Pair

function main() require none ensure none is
end main
`
	l := lowererForSource(t, src)
	gl, ok := l.groupLayouts["Pair"]
	if !ok {
		t.Fatalf("Pair layout not registered")
	}
	if len(gl.fieldNames) != 2 {
		t.Fatalf("fieldNames length: got %d want 2", len(gl.fieldNames))
	}
	for i, ft := range gl.fieldTypes {
		if ft != "ptr" {
			t.Errorf("field %d LLVM slot type: got %q want %q",
				i, ft, "ptr")
		}
	}
}

// TestLowerParametricClassConstruct — emitted IR for `make_holder
// (Score(42))` allocates a %Holder and stores the value via GEP +
// store, NOT via brava_rt_obj_new + field_set.
func TestLowerParametricClassConstruct(t *testing.T) {
	src := `type Score is 0..1000

class Holder(T) is
public
    function make_holder(v: T) return Holder(T) require none ensure none is
        return Holder(v)
    end make_holder
private
    constructor Holder(value_value: T)
        require none
    is
        value = value_value
    end Holder

    value: T
end Holder

function main() require none ensure none is
    value_h: Holder(Score) = make_holder(Score(42))
    _ = value_h
end main
`
	ir := compileSource(t, src)
	if !strings.Contains(ir, "%Holder = type { ptr }") {
		t.Errorf("missing %%Holder struct decl in IR:\n%s", ir)
	}
	if !strings.Contains(ir, "@brava_rt_acquire") {
		t.Errorf("constructor did not use the brava_rt_acquire fast path:\n%s", ir)
	}
	if strings.Contains(ir, "brava_rt_obj_new") {
		t.Errorf("constructor fell through to brava_rt_obj_new fallback:\n%s", ir)
	}
	if strings.Contains(ir, "brava_rt_field_set") {
		t.Errorf("constructor used brava_rt_field_set instead of GEP store:\n%s", ir)
	}
}

// TestLowerParametricClassFieldRead — emitted IR for the
// substantive `value_of(h)` returning `h.value` is a GEP + load on
// the parametric layout, and the caller assigning to a concrete
// type coerces ptr→i64.
func TestLowerParametricClassFieldRead(t *testing.T) {
	src := `type Score is 0..1000

class Holder(T) is
public
    function make_holder(v: T) return Holder(T) require none ensure none is
        return Holder(v)
    end make_holder
    function value_of(h: Holder(T)) return T require none ensure none is
        return h.value
    end value_of
private
    constructor Holder(value_value: T)
        require none
    is
        value = value_value
    end Holder

    value: T
end Holder

function main() require none ensure none is
    value_h: Holder(Score) = make_holder(Score(42))
    value_v: Score = value_of(value_h)
    _ = value_v
end main
`
	ir := compileSource(t, src)
	if strings.Contains(ir, "brava_rt_field_get") {
		t.Errorf("field read fell through to brava_rt_field_get fallback:\n%s", ir)
	}
	if !strings.Contains(ir, "getelementptr inbounds %Holder") {
		t.Errorf("field read missing GEP on %%Holder:\n%s", ir)
	}
	if !strings.Contains(ir, "ptrtoint ptr") {
		t.Errorf("caller did not coerce parametric ptr return to Score (i64):\n%s", ir)
	}
}
