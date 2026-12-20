package prove

import "testing"

// TestConvAndConstValPurity (#814): a scale-0 non-float conversion is a
// binding of its argument (Lean `pureS` `.decl`), the compile-time value of
// a constant (R-12-CONST-1) is a value (Lean `.val`); a float conversion and
// any other opaque stay impure.
func TestConvAndConstValPurity(t *testing.T) {
	r := rangeTy("R", 0, 1000)
	P := map[string]bool{}
	conv := &Expr{K: EOpaque, Ty: r, Args: []*Expr{v("a")}, Conv: true}
	if pureE(P, conv) {
		t.Error("an opaque conversion is impure (its binding form is a decl)")
	}
	if pureE(P, &Expr{K: EOpaque, Ty: &Ty{K: TFloat}, Args: []*Expr{v("a")}, Conv: true}) {
		t.Error("a float conversion is not a binding")
	}
	if pureE(P, &Expr{K: EOpaque, Ty: r, Args: []*Expr{v("a")}, Conv: true, Scale: 2}) {
		t.Error("a scaled decimal conversion is not a binding")
	}
	if !pureE(P, &Expr{K: EOpaque, Ty: r, ConstVal: true, Typed: true}) {
		t.Error("a constant's compile-time value is pure")
	}
	if pureE(P, &Expr{K: EOpaque, Ty: r, Typed: true}) {
		t.Error("another opaque is impure")
	}
	if pureE(P, &Expr{K: EOpaque, Ty: r, Args: []*Expr{call("f", v("a"))}, Conv: true}) {
		t.Error("a conversion of an impure call is impure")
	}
}
