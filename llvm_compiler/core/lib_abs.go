package core

import (
	"bravac/check"
	"bravac/parse"
)

// libAbs (finding #1045, R-17-MATH-1): `Math.abs(x)` / `abs(x)` of a float is
// the proof-mode term `.opaque ty [x] libabs`, whose interval the proof layer
// reads from x's (`absF`): |x| in 0..max(-lo, hi), or x's own interval when it
// has one sign. The library function `abs(x: Real64)` states no `ensure`, so
// its call is a float of the whole format; the result keeps the argument's
// type (R-17-MATH-1), and binding it to that type is proven from |x|. ok is
// false for any other call (an integer or decimal abs is a Brava-bodied
// generic, proven by its instance).
func (t *translator) libAbs(c *parse.CallExpr, short string, fd *parse.FunctionDecl, local bool, ti *check.TypeInfo) (T, bool) {
	if !t.proof || short != "abs" || local || len(c.Args) != 1 || !positionalArgs(c) || t.px.importing {
		return nil, false
	}
	if fd != nil && t.px.libPkg[fd] != "Math" {
		return nil, false
	}
	at := t.typeOf(c.Args[0].Value)
	if at == nil || kindOf(at) != nkFloat {
		return nil, false
	}
	return eOpaque(t.tyOrNil(at, c), []T{t.expr(c.Args[0].Value)}, "libabs", "", false), true
}

// libFma (finding #2287, R-02-FLOAT-CEILING, R-17-MATH-1): `Math.fma(x, y, z)`
// of floats is the proof-mode term `.opaque Real64 [x, y, z] libfma`, whose
// interval the proof layer computes (`libFmaOf`): x * y + z rounded once to
// binary64, the exact extremes at the operands' corners rounded, rejected with
// E_FLOAT_CEILING when it may reach ±∞. The result keeps the argument's type
// and is range-checked after the call (R-17-MATH-1): the conversion to the
// call's type around it. ok is false for any other call.
func (t *translator) libFma(c *parse.CallExpr) (T, bool) {
	if !t.proof || len(c.Args) != 3 || !positionalArgs(c) || t.px.importing {
		return nil, false
	}
	callee, _ := t.calleeSym(c)
	fd := declFn(callee)
	if fd == nil || fd.Name.Name != "fma" && fd.Name.Name != "llvm_fma" || t.px.libPkg[fd] != "Math" {
		return nil, false
	}
	sym := callee
	if sym == nil || sym.Type == nil || sym.Type.Kind != check.TkFunc || len(sym.Type.Returns) != 1 || kindOf(sym.Type.Returns[0]) != nkFloat {
		return nil, false
	}
	args := make([]T, 3)
	for i, a := range c.Args {
		if at := t.typeOf(a.Value); at == nil || kindOf(at) != nkFloat {
			return nil, false
		}
		args[i] = t.expr(a.Value)
	}
	r := eOpaque(t.ty(sym.Type.Returns[0], c), args, "libfma", "", false)
	if rt := t.typeOf(c); rt != nil && kindOf(rt) == nkFloat {
		r = eConv(t.ty(rt, c), r, 0)
	}
	return r, true
}
