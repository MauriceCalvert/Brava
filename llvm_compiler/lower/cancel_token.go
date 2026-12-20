package lower

import (
	"bravac/parse"

	"bravac/lower/ir"
)

// lowerCancelTokenCall lowers Concurrent's cooperative-cancellation
// surface (§17, CancelToken): `cancel_token()` allocates a one-word
// cell holding 0, `cancel(t)` stores 1 into it and `is_cancelled(t)`
// reads it, both sequentially consistent so a token set by one task is
// seen by another (finding #700: the three were unknown functions).
// The token is a class value, so its handle is the cell's pointer.
func (l *lowerer) lowerCancelTokenCall(x *parse.CallExpr) (value, bool) {
	name, pkg := l.callNameAndPkg(x)
	if pkg != "" && pkg != "Concurrent" {
		return value{}, false
	}
	switch name {
	case "cancel_token", "cancel", "is_cancelled":
	default:
		return value{}, false
	}
	if !l.resolvedExternal(x) {
		return value{}, false
	}
	switch name {
	case "cancel_token":
		if len(x.Args) != 0 {
			return value{}, false
		}
		cell := l.b.FreshReg()
		l.emitRTCallAssign(cell, "ptr @brava_rt_alloc(i64 8)")
		l.b.Emit("store atomic i64 0, ptr %s seq_cst, "+pAl8+"", cell)
		return value{reg: cell, ty: "ptr"}, true
	case "cancel":
		if len(x.Args) != 1 {
			return value{}, false
		}
		cell := coerce(l.b, l.lowerExprV(x.Args[0].Value), "ptr")
		l.b.Emit("store atomic i64 1, ptr %s seq_cst, "+pAl8+"", cell)
		return value{reg: "void", ty: "void"}, true
	default: // is_cancelled
		if len(x.Args) != 1 {
			return value{}, false
		}
		cell := coerce(l.b, l.lowerExprV(x.Args[0].Value), "ptr")
		w := l.b.FreshReg()
		l.b.EmitLoad(ir.Load{Dst: w, Ty: "i64", Addr: cell, Atomic: "seq_cst", Align: pAl8})
		r := l.b.FreshReg()
		l.b.Emit("%s = icmp ne i64 %s, 0", r, w)
		return value{reg: r, ty: "i1"}, true
	}
}
