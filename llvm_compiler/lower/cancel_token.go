package lower

import (
	"bravac/parse"

	"bravac/lower/ir"
)

// lowerCancelTokenCall lowers Concurrent's cooperative-cancellation
// surface (§17, CancelToken): `cancel_token()` allocates a one-word
// Store object holding 0, `cancel(t)` stores 1 into it and `is_cancelled(t)`
// reads it, both sequentially consistent so a token set by one task is
// seen by another (finding #700: the three were unknown functions).
// The token is an external class value (counted in its Store header), so
// its handle is the object's pointer.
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
		cell := l.cancelTokenAlloc()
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

// cancelTokenAlloc assigns to a fresh register a new CancelToken: a Store
// object of one word holding 0 (the flag), described by its own record so
// its last holder's drop frees it (brava_rt_store_release).
func (l *lowerer) cancelTokenAlloc() string {
	if !l.cancelTokenType {
		l.cancelTokenType = true
		l.b.Mod.AddTypeDecl("%brava.canceltoken = type { i64 }")
	}
	desc := l.storeDescriptor("brava.canceltoken", storeKindObject, "CancelToken", false, nil)
	size := l.emitSizeof("brava.canceltoken")
	cell := l.b.FreshReg()
	l.emitAcquire(cell, desc, size)
	l.b.Emit("store atomic i64 0, ptr %s seq_cst, "+pAl8+"", cell)
	return cell
}
