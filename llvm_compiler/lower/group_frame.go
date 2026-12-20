package lower

import (
	"bravac/check"
	"bravac/parse"
)

// group_frame.go — a group local that stays in the frame (finding #845,
// R-14-NOALLOC-3).
//
// A group is a value (§0.3): its fields are fixed at construction, so
// every holder of a group value sees the same fields and a group needs
// storage only for as long as some holder can read it. A local declared
// with a group constructor whose every use only looks at the value — a
// field read `g.f`, a comparison `g == h` / `g < h`, the template of
// `G(from g, ...)`, an argument of a parameter its callee only looks at
// in the same way — is built in an
// entry-block slot of the frame instead of the heap: the slot is
// rebuilt by each execution of the declaration (each loop iteration),
// and no reference to it outlives the frame. Any other use — a return,
// a field of another group, a collection element, a channel send, a
// copy into another local, a capture by a task or a nested function,
// a reassignment — keeps the heap representation.

// ctorGroupName returns the group a constructor call x builds ("" for
// any other call).
func (l *lowerer) ctorGroupName(x *parse.CallExpr) string {
	id, ok := x.Func.(*parse.IdentExpr)
	if !ok {
		return ""
	}
	sym := l.cr.Refs[id]
	if sym == nil || sym.Kind != check.SymType || sym.Type == nil || sym.Type.Kind != check.TkGroup {
		return ""
	}
	if gl, ok := l.groupLayouts[sym.Name]; ok {
		return gl.typeName
	}
	return ""
}
