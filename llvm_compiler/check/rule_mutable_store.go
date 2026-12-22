package check

import (
	"bravac/parse"
)

// mutCheckCallAndStores checks a call for R-00-MUTABLE-4's store clause,
// then for the loan rules.
func (c *checker) mutCheckCallAndStores(call *parse.CallExpr, moved map[*Symbol]bool) {
	c.mutCheckStores(call)
	c.mutCheckCall(call, moved)
}

// mutCheckStores enforces R-00-MUTABLE-4: a `mutable` binding of
// collection or class type is never stored in a group, a class or a
// collection. A slot that stores is decided by its kind, not by the
// callee's name:
//
//   - a group or class constructor: every argument fills a field;
//   - a collection constructor or a Core operation whose result is a
//     collection and whose element, member, key or value type the argument
//     fits (`List(scratch)`, `append(outer, scratch)`, `put(table, key,
//     scratch)`): the argument becomes a part of the result.
//
// The way to write it is a move to a plain local first (R-00-MUTABLE-7).
// A user callee that retains its argument is reported by R-00-MUTABLE-21
// (mutCheckBorrow) and is not reported twice.
func (c *checker) mutCheckStores(call *parse.CallExpr) {
	result := c.cr.TypeOf[call]
	if result == nil {
		return
	}
	ctor := c.isConstructorCallee(call.Func)
	if !ctor && c.userCallee(call) != nil {
		return
	}
	for i, a := range call.Args {
		sym, ok := c.mutableBindingOf(a.Value)
		if !ok || a.Mutable || sym.Type == nil || !mutableOwnerKind(sym.Type.Kind) {
			continue
		}
		if !c.slotStores(result, sym.Type, ctor, i) || c.callRetainsArg(call, a.Value) {
			continue
		}
		c.errorf(parse.NodeSpan(a.Value), "E_MUTABLE_ESCAPE",
			"`mutable` variable %q is stored in %s; a mutable binding is never stored in a group, class or collection "+
				"(§0.3.1 R-00-MUTABLE-4): move it to a plain local first and store that (R-00-MUTABLE-7)",
			sym.Name, c.bindTypeName(result))
	}
}

// slotStores reports whether argument number index, of type arg, becomes
// a part of a result of type result.
func (c *checker) slotStores(result, arg *TypeInfo, ctor bool, index int) bool {
	switch result.Kind {
	case TkGroup, TkClass:
		return ctor
	case TkSequence, TkSet, TkCollection:
		if !ctor && index == 0 {
			return false // the collection being updated, not a part of it
		}
		for _, part := range collectionParts(result) {
			if part != nil && part.Kind == arg.Kind && assignable(arg, part) {
				return true
			}
		}
	}
	return false
}

// mutMovedSource returns the `mutable` local that `target = source` moves
// out of. An assignment to a field or an element (`holder.items = scratch`,
// `outer[1] = scratch`) is a store, not a move: R-00-MUTABLE-4 refuses it
// for a `mutable` binding of collection or class type.
func (c *checker) mutMovedSource(st *parse.NameBindStmt) (*Symbol, bool) {
	switch st.LHS.(type) {
	case *parse.MemberExpr, *parse.IndexExpr:
		if sym, ok := c.mutableBindingOf(st.RHS); ok && sym.Type != nil && mutableOwnerKind(sym.Type.Kind) {
			c.errorf(parse.NodeSpan(st.RHS), "E_MUTABLE_ESCAPE",
				"`mutable` variable %q is stored in a field or an element; a mutable binding is never stored in a group, class or collection "+
					"(§0.3.1 R-00-MUTABLE-4): move it to a plain local first and store that (R-00-MUTABLE-7)",
				sym.Name)
		}
		return nil, false
	}
	return c.mutableLocalOf(st.RHS)
}
