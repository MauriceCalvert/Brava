package check

import "bravac/parse"

// ruleClassPrivateRead enforces R-07-HIDE-1 / §7.3: reading a class
// field from outside the class body is rejected when the field is
// declared in the private zone. The check fires on MemberExpr
// nodes when the Object's type is a class, the member name is a
// private field, and the surrounding scope is not inside the class.
func (c *checker) ruleClassPrivateRead(m *parse.MemberExpr) {
	if m == nil || c.insideClass(c.scope) {
		return
	}
	t := c.cr.TypeOf[m.Object]
	if t != nil && t.Kind == TkRef {
		t = t.Elem // a read through a guarded `@C` reads C's field
	}
	if t == nil || t.Kind != TkClass {
		return
	}
	cd, ok := c.classDeclForType(t)
	if !ok {
		return
	}
	field := m.Member.Name
	if c.scope != nil && c.scope.Lookup(cd.Name.Name) != nil {
		// inside the class's own scope chain — allowed
		if c.classScopeChainOwns(cd) {
			return
		}
	}
	if classFieldIsPrivate(cd, field) {
		c.errorf(m.Span, "E_CLASS_PRIVATE",
			"private field %q of class %q is not visible from outside the class body",
			field, cd.Name.Name)
	}
}

// classFieldIsPrivate reports whether name is one of the
// declared private fields (TypedVarDecl / MutableVarDecl) of d.
func classFieldIsPrivate(d *parse.ClassDecl, name string) bool {
	for _, m := range d.Private {
		switch f := m.(type) {
		case *parse.TypedVarDecl:
			if f.Name.Name == name {
				return true
			}
		case *parse.MutableVarDecl:
			if f.Name.Name == name {
				return true
			}
		}
	}
	return false
}

// classScopeChainOwns reports whether c.scope is inside the body of
// the given class declaration.
func (c *checker) classScopeChainOwns(d *parse.ClassDecl) bool {
	for s := c.scope; s != nil; s = s.Parent {
		if s.Owner == d {
			return true
		}
	}
	return false
}

// insideClass reports whether the current scope chain crosses a
// ScopeClass on its way up to the package. Used to skip rules
// whose violation is meaningful only at call sites outside the
// class body.
func (c *checker) insideClass(s *Scope) bool {
	for cur := s; cur != nil; cur = cur.Parent {
		if cur.Kind == ScopeClass {
			return true
		}
	}
	return false
}

// ruleImmutableTarget enforces R-00-IMMUT-1 / §0.3 and R-07-IMMUT-1 /
// §7.4.1: Brava's assignable shared state is immutable. It rejects, at any
// assignment or compound-assignment LHS:
//
//   - a write to a GROUP or CLASS field through a value (`p.x = …`) —
//     fields are immutable after construction; build a new value via the
//     constructor-with-template form (E_FIELD_WRITE);
//   - a reassignment of a function PARAMETER (`x = …`) — parameters are
//     immutable unless declared `mutable` (E_IMMUTABLE);
//   - a reassignment of a package CONSTANT (E_IMMUTABLE).
//
// Mutable locals (`mutable x`) and mutable parameters are exempt — their
// reassignment is the §0.3.1 sanctioned form. Reassignment of an immutable
// local is out of this (flow-insensitive) half's scope. Finding #198 Half 1.
func (c *checker) ruleImmutableTarget(lhs parse.Expr, span parse.Span) {
	switch t := lhs.(type) {
	case *parse.IndexExpr:
		// `s[i] = v` is `s = "[]="(s, i, v)` and `m[k] = v` is
		// `m = put(m, k, v)` (§0.3.1 rule 1, §17.1): a rebinding of the
		// subscript's base, so the base obeys the rules of a rebinding
		// target — a plain parameter or a constant is E_IMMUTABLE, a group
		// or class field E_FIELD_WRITE, and a local is recorded as
		// reassigned so the lowerer gives it the slot the rebinding
		// stores into (finding #562).
		c.ruleImmutableTarget(t.Array, span)
	case *parse.MemberExpr:
		ot := c.cr.TypeOf[t.Object]
		if ot == nil {
			return
		}
		switch ot.Kind {
		case TkClass:
			if cd, ok := c.cr.DeclForType(ot).(*parse.ClassDecl); ok &&
				classHasField(cd, t.Member.Name) {
				c.errorf(span, "E_FIELD_WRITE",
					"class field %q on %q is immutable after construction",
					t.Member.Name, cd.Name.Name)
			}
		case TkGroup:
			if c.rawRecordPlace(t.Object) {
				// a runtime record's field, reached through its raw
				// address, is written in place (R-16-INTR-17)
				return
			}
			for _, f := range ot.Fields {
				if f.Name == t.Member.Name {
					c.errorf(span, "E_FIELD_WRITE",
						"group field %q is immutable after construction; "+
							"build a new value via the constructor (§0.3 / §4)",
						t.Member.Name)
					return
				}
			}
		}
	case *parse.IdentExpr:
		sym, ok := c.cr.Refs[t]
		if !ok || sym == nil {
			return
		}
		switch sym.Kind {
		case SymParameter:
			// A plain parameter is an immutable inbound binding (§0.3
			// R-00-IMMUT-1): it cannot be rebound and the caller's value
			// is never mutated. The in/out loan — a rebindable parameter
			// written back to the caller — is the `mutable` parameter,
			// and only on collection / reference types. So `mutable`
			// parameters are exempt here (their rebind is the loan, not a
			// violation); plain parameters are not.
			if !sym.Mutable {
				c.errorf(span, "E_IMMUTABLE",
					"function parameter %q is an immutable binding and cannot "+
						"be reassigned (§0.3 R-00-IMMUT-1); for an in/out "+
						"parameter declare it `mutable`, otherwise use a local "+
						"and return the result",
					t.Name.Name)
			}
		case SymConstant:
			c.errorf(span, "E_IMMUTABLE",
				"%q is a constant and cannot be reassigned (§0.3)", t.Name.Name)
		case SymVariable:
			// Reassigning a local is legal — locals are private scratch
			// (R-00-IMMUT-2). Record it (keyed by the declaration node) so
			// the lowerer slot-allocates the initialised declaration;
			// without a slot the store is silently dropped (finding #241).
			if sym.Decl != nil {
				if c.cr.ReassignedLocals == nil {
					c.cr.ReassignedLocals = make(map[parse.Node]bool)
				}
				c.cr.ReassignedLocals[sym.Decl] = true
			}
		}
	}
}

// classHasField reports whether name is a field on d (public or
// private). Methods are excluded.
func classHasField(d *parse.ClassDecl, name string) bool {
	for _, m := range d.Public {
		if isFieldNamed(m, name) {
			return true
		}
	}
	for _, m := range d.Private {
		if isFieldNamed(m, name) {
			return true
		}
	}
	return false
}

func isFieldNamed(n parse.Node, name string) bool {
	switch f := n.(type) {
	case *parse.TypedVarDecl:
		return f.Name.Name == name
	case *parse.MutableVarDecl:
		return f.Name.Name == name
	}
	return false
}

// classDeclForType returns the declaration of the class t: one of this
// unit's, or one an imported package declares (finding #537: a class of
// another package has no symbol in this unit's CheckResult; it is the
// imported type symbol bound to the same TypeInfo).
func (c *checker) classDeclForType(t *TypeInfo) (*parse.ClassDecl, bool) {
	if cd, ok := c.cr.DeclForType(t).(*parse.ClassDecl); ok {
		return cd, true
	}
	for cur := c.scope; cur != nil; cur = cur.Parent {
		for _, imp := range cur.Imports {
			for _, syms := range imp.Symbols {
				for _, s := range syms {
					if s != nil && s.Kind == SymType && s.Type == t {
						if cd, ok := s.Decl.(*parse.ClassDecl); ok {
							return cd, true
						}
					}
				}
			}
		}
	}
	return nil, false
}

// markGatewayReassignedLocals records the reassigned locals of an
// ordinary gateway's bodied functions (which skip the per-function rule
// pass) so the lowerer gives them the slot a reassignment stores into:
// without it `n = n + 1` in a gateway body would be dropped (finding #241's
// shape) and a counting loop would never end.
func (c *checker) markGatewayReassignedLocals(d *parse.GatewayDecl) {
	mark := func(lhs parse.Expr) {
		for {
			ix, ok := lhs.(*parse.IndexExpr)
			if !ok {
				break
			}
			lhs = ix.Array
		}
		id, ok := lhs.(*parse.IdentExpr)
		if !ok {
			return
		}
		sym := c.cr.Refs[id]
		if sym == nil || sym.Kind != SymVariable || sym.Decl == nil {
			return
		}
		if c.cr.ReassignedLocals == nil {
			c.cr.ReassignedLocals = make(map[parse.Node]bool)
		}
		c.cr.ReassignedLocals[sym.Decl] = true
	}
	w := astWalker{stmtPred: func(s parse.Stmt) bool {
		switch st := s.(type) {
		case *parse.NameBindStmt:
			mark(st.LHS)
		case *parse.CompoundAssignStmt:
			mark(st.LHS)
		}
		return false
	}}
	for _, m := range d.Decls {
		if fd, ok := m.(*parse.FunctionDecl); ok && fd.Body != nil {
			w.walkBlock(fd.Body)
		}
	}
}

// rawRecordPlace reports whether e reaches a runtime record through its
// raw address (R-16-INTR-17): an expression of a compiler-private unit's
// `@R` of a group (an identifier so declared, under a `p?` narrowing or
// not; a call returning one), or a field of such a record that is itself
// a record held inline.
func (c *checker) rawRecordPlace(e parse.Expr) bool {
	if isRawRecord(c.cr.TypeOf[e]) {
		return true
	}
	switch x := e.(type) {
	case *parse.IdentExpr:
		sym, ok := c.cr.Refs[x]
		return ok && sym != nil && isRawRecord(sym.Type)
	case *parse.MemberExpr:
		ft := c.cr.TypeOf[x]
		return ft != nil && ft.Kind == TkGroup && c.rawRecordPlace(x.Object)
	}
	return false
}

// isRawRecord: t is a compiler-private unit's `@R` of a group R, the raw
// address of a runtime record (R-16-INTR-17).
func isRawRecord(t *TypeInfo) bool {
	return t != nil && t.Kind == TkRef && t.RawAddress && t.Elem != nil && t.Elem.Kind == TkGroup
}
