package check

import "bravac/parse"

// checkConstInitPurity enforces R-12-CONST-2 / §12.9: a package-level
// constant whose initialiser is a call to a known function must call
// a pure function. The purity map (cr.PurityOf) is populated by
// computePurity before this pass runs; the pass walks every
// package-level ConstDecl (nested directly under a *parse.PackageDecl
// at file top level), looks up the initialiser's resolved callee
// symbol, and emits E_TYPE when PurityOf reports the callee impure.
//
// Function-local consts are NOT checked: §12.9 governs package-level
// initialisation order — local consts whose initialiser runs in user
// code with whatever effects the surrounding function permits are
// outside the rule. Program-unit files (IsProgramUnit; no package
// declaration) have no PackageDecl wrapper, but their top-level
// const slots play the same role as package-level constants and are
// checked the same way — purity is required so a future cross-unit
// dependency analysis can sequence initialisers without observable
// side-effect ordering hazards.
//
// Brief 48 sub-task B: closes the second leg of finding #49. Brief
// 40 verified that cr.PurityOf is populated for every reachable
// function but never consulted at this site, so impure initialisers
// compiled silently.
func (c *checker) checkConstInitPurity() {
	for _, d := range c.file.Decls {
		switch n := d.(type) {
		case *parse.PackageDecl:
			for _, m := range n.Decls {
				if cd, ok := m.(*parse.ConstDecl); ok {
					c.checkOneConstInitPurity(cd)
				}
			}
		case *parse.ConstDecl:
			// Program-unit top-level constants: §12.9's purity
			// requirement is the same shape (no function-scope
			// effects can leak into the initialiser sequence).
			c.checkOneConstInitPurity(n)
		}
	}
}

// checkOneConstInitPurity inspects one package-level constant.
// Walks the initialiser expression tree (brief 50 sub-task C
// extension) and, for every CallExpr encountered — at the top of
// the init OR inside a constructor argument, a binary operand, a
// member chain, etc. — checks the resolved callee against the
// purity map. Multiple E_TYPE diagnostics may fire when the
// initialiser nests several impure calls; recursion stops at
// FunctionDecl boundaries so an inner lambda's body is the
// lambda's own pass concern, not the init's.
//
// Brief 48 only inspected the top-level CallExpr; brief 50
// extends to the recursive walk so the
// `MANIFEST: Manifest = Manifest(zone_id=compute_zone())` shape
// (R-21-CTE-2, finding #39) catches `compute_zone` as an inner
// impure call. Literals, identifier copies, arithmetic over
// already-pure constants, and built-in/intrinsic calls fall
// outside the rule (the latter because the resolver does not
// bind them to *parse.FunctionDecl nodes).
func (c *checker) checkOneConstInitPurity(cd *parse.ConstDecl) {
	if cd == nil || cd.Init == nil {
		return
	}
	c.ruleNamedNumberNumeric(cd)
	c.checkConstInitTypeMatchesDecl(cd)
	c.walkInitForPurity(cd, cd.Init)
}

// checkConstInitTypeMatchesDecl fires E_TYPE when a package-level
// (or program-unit top-level) ConstDecl's initialiser type does not
// match the declared type. Example: `MANIFEST: Manifest = TRUE`,
// which the existing checker types as Boolean but never validates
// against the Manifest declared type. Finding #39 documents the
// gap; brief 50 sub-task C closes it.
//
// Conservative scope: fires only when the init expression is a
// primitive literal (BoolLit, IntLiteral, RealLiteral, CharLiteral,
// StringLiteral) and the declared type is a TkGroup, TkClass, or
// TkUnion. This catches the finding-#39 repro case
// (`MANIFEST: Manifest = TRUE`) while leaving overload-operator
// shapes that the existing type-checker types incorrectly (parser-
// combinator `&` returning String, etc.) untouched. A broader
// init-vs-decl check would surface those as false positives and
// require an overload-resolution pass strictly out of brief-50
// scope; the operator-overload typing gap is held to a future
// brief.
func (c *checker) checkConstInitTypeMatchesDecl(cd *parse.ConstDecl) {
	if cd == nil || cd.Init == nil || cd.Typ == nil {
		return
	}
	if !c.isPrimitiveLiteralOrBoolConst(cd.Init) {
		return
	}
	sym, ok := c.cr.Symbols[cd]
	if !ok || sym == nil || sym.Type == nil {
		return
	}
	declTI := sym.Type
	if declTI.Kind == TkBad || declTI.Kind == TkTypeParam {
		return
	}
	// Only enforce for nominal types where a literal could never
	// possibly conform.
	switch declTI.Kind {
	case TkGroup, TkClass, TkUnion:
		// proceed
	default:
		return
	}
	initTI, ok := c.cr.TypeOf[cd.Init]
	if !ok || initTI == nil || initTI.Kind == TkBad {
		return
	}
	if assignable(initTI, declTI) {
		return
	}
	declName := constDeclTypeName(cd)
	if declName == "" {
		declName = c.typeName(declTI)
	}
	c.errorf(parse.NodeSpan(cd.Init), "E_TYPE",
		"constant %q declared as %s, initialiser is %s",
		cd.Name.Name, declName, c.typeName(initTI))
}

// isPrimitiveLiteralOrBoolConst reports whether e is a shape the
// existing type-checker types unambiguously: a primitive literal
// (IntLiteral, RealLiteral, CharLiteral, StringLiteral, BoolLit) or
// an IdentExpr that resolves to a universe-scope boolean constant
// (TRUE / FALSE — Brava convention is to write Boolean literals as
// these upper-case identifiers, not the `true`/`false` keywords).
// Used by checkConstInitTypeMatchesDecl to limit its firing surface
// so overloaded operators that the type-checker types incorrectly
// do not produce false-positive E_TYPE diagnostics.
func (c *checker) isPrimitiveLiteralOrBoolConst(e parse.Expr) bool {
	switch x := e.(type) {
	case *parse.IntLiteral, *parse.RealLiteral, *parse.CharLiteral,
		*parse.StringLiteral, *parse.BoolLit:
		return true
	case *parse.IdentExpr:
		if x.Name.Name != "TRUE" && x.Name.Name != "FALSE" {
			return false
		}
		// Confirm the identifier resolves to the universe boolean
		// constant — a user could legitimately shadow TRUE / FALSE
		// in their own scope (rare; rules pass would flag it), in
		// which case the rule shouldn't fire.
		if sym, ok := c.cr.Refs[x]; ok && sym != nil {
			return sym.Type == typeBoolean
		}
		return false
	}
	return false
}

// constDeclTypeName returns the source-level name of the declared
// type of cd when its TypeExpr is a NamedType, else "". Used by the
// E_TYPE message so a const named MANIFEST whose declared type is
// `Manifest` reports "declared as Manifest" rather than letting the
// reverse-lookup `SymbolForType` accidentally return the const's
// own symbol when both share the same *TypeInfo pointer.
func constDeclTypeName(cd *parse.ConstDecl) string {
	if cd == nil || cd.Typ == nil {
		return ""
	}
	nt, ok := cd.Typ.(*parse.NamedType)
	if !ok || len(nt.Name) == 0 {
		return ""
	}
	tail := nt.Name[len(nt.Name)-1].Name
	return tail
}

// walkInitForPurity recursively inspects an initialiser expression
// tree. Every CallExpr is run through the same purity check; the
// walk descends into Args, BinaryExpr operands, etc. FunctionDecl
// boundaries are not crossed (the initialiser cannot syntactically
// contain a FunctionDecl, but the comment-level invariant is
// preserved).
func (c *checker) walkInitForPurity(cd *parse.ConstDecl, e parse.Expr) {
	if e == nil {
		return
	}
	switch x := e.(type) {
	case *parse.CallExpr:
		c.checkOneCallForPurity(cd, x)
		c.walkInitForPurity(cd, x.Func)
		for _, a := range x.Args {
			c.walkInitForPurity(cd, a.Value)
		}
	case *parse.BinaryExpr:
		c.walkInitForPurity(cd, x.Left)
		c.walkInitForPurity(cd, x.Right)
	case *parse.UnaryExpr:
		c.walkInitForPurity(cd, x.X)
	case *parse.ConcatExpr:
		c.walkInitForPurity(cd, x.Left)
		c.walkInitForPurity(cd, x.Right)
	case *parse.RangeExpr:
		c.walkInitForPurity(cd, x.Low)
		c.walkInitForPurity(cd, x.High)
	case *parse.MemberExpr:
		c.walkInitForPurity(cd, x.Object)
	case *parse.IndexExpr:
		c.walkInitForPurity(cd, x.Array)
		c.walkInitForPurity(cd, x.Index)
	case *parse.SafeNavExpr:
		c.walkInitForPurity(cd, x.Object)
	case *parse.ExistenceExpr:
		c.walkInitForPurity(cd, x.X)
	case *parse.AttrExpr:
		c.walkInitForPurity(cd, x.X)
	case *parse.StringLiteral:
		for _, p := range x.Parts {
			if p.IsExpr {
				c.walkInitForPurity(cd, p.Expr)
			}
		}
	}
}

// checkOneCallForPurity emits E_TYPE when a single CallExpr in the
// initialiser tree resolves to an impure function.
func (c *checker) checkOneCallForPurity(cd *parse.ConstDecl, call *parse.CallExpr) {
	fd := resolveCallToFunctionDecl(c.cr, call)
	if fd == nil {
		return
	}
	if pure, known := c.cr.PurityOf[fd]; known && !pure && fd.Ctor != nil {
		// R-07-CTOR-12: a class-typed constant is built by a constructor
		// evaluated at compile time, which must be pure (§12.9).
		c.errorf(call.Span, "E_CTE_PANIC",
			"package-level constant %q is built by constructor %s, which is impure and so cannot be evaluated at compile time (R-07-CTOR-12, §12.9)",
			cd.Name.Name, fd.Ctor.Class.Name)
		return
	}
	pure, known := c.cr.PurityOf[fd]
	if !known {
		// A runtime-backed stdlib function can be imported without its checked body; its
		// purity is the leaf classification (File.exists is impure,
		// File.os_name_join pure: finding #732).
		if sym := c.cr.Overload[call]; sym != nil {
			pure, known = !symbolImpureLeaf(sym), true
		} else if id, ok := call.Func.(*parse.IdentExpr); ok && c.cr.Refs[id] != nil {
			pure, known = !symbolImpureLeaf(c.cr.Refs[id]), true
		}
	}
	if known && !pure {
		c.errorf(call.Span, "E_TYPE",
			"package-level constant %q initialiser calls impure function %q (§12.9 R-12-CONST-2)",
			cd.Name.Name, fd.Name.Name)
	}
}

// resolveCallToFunctionDecl returns the *parse.FunctionDecl the call
// targets, or nil when the callee is not a directly-named function
// (e.g. method call, built-in, qualified reference whose target the
// resolver did not bind to a FunctionDecl). The resolver's overload
// table is preferred when present; otherwise the bare Refs entry on
// the callee identifier is consulted.
func resolveCallToFunctionDecl(cr *CheckResult, call *parse.CallExpr) *parse.FunctionDecl {
	if call == nil {
		return nil
	}
	if sym, ok := cr.Overload[call]; ok && sym != nil {
		if fd, ok := sym.Decl.(*parse.FunctionDecl); ok {
			return fd
		}
	}
	id, ok := call.Func.(*parse.IdentExpr)
	if !ok {
		return nil
	}
	sym, ok := cr.Refs[id]
	if !ok || sym == nil {
		return nil
	}
	fd, ok := sym.Decl.(*parse.FunctionDecl)
	if !ok {
		return nil
	}
	return fd
}
