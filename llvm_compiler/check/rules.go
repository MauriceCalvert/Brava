package check

import "bravac/parse"

// checkRules applies the Stage 3 (BRIEF 2026-05h) spec-mandated
// rejection rules that the core type checker does not enforce. Each
// rule walks the file via the shared dispatchers below and emits a
// spec-named diagnostic (E_LEX_*, E_TYPE, E_ATTR, E_CONVERSION,
// E_CASE_*) when its predicate fires.
//
// The rule pass is purely advisory: it adds diagnostics, never mutates
// CheckResult. It runs after the main typing pass so cr.TypeOf,
// cr.Refs, and cr.Symbols are populated.
func (c *checker) checkRules() {
	for _, d := range c.file.Decls {
		c.ruleDecl(d)
	}
	c.ruleBareUnionVariant(c.file)
	c.ruleReleasableSet() // R-15-WITH-25 (#681)
	c.ruleOwningUnion()   // R-15-WITH-26, R-15-WITH-33 (#1932)
}

// ruleDecl dispatches per-decl rules and recurses into containers.
func (c *checker) ruleDecl(n parse.Node) {
	switch d := n.(type) {
	case *parse.TypeDecl:
		c.ruleIdentTypeCase(d.Name)
		c.ruleRealBoundNotReal(d)
		c.ruleEnumDecl(d)    // R-02-GLYPH-1, R-02-CODE-1, R-02-EXCEPT-1 (#431)
		c.ruleRangeExcept(d) // R-02-EXCEPT-1, -3 (#431)
		c.ruleSubsetCodeBounds(d) // R-02-SUBSET-4
		if d.Body != nil {
			// `type Keys is BoundedSet(Boolean, 8)`: a named collection
			// type has the element rule of its declaration (FX7 sweep).
			c.ruleKeyNotOrdered(d.Body, d.Span) // R-07-COLL-KEY-1
		}
	case *parse.SubtypeDecl:
		c.ruleIdentTypeCase(d.Name)
		c.ruleRealBoundNotReal(d)
		c.ruleIntegralRangeBase(d) // R-02-COUNT-15 (#431)
		c.ruleRangeExcept(d)       // R-02-EXCEPT-3 (#431)
	case *parse.GroupDecl:
		c.ruleIdentTypeCase(d.Name)
		c.ruleTypeParamNames(d.Params)
		c.ruleGroupDerives(d)
		c.ruleGroupReleasableMember(d)
		c.ruleIntLitInGroupFieldDefaults(d)
		for _, f := range d.Fields {
			c.ruleIdentCase(f.Name)
			c.ruleSingleCharName(f.Name, "field")
			c.ruleCountStorage(f.Typ, "field "+f.Name.Name)
			c.ruleIntegralStorage(f.Typ, "field "+f.Name.Name)
			c.ruleAnonymousRange(f.Typ, "field "+f.Name.Name)
			if f.Typ != nil {
				c.ruleKeyNotOrdered(f.Typ, parse.NodeSpan(f.Typ)) // R-07-COLL-KEY-1 (#931)
			}
		}
	case *parse.ClassDecl:
		c.ruleIdentTypeCase(d.Name)
		c.ruleTypeParamNames(d.Params)
		c.ruleClassContract(d)
		c.ruleDiamond(d)
		c.ruleClassInheritance(d)
		saved := c.scope
		if s, ok := c.cr.Scopes[d]; ok && s != nil {
			c.scope = s
		}
		c.ruleClassConstructors(d)  // R-07-CTOR-5, R-07-TEMPLATE-3 (#434)
		c.ruleClassPrivateShadow(d) // R-07-STRUCT-9 (#434)
		c.ruleClassPublicData(d)    // R-07-STRUCT-10 (#1006)
		// Class-body bodyless functions are constructors / field
		// accessors synthesised by the lowerer; exempt them from the
		// #205 bodyless-form rule (brief 80).
		savedInClass := c.inClass
		c.inClass = true
		for _, m := range d.Public {
			c.ruleDecl(m)
		}
		for _, m := range d.Private {
			c.ruleDecl(m)
		}
		c.inClass = savedInClass
		c.scope = saved
	case *parse.ContractDecl:
		c.ruleIdentTypeCase(d.Name)
		c.ruleDefaultScope(d)
		c.ruleComposeCollision(d)
	case *parse.PackageDecl:
		// in the package's own scope, as checkDecl checks it: a rule that
		// looks a name up (a slot's `panics` list naming the package's own
		// payload type, R-11-SEPARATE-3) sees the package's declarations
		saved := c.scope
		if s := c.cr.Scopes[d]; s != nil {
			c.scope = s
		}
		for _, m := range d.Decls {
			c.ruleDecl(m)
		}
		c.scope = saved
	case *parse.GatewayDecl:
		c.ruleExternalSignatures(d)    // finding #421
		c.ruleShortExternalProvided(d) // finding #708
		// Bodied gateway functions — provider gateways (finding #210),
		// ordinary gateways and §16.8 C-export bodies (finding #598) — get
		// the same per-function rule pass as any function.
		for _, m := range d.Decls {
			if fd, ok := m.(*parse.FunctionDecl); ok && gatewaySourceFunction(fd) {
				c.ruleDecl(fd)
			}
		}
		// The rule pass above already records reassigned locals; the
		// gateway walk (callback branch, #600) is idempotent and kept as a
		// belt-and-braces guard for finding #241's shape in gateway bodies.
		c.markGatewayReassignedLocals(d)
	case *parse.FunctionDecl:
		if d.Ctor == nil { // a constructor's internal name is not a user name
			c.ruleIdentCase(d.Name)
			c.ruleSingleCharName(d.Name, "function")
		}
		c.ruleFunctionContract(d)
		c.ruleHandwrittenFreeComparison(d) // R-06-HASH-5 (#627)
		if c.nestedDepth == 0 {
			// Covers every nested function inside d, at any depth.
			c.ruleNestedFunctions(d)
			c.rulePipelineClass(d)
			c.ruleReleasableOwnership(d) // findings #428, #485
		}
		c.ruleBodylessForm(d)
		c.checkTypeParamClauses(d) // R-11-TYPEPARAM-5
		c.rulePanicsClause(d) // R-11-SEPARATE-3/-4, R-12-IMPL-8
		c.ruleIntrinsicInPackage(d)
		c.ruleIntLitInParamDefaults(d)
		for _, p := range d.Params {
			c.ruleIdentCase(p.Name)
			if p.Name.Name == "l" || p.Name.Name == "I" || p.Name.Name == "O" {
				c.ruleSingleCharName(p.Name, "parameter") // R-01-SHORT_NAME-2
			}
			// R-11-NODEFAULT-1 (finding #435): a parameter has no default;
			// a shorter call is an overload that calls the fuller one.
			if p.Default != nil && !c.inRuntimeUnit() {
				c.errorf(parse.NodeSpan(p.Default), "E_FUNCTION_FORM",
					"parameter %q has a default value: Brava has no parameter defaults; write an overload that calls this one (R-11-NODEFAULT-1)",
					p.Name.Name)
			}
			c.ruleCountStorage(p.Typ, "parameter "+p.Name.Name)
			c.ruleAnonymousRange(p.Typ, "parameter "+p.Name.Name)
			if p.Typ != nil {
				c.ruleKeyNotOrdered(p.Typ, parse.NodeSpan(p.Typ)) // R-07-COLL-KEY-1 (#931)
			}
		}
		for _, r := range d.Returns {
			c.ruleCountStorage(r, "function "+d.Name.Name+" return type")
			c.ruleAnonymousRange(r, "function "+d.Name.Name+" return type")
			if r != nil {
				c.ruleKeyNotOrdered(r, parse.NodeSpan(r)) // R-07-COLL-KEY-1 (#931)
			}
		}
		for _, l := range d.Locals {
			c.ruleDecl(l)
		}
		// Track the current function so ruleIntLitInReturn (and any
		// future return-type-aware rule) can see the declared
		// Returns list during the rule-pass walk of the body. The
		// main checker pass sets currentFn while typing the body,
		// but the rule pass runs separately and needs its own
		// save/restore so nested function decls inside class
		// bodies / package decls don't leak state.
		savedFn := c.currentFn
		c.currentFn = d
		// Finding #243: a function body starts outside any loop. Reset
		// the loop-depth counter (and restore it after) so an `exit
		// when` / `next when` in a nested function defined inside a loop
		// is correctly judged against its own (empty) loop context.
		savedDepth := c.loopDepth
		c.loopDepth = 0
		c.pushNarrowLayer()
		c.ruleBlock(d.Body)
		c.popNarrowLayer()
		c.ruleMutableDiscipline(d)
		c.ruleMutableLoans(d)
		c.ruleLoanHandles(d)
		c.rulePositions(d)
		c.loopDepth = savedDepth
		c.currentFn = savedFn
	case *parse.TypedVarDecl:
		c.ruleIdentCase(d.Name)
		c.ruleSingleCharName(d.Name, "variable")
		c.ruleCountStorage(d.Typ, "variable "+d.Name.Name)
		c.ruleIntegralStorage(d.Typ, "variable "+d.Name.Name)
		c.ruleAnonymousRange(d.Typ, "variable "+d.Name.Name)
		c.ruleNoneContext(d.Typ, d.Init)
		c.ruleLazyIndexAssign(d.Typ, d.Init, c.declaredTypeOf(d))
		c.ruleRedundantMaterialiser(d.Typ, d.Init)
		c.ruleRetroactive(d.Typ, d.Span)
		c.ruleHashFieldsUseSite(d.Typ, d.Span)
		c.ruleMapLiteralKeyRange(d.Typ, d.Init)
		c.ruleApproxMapKey(d.Typ, d.Span)
		c.ruleKeyNotOrdered(d.Typ, d.Span)
		c.ruleApproxConversion(d.Typ, d.Init, d.Span)
		c.ruleIntLitInTypedDecl(d.Typ, d.Init, "initialiser of "+d.Name.Name)
		c.ruleSingleBindOfMulti(d.Init)
		c.ruleParserLocalConst(d)                                        // R-17-PARSE-18, R-17-PARSE-24 (#490)
		c.ruleParserBuildBinding(d.Typ, d.Init, "variable "+d.Name.Name, c.declaredTypeOf(d)) // R-17-PARSE-24 (#542)
		// R-08-CHECK-2 (#536): an unguarded @T is not a T.
		c.ruleRefBind(d.Init, c.declaredTypeOf(d), "variable "+lit(d.Name.Name))
		c.ruleExpr(d.Init)
	case *parse.MutableVarDecl:
		c.ruleIdentCase(d.Name)
		c.ruleSingleCharName(d.Name, "variable")
		c.ruleCountStorage(d.Typ, "variable "+d.Name.Name)
		c.ruleIntegralStorage(d.Typ, "variable "+d.Name.Name)
		c.ruleAnonymousRange(d.Typ, "variable "+d.Name.Name)
		c.ruleNoneContext(d.Typ, d.Init)
		c.ruleLazyIndexAssign(d.Typ, d.Init, c.declaredTypeOf(d))
		c.ruleRedundantMaterialiser(d.Typ, d.Init)
		c.ruleRetroactive(d.Typ, d.Span)
		c.ruleHashFieldsUseSite(d.Typ, d.Span)
		c.ruleMapLiteralKeyRange(d.Typ, d.Init)
		c.ruleApproxMapKey(d.Typ, d.Span)
		c.ruleKeyNotOrdered(d.Typ, d.Span)
		c.ruleApproxConversion(d.Typ, d.Init, d.Span)
		c.ruleIntLitInTypedDecl(d.Typ, d.Init, "initialiser of "+d.Name.Name)
		c.ruleSingleBindOfMulti(d.Init)
		c.ruleParserBuildBinding(d.Typ, d.Init, "variable "+d.Name.Name, c.declaredTypeOf(d)) // R-17-PARSE-24 (#542)
		// R-08-CHECK-2 (#536): an unguarded @T is not a T.
		c.ruleRefBind(d.Init, c.declaredTypeOf(d), "variable "+lit(d.Name.Name))
		c.ruleExpr(d.Init)
	case *parse.ConstDecl:
		c.ruleIdentCase(d.Name)
		c.ruleSingleCharName(d.Name, "constant")
		c.ruleIntegralStorage(d.Typ, "constant "+d.Name.Name)
		c.ruleNoneContext(d.Typ, d.Init)
		c.ruleParseCaptureDuplicate(d)
		c.ruleParserBuildBinding(d.Typ, d.Init, "constant "+d.Name.Name, c.declaredTypeOf(d)) // R-17-PARSE-24 (#542)
		c.ruleReleasableConst(d)                                         // R-12-CONST-9, finding #428
		c.ruleIntLitInTypedDecl(d.Typ, d.Init, "initialiser of "+d.Name.Name)
		c.ruleExpr(d.Init)
	}
}

// ruleBlock applies rules to every statement in a block.
func (c *checker) ruleBlock(b *parse.Block) {
	if b == nil {
		return
	}
	// A block is a narrowing scope: a guard that narrows the rest of the
	// block (an early exit, R-08-CHECK-4) ends with it.
	c.pushNarrowLayer()
	for _, s := range b.Stmts {
		c.ruleStmt(s)
	}
	c.popNarrowLayer()
}
