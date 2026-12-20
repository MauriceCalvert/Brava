package check

import "bravac/parse"

// foldConstInits (finding #57 M4) attempts compile-time evaluation of
// every package-level ConstDecl initialiser via cteInterpret. The
// interpreter (cte_interpreter.go, built up over M1–M3) handles the
// pure closed-form subset of Brava expressions; anything outside that
// subset surfaces as cteUnsupported and the wire-in silently falls
// back to runtime initialisation (preserving the existing corpus
// behaviour, which the M4 success criterion requires).
//
// The only failure mode that escalates to a diagnostic is
// cteStepLimit: spec §12.9.1 R-12-CONST-5 mandates that an
// infinite-loop pure function appearing in a constant initialiser
// abort compile with an E_CTE_STEP_LIMIT diagnostic naming the
// offending function and the step cap. Default cap is
// defaultCTEStepLimit (10_000_000 operations per spec §12.9.1
// recommendation); a build-manifest override (`cte_step_limit`
// key) is reserved for a follow-up brief — the current compiler
// has no manifest file surface for the resolver to read, so M4
// hard-wires the default and exposes the constant for tests.
//
// A folded value is kept on cr (CheckResult.cteFolded); StaticConst
// converts it to the static data the backend emits (finding #1090).
func (c *checker) foldConstInits() {
	c.registerFuncOwners()
	for _, d := range c.file.Decls {
		switch n := d.(type) {
		case *parse.PackageDecl:
			for _, m := range n.Decls {
				if cd, ok := m.(*parse.ConstDecl); ok {
					c.foldOneConstInit(cd)
				}
			}
		case *parse.GatewayDecl:
			// a gateway body's constants are package constants like any
			// other (R-16-DEF-2, R-12-CONST-11): evaluated at compile time
			for _, m := range n.Decls {
				if cd, ok := m.(*parse.ConstDecl); ok {
					c.foldOneConstInit(cd)
				}
			}
		case *parse.ConstDecl:
			c.foldOneConstInit(n)
		}
	}
	c.reportUnevaluatedConsts()
}

func (c *checker) foldOneConstInit(cd *parse.ConstDecl) {
	if cd == nil || cd.Init == nil {
		return
	}
	if _, done := c.cr.cteFolded[cd]; done {
		return // folded already, as another constant's operand
	}
	// R-12-CONST-7 clause (b): a non-zero CTEStepLimit (set by the bravac
	// `--cte-step-limit` flag) overrides the 10M default, so a fixture can
	// raise or lower the budget without driving 10M operations (#193).
	limit := defaultCTEStepLimit
	if c.cr.CTEStepLimit > 0 {
		limit = c.cr.CTEStepLimit
	}
	env := newCTEEnvWithLimit(c.cr, limit)
	allocLimit := defaultCTEAllocationLimit
	if c.cr.CTEAllocationLimit > 0 {
		allocLimit = c.cr.CTEAllocationLimit
	}
	env.state.allocLimit = allocLimit
	env.hintCall(cd.Init, c.declaredTypeOf(cd))
	v, err := cteInterpret(env, cd.Init)
	if err == nil {
		// R-12-CONST-6: the value is bound to the constant, so the
		// binding-time check of its declared type applies.
		v, err = cteBindCheck(v, c.declaredTypeOf(cd))
	}
	if err == nil {
		v, err = cteBuildParser(env, v, c.declaredTypeOf(cd))
	}
	if err == nil {
		// persisted: StaticConst converts it to static data (finding #1090)
		if c.cr.cteFolded == nil {
			c.cr.cteFolded = map[*parse.ConstDecl]cteValue{}
		}
		c.cr.cteFolded[cd] = v
		return
	}
	if err.kind != cteStepLimit && err.kind != ctePanic && err.kind != cteAllocLimit {
		if c.cr.cteFailed == nil {
			c.cr.cteFailed = map[*parse.ConstDecl]*cteError{}
		}
		c.cr.cteFailed[cd] = err
	}
	switch err.kind {
	case cteStepLimit:
		c.errorf(parse.NodeSpan(cd.Init), "E_CTE_STEP_LIMIT",
			"compile-time evaluation of %q exceeded step limit (%d operations). Possible infinite loop in initialiser.",
			cd.Name.Name, limit)
	case ctePanic:
		// R-12-CONST-8: a constant has a value or the program does not
		// build; nothing is deferred to run time.
		c.errorf(parse.NodeSpan(cd.Init), "E_CTE_PANIC",
			"evaluating constant %q panicked with %s: %s (R-12-CONST-8)",
			cd.Name.Name, err.panicType, err.msg)
	case cteAllocLimit:
		c.errorf(parse.NodeSpan(cd.Init), "E_CTE_ALLOCATION_LIMIT",
			"compile-time evaluation of %q created more than %d allocation units (R-12-CONST-10); "+
				"raise cte_allocation_limit in the build manifest if the table is legitimate",
			cd.Name.Name, allocLimit)
	}
}
