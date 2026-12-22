package check

import (
	"fmt"

	"bravac/diag"
	"bravac/parse"
	"bravac/scan"
)

// Check runs Pass 5: type checking, purity tracking, and panic
// inference. It reads the resolved scopes and symbols from cr and
// writes TypeOf / PurityOf / PanicOf. The AST itself is never
// mutated. Diagnostics accumulated during the pass are returned.
//
// This is a pragmatic first cut: it types literals, unary/binary
// operators on numeric and boolean operands, identifier references,
// and function calls. More sophisticated checks (contract
// satisfaction, overload resolution, generic instantiation) are
// added incrementally; the goal of this step is to produce a
// CheckResult sufficient for the lowering pass to operate on.
func Check(pkg *parse.Package, scope *Scope, cr *CheckResult) []diag.Diagnostic {
	return CheckWithOptions(pkg, scope, cr, false)
}

// CheckWithOptions is Check with the isStdlib flag. The §0.3.1 mutable
// linear discipline (finding #198 Half 2) is enforced only on user code:
// the performance-tuned stdlib (e.g. the FDLIBM math port) uses move-out
// returns and in-place mutable scratch that predate the enforcement and
// are semantically equivalent moves; grandfathering it avoids a stdlib
// rewrite outside #198's enforcement scope. The §0.3 immutability rules
// (Half 1) and every other check apply uniformly.
func CheckWithOptions(pkg *parse.Package, scope *Scope, cr *CheckResult, isStdlib bool) []diag.Diagnostic {
	cr.StandardLibrary = isStdlib
	f := pkg.Synthesize()
	BuildContractTable(f, scope, cr)
	c := &checker{file: f, cr: cr, scope: scope, isStdlib: isStdlib}
	c.bindLayouts() // §16.11: before the call typing reads TypeInfo.Layout
	for _, d := range f.Decls {
		c.checkDecl(d)
		c.checkMainShape(d)
	}
	// computePanic must precede the rule pass: ruleCaseStmt reads
	// cr.PanicOf to infer the panic-type union of a `try` block from
	// the call graph (finding #271). Its inputs (cr.TypeOf / cr.Refs)
	// are already populated by the checkDecl loop above.
	computePanic(c, f, cr)
	c.checkRules()
	c.finishConversions() // R-02-UNIT-10: every rule has seen the conversions' contexts
	c.attachUnitSymbols() // R-17-FORMAT-6: each formatted quantity's symbol
	c.checkSkeletons()
	c.checkOverloadSignatures()
	c.checkEnsureAttrs()
	c.checkPrivateShadow()
	c.checkSelfContainment()
	c.checkGroupInvariants()
	c.checkUnboundedInstantiation() // R-04-PARAM-4
	c.checkKeyConsistency()
	c.checkPositionEscape()
	c.computePurity()
	c.checkKeyImpure() // R-06-HASH-8, finding #1315
	c.checkDiscardedPureCalls()
	c.checkRequirePurity()
	c.checkFunctionEffects()
	c.checkConstructorArgs()
	c.checkConstInitPurity()
	c.checkConstRecursion()
	c.checkKernels() // §17.48, R-11-KERNEL-1..7: before the constants fold
	c.foldConstInits()
	c.checkPublicVariable()
	computeAlloc(c)
	computeReferences(c) // R-12-MULTIFILE-13: the interface's reference list
	c.recordRetention()    // R-00-MUTABLE-22: the interface's `retains` records
	c.recordOwned()        // finding #1277: the interface's `owns` records
	c.checkSteadyState()   // §14.5, R-14-NOALLOC-3, R-11-RECUR-2
	c.checkLibraryAxioms() // §14.6, R-14-NOAXIOM-2
	c.checkPanicSinkInvariants()
	c.checkRegisterReachable()
	c.checkPrivilegedIntrinsics()
	c.checkPanicToType()
	c.checkChannelScope()            // R-13-SCOPE-6, finding #1319
	c.checkGenericChannelInstances() // R-13-CLIFE-6
	c.checkGatewayDiscipline()       // §16, finding #438
	c.checkLayouts()                 // §16.11, finding #438
	c.checkLibraryRealNames()        // R-02-FLOAT-REAL-1, finding #596
	cr.MutableLoanRulesChecked = !isStdlib && !c.inRuntimeUnit() && !diag.HasErrors(c.diags)
	return attributeToMemberFiles(pkg, c.diags)
}

// checker holds Pass 5 state while walking the AST.
type checker struct {
	// narrowSeen: the expressions already refused as a wider value entering
	// a type parameter (R-02-CONV-7, #3496), each reported once
	narrowSeen map[parse.Expr]bool
	// mutRebindFrom: the `from` argument of a template constructor call
	// whose result is rebound to that same binding, `x = C(from x, …)`:
	// not another holder (R-00-MUTABLE-21 versus R-00-MUTABLE-18, finding
	// #2267), so its borrow is not an escape
	mutRebindFrom parse.Expr
	// mutRebindArgs: the arguments of `x = f(…, x, …)` that are the
	// rebound binding itself (selfRebindArgs, finding #2285)
	mutRebindArgs map[parse.Expr]bool
	// mapPartsChecked marks the Map literals whose keys and values were
	// bound to their slot's K and V (checkMapLiteralParts, #1147).
	mapPartsChecked map[*parse.CallExpr]bool
	// chanSites: the channel() element types of each function that
	// mention a type parameter, checked per instance at its calls
	// (R-13-CLIFE-6); concurrentBases: the Concurrent package's Sender
	// and Receiver generic bases.
	chanSites       map[*parse.FunctionDecl][]*TypeInfo
	concurrentBases map[*TypeInfo]string
	sharedEndBases  map[*TypeInfo]bool
	// constKeyDepth bounds constKey's fold through named constants.
	constKeyDepth int
	// ownFuncs: the unit's own function declarations (callsOwnFunction,
	// built on first use).
	ownFuncs    map[*parse.FunctionDecl]bool
	file        *parse.File
	nestedDecls map[*parse.FunctionDecl]bool // isNestedDecl's index of c.file
	cr          *CheckResult
	scope       *Scope
	currentFn   *parse.FunctionDecl
	// inClass marks that the rule-pass walk is inside a class body, so
	// the #205 bodyless-form rule exempts class constructors / field
	// accessors (synthesised by the lowerer) (brief 80).
	inClass bool
	// localTypes remembers the declared type of each local variable
	// declaration as the main pass resolves it, for the rule walk, whose
	// scope no longer holds the function's locals (finding #536).
	localTypes map[parse.Node]*TypeInfo
	// pqScan is the BoundedPriorityQueue analysis of the function whose
	// allocation sites are being scanned (bounded_pq.go, finding #1530).
	pqScan *PQAnalysis
	// caseResolved marks bare enumeration literals resolved by the
	// scrutinee of their `case` (R-02-ENUM-6, finding #431).
	caseResolved map[*parse.IdentExpr]bool
	// queryUseReported: calls ruleQueryUse rejected (one diagnostic each).
	queryUseReported map[*parse.CallExpr]bool
	// forIterCalls: calls that are a `for` loop's iterable, where a
	// multi-value yield is consumed (R-11-YIELD-2, ruleMultiYieldPlace).
	forIterCalls map[*parse.CallExpr]bool
	// loopDepth counts the enclosing loop bodies during the rule-pass
	// walk (incremented around every for/while/loop body). `exit when`
	// and `next when` are only meaningful inside a loop; at depth 0 they
	// are rejected (finding #243). Reset to 0 on entry to each function
	// body and restored on exit, so a nested function declared inside a
	// loop does not inherit the loop context.
	loopDepth int
	// nestedDepth counts the nested function declarations the rule pass
	// is inside (finding #322).
	nestedDepth int
	// isStdlib grandfathers the §0.3.1 mutable linear discipline
	// (finding #198 Half 2) out of stdlib compilation — see
	// CheckWithOptions.
	isStdlib bool
	// slotSyms: the `is separate` slots retentionCallee met, with their
	// symbols (their parameter types decide retention, #1286).
	slotSyms map[*parse.FunctionDecl]*Symbol
	// retainMemo stores retention while checking a function's unit.
	retainMemo map[retainKey]retentionFact
	// retainCycle is the retention fixpoint over recursion cycles in progress.
	retainCycle retentionCycle
	// ownedCur is rule P's fixpoint in progress (recordOwned): per
	// function of the unit, which parameters are owned so far.
	ownedCur map[*parse.FunctionDecl][]bool
	// ownedGeneric: the members of the unit's generic classes (recordOwned)
	ownedGeneric map[*parse.FunctionDecl]bool
	// borrowFn is the function ruleMutableDiscipline walks: a borrow of a
	// `mutable` binding by a call through one of its own function
	// parameters is checked at its call sites (finding #2286).
	borrowFn *parse.FunctionDecl
	// borrowDeps holds, per function of the unit, the borrows its body
	// makes through its function parameters (borrowDependencies; nil
	// until computed).
	borrowDeps map[*parse.FunctionDecl][]RetentionDependency
	// declSymMemo caches declSymbol: per function, each local name's
	// Symbol through its first reference (one walk of the body).
	declSymMemo map[*parse.FunctionDecl]map[string]*Symbol
	diags       []diag.Diagnostic
	narrow      narrowState
	// calleeMembers marks the `x.f` of a call `x.f(...)` (a method or
	// UFCS call, not a field read) for the rule walk.
	calleeMembers map[*parse.MemberExpr]bool
	// optionalOperands marks an identifier that reads a `@T` as the
	// optional itself where a guard narrows it: the operand of a `x?`
	// test or a `x?.f` safe navigation, an assignment target, a
	// `mutable` argument (narrowedRead).
	optionalOperands map[*parse.IdentExpr]bool
	typingContract   bool
	// caseNarrow re-types a case subject inside a `when` arm naming one
	// member of a union of existing types (R-05-NARROW-2) during the
	// type pass, so the arm's reads see the member type.
	caseNarrow map[*Symbol]*TypeInfo
	// payloadNarrow: a handler payload's group or class inside a `when G`
	// arm of a case over it, for its field reads (pushPayloadNarrow)
	payloadNarrow map[*Symbol]*TypeInfo
	// variantArm names the variant a `when` arm of a case over a union
	// of variants narrows its subject to, while the narrowing holds
	// (R-05-NARROW-3; rule pass).
	variantArm map[*Symbol][]string
	// elemFieldIdents types a bare name in a Query combinator argument
	// that names a field of the element type (R-09-QUERY-2): the field's
	// type, ahead of any same-named declaration in scope.
	elemFieldIdents map[*parse.IdentExpr]*TypeInfo
	// queryDepth counts the Query combinator calls whose arguments are
	// being checked; the outermost one runs ruleQueryBareNames.
	queryDepth int

	// deltaConvArg records BinaryExpr nodes that sit as the immediate
	// single argument of a delta-typed conversion call (Currency(a*b),
	// Voltage(x/y), etc.). Populated by the CallExpr rule pass and
	// consulted by the M3 B-strict rule (ruleDeltaBinaryPrecision)
	// when deciding whether `delta * delta` / `delta / delta` is
	// permitted. See finding #52 plan §M3.
	deltaConvArg map[*parse.BinaryExpr]bool
	// handwrittenSeen records functions already reported under
	// R-06-HASH-5 (class-member and free-function arms).
	handwrittenSeen map[*parse.FunctionDecl]bool

	// resOf: the resource-class panic summaries of the file's functions,
	// computed by computeResourcePanics before the rule pass (finding
	// #487).
	resOf map[*parse.FunctionDecl]resSet
	// allocSites / allocFacts: each function's classified allocation
	// sites and its summary (computeAlloc, alloc.go).
	allocSites map[*parse.FunctionDecl][]allocSite
	allocFacts map[*parse.FunctionDecl]*AllocFact
	// allocMembers indexes this package's operator and contract-member
	// functions by the type of their first parameter (finding #593).
	allocMembers map[string][]*parse.FunctionDecl
	// panicFns: the file's functions in declaration order, as computePanic
	// summarised them — the reach of a call through a function value
	// (finding #503).
	panicFns []*parse.FunctionDecl
	// panicOwn / panicDeps: each file function's own payload set and the
	// function-typed parameters it calls (parametric edges,
	// R-00-PURITY-5), from computePanic; sitePanicTypes substitutes the
	// arguments of a call.
	panicOwn map[*parse.FunctionDecl]*panicSet
	// fnBindings: values bound to function-typed slots, checked by
	// checkFunctionEffects (R-11-FNTYPE-2).
	fnBindings []fnBinding
	// iterSlotAdvances: the value being checked is handed to a Core
	// operation that advances it at the call (R-06-ITER-EFFECT-1).
	iterSlotAdvances bool
	panicDeps        map[*parse.FunctionDecl]map[int]bool
	// unitMemo: the unit of each expression the unit checks judged;
	// unitReported: the unit diagnostics already emitted (unit_expr.go).
	unitMemo     map[parse.Expr]unitInfo
	unitReported map[string]bool
	// genericSigs: each function's type parameters and their units in its
	// body; genericCalls: what each call to a generic function binds them
	// to (unit_generic.go, R-11-TYPEPARAM-5).
	genericSigs  map[*parse.FunctionDecl]*genericSig
	genericCalls map[*parse.CallExpr]*genericCall
}

// checkMainShape enforces the parameter clause of R-14-MAIN-1 (§14.1):
// a top-level entry-point function named `main` takes no parameters.
// Only top-level FunctionDecls are checked (the loop in Check walks
// f.Decls), so a class method or package function incidentally named
// `main` is unaffected. Emits E_MAIN.
//
// The return clause ("nothing or a Count exit code") is intentionally
// not enforced here: the canonical exit-code return is a bounded Count
// *subtype* (e.g. `ExitCode is 0..255`, R-14-MAIN-3) because the
// user-storable rule rejects a bare `Count` return, so the admissible
// set is "no return, or any integer-range/Count return" — too broad to
// gate without false-positives on the legitimate subtype form.
func (c *checker) checkMainShape(d parse.Node) {
	fd, ok := d.(*parse.FunctionDecl)
	if !ok || fd.Name.Name != "main" {
		return
	}
	if len(fd.Params) != 0 {
		c.errorf(parse.NodeSpan(fd), "E_MAIN",
			"main takes no parameters (R-14-MAIN-1)")
	}
}

func (c *checker) errorf(span diag.Span, code, format string, args ...any) {
	c.diags = append(c.diags, diag.Diagnostic{
		File:     c.file.Name,
		Span:     span,
		Severity: diag.Error,
		Code:     code,
		Message:  fmt.Sprintf(format, args...),
	})
}

// checkDecl dispatches on a declaration kind and walks its body.
func (c *checker) checkDecl(n parse.Node) {
	switch d := n.(type) {
	case *parse.FunctionDecl:
		c.checkFunction(d)
	case *parse.ClassDecl:
		for _, m := range d.Public {
			c.checkDecl(m)
		}
		for _, m := range d.Private {
			c.checkDecl(m)
		}
	case *parse.PackageDecl:
		// a package's declarations are checked in the package's own scope
		// (its `use`d packages: a constant's initialiser resolves a
		// method-form call `XML_NAME.capture("name")` there, as a
		// function body of the package does)
		saved := c.scope
		if s := c.cr.Scopes[d]; s != nil {
			c.scope = s
		}
		for _, m := range d.Decls {
			c.checkDecl(m)
		}
		c.scope = saved
	case *parse.GatewayDecl:
		// Bodied gateway functions — provider gateways (finding #210) and
		// ordinary gateways (§16.2, finding #497) — are type-checked like
		// ordinary functions; their bodies were resolved in the gateway's
		// inner scope.
		saved := c.scope
		if s := c.cr.Scopes[d]; s != nil {
			c.scope = s
		}
		for _, m := range d.Decls {
			if fd, ok := m.(*parse.FunctionDecl); ok && gatewaySourceFunction(fd) {
				c.checkFunction(fd)
			}
			if cd, ok := m.(*parse.ConstDecl); ok {
				c.checkDecl(cd) // gateway constants (§16.2)
			}
		}
		c.scope = saved
	case *parse.ConstDecl:
		if d.Init != nil {
			c.checkInitExpecting(d.Init, c.declaredTypeOf(d))
			if d.Typ != nil {
				c.checkBinding(d.Init, c.declaredTypeOf(d),
					fmt.Sprintf("constant %q", d.Name.Name))
			}
			// Named number (finding #232): with no declared type, adopt the
			// initialiser's checked type as the constant's carrier so a
			// later named number composed from it (`MB = KB * KB`) and any
			// type-driven use see a numeric type. Set here, in the check
			// pass, because TypeOf is only populated now; decls are checked
			// in source order, so a referenced named number is already
			// typed when its dependant is reached.
			if d.Typ == nil {
				if sym := c.cr.Symbols[d]; sym != nil {
					sym.Type = c.cr.TypeOf[d.Init]
				}
			}
		}
	case *parse.TypedVarDecl:
		if d.Init != nil {
			c.checkInitExpecting(d.Init, c.declaredTypeOf(d))
			c.checkBinding(d.Init, c.declaredTypeOf(d), fmt.Sprintf("variable %q", d.Name.Name))
		}
	case *parse.MutableVarDecl:
		if d.Init != nil {
			c.checkInitExpecting(d.Init, c.declaredTypeOf(d))
			c.checkBinding(d.Init, c.declaredTypeOf(d), fmt.Sprintf("variable %q", d.Name.Name))
		}
	}
}

// declaredTypeOf returns the resolved declared type of a const / var
// declaration node, or nil if no symbol/type was recorded. The
// resolver records cr.Symbols[decl] for declaration-level const/var
// nodes and for statement-level MutableVarDecls, but NOT for
// statement-level (function-local) TypedVarDecls — those are only
// Define'd in the enclosing block scope (check/resolve.go), so fall
// back to a name lookup in the current scope for them.
func (c *checker) declaredTypeOf(decl parse.Node) *TypeInfo {
	if sym := c.cr.Symbols[decl]; sym != nil {
		return sym.Type
	}
	if t, ok := c.localTypes[decl]; ok {
		return t
	}
	var name string
	switch d := decl.(type) {
	case *parse.TypedVarDecl:
		name = d.Name.Name
	case *parse.MutableVarDecl:
		name = d.Name.Name
	default:
		return nil
	}
	sym := c.scope.Lookup(name)
	if sym == nil {
		return nil
	}
	if c.localTypes == nil {
		c.localTypes = map[parse.Node]*TypeInfo{}
	}
	c.localTypes[decl] = sym.Type
	return sym.Type
}

// checkFunction walks a function body. The function scope must already
// have been built by the resolver; we use it as the lookup environment.
// The currentFn field lets return-statement checking see the declared
// return types of the enclosing function.
func (c *checker) checkFunction(fd *parse.FunctionDecl) {
	saved := c.scope
	savedFn := c.currentFn
	if s, ok := c.cr.Scopes[fd]; ok && s != nil {
		c.scope = s
	}
	c.currentFn = fd
	defer func() {
		c.scope = saved
		c.currentFn = savedFn
	}()
	for _, local := range fd.Locals {
		c.checkDecl(local)
	}
	if fd.Body != nil {
		c.checkBlock(fd.Body)
	}
	c.recordInstTypes(fd)
	c.ruleReturnPath(fd) // finding #419, R-11-RETPATH-1
	// Type the contracts, which the lowerer checks at run time
	// (finding #426), so their integer arithmetic gets the exact-width
	// lowering its operands' declared ranges call for (finding #506: an
	// identity over Bits.Word64 results). Typing only: the contract rules
	// that govern contract clauses run elsewhere, so diagnostics raised
	// while typing them here are dropped.
	if fd.Body != nil {
		mark := len(c.diags)
		savedContract := c.typingContract
		c.typingContract = true
		for _, e := range fd.Requires {
			c.checkExpr(e)
		}
		for _, e := range fd.Ensures {
			c.checkExpr(e)
		}
		c.typingContract = savedContract
		c.diags = c.diags[:mark]
	}
}

// checkBlock walks every statement in a block.
func (c *checker) checkBlock(b *parse.Block) {
	if b == nil {
		return
	}
	saved := c.scope
	if s, ok := c.cr.Scopes[b]; ok && s != nil {
		c.scope = s
	}
	defer func() { c.scope = saved }()
	// A block is a narrowing scope, as in ruleBlock: a guard that narrows
	// the rest of the block (an early exit, R-08-CHECK-4) ends with it.
	c.pushNarrowLayer()
	defer c.popNarrowLayer()
	for _, s := range b.Stmts {
		c.checkStmt(s)
	}
}

// checkStmt walks one statement, typing any expressions it contains.
func (c *checker) checkStmt(s parse.Stmt) {
	switch st := s.(type) {
	case *parse.NameBindStmt:
		// The target of an assignment keeps its declared type inside a
		// `when` arm that narrows it (R-05-NARROW-2 narrows reads).
		restore := c.suspendCaseNarrow(st.LHS)
		c.markOptionalOperand(st.LHS) // the target keeps `@T`
		lt := c.checkExpr(st.LHS)
		restore()
		rt := c.checkExpr(st.RHS)
		if id, ok := st.LHS.(*parse.IdentExpr); ok && id.Name.Name == "_" && rt == typeMap {
			c.inferDiscardedMap(st.RHS)
		}
		c.checkBinding(st.RHS, lt, "assignment")
		// R-08-CHECK-7 (#1304): a rebinding ends the presence facts about
		// the target unless the assigned value is proven present.
		_ = rt
		c.rebindNarrowing(st.LHS, st.RHS)
		if ix, ok := st.LHS.(*parse.IndexExpr); ok {
			c.checkSubscriptStore(ix, st.RHS, lt) // finding #561
		}
	case *parse.CompoundAssignStmt:
		c.markOptionalOperand(st.LHS)
		c.checkExpr(st.LHS)
		c.checkExpr(st.RHS)
	case *parse.DestructureStmt:
		c.checkExpr(st.RHS)
		c.checkChannelEnds(st)
		c.checkDestructureResults(st) // R-11-RET-4 (#1123)
	case *parse.IfStmt:
		c.checkIfStmtNarrowing(st) // R-08-CHECK-2..-6 (#538, #539)
		c.ruleIfChain(st)
	case *parse.CaseStmt:
		subj := c.checkExpr(st.Subject)
		for _, w := range st.Whens {
			for _, v := range w.Pattern.Values {
				c.resolveCaseLiteral(v, subj) // R-02-ENUM-6 (#431)
				c.markCaseLiteral(v)          // R-05-DISPATCH-3
				c.checkExpr(v)
				c.typeCaseGlyph(v, subj) // R-02-GLYPH-4: `when "A"` is the subject's member
			}
			restore := c.pushCaseNarrow(st.Subject, w.Pattern)
			c.checkBlock(w.Body)
			restore()
		}
	case *parse.LoopStmt:
		c.checkBlock(st.Body)
	case *parse.WhileStmt:
		c.checkExpr(st.Cond)
		c.checkInvariants(st.Invariants)
		c.checkBlock(st.Body)
	case *parse.ForStmt:
		iterTy := c.checkExpr(st.Iter)
		if st.Step != nil {
			c.checkExpr(st.Step)
		}
		// Finding #261: type the loop variable(s) from the iterable's
		// element so body references carry the element type. Most element
		// types format from their LLVM value alone (toStringCall), but a
		// `delta` element needs its TkDecimal type (with DecScale) for the
		// f-string fixed-point path — without it `for m in List(Money)`
		// formatted m through the i128 generic path, which has no i128 case
		// and dropped to a null string, crashing on print.
		c.bindForLoopVarTypes(st, iterTy)
		c.checkInvariants(st.Invariants)
		c.checkBlock(st.Body)
	case *parse.ReturnStmt:
		for i, v := range st.Values {
			c.checkExpr(v)
			// Finding #314: a delta-typed return position gives its
			// literal operands the delta context, mirroring
			// checkInitExpecting for declarations — `return 2.0 ** 3`
			// from a Money-returning function lowers its base as the
			// scaled i128, exactly like the module-const form.
			if c.currentFn != nil && i < len(c.currentFn.Returns) {
				rt := c.lookupTypeExprName(c.currentFn.Returns[i])
				if rt != nil && rt.Kind == TkDecimal {
					c.propagateDeltaLiteral(v, rt)
				}
				// Finding #320: `return 0.10` from an @Money-returning
				// function — the implicit promotion's literal takes the
				// element's delta context.
				if rt != nil && rt.Kind == TkRef &&
					rt.Elem != nil && rt.Elem.Kind == TkDecimal {
					c.propagateDeltaLiteral(v, rt.Elem)
				}
				// Finding #1473: a collection constructor returned from a
				// function takes the result type as its context, as a
				// declaration's initialiser does (`return List(1.25, NONE)`
				// of a List(@Money)).
				if fs := c.cr.Symbols[c.currentFn]; fs != nil && fs.Type != nil &&
					i < len(fs.Type.Returns) && fs.Type.Returns[i] != nil && (isCollLiteral(v) || isConcat(v)) {
					c.propagateDeltaCollectionLiteral(v, fs.Type.Returns[i])
				}
			}
		}
		c.checkReturnAgainstSignature(st)
		c.checkReturnBindings(st)
		c.checkForwardedResults(st) // R-11-RET-3 (#1123)
	case *parse.YieldStmt:
		c.checkYieldValues(st)
	case *parse.YieldFromStmt:
		c.checkExpr(st.Iter)
	case *parse.PanicStmt:
		c.checkExpr(st.Value)
	case *parse.AssertStmt:
		c.checkExpr(st.Cond)
		if st.Message != nil {
			c.checkExpr(st.Message)
		}
	case *parse.ExitWhenStmt:
		if st.Cond != nil {
			c.checkExpr(st.Cond)
			c.narrowAfterLeave(st.Cond, st.Span.End)
		}
	case *parse.NextWhenStmt:
		if st.Cond != nil {
			c.checkExpr(st.Cond)
			c.narrowAfterLeave(st.Cond, st.Span.End)
		}
	case *parse.TryStmt:
		c.checkBlock(st.Body)
		c.checkBlock(st.Handler)
	case *parse.WithStmt:
		for _, b := range st.Bindings {
			if b.Pack != nil {
				// several results of one call (R-15-WITH-31): checked as a
				// destructuring of it (one target per result, channel ends)
				c.checkExpr(b.Init)
				c.checkChannelEnds(b.Pack)
				c.checkDestructureResults(b.Pack)
				continue
			}
			var declared *TypeInfo
			if b.Typ != nil {
				if s := c.cr.Scopes[st]; s != nil {
					if sym := s.Lookup(b.Name.Name); sym != nil {
						declared = sym.Type
					}
				}
			}
			if st.Fail != nil {
				c.checkWithFail(st, b, declared)
				continue
			}
			c.checkInitExpecting(b.Init, declared)
			if declared != nil {
				// a `with` binding is a binding site like a declaration's
				// (R-02-CONV-1, R-15-WITH-3)
				c.checkBinding(b.Init, declared, fmt.Sprintf("with binding %q", b.Name.Name))
			}
		}
		c.checkBlock(st.Body)
		if st.Fail != nil {
			c.checkBlock(st.Fail.Body)
		}
		if st.Handler != nil {
			c.checkBlock(st.Handler)
		}
	case *parse.SpawnStmt:
		c.checkBlock(st.Body)
	case *parse.SelectStmt:
		c.checkSelect(st)
	case *parse.ExprStmt:
		c.checkExpr(st.Expr)
	case *parse.NestedFuncStmt:
		if st.Decl != nil {
			c.checkFunction(st.Decl)
		}
	case *parse.TypedVarDecl:
		if st.Init != nil {
			c.checkInitExpecting(st.Init, c.declaredTypeOf(st))
			c.checkBinding(st.Init, c.declaredTypeOf(st), fmt.Sprintf("variable %q", st.Name.Name))
		}
	case *parse.MutableVarDecl:
		if st.Init != nil {
			c.checkInitExpecting(st.Init, c.declaredTypeOf(st))
			c.checkBinding(st.Init, c.declaredTypeOf(st), fmt.Sprintf("variable %q", st.Name.Name))
		}
	}
}

// checkExpr types one expression and records the result in TypeOf.
func (c *checker) checkExpr(e parse.Expr) *TypeInfo {
	if e == nil {
		return BadType
	}
	t := c.typeExpr(e)
	if t == nil || t.Kind == TkBad {
		if u := c.variantValueUnion(e); u != nil {
			t = u
		}
	}
	// A generic call types as its result with the type arguments its
	// arguments bind (`get(b)` on a Box(Small) is a Small, finding #526).
	if _, isCall := e.(*parse.CallExpr); isCall {
		t = c.instantiatedCallResult(e, t)
		t = c.approximateCallResult(e, t) // R-17-MATH-1 (#597)
		if q := c.quotientResult(e.(*parse.CallExpr)); q != nil && (t == nil || t.Kind == TkBad) {
			t = q
		}
		if r := c.mathOrderResult(e.(*parse.CallExpr)); r != nil && (t == nil || t.Kind == TkBad || mentionsTypeParam(t)) {
			t = r
		}
		if w := c.roundWideResult(e.(*parse.CallExpr)); w != nil && (t == nil || t.Kind == TkBad || t.Kind == TkIntegral || t.Kind == TkCountable) {
			t = w // round(x, mode) of a delta past the word (#1760)
		}
	}
	// A counterpart operation on a bounded collection keeps its bounded
	// type (R-17-BOUNDED-2, finding #530).
	switch e.(type) {
	case *parse.CallExpr, *parse.ConcatExpr:
		t = c.boundedCallResult(e, t)
	}
	t = c.stringCallResult(e, t)
	c.cr.TypeOf[e] = t
	if call, ok := e.(*parse.CallExpr); ok {
		c.recordLiteralArgs(call)
	}
	if call, ok := e.(*parse.CallExpr); ok && (t == nil || t.Kind == TkBad) && len(call.Args) == 1 {
		// the universe's `to_string(x)` is a String (R-03-FSTR-2), for
		// the ownership IR (ExprTypes); TypeOf stays as the lowerer reads it
		if id, ok := call.Func.(*parse.IdentExpr); ok && id.Name.Name == "to_string" {
			if sym := c.cr.Refs[id]; sym != nil && sym.Decl == nil {
				if c.cr.ExprTypes == nil {
					c.cr.ExprTypes = make(map[parse.Expr]*TypeInfo)
				}
				c.cr.ExprTypes[e] = typeString
			}
		}
	}
	if call, ok := e.(*parse.CallExpr); ok && (t == nil || t.Kind == TkBad) && len(call.Args) == 2 {
		// `get(xs, i)` of a List is an `@T` of its element (R-17-LIST,
		// #258: NONE outside 1..count)
		if id, ok := call.Func.(*parse.IdentExpr); ok && id.Name.Name == "get" {
			if lt := LibraryCollectionView(c.cr.TypeOf[call.Args[0].Value]); lt != nil && lt.Kind == TkSequence {
				if et := seqElementType(lt); et != nil && et.Kind != TkBad && et.Kind != TkTypeParam {
					if c.cr.ExprTypes == nil {
						c.cr.ExprTypes = make(map[parse.Expr]*TypeInfo)
					}
					c.cr.ExprTypes[e] = &TypeInfo{Kind: TkRef, Elem: et}
				}
			}
		}
	}
	if call, ok := e.(*parse.CallExpr); ok && (t == nil || t.Kind == TkBad) && len(call.Args) == 1 {
		// `first(xs)` / `last(xs)` of a List is an element of it
		if id, ok := call.Func.(*parse.IdentExpr); ok && (id.Name.Name == "first" || id.Name.Name == "last") {
			if lt := c.cr.TypeOf[call.Args[0].Value]; lt != nil && lt.Kind == TkSequence {
				if et := seqElementType(lt); et != nil && et.Kind != TkBad && et.Kind != TkTypeParam {
					if c.cr.ExprTypes == nil {
						c.cr.ExprTypes = make(map[parse.Expr]*TypeInfo)
					}
					c.cr.ExprTypes[e] = et
				}
			}
		}
	}
	if bin, ok := e.(*parse.BinaryExpr); ok && (bin.Op == scan.EQEQ || bin.Op == scan.SLASHEQ) {
		// `x == NONE`: the NONE is an `@T` of x's type
		c.recordNoneDest(bin.Right, c.cr.TypeOf[bin.Left])
		c.recordNoneDest(bin.Left, c.cr.TypeOf[bin.Right])
	}
	return t
}

// checkInitExpecting types an initializer expression, then propagates a
// declared delta (TkDecimal) type onto its literal operands. Without
// this, a contextless real literal types as the generic `typeReal`
// singleton and the LLVM backend lowers it as an IEEE double — so
// `a: Currency = 0.10` stored `a` as a double and `a + b == c` ran in
// binary floating point, breaking the exact-decimal identity guaranteed
// by R-00-DECIMAL-1 (finding #199). For any non-delta declared type the
// call is equivalent to checkExpr.
func (c *checker) checkInitExpecting(init parse.Expr, declared *TypeInfo) *TypeInfo {
	t := c.checkExpr(init)
	if declared != nil {
		c.markGlyphLiteral(init, declared) // R-02-GLYPH-4 (#431)
		t = c.cr.TypeOf[init]
	}
	if declared != nil && declared.Kind == TkDecimal {
		c.propagateDeltaLiteral(init, declared)
	}
	// Finding #320: an optional delta (`r: @Money = 0.10` — the
	// implicit T→@T promotion of a literal) gives the literal the
	// element's delta context, so the {i1, i128} box carries the
	// scaled value rather than a raw double.
	if declared != nil && declared.Kind == TkRef &&
		declared.Elem != nil && declared.Elem.Kind == TkDecimal {
		c.propagateDeltaLiteral(init, declared.Elem)
	}
	// Finding #312: a collection literal bound to a delta-element /
	// delta-key declared type gives its literal element/key arguments
	// the delta context, so construction stores the scaled-i128 slots
	// that the membership probes compare against (a contextless real
	// literal otherwise types as the generic double and the Set stored
	// IEEE bit patterns no probe ever matched).
	if declared != nil {
		c.propagateDeltaCollectionLiteral(init, declared)
	}
	return t
}

// deltaContext is the delta type a literal bound to a slot of type t takes
// its scale from: t itself for a delta, its element for an optional delta
// (`@Money`: the T -> @T promotion of a literal, finding #320), nil for any
// other type (finding #1473: a collection of optional deltas).
func deltaContext(t *TypeInfo) *TypeInfo {
	if t != nil && t.Kind == TkRef && t.Elem != nil {
		t = t.Elem
	}
	if t != nil && t.Kind == TkDecimal {
		return t
	}
	return nil
}

// propagateDeltaCollectionLiteral pushes a delta (TkDecimal) element /
// key / value type onto the literal arguments of a collection
// constructor call (`Set(0.10, 0.20)`, `List(1.5)`, `Map(0.10 = 1)`)
// bound to a declared collection type. Non-literal arguments are
// unaffected (propagateDeltaLiteral only rewrites literal leaves).
// Part of finding #312.
func (c *checker) propagateDeltaCollectionLiteral(init parse.Expr, declared *TypeInfo) {
	if cc, ok := init.(*parse.ConcatExpr); ok {
		// `List(1, 2) & List(3)` bound to a List(Byte): the declared type
		// is the context of both literal operands and of the join
		// (R-02-GLYPH-4, finding #2230).
		if declared.Kind == TkSequence && !IsText(declared) && knownSeqElem(declared) {
			c.adoptConcatContext(cc, declared)
		}
		return
	}
	call, ok := init.(*parse.CallExpr)
	if !ok {
		return
	}
	switch declared.Kind {
	case TkSequence, TkSet:
		// Record the resolved collection type on the constructor node
		// unconditionally (finding #317: the lowerer needs the KEY /
		// element flavour for Boolean / enum keys too, not just delta).
		c.adoptDeclaredCollectionType(call, declared)
		elem := declared.Elem
		if elem == nil && len(declared.Params) > 0 {
			elem = declared.Params[0]
		}
		for _, a := range call.Args {
			c.markSingleLiterals(a.Value, elem)
		}
		if dt := deltaContext(elem); dt != nil {
			for _, a := range call.Args {
				if !isBareIntLit(a.Value) { // NUMLIT_TYPE-6
					c.propagateDeltaLiteral(a.Value, dt)
				}
			}
		}
	case TkCollection:
		key := declared.Key
		val := declared.Value
		if key == nil && len(declared.Params) > 0 {
			key = declared.Params[0]
		}
		if val == nil && len(declared.Params) > 1 {
			val = declared.Params[1]
		}
		c.adoptDeclaredCollectionType(call, declared) // finding #317
		for _, a := range call.Args {
			if dt := deltaContext(key); dt != nil && a.KeyExpr != nil &&
				!isBareIntLit(a.KeyExpr) { // NUMLIT_TYPE-6
				c.propagateDeltaLiteral(a.KeyExpr, dt)
			}
			if dt := deltaContext(val); dt != nil && !isBareIntLit(a.Value) {
				c.propagateDeltaLiteral(a.Value, dt)
			}
		}
	}
}

// adoptDeclaredCollectionType records the resolved declared collection
// type on a constructor call node when the call's own checked type is
// the generic universe collection (Key/Elem unresolved). The lowerer's
// constructor arm reads cr.TypeOf[call] to discover the key/element
// flavour (e.g. a delta Map key must be scaled, not String-wrapped —
// finding #312); the SymType arm of typeExpr only ever yields the
// uninstantiated universe type.
func (c *checker) adoptDeclaredCollectionType(call *parse.CallExpr, declared *TypeInfo) {
	cur := c.cr.TypeOf[call]
	// A call whose type arguments are known and differ keeps its own
	// type, so the binding reports the mismatch (R-02-VAR-1, #540).
	if cur == nil || (cur.Kind == declared.Kind && c.collectionInstancesMatch(cur, declared)) {
		c.cr.TypeOf[call] = declared
	}
}

// propagateDeltaCallArgs gives delta (TkDecimal) context to literal
// arguments at user call boundaries — the two contexts the #199 fix
// did not reach:
//
//   - a USER FUNCTION call whose declared parameter type is delta
//     (finding #323: `mx_check(0.10, 0.20, 0.30)` lowered the literals
//     as doubles and the i128 argument coercion mangled them into a
//     RangeOverflow);
//   - a GROUP / CLASS CONSTRUCTOR argument whose field type is delta
//     (finding #324: `MxBox(a = 0.10)` was rejected E_TYPE
//     "expects Money, got Real").
//
// Named arguments match by name, positional by index. Non-literal
// arguments are unaffected (propagateDeltaLiteral rewrites literal
// leaves only).
func (c *checker) propagateDeltaCallArgs(x *parse.CallExpr) {
	id, ok := x.Func.(*parse.IdentExpr)
	if !ok {
		return
	}
	sym, ok := c.cr.Refs[id]
	if !ok || sym == nil {
		return
	}
	switch sym.Kind {
	case SymFunction:
		target := sym
		if ov, ok := c.cr.Overload[x]; ok && ov != nil {
			target = ov
		}
		fd, ok := target.Decl.(*parse.FunctionDecl)
		if !ok || fd == nil {
			return
		}
		byName := make(map[string]*parse.Parameter, len(fd.Params))
		for i := range fd.Params {
			byName[fd.Params[i].Name.Name] = &fd.Params[i]
		}
		for i, a := range x.Args {
			var pd *parse.Parameter
			if a.Name.Name != "" {
				pd = byName[a.Name.Name]
			} else if i < len(fd.Params) {
				pd = &fd.Params[i]
			}
			if pd == nil {
				continue
			}
			// Bare INTEGER literals stay un-propagated: R-01-NUMLIT_TYPE-6
			// rejects them in every real context (`f(0)` for a Money
			// parameter must keep its diagnostic); only real literals
			// acquire the delta type.
			if isBareIntLit(a.Value) {
				continue
			}
			if pt := c.lookupTypeExprName(pd.Typ); pt != nil && pt.Kind == TkDecimal {
				c.propagateDeltaLiteral(a.Value, pt)
			} else if pt != nil && pt.Kind == TkRef && pt.Elem != nil && pt.Elem.Kind == TkDecimal {
				// An optional delta parameter: the promoted literal takes
				// the element's delta context (finding #1005).
				c.propagateDeltaLiteral(a.Value, pt.Elem)
			} else {
				c.markSingleLiterals(a.Value, pt)
			}
		}
	case SymType:
		ti := sym.Type
		if ti == nil || (ti.Kind != TkGroup && ti.Kind != TkClass) || len(ti.Fields) == 0 {
			return
		}
		for i, a := range x.Args {
			var ft *TypeInfo
			if a.Name.Name != "" {
				for j := range ti.Fields {
					if ti.Fields[j].Name == a.Name.Name {
						ft = ti.Fields[j].Type
						break
					}
				}
			} else if i < len(ti.Fields) {
				ft = ti.Fields[i].Type
			}
			// Same NUMLIT_TYPE-6 guard as the function-parameter arm:
			// `Reading(level = 0)` keeps E_INT_LITERAL_IN_REAL_CONTEXT.
			if ft != nil && ft.Kind == TkDecimal && !isBareIntLit(a.Value) {
				c.propagateDeltaLiteral(a.Value, ft)
			}
			if ft != nil && ft.Kind == TkRef && ft.Elem != nil && ft.Elem.Kind == TkDecimal && !isBareIntLit(a.Value) {
				// An optional delta field (finding #1005).
				c.propagateDeltaLiteral(a.Value, ft.Elem)
			}
			c.markSingleLiterals(a.Value, ft)
		}
	}
}

// propagateDeltaCollectionArgs gives delta (TkDecimal) context to the
// literal element / key arguments of the collection membership and
// mutation builtins — contains / contains_key / add / remove / get /
// put — in both free (`contains(s, 0.10)`) and method
// (`s.contains(0.10)`) form. Without it the probe literal lowers as a
// double and the i64 slot compare misses every stored scaled-i128
// element (finding #312). Runs after the call's arguments are typed,
// overriding the literal leaves' recorded TypeOf.
func (c *checker) propagateDeltaCollectionArgs(x *parse.CallExpr) {
	name := ""
	var recvExpr parse.Expr
	var elemArgs []parse.Expr
	switch f := x.Func.(type) {
	case *parse.IdentExpr:
		name = f.Name.Name
		if len(x.Args) >= 2 {
			recvExpr = x.Args[0].Value
			for _, a := range x.Args[1:] {
				elemArgs = append(elemArgs, a.Value)
			}
		}
	case *parse.MemberExpr:
		name = f.Member.Name
		recvExpr = f.Object
		for _, a := range x.Args {
			elemArgs = append(elemArgs, a.Value)
		}
	}
	switch name {
	case "contains", "contains_key", "add", "remove", "get", "put",
		"append", "prepend", "insert":
	default:
		return
	}
	if recvExpr == nil || len(elemArgs) == 0 {
		return
	}
	recv := c.cr.TypeOf[recvExpr]
	if recv == nil {
		if id, ok := recvExpr.(*parse.IdentExpr); ok {
			if sym, ok2 := c.cr.Refs[id]; ok2 && sym != nil {
				recv = sym.Type
			}
		}
	}
	if recv == nil {
		return
	}
	switch recv.Kind {
	case TkSequence, TkSet:
		elem := recv.Elem
		if elem == nil && len(recv.Params) > 0 {
			elem = recv.Params[0]
		}
		// `insert(xs, i, v)` carries the element LAST (after the
		// index); every other op carries it first.
		elemArg := elemArgs[0]
		if name == "insert" && len(elemArgs) > 1 {
			elemArg = elemArgs[1]
		}
		c.markSingleLiterals(elemArg, elem)
		if elem != nil && (elem.Kind == TkChar && elem.CharSubset || elem.Kind == TkEnum && elem.EnumGlyphs != nil) {
			// a quoted literal is the element of the glyph type the
			// receiver holds (R-02-GLYPH-4, finding #1350): `append(keyword, "/")`
			c.markGlyphLiteral(elemArg, elem)
		}
		if dt := deltaContext(elem); dt != nil && !isBareIntLit(elemArg) {
			c.propagateDeltaLiteral(elemArg, dt)
		}
		if name == "append" || name == "prepend" || name == "insert" || name == "add" {
			c.recordWordArithBind(elemArg, elem) // the element binds (finding #953)
		}
	case TkCollection:
		key := recv.Key
		val := recv.Value
		if key == nil && len(recv.Params) > 0 {
			key = recv.Params[0]
		}
		if val == nil && len(recv.Params) > 1 {
			val = recv.Params[1]
		}
		if dt := deltaContext(key); dt != nil && !isBareIntLit(elemArgs[0]) {
			c.propagateDeltaLiteral(elemArgs[0], dt)
		}
		if dt := deltaContext(val); name == "put" && dt != nil &&
			len(elemArgs) > 1 && !isBareIntLit(elemArgs[1]) {
			c.propagateDeltaLiteral(elemArgs[1], dt)
		}
		if name == "put" && len(elemArgs) > 1 {
			c.recordWordArithBind(elemArgs[0], key) // the key and value bind (finding #953)
			c.recordWordArithBind(elemArgs[1], val)
		}
	}
}

// propagateDeltaLiteral overrides the recorded TypeOf of literal leaves
// reachable from e through scale-preserving structure (a bare real/int
// literal, a unary minus, or +/- of such) with the delta type dt, so
// the lowerer scales them to the i128 fixed-point representation
// (lower/expr.go) rather than emitting a double. Multiplicative and
// other forms are left to the generic / constructor lowering paths,
// which already carry their own delta scaling (lower/call_convert.go,
// lower/expr_binary.go::emitDeltaMulDiv).
func (c *checker) propagateDeltaLiteral(e parse.Expr, dt *TypeInfo) {
	switch x := e.(type) {
	case *parse.RealLiteral:
		c.cr.TypeOf[e] = dt
	case *parse.IntLiteral:
		c.cr.TypeOf[e] = dt
	case *parse.UnaryExpr:
		if x.Op == scan.MINUS {
			c.propagateDeltaLiteral(x.X, dt)
			c.cr.TypeOf[e] = dt
		}
	case *parse.BinaryExpr:
		if x.Op == scan.PLUS || x.Op == scan.MINUS {
			c.propagateDeltaLiteral(x.Left, dt)
			c.propagateDeltaLiteral(x.Right, dt)
			c.cr.TypeOf[e] = dt
		}
		// Finding #314: `**` propagates to the BASE only — the exponent
		// is an integer count by design (#224), never a delta operand.
		// Without this, `return 2.0 ** 3` from a delta-typed function
		// lowered its base as a double and the result coercion emitted
		// an invalid `zext double → i128`.
		if x.Op == scan.STARSTAR {
			c.propagateDeltaLiteral(x.Left, dt)
			c.cr.TypeOf[e] = dt
		}
	}
}

// typeExpr is the core of the type checker: compute the TypeInfo of an
// expression given the current scope. The implementation is minimal
// but structural — every Expr variant is handled.
func (c *checker) typeExpr(e parse.Expr) *TypeInfo {
	t := c.typeExpr0(e)
	if t == nil || t.Kind == TkBad {
		// Math.quotient / Math.remainder have no symbol (the lowerer
		// synthesises them, isIntrinsicallyResolved): an exact integer
		if call, ok := e.(*parse.CallExpr); ok {
			if m, ok := call.Func.(*parse.MemberExpr); ok {
				if q, ok := m.Object.(*parse.IdentExpr); ok && isIntrinsicallyResolved(q.Name.Name, m.Member.Name) {
					if c.cr.ExprTypes == nil {
						c.cr.ExprTypes = make(map[parse.Expr]*TypeInfo)
					}
					c.cr.ExprTypes[e] = typeIntegral
					return t
				}
			}
			// `xs.count()`: the universe's measure in method form, on a
			// collection or String value with no function of that name
			// for it, is an Integral as `count(xs)` is (R-02-COUNT-1)
			if m, ok := call.Func.(*parse.MemberExpr); ok && m.Member.Name == "count" && len(call.Args) == 0 &&
				c.cr.MethodOverload[call] == nil && c.cr.Overload[call] == nil {
				if ot := c.cr.TypeOf[m.Object]; ot != nil {
					switch {
					case IsText(ot) || ot.Kind == TkSequence || ot.Kind == TkSet || ot.Kind == TkCollection,
						IsIterableContract(c.cr, ot):
						// (an `Iterable(T)` value: the count of its elements,
						// the List it accumulates, R-06-ITER-1)
						if c.cr.ExprTypes == nil {
							c.cr.ExprTypes = make(map[parse.Expr]*TypeInfo)
						}
						c.cr.ExprTypes[e] = typeIntegral
						return t
					}
				}
			}
			// the Query DSL's List steps on the implicit element
			// (`xs.where(it > 3)`, `xs.any(...)`, `xs.to_list()`), which
			// the checker leaves untyped: the source List, a Boolean
			if m, ok := call.Func.(*parse.MemberExpr); ok && c.cr.MethodOverload[call] == nil && c.cr.Overload[call] == nil {
				ot := c.cr.TypeOf[m.Object]
				if ot == nil || ot.Kind == TkBad {
					// a step of a chain: the previous step's List
					ot = c.cr.ExprTypes[m.Object]
				}
				if IsRangeValue(ot) && ot.Elem != nil {
					// a range value as a query's source: the List of its
					// members (R-09-QUERY-1, finding #293)
					ot = &TypeInfo{Kind: TkSequence, Elem: ot.Elem}
				}
				if ot != nil && (ot.Kind == TkSet || ot.Kind == TkCollection) && m.Member.Name == "is_empty" && len(call.Args) == 0 {
					// the universe's emptiness test in method form on a
					// Set or a Map (R-07-COLL-3): a Boolean
					if c.cr.ExprTypes == nil {
						c.cr.ExprTypes = make(map[parse.Expr]*TypeInfo)
					}
					c.cr.ExprTypes[e] = typeBoolean
					return t
				}
				if ot != nil && ot.Kind == TkSequence {
					var qt *TypeInfo
					switch m.Member.Name {
					case "where", "to_list", "to_sequence", "from":
						qt = ot
					case "reverse":
						if len(call.Args) == 0 {
							qt = ot
						}
					case "order_by", "order_by_descending", "then_by", "then_by_descending":
						// a stable reordering by a key (§17.1.1): the
						// source's List
						if len(call.Args) == 1 && call.Args[0].Name.Name == "" {
							qt = ot
						}
					case "take":
						// the first n elements (R-17-QUERY-5): the source's List
						if len(call.Args) == 1 && call.Args[0].Name.Name == "" {
							qt = ot
						}
					case "min", "max":
						// the least / greatest element by its own order
						// (R-17-QUERY-6): the element type, for a scalar one
						if et := seqElementType(ot); len(call.Args) == 0 && et != nil {
							switch et.Kind {
							case TkIntegral, TkCountable, TkRange, TkReal, TkDecimal, TkEnum, TkChar, TkByte, TkSequence:
								qt = et
							}
						}
					case "select":
						// the List of the projection's type
						if len(call.Args) == 1 {
							pt := c.cr.TypeOf[call.Args[0].Value]
							if pt == nil || pt.Kind == TkBad {
								pt = selectProjectionType(call.Args[0].Value, seqElementType(ot), chainBinder(call))
							}
							if pt != nil && pt.Kind != TkBad && pt.Kind != TkTypeParam {
								qt = &TypeInfo{Kind: TkSequence, Elem: pt}
							}
						}
					case "sum", "average":
						// the projection's type N (§17.2 `sum(s, field:
						// function(T) return N) return N`), for a number
						if len(call.Args) == 1 && call.Args[0].Name.Name == "" {
							pt := c.cr.TypeOf[call.Args[0].Value]
							if pt == nil || pt.Kind == TkBad {
								pt = selectProjectionType(call.Args[0].Value, seqElementType(ot), chainBinder(call))
							}
							if pt != nil {
								switch pt.Kind {
								case TkIntegral, TkCountable, TkRange, TkReal, TkDecimal:
									qt = pt
								}
							}
						}
					case "any", "all":
						qt = typeBoolean
					case "first", "last":
						// the universe's first / last in method form
						// (R-07-COLL-3): the element
						if len(call.Args) == 0 {
							qt = seqElementType(ot)
						}
					case "is_empty":
						if len(call.Args) == 0 {
							qt = typeBoolean
						}
					case "contains":
						// the membership test in method form (R-17-QUERY-26),
						// a Boolean as `contains(xs, v)` is
						if len(call.Args) == 1 && call.Args[0].Name.Name == "" {
							qt = typeBoolean
						}
					}
					if qt != nil {
						if c.cr.ExprTypes == nil {
							c.cr.ExprTypes = make(map[parse.Expr]*TypeInfo)
						}
						c.cr.ExprTypes[e] = qt
						return t
					}
				}
			}
			// `v.f(args)` of a used package's function taking v first
			// (`p.capture("a")` of a Parse Parser): its result
			if sym, rt := c.foreignMethod(call); sym != nil {
				if c.cr.ForeignMethods == nil {
					c.cr.ForeignMethods = map[*parse.CallExpr]*Symbol{}
				}
				c.cr.ForeignMethods[call] = sym
				if c.cr.ExprTypes == nil {
					c.cr.ExprTypes = make(map[parse.Expr]*TypeInfo)
				}
				c.cr.ExprTypes[e] = rt
				return t
			}
			if c.unresolvedMethod(call) {
				return BadType
			}
			// `s.bytes()` of a String: its UTF-8 bytes, a List(Byte) (§3.6)
			if m, ok := call.Func.(*parse.MemberExpr); ok && m.Member.Name == "bytes" && len(call.Args) == 0 &&
				c.cr.MethodOverload[call] == nil && c.cr.Overload[call] == nil {
				if ot := c.cr.TypeOf[m.Object]; ot != nil && IsText(ot) {
					if c.cr.ExprTypes == nil {
						c.cr.ExprTypes = make(map[parse.Expr]*TypeInfo)
					}
					c.cr.ExprTypes[e] = &TypeInfo{Kind: TkSequence, Elem: typeByte}
					return t
				}
			}
			// a Hardware fixed-width integer operation (§17.21,
			// R-17-HW-4..11) on a Hardware integer operand: the operand's
			// type, a Boolean for `bit`, an Integral for the bit counts
			if ht := hardwareOpType(c.cr, call); ht != nil {
				if c.cr.ExprTypes == nil {
					c.cr.ExprTypes = make(map[parse.Expr]*TypeInfo)
				}
				c.cr.ExprTypes[e] = ht
				return t
			}
			// `Discrete.count(T)` / `count(T)` of a discrete type: the
			// number of its values, an Integral (R-17-DISC-1, as `T'count`)
			if len(call.Args) == 1 {
				dc := false
				switch f := call.Func.(type) {
				case *parse.IdentExpr:
					dc = f.Name.Name == "count"
				case *parse.MemberExpr:
					obj, ok := f.Object.(*parse.IdentExpr)
					dc = ok && obj.Name.Name == "Discrete" && f.Member.Name == "count"
				}
				if id, ok := call.Args[0].Value.(*parse.IdentExpr); ok && dc {
					if sym := c.cr.Refs[id]; sym != nil && sym.Kind == SymType && sym.Type != nil {
						if c.cr.ExprTypes == nil {
							c.cr.ExprTypes = make(map[parse.Expr]*TypeInfo)
						}
						c.cr.ExprTypes[e] = typeIntegral
						return t
					}
				}
			}
			// the universe's collection measures and tests type by the
			// universe's own rule (the lowerer synthesises them)
			if id, ok := call.Func.(*parse.IdentExpr); ok {
				if sym := c.cr.Refs[id]; sym != nil && sym.Scope != nil && sym.Scope.Kind == ScopeUniverse {
					var ut *TypeInfo
					switch id.Name.Name {
					case "count", "length", "size":
						ut = typeIntegral
					case "contains", "is_empty":
						ut = typeBoolean
					case "first", "last":
						// the least / greatest element of a Set, the first /
						// last of a List (R-07-COLL-3): the element
						if len(call.Args) == 1 && call.Args[0].Name.Name == "" {
							if at := c.cr.TypeOf[call.Args[0].Value]; at != nil && (at.Kind == TkSet || at.Kind == TkSequence) {
								if et := seqElementType(at); et != nil && et.Kind != TkBad && et.Kind != TkTypeParam {
									ut = et
								}
							}
						}
					case "image":
						ut = typeString
					case "abs", "min", "max":
						// over one scalar type: the argument's type
						// (R-06-STD-3, §17.4; the lowerer's
						// lowerScalarAbsMinMax)
						ut = scalarAbsMinMaxType(c.cr, id.Name.Name, call)
					}
					c.checkProvidedForm(id.Name.Name, call)
					if ut != nil {
						if c.cr.ExprTypes == nil {
							c.cr.ExprTypes = make(map[parse.Expr]*TypeInfo)
						}
						c.cr.ExprTypes[e] = ut
					}
				}
			}
		}
	}
	// a call whose result is the type a type argument names
	// (`Discrete.val(Day, n)`, `parse(T, s)`): that type, for the ownership
	// IR (TypeOf keeps the declared T the lowerer reads)
	if call, ok := e.(*parse.CallExpr); ok && (t == nil || t.Kind == TkTypeParam || t.Kind == TkBad ||
		(t.Kind == TkRef && t.Elem != nil && t.Elem.Kind == TkTypeParam) ||
		(t.Kind == TkContract && len(t.Params) == 2 && t.Params[0] != nil && t.Params[0].Kind == TkTypeParam)) {
		if wt := c.witnessResult(call); wt != nil {
			if c.cr.ExprTypes == nil {
				c.cr.ExprTypes = make(map[parse.Expr]*TypeInfo)
			}
			c.cr.ExprTypes[e] = wt
			return t
		}
	}
	// every type the checker computes is kept for the ownership IR, also
	// for the nodes TypeOf leaves empty (operands typed through a
	// conversion, a contract clause, …); the lowerer does not read it
	if t != nil && t.Kind != TkBad && e != nil {
		if c.cr.ExprTypes == nil {
			c.cr.ExprTypes = make(map[parse.Expr]*TypeInfo)
		}
		c.cr.ExprTypes[e] = t
	}
	return t
}

func (c *checker) typeExpr0(e parse.Expr) *TypeInfo {
	switch x := e.(type) {
	case *parse.IntLiteral:
		return typeIntegral
	case *parse.RealLiteral:
		return typeReal
	case *parse.CharLiteral:
		return typeChar
	case *parse.StringLiteral:
		// Recurse into any interpolated expressions.
		for _, p := range x.Parts {
			if p.IsExpr && p.Expr != nil {
				c.checkExpr(p.Expr)
			}
		}
		return typeString
	case *parse.BoolLit:
		return typeBoolean
	case *parse.NoneLit:
		return BadType
	case *parse.IdentExpr:
		if t, ok := c.elemFieldIdents[x]; ok {
			return t
		}
		if sym, ok := c.cr.Refs[x]; ok && sym != nil {
			if t, ok := c.caseNarrow[sym]; ok {
				return t
			}
		}
		if t, ok := c.narrowedRead(x); ok {
			return t // a guarded `@T` read is a T (R-08-CHECK-2)
		}
		if sym, ok := c.cr.Refs[x]; ok && sym != nil && sym.Type != nil {
			return sym.Type
		}
		// Fall back to a fresh scope lookup (handles names added
		// after resolution, e.g. loop variables).
		if sym := c.scope.Lookup(x.Name.Name); sym != nil && sym.Type != nil {
			return sym.Type
		}
		return BadType
	case *parse.BinaryExpr:
		lt := c.checkExpr(x.Left)
		rt := c.checkRightOperand(x)
		if c.typingContract {
			c.ruleRefBinaryOperands(x)
		}
		// R-02-GLYPH-4: the other operand of a comparison is the context
		// of a one-glyph literal — `c == "A"` compares two CodePoints.
		if lt != nil && (lt.Kind == TkChar || lt.EnumGlyphs != nil) {
			c.markGlyphLiteral(x.Right, lt)
			rt = c.cr.TypeOf[x.Right]
		}
		if rt != nil && (rt.Kind == TkChar || rt.EnumGlyphs != nil) {
			c.markGlyphLiteral(x.Left, rt)
			lt = c.cr.TypeOf[x.Left]
		}
		if one, ok := x.Left.(*parse.IntLiteral); ok && one.UnitOne && rt != nil && rt.Kind == TkReal {
			// `Metre / t`, erased to `1 / t` (unit_erase.go): in a digits
			// context the quantity one is the real literal `1.0`, the
			// program R-02-UNIT-11 names
			x.Left = &parse.RealLiteral{Span: one.Span, Text: "1.0"}
			lt = c.checkExpr(x.Left)
		}
		if ot := c.userOperatorResult(x.Op, lt, rt); ot != nil {
			return ot
		}
		// A member value compared with a union of existing types enters
		// that union through its member (R-05-INJECT-1), so the equality
		// compares two values of the union (finding #854).
		if x.Op == scan.EQEQ || x.Op == scan.SLASHEQ {
			if lt != nil && rt != nil && rt.Kind != TkBad && lt != rt && lt.IsMemberUnion() {
				c.checkUnionInjection(x.Right, lt, "the comparison")
			} else if lt != nil && rt != nil && lt.Kind != TkBad && lt != rt && rt.IsMemberUnion() {
				c.checkUnionInjection(x.Left, rt, "the comparison")
			}
		}
		if x.Op == scan.STAR && lt == typeReal && IsExact(rt) && isRealLiteral(x.Left) {
			if factor, ok := evalExactBound(x.Left); ok && factor.IsInt() {
				// A whole real literal on the left preserves the right delta's scale.
				return rt
			}
		}
		return typeBinary(x.Op, lt, rt)
	case *parse.UnaryExpr:
		ot := c.checkExpr(x.X)
		if c.typingContract && x.Op != scan.AT {
			c.markNarrowedMember(x.X)
		}
		switch x.Op {
		case scan.MINUS, scan.KW_BNOT:
			return ot
		case scan.KW_NOT:
			return typeBoolean
		case scan.AT:
			return OptionalOf(ot)
		}
		return ot
	case *parse.ConcatExpr:
		lt := c.checkExpr(x.Left)
		rt := c.checkExpr(x.Right)
		// R-02-GLYPH-4: the other operand of `&` is the context of a quoted
		// literal beside a List of a glyph enumeration or of a subset of
		// CodePoint (`word & "TT"` joins two List(AsciiChar)).
		if isGlyphElemList(lt) {
			c.markGlyphLiteral(x.Right, lt)
		} else if isGlyphElemList(rt) {
			c.markGlyphLiteral(x.Left, rt)
			lt = c.cr.TypeOf[x.Left]
		}
		// R-02-GLYPH-4: the other operand of `&` is the context of a
		// List literal whose element type nothing else fixes
		// (`List(13, 0) & tail`, `head & List()`, findings #2229/#2230).
		if ctx := c.concatListContext(x, lt, rt); ctx != nil {
			c.adoptConcatContext(x.Left, ctx)
			c.adoptConcatContext(x.Right, ctx)
			return ctx
		}
		// `&` is type-polymorphic (§17.1): List(E) & List(E) yields a
		// List(E); String & String yields String. Finding #152 — the
		// result was previously always String, so a List concat bound
		// to a List variable type-checked only by coincidence (both
		// lower to ptr) and downstream List ops on the result would
		// have been rejected as String operations. Parser/class
		// operands keep the String fallback; the per-class operator
		// surface is enforced elsewhere.
		if lt != nil && lt.Kind == TkSequence {
			return lt
		}
		// The scalar prepend kernel uses the List's existing word slot.
		if lt != nil && rt != nil && rt.Kind == TkSequence && !IsBounded(rt) {
			if el := seqElementType(rt); el != nil && c.sameNominal(lt, el) && !IsWord(el) && !IsWide(el) {
				switch el.Kind {
				case TkRange, TkByte, TkEnum, TkBoolean:
					return rt
				case TkGroup:
					// `e & b` of a group element is `prepend(b, e)`
					// (R-17-LIST-11, finding #2262)
					return rt
				}
			}
		}
		// Parser(Match) & Parser(Match) sequences two parsers
		// (R-17-PARSE: `&` on Parser(Match)).
		if lt != nil && IsParserClass(lt) {
			return lt
		}
		return typeString
	case *parse.RangeExpr:
		c.checkExpr(x.Low)
		c.checkExpr(x.High)
		c.ruleCyclicRangeValue(x)
		return c.rangeExprType(x) // R-09-RANGE-1: a Range(T) value
	case *parse.CallExpr:
		c.checkExpr(x.Func)
		c.preferElementFields(x) // R-09-QUERY-2
		c.typeQueryBinder(x)     // R-09-QUERY-3: the `.from` name has the element's type
		c.ruleQueryItField(x)    // R-04-PROP-1 on `it.f` (#625)
		queryCall := false
		if mem, ok := x.Func.(*parse.MemberExpr); ok && isQueryDSLMethod(mem.Member.Name) {
			queryCall = true
			c.queryDepth++
		}
		for _, a := range x.Args {
			if a.KeyExpr != nil {
				c.checkExpr(a.KeyExpr) // Map-literal composite key (finding #192)
			}
			if a.Mutable {
				// A loan passes the `@T` slot.
				c.markOptionalOperand(a.Value)
			}
			c.checkExpr(a.Value)
		}
		if queryCall {
			c.queryDepth--
			if c.queryDepth == 0 {
				c.ruleQueryBareNames(x, nil) // R-09-QUERY-2 (#641)
			}
		}
		if ta := TryAttrCall(x); ta != nil {
			return c.checkTryCall(x, ta)
		}
		if ca := CodeAttrCall(x); ca != nil {
			return c.checkCodeCall(x, ca) // R-02-CODE-3 (#431)
		}
		if rt := c.roundToTarget(x); rt != nil {
			return rt // round(x, to = T, mode = m), R-02-CONV-8 (#431)
		}
		if rt := c.resultAttrType(x); rt != nil {
			return rt // f'result(n): the n-th declared result type (#506)
		}
		if rt := c.hardwareRawCall(x); rt != nil {
			return rt // Hardware.Raw and its operations (R-17-HW-13/14, #572)
		}
		c.checkCallArity(x)
		if rt := c.mathScalarAbsMinMax(x); rt != nil {
			return rt // Math.abs / min / max keep the argument's type (R-17-MATH-1, #1030)
		}
		c.checkChannelOpEnd(x) // R-13-CHAN-2 (#587)
		c.ruleRoundStep(x)
		c.ruleHardwareFloatBitwise(x)
		c.ruleQueryFuncProjection(x)
		c.ruleQueryAverageReal(x)         // finding #837
		c.propagateDeltaCollectionArgs(x) // finding #312
		if !c.isStdlib && !c.inRuntimeUnit() {
			c.ruleMapMergeResolver(x) // R-17-MAP-12 (finding #2291)
		}
		c.propagateDeltaCallArgs(x) // findings #323 / #324
		// Type-name-as-function conversion: when the callee resolves to
		// a SymType (e.g. Currency(0.10), Coord(x)), the call's result
		// is the named type. Required by the M3 B-strict context check
		// in lower/expr_binary.go::deltaContextFor and by f-string
		// interpolation's TypeOf lookup. Per finding #52 decimal/i128 M1.
		if id, ok := x.Func.(*parse.IdentExpr); ok {
			if sym, ok2 := c.cr.Refs[id]; ok2 && sym != nil && sym.Kind == SymType && sym.Type != nil {
				// The static literal conversion `CodePoint("a")`,
				// `Base("A")` (R-02-CONV-9, R-02-GLYPH-5, #431).
				if len(x.Args) == 1 && (sym.Type.Kind == TkChar || sym.Type.EnumGlyphs != nil) {
					c.markGlyphLiteral(x.Args[0].Value, sym.Type)
				}
				return sym.Type
			}
		}
		// ... and so is a package-qualified one, `Wire.Frame(speed = 4,
		// ok = TRUE)`: untyped, a field read on it fell to the run-time
		// field dictionary (finding #578) and Layout.encode of it was not
		// recognised as the codec (finding #577).
		if mem, ok := x.Func.(*parse.MemberExpr); ok {
			if obj, ok := mem.Object.(*parse.IdentExpr); ok {
				if pkg := c.cr.Refs[obj]; pkg != nil && pkg.Kind == SymPackage && pkg.Members != nil {
					// A declared group or class only: the compiler-built
					// Panic catalogue shares one record TypeInfo and is
					// typed by its own path (R-15-TRY-3).
					// Any other declared type's name converts, as the
					// unqualified name does (finding #1122: `Bits.Word64(n)`
					// was untyped, so its value read signed and a word past
					// 2**63 failed its own range check where it was bound).
					if ms := pkg.Members.Symbols[mem.Member.Name]; len(ms) > 0 && ms[0] != nil &&
						ms[0].Kind == SymType && ms[0].Type != nil && ms[0].Decl != nil &&
						ms[0].Type.Kind != TkBad {
						if len(x.Args) == 1 && (ms[0].Type.Kind == TkChar || ms[0].Type.EnumGlyphs != nil) {
							c.markGlyphLiteral(x.Args[0].Value, ms[0].Type)
						}
						return ms[0].Type
					}
					// a conversion to a package's scalar type
					// (`Hardware.Int32(-42)`, §17.4a): the named type, as
					// `T(x)` of an unqualified one
					if ms := pkg.Members.Symbols[mem.Member.Name]; len(ms) > 0 && ms[0] != nil &&
						ms[0].Kind == SymType && ms[0].Type != nil && isScalarConversionTarget(ms[0].Type) {
						return ms[0].Type
					}
				}
			}
		}
		// Panic.register returns the registration's SinkHandle (§15.9.1,
		// R-15-REG-1): the universe binds it as a bare SymFunction stub
		// (its forms take a sink object or a sink function), so the call
		// was untyped. Scoped to the universe stub (Decl == nil).
		{
			var rsym *Symbol
			switch f := x.Func.(type) {
			case *parse.IdentExpr:
				if f.Name.Name == "register" {
					rsym = c.cr.Refs[f]
				}
			case *parse.MemberExpr:
				if obj, ok := f.Object.(*parse.IdentExpr); ok && obj.Name.Name == "Panic" && f.Member.Name == "register" {
					if pkg := c.cr.Refs[obj]; pkg != nil && pkg.Kind == SymPackage && pkg.Members != nil {
						rsym = pkg.Members.Lookup("register")
					}
				}
			}
			if rsym != nil && rsym.Kind == SymFunction && rsym.Decl == nil && rsym.Type == nil {
				return typeSinkHandle
			}
			// `respond(cb, v)` (R-16-CB-6): the universe's statement-like
			// builtin returns nothing
			if id, ok := x.Func.(*parse.IdentExpr); ok && id.Name.Name == "respond" {
				if s := c.cr.Refs[id]; s != nil && s.Kind == SymFunction && s.Decl == nil && s.Type == nil {
					return typeUnit
				}
			}
		}
		// Finding #236: the collection accessor `get(c, k)` returns the
		// value type wrapped as an optional `@V` (R-17-MAP-1: "[] panics
		// on a missing key; get returns NONE"). The universe binds `get`
		// as a bare SymFunction stub with no signature, so the generic
		// TkFunc arm below never fires and the call would type BadType —
		// the lowerer (call_map) then falls back to a bare i64, losing
		// the present/absent distinction. Typing it `@V` here lets the
		// lowerer emit the `{i1, V}` inline-optional box so a stored 0 is
		// distinguishable from a missing key. Scoped to the universe stub
		// (Decl == nil) so a user-defined `get` is unaffected.
		if id, ok := x.Func.(*parse.IdentExpr); ok && id.Name.Name == "get" {
			if sym, ok2 := c.cr.Refs[id]; ok2 && sym != nil &&
				sym.Kind == SymFunction && sym.Decl == nil && len(x.Args) >= 1 {
				// ... and over a List, `get(xs, i)` is `@T` of the
				// element's exact type (finding #1148: untyped, a Word64
				// element at or above 2 ** 63 read signed).
				if recv := LibraryCollectionView(c.cr.TypeOf[x.Args[0].Value]); len(x.Args) == 2 &&
					(recv != nil && (recv.Kind == TkSequence || IsText(recv)) || c.isBareCollLiteral(x.Args[0].Value)) {
					if elem := c.collElemOf(x.Args[0].Value); elem != nil {
						return OptionalOf(elem)
					}
				}
				if recv, ok3 := c.cr.TypeOf[x.Args[0].Value]; ok3 &&
					recv != nil && recv.Kind == TkCollection {
					valTy := recv.Value
					if valTy == nil && len(recv.Params) >= 2 {
						valTy = recv.Params[1]
					}
					if valTy != nil && valTy.Kind != TkBad {
						return OptionalOf(valTy)
					}
				}
			}
		}
		// The method form `c.get(k)` is `get(c, k)` (chain.md): `@V` of a
		// Map, `@T` of a List or String (FX7 sweep: untyped, a boxed value
		// read as its box's address).
		if mem, ok := x.Func.(*parse.MemberExpr); ok && mem.Member.Name == "get" && len(x.Args) == 1 && !c.isPackageObject(mem.Object) {
			if recv := LibraryCollectionView(c.cr.TypeOf[mem.Object]); recv != nil {
				switch recv.Kind {
				case TkSequence:
					if elem := c.collElemOf(mem.Object); elem != nil {
						return OptionalOf(elem)
					}
				case TkCollection:
					valTy := recv.Value
					if valTy == nil && len(recv.Params) >= 2 {
						valTy = recv.Params[1]
					}
					if valTy != nil && valTy.Kind != TkBad {
						return OptionalOf(valTy)
					}
				}
			}
		}
		// The position operations (R-02-POS-4): next(p) / previous(p)
		// return @Position(xs), midpoint / min / max of two positions a
		// Position(xs). A position is an Integral value (resolveTypeExpr),
		// so the results type as @Integral / Integral; which list they
		// belong to is checked over the AST (rule_position.go). min / max
		// of any two integers is their Integral minimum / maximum.
		if rt := c.iteratorNextType(x); rt != nil { // §6.4.1
			return rt
		}
		if rt := c.positionOpType(x); rt != nil {
			return rt
		}
		// `count(c)` is an integer producer: an `Integral` (R-02-COUNT-1,
		// finding #950), so a `case` on it is judged by value.
		if id, ok := x.Func.(*parse.IdentExpr); ok && id.Name.Name == "count" && len(x.Args) == 1 {
			if sym := c.cr.Refs[id]; sym != nil && sym.Kind == SymFunction && sym.Decl == nil {
				return typeIntegral
			}
		}
		// Layout.decode / Layout.encode (§17.32, R-16-LAYOUT-6; #570).
		if rt := c.layoutCallResult(x); rt != nil {
			return rt
		}
		// `Discrete.succ(v)` / `Discrete.pred(v)` have v's discrete type
		// (§17.6). The stdlib declarations are generic over T, so the call
		// typed BadType and `Discrete.code(Discrete.succ(m))` on a code
		// enumeration had no type to lower by.
		if mem, ok := x.Func.(*parse.MemberExpr); ok &&
			((len(x.Args) == 1 && (mem.Member.Name == "succ" || mem.Member.Name == "pred")) ||
				(len(x.Args) == 2 && mem.Member.Name == "advance")) {
			if obj, ok := mem.Object.(*parse.IdentExpr); ok && obj.Name.Name == "Discrete" {
				if sym := c.cr.Refs[obj]; sym != nil && sym.Kind == SymPackage {
					if at := c.cr.TypeOf[x.Args[0].Value]; at != nil &&
						(at.Kind == TkEnum || at.Kind == TkRange || at.Kind == TkChar) {
						return at
					}
				}
			}
		}
		// `ahead`, `nearest` and `within` of a circle (R-02-MOD-4,
		// R-02-MOD-5): an intermediate, a number of steps or a Boolean.
		if t := c.modularCallType(x); t != nil {
			return t
		}
		// `say(x)` returns x unchanged, so it has x's type.
		if id, ok := x.Func.(*parse.IdentExpr); ok && id.Name.Name == "say" {
			if sym, ok2 := c.cr.Refs[id]; ok2 && sym != nil &&
				sym.Kind == SymFunction && sym.Decl == nil && len(x.Args) == 1 {
				if at := c.cr.TypeOf[x.Args[0].Value]; at != nil {
					return at
				}
			}
		}
		// PriorityQueue's peek / dequeue return its element, enqueue the
		// queue (§17.1.4, finding #580). The universe stubs of those names
		// carry no signature; the lowerer binds the call to the class's
		// own function by its first argument.
		if id, ok := x.Func.(*parse.IdentExpr); ok && len(x.Args) >= 1 {
			if sym, ok2 := c.cr.Refs[id]; ok2 && sym != nil && sym.Kind == SymFunction && sym.Decl == nil {
				if recv := c.cr.TypeOf[x.Args[0].Value]; c.isPriorityQueueType(recv) {
					switch id.Name.Name {
					case "peek", "dequeue":
						if len(recv.Params) > 0 && recv.Params[0] != nil {
							return recv.Params[0]
						}
					case "enqueue":
						// A bounded queue's growth is typed (and its
						// capacity checked) by boundedCallResult.
						if !IsBounded(recv) {
							// The empty `priority_queue()` is a
							// PriorityQueue(T): the element enqueued
							// gives T (finding #594: nested
							// `enqueue(priority_queue(), e)`).
							if len(recv.Params) == 1 && recv.Params[0] != nil &&
								recv.Params[0].Kind == TkTypeParam && len(x.Args) == 2 {
								if et := c.cr.TypeOf[x.Args[1].Value]; et != nil && et.Kind != TkBad && !mentionsTypeParam(et) {
									if inst := c.substituteInstance(recv, map[string]*TypeInfo{recv.Params[0].ParamName: et}); inst != nil {
										return inst
									}
								}
							}
							return recv
						}
						ut := *recv
						ut.BoundedCap = 0
						return &ut
					}
				}
			}
		}
		// Element-returning collection terminals (`items.min()`,
		// `.max()`, `.first()`, `.last()`, `.single()`) return the
		// element type. The stdlib decls are generic, so the calls
		// typed BadType; for the precise-element kinds (delta /
		// digits) the untyped result fell out of the delta/real
		// comparison context — `0.10 == items.min()` compared a
		// sitofp'd scaled integer (the regenerated QUERYOPS-Delta
		// min/max anchors).
		if mem, ok := x.Func.(*parse.MemberExpr); ok && len(x.Args) == 0 {
			switch mem.Member.Name {
			case "min", "max", "first", "last", "single":
				// Every element kind keeps its exact type (finding
				// #1148: a Word64 element read signed when untyped).
				if elem := c.collElemOf(mem.Object); elem != nil {
					return elem
				}
			}
		}
		// `round(x, step = s, mode = m)` on a delta: the step literal
		// takes x's delta type, so it lowers as the scaled integer
		// rather than a double.
		if id, ok := x.Func.(*parse.IdentExpr); ok && id.Name.Name == "round" && len(x.Args) == 3 {
			var xe, se parse.Expr
			for i, a := range x.Args {
				switch {
				case a.Name.Name == "x" || (a.Name.Name == "" && i == 0):
					xe = a.Value
				case a.Name.Name == "step" || (a.Name.Name == "" && i == 1):
					se = a.Value
				}
			}
			if xe != nil && se != nil {
				if xt := c.cr.TypeOf[xe]; xt != nil && xt.Kind == TkDecimal {
					c.propagateDeltaLiteral(se, xt)
				}
			}
		}
		// `to_list(s)` / `s.to_list()` / `to_set(s)`: the List (Set) of
		// the source's elements (finding #1215).
		if mt := c.materialiserResult(x); mt != nil {
			return mt
		}
		if ut := c.universeStubResult(x); ut != nil {
			return ut
		}
		if ut := c.methodFormResult(x); ut != nil {
			return ut
		}
		// ... and so do the free-function forms `first(xs)` / `last(xs)`
		// on a List. For a group or class element the field read on the
		// result (`last(xs).label`) needs the element's layout; untyped,
		// it fell to the run-time field dictionary and crashed (#532).
		if id, ok := x.Func.(*parse.IdentExpr); ok && len(x.Args) == 1 &&
			(id.Name.Name == "first" || id.Name.Name == "last") {
			sym := c.cr.Overload[x]
			if sym == nil {
				sym = c.cr.Refs[id]
			}
			if sym != nil && sym.Kind == SymFunction && (sym.Decl == nil || InCorePackage(sym, "Query", "Collections")) {
				// A Set's too: its first / last is its least / greatest
				// element (FX7 sweep: untyped, a Word64 past 2**63 read
				// signed and failed its own range check).
				if elem := c.collElemOf(x.Args[0].Value); elem != nil {
					return elem
				}
			}
		}
		// The free aggregate `max(s)` / `min(s)` of a List or Set binds
		// the universe stub without `use Query` and is the method form
		// `s.max()` (finding #1161): its element type.
		if id, ok := x.Func.(*parse.IdentExpr); ok && len(x.Args) == 1 &&
			(id.Name.Name == "min" || id.Name.Name == "max") {
			sym := c.cr.Overload[x]
			if sym == nil {
				sym = c.cr.Refs[id]
			}
			if sym != nil && sym.Kind == SymFunction && (sym.Decl == nil || InCorePackage(sym, "Query")) {
				if recv := c.cr.TypeOf[x.Args[0].Value]; recv != nil {
					if elem := c.collElemOf(x.Args[0].Value); elem != nil {
						return elem
					}
				}
			}
		}
		// `keys(m)` is the List of a Map's keys in ascending order, `values(m)` the List of
		// its values (§17.1). The stdlib declarations are generic over
		// K and V, so the call typed BadType and `for v in values(m)`
		// bound v with no type: a boxed 128-bit value printed as its
		// box's address, a String as its pointer (finding #595).
		if id, ok := x.Func.(*parse.IdentExpr); ok && len(x.Args) == 1 &&
			(id.Name.Name == "keys" || id.Name.Name == "values") {
			if sym := c.cr.Refs[id]; sym != nil && sym.Kind == SymFunction {
				if at := c.cr.TypeOf[x.Args[0].Value]; at != nil && at.Kind == TkCollection {
					k, v := mapKeyValue(at)
					if id.Name.Name == "keys" && k != nil && k.Kind != TkBad {
						return &TypeInfo{Kind: TkSequence, Elem: k}
					}
					if id.Name.Name == "values" && v != nil && v.Kind != TkBad {
						return &TypeInfo{Kind: TkSequence, Elem: v}
					}
				}
			}
		}
		// The collection-algebra builtins return their first operand's
		// collection type — merge(a, b) of two Sets is a Set, of two
		// Maps a Map, of two Lists a List (§17.1); intersect /
		// difference are the same shape. The universe stubs carry no
		// signature, so the call typed BadType and a direct
		// `merge(s1, s2) == merge(s2, s1)` comparison fell to the
		// pointer icmp (the regenerated COLLEQ matrix cells, #319).
		if id, ok := x.Func.(*parse.IdentExpr); ok {
			switch id.Name.Name {
			case "merge", "intersect", "difference":
				if sym, ok2 := c.cr.Refs[id]; ok2 && sym != nil &&
					sym.Kind == SymFunction && sym.Decl == nil && len(x.Args) >= 1 {
					if at := c.cr.TypeOf[x.Args[0].Value]; at != nil &&
						(at.Kind == TkSequence || at.Kind == TkSet || at.Kind == TkCollection) {
						return at
					}
				}
			}
		}
		// Finding #499: the call has the result type of the overload
		// checkCallArity picked, not that of the first declaration the
		// callee name resolved to. Overloads may differ in result type
		// (R-11-OVERLOAD-1); typing `reading(b, raw)` by the first
		// overload's Celsius made the String result print as an integer
		// and the call crash.
		if rt := c.resolveMethodCall(x); rt != nil {
			return rt
		}
		// The method form of a Core function types as the overload
		// checkCoreMethodCall picked (finding #1160); checkExpr then
		// instantiates its type parameters from the receiver and the
		// arguments.
		if ov := c.cr.CoreMethodOverload[x]; ov != nil && ov.Type != nil &&
			ov.Type.Kind == TkFunc && len(ov.Type.Returns) == 1 {
			if fd, ok := ov.Decl.(*parse.FunctionDecl); ok && !fd.Yields &&
				ov.Type.Returns[0] != nil && ov.Type.Returns[0].Kind != TkBad {
				return ov.Type.Returns[0]
			}
		}
		if id, ok := x.Func.(*parse.IdentExpr); ok {
			if ov := c.cr.Overload[x]; ov != nil && ov != c.cr.Refs[id] &&
				ov.Type != nil && ov.Type.Kind == TkFunc && len(ov.Type.Returns) == 1 {
				return ov.Type.Returns[0]
			}
		}
		// A package-qualified Core collection operation that returns its
		// receiver's collection (`Collections.append(xs, e)`) has the
		// receiver's type, as the bare form does: untyped, a nested
		// `Collections.append(Collections.append(xs, a), b)` gave the outer
		// call an argument of no type and the lowerer refused it (finding
		// #2290).
		if rt := c.qualifiedCollectionResult(x); rt != nil {
			return rt
		}
		// A package-qualified call (`Parse.split(s, p, 2)`) types as the
		// overload checkCallArity picked: the MemberExpr callee itself
		// types BadType for a loaded package function, so the result was
		// untyped and a List(String) result's elements read as integers.
		// A yield function's Returns carry its element, not its result,
		// so it keeps the iterator typing path.
		if _, ok := x.Func.(*parse.MemberExpr); ok {
			if ov := c.cr.Overload[x]; ov != nil && ov.Type != nil &&
				ov.Type.Kind == TkFunc && len(ov.Type.Returns) == 1 {
				if fd, ok := ov.Decl.(*parse.FunctionDecl); ok && !fd.Yields &&
					ov.Type.Returns[0] != nil && ov.Type.Returns[0].Kind != TkBad {
					return ov.Type.Returns[0]
				}
			}
		}
		// When no declared member of a prelude family fits a List
		// receiver (StringOps' `append(b: StringBuilder, s: String)`
		// beside the prelude's `append(xs, x)`), the prelude's own form
		// is the call, and it returns the List (§17.1, finding #631).
		if id, ok := x.Func.(*parse.IdentExpr); ok && c.cr.Overload[x] == nil && len(x.Args) >= 2 {
			switch id.Name.Name {
			case "append", "prepend", "insert":
				if at := c.cr.TypeOf[x.Args[0].Value]; at != nil && at.Kind == TkSequence {
					return at
				}
			}
		}
		// The universe-stub collection updaters return their receiver's
		// collection type in both the persistent and the `mutable` loan
		// form (§17.1: List remove / insert / append / prepend, Set add /
		// remove, Map put / remove). The stubs carry no signature, so the
		// call typed BadType and `q: Integer = remove(mutable xs, 2)`
		// bound the List pointer to a scalar (finding #786).
		if id, ok := x.Func.(*parse.IdentExpr); ok && len(x.Args) >= 2 {
			if sym, ok2 := c.cr.Refs[id]; ok2 && sym != nil && sym.Kind == SymFunction && sym.Decl == nil {
				if at := c.cr.TypeOf[x.Args[0].Value]; at != nil && collectionUpdaterReturnsReceiver(id.Name.Name, at) {
					return at
				}
			}
		}
		ft, ok := exprType(c.cr, x.Func)
		if id, isID := x.Func.(*parse.IdentExpr); isID {
			// The callee name types as its first declaration; the call is
			// the overload checkCallArity picked (R-11-OVERLOAD-1, finding
			// #2088): a setter with no result beside a function of one
			// typed as the other's result, and the call was lowered
			// against a result it does not have.
			if ov := c.cr.Overload[x]; ov != nil && ov != c.cr.Refs[id] && ov.Type != nil && ov.Type.Kind == TkFunc {
				ft, ok = ov.Type, true
			}
		}
		if ok && ft != nil && ft.Kind == TkFunc {
			if len(ft.Returns) == 1 {
				return ft.Returns[0]
			}
		}
		if rt := c.gatewayCallResult(x); rt != nil {
			return c.instantiatedCallResult(x, rt)
		}
		// The method form `xs.remove(2)` of the same collection updaters
		// (finding #786).
		if me, ok := x.Func.(*parse.MemberExpr); ok {
			if at := c.cr.TypeOf[me.Object]; at != nil && collectionUpdaterReturnsReceiver(me.Member.Name, at) {
				return at
			}
		}
		return BadType
	case *parse.MemberExpr:
		// Package-qualified constant access (`Pkg.MEMBER`): the object
		// resolves to a SymPackage, which carries no Fields, so the field
		// scan below would type the access as BadType. Recover the
		// constant's declared type from the loaded package's Members
		// scope. Without this the use site is untyped, so a String
		// constant's `==` mis-lowers to a pointer compare and an enum /
		// approximate-real constant prints through the generic path
		// (finding #272 — the lowering fold produces the right value, but
		// operators and formatters keyed on TypeOf need the type here).
		if objId, ok := x.Object.(*parse.IdentExpr); ok {
			// Finding #417: a qualified enumeration literal `Day.Monday`
			// has the enumeration's type.
			if sym, ok := c.cr.Refs[objId]; ok && sym != nil && sym.Kind == SymType &&
				sym.Type != nil && sym.Type.Kind == TkEnum && !sym.Type.EnumSubset {
				for _, n := range sym.Type.EnumNames {
					if n == x.Member.Name {
						return sym.Type
					}
				}
				// A bare-glyph member has no name: `Glyph.B` on
				// `("A", "B", "C")` names nothing (finding #671; it
				// typed BadType and crashed at run time).
				if sym.Members == nil || len(sym.Members.Symbols[x.Member.Name]) == 0 {
					hint := ""
					for _, g := range sym.Type.EnumGlyphs {
						if g == x.Member.Name {
							hint = fmt.Sprintf("; the member with glyph %q is written as the literal \"%s\" (R-02-GLYPH-4)", g, g)
						}
					}
					c.errorf(x.Member.Span, "E_UNRESOLVED_IDENTIFIER",
						"%q is no member of the enumeration %s%s", x.Member.Name, objId.Name.Name, hint)
					return BadType
				}
			}
			if sym, ok := c.cr.Refs[objId]; ok && sym != nil &&
				sym.Members != nil &&
				(sym.Kind == SymPackage || sym.Kind == SymType) {
				if syms, ok := sym.Members.Symbols[x.Member.Name]; ok &&
					len(syms) > 0 && syms[0] != nil && syms[0].Type != nil {
					switch syms[0].Kind {
					case SymConstant:
						return syms[0].Type
					case SymFunction:
						// Finding #316: a qualified UNIVERSE function stub
						// (String.from_code_point — Decl == nil) carries
						// its TkFunc signature; the CallExpr arm extracts
						// Returns[0] so the call types as String. Loaded
						// package functions (Decl != nil, e.g. the Utf8
						// yield fns) keep their own typing path — their
						// sym.Type's Returns carry the yield ELEMENT, and
						// returning it here broke `for cp in Utf8.iterate(…)`.
						if syms[0].Decl == nil && syms[0].Type.Kind == TkFunc {
							return syms[0].Type
						}
					}
				}
			}
		}
		ot := c.checkExpr(x.Object)
		if c.typingContract {
			c.markNarrowedMember(x.Object)
		}
		if id, ok := x.Object.(*parse.IdentExpr); ok && c.payloadNarrow != nil {
			if g := c.payloadNarrow[c.cr.Refs[id]]; g != nil {
				ot = g // `payload.f` in a `when G` arm (pushPayloadNarrow)
			}
		}
		// A field read through an `@G` the guard narrowed (`if p? ...
		// p.key`, §8.3) has the field's type in G. Without this the read
		// typed BadType and the lowerer fell back to the uniform slot
		// type of a parameterised group's field — `f"{p.key}"` on an
		// `@KeyValue(Element, String)` formatted the Element key as a
		// String and crashed (R-17-MAP-9).
		if ot != nil && ot.Kind == TkRef && ot.Elem != nil &&
			(ot.Elem.Kind == TkGroup || ot.Elem.Kind == TkClass) {
			ot = ot.Elem
		}
		if ot != nil {
			for _, f := range ot.Fields {
				if f.Name == x.Member.Name {
					return f.Type
				}
			}
			// Union variant payload field. Inside a `case when V` arm the
			// subject is narrowed to a variant and `subject.f` reads that
			// variant's payload; the type pass does not track the active
			// variant, so resolve the field across the union's variants and
			// return its type when every variant carrying a field of this
			// name agrees on its kind (the common case — distinct payload
			// names). Without this the access typed BadType, and a
			// List-valued payload used directly as a `==` operand mis-lowered
			// to a pointer-identity compare instead of the element-wise
			// List `==` (finding #285).
			if ot.Kind == TkUnion {
				var found *TypeInfo
				ambiguous := false
				for _, uc := range ot.Cases {
					for _, f := range uc.Fields {
						if f.Name != x.Member.Name {
							continue
						}
						if found != nil && (f.Type == nil || found.Kind != f.Type.Kind) {
							ambiguous = true
						}
						found = f.Type
					}
				}
				if found != nil && !ambiguous {
					return found
				}
			}
		}
		return BadType
	case *parse.IndexExpr:
		arrTy := c.checkExpr(x.Array)
		c.checkExpr(x.Index)
		if c.typingContract {
			c.markNarrowedMember(x.Array)
			c.markNarrowedMember(x.Index)
		}
		// R-03-STRING-1: String is List(CodePoint), so `s[i]` is the
		// CodePoint at position i (run-time value: the scalar, as for
		// `for c in s`). A range subscript keeps the String slice form.
		if arrTy != nil && IsText(arrTy) {
			if it := c.cr.TypeOf[x.Index]; it != nil && it.Kind == TkSequence {
				return typeString
			}
			if _, isRange := x.Index.(*parse.RangeExpr); isRange {
				return typeString
			}
			return typeChar
		}
		// Finding #312: a Map subscript with a delta key (`m[0.10]`)
		// gives the key literal the delta context so it lowers as the
		// scaled i128 the stored key slots were encoded from.
		// Finding #325: a scalar Map subscript whose VALUE type is
		// delta returns that type (the #261 List-element rule applied
		// to the Map value side) — otherwise `f"{m[k]}"` formatted the
		// raw scaled integer (10 for 0.10).
		if arrTy != nil && arrTy.Kind == TkCollection {
			keyTy := arrTy.Key
			if keyTy == nil && len(arrTy.Params) > 0 {
				keyTy = arrTy.Params[0]
			}
			if keyTy != nil && keyTy.Kind == TkDecimal {
				c.propagateDeltaLiteral(x.Index, keyTy)
			}
			// R-09-IDX-9: `m.at(keys)` looks up several keys lazily; it
			// is a sequence of the values, not one value (a String or
			// List value would otherwise type the loop variable as its
			// element).
			if x.Via == "at" {
				if _, v := mapKeyValue(arrTy); v != nil && v.Kind != TkBad {
					return &TypeInfo{Kind: TkSequence, Elem: v}
				}
			}
			if _, isRange := x.Index.(*parse.RangeExpr); !isRange {
				valTy := arrTy.Value
				if valTy == nil && len(arrTy.Params) >= 2 {
					valTy = arrTy.Params[1]
				}
				// Finding #403: String and List values join the precise
				// set — a Map value read used as a `==` operand otherwise
				// typed BadType, skipping the String / sequence content
				// dispatch in the lowerer and pointer-comparing
				// `m[k] == List(…)` (R-17-LIST-5 via the value side).
				// TkReal joins as for a List element: the slot holds the
				// double's bit pattern (#284), so `f"{m[k]}"` printed it raw.
				// Every value kind keeps its exact type (finding #1148:
				// a Word64 value at or above 2 ** 63 read signed).
				if valTy != nil && valTy.Kind != TkBad {
					return valTy
				}
				// every `m[k]` is a V: the ownership IR reads it here
				// (ExprTypes); TypeOf keeps the lowerer's set above
				if valTy != nil && valTy.Kind != TkBad {
					if c.cr.ExprTypes == nil {
						c.cr.ExprTypes = make(map[parse.Expr]*TypeInfo)
					}
					c.cr.ExprTypes[x] = valTy
				}
			}
		}
		// R-09-IDX-12 / finding #464: `slice(m, lo..hi)` returns a value
		// of the same kind as its source — on a Map(K, V), the Map(K, V)
		// of the entries whose key is in range; on a Set(T), the Set(T).
		// (Finding #114 had typed the Map form as List(V), the values.)
		if _, isRange := x.Index.(*parse.RangeExpr); isRange &&
			arrTy != nil && (arrTy.Kind == TkCollection || arrTy.Kind == TkSet) {
			return arrTy
		}
		// ... and on a List or a String, the List or String of the run
		// (R-17-LIST-13): untyped, `for p in slice(xs, 1..2)` bound p with
		// no type and a field read on it fell to the run-time field
		// dictionary (finding #932).
		if x.Via == "slice" && arrTy != nil && (arrTy.Kind == TkSequence || IsText(arrTy)) {
			return arrTy
		}
		// Finding #261: a scalar subscript on a List(delta) keeps the
		// element's TkDecimal type so f"{xs[i]}" formats with the scale —
		// otherwise the delta element printed through the i128 generic path
		// as its raw scaled integer (e.g. 350 for 3.50).
		//
		// Finding #264: the same precise-element typing is needed for a
		// List of a Hardware fixed-width int (Uint32 / Uint64 / …). The
		// Hardware-op lowering (lowerHardwareOpCall) reads the operand's
		// HwBits to pick its native width and declines — falling through
		// to a path that emits 0 — when the operand types as BadType. So
		// `wrap_add(s[i], …)` over a List(Uint32) silently computed 0,
		// which is precisely what made random.brava's ChaCha8 unusable at
		// runtime. Returning the element's TypeInfo (which carries HwBits)
		// for these two scalar element kinds keeps the common (ptr- and
		// plain-integer-element) subscript forms BadType-tolerated and
		// their lowering unchanged.
		// A subscript by a list of positions (R-09-IDX-9: a List, Set or
		// yield-function call) gathers: the result is a List of the same
		// element type, not one element.
		// `xs.at(positions)` takes any Iterable of positions
		// (R-09-IDX-13), so it gathers whatever the positions' static
		// type (finding #719: an `Iterable(Id)` over a List(String)).
		if arrTy != nil && arrTy.Kind == TkSequence && (x.Via == "at" || c.isGatherIndex(x.Index)) {
			return arrTy
		}
		if arrTy != nil && arrTy.Kind == TkSequence {
			if _, isRange := x.Index.(*parse.RangeExpr); !isRange {
				elem := arrTy.Elem
				if elem == nil && len(arrTy.Params) >= 1 {
					elem = arrTy.Params[0]
				}
				// TkReal joins the precise-element set (the regenerated
				// SORTREAL matrix cell): a List(digits) slot holds the
				// double's BIT PATTERN (#284), so an untyped subscript
				// compared the raw bits against a real literal via
				// sitofp — `xs[1] <= 0.25` was astronomically false.
				//
				// Finding #403: TkSequence and TkString join too. A
				// nested-List read (`xs[1]` over List(List(E))) typed
				// BadType, so its `==` skipped the element-wise List
				// dispatch and compared seq handles by pointer
				// (R-17-LIST-5); a String element compared correctly
				// against a literal only via the #316 right-operand
				// fallback — `a[1] == b[1]` (both subscripts) still
				// pointer-compared.
				// An enumeration element (#431) formats by name / glyph.
				// Every element kind keeps its exact type (finding #1148).
				if elem != nil && elem.Kind != TkBad {
					return elem
				}
				// A generic body's `xs[i]` over List(T) is a T: an instance
				// lowers it at the type argument (finding #594: a Real
				// element read through a class field kept the erased word).
				if elem != nil && elem.Kind == TkTypeParam {
					return elem
				}
			}
		}
		return BadType
	case *parse.SafeNavExpr:
		c.markOptionalOperand(x.Object)
		c.checkExpr(x.Object)
		return BadType
	case *parse.ExistenceExpr:
		c.markOptionalOperand(x.X)
		c.checkExpr(x.X)
		return typeBoolean
	case *parse.AttrExpr:
		if pc := PositionTypeCall(x.X); pc != nil {
			c.checkExpr(pc.Args[0].Value)
			return BadType
		}
		xt := c.checkExpr(x.X)
		if x.Attr.Name == "old" {
			// The entry value has the parameter's type. checkEnsureAttrs
			// validates the use of the attribute.
			return xt
		}
		// Finding #417: `Day'first` / `Day'last` are enumeration values.
		if et := c.typeNameAttrType(x); et != nil {
			return et
		}
		if x.Attr.Name == "first" || x.Attr.Name == "last" {
			// A glyph subset's first and last members (#431).
			if id, ok := x.X.(*parse.IdentExpr); ok {
				if sym := c.cr.Refs[id]; sym != nil && sym.Kind == SymType && sym.Type != nil && sym.Type.CharSubset {
					return sym.Type
				}
			}
		}
		if x.Attr.Name == "first" || x.Attr.Name == "last" {
			// A range value's bounds are values of its element type
			// (R-09-RANGE-2, finding #1121): `r'first` of a Range(Day) is
			// a Day and formats by name, of a Range(Word64) an unsigned
			// word. It was untyped, so it read as its storage word.
			if el := RangeValueElem(c.cr, x.X); el != nil && el.Kind != TkBad {
				return el
			}
		}
		if x.Attr.Name == "code" || x.Attr.Name == "bits" {
			return typeIntegral // m'code, T'bits: static Integral (#431)
		}
		if x.Attr.Name == "first" || x.Attr.Name == "last" {
			// An unsigned 64-bit word type's bounds are values of the
			// type, so they order and print unsigned (finding #506).
			if id, ok := x.X.(*parse.IdentExpr); ok {
				if sym := c.cr.Refs[id]; sym != nil && sym.Kind == SymType && (IsWord(sym.Type) || IsWide(sym.Type)) {
					return sym.Type
				}
			}
		}
		return BadType
	}
	return BadType
}

// iteratorNextType types `next(mutable it)` on a compiler-provided
// iterator (§6.4.1, R-06-ITER-1; `next` is contextual, R-01-CONTEXTUAL-1):
// `it` is an `Iterator(T)` value — a ListIterator(T), SetIterator(T) or
// the iterator of an Iterable(T) such as a yield-function result — and
// the call returns `@T`, advancing `it` in place. A Map's
// CollectionIterator(K, V) is an Iterator(KeyValue(K, V)): `next` on it
// returns `@KeyValue(K, V)` (R-17-MAP-9). Returns nil for any other call.
func (c *checker) iteratorNextType(x *parse.CallExpr) *TypeInfo {
	id, ok := x.Func.(*parse.IdentExpr)
	if !ok || id.Name.Name != "next" || len(x.Args) != 1 || !x.Args[0].Mutable {
		return nil
	}
	sym := c.cr.Refs[id]
	if sym == nil || sym.Kind != SymFunction || sym.Decl != nil {
		return nil
	}
	at := c.cr.TypeOf[x.Args[0].Value]
	if !c.isIteratorType(at) {
		return nil
	}
	switch len(at.Params) {
	case 1:
		c.cr.IteratorNext[x] = at.Params[0]
		return OptionalOf(at.Params[0])
	case 2:
		kv := c.keyValueType(at.Params)
		if kv == nil {
			c.errorf(parse.NodeSpan(x), "E_TYPE",
				"next(mutable it) on a CollectionIterator(K, V) returns @KeyValue(K, V), declared in package Collections (R-17-MAP-9); add `use Collections`")
			return BadType
		}
		c.cr.IteratorNext[x] = kv
		return OptionalOf(kv)
	}
	return nil
}

// keyValueType returns the Collections group KeyValue(K, V) instantiated
// at args, the element of a Map's CollectionIterator(K, V) (R-17-MAP-9),
// or nil when package Collections is not in scope.
func (c *checker) keyValueType(args []*TypeInfo) *TypeInfo {
	var sym *Symbol
	if pkg := c.scope.Lookup("Collections"); pkg != nil && pkg.Kind == SymPackage && pkg.Members != nil {
		if ms := pkg.Members.Symbols["KeyValue"]; len(ms) > 0 {
			sym = ms[0]
		}
	}
	if sym == nil {
		sym = c.scope.Lookup("KeyValue")
	}
	if sym == nil || sym.Kind != SymType || sym.Type == nil || sym.Type.Kind != TkGroup {
		return nil
	}
	d, ok := sym.Decl.(*parse.GroupDecl)
	if !ok || len(d.Params) != len(args) {
		return nil
	}
	names := make([]string, len(d.Params))
	for i, p := range d.Params {
		names[i] = p.Name.Name
	}
	return instantiateNames(c.cr, sym.Type, args, names)
}

// isIteratorType reports whether ti is an instance of Core's Iterator(T)
// contract (ListIterator / SetIterator / CollectionIterator type as one,
// resolveSpecBuiltinType).
func (c *checker) isIteratorType(ti *TypeInfo) bool {
	if ti == nil || ti.Kind != TkContract || len(ti.Params) == 0 {
		return false
	}
	sym := c.scope.Lookup("Iterator")
	if sym == nil || sym.Type == nil {
		return false
	}
	if ti == sym.Type || ti.InstanceOf == sym.Type {
		return true
	}
	for _, inst := range c.cr.Instances[sym.Type] {
		if inst == ti {
			return true
		}
	}
	return false
}

// positionOpType types a call of the universe position operations
// (R-02-POS-4), or returns nil.
func (c *checker) positionOpType(x *parse.CallExpr) *TypeInfo {
	op := universePositionOp(c.cr, x)
	switch {
	case op == "":
		return nil
	case op == "next" || op == "previous":
		return &TypeInfo{Kind: TkRef, Elem: typeIntegral}
	}
	var ts []*TypeInfo
	for _, a := range x.Args {
		t := c.cr.TypeOf[a.Value]
		if t != nil && t.Kind == TkRef { // an @Position read after its `?` guard
			t = t.Elem
		}
		if !isIntegerType(t) {
			return nil
		}
		ts = append(ts, t)
	}
	// `min(a, b)` / `max(a, b)` of two values of one declared integer
	// type is that type (Math: `min(a: T: Discrete, b: T) return T`):
	// a Word64 result reads unsigned (finding #1148).
	if (op == "min" || op == "max") && len(ts) == 2 && !isUntypedNumeric(ts[0]) &&
		c.sameNominal(ts[0], ts[1]) {
		return ts[0]
	}
	return typeIntegral
}

// universePositionOp returns the name of the universe position operation
// x calls — next(p), previous(p), midpoint(a, b), min(a, b), max(a, b)
// (R-02-POS-4) — or "" when x calls something else (a user function of
// that name included).
func universePositionOp(cr *CheckResult, x *parse.CallExpr) string {
	id, ok := x.Func.(*parse.IdentExpr)
	if !ok {
		return ""
	}
	sym := cr.Refs[id]
	if sym == nil || sym.Kind != SymFunction || sym.Decl != nil {
		return ""
	}
	switch name := id.Name.Name; {
	case (name == "next" || name == "previous") && len(x.Args) == 1:
		if x.Args[0].Mutable {
			// `next(mutable it)` is the Iterator loan (§6.4.1), never
			// the position step, which takes its position by value.
			return ""
		}
		return name
	case (name == "midpoint" || name == "min" || name == "max") && len(x.Args) == 2:
		return name
	}
	return ""
}

// UniversePositionOp is universePositionOp for the lowerer.
func UniversePositionOp(cr *CheckResult, x *parse.CallExpr) string {
	return universePositionOp(cr, x)
}

// isIntegerType reports whether ti is an integer type (a range, Byte,
// Integral, a word range).
func isIntegerType(ti *TypeInfo) bool {
	if ti == nil {
		return false
	}
	switch ti.Kind {
	case TkRange, TkByte, TkIntegral, TkCountable:
		return true
	}
	return false
}

// resultAttrType types `f'result(n)` inside f's own contract: the n-th
// declared result type, so the exact-integer analysis knows its range
// (finding #506: an ensure identity over word results). Nil otherwise.
func (c *checker) resultAttrType(x *parse.CallExpr) *TypeInfo {
	at, ok := x.Func.(*parse.AttrExpr)
	if !ok || at.Attr.Name != "result" || len(x.Args) != 1 || c.currentFn == nil {
		return nil
	}
	id, ok := at.X.(*parse.IdentExpr)
	if !ok || id.Name.Name != c.currentFn.Name.Name {
		return nil
	}
	lit, ok := x.Args[0].Value.(*parse.IntLiteral)
	if !ok {
		return nil
	}
	n := parseIntLit(lit.Text)
	sym := c.cr.Symbols[c.currentFn]
	if sym == nil || sym.Type == nil || n < 1 || int(n) > len(sym.Type.Returns) {
		return nil
	}
	return sym.Type.Returns[n-1]
}

// exprType looks up a previously-typed expression.
func exprType(cr *CheckResult, e parse.Expr) (*TypeInfo, bool) {
	t, ok := cr.TypeOf[e]
	return t, ok
}

// checkReturnAgainstSignature reports if a return statement's value
// count disagrees with the enclosing function's declared return list.
// The strict per-value type check was removed because the current
// resolver produces many false positives (implicit T↔@T promotion,
// enum-int conversions, unnamed-kind placeholders); the lowering pass
// tolerates the resulting IR. Arity checking remains: it catches the
// common bug of declaring `return Integer, Integer` but writing
// `return x` in the body.
//
// A call-site proxy is allowed: `return f()` where f returns N values
// forwards all N values even though the statement has a single Value
// node. We detect the proxy when the single value is a CallExpr whose
// target declares the right number of returns.
func (c *checker) checkReturnAgainstSignature(st *parse.ReturnStmt) {
	if c.currentFn == nil {
		return
	}
	sym := c.cr.Symbols[c.currentFn]
	if sym == nil || sym.Type == nil {
		return
	}
	want := sym.Type.Returns
	if len(want) == 0 && len(st.Values) > 0 {
		c.errorf(parse.NodeSpan(st), "E3002",
			"function %q declares no return type but returns %d value(s)",
			c.currentFn.Name.Name, len(st.Values))
		return
	}
	if len(want) > 0 && len(st.Values) == 0 {
		c.errorf(parse.NodeSpan(st), "E3003",
			"function %q must return %d value(s)", c.currentFn.Name.Name, len(want))
		return
	}
	if len(want) != len(st.Values) {
		// Call-site proxy: `return f()` propagates f's returns.
		if len(st.Values) == 1 {
			if call, ok := st.Values[0].(*parse.CallExpr); ok {
				if id, ok := call.Func.(*parse.IdentExpr); ok {
					if sym2, ok := c.cr.Refs[id]; ok && sym2 != nil && sym2.Type != nil {
						if len(sym2.Type.Returns) == len(want) {
							return
						}
					}
				}
			}
		}
		c.errorf(parse.NodeSpan(st), "E3004",
			"function %q returns %d value(s), got %d",
			c.currentFn.Name.Name, len(want), len(st.Values))
		return
	}
	// R-08-NONE-2: `return NONE` needs an `@T` result in that position.
	for i, v := range st.Values {
		if w := want[i]; w != nil && isNoneRef(v) && w.Kind != TkRef && w.Kind != TkBad && w.Kind != TkTypeParam {
			c.errorf(parse.NodeSpan(v), "E_NONE_CONTEXT",
				"NONE may appear only where the expected type is @T; %q returns %s",
				c.currentFn.Name.Name, c.typeName(w))
		}
	}
}

// assignable reports whether a value of type `from` can be used where
// `to` is expected. The predicate is lenient: TkBad on either side
// accepts silently (to avoid cascading errors), any numeric kind is
// compatible with any other numeric kind, and otherwise kinds must
// match exactly. The real Brava type system is richer than this, but
// the relaxed predicate avoids false positives on the corpus while
// still catching classic errors like assigning a String to an
// Integer.
func assignable(from, to *TypeInfo) bool {
	if from == nil || to == nil {
		return true
	}
	if from.Kind == TkBad || to.Kind == TkBad {
		return true
	}
	if isNumeric(from.Kind) && isNumeric(to.Kind) {
		return true
	}
	if from.Kind == to.Kind {
		return true
	}
	// A union variant can decay to its parent union type via TypeInfo
	// identity; we don't attempt to verify that here.
	return false
}

func isNumeric(k TypeKind) bool {
	switch k {
	case TkIntegral, TkCountable, TkReal, TkRange, TkByte, TkChar:
		return true
	}
	return false
}

// typeName returns the user-visible display name of ti when the
// caller has access to the CheckResult. Falls back to structural
// rendering when ti is not bound to a Symbol.
func (c *checker) typeName(ti *TypeInfo) string {
	return DisplayName(c.cr, ti)
}

// checkCallArity verifies that a call site passes the right number of
// arguments AND picks the specific overload that matches the argument
// types. The resolved overload is written to cr.Overload so the
// lowering pass can mangle to the exact target.
//
// Overload selection is a three-step score:
//
//  1. Filter candidates whose arity is compatible (default-valued
//     parameters count as optional).
//  2. For each surviving candidate, compare parameter types to
//     argument types using the assignable predicate; assign a
//     score (the same declared type = 3, the same kind = 2,
//     compatible = 1, incompatible = 0).
//  3. Pick the candidate with the highest total score. Ties are
//     broken by source order (first definition wins).
//
// Unresolved callees (built-ins) and non-function symbols are accepted
// without modification.
func (c *checker) checkCallArity(call *parse.CallExpr) {
	if mem, ok := call.Func.(*parse.MemberExpr); ok {
		c.checkQualifiedCallArity(call, mem)
		return
	}
	id, ok := call.Func.(*parse.IdentExpr)
	if !ok {
		return
	}
	sym, ok := c.cr.Refs[id]
	if !ok || sym == nil || sym.Kind != SymFunction {
		return
	}
	// `count(r)` of a range value is the range's own operation (R-09-RANGE-2,
	// finding #1086): a range is an Iterable, and the Query source view (which
	// would materialise it as a List) is for the other sources. Under `use
	// Query` the name binds Query's `count(s: List(T))`; the call is the
	// universe's measure of the range instead, as without `use Query`.
	if id.Name.Name == "count" && len(call.Args) == 1 && call.Args[0].Name.Name == "" && sym.Decl != nil &&
		InCorePackage(sym, "Query") {
		if at := c.cr.TypeOf[call.Args[0].Value]; IsRangeValue(at) {
			for _, s := range c.scope.LookupAll("count") {
				if s != nil && s.Kind == SymFunction && s.Decl == nil && s.Scope != nil && s.Scope.Kind == ScopeUniverse {
					c.cr.Refs[id] = s
					sym = s
					break
				}
			}
		}
	}
	candidates := []*Symbol{sym}
	if sym.Scope != nil {
		if all, ok := sym.Scope.Symbols[sym.Name]; ok && len(all) > 0 {
			candidates = all
		}
	}
	// A name the prelude binds as a function (to_string, count, ...) is
	// one Core overload family that packages extend (R-12-COLL-2): when
	// the unit declares a member itself, a local `to_string(b: Box)` and
	// Clock's `to_string(d: Duration)` are both candidates for
	// `to_string(d)` (finding #521). When none of the declared members
	// fits, the prelude's own form remains, which the lowerer provides.
	preludeName := c.isPreludeFunction(sym.Name)
	coreFamily := preludeName && c.isOwnPackageScope(sym.Scope)
	if coreFamily {
		candidates = append(append([]*Symbol{}, candidates...), c.importedFunctions(sym.Name)...)
	} else if c.cr.ListOps != nil && len(c.cr.ListOps.Symbols[sym.Name]) > 0 {
		// List's operation of this name and the unit's or an import's
		// are one Core family (R-03-STRING-1, R-12-COLL-2): `split(s,
		// ",")` beside Parse's split(s, built)
		candidates = append(append(append([]*Symbol{}, candidates...), c.importedFunctions(sym.Name)...), c.cr.ListOps.Symbols[sym.Name]...)
	}
	// Finding #238: a stdlib function reachable through several import
	// paths (its class scope, the Collections re-export, the user's
	// `use`) appears multiple times in the overload list — the same
	// *parse.FunctionDecl wrapped by distinct Symbols. Counting those
	// duplicates as competing overloads makes a single-declaration
	// function (e.g. `sort_minrun`) report "N overloads match equally"
	// and inflates a genuine pair into a larger spurious tie. Collapse
	// candidates that wrap the same Decl before scoring; nil-Decl stubs
	// (universe built-ins) are left intact since they auto-fit anyway.
	candidates = dedupByDecl(candidates)
	if file := c.cr.RefFile[id]; file != nil {
		// a private function is a candidate only in its own file
		// (R-12-MULTIFILE-11, finding #2595)
		own := candidates[:0:0]
		for _, cand := range candidates {
			if cand == nil || cand.Visibility != Private || cand.File == nil || cand.File == file {
				own = append(own, cand)
			}
		}
		if len(own) > 0 {
			candidates = own
		}
	}
	nargs := len(call.Args)

	// Collect argument types once so we do not re-walk on every
	// candidate.
	argTypes := make([]*TypeInfo, nargs)
	for i, a := range call.Args {
		argTypes[i] = c.cr.TypeOf[a.Value]
	}

	type scored struct {
		sym   *Symbol
		score int
	}
	var arityOK []*Symbol
	for _, cand := range candidates {
		lo, hi := functionArity(cand)
		if hi < 0 {
			// Unknown signature — treat as auto-fit and stop.
			c.cr.Overload[call] = cand
			return
		}
		if nargs >= lo && nargs <= hi {
			arityOK = append(arityOK, cand)
		}
	}
	if len(arityOK) == 0 {
		lo, hi := functionArity(sym)
		if lo == hi {
			c.errorf(parse.NodeSpan(call), "E3001",
				"call to %q: expected %d argument(s), got %d",
				sym.Name, lo, nargs)
		} else {
			c.errorf(parse.NodeSpan(call), "E3001",
				"call to %q: expected %d..%d argument(s), got %d",
				sym.Name, lo, hi, nargs)
		}
		return
	}

	// R-02-CONV-1 (finding #458): keep only the candidates every argument
	// can bind to; when none fits, the call is a type error.
	// R-11-NAMED-1 (finding #498): a named argument matches the parameter
	// of that name; an overload without such a parameter is not a
	// candidate.
	arityOK = filterNamesFit(call, arityOK)
	// The same holds for an imported member of the family when the call
	// operates on a collection (StringOps' `append(b: StringBuilder, s:
	// String)` beside the prelude's `append(xs, x)`).
	if coreFamily || preludeName && (c.collectionFirstArg(call) || preludeTakesAnyValue[sym.Name]) {
		var fit []*Symbol
		for _, cand := range arityOK {
			if i, _ := c.firstArgMismatch(call, cand); i < 0 {
				fit = append(fit, cand)
			}
		}
		if len(fit) == 0 {
			// The name resolved to another package's member that the first
			// argument does not fit (Clock's `to_string(d: Duration)` for
			// `to_string(entry.name)` of an OsName, finding #798): the one
			// imported member the argument fits is the callee, the function
			// the lowerer calls by the argument's class.
			if !coreFamily {
				var own []*Symbol
				for _, cand := range dedupByDecl(c.importedFunctions(sym.Name)) {
					if lo, hi := functionArity(cand); nargs >= lo && nargs <= hi {
						if i, _ := c.firstArgMismatch(call, cand); i < 0 {
							own = append(own, cand)
						}
					}
				}
				if len(own) == 1 {
					c.cr.Overload[call] = own[0]
				}
			}
			if c.cr.Overload[call] == nil {
				// no declared member fits: the prelude's own form
				if c.cr.PreludeCalls == nil {
					c.cr.PreludeCalls = map[*parse.CallExpr]bool{}
				}
				c.cr.PreludeCalls[call] = true
			}
			return
		}
		arityOK = fit
	}
	arityOK = c.filterArgCompatible(call, sym.Name, arityOK)
	if len(arityOK) == 0 {
		return
	}
	arityOK = c.filterResultContract(call, sym.Name, arityOK)
	if len(arityOK) == 0 {
		return
	}
	arityOK = c.filterContracts(call, arityOK)
	if c.glyphLiteralAmbiguous(call, sym.Name, arityOK) { // R-02-GLYPH-5 (#431)
		return
	}

	// Score each surviving candidate.
	var best *Symbol
	bestScore := -1
	bestCount := 0
	for _, cand := range arityOK {
		fd, ok := cand.Decl.(*parse.FunctionDecl)
		if !ok {
			continue
		}
		score := 0
		// Each argument is scored against the parameter it binds to —
		// by name for a named argument (finding #498).
		bound := callParamTypes(call, cand)
		for i := 0; i < nargs && i < len(fd.Params); i++ {
			paramType := BadType
			if i < len(bound) {
				paramType = bound[i]
			} else if cand.Type != nil && i < len(cand.Type.Params) {
				paramType = cand.Type.Params[i]
			}
			switch {
			case argTypes[i] == nil || paramType == nil:
				score += 1
			case c.seqElemMatch(argTypes[i], paramType) > 0:
				// List(String) against List(String) beside List(OsName)
				// (File.join_path, finding #720): the element decides.
				score += 3
			case c.seqElemMatch(argTypes[i], paramType) < 0:
				// Sequences of different element types: no credit.
			case argTypes[i].Kind != TkBad && c.sameNominal(argTypes[i], paramType):
				// The argument's own declared type (finding #499): two
				// overloads whose parameters are different groups or
				// classes share a Kind, so a Kind match alone tied them
				// and the first declaration won for both calls.
				score += 3
			case argTypes[i].Kind == paramType.Kind:
				score += 2
			case assignable(argTypes[i], paramType):
				score += 1
			}
		}
		switch {
		case score > bestScore:
			bestScore = score
			best = cand
			bestCount = 1
		case score == bestScore:
			bestCount++
		}
	}
	// Ambiguity: two or more overloads tie at the best score AND at
	// least one argument is an untyped numeric literal. Untyped literals
	// have no inherent type (§1.4); a position fitted by more than one
	// candidate is therefore not resolvable. Typed arguments (idents,
	// explicit constructor calls) anchor a single candidate, so ties on
	// those are tolerated and resolved by source order.
	if bestCount > 1 && hasUntypedLiteralArg(call) {
		c.errorf(parse.NodeSpan(call), "E_NAME_AMBIGUOUS",
			"call to %q is ambiguous: %d overloads match equally",
			sym.Name, bestCount)
		return
	}
	if best != nil {
		c.cr.Overload[call] = best
		normaliseCallArgs(call, best)
		c.markGlyphArgs(call, best)
		c.checkArgInjections(call, best)
	}
}

// dedupByDecl collapses overload candidates that wrap the same
// underlying declaration (finding #238). Symbols with a nil Decl
// (universe built-in stubs) are always kept — they carry no Decl
// identity to compare and short-circuit overload scoring via auto-fit.
// Order is preserved so source-order tie-breaking is unaffected.
func dedupByDecl(candidates []*Symbol) []*Symbol {
	seen := make(map[parse.Node]bool, len(candidates))
	out := candidates[:0:0]
	for _, c := range candidates {
		if c == nil {
			continue
		}
		if c.Decl == nil {
			out = append(out, c)
			continue
		}
		if seen[c.Decl] {
			continue
		}
		seen[c.Decl] = true
		out = append(out, c)
	}
	return out
}

// hasUntypedLiteralArg reports whether any positional argument is a
// numeric literal with no explicit type context. Used by overload
// resolution to flag ambiguity: a typed argument anchors a single
// overload, an untyped literal does not.
func hasUntypedLiteralArg(call *parse.CallExpr) bool {
	for _, a := range call.Args {
		switch a.Value.(type) {
		case *parse.IntLiteral, *parse.RealLiteral:
			return true
		}
	}
	return false
}

// functionArity returns the [min, max] number of arguments accepted by
// a function symbol. A negative max means "unknown" (built-in or
// unresolved signature).
// declParams are the declared parameters of a function's declaration: a
// function's, or a gateway's `is external` binding's (Io.print_line).
func declParams(decl parse.Node) ([]parse.Parameter, bool) {
	switch fd := decl.(type) {
	case *parse.FunctionDecl:
		return fd.Params, true
	case *parse.ExternalFunction:
		return fd.Params, true
	}
	return nil, false
}

func functionArity(sym *Symbol) (int, int) {
	if sym == nil || sym.Decl == nil {
		return 0, -1
	}
	params, ok := declParams(sym.Decl)
	if !ok {
		return 0, -1
	}
	total := len(params)
	required := 0
	for _, p := range params {
		if p.Default == nil {
			required++
		}
	}
	return required, total
}

// typeBinary returns the TypeInfo of a binary expression based on the
// operator and the operand types. For comparisons the result is
// boolean; for arithmetic the result follows the left-hand side.
// isPreludeFunction reports whether the universe scope binds name as a
// function (the Core overload families, §12.12).
func (c *checker) isPreludeFunction(name string) bool {
	for cur := c.scope; cur != nil; cur = cur.Parent {
		if cur.Parent == nil {
			for _, s := range cur.Symbols[name] {
				if s != nil && s.Kind == SymFunction {
					return true
				}
			}
		}
	}
	return false
}

// preludeTakesAnyValue names the prelude functions whose own form
// accepts a value of any type (to_string formats any Formattable value,
// its argument checked by ruleFormattableOperand).
var preludeTakesAnyValue = map[string]bool{"to_string": true}

// collectionFirstArg reports whether call's first argument is a built-in
// collection or channel, the operand of the prelude's collection
// operations, or a group or class, whose own member of the family
// (Parse's `length(m: Match)`) the call reaches through its type.
func (c *checker) collectionFirstArg(call *parse.CallExpr) bool {
	if len(call.Args) == 0 {
		return false
	}
	ti := c.cr.TypeOf[call.Args[0].Value]
	return ti != nil && (isCollectionKind(ti.Kind) || ti.Kind == TkChannel || isRecordKind(ti.Kind))
}

// isOwnPackageScope reports whether sc is the package scope of the unit
// being checked (its own declarations, not an import).
func (c *checker) isOwnPackageScope(sc *Scope) bool {
	if sc == nil || sc.Kind != ScopePackage {
		return false
	}
	for cur := c.scope; cur != nil; cur = cur.Parent {
		if cur == sc {
			return true
		}
	}
	return false
}

// importedFunctions returns the public declared functions named name that
// the current scope chain imports.
func (c *checker) importedFunctions(name string) []*Symbol {
	var out []*Symbol
	for cur := c.scope; cur != nil; cur = cur.Parent {
		for _, imp := range cur.Imports {
			for _, s := range imp.Symbols[name] {
				if s != nil && s.Kind == SymFunction && s.Visibility == Public && s.Decl != nil {
					out = append(out, s)
				}
			}
		}
	}
	return out
}

// userOperatorResult types an arithmetic operator whose left operand is a
// class or group with operator functions (R-01-OP_OVERLOAD-1): the result
// is the return type of the operator function whose two parameters match
// the operands. Clock's `-` is (Duration, Duration) -> Duration,
// (Timestamp, Duration) -> Timestamp and (Timestamp, Timestamp) ->
// SignedDuration, so the right operand decides (finding #521). nil when no
// operator function matches (the caller falls back to typeBinary).
func (c *checker) userOperatorResult(op scan.TokenKind, lt, rt *TypeInfo) *TypeInfo {
	name := map[scan.TokenKind]string{scan.PLUS: "+", scan.MINUS: "-", scan.STAR: "*"}[op]
	if name == "" || lt == nil || rt == nil || (lt.Kind != TkClass && lt.Kind != TkGroup) {
		return nil
	}
	same := func(a, b *TypeInfo) bool {
		if a == b {
			return true
		}
		if a == nil || b == nil || a.Kind != b.Kind {
			return false
		}
		if a.Kind != TkClass && a.Kind != TkGroup {
			return false
		}
		// An imported class may display as its kind word, so two distinct
		// TypeInfo nodes are the same type only when their fields agree
		// by name and by type node.
		if len(a.Fields) == 0 || len(a.Fields) != len(b.Fields) {
			return false
		}
		for i := range a.Fields {
			if a.Fields[i].Name != b.Fields[i].Name || a.Fields[i].Type != b.Fields[i].Type {
				return false
			}
		}
		return true
	}
	var found *TypeInfo
	consider := func(sym *Symbol) bool {
		for _, s := range append([]*Symbol{sym}, sym.Overloads...) {
			if s == nil || s.Kind != SymFunction || s.Type == nil || len(s.Type.Params) != 2 || len(s.Type.Returns) != 1 {
				continue
			}
			if !same(s.Type.Params[0], lt) {
				continue
			}
			p1 := s.Type.Params[1]
			aggregate := rt.Kind == TkClass || rt.Kind == TkGroup
			if aggregate && !same(p1, rt) {
				continue
			}
			if !aggregate && p1 != nil && (p1.Kind == TkClass || p1.Kind == TkGroup) {
				continue
			}
			found = s.Type.Returns[0]
			return true
		}
		return false
	}
	for cur := c.scope; cur != nil; cur = cur.Parent {
		for _, sym := range cur.Symbols[name] {
			if sym != nil && consider(sym) {
				return found
			}
		}
		for _, imp := range cur.Imports {
			for _, sym := range imp.Symbols[name] {
				if sym != nil && sym.Visibility == Public && consider(sym) {
					return found
				}
			}
		}
	}
	return nil
}

func typeBinary(op scan.TokenKind, lt, rt *TypeInfo) *TypeInfo {
	// The delta operand sets the result scale in either product order.
	if op == scan.STAR && IsExact(rt) && lt != nil && (lt.Kind == TkRange || lt.Kind == TkIntegral) {
		return rt
	}
	switch op {
	case scan.EQEQ, scan.SLASHEQ, scan.LT, scan.GT, scan.LTEQ, scan.GTEQ,
		scan.KW_AND, scan.KW_OR, scan.KW_IN:
		return typeBoolean
	case scan.PLUS, scan.MINUS, scan.STAR, scan.SLASH, scan.STARSTAR, scan.KW_MOD,
		scan.KW_BAND, scan.KW_BOR, scan.KW_BXOR, scan.KW_SHL, scan.KW_SHR:
		if lt != nil && lt.Kind != TkBad {
			return lt
		}
		return rt
	}
	return BadType
}

// isGatherIndex reports whether a subscript index denotes several positions:
// a List / Set value or a call of a yield function (R-09-IDX-9).
func (c *checker) isGatherIndex(e parse.Expr) bool {
	if ti := c.cr.TypeOf[e]; ti != nil && (ti.Kind == TkSequence || ti.Kind == TkSet) {
		return true
	}
	call, ok := e.(*parse.CallExpr)
	if !ok {
		return false
	}
	id, ok := call.Func.(*parse.IdentExpr)
	if !ok {
		return false
	}
	sym := c.cr.Refs[id]
	if sym == nil {
		return false
	}
	fd, ok := sym.Decl.(*parse.FunctionDecl)
	return ok && fd.Yields
}

// seqElemMatch compares the element types of two sequence (or set)
// types: 1 when they agree (the same nominal type, or the same kind of
// an unnamed one), -1 when both are known and differ, 0 otherwise (not
// both sequences, or an element unknown or generic).
func (c *checker) seqElemMatch(a, b *TypeInfo) int {
	if a == nil || b == nil || a.Kind != b.Kind || (a.Kind != TkSequence && a.Kind != TkSet) {
		return 0
	}
	elem := func(t *TypeInfo) *TypeInfo {
		if t.Elem != nil {
			return t.Elem
		}
		if len(t.Params) >= 1 {
			return t.Params[0]
		}
		return nil
	}
	ea, eb := elem(a), elem(b)
	if ea == nil || eb == nil || ea.Kind == TkBad || eb.Kind == TkBad ||
		ea.Kind == TkTypeParam || eb.Kind == TkTypeParam {
		return 0
	}
	if ea.Kind != eb.Kind {
		return -1
	}
	if ea.Kind == TkGroup || ea.Kind == TkClass || ea.Kind == TkUnion || ea.Kind == TkEnum {
		if c.sameNominal(ea, eb) {
			return 1
		}
		return -1
	}
	return 1
}

// checkInvariants types the `invariant` clauses of a loop header: each is a
// Boolean (R-10-INVARIANT-2); purity is checkRequirePurity's pass.
func (c *checker) checkInvariants(invs []parse.Expr) {
	for _, inv := range invs {
		ti := c.checkExpr(inv)
		if ti != nil && ti.Kind != TkBad && ti.Kind != TkBoolean {
			c.errorf(parse.NodeSpan(inv), "E_TYPE",
				"a loop invariant must be a Boolean (R-10-INVARIANT-2), got %s", DisplayName(c.cr, ti))
		}
	}
}

// qualifiedCollectionResult types a package-qualified call into Core's
// Collections that returns its first operand's collection: the updaters
// (collectionUpdaterReturnsReceiver), the element store `set`, and the
// algebra `merge` / `intersect` / `difference` (finding #2290). nil for
// any other call.
func (c *checker) qualifiedCollectionResult(x *parse.CallExpr) *TypeInfo {
	mem, ok := x.Func.(*parse.MemberExpr)
	if !ok || len(x.Args) < 2 || x.Args[0].Name.Name != "" {
		return nil
	}
	obj, ok := mem.Object.(*parse.IdentExpr)
	if !ok {
		return nil
	}
	pkg := c.cr.Refs[obj]
	if pkg == nil || pkg.Kind != SymPackage || pkg.Name != "Collections" {
		return nil
	}
	at := c.cr.TypeOf[x.Args[0].Value]
	if at == nil || at.Kind == TkBad || IsBounded(at) {
		return nil
	}
	name := mem.Member.Name
	if collectionUpdaterReturnsReceiver(name, at) {
		return at
	}
	switch name {
	case "set":
		if at.Kind == TkSequence {
			return at
		}
	case "merge", "intersect", "difference":
		switch at.Kind {
		case TkSequence, TkSet, TkCollection:
			return at
		}
	}
	return nil
}

// collectionUpdaterReturnsReceiver reports whether the universe-stub
// collection updater name, applied to a receiver of type at, returns
// the receiver's collection type (§17.1; finding #786).
func collectionUpdaterReturnsReceiver(name string, at *TypeInfo) bool {
	if IsBounded(at) {
		return false // boundedCallResult types it and records the growth check
	}
	switch at.Kind {
	case TkSequence:
		switch name {
		case "append", "prepend", "insert", "remove":
			return true
		}
	case TkSet:
		return name == "add" || name == "remove"
	case TkCollection:
		return name == "put" || name == "remove"
	}
	return false
}

// witnessResult: the type a type argument of call names, where call's
// result is that type parameter (the argument in the parameter's
// position names a type, R-11-TYPEPARAM: a type passed as a value).
func (c *checker) witnessResult(call *parse.CallExpr) *TypeInfo {
	sym := c.cr.Overload[call]
	if sym == nil {
		switch f := call.Func.(type) {
		case *parse.IdentExpr:
			sym = c.cr.Refs[f]
		case *parse.MemberExpr:
			if id, ok := f.Object.(*parse.IdentExpr); ok {
				if ps := c.cr.Refs[id]; ps != nil && ps.Kind == SymPackage && ps.Members != nil {
					if syms := ps.Members.Symbols[f.Member.Name]; len(syms) == 1 {
						sym = syms[0]
					}
				}
			}
		}
	}
	if sym == nil || sym.Type == nil || sym.Type.Kind != TkFunc || len(sym.Type.Returns) != 1 {
		return nil
	}
	rt := sym.Type.Returns[0]
	if rt != nil && rt.Kind == TkContract && rt.InstanceOf != nil && len(rt.Params) == 2 && rt.Params[0] != nil && rt.Params[0].Kind == TkTypeParam {
		// `try_parse(T, s) return Result(T, String)`: the Result over the
		// named type
		for i, a := range call.Args {
			if i >= len(sym.Type.Params) {
				break
			}
			pt := sym.Type.Params[i]
			id, ok := a.Value.(*parse.IdentExpr)
			if !ok || pt == nil || pt.Kind != TkBad {
				continue
			}
			if ts := c.cr.Refs[id]; ts != nil && ts.Kind == SymType && ts.Type != nil && ts.Type.Kind != TkBad {
				return instantiate(c.cr, rt.InstanceOf, []*TypeInfo{ts.Type, rt.Params[1]})
			}
		}
		return nil
	}
	opt := false
	if rt != nil && rt.Kind == TkRef && rt.Elem != nil && rt.Elem.Kind == TkTypeParam {
		rt, opt = rt.Elem, true // `try_val(T, n) return @T`
	}
	if rt == nil || rt.Kind != TkTypeParam {
		return nil
	}
	for i, a := range call.Args {
		if i >= len(sym.Type.Params) {
			break
		}
		pt := sym.Type.Params[i]
		id, ok := a.Value.(*parse.IdentExpr)
		// the parameter the type argument fills: a bare type name (`val(T,
		// n)`, which the resolver leaves without a type) or the result's
		// own type parameter
		if !ok || pt == nil || !(pt.Kind == TkBad || (pt.Kind == TkTypeParam && pt.ParamName == rt.ParamName)) {
			continue
		}
		if ts := c.cr.Refs[id]; ts != nil && ts.Kind == SymType && ts.Type != nil && ts.Type.Kind != TkBad {
			if opt {
				return &TypeInfo{Kind: TkRef, Elem: ts.Type}
			}
			return ts.Type
		}
	}
	if opt {
		return nil
	}
	// a value argument of the result's own type parameter
	// (`bit_or(a: T: Discrete, b: T) return T` over Uint8 operands): its
	// type, which T is (the first operand the checker typed concretely)
	for i, a := range call.Args {
		if i >= len(sym.Type.Params) {
			break
		}
		pt := sym.Type.Params[i]
		if pt == nil || pt.Kind != TkTypeParam || pt.ParamName != rt.ParamName {
			continue
		}
		if at := c.cr.TypeOf[a.Value]; at != nil && at != typeIntegral && at.Kind != TkBad && at.Kind != TkTypeParam && !hasTypeParamTI(at) {
			return at
		}
	}
	return nil
}

// hasTypeParamTI reports a type parameter anywhere in ti.
func hasTypeParamTI(ti *TypeInfo) bool {
	return hasTypeParamDepth(ti, 0)
}

func hasTypeParamDepth(ti *TypeInfo, depth int) bool {
	if ti == nil || depth > 8 {
		return false
	}
	if ti.Kind == TkTypeParam {
		return true
	}
	if hasTypeParamDepth(ti.Elem, depth+1) || hasTypeParamDepth(ti.Key, depth+1) || hasTypeParamDepth(ti.Value, depth+1) {
		return true
	}
	for _, p := range ti.Params {
		if hasTypeParamDepth(p, depth+1) {
			return true
		}
	}
	return false
}

// scalarAbsMinMaxType is the type of the universe's `abs(x)`, `min(a, b)`
// or `max(a, b)` over one scalar numeric type: that type (R-06-STD-3),
// else nil (a collection or Position form, or operands of two types).
func scalarAbsMinMaxType(cr *CheckResult, name string, call *parse.CallExpr) *TypeInfo {
	want := 1
	if name != "abs" {
		want = 2
	}
	if len(call.Args) != want {
		return nil
	}
	var t *TypeInfo
	for _, a := range call.Args {
		if a.Name.Name != "" {
			return nil
		}
		at := cr.TypeOf[a.Value]
		if at == nil {
			return nil
		}
		switch at.Kind {
		case TkIntegral, TkCountable, TkRange, TkReal, TkDecimal:
		default:
			return nil
		}
		if t != nil && t != at {
			return nil
		}
		t = at
	}
	return t
}

// isScalarConversionTarget: a type a type-name call converts to (a
// number, a Boolean, a byte, a code point or an enumeration).
func isScalarConversionTarget(t *TypeInfo) bool {
	switch t.Kind {
	case TkIntegral, TkCountable, TkRange, TkReal, TkDecimal, TkBoolean, TkByte, TkChar, TkEnum:
		return true
	}
	return false
}

// selectProjectionType is the type of a `select` projection the checker
// leaves untyped, over the element type et: the element itself (`it`), a
// field of it named bare (`select(name)`, R-09-QUERY-2) or through the
// step's binder (`.from(s)...select(s.name)`); nil otherwise.
func selectProjectionType(e parse.Expr, et *TypeInfo, binder string) *TypeInfo {
	if et == nil {
		return nil
	}
	field := func(name string) *TypeInfo {
		if et.Kind != TkGroup && et.Kind != TkClass {
			return nil
		}
		for _, f := range et.Fields {
			if f.Name == name {
				return f.Type
			}
		}
		return nil
	}
	switch x := e.(type) {
	case *parse.IdentExpr:
		if x.Name.Name == "it" || x.Name.Name == binder {
			return et
		}
		return field(x.Name.Name)
	case *parse.MemberExpr:
		if id, ok := x.Object.(*parse.IdentExpr); ok && (id.Name.Name == "it" || id.Name.Name == binder) {
			return field(x.Member.Name)
		}
	}
	return nil
}

// chainBinder is the binder of the `from(s)` a query step's chain starts
// from, or "".
func chainBinder(call *parse.CallExpr) string {
	for x := call; x != nil; {
		m, ok := x.Func.(*parse.MemberExpr)
		if !ok {
			return ""
		}
		c, ok := m.Object.(*parse.CallExpr)
		if !ok {
			return ""
		}
		if cm, ok := c.Func.(*parse.MemberExpr); ok && cm.Member.Name == "from" && len(c.Args) == 1 {
			if id, ok := c.Args[0].Value.(*parse.IdentExpr); ok {
				return id.Name.Name
			}
			return ""
		}
		x = c
	}
	return ""
}

// hardwareOpType is the type of a call of one of Hardware's fixed-width
// integer operations whose first operand is a Hardware integer (HwBits),
// else nil.
func hardwareOpType(cr *CheckResult, call *parse.CallExpr) *TypeInfo {
	var op string
	switch f := call.Func.(type) {
	case *parse.MemberExpr:
		obj, ok := f.Object.(*parse.IdentExpr)
		if !ok || obj.Name.Name != "Hardware" {
			return nil
		}
		op = f.Member.Name
	case *parse.IdentExpr:
		op = f.Name.Name
	default:
		return nil
	}
	if len(call.Args) == 0 {
		return nil
	}
	at := cr.TypeOf[call.Args[0].Value]
	if at == nil || at.HwBits == 0 {
		return nil
	}
	switch op {
	case "bit_and", "bit_or", "bit_xor", "bit_not", "shift_left", "shift_right", "rotate_left", "rotate_right",
		"wrap_add", "wrap_sub", "wrap_mul", "set_bit", "clear_bit", "toggle_bit":
		return at
	case "bit":
		return typeBoolean
	case "count_ones", "count_zeros", "count_leading_zeros", "count_trailing_zeros":
		return typeIntegral
	}
	return nil
}

// foreignMethod is the function of a used package a method-form call
// `v.f(args)` names when exactly one visible function f of another unit
// takes v's class or group first (nominally) and the arguments after it,
// with a concrete result; and that result.
func (c *checker) foreignMethod(x *parse.CallExpr) (*Symbol, *TypeInfo) {
	mem, ok := x.Func.(*parse.MemberExpr)
	if !ok || c.scope == nil || c.cr.MethodOverload[x] != nil || c.cr.Overload[x] != nil {
		return nil, nil
	}
	if obj, ok := mem.Object.(*parse.IdentExpr); ok {
		if s := c.cr.Refs[obj]; s != nil && (s.Kind == SymPackage || s.Kind == SymType || s.Kind == SymGateway) {
			return nil, nil
		}
	}
	recv := c.cr.TypeOf[mem.Object]
	if recv == nil || recv.Kind == TkBad {
		recv = c.cr.ExprTypes[mem.Object] // a step of a chain
	}
	if recv == nil || hasTypeParamTI(recv) {
		return nil, nil
	}
	// a List receiver: a used package's generic function over List(T)
	// (`xs.distinct()`, `xs.first_or(d)` of Query), instantiated by the
	// receiver and the arguments
	listRecv := recv.Kind == TkSequence && recv.BoundedCap == 0 && seqElementType(recv) != nil
	if recv.Kind != TkGroup && recv.Kind != TkClass && !listRecv {
		return nil, nil
	}
	for _, f := range recv.Fields {
		if f.Name == mem.Member.Name {
			return nil, nil
		}
	}
	var found *Symbol
	var foundRT *TypeInfo
	for _, cand := range dedupByDecl(c.scope.LookupAll(mem.Member.Name)) {
		if cand == nil || cand.Kind != SymFunction || cand.Type == nil || cand.Type.Kind != TkFunc {
			continue
		}
		fd, ok := cand.Decl.(*parse.FunctionDecl)
		if !ok || fd == nil || len(fd.Params) != len(x.Args)+1 || len(cand.Type.Params) != len(fd.Params) || len(cand.Type.Returns) != 1 || fd.Body == nil {
			continue
		}
		if _, own := c.cr.Symbols[fd]; own {
			continue // the unit's own: resolveMethodCall's
		}
		if fd.Params[0].Mutable {
			continue
		}
		generic := mentionsTypeParamFn(cand.Type)
		var subst map[string]*TypeInfo
		if generic {
			p0 := LibraryCollectionView(cand.Type.Params[0]) // (Query's List(T) is the library class)
			if !listRecv || p0 == nil || p0.Kind != TkSequence || seqElementType(p0) == nil || seqElementType(p0).Kind != TkTypeParam {
				continue
			}
			subst = map[string]*TypeInfo{seqElementType(p0).ParamName: seqElementType(recv)}
			unifyTypeParams(cand.Type.Params[0], recv, subst) // (the checker's own binding, where it reaches)
		} else if listRecv || !c.sameNominal(recv, cand.Type.Params[0]) {
			continue
		}
		fits := true
		for i, a := range x.Args {
			at := c.cr.TypeOf[a.Value]
			pt := cand.Type.Params[i+1]
			if generic && hasTypeParamTI(pt) {
				switch {
				case pt.Kind == TkTypeParam && subst[pt.ParamName] != nil:
					pt = subst[pt.ParamName]
				case pt.Kind == TkFunc:
					fits = false // (a function-typed argument: the lowerer's)
				default:
					// a generic collection argument of the parameters the
					// receiver binds (`union(a: List(T), b: List(T))`,
					// finding #1265): its instance
					if ip := SubstituteInstance(c.cr, LibraryCollectionView(pt), subst); ip != nil && !hasTypeParamTI(ip) {
						pt = ip
					} else {
						fits = false
					}
				}
				if !fits {
					break
				}
			}
			if a.Name.Name != "" || a.Mutable || fd.Params[i+1].Mutable || at == nil || at.Kind == TkBad || methodArgScore(c, at, pt) == 0 {
				fits = false
				break
			}
		}
		if !fits {
			continue
		}
		rt := cand.Type.Returns[0]
		if generic {
			rt = SubstituteInstance(c.cr, rt, subst)
		}
		if fd.Yields {
			rt = &TypeInfo{Kind: TkSequence, Elem: rt} // a generator's call: the List of what it yields
		}
		if rt == nil || rt.Kind == TkBad || hasTypeParamTI(rt) {
			continue
		}
		if found != nil {
			return nil, nil // ambiguous: the lowerer's dispatch decides
		}
		found, foundRT = cand, rt
	}
	if found == nil {
		return nil, nil
	}
	return found, foundRT
}

// mentionsTypeParamFn reports a type parameter in a function type's
// parameters or results.
func mentionsTypeParamFn(ft *TypeInfo) bool {
	for _, p := range ft.Params {
		if hasTypeParamTI(p) {
			return true
		}
	}
	for _, r := range ft.Returns {
		if hasTypeParamTI(r) {
			return true
		}
	}
	return false
}

// typeCaseGlyph types a one-glyph literal of a `when` (or a range bound of
// one) whose subject is a CodePoint or a glyph enumeration as that
// subject's member (R-02-GLYPH-4), as a binding to such a slot is
// (markGlyphLiteral); a literal that is no member keeps its type.
func (c *checker) typeCaseGlyph(v parse.Expr, subj *TypeInfo) {
	if r, ok := v.(*parse.RangeExpr); ok {
		c.typeCaseGlyph(r.Low, subj)
		c.typeCaseGlyph(r.High, subj)
		return
	}
	if subj == nil || v == nil {
		return
	}
	if ti := c.cr.TypeOf[v]; ti == nil || !IsText(ti) {
		return
	}
	switch {
	case subj.Kind == TkChar:
		if GlyphLiteralCode(v) >= 0 {
			c.cr.TypeOf[v] = subj
		}
	case subj.Kind == TkEnum && subj.EnumGlyphs != nil:
		text, plain := parse.GlyphText(v)
		if !plain {
			return
		}
		for _, g := range subj.EnumGlyphs {
			if g == text && g != "" {
				c.cr.TypeOf[v] = subj
				return
			}
		}
	}
}

// checkProvidedForm rejects a call of a compiler-provided operation whose
// arguments no form of the operation takes (R-12-PROVIDED-2, finding
// #1161): `abs` takes one number, `empty` / `pop` a PriorityQueue (the
// Collections class whose functions implement them). The operation's
// universe stub accepts any arguments, so without this check such a call
// reached code generation with no form to lower.
func (c *checker) checkProvidedForm(name string, call *parse.CallExpr) {
	if len(call.Args) == 0 || call.Args[0].Name.Name != "" {
		return
	}
	at := c.cr.TypeOf[call.Args[0].Value]
	if at == nil {
		return
	}
	switch name {
	case "abs":
		if len(call.Args) != 1 {
			return
		}
		switch at.Kind {
		case TkBoolean, TkChar, TkEnum, TkGroup, TkClass, TkUnion,
			TkSequence, TkSet, TkCollection, TkChannel, TkFunc:
			c.errorf(parse.NodeSpan(call), "E_TYPE",
				"no form of `abs` takes a %s: `abs` takes one number (R-12-PROVIDED-2)", c.typeName(at))
		}
	case "empty", "pop":
		switch at.Kind {
		case TkBoolean, TkIntegral, TkCountable, TkReal, TkChar, TkByte, TkRange,
			TkEnum, TkGroup, TkUnion, TkSequence, TkSet, TkCollection, TkChannel, TkFunc, TkDecimal:
			c.errorf(parse.NodeSpan(call), "E_TYPE",
				"no form of `%s` takes a %s: `%s` takes a PriorityQueue (R-12-PROVIDED-2)", name, c.typeName(at), name)
		}
	}
}

// compilerMethods are the method-form names the compiler provides with no
// declaration a scope binds: the chain's `.from` binder (§9.6.3) and the
// collection and String operations lowered by name. The query chain's
// steps are Query's functions (§17.2): with `use Query` they are bound,
// without it ruleQueryUse rejects them (finding #1265).
var compilerMethods = map[string]bool{
	"from": true, "to_map": true, "bytes": true, "iterator": true,
	"next": true, "count": true, "length": true, "size": true, "contains": true, "is_empty": true,
	"first": true, "last": true, "keys": true, "values": true,
	"fill": true,
}

// unresolvedMethod reports (E_UNRESOLVED_IDENTIFIER) a method-form call
// `v.f(args)` whose f names nothing: no function, field or compiler
// operation of that name is visible (R-12-RESOLVE-IDENT-1; the method
// form is `f(v, args)`, R-11-ARITY-1). Such a call used to pass the checker
// and be rejected by the old lowering (E_LOWER "unknown function").
func (c *checker) unresolvedMethod(call *parse.CallExpr) bool {
	m, ok := call.Func.(*parse.MemberExpr)
	if !ok || c.scope == nil || compilerMethods[m.Member.Name] {
		return false
	}
	if queryOnlySteps[m.Member.Name] || querySourceSteps[m.Member.Name] {
		// Query's (§17.2): bound by `use Query`, rejected without it
		c.ruleQueryUse(call)
		return c.queryUseReported[call]
	}
	if c.cr.MethodOverload[call] != nil || c.cr.Overload[call] != nil || c.cr.ForeignMethods[call] != nil || c.cr.CoreMethodOverload[call] != nil {
		return false
	}
	if obj, ok := m.Object.(*parse.IdentExpr); ok {
		if s := c.cr.Refs[obj]; s == nil || s.Kind == SymPackage || s.Kind == SymType || s.Kind == SymGateway {
			return false
		}
	}
	if tc, ok := m.Object.(*parse.CallExpr); ok {
		// a type named as the receiver (`List(Score).fill(n, v)`): a
		// type's operation, not a value's method form
		if id, ok := tc.Func.(*parse.IdentExpr); ok {
			if s := c.cr.Refs[id]; s == nil || s.Kind == SymType || s.Kind == SymTypeParam {
				return false
			}
		}
	}
	recv := c.cr.TypeOf[m.Object]
	if recv == nil || recv.Kind == TkBad {
		recv = c.cr.ExprTypes[m.Object]
	}
	if recv == nil || recv.Kind == TkBad || recv.Kind == TkTypeParam || recv.Kind == TkContract || hasTypeParamTI(recv) {
		return false
	}
	if recv.Kind == TkRef && recv.Elem != nil {
		recv = recv.Elem
	}
	for _, f := range recv.Fields {
		if f.Name == m.Member.Name {
			return false
		}
	}
	if len(c.scope.LookupAll(m.Member.Name)) > 0 {
		return false
	}
	c.errorf(m.Member.Span, "E_UNRESOLVED_IDENTIFIER",
		"no function named %q is visible: the method form `v.%s(...)` calls %s with v first (R-12-RESOLVE-IDENT-1, R-11-ARITY-1)",
		m.Member.Name, m.Member.Name, m.Member.Name)
	return true
}
