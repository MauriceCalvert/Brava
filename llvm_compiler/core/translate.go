package core

import (
	"fmt"
	"hash/fnv"
	"math"
	"math/big"
	"path/filepath"
	"reflect"
	"sort"
	"strings"
	"unicode/utf8"

	"bravac/check"
	"bravac/diag"
	"bravac/parse"
	"bravac/scan"
	"slices"
)

// CodeUnsupported marks a construct the translation does not cover yet.
// Every construct outside the covered fragment is rejected with it; none is
// silently dropped or approximated.
const CodeUnsupported = "E_CORE_UNSUPPORTED"

// Translate turns a checked program unit into a core Program term (rationale
// 27 §4). It translates `main` and every user function reachable from it;
// functions nothing calls are left out, so an unsupported construct in dead
// code does not block the export.
//
// Covered fragment: integer range types, Boolean, enumerations, String,
// groups, @T, List/Set/Map types; literals, variables, enumeration
// literals, `T'first`/`T'last`, `p'old`, `f'result`; arithmetic + - *
// (and unary -), comparisons (on a derived `Comparable` group, calls of
// generated `lt'G` / `le'G`, order.go), and/or/xor/not, `&`; calls of user
// functions and group constructors; List/Set literals; field reads and
// list subscripts; count/first/last/contains, Math.quotient/remainder;
// declarations, assignment (including `xs[i] = v`), `mutable` loans,
// append/insert/remove on a lent collection, if/elsif/else, case over
// an enumeration (or over a simple scalar subject, as an if-chain),
// while/loop with exit/next, `for` over an integer range with a literal
// step, `for` over a List, Set, Map or String (a hidden iterator,
// R-10-LOOP-4; a String yields CodePoints, R-03-STRING-1),
// return, panic, assert, require/ensure; `say(x)` (erased to x); classes,
// and `with`/`release`/`move` over `Releasable` classes (classes.go).
func Translate(file *parse.File, cr *check.CheckResult) (T, []diag.Diagnostic) {
	return TranslateUnits(file, cr, nil, nil)
}

// TranslateUnits is Translate given the other units the program loads: others maps
// each function of them to its unit's check result, libPkg each function of a
// Core package to its package's name. A call of a function of another unit that has
// a Brava body is translated, in its own unit's scope, as a function of the program
// (findings #1390, #1392); a bodiless one is a library intrinsic (library.go).
func TranslateUnits(file *parse.File, cr *check.CheckResult, others map[*parse.FunctionDecl]*check.CheckResult, libPkg map[*parse.FunctionDecl]string) (T, []diag.Diagnostic) {
	return TranslateUnitsWithProviders(file, cr, others, libPkg, nil)
}

// ProviderBody is a checked implementation of a manifest-bound slot.
type ProviderBody struct {
	Decl        *parse.FunctionDecl
	PurePackage bool
}

// TranslateUnitsWithProviders also resolves the manifest slots whose checked
// bodies the driver supplied.
func TranslateUnitsWithProviders(file *parse.File, cr *check.CheckResult, others map[*parse.FunctionDecl]*check.CheckResult, libPkg map[*parse.FunctionDecl]string, providers map[*parse.FunctionDecl]ProviderBody) (T, []diag.Diagnostic) {
	t := newTranslator(file, cr)
	t.others, t.libPkg, t.providers = others, libPkg, providers
	t.scanOtherClasses()
	// Name every user function; overloads get a `__k` suffix (k ≥ 2): a
	// double underscore is never in a Brava identifier, and `#` is reserved
	// for the loan rewrite of T5 (lean/featherweight Deloan.lean, `Clean`).
	var mainFn *parse.FunctionDecl
	for _, fd := range t.nameFunctions(file) {
		if fd.Name.Name == "main" && mainFn == nil {
			mainFn = fd
		}
	}
	if mainFn == nil {
		t.unsupported(nil, "the program has no `function main`")
		return nil, t.diags
	}
	if len(mainFn.Params) > 0 {
		t.unsupported(mainFn, "`main` with parameters")
	}
	t.queue = append(t.queue, mainFn)
	t.done[mainFn] = true
	var fns []T
	for len(t.queue) > 0 || len(t.instQueue) > 0 {
		if len(t.queue) > 0 {
			fd := t.queue[0]
			t.queue = t.queue[1:]
			var f T
			t.inUnitOf(fd, func() { f = t.function(fd) })
			fns = append(fns, f)
			continue
		}
		in := t.instQueue[0]
		t.instQueue = t.instQueue[1:]
		t.subst, t.instName = in.subst, in.name
		t.loanNext = in.loan
		t.dslInst = in.spec
		if in.spec != nil {
			in.spec.fd = in.fd
		}
		var f T
		t.inUnitOf(in.fd, func() { f = t.function(in.fd) })
		fns = append(fns, f)
		t.subst, t.instName, t.dslInst = nil, "", nil
	}
	t.finishParsed()
	fns = append(fns, t.gen...)
	if diag.HasErrors(t.diags) {
		return nil, t.diags
	}
	return program(fns, t.fnName[mainFn], t.gatewayDecls()...), t.diags
}

// gatewayDecls: the gateway declarations the translation used (output,
// incomplete-output marker, handle acquisition).
func (t *translator) gatewayDecls() []T {
	var gws []T
	if t.printed {
		gws = append(gws, gateway(gwPrintLine, []T{tyString}, "boolean"))
	}
	if t.lostOut {
		gws = append(gws, gateway(outIncomplete, nil, "boolean"))
	}
	for _, c := range t.acquiredOrder {
		gws = append(gws, gateway(acquireGw(c), nil, tyHandle(c)))
	}
	gws = append(gws, t.userGws...)
	return gws
}

// newTranslator sets up the translation of one checked unit.
func newTranslator(file *parse.File, cr *check.CheckResult) *translator {
	t := &translator{
		cr:          cr,
		file:        file.Name,
		queryCounts: map[*parse.FunctionDecl]bool{},
		fnName:      map[*parse.FunctionDecl]string{},
		declSym:     map[parse.Node][]*check.Symbol{},
		typeName:    map[*check.TypeInfo]string{},
		declared:    map[*check.TypeInfo]bool{},
		done:        map[*parse.FunctionDecl]bool{},
		gdecl:       map[*check.TypeInfo]*parse.GroupDecl{},
		genDone:     map[string]bool{},
		acquired:    map[string]bool{},
		owners:      map[string]int{},
	}
	for _, sc := range cr.Scopes {
		for _, syms := range sc.Symbols {
			for _, s := range syms {
				if s != nil && s.Decl != nil {
					t.declSym[s.Decl] = append(t.declSym[s.Decl], s)
				}
			}
		}
	}
	// A group a `use`d package declares has no entry in cr.Symbols; the
	// program names it where it refers to it (`ServiceFlags(...)`).
	for _, s := range t.cr.Refs {
		if s != nil && s.Kind == check.SymType && s.Type != nil && s.Name != "" && s.Type.Kind == check.TkGroup {
			if _, ok := t.typeName[s.Type]; !ok {
				t.typeName[s.Type] = s.Name
			}
			t.declared[s.Type] = true
		}
	}
	for _, sym := range cr.Symbols {
		if sym != nil && sym.Kind == check.SymType && sym.Type != nil && sym.Name != "" {
			if _, ok := t.typeName[sym.Type]; !ok {
				t.typeName[sym.Type] = sym.Name
			}
			t.declared[sym.Type] = true
		}
	}
	t.scanClasses(file)
	t.markQueryCounts(file)
	return t
}

type translator struct {
	modDefs   map[string]*modDef // names bound to a difference of two points (modular.go)
	modOff    bool               // a closure or a task may assign any name: no definition is kept
	convFinal map[parse.Node]bool // the nodes that hold a reading `p to S` between circles (modular.go)
	// Active user-payload type while translating a named catch arm.
	catchTypes     map[*check.Symbol]*check.TypeInfo
	panicViews     map[*parse.TryStmt]string
	panicSiteFiles map[*parse.File][]byte
	panicSiteFn    *parse.FunctionDecl

	// iterableSnapshots marks stable locals initialized to the Values variant.
	iterableSnapshots map[*check.Symbol]bool

	libPkgSeen  map[string]bool // the library packages the program loads (hasLibPkg)
	pvs         *pvState
	pvListOut   map[string]pvListOut
	noConv      parse.Expr                   // the expression exprAs is translating without its list range conversion
	argTyOver   []*check.TypeInfo            // proof mode: argument types instanceAt reads in place of the checker's (chainSum)
	fileOf      map[*parse.FunctionDecl]int  // proof mode: source file of each function of this unit (#895)
	fileIdx     int                          // proof mode: file of the function being translated
	boundedAt   map[parse.Expr]bool          // bounded growths translated at their statement (boundedGrowth)
	queryCounts map[*parse.FunctionDecl]bool // Query.count (markQueryCounts)
	dsl         *dslElement                  // the element of the Query argument being translated (dsl.go)
	dslAlias    map[string]bool              // the binders of `.from(b)` read so far
	dslInst     *dslSpec                     // the specialisation the instance being translated is
	nextSpec    *dslSpec                     // the specialisation the next runInstance creates
	dslDone     map[string]bool
	dslNames    map[string]string
	cr          *check.CheckResult
	file        string
	diags       []diag.Diagnostic
	fnName      map[*parse.FunctionDecl]string
	declSym     map[parse.Node][]*check.Symbol
	typeName    map[*check.TypeInfo]string
	tyBusy      map[*check.TypeInfo]bool       // groups whose core type is being built (recursion guard)
	localCoreTy map[string]T                     // proof mode: the core type of each local declared in the body (localBoundedGuards)
	recBusy     map[string]bool                // groups whose core type is being built, by record name (groupTy)
	recHit      map[string]bool                // groups referred back to while built (a recursive group, #897)
	recOrder    []string                       // the group types being built, outermost first (recBuild)
	recMember   map[string]string              // a member of a recursive group written by an outer type, to that type
	recOwned    map[string][]T                 // the definitions of a recursive group's members, by the type writing it
	recTI       map[string]*check.TypeInfo     // the TypeInfo of each group being built (a back reference is the same TypeInfo, #992)
	userNexts   map[*parse.FunctionDecl]string // user iterator `next` -> its statement-call core function (forUserIterator)
	// declared: the types a type declaration names. A generic group's
	// instance (Bounded(Quantity)) is a separate TypeInfo with no symbol of
	// its own, so it is not among them.
	declared map[*check.TypeInfo]bool
	queue    []*parse.FunctionDecl
	done     map[*parse.FunctionDecl]bool
	// loops is the stack of enclosing loops; true marks a translated `for`,
	// whose increment a core `next` would skip.
	loops []loopFrame
	// inEnsure: `f'result` names the return value.
	inEnsure bool
	// fresh numbers hidden bindings.
	fresh int
	// splitLeft (proof mode): the statements splitEarlyReturn may still add to this function.
	splitLeft int
	// atPre (proof mode): statements the current statement is preceded by,
	// the encoding of an `at` selection's `.where` pre-filter (atWhere); nil
	// where a statement may evaluate a selection more than once.
	atPre *[]T
	// uncond (proof mode): the calls of the current statement it evaluates
	// whatever the values (argHoist: not under `and`, `or`, a query step or
	// a conditional), nil elsewhere
	uncond map[*parse.CallExpr]bool
	// hoistTy (proof mode): the type of a hoisted read the checker typed
	// not (a query binder of an `at` pre-filter, atWhere)
	hoistTy map[parse.Expr]*check.TypeInfo
	// litCtx (proof mode): the type a List/Set literal of floats or decimals takes
	// from the context it is bound in (a group field, #1330), which the checker
	// left at the default float format
	litCtx map[parse.Expr]*check.TypeInfo
	// hoisted maps a conversion hoisted to a binding to its local
	// (hoistConversion).
	hoisted map[parse.Expr]string
	// rangeSpan (proof mode, #1305): a `Range(T)` local declared once from
	// `a..b` and never reassigned maps to its shadow `b - a`, which the
	// non-emptiness obligation of its endpoint reads (rangeNonEmpty).
	rangeSpan map[*check.Symbol]string
	// rangeEnds records immutable integer bounds for local range values.
	rangeEnds map[*check.Symbol][2]T
	// proofIntegerLocals records literal integer initializers for stable local Map keys.
	proofIntegerLocals map[*check.Symbol]*big.Int
	// projectionLoan is unchanged by a function consisting of one
	// return of a parameter field, so a proof can use its entry facts.
	projectionLoan *check.Symbol
	// loopEnds: the endpoint reads a `for i in r` makes of its range (a
	// loop over an empty range never reads them, so they carry no
	// obligation).
	loopEnds map[*parse.AttrExpr]bool
	// posLoopVars: the variables of `for i in xs'range`, which the checker leaves untyped: integers
	posLoopVars map[*check.Symbol]bool
	// gdecl caches the declaration of a group type (order.go).
	gdecl map[*check.TypeInfo]*parse.GroupDecl
	// gen: the generated comparison functions of derived `Comparable`
	// groups (`lt'G`, `le'G`); genDone: the names generated so far.
	gen     []T
	genDone map[string]bool
	// fixedParams: the parameters of the function being translated that are
	// not `mutable`, whose value is the caller's throughout the body.
	fixedParams map[string]bool
	// proof mode (TranslateForProof, proof.go): a construct outside the core
	// becomes an opaque term instead of an E_CORE_UNSUPPORTED diagnostic.
	proof bool
	unsup int    // unsupported constructs met since the last checkpoint
	why   string // the first one's reason
	px    *proofState
	// bitsOf: `T'bits` of the instance whose extern is being translated
	// (externAt, finding #816)
	bitsOf map[string]int64
	// litExp: the parameters of the external instance being translated
	// whose argument at the call is a compile-time integer and which a
	// contract reads as the exponent of `**` (instanceAt): the exponent is
	// that literal, so `2 ** shift_amount` is the core's `pow n`
	// (R-17-BITS-5).
	litExp map[string]*big.Int
	curFn  *parse.FunctionDecl
	resFn  *parse.FunctionDecl // the function being translated in run mode (resultIndex)
	// ownLibPkg (proof mode): the standard-library package this unit is, ""
	// for a user unit (core.ProofOpts, the trusted base R-17-MATH-15)
	ownLibPkg string
	// subst: the type arguments of the generic instance being translated
	// (instance, finding #832): every type the checker gives is read
	// with each type parameter replaced by its argument (monomorphisation,
	// rationale 27 section 3).
	subst    map[string]*check.TypeInfo
	inlining int
	// retTy: the result type of the function being translated (nil for a
	// procedure); a `T` value returned as `@T` is promoted (R-08-PROMOTE-1).
	retTy *check.TypeInfo
	// multi: the result types of the function being translated when it
	// returns several values, which the core returns as the record
	// `Ret'f{r1, …, rN}` (multiName); a destructuring reads its fields.
	multi     []*check.TypeInfo
	multiName string
	// narrow: the optionals a `?` guard narrows in the statements being
	// translated (R-08-CHECK-1, R-08-CHECK-4), each to the `some` binder of
	// the core `case` the guard translates to; a narrowed read is that binder.
	narrow map[string]string
	// unionNarrow (proof mode): the union variables a `case` arm narrows to
	// the arm's binder, and unionArmTy the member each binder holds
	// (unionCase, finding #878).
	unionNarrow map[string]string
	unionArmTy  map[string]*check.UnionCase
	unionSubj   map[string]*check.TypeInfo
	unionWrites map[*parse.NameBindStmt]string
	// printed: the program writes output through gwPrintLine; lostOut: the
	// translation dropped some output (a `say`).
	printed, lostOut bool
	// classes (classes.go): the unit's classes; relFn maps a declared
	// `release` to its class; acquired names the Releasable classes whose
	// acquire gateway the program declares (in acquiredOrder); owners counts
	// the `with` bindings in scope by core name; relSelf is the `release`
	// declaration being translated; ownerCall marks a call whose
	// Releasable result a `with` owns.
	classes       map[*check.TypeInfo]*classInfo
	relFn         map[*parse.FunctionDecl]*check.TypeInfo
	acquired      map[string]bool
	acquiredOrder []string
	owners        map[string]int
	relSelf       *parse.FunctionDecl
	ownerCall     bool
	// rename: the core names of the parameters and fields of a constructor
	// inlined at its call (inlineCtor), by Brava name.
	rename map[string]string
	// run-mode generic instances (instance.go): the queue, their names and the
	// name of the instance being translated
	instQueue      []runInst
	instSubst      map[string]*check.TypeInfo // the type arguments of the generic call being translated (instanceOf)
	slotRes        T                          // the answer type of the slot step slotCallAs built last
	providers      map[*parse.FunctionDecl]ProviderBody
	slotSubst      map[string]*check.TypeInfo // the type arguments of a binding of several results (packOwner)
	instNames      map[string]bool
	instKeys       map[string]string
	instName       string
	nestedNames    map[string]bool
	classBusy      map[*check.TypeInfo]bool         // classTy: the classes being typed (a recursive class has no finite core type)
	libIndex       map[string][]*parse.FunctionDecl // libraryDecl: the Brava-bodied functions of loaded library packages by name
	otherCRs       []*check.CheckResult
	gdeclCR        map[*parse.GroupDecl]*check.CheckResult // the unit of each group declared outside the program
	loanNext       bool                                    // the next function() is the value-returning copy of a function with `mutable` parameters
	loanRet        bool                                    // the function being translated is such a copy (loan.go)
	loanInRet      bool                                    // a return of that copy is being wrapped
	loanTop        map[*parse.CallExpr]T                   // calls hoisted out of their statement (loan.go): the term that stands for the call's value
	loanFn         *parse.FunctionDecl                     // the function that copy is of
	loanRec        string                                  // the record the copy returns
	loanMut        []int                                   // the indexes of the copy's `mutable` parameters
	parserBuilding map[parse.Expr]bool                     // a Parser being wrapped in its BuiltParser (expr0)
	userGws        []T                                     // gateway declarations of slot calls, in order of first use
	gwSig          map[string]string                       // gateway name to its signature
	// gwOf: the gateway each of its `is external` bindings belongs to (gateway_ext.go)
	gwOf map[*parse.ExternalFunction]string
	// pathFields are the member reads represented by each guarded field path.
	pathFields   map[string]*parse.MemberExpr
	argPerm      []int                            // orderArgs: the parameter index of each argument, in source order
	caps         map[*parse.FunctionDecl][]capVar // run mode: what each nested function captures
	yield        *yieldCtx                        // run mode: the yield function being translated
	yieldFirst   map[string]T                     // translated first yields awaiting a direct last call
	yieldProbe   *yieldCall                       // run mode: the yield call being taken apart for its consumer
	yieldHit     bool
	methodSyn    map[*parse.CallExpr]*parse.CallExpr // run mode: `x.f(args)` as the call `f(x, args)`
	hintColl     *check.TypeInfo                     // the checked destination of a collection literal
	hintCollCall *parse.CallExpr
	hintCall     *parse.CallExpr // run mode: a constructor call bound to the generic group instance hintTy
	hintTy       *check.TypeInfo
	hintUnion    *check.TypeInfo                            // run mode: the union the expression being translated is bound to
	others       map[*parse.FunctionDecl]*check.CheckResult // the other units' functions (TranslateUnits)
	libPkg       map[*parse.FunctionDecl]string
	impNames     map[string]bool
	unitSeen     map[*check.CheckResult]bool
	fvNames      map[string]string // function-value wrappers (funcvalue.go)
}

// sayArg recognises the compiler-debugging builtin `say(x)` (the universe
// stub, not a user function of that name). It is invisible to the language,
// so its core meaning is x.
func (t *translator) sayArg(c *parse.CallExpr) (parse.Expr, bool) {
	id, ok := c.Func.(*parse.IdentExpr)
	if !ok || id.Name.Name != "say" || len(c.Args) != 1 || c.Args[0].Name.Name != "" || c.Args[0].Mutable {
		return nil, false
	}
	if sym := t.cr.Refs[id]; sym == nil || sym.Kind != check.SymFunction || sym.Decl != nil {
		return nil, false
	}
	return c.Args[0].Value, true
}

func (t *translator) unsupported(n parse.Node, format string, args ...any) {
	if t.proof {
		t.unsup++
		if t.why == "" {
			t.why = fmt.Sprintf(format, args...)
		}
		return
	}
	var sp diag.Span
	if n != nil {
		sp = parse.NodeSpan(n)
	}
	t.diags = append(t.diags, diag.Diagnostic{
		File: t.file, Span: sp, Severity: diag.Error, Code: CodeUnsupported,
		Message: "not in the Featherweight core translation yet: " + fmt.Sprintf(format, args...),
	})
}

// bad is the placeholder term after a diagnostic; Translate returns no
// program when any diagnostic was reported.
var bad T = "<unsupported>"

// ---- functions ------------------------------------------------------------

func (t *translator) function(fd *parse.FunctionDecl) T {
	savedSite := t.panicSiteFn
	t.panicSiteFn = fd
	savedDefs, savedOff := t.modDefs, t.modOff
	t.modDefs, t.modOff = nil, false
	defer func() { t.panicSiteFn = savedSite; t.modDefs, t.modOff = savedDefs, savedOff }()
	if ct := t.relFn[fd]; ct != nil {
		return t.relFunction(fd, ct)
	}
	var fty *check.TypeInfo
	if sym := t.cr.Symbols[fd]; sym != nil {
		fty = sym.Type
	}
	if fty == nil || fty.Kind != check.TkFunc || len(fty.Params) != len(fd.Params) {
		t.unsupported(fd, "function %s: no resolved signature", fd.Name.Name)
		return bad
	}
	if fd.Yields {
		if t.proof || !t.startYield(fd, fty) {
			t.unsupported(fd, "yield function %s", fd.Name.Name)
		}
	}
	defer func() { t.yield = nil }()
	savedRes := t.resFn
	t.resFn = fd
	defer func() { t.resFn = savedRes }()
	loan := t.loanNext && !t.proof
	t.loanNext = false
	savedLoan, savedMut, savedRec, savedFn := t.loanRet, t.loanMut, t.loanRec, t.loanFn
	t.loanRet, t.loanMut, t.loanRec, t.loanFn = loan, nil, "", fd
	defer func() { t.loanRet, t.loanMut, t.loanRec, t.loanFn = savedLoan, savedMut, savedRec, savedFn }()
	params := make([]T, len(fd.Params))
	t.fixedParams = map[string]bool{}
	t.splitLeft = splitBudget
	for i, p := range fd.Params {
		if t.dslInst != nil && i == t.dslInst.param {
			continue // the parameter a Query argument replaced (dsl.go)
		}
		if !p.Mutable {
			t.fixedParams[p.Name.Name] = true
		}
		if t.genericRun(fd) && t.typeWitness(fd, i) != "" {
			// The witness fixes the generic instance. It has no runtime value.
			params[i] = param(local(p.Name.Name), "boolean", false)
			continue
		}
		if p.Mutable && !t.proof && fty.Params[i] != nil && fty.Params[i].Kind == check.TkSequence && t.releasable(typeArg(fty.Params[i], fty.Params[i].Elem, 0)) {
			t.unsupported(fd, "a `mutable` List parameter of Releasable elements (the core lends a Releasable Map owner, not a List of handles, R-15-WITH-12)")
		}
		if p.Default != nil {
			t.unsupported(fd, "parameter default on %s", p.Name.Name)
		}
		if loan && p.Mutable {
			// the value-returning copy takes the `mutable` parameter by value, as `x__loanIn`, and
			// declares the variable the body assigns (loan.go)
			params[i] = param(local(p.Name.Name)+"__loanIn", t.ty(fty.Params[i], fd), false)
			t.loanMut = append(t.loanMut, i)
			continue
		}
		params[i] = param(local(p.Name.Name), t.ty(fty.Params[i], fd), p.Mutable)
	}
	if t.dslInst != nil {
		params = append(params[:t.dslInst.param], params[t.dslInst.param+1:]...)
		params = append(t.dslCapParams(fd), params...)
	}
	params = append(t.capParams(fd), params...)
	// a `mutable` parameter of a Releasable map is a lent owner (R-15-WITH-16, #811)
	for i, p := range fd.Params {
		if p.Mutable && t.releasableMap(fty.Params[i]) {
			name := local(p.Name.Name)
			t.owners[name]++
			defer func() { t.owners[name]-- }()
		}
	}
	var result T
	savedRet, savedNarrow, savedUnion := t.retTy, t.narrow, t.unionNarrow
	defer func() { t.retTy, t.narrow, t.unionNarrow = savedRet, savedNarrow, savedUnion }()
	savedMulti, savedMultiName := t.multi, t.multiName
	defer func() { t.multi, t.multiName = savedMulti, savedMultiName }()
	t.retTy, t.narrow, t.unionNarrow, t.multi, t.multiName = nil, nil, nil, nil, ""
	switch {
	case t.yield != nil:
		result = tyOpt(t.yieldElem(t.yield, fd))
	case len(fty.Returns) == 0:
	case len(fty.Returns) == 1:
		if fty.Returns[0].Kind != check.TkUnit {
			result = t.ty(fty.Returns[0], fd)
			t.retTy = fty.Returns[0]
		}
	default:
		fnames := make([]string, len(fty.Returns))
		ftys := make([]T, len(fty.Returns))
		for i, r := range fty.Returns {
			fnames[i] = fmt.Sprintf("r%d", i+1)
			ftys[i] = t.ty(r, fd)
		}
		t.multi, t.multiName = fty.Returns, "Ret'"+fd.Name.Name
		result = tyRecord(t.multiName, fnames, ftys)
	}
	if loan {
		if fd.Yields || t.multi != nil || len(fty.Returns) != 1 || result == nil {
			t.unsupported(fd, "a call of %s with `mutable` arguments (the function must have one result)", fd.Name.Name)
			return bad
		}
		nm := t.fnName[fd]
		if t.instName != "" {
			nm = t.instName
		}
		t.loanRec = nm + "'ret"
		fnames, ftys := []string{"r"}, []T{result}
		for _, i := range t.loanMut {
			fnames = append(fnames, fmt.Sprintf("m%d", i))
			ftys = append(ftys, t.ty(fty.Params[i], fd))
		}
		result = tyRecord(t.loanRec, fnames, ftys)
	}
	var req, ens []T
	// `require none` / `ensure none` declare no contract.
	for _, r := range fd.Requires {
		if _, isNone := r.(*parse.NoneLit); !isNone {
			req = append(req, t.expr(r))
		}
	}
	req = append(req, boundedParamFacts(fd, fty)...)
	t.inEnsure = true
	for _, e := range fd.Ensures {
		if _, isNone := e.(*parse.NoneLit); !isNone {
			ens = append(ens, t.expr(e))
		}
	}
	t.inEnsure = false

	stmts := fd.Body.Stmts
	// A bare `return` ending a procedure is its normal end.
	if n := len(stmts); n > 0 && result == nil {
		if r, ok := stmts[n-1].(*parse.ReturnStmt); ok && len(r.Values) == 0 {
			stmts = stmts[:n-1]
		}
	}
	var body []T
	for _, l := range fd.Locals {
		if s, ok := l.(parse.Stmt); ok {
			body = append(body, t.stmt(s)...)
		} else if _, ok := l.(*parse.StringLiteralDecl); !ok {
			t.unsupported(l, "local declaration %T", l)
		}
	}
	body = append(body, t.block(stmts)...)
	if loan {
		var head []T
		for _, i := range t.loanMut {
			head = append(head, sDecl(local(fd.Params[i].Name.Name), t.ty(fty.Params[i], fd), eVar(local(fd.Params[i].Name.Name)+"__loanIn")))
		}
		if !loanRequireUsesParams(req, params) {
			// A requirement that reads a lent parameter needs the working
			// locals. Check the entire contract in order after declaring them.
			for _, r := range req {
				head = append(head, sWhile(eVal(valBool(true)), []T{r}, []T{sExit}))
			}
			req = nil
		}
		body = append(head, body...)
		ens = nil
	}
	if !t.proof && result != nil && t.yield == nil && endsInInfiniteLoop(stmts) {
		// a function ending in `while TRUE` / `loop` returns from inside it (R-11-RET-3); the
		// core's `Check` does not see that the loop never falls through, so what follows
		// it states the unreachable end
		body = append(body, sPanic(eVal(valStr("unreachable: the loop never ends without a return"))))
	}
	name := t.fnName[fd]
	if t.instName != "" {
		name = t.instName
	}
	if t.yield != nil {
		// the k-th element: the body run to its k-th `yield` (yield.go)
		body = append([]T{sDecl(yieldCount, yieldIndexTy, eVal(valInt(big.NewInt(0))))}, body...)
		if !blockEnds(&parse.Block{Stmts: stmts}) {
			body = append(body, sRet(eVal(valNone)))
		}
		elem := t.yieldElem(t.yield, fd)
		t.gen = append(t.gen, t.yieldAllFn(name, params, elem))
		if t.yield.firstValue != nil {
			t.rememberYieldFirst(name, params, elem, req, t.yield.firstValue)
		}
		params = append(params, param(yieldTarget, yieldIndexTy, false))
	}
	return fn(name, params, result, req, ens, body)
}

// captureDecls: a declaration, known by its declared type, of each variable
// or parameter of an enclosing function the body of fd reads.
func (t *translator) captureDecls(fd *parse.FunctionDecl) []T {
	in := parse.NodeSpan(fd)
	seen := map[string]bool{}
	for _, p := range fd.Params {
		seen[p.Name.Name] = true
	}
	var out []T
	parse.Walk(fd.Body, func(n parse.Node) {
		id, ok := n.(*parse.IdentExpr)
		if !ok || seen[id.Name.Name] {
			return
		}
		sym := t.cr.Refs[id]
		if sym == nil || (sym.Kind != check.SymVariable && sym.Kind != check.SymParameter) || sym.Type == nil || sym.Decl == nil {
			return
		}
		ds := parse.NodeSpan(sym.Decl)
		if ds.Start >= in.Start && ds.End <= in.End {
			return // declared in fd
		}
		seen[id.Name.Name] = true
		out = append(out, t.declTyped(id.Name.Name, sym.Type, fd))
	})
	return out
}

// callee returns the core name of a user function, queueing it.
func (t *translator) callee(fd *parse.FunctionDecl) (string, bool) {
	name, ok := t.fnName[fd]
	if !ok {
		name, ok = t.importName(fd)
	}
	if !ok {
		return "", false
	}
	if t.genericRun(fd) {
		// translated per instance (instance.go), never in its generic form
		return name, true
	}
	if !t.done[fd] {
		t.done[fd] = true
		t.queue = append(t.queue, fd)
	}
	return name, true
}

// ---- types --------------------------------------------------------------

func (t *translator) nameOf(ti *check.TypeInfo) string {
	if !t.proof && check.IsSinkOutcome(ti) {
		return "SinkOutcome"
	}
	if n, ok := t.typeName[ti]; ok {
		return n
	}
	n := check.DisplayName(t.cr, ti)
	if ti.Kind == check.TkClass && ti.ClassName != "" {
		// a class's display is `class`: an instance is named by its class and its type arguments
		n = ti.ClassName
		if (n == "Parser" || n == "BuiltParser") && len(ti.Params) == 1 && !t.proof && t.hasLibPkg("Parse") {
			// every Parser(T) and BuiltParser(T) has the one layout (a Parser has no field of type
			// T, Parse's own note): one core type, so that the conversions between them
			// (`brava.as_word`) are the identity and a typed parser is a Parser(Match) node
			t.typeName[ti] = n + "(Match)"
			return n + "(Match)"
		}
		if len(ti.Params) > 0 {
			var as []string
			for _, p := range ti.Params {
				as = append(as, t.argName(p))
			}
			n += "(" + strings.Join(as, ",") + ")"
		}
	}
	t.typeName[ti] = n
	return n
}

// argName: the name of a type argument of a class instance, with the arguments of a collection
// spelled out (`PriorityQueue(List(List(Small)))` and `PriorityQueue(List(Small))` are two types).
func (t *translator) argName(p *check.TypeInfo) string {
	if p == nil {
		return "?"
	}
	switch p.Kind {
	case check.TkSequence:
		if !check.IsText(p) {
			return "List(" + t.argName(typeArg(p, p.Elem, 0)) + ")"
		}
	case check.TkSet:
		return "Set(" + t.argName(typeArg(p, p.Elem, 0)) + ")"
	case check.TkCollection:
		return "Map(" + t.argName(typeArg(p, p.Key, 0)) + "," + t.argName(typeArg(p, p.Value, 1)) + ")"
	case check.TkRef:
		return "@" + t.argName(typeArg(p, p.Elem, 0))
	}
	return t.nameOf(p)
}

func (t *translator) ty0(ti *check.TypeInfo, at parse.Node) T {
	if ti == nil {
		t.unsupported(at, "an expression with no resolved type")
		return bad
	}
	switch ti.Kind {
	case check.TkBoolean:
		return tyBoolean
	case check.TkIntegral, check.TkCountable:
		if check.IsWord(ti) {
			// Keep the declared bounds of an ordinary unsigned word range.
			return t.wordRangeTy(ti)
		}
		if t.countableBounded() && ti.Kind == check.TkCountable && !check.IsWide(ti) {
			// `Countable`, the legacy `Count`: 0 .. 2**63 - 1, so a binding
			// of a negative value is an obligation (finding #2380 ruling 3)
			return tyRange("", big.NewInt(0), countableMax)
		}
		if !t.proof && hwUnsigned64(ti) {
			hi := new(big.Int).Sub(new(big.Int).Lsh(big.NewInt(1), 64), big.NewInt(1))
			return tyRange("Hardware.Uint64", big.NewInt(0), hi)
		}
		if ti.WideLow != nil && ti.WideHigh != nil {
			// a wide range (#514): an integer range whose bounds need 128 bits
			if !ti.Named {
				return tyRange("", ti.WideLow, ti.WideHigh)
			}
			return tyRange(t.nameOf(ti), ti.WideLow, ti.WideHigh)
		}
		return tyIntegral
	case check.TkRange:
		if !t.proof && check.IsRangeValue(ti) {
			return t.rangeValueTy(ti, at)
		}
		// R-02-COUNT-8: a declared range is nominal, and widens implicitly to
		// its declared ancestors (R-02-SUBTYPE_ASSIGN-1); an unnamed range
		// (the type of a range value) is anonymous.
		if !ti.Named {
			return tyRange("", big.NewInt(ti.Low), big.NewInt(ti.High))
		}
		if ti.BoundsUnresolved() {
			// a range whose bounds the checker could not fold (the stdlib's
			// `0..Count'last`) carries 0..0, which the lowerer reads as "no
			// bound" (lower.boundsOf): the value is a plain 64-bit integer
			return tyRange(t.nameOf(ti), big.NewInt(math.MinInt64), big.NewInt(math.MaxInt64))
		}
		var sup []string
		for a := ti.Parent; a != nil && a.Kind == check.TkRange && a.Named; a = a.Parent {
			sup = append(sup, t.nameOf(a))
		}
		return tyRange(t.nameOf(ti), big.NewInt(ti.Low), big.NewInt(ti.High), sup...)
	case check.TkByte:
		return tyRange("Byte", big.NewInt(0), big.NewInt(255))
	case check.TkEnum:
		if ti.EnumSubset {
			t.unsupported(at, "an enumeration subset type")
			return bad
		}
		return tyEnum(t.nameOf(ti), ti.EnumNames)
	case check.TkChar:
		// CodePoint, known by its number (Core.lean `codePointTy`); a glyph
		// subset (`type Digit is "0".."9" except ...`) is a range with holes
		if ti.CharSubset {
			return glyphSubset(t.nameOf(ti), ti.Low, ti.High, ti.CharHoles)
		}
		return tyCodePoint
	case check.TkFunc:
		return t.fnValueTy(ti, at)
	case check.TkUnion:
		return t.unionTy(ti, at)
	case check.TkContract:
		if !t.proof && len(ti.Cases) > 0 && !hasTypeParam(ti, map[*check.TypeInfo]bool{}) {
			// `Result(T, E)` instance: the union of `Ok` and `Err`
			return t.unionTy(ti, at)
		}
		if mt, entry := t.mapIterable(ti); entry != nil {
			return tyRecord(t.mapIterableName(entry), []string{"source"}, []T{t.ty(mt, at)})
		}
		if elem := t.yieldIterableElem(ti); elem != nil {
			return t.yieldIterableTy(ti, elem, at)
		}
		if !t.proof && ti.GenericName == "Iterable" {
			t.unsupported(at, "a value of the contract type Iterable(T) (its lazy producer cannot be represented by the list of its elements)")
			return bad
		}
	case check.TkReal:
		lo, hi := floatBounds(ti)
		return t.withSup(tyFloat(t.nameOf(ti), digitsOf(ti), lo, hi), ti)
	case check.TkDecimal:
		return t.withSup(tyDecimalOf(t.nameOf(ti), ti), ti)
	case check.TkClass:
		if !t.proof && check.IsSinkBudget(ti) {
			return tyIntegral
		}
		if t.proof {
			// proof mode reads a class of scalars as the record of its
			// fields (scalarClass, proofTy) and any other class as an
			// opaque value, as before #807
			t.unsupported(at, "type %s", check.DisplayName(t.cr, ti))
			return bad
		}
		if check.IsBounded(ti) {
			t.unsupported(at, "a BoundedPriorityQueue (its capacity bound on `enqueue` has no core form: the core's PriorityQueue instance is unbounded)")
			return bad
		}
		return t.classTy(ti, at)
	case check.TkGroup:
		if !t.plainGroup(ti) {
			t.unsupported(at, "a group type with no declared name of its own (a generic group instance, or a package group the program never names)")
			return bad
		}
		// the record of its fields, or the nominal `named` type of a
		// recursive group (finding #897), as in proof mode
		return t.groupTy(ti, at)
	case check.TkRef:
		return tyOpt(t.ty(typeArg(ti, ti.Elem, 0), at))
	case check.TkSequence:
		// a BoundedList(T, N) (BoundedString(N) among them, R-17-BOUNDED-1) raises RangeOverflow
		// past its capacity (R-17-BOUNDED-3); the core's List has no capacity, so the capacity
		// check is stated at each growth (boundedGrowth), a growth anywhere else being refused
		return tyList(t.ty(typeArg(ti, ti.Elem, 0), at))
	case check.TkSet, check.TkCollection:
		// A Set element / Map key must be ordered in the core (`Ty.isKey`):
		// the core keeps them sorted by its own order, which for a group is
		// the derived `Comparable(...)` order only when the list covers
		// every field (`keyOrdered`, order.go).
		key := typeArg(ti, ti.Elem, 0)
		if ti.Kind == check.TkCollection {
			key = typeArg(ti, ti.Key, 0)
		}
		if !t.keyOrdered(key) {
			name := "<unresolved>"
			if key != nil {
				name = check.DisplayName(t.cr, key)
			}
			t.unsupported(at, "a Set or Map keyed by %s (no core order: not an ordered scalar, or a group whose derived `Comparable` does not cover every field)", name)
			return bad
		}
		if ti.Kind == check.TkSet {
			return tySet(t.ty(key, at))
		}
		return tyMap(t.ty(key, at), t.ty(typeArg(ti, ti.Value, 1), at))
	}
	t.unsupported(at, "type %s", check.DisplayName(t.cr, ti))
	return bad
}

// convFn: the generated function
//
//	conv'T(x: Integral) return T
//	    require T.low <= x
//	    require x <= T.high
//	is return x
//
// of the range type rt, made once. The conversion's range check is the
// `require`, so its obligation is the caller's, proven from what the caller
// knows of the argument; without it the helper's own result check, with
// nothing known of x, was never proven, whatever the caller knew. Run mode
// records the identity of the successful conversion for the caller's proof.
func (t *translator) convFn(rt *check.TypeInfo, at parse.Node) string {
	name := "conv'" + t.nameOf(rt)
	if t.genDone[name] {
		return name
	}
	t.genDone[name] = true
	lo, hi := big.NewInt(rt.Low), big.NewInt(rt.High)
	if b, h, ok := intTypeBounds(rt); ok {
		lo, hi = b, h
	}
	require := []T{
		ePrim("le", eVal(valInt(lo)), eVar("x")),
		ePrim("le", eVar("x"), eVal(valInt(hi))),
	}
	var ensures []T
	if !t.proof {
		ensures = []T{ePrim("eq", eVar("result"), eVar("x"))}
	}
	t.gen = append(t.gen, fn(name, []T{param("x", tyIntegral, false)}, t.ty(rt, at), require, ensures, []T{sRet(eVar("x"))}))
	return name
}

func (t *translator) boolToInt(v T) T {
	if !t.genDone["b2i"] {
		t.genDone["b2i"] = true
		rank := tyRange("", big.NewInt(0), big.NewInt(1))
		t.gen = append(t.gen, fn("b2i", []T{param("x", tyBoolean, false)}, rank, nil, nil, []T{
			sCond(eVar("x"), []T{sRet(eVal(valInt(big.NewInt(1))))}, nil),
			sRet(eVal(valInt(big.NewInt(0))))}))
	}
	return eCall("b2i", []T{v})
}

// plainGroup: a group declared without type parameters. A generic group's
// instance has no name of its own in the checker's tables, while a
// constructor of it is typed by the generic declaration, so the two would get
// different core record names (and Eval would get stuck); both are rejected
// until an instance gets one consistent core name.
func (t *translator) plainGroup(ti *check.TypeInfo) bool {
	if !t.proof {
		name, _ := check.BuiltinTypeName(ti)
		switch name {
		case "SinkResult", "SinkOptions", "PanicRecord", "PanicRecordInfo", "PanicSuppressed":
			return true // the universe owns these concrete records and their names
		}
	}
	if !t.proof && ti.InstanceOf != nil {
		// an instance of a generic group is a record of its own, named by its
		// type arguments (`Box(Small)`), once they are all concrete
		if len(ti.Params) == 0 {
			return false
		}
		for _, p := range ti.Params {
			if p == nil || hasTypeParam(p, map[*check.TypeInfo]bool{}) {
				return false
			}
		}
		return true
	}
	if !t.declared[ti] {
		return false
	}
	for _, f := range ti.Fields {
		if f.Type != nil && f.Type.Kind == check.TkTypeParam {
			return false
		}
	}
	return true
}

// typeArg reads a collection's element type: a generic instance such as
// List(Small) carries its arguments in Params, a structural one in Elem/Key/Value.
func typeArg(ti, direct *check.TypeInfo, k int) *check.TypeInfo {
	if direct != nil {
		return direct
	}
	if k < len(ti.Params) {
		return ti.Params[k]
	}
	return nil
}

func isIntLike(ti *check.TypeInfo) bool {
	if ti == nil {
		return false
	}
	switch ti.Kind {
	case check.TkIntegral, check.TkCountable, check.TkRange, check.TkByte:
		return true
	}
	return false
}

// ---- expressions ----------------------------------------------------------

// typeOf is the checker's type of an expression; for a name the checker did
// not annotate, the type of what it names (a `x = e` binding's symbol has no
// type of its own, so the type of e).
func (t *translator) typeOf(e parse.Node) *check.TypeInfo {
	if ti := t.dslTypeOf(e); ti != nil {
		return ti
	}
	if call, ok := e.(*parse.CallExpr); ok && t.proof {
		if result := t.tryReceiveType(call); result != nil {
			return result
		}
		if at := t.atLastSource(call); at != nil {
			if ti := t.atLastType(at); ti != nil {
				return ti
			}
		}
	}
	ti := t.typeOf0(e)
	if t.subst != nil {
		ti = check.SubstituteInstance(t.cr, ti, t.subst)
		if !t.proof {
			ti = t.substGroupArgs(ti, t.subst, 0)
		}
	}
	if !t.proof && ti != nil && hasTypeParam(ti, map[*check.TypeInfo]bool{}) {
		if c, ok := e.(*parse.CallExpr); ok {
			if r := t.genericResult(c); r != nil {
				ti = r
			}
		}
	}
	ti = libraryView(ti)
	if t.proof {
		ti = t.textLiteralType(e, ti)
	}
	// A guarded field's emitted value is the case binder's payload.
	if field, ok := e.(*parse.MemberExpr); ok && ti != nil && ti.Kind == check.TkRef && t.narrowedPath(field) {
		ti = typeArg(ti, ti.Elem, 0)
	}
	return ti
}

// tryReceiveType recovers the optional message type when the checker does
// not record the instantiated result of the imported generic overload.
func (t *translator) tryReceiveType(c *parse.CallExpr) *check.TypeInfo {
	member, ok := c.Func.(*parse.MemberExpr)
	if !ok || member.Member.Name != "try_receive" || len(c.Args) != 1 {
		return nil
	}
	pkg, ok := member.Object.(*parse.IdentExpr)
	if !ok || pkg.Name.Name != "Concurrent" {
		return nil
	}
	if symbol := t.cr.Refs[pkg]; symbol == nil || symbol.Kind != check.SymPackage || !symbol.Imported {
		return nil
	}
	receiver := t.typeOf(c.Args[0].Value)
	if check.ChannelEndSide(t.cr, receiver) != 1 {
		return nil
	}
	if message := typeArg(receiver, receiver.Elem, 0); message != nil {
		return check.OptionalOf(message)
	}
	return nil
}

// libraryView: inside package Collections, `class List(T)`, `class Set(T)`
// and `class Map(K, V)` declare the operations of the built-in List, Set and
// Map (check.LibraryCollectionView, finding #822); a value of one is that
// built-in value (finding #832).
func libraryView(ti *check.TypeInfo) *check.TypeInfo {
	v := check.LibraryCollectionView(ti)
	if v != ti && v.Kind == check.TkCollection && len(ti.Params) == 2 {
		v.Key, v.Value, v.Elem = ti.Params[0], ti.Params[1], nil
	}
	return v
}

func (t *translator) typeOf0(e parse.Node) *check.TypeInfo {
	if !t.proof {
		if attr, ok := e.(*parse.AttrExpr); ok && attr.Attr.Name == "range" {
			if sym := t.typeSymOf(attr.X); sym != nil && rangeValueElemOK(sym.Type) {
				// The destination may be a collection, but the attribute
				// still produces the original range before materializing.
				return &check.TypeInfo{Kind: check.TkRange, Elem: sym.Type}
			}
			if src := t.typeOf(attr.X); src != nil && src.Kind == check.TkSequence && !check.IsBounded(src) {
				// List positions produce a range before it binds to a named domain.
				return &check.TypeInfo{Kind: check.TkRange, Elem: check.RangeValueElem(t.cr, attr)}
			}
		}
	}
	if call, ok := e.(*parse.CallExpr); ok {
		if _, _, entry := t.mapIterableMaterializer(call); entry != nil {
			return &check.TypeInfo{Kind: check.TkSequence, Elem: entry}
		}
	}
	if ex, ok := e.(parse.Expr); ok && t.litCtx != nil {
		if ti, ok := t.litCtx[ex]; ok {
			return ti
		}
	}
	if id, ok := e.(*parse.IdentExpr); ok {
		if ti := t.catchTypes[t.cr.Refs[id]]; ti != nil {
			return ti
		}
	}
	if ti := t.cr.TypeOf[e]; ti != nil && ti.Kind != check.TkBad {
		return ti
	}
	if m, ok := e.(*parse.MemberExpr); ok && !t.proof {
		// `Gateway.CONST`, `Pkg.CONST`: the constant's declared type where the checker recorded none
		if id, ok := m.Object.(*parse.IdentExpr); ok {
			if ps := t.cr.Refs[id]; ps != nil && (ps.Kind == check.SymGateway || ps.Kind == check.SymPackage) && ps.Members != nil {
				if ms := ps.Members.Symbols[m.Member.Name]; len(ms) == 1 && ms[0] != nil && ms[0].Kind == check.SymConstant && ms[0].Type != nil {
					return ms[0].Type
				}
			}
		}
	}
	if ex, ok := e.(parse.Expr); ok && t.hoistTy != nil {
		// a query binder read as the hoisted element of an `at` pre-filter
		if ti, ok := t.hoistTy[ex]; ok {
			return ti
		}
	}
	switch x := e.(type) {
	case *parse.IndexExpr:
		if at := t.typeOf(x.Array); at != nil && at.Kind == check.TkSequence {
			return typeArg(at, at.Elem, 0)
		}
		if at := t.typeOf(x.Array); at != nil && at.Kind == check.TkCollection {
			if _, slice := x.Index.(*parse.RangeExpr); slice {
				return at
			}
			// m[k] is a value of the map's value type (R-07-COLL-3)
			return typeArg(at, at.Value, 1)
		}
	case *parse.MemberExpr:
		ot := t.typeOf(x.Object)
		if ot != nil && ot.Kind == check.TkRef && t.narrowedPath(x.Object) {
			ot = typeArg(ot, ot.Elem, 0) // `x.f.g` after the guard `x.f?`: the field is read through its binder
		}
		if ot != nil && (ot.Kind == check.TkGroup || t.proof && scalarClass(ot) || !t.proof && ot.Kind == check.TkClass) {
			for _, f := range ot.Fields {
				if f.Name == x.Member.Name {
					return f.Type
				}
			}
		}
	case *parse.CallExpr:
		if lt := t.listFillType(x); lt != nil {
			return lt
		}
		if m, ok := x.Func.(*parse.MemberExpr); ok && t.proof && m.Member.Name == "image" && t.imageForm(m, len(x.Args)) {
			// `x.image()`, `Discrete.image(x)`: the image of a value, a String (as `image(x)`)
			return check.StringType()
		}
		if id, ok := x.Func.(*parse.IdentExpr); ok && t.proof && id.Name.Name == "to_string" && len(x.Args) == 1 &&
			t.cr.Refs[id] != nil && t.cr.Refs[id].Kind == check.SymFunction && declFn(t.cr.Refs[id]) == nil {
			// `to_string(x)` of the universe: the text of a value, a String (as `image(x)`)
			return check.StringType()
		}
		if arg, ok := t.sayArg(x); ok {
			return t.typeOf(arg)
		}
		if id, ok := x.Func.(*parse.IdentExpr); ok && !t.proof && len(x.Args) == 2 && (t.cr.Refs[id] == nil || declFn(t.cr.Refs[id]) == nil) && id.Name.Name == "contains" {
			// `contains(xs, v)` the checker left unresolved: a Boolean
			if ct := t.typeOf(x.Args[0].Value); ct != nil && (ct.Kind == check.TkSequence || ct.Kind == check.TkSet || ct.Kind == check.TkCollection) {
				return check.BuiltinTypes()["Boolean"]
			}
		}
		if m, ok := x.Func.(*parse.MemberExpr); ok && !t.proof && len(x.Args) > 0 {
			// `Collections.contains(xs, v)` / `Collections.count(xs)`: the checker leaves the
			// package-qualified call of a Core collection function untyped
			if pkg, ok := m.Object.(*parse.IdentExpr); ok {
				if ps := t.cr.Refs[pkg]; ps != nil && ps.Kind == check.SymPackage && ps.Name == "Collections" {
					switch m.Member.Name {
					case "contains", "is_empty":
						return check.BuiltinTypes()["Boolean"]
					case "count":
						return check.BuiltinTypes()["Integral"]
					}
				}
			}
		}
		if _, ti, ok := t.resultIndex(x); ok {
			return ti // `f'result(i)` of an ensure (finding #815)
		}
		if t.proof && t.qualifiedCollectionUpdate(x) {
			// `Collections.append(xs, e)`, which the checker leaves untyped:
			// a collection of its first argument's type (finding #2260)
			return t.typeOf(x.Args[0].Value)
		}
		sym, name := t.calleeSym(x)
		if word, op := t.hardwareWord(x, sym, name); word != nil {
			return hardwareWordResult(word, op)
		}
		if sym == nil && !t.proof {
			if call := t.asFunctionCall(x); call != x {
				sym, _ = t.calleeSym(call)
			}
		}
		if sym != nil && sym.Type != nil {
			if sym.Type.Kind == check.TkFunc && len(sym.Type.Returns) == 1 {
				return sym.Type.Returns[0]
			}
			if sym.Kind == check.SymType {
				return sym.Type
			}
		}
	case *parse.IdentExpr:
		sym := t.cr.Refs[x]
		if sym == nil {
			return nil
		}
		if sym.Type != nil && sym.Type.Kind != check.TkBad {
			return sym.Type
		}
		switch d := sym.Decl.(type) {
		case *parse.NameBindStmt:
			return t.typeOf(d.RHS)
		case *parse.ForStmt:
			// `for n in T'range`: an integer of the range type T, or a member of the enumeration T
			if at, ok := d.Iter.(*parse.AttrExpr); ok && at.Attr.Name == "range" && !t.proof {
				if tid, ok := at.X.(*parse.IdentExpr); ok {
					if ts := t.cr.Refs[tid]; ts != nil && ts.Kind == check.SymType && ts.Type != nil {
						switch ts.Type.Kind {
						case check.TkRange:
							return check.BuiltinTypes()["Integral"]
						case check.TkEnum:
							return ts.Type
						}
					}
				}
			}
			// the variable of a `for` over an integer range is an integer
			if _, ok := d.Iter.(*parse.RangeExpr); ok {
				return check.BuiltinTypes()["Integral"]
			}
		}
	case *parse.AttrExpr:
		if x.Attr.Name == "name" && check.InlineVariantName(t.cr, x.X) != "" {
			return check.BuiltinTypes()["String"]
		}
		if !t.proof {
			if rt := t.typeOf(x.X); check.IsRangeValue(rt) && rangeValueElemOK(rt.Elem) {
				switch x.Attr.Name {
				case "first", "last":
					return rt.Elem
				case "count":
					return check.BuiltinTypes()["Integral"]
				}
			}
			if _, ok := t.scalarAttrNumber(x); ok {
				return check.BuiltinTypes()["Integral"]
			}
			if x.Attr.Name == "name" {
				if _, _, ok := t.enumAttrMember(x.X); ok {
					return check.BuiltinTypes()["String"]
				}
			}
		}
		// `T'first` / `T'last` of a scalar type is a value of T
		if id, ok := x.X.(*parse.IdentExpr); ok && !t.proof && (x.Attr.Name == "first" || x.Attr.Name == "last") {
			if sym := t.cr.Refs[id]; sym != nil && sym.Kind == check.SymType && sym.Type != nil {
				switch sym.Type.Kind {
				case check.TkEnum, check.TkReal, check.TkDecimal, check.TkChar, check.TkBoolean:
					return sym.Type
				}
			}
		}
		if x.Attr.Name == "old" || x.Attr.Name == "result" {
			if id, ok := x.X.(*parse.IdentExpr); ok {
				if sym := t.cr.Refs[id]; sym != nil && sym.Type != nil {
					if x.Attr.Name == "result" && sym.Type.Kind == check.TkFunc && len(sym.Type.Returns) == 1 {
						return sym.Type.Returns[0]
					}
					return sym.Type
				}
			}
		}
	case *parse.IntLiteral:
		return nil
	case *parse.BinaryExpr:
		// float arithmetic the checker left untyped (an operand of a contract's
		// comparison, `exponent * ln(base) <= C`): the type of its float operands
		switch x.Op {
		case scan.PLUS, scan.MINUS, scan.STAR, scan.SLASH:
			lt, rt := t.typeOf(x.Left), t.typeOf(x.Right)
			if kindOf(lt) == nkFloat && (rt == nil || kindOf(rt) == nkFloat) {
				return lt
			}
			if lt == nil && kindOf(rt) == nkFloat {
				return rt
			}
		}
	}
	return nil
}

func parseInt(text string) (*big.Int, bool) {
	s := strings.ReplaceAll(text, "_", "")
	base := 10
	if len(s) > 2 && s[0] == '0' {
		// 0x / 0b / 0o literals (R-01-NUMLIT_HEX-1, R-01-NUMLIT_BIN-1, R-01-NUMLIT_OCT-1);
		// a bare leading 0 stays decimal
		switch s[1] {
		case 'x', 'X':
			base, s = 16, s[2:]
		case 'b', 'B':
			base, s = 2, s[2:]
		case 'o', 'O':
			base, s = 8, s[2:]
		}
	}
	n, ok := new(big.Int).SetString(s, base)
	return n, ok
}

func (t *translator) expr0(e parse.Expr) T {
	if bt := t.cr.ParserBuildTypes[e]; bt != nil && t.cr.ParserBuilds[e] && !t.proof && !t.parserBuilding[e] {
		// a compile-time-evaluable Parser bound where a BuiltParser is expected: Parse's `prebuilt`,
		// the BuiltParser holding the parser (R-17-PARSE-24)
		if t.parserBuilding == nil {
			t.parserBuilding = map[parse.Expr]bool{}
		}
		t.parserBuilding[e] = true
		v := t.expr(e)
		delete(t.parserBuilding, e)
		// prebuilt links the parser's rules into the node table (R-17-GRAMMAR-3)
		if body := t.parseFn("prebuilt"); body != nil {
			if callee, ok := t.callee(body); ok {
				if t.genericRun(body) {
					sym := t.crOf(body).Symbols[body]
					if name, fixed := t.runInstance(body, sym, nil, []parse.Expr{e}); fixed {
						return eCall(name, []T{v})
					}
				} else {
					return eCall(callee, []T{v})
				}
			}
		}
		t.unsupported(e, "a parser bound where a BuiltParser is expected: Parse's prebuilt is not loaded")
		return bad
	}
	if bt := boundedCheckTy(t.cr, e); bt != nil && !t.boundedAt[e] {
		if !t.proof {
			// the run mode states the capacity check where the value is made: a call of a
			// generated function that binds the count to the range 0..Capacity (RangeOverflow
			// otherwise), as the statement-level `boundedGrowth` does
			if t.boundedAt == nil {
				t.boundedAt = map[parse.Expr]bool{}
			}
			t.boundedAt[e] = true
			v := t.expr(e)
			delete(t.boundedAt, e)
			return eCall(t.boundedCheckFn(bt, e), []T{v})
		}
		t.unsupported(e, "a bounded-collection growth inside an expression (R-17-BOUNDED-3)")
	}
	switch x := e.(type) {
	case *parse.RealLiteral:
		if !t.proof {
			return t.realLiteral(x)
		}
	case *parse.IntLiteral:
		if ti := t.typeOf(x); !t.proof && ti != nil && kindOf(ti) != nkNone {
			if v, ok := t.runNumLit(x, ti); ok {
				return v
			}
		}
		if ti := t.typeOf(x); ti != nil && !isIntLike(ti) {
			t.unsupported(x, "an integer literal of type %s", check.DisplayName(t.cr, ti))
			return bad
		}
		n, ok := parseInt(x.Text)
		if !ok {
			t.unsupported(x, "integer literal %s", x.Text)
			return bad
		}
		return eVal(valInt(n))
	case *parse.BoolLit:
		return eVal(valBool(x.Val))
	case *parse.NoneLit:
		return eVal(valNone)
	case *parse.ExistenceExpr:
		// `x?` is the core's `x <> NONE` (R-08-CHECK-1): the proof layer
		// takes it as the fact that x is present on the path it holds
		if id, ok := x.X.(*parse.IdentExpr); ok {
			if !t.proof && t.panicInfoBinder(id) != nil {
				// Every catchable panic delivers PanicInfo (R-15-INFO-1).
				// A presence test does not inspect any of its fields.
				return eVal(valBool(true))
			}
			if view := t.panicPayloadView(id); view != "" {
				return eField(eVar(view), "present")
			}
			if _, narrowed := t.narrow[id.Name.Name]; narrowed {
				return eVal(valBool(true)) // x is present in the arm that narrowed it
			}
		}
		if t.narrowedPath(x.X) {
			return eVal(valBool(true))
		}
		if xt := t.typeOf(x.X); xt != nil && xt.Kind == check.TkRef {
			if !t.proof && check.IsApproximate(xt.Elem) {
				return t.approximatePresence(x.X, xt)
			}
			return ePrim("ne", t.expr(x.X), eVal(valNone))
		}
		t.unsupported(x, "an existence test of a value that is not optional")
		return bad
	case *parse.StringLiteral:
		if x.IsFmt && !t.proof {
			return t.fString(x)
		}
		// a one-glyph literal where a CodePoint is expected is that member, a
		// value known by its number (R-02-GLYPH-4, R-02-CODE-2; finding
		// #1285): the checker typed it as the CodePoint slot's type. The core
		// knows a CodePoint by its number (Core.lean `codePointTy`), so the
		// literal is that number, as `CodePoint("H")` reads it.
		if ti := t.typeOf(x); ti != nil && ti.Kind == check.TkChar {
			if code := check.GlyphLiteralCode(x); code >= 0 {
				return eVal(valInt(big.NewInt(code)))
			}
		}
		if ti := t.typeOf(x); !t.proof && !x.IsFmt && !x.IsTriple && len(x.Text) >= 2 && ti != nil && ti.Kind == check.TkEnum && !ti.EnumSubset && len(ti.EnumGlyphs) == len(ti.EnumNames) {
			// a one-glyph literal where a glyph enumeration is expected is that member (R-02-GLYPH-4)
			g := strings.ReplaceAll(x.Text[1:len(x.Text)-1], `""`, `"`)
			for k, eg := range ti.EnumGlyphs {
				if eg == g {
					return eVal(valLit(t.nameOf(ti), k))
				}
			}
		}
		if ti := t.typeOf(x); !t.proof && !x.IsFmt && !x.IsTriple && len(x.Text) >= 2 && ti != nil && ti.Kind == check.TkSequence {
			// a quoted literal where a `List` of a glyph enumeration is expected is the list of the
			// members its code points name (R-02-GLYPH-4)
			if et := typeArg(ti, ti.Elem, 0); et != nil && et.Kind == check.TkEnum && !et.EnumSubset && len(et.EnumGlyphs) == len(et.EnumNames) {
				var vs []T
				ok := true
				for _, r := range strings.ReplaceAll(x.Text[1:len(x.Text)-1], `""`, `"`) {
					found := false
					for k, eg := range et.EnumGlyphs {
						if eg == string(r) {
							vs, found = append(vs, valLit(t.nameOf(et), k)), true
							break
						}
					}
					ok = ok && found
				}
				if ok {
					return eVal(valList(vs))
				}
			}
		}
		if x.IsTriple && !x.IsFmt && !t.proof {
			// a triple-quoted body, normalised as the language defines it (R-03-MULTI-2..8)
			return eVal(valStr(parse.StringLiteralBody(x.Text)))
		}
		if x.IsFmt || x.IsTriple || len(x.Text) < 2 {
			t.unsupported(x, "an f-string or triple-quoted string")
			return bad
		}
		// A quoted literal writes a `List(CodePoint)` value, or a `List(S)` for a subset S
		// of CodePoint (R-02-GLYPH-4, R-02-SUBSET-1, R-03-STRING-4 item 2): the list of its
		// code points' numbers. Brava strings have no backslash escapes: the text between
		// the quotes is the value, a doubled quote standing for one (R-03-LITERAL-3).
		lit := eVal(valStr(strings.ReplaceAll(x.Text[1:len(x.Text)-1], `""`, `"`)))
		if t.proof {
			// proof mode: the text of a `List(CodePoint)` literal is marked, so the analysis
			// knows each element is a `CodePoint` (the surrogates excluded) and a text built
			// from it and another code point stays that; a literal of a glyph subset keeps
			// its exact code points (the hull misses the subset's holes)
			sub := false
			if ti := t.typeOf(x); ti != nil && ti.Kind == check.TkSequence {
				el := ti.Elem
				if el == nil && len(ti.Params) >= 1 {
					el = ti.Params[0]
				}
				sub = el != nil && el.Kind == check.TkChar && el.CharSubset
			}
			if !sub {
				return ePrim("cpList", lit)
			}
		}
		return lit
	case *parse.IdentExpr:
		return t.ident(x)
	case *parse.UnaryExpr:
		switch x.Op {
		case scan.MINUS:
			if !t.proof {
				if r, ok := t.numNeg(x); ok {
					return r
				}
			}
			if !t.intOperand(x.X) {
				t.unsupported(x, "negation of a non-integer")
				return bad
			}
			if lit, ok := x.X.(*parse.IntLiteral); ok {
				if n, ok := parseInt(lit.Text); ok {
					return eVal(valInt(n.Neg(n)))
				}
			}
			return ePrim("neg", t.expr(x.X))
		case scan.KW_NOT:
			return ePrim("not", t.expr(x.X))
		}
		t.unsupported(x, "unary operator %v", x.Op)
		return bad
	case *parse.BinaryExpr:
		return t.binary(x)
	case *parse.ConcatExpr:
		if v, ok := t.parserSequence(x); ok {
			return v
		}
		// proof mode: `xs & e` of a list and one element (#1351) is `append(xs, e)`,
		// the term the prover already reads (the core `concat` joins two lists)
		{
			if lt, rt := t.typeOf(x.Left), t.typeOf(x.Right); lt != nil && rt != nil {
				switch {
				case t.textAndCodePoint(lt, rt):
					return ePrim("concat", t.expr(x.Left), t.cpText(t.expr(x.Right)))
				case t.textAndCodePoint(rt, lt):
					return ePrim("concat", t.cpText(t.expr(x.Left)), t.expr(x.Right))
				case lt.Kind == check.TkSequence && rt.Kind != check.TkSequence:
					return ePrim("append", t.expr(x.Left), t.expr(x.Right))
				case lt.Kind != check.TkSequence && rt.Kind == check.TkSequence && !check.IsText(rt) && t.typeOf(x) == rt:
					empty := eCall(t.emptyFn(rt, x), nil)
					head := ePrim("append", empty, t.expr(x.Left))
					return ePrim("concat", head, t.expr(x.Right))
				}
			}
		}
		if t.proof {
			lt, rt := t.typeOf(x.Left), t.typeOf(x.Right)
			if textOrUnknown(lt) && textOrUnknown(rt) && (lt != nil && check.IsText(lt) || rt != nil && check.IsText(rt)) {
				return ePrim("concat", t.textOperand(x.Left), t.textOperand(x.Right))
			}
		}
		return ePrim("concat", t.expr(x.Left), t.expr(x.Right))
	case *parse.CallExpr:
		if v, ok := t.loanTop[x]; ok {
			return v
		}
		return t.call(x)
	case *parse.MemberExpr:
		if id, ok := x.Object.(*parse.IdentExpr); ok && id.Name.Name == "StringOps" {
			// `StringOps.CRLF`, `StringOps.NEWLINE` (R-03-CONTROL-2): the static String the
			// lowering folds it to, a literal (finding #2292)
			if ps := t.cr.Refs[id]; ps != nil && ps.Kind == check.SymPackage {
				if text, ok := check.StringOpsLineEndings[x.Member.Name]; ok {
					return t.textLit(text)
				}
			}
		}
		if id, ok := x.Object.(*parse.IdentExpr); ok {
			if view := t.panicViews[t.panicInfoBinder(id)]; view != "" &&
				(x.Member.Name == "source" || x.Member.Name == "line") {
				return eField(eVar(view), x.Member.Name)
			}
		}
		_, path := accessPath(x)
		if b, ok := t.narrow[path]; ok {
			return eVar(b)
		}
		if f, ok := t.selfField(x); ok {
			return eVar(f)
		}
		if id, ok := x.Object.(*parse.IdentExpr); ok && t.dsl != nil && t.dslName(id.Name.Name) && t.cr.Refs[id] == nil {
			// `it.field` of the element of a Query argument
			return eField(eVar(t.dsl.name), x.Member.Name)
		}
		ot := t.typeOf(x.Object)
		if ot != nil && ot.Kind == check.TkRef && t.narrowedPath(x.Object) {
			ot = typeArg(ot, ot.Elem, 0) // `x.f.g` after the guard `x.f?`: the field is read through its binder
		}
		if ot != nil && (ot.Kind == check.TkGroup || t.proof && scalarClass(ot) || !t.proof && ot.Kind == check.TkClass && t.classOf(ot) != nil) {
			return eField(t.expr(x.Object), x.Member.Name)
		}
		if !t.proof {
			if id, ok := x.Object.(*parse.IdentExpr); ok {
				if ps := t.cr.Refs[id]; ps != nil && (ps.Kind == check.SymPackage || ps.Kind == check.SymGateway) && ps.Members != nil {
					// `Pkg.CONST`, `Gateway.CONST`: the constant of that package or gateway, its initialiser inlined
					if ms := ps.Members.Symbols[x.Member.Name]; len(ms) == 1 && ms[0] != nil && ms[0].Kind == check.SymConstant {
						ti := t.typeOf(x)
						if ti == nil {
							ti = ms[0].Type
						}
						if v, ok := t.constRead(ms[0], ti); ok {
							return v
						}
						if et := ms[0].Type; et != nil && et.Kind == check.TkEnum && !et.EnumSubset {
							// `Math.HalfEven`: a member of a package's enumeration named through the package
							for k, n := range et.EnumNames {
								if n == x.Member.Name {
									return eVal(valLit(t.nameOf(et), k))
								}
							}
						}
						if v, ok := t.hostConstant(ps, ms[0], ti, x); ok {
							return v
						}
					}
				}
				if sym := t.cr.Refs[id]; sym != nil && sym.Kind == check.SymType && sym.Type != nil {
					if v, ok := t.typeMember(sym, x); ok {
						return v
					}
				}
			}
			if q, ok := x.Object.(*parse.MemberExpr); ok {
				// `Pkg.Color.Red`: the member of a package's enumeration
				if id, ok := q.Object.(*parse.IdentExpr); ok {
					if ps := t.cr.Refs[id]; ps != nil && ps.Kind == check.SymPackage && ps.Members != nil {
						if ms := ps.Members.Symbols[q.Member.Name]; len(ms) == 1 && ms[0] != nil && ms[0].Kind == check.SymType && ms[0].Type != nil {
							if v, ok := t.typeMember(ms[0], x); ok {
								return v
							}
						}
					}
				}
			}
		}
		t.unsupported(x, "member access .%s", x.Member.Name)
		return bad
	case *parse.IndexExpr:
		if rg, isSlice := x.Index.(*parse.RangeExpr); isSlice {
			if !t.proof {
				return t.runSlice(x, x.Array, rg)
			}
			t.unsupported(x, "a slice")
			return bad
		}
		if at := t.typeOf(x.Array); !t.proof && at != nil && at.Kind == check.TkCollection && !check.IsBounded(at) && x.Via == "at" {
			// `m.at(keys)` (R-09-IDX-13): the value of each key, in the order given
			if value, ok := t.gatherIterable(x, at, t.typeOf(x.Index)); ok {
				return value
			}
			return t.mapAtList(x, at)
		}
		if at := t.typeOf(x.Array); !t.proof && at != nil && at.Kind == check.TkCollection && x.Via != "at" {
			// a Map subscript: the value of the key, a missing key panics (R-07-MAP-4)
			t.ty(at, x) // the key needs a core order
			return ePrim("mapAt", t.expr(x.Array), t.expr(x.Index))
		}
		if at, it := t.typeOf(x.Array), t.typeOf(x.Index); !t.proof && at != nil && at.Kind == check.TkSequence && (x.Via == "at" || it != nil && it.Kind == check.TkSequence && it.Elem != nil && isIntLike(typeArg(it, it.Elem, 0))) {
			// `xs.at(positions)` (R-09-IDX-13): the elements at each position, in the order given
			if value, ok := t.gatherIterable(x, at, it); ok {
				return value
			}
			name := t.helperName("gather", at)
			if !t.genDone[name] {
				t.genDone[name] = true
				lty, pty := t.ty(at, x), tyList(tyIntegral)
				one := eVal(valInt(big.NewInt(1)))
				t.gen = append(t.gen, fn(name, []T{param("s", lty, false), param("p", pty, false)}, lty, nil, nil, []T{
					sDecl("r", lty, eVal(valList(nil))),
					sDecl("j", tyIntegral, one),
					sWhile(eVal(valBool(true)), nil, []T{
						sCond(ePrim("lt", ePrim("count", eVar("p")), eVar("j")), []T{sExit}, nil),
						sAssign("r", ePrim("append", eVar("r"), ePrim("index", eVar("s"), ePrim("index", eVar("p"), eVar("j"))))),
						sAssign("j", ePrim("add", eVar("j"), one)),
					}),
					sRet(eVar("r")),
				}))
			}
			return eCall(name, []T{t.expr(x.Array), t.expr(x.Index)})
		}
		if at := t.typeOf(x.Array); at == nil || at.Kind != check.TkSequence {
			t.unsupported(x, "a subscript of a non-List")
			return bad
		}
		return ePrim("index", t.expr(x.Array), t.expr(x.Index))
	case *parse.AttrExpr:
		return t.attr(x)
	}
	if rg, ok := e.(*parse.RangeExpr); ok && !t.proof {
		return t.rangeLit(rg)
	}
	if _, ok := e.(*parse.RangeExpr); ok {
		t.unsupported(e, "a Range value (`lo..hi` as a value has no run-time representation in the core; `for` over a range and a slice bound are translated)")
		return bad
	}
	t.unsupported(e, "expression %T", e)
	return bad
}

// intOperand: an operand of integer type, or an integer literal (whose
// type the checker may leave to its context).
func (t *translator) intOperand(e parse.Expr) bool {
	if ti := t.typeOf(e); ti != nil {
		if check.IsRangeValue(ti) && !t.proof {
			return false // a range value is a record of its bounds, not an integer
		}
		return isIntLike(ti)
	}
	switch x := e.(type) {
	case *parse.IntLiteral:
		return true
	case *parse.IdentExpr:
		sym := t.cr.Refs[x]
		return t.posLoopVars[sym] || t.proof && t.positionLoopVar(sym)
	case *parse.AttrExpr:
		// T'first / T'last / T'count of a scalar type: a constant (#775)
		_, ok := t.typeAttr(x)
		return ok
	case *parse.UnaryExpr:
		return x.Op == scan.MINUS && t.intOperand(x.X)
	case *parse.BinaryExpr:
		return t.intOperand(x.Left) && t.intOperand(x.Right)
	case *parse.CallExpr:
		// count, quotient and remainder give integers (the checker leaves
		// these built-ins untyped; finding #799), as in orderedOperand
		sym, name := t.calleeSym(x)
		if sym != nil && t.fnName[declFn(sym)] != "" && !t.isQueryCount(sym) || len(x.Args) == 0 {
			return false
		}
		switch name {
		case "count", "Math.quotient", "Math.remainder", "quotient", "remainder":
			return true
		}
	}
	return false
}

// positionLoopVar: sym is the variable of `for i in xs'range` over a List (a
// String included), a Position(xs) (R-02-POS-3, R-10-LOOP-5). The checker
// leaves it untyped; a position is a 1-based integer that widens to Integral
// (R-02-POS-2), so arithmetic on it (`i + 1`, R-02-POS-4) is integer
// arithmetic (finding #2257).
func (t *translator) positionLoopVar(sym *check.Symbol) bool {
	if sym == nil || sym.Kind != check.SymVariable {
		return false
	}
	fs, ok := sym.Decl.(*parse.ForStmt)
	if !ok || fs.Var.Name != sym.Name || fs.Var2.Name != "" {
		return false
	}
	a, ok := fs.Iter.(*parse.AttrExpr)
	if !ok || a.Attr.Name != "range" {
		return false
	}
	id, ok := a.X.(*parse.IdentExpr)
	if !ok {
		return false
	}
	if s := t.cr.Refs[id]; s == nil || s.Kind != check.SymVariable && s.Kind != check.SymParameter {
		return false
	}
	at := t.typeOf(id)
	return at != nil && at.Kind == check.TkSequence
}

func (t *translator) ident(x *parse.IdentExpr) T {
	sym := t.cr.Refs[x]
	if r, ok := t.dslIdent(x); ok {
		return r
	}
	if sym == nil && !t.proof {
		// the names the prelude gives to literals, in a position the checker leaves unresolved
		// (the default of a group field: `width: @Width = NONE`)
		switch x.Name.Name {
		case "NONE":
			return eVal(valNone)
		case "TRUE":
			return eVal(valBool(true))
		case "FALSE":
			return eVal(valBool(false))
		}
	}
	if sym == nil {
		t.unsupported(x, "unresolved name %s", x.Name.Name)
		return bad
	}
	switch sym.Kind {
	case check.SymVariable, check.SymParameter:
		if check.IsHardwareRaw(sym.Type) {
			t.unsupported(x, "a Hardware.Raw value outside the byte-backed codec")
			return bad
		}
		if v, ok := t.rename[x.Name.Name]; ok {
			return eVar(v)
		}
		if sym.Type != nil && sym.Type.Kind == check.TkRef {
			if b, ok := t.narrow[x.Name.Name]; ok && !t.rawAddressProof() {
				// narrowed by an enclosing `case` on x (the checker may leave the read's type @T
				// after an `exit when not x?`): the present value, in both modes (finding #2259)
				return eVar(b)
			}
			if ti := t.cr.TypeOf[x]; ti != nil && ti.Kind != check.TkBad && ti.Kind != check.TkRef {
				// narrowed by `x?` to its present value (R-08-CHECK-3): the
				// core reads it through the `some` binder of the case its
				// guard translates to
				if b, ok := t.narrow[x.Name.Name]; ok {
					return eVar(b)
				}
				t.unsupported(x, "a read of optional %s narrowed to its present value", x.Name.Name)
				return bad
			}
		}
		return eVar(local(x.Name.Name))
	}
	ti := t.typeOf(x)
	if ti == nil {
		ti = sym.Type
	}
	if ti != nil && ti.Kind == check.TkEnum && !ti.EnumSubset {
		for k, n := range ti.EnumNames {
			if n == sym.Name {
				return eVal(valLit(t.nameOf(ti), k))
			}
		}
	}
	if ti != nil && ti.Kind == check.TkBoolean && (sym.Name == "TRUE" || sym.Name == "FALSE") {
		return eVal(valBool(sym.Name == "TRUE"))
	}
	if sym.Name == "NONE" {
		return eVal(valNone)
	}
	if text, ok := check.StringOpsLineEndings[sym.Name]; ok && check.IsPackageMember(sym, "StringOps") {
		// a bare StringOps line ending after `use StringOps` (R-03-CONTROL-2): the
		// static String the lowering folds it to, a literal (finding #2292)
		return t.textLit(text)
	}
	if !t.proof && check.IsCodePointMember(sym) {
		// `LineFeed`, `Tab`, ...: a CodePoint known by its number (R-02-CODE-2)
		if n, ok := check.CodePointMemberCode(sym.Name); ok {
			return eVal(valInt(big.NewInt(n)))
		}
	}
	if !t.proof && sym.Kind == check.SymConstant && sym.Name == "MAX_LENGTH" && sym.Decl != nil && parse.NodeSpan(sym.Decl) == diag.NoSpan {
		// Core's named number `MAX_LENGTH = 2 ** 32` (R-07-COLL-6)
		return eVal(valInt(new(big.Int).Lsh(big.NewInt(1), 32)))
	}
	if !t.proof && sym.Kind == check.SymConstant {
		if v, ok := t.constRead(sym, ti); ok {
			return v
		}
	}
	if !t.proof && sym.Kind == check.SymFunction {
		if v, ok := t.funcValue(x, nil); ok {
			return v
		}
	}
	t.unsupported(x, "a reference to %s (a constant or non-local)", x.Name.Name)
	return bad
}

// typeMember: `T.Member` of the type symbol sym: a code point of CodePoint (R-02-CODE-2) or a
// member of an enumeration.
func (t *translator) typeMember(sym *check.Symbol, x *parse.MemberExpr) (T, bool) {
	switch {
	case sym.Type.Kind == check.TkChar:
		if n, ok := check.CodePointMemberCode(x.Member.Name); ok {
			return eVal(valInt(big.NewInt(n))), true
		}
	case sym.Type.Kind == check.TkEnum && !sym.Type.EnumSubset:
		for k, n := range sym.Type.EnumNames {
			if n == x.Member.Name {
				return eVal(valLit(t.nameOf(sym.Type), k)), true
			}
		}
	}
	return nil, false
}

// staticConstPath reads a folded constant or one of its stored group fields.
func (t *translator) staticConstPath(e parse.Expr) *check.StaticValue {
	read := func(sym *check.Symbol) *check.StaticValue {
		if sym != nil && sym.Kind == check.SymConstant {
			if decl, ok := sym.Decl.(*parse.ConstDecl); ok {
				return check.StaticConstOf(t.cr, decl)
			}
		}
		return nil
	}
	switch x := e.(type) {
	case *parse.IdentExpr:
		return read(t.cr.Refs[x])
	case *parse.MemberExpr:
		if id, ok := x.Object.(*parse.IdentExpr); ok {
			if pkg := t.cr.Refs[id]; pkg != nil && pkg.Kind == check.SymPackage && pkg.Members != nil {
				if members := pkg.Members.Symbols[x.Member.Name]; len(members) == 1 {
					return read(members[0])
				}
			}
		}
		object := t.staticConstPath(x.Object)
		if object != nil && object.Type != nil && object.Type.Kind == check.TkGroup {
			for i, field := range object.Type.Fields {
				if field.Name == x.Member.Name && i < len(object.Fields) {
					return object.Fields[i]
				}
			}
		}
	}
	return nil
}

// constRead: a read of a constant of this unit is its initialiser, inlined at
// the read site (package constants have no run-time representation and the
// compiler evaluates them at compile time, R-12-CONST-1): a pure expression
// of the same value and the same panics, evaluated where it is read. A
// constant of another unit (its initialiser has no type table here) stays
// unsupported.
func (t *translator) constRead(sym *check.Symbol, ti *check.TypeInfo) (T, bool) {
	var init parse.Expr
	switch d := sym.Decl.(type) {
	case *parse.ConstDecl:
		init = d.Init
	case *parse.TypedVarDecl:
		init = d.Init
	}
	if init == nil || t.inlining > 8 {
		return nil, false
	}
	if t.cr.TypeOf[init] == nil {
		// a constant of another unit: its initialiser is read in that unit's scope
		for _, cr := range t.otherCRs {
			if cr.TypeOf[init] != nil {
				var v T
				var ok bool
				t.withCR(cr, func() { v, ok = t.constRead(sym, ti) })
				return v, ok
			}
		}
		return nil, false
	}
	if ti == nil {
		ti = sym.Type
	}
	t.inlining++
	var v T
	if !t.proof && sym.Type != nil && t.optPromotion(sym.Type, init) {
		// `LITERAL: @Small = 9`: the constant is a `Small` promoted to the optional
		// (R-08-PROMOTE-1), as a binding promotes it
		v = promoted(t.exprAs(init, typeArg(sym.Type, sym.Type.Elem, 0)))
	} else {
		v = t.exprAs(init, ti)
	}
	t.inlining--
	if m, ok := v.(map[string]T); ok && !t.proof && ti != nil && (ti.Kind == check.TkSequence || ti.Kind == check.TkGroup || ti.Kind == check.TkEnum) {
		_, lit := m["val"]
		_, rec := m["record"]
		if lit && (ti.Kind == check.TkSequence || ti.Kind == check.TkEnum) || rec && ti.Kind == check.TkGroup {
			// (a group constant of literal fields is typed the same way: a field read of the bare
			// record would carry the literals' types, not the group's)
			// a list constant of literals is typed by its declared type where it is read:
			// the core types a bare list literal by its values, not by the constant's type,
			// so a subscript of it would carry the values' type (`TRANSITION[i]`)
			enc, _ := Encode(v)
			name := fmt.Sprintf("const'%s'%x", sym.Name, hashOf(string(enc)))
			if !t.genDone[name] {
				t.genDone[name] = true
				t.gen = append(t.gen, fn(name, nil, t.ty(ti, sym.Decl), nil, nil, []T{sRet(v)}))
			}
			return eCall(name, nil), true
		}
	}
	return v, true
}

// fString translates an f-string whose interpolations are all Strings to the
// concatenation of its parts, left to right (R-03-FSTR-1). Formatting a
// number, a decimal or any other type needs a text primitive the core does not
// have, so such an f-string stays unsupported.
func (t *translator) fString(x *parse.StringLiteral) T {
	var acc T
	add := func(e T) {
		if acc == nil {
			acc = e
		} else {
			acc = ePrim("concat", acc, e)
		}
	}
	for _, p := range x.Parts {
		if !p.IsExpr {
			add(t.textLit(p.Text))
			continue
		}
		v, ok := t.formatValue(p.Expr, x)
		if !ok {
			return bad
		}
		add(v)
	}
	if acc == nil {
		return t.textLit("")
	}
	return acc
}

func (t *translator) attr(x *parse.AttrExpr) T {
	a := x.Attr.Name
	if a == "name" {
		if name := check.InlineVariantName(t.cr, x.X); name != "" {
			return t.textLit(name)
		}
	}
	if id, ok := x.X.(*parse.IdentExpr); ok {
		sym := t.cr.Refs[id]
		switch {
		case a == "old" && sym != nil && sym.Kind == check.SymParameter:
			if sym == t.projectionLoan {
				return eVar(local(id.Name.Name))
			}
			return eVar(local(id.Name.Name) + "'old")
		case a == "result" && t.inEnsure:
			return eVar("result")
		case (a == "first" || a == "last") && sym != nil && sym.Kind == check.SymType && sym.Type != nil && sym.Type.Kind == check.TkRange:
			v := sym.Type.Low
			if a == "last" {
				v = sym.Type.High
			}
			return eVal(valInt(big.NewInt(v)))
		}
	}
	if v, ok := t.rangeValueAttr(x); ok {
		return v
	}
	if !t.proof {
		if id, ok := x.X.(*parse.IdentExpr); ok && (a == "first" || a == "last") {
			// the first and last position of a List or String variable: 1 and count (the bounds of `xs'range`)
			if sym := t.cr.Refs[id]; sym != nil && sym.Kind != check.SymType {
				if at := t.typeOf(x.X); at != nil && at.Kind == check.TkSequence && !check.IsBounded(at) {
					if a == "first" {
						return eVal(valInt(big.NewInt(1)))
					}
					return ePrim("count", t.expr(x.X))
				}
			}
		}
		if v, ok := t.typeAttr(x); ok {
			return v
		}
		if v, ok := t.runTypeAttr(x); ok {
			return v
		}
		if n, ok := t.scalarAttrNumber(x); ok {
			return eVal(valInt(n))
		}
		if a == "name" {
			if name, _, ok := t.enumAttrMember(x.X); ok {
				return t.textLit(name)
			}
		}
	}
	switch a {
	case "range", "first", "last":
		t.unsupported(x, "attribute '%s of a Range value or of a type that is no integer range (a Range has no run-time representation in the core)", a)
	case "code":
		t.unsupported(x, "attribute 'code (the declared number of an enumeration member, and the member of a number: no core form)")
	default:
		t.unsupported(x, "attribute '%s", a)
	}
	return bad
}

// intPow: `lx ** rx` over integers (l, r their terms; x the whole expression for
// the literal fold), or ok=false when an operand is not an integer.
func (t *translator) intPow(x *parse.BinaryExpr, lx, rx parse.Expr, l, r T) (T, bool) {
	if !t.intOperand(lx) || !t.intOperand(rx) {
		return nil, false
	}
	if x != nil {
		if word := t.fixedHardwarePower(x); word != nil {
			return t.hardwareWordOp(word, "wrap_pow", []T{l, r}, x), true
		}
		if v, ok := literalPow(x); ok {
			return eVal(valInt(v)), true
		}
	}
	if id, ok := rx.(*parse.IdentExpr); ok && t.litExp[id.Name.Name] != nil {
		// instanceAt: the exponent is the call's literal argument (as the proof
		// layer's proofExpr reads it, #825): with a literal base the power is a
		// constant, else the core's `pow n`
		n := t.litExp[id.Name.Name]
		if bl, ok := litIntTerm(l); ok && n.IsInt64() && n.Sign() >= 0 && n.Cmp(big.NewInt(4096)) <= 0 {
			return eVal(valInt(new(big.Int).Exp(bl, n, nil))), true
		}
		r = eVal(valInt(n))
	}
	if n, ok := litIntTerm(r); ok && n.Sign() >= 0 && n.Cmp(big.NewInt(4096)) <= 0 {
		return ePrimN(n.Int64(), l), true
	}
	return ePrim("ipow", l, r), true
}

// sameTotalIntegerTerm compares arithmetic over integer literals and local reads.
// A subtraction can fold to zero only when evaluating either equal operand is total.
func sameTotalIntegerTerm(left, right T) bool {
	l, _ := left.(map[string]T)
	r, _ := right.(map[string]T)
	if v, ok := l["var"].(map[string]T); ok {
		w, _ := r["var"].(map[string]T)
		n, ok := v["x"].(string)
		other, _ := w["x"].(string)
		return ok && n == other
	}
	if l["val"] != nil && r["val"] != nil {
		// litIntTerm also recognizes constants inside checked conversions.
		n, lok := litIntTerm(left)
		m, rok := litIntTerm(right)
		return lok && rok && n.Cmp(m) == 0
	}
	lp, _ := l["prim"].(map[string]T)
	rp, _ := r["prim"].(map[string]T)
	op, _ := lp["op"].(string)
	if op != rp["op"] {
		return false
	}
	switch op {
	case "add", "sub", "mul", "neg":
		a, _ := lp["args"].([]T)
		b, _ := rp["args"].([]T)
		if len(a) == 0 || len(a) != len(b) {
			return false
		}
		for i := range a {
			if !sameTotalIntegerTerm(a[i], b[i]) {
				return false
			}
		}
		return true
	}
	return false
}

func (t *translator) binary(x *parse.BinaryExpr) T {
	if n, ok := check.ErasedQuantity(x); ok {
		return t.expr(n) // `n * U` is n (R-02-UNIT-11)
	}
	if cv := check.ExactConversionOf(t.cr, x); cv != nil {
		return t.exactConversion(x, cv) // `x to U` of an exact x (R-02-UNIT-10)
	}
	if r, ok := t.realInLiteralRange(x); ok {
		return r
	}
	if !t.proof {
		if r, ok := t.runNumBinary(x); ok {
			return r
		}
	}
	if !t.proof && (x.Op == scan.PLUS || x.Op == scan.MINUS || x.Op == scan.STAR) {
		if call, ok := t.userOperator(x); ok {
			return call
		}
	}
	l, r := t.expr(x.Left), T(nil)
	if lt := t.typeOf(x.Left); !t.proof && (x.Op == scan.EQEQ || x.Op == scan.SLASHEQ) && lt != nil && t.unresolvedType(x.Right) {
		// an operand the checker leaves to its context (`List(...)`): the other operand's type
		if c, ok := x.Right.(*parse.CallExpr); ok && (lt.Kind == check.TkSequence || lt.Kind == check.TkSet) {
			t.hintColl, t.hintCollCall = lt, c
		}
		r = t.exprAs(x.Right, lt)
	} else {
		r = t.expr(x.Right)
	}
	arith := func(op string) T {
		if !t.intOperand(x.Left) || !t.intOperand(x.Right) {
			t.unsupported(x, "arithmetic on a non-integer type")
			return bad
		}
		// Fixed-width Hardware operators wrap before a caller can observe their value.
		if word := t.typeOf(x); word != nil && word.HardwareName != "" &&
			(word.Kind == check.TkRange && word.HwBits > 0 && word.HwBits < 64 ||
				!t.proof && word.HardwareName == "Uint64") {
			return t.hardwareWordOp(word, "wrap_"+op, []T{l, r}, x)
		}
		if op == "sub" && sameTotalIntegerTerm(l, r) {
			return eVal(valInt(new(big.Int)))
		}
		return ePrim(op, l, r)
	}
	switch x.Op {
	case scan.PLUS:
		return arith("add")
	case scan.MINUS:
		return arith("sub")
	case scan.STAR:
		return arith("mul")
	case scan.STARSTAR:
		// integer power (R-00-SEM_ARITH-1, R-00-REALPOW-1): an exponent known at
		// compile time is the core's `pow n`, any other `ipow` (a negative
		// exponent is RangeOverflow). Same translation as the proof mode's
		// (proof.go): Lean's `Prim.pow`/`Prim.ipow` are already evaluated and proven.
		if r, ok := t.intPow(x, x.Left, x.Right, l, r); ok {
			return r
		}
		t.unsupported(x, "arithmetic on a non-integer type")
		return bad
	case scan.EQEQ, scan.SLASHEQ:
		if !t.proof {
			left, right := t.typeOf(x.Left), t.typeOf(x.Right)
			if signedRangeValue(left) && signedRangeValue(right) && t.rangeValueName(left) != t.rangeValueName(right) {
				call := eCall(t.rangeEqualityFn(left, right), []T{l, r})
				if x.Op == scan.SLASHEQ {
					return ePrim("not", call)
				}
				return call
			}
		}
		// a class that defines `equality_key` compares its keys (R-06-HASH-3, #605)
		if k, ok := t.equalityKey(x.Left); ok {
			l, r = eCall(k, []T{l}), eCall(k, []T{r})
		}
		if !t.proof && t.intOperand(x.Left) && t.intOperand(x.Right) {
			// two integer ranges are nominal types in the core, and `==` checks the right operand
			// against the left's type: operands of different ranges are compared as integers
			lt, rt := t.typeOf(x.Left), t.typeOf(x.Right)
			if lt != nil && rt != nil && lt != rt && lt.Kind == check.TkRange && rt.Kind == check.TkRange {
				if !t.genDone["eq'int"] {
					t.genDone["eq'int"] = true
					t.gen = append(t.gen, fn("eq'int", []T{param("a", tyIntegral, false), param("b", tyIntegral, false)}, tyBoolean, nil, nil,
						[]T{sRet(ePrim("eq", eVar("a"), eVar("b")))}))
				}
				call := eCall("eq'int", []T{l, r})
				if x.Op == scan.EQEQ {
					return call
				}
				return ePrim("not", call)
			}
		}
		if x.Op == scan.EQEQ {
			return ePrim("eq", l, r)
		}
		return ePrim("ne", l, r)
	case scan.LT, scan.LTEQ, scan.GT, scan.GTEQ:
		if gl, gr := t.derivedGroup(x.Left), t.derivedGroup(x.Right); gl != nil && gr != nil &&
			t.nameOf(gl) == t.nameOf(gr) {
			return t.groupOrder(x, gl, l, r)
		}
		if k := t.orderKeyOf(x.Left, x.Right); k != "" {
			l, r = eCall(k, []T{l}), eCall(k, []T{r})
		} else if !t.orderedOperand(x.Left) || !t.orderedOperand(x.Right) {
			t.unsupported(x, "an ordering comparison of %s values", t.operandTypeName(x.Left, x.Right))
			return bad
		}
		if et := t.typeOf(x.Left); !t.proof && et != nil && et.Kind == check.TkEnum && !et.EnumSubset {
			// an enumeration member is a literal that takes its type from context: the operands
			// of an ordering are checked against the parameters of a generated comparison
			cmp := func(prim string) T {
				name := prim + "'" + t.nameOf(et)
				if !t.genDone[name] {
					t.genDone[name] = true
					t.gen = append(t.gen, fn(name, []T{param("a", t.ty(et, x), false), param("b", t.ty(et, x), false)}, tyBoolean, nil, nil,
						[]T{sRet(ePrim(prim, eVar("a"), eVar("b")))}))
				}
				return eCall(name, []T{l, r})
			}
			switch x.Op {
			case scan.LT:
				return cmp("lt")
			case scan.LTEQ:
				return cmp("le")
			case scan.GT:
				return ePrim("not", cmp("le"))
			default:
				return ePrim("not", cmp("lt"))
			}
		}
		switch x.Op {
		case scan.LT:
			return ePrim("lt", l, r)
		case scan.LTEQ:
			return ePrim("le", l, r)
		// `a > b` is `not (a <= b)`, not `b < a`: the operands keep their
		// evaluation order (which panic comes first is observable).
		case scan.GT:
			return ePrim("not", ePrim("le", l, r))
		default:
			return ePrim("not", ePrim("lt", l, r))
		}
	case scan.KW_IN:
		if rt := t.typeOf(x.Right); !t.proof && check.IsRangeValue(rt) && rangeValueElemOK(rt.Elem) {
			return eCall(t.rangeInFn(rt), []T{t.rangeValueRank(rt.Elem, l, x.Left), r})
		}
	case scan.KW_AND:
		return ePrim("and", l, r) // short-circuit in Eval (R-09-SHORT-1)
	case scan.KW_OR:
		return ePrim("or", l, r)
	case scan.KW_XOR:
		return ePrim("ne", l, r) // both operands evaluated, as xor requires
	}
	t.unsupported(x, "binary operator %v", x.Op)
	return bad
}

// ordered: a scalar type whose core image Lean's `cmpVal` orders (`Ty.ordered`
// in Check.lean: ranges, Integral, Boolean, enumerations, code points, and a
// List of an ordered element, lexicographically, R-17-LIST-9: a String among
// them, R-03-STRING-3) with `<` as a primitive. A group with a derived
// `Comparable(...)` is ordered by a generated function (order.go); a Set or
// Map has no order in the core.
func ordered(ti *check.TypeInfo) bool {
	if ti == nil {
		return false
	}
	switch ti.Kind {
	case check.TkSequence:
		return ordered(typeArg(ti, ti.Elem, 0))
	case check.TkIntegral, check.TkCountable, check.TkRange, check.TkByte, check.TkBoolean, check.TkChar:
		return true
	case check.TkEnum:
		return !ti.EnumSubset
	}
	return false
}

// orderedOperand: an operand of an ordered type, or a literal of one (whose
// type the checker may leave to its context).
func (t *translator) orderedOperand(e parse.Expr) bool {
	if ti := t.typeOf(e); ti != nil {
		return ordered(ti) || !t.proof && ti.Kind == check.TkSequence && t.keyOrdered(ti)
	}
	switch x := e.(type) {
	case *parse.StringLiteral, *parse.BoolLit:
		return true
	case *parse.AttrExpr:
		// T'first / T'last / T'count of a scalar type: a constant (#775)
		_, ok := t.typeAttr(x)
		return ok
	case *parse.CallExpr:
		// The built-ins `call` maps to core prims are not typed by the
		// checker: count, quotient and remainder give integers; first and
		// last give an element of their argument.
		sym, name := t.calleeSym(x)
		if sym != nil && t.fnName[declFn(sym)] != "" && !t.isQueryCount(sym) || len(x.Args) == 0 {
			return false
		}
		switch name {
		case "count", "Math.quotient", "Math.remainder", "quotient", "remainder":
			return true
		case "first", "last":
			if at := t.typeOf(x.Args[0].Value); at != nil && at.Kind == check.TkSequence {
				return ordered(typeArg(at, at.Elem, 0))
			}
		}
		return false
	}
	return t.intOperand(e)
}

func (t *translator) operandTypeName(es ...parse.Expr) string {
	for _, e := range es {
		if ti := t.typeOf(e); ti != nil && !ordered(ti) {
			return check.DisplayName(t.cr, ti)
		}
	}
	return "unordered"
}

// listLengthMeasure shares the universe List measure between both Core modes.
func (t *translator) listLengthMeasure(c *parse.CallExpr, sym *check.Symbol, name string) (T, bool) {
	if name != "length" || len(c.Args) != 1 || !positionalArgs(c) ||
		sym != nil && (sym.Kind != check.SymFunction || sym.Decl != nil || sym.Scope == nil || sym.Scope.Kind != check.ScopeUniverse) {
		return nil, false
	}
	arg := c.Args[0].Value
	if at := t.typeOf(arg); at != nil && at.Kind == check.TkSequence {
		return ePrim("count", t.expr(arg)), true
	}
	return nil, false
}

// calleeSym resolves the function or type a call names.
func (t *translator) calleeSym(c *parse.CallExpr) (*check.Symbol, string) {
	if s := t.cr.Overload[c]; s != nil {
		if impl := t.contractImpl(s, c); impl != nil {
			return impl, s.Name
		}
		if !t.proof && s.Kind == check.SymFunction && s.Decl == nil {
			if r := t.libraryDecl(s, c); r != nil {
				return r, s.Name
			}
		}
		return s, s.Name
	}
	switch f := c.Func.(type) {
	case *parse.IdentExpr:
		if s := t.cr.Refs[f]; s != nil || t.proof || len(c.Args) == 0 {
			return s, f.Name.Name
		}
		// `items.min()` of a collection, as `min(items)`: the function of Query over it
		if r := t.libraryDecl(&check.Symbol{Name: f.Name.Name, Kind: check.SymFunction}, c); r != nil {
			return r, f.Name.Name
		}
		return nil, f.Name.Name
	case *parse.MemberExpr:
		if pkg, ok := f.Object.(*parse.IdentExpr); ok {
			// a package-qualified type (`Hardware.Uint32(x)`, finding
			// #826): its symbol, so the call is the conversion it is
			// (lower/call.go lowerCallQualifiedTypeConversion)
			if ps := t.cr.Refs[pkg]; ps != nil && ps.Kind == check.SymPackage && ps.Members != nil {
				if ms := ps.Members.Symbols[f.Member.Name]; len(ms) == 1 && ms[0] != nil && ms[0].Kind == check.SymType {
					return ms[0], pkg.Name.Name + "." + f.Member.Name
				}
			}
			if t.proof && t.qualifiedCollectionUpdate(c) {
				// `Collections.append(xs, e)`: the persistent update the bare
				// call is, by its own name (finding #2260)
				return nil, f.Member.Name
			}
			if ps := t.cr.Refs[pkg]; (t.proof && ps != nil && (ps.Kind == check.SymPackage || ps.Kind == check.SymGateway) || !t.proof && ps != nil && ps.Kind == check.SymGateway) && ps.Members != nil {
				if ms := ps.Members.Symbols[f.Member.Name]; len(ms) == 1 && ms[0] != nil && ms[0].Kind == check.SymFunction {
					// `G.f(x)` of a gateway or package with one f: that function,
					// so its contract and result type apply (R-00-VERIFY-5)
					return ms[0], pkg.Name.Name + "." + f.Member.Name
				} else if op := t.proofContractOp(ms, c); t.proof && op != nil {
					// `Shapes.sides(s)` where the package also holds a class's `sides`: the call of a
					// generic body is the contract's function, as the bare `sides(s)` is (R-06-COMPOSE-1)
					return op, pkg.Name.Name + "." + f.Member.Name
				}
			}
			if ps := t.cr.Refs[pkg]; !t.proof && ps != nil && ps.Kind == check.SymPackage && ps.Members != nil && len(c.Args) > 0 {
				// `Collections.count(xs)` of a Core package: the call of that function by its own name
				if ms := ps.Members.Symbols[f.Member.Name]; len(ms) > 0 && ms[0] != nil && ms[0].Kind == check.SymFunction && declFn(ms[0]) == nil {
					if r := t.libraryDecl(&check.Symbol{Name: f.Member.Name, Kind: check.SymFunction}, c); r != nil {
						return r, f.Member.Name
					}
					return nil, f.Member.Name
				}
			}
			if ps := t.cr.Refs[pkg]; !t.proof && ps != nil && ps.Kind == check.SymPackage && ps.Members != nil && len(c.Args) > 0 {
				// `Vehicles.name(v)` of a contract's function: the implementation of v's class
				for _, m := range ps.Members.Symbols[f.Member.Name] {
					if m != nil && m.Kind == check.SymFunction {
						if impl := t.contractImpl(m, c); impl != nil {
							return impl, f.Member.Name
						}
					}
				}
			}
			if gs := t.gatewayFnSym(pkg, f.Member.Name, len(c.Args)); gs != nil && !t.proof {
				return gs, f.Member.Name
			}
			return nil, pkg.Name.Name + "." + f.Member.Name
		}
	}
	return nil, ""
}

// gatewayFnSym: the function `name` of arity n of the gateway the identifier gw names (`G.f(x)`):
// a function of its declarations, bodied or `is external` (the resolver keeps no member symbol for
// it, `check.gatewayCallResult`).
func (t *translator) gatewayFnSym(gw *parse.IdentExpr, name string, n int) *check.Symbol {
	gs := t.cr.Refs[gw]
	if gs == nil || gs.Kind != check.SymGateway {
		return nil
	}
	gd, ok := gs.Decl.(*parse.GatewayDecl)
	if !ok {
		return nil
	}
	var found *check.Symbol
	count := 0
	for _, ef := range gd.Funcs {
		if ef != nil && ef.Name.Name == name && len(ef.Params) == n {
			if s := t.cr.Symbols[ef]; s != nil {
				found = s
				count++
			}
		}
	}
	for _, m := range gd.Decls {
		if fd, ok := m.(*parse.FunctionDecl); ok && fd.Name.Name == name && len(fd.Params) == n {
			if s := t.cr.Symbols[fd]; s != nil {
				found = s
				count++
			}
		}
	}
	if count != 1 {
		return nil
	}
	return found
}

// args orders a call's arguments by the callee's parameters.
func (t *translator) orderArgs(c *parse.CallExpr, params []parse.Parameter) ([]parse.Argument, bool) {
	if len(c.Args) != len(params) {
		t.unsupported(c, "a call with %d arguments for %d parameters", len(c.Args), len(params))
		return nil, false
	}
	out := make([]parse.Argument, len(params))
	filled := make([]bool, len(params))
	t.argPerm = make([]int, len(c.Args))
	for i, a := range c.Args {
		k := i
		if a.Name.Name != "" {
			k = -1
			for j, p := range params {
				if p.Name.Name == a.Name.Name {
					k = j
				}
			}
			if k < 0 || filled[k] {
				t.unsupported(c, "named argument %s", a.Name.Name)
				return nil, false
			}
		}
		out[k], filled[k] = a, true
		t.argPerm[i] = k
	}
	return out, true
}

// inSourceOrder: the arguments of a call are evaluated in the order they are written
// (R-11-ARGORDER-1), whatever the parameter order named arguments reach. When that differs from
// the parameter order and an argument is more than a name or a literal, the call goes through a
// generated function whose parameters are in the written order, so the core's left-to-right
// evaluation is the source order. perm gives the parameter index of each written argument,
// es the translated arguments in parameter order.
// sourcePerm: the parameter index of each argument in the order written. The checker puts a
// call's arguments in parameter order and records the written position of each in ArgSource
// (check/named_args.go); a call written in parameter order has none.
func (t *translator) sourcePerm(c *parse.CallExpr) []int {
	n := len(c.Args)
	perm := make([]int, n)
	for i := range perm {
		perm[i] = i
	}
	if len(c.ArgSource) == n {
		sort.SliceStable(perm, func(a, b int) bool { return c.ArgSource[perm[a]] < c.ArgSource[perm[b]] })
	}
	return perm
}

func (t *translator) reordered(c *parse.CallExpr, perm []int) bool {
	for j, k := range perm {
		if j != k {
			for _, a := range c.Args {
				if !simple(a.Value) {
					return true
				}
			}
			return false
		}
	}
	return false
}

func (t *translator) inSourceOrder(c *parse.CallExpr, fd *parse.FunctionDecl, perm []int, core string, es []T, args []parse.Argument) (T, bool) {
	identity := true
	for j, k := range perm {
		if j != k {
			identity = false
		}
	}
	if identity || t.proof {
		return nil, false
	}
	simpleArgs := true
	for _, a := range c.Args {
		if !simple(a.Value) {
			simpleArgs = false
		}
	}
	if simpleArgs {
		return nil, false
	}
	fty := t.crOf(fd).Symbols[fd].Type
	if t.genericRun(fd) || fty == nil || len(fty.Returns) != 1 || len(t.caps[fd]) > 0 {
		t.unsupported(c, "named arguments out of parameter order with an argument that may have an effect, for a generic, nested or several-result function (R-11-ARGORDER-1)")
		return bad, true
	}
	for _, a := range args {
		if a.Mutable {
			t.unsupported(c, "a `mutable` argument among reordered named arguments")
			return bad, true
		}
	}
	name := fmt.Sprintf("%s'order", core)
	for _, k := range perm {
		name += fmt.Sprintf("_%d", k)
	}
	srcEs := make([]T, len(perm))
	for j, k := range perm {
		srcEs[j] = es[k]
	}
	if !t.genDone[name] {
		t.genDone[name] = true
		params := make([]T, len(perm))
		callArgs := make([]T, len(perm))
		for j, k := range perm {
			pn := fmt.Sprintf("arg__%d", j+1)
			params[j] = param(pn, t.ty(fty.Params[k], c), false)
			callArgs[k] = eVar(pn)
		}
		t.gen = append(t.gen, fn(name, params, t.ty(fty.Returns[0], c), nil, nil, []T{sRet(eCall(core, callArgs))}))
	}
	return eCall(name, srcEs), true
}

func (t *translator) call(c *parse.CallExpr) T {
	probe := t.yieldProbe
	t.yieldProbe = nil
	if value := t.queryToListSource(c); value != nil {
		if source, entry := t.mapIterable(t.typeOf(value)); entry != nil {
			return eCall(t.mapEntriesFn(source, t.ty(entry, c), c), []T{eField(t.expr(value), "source")})
		}
		if source, ok := value.(*parse.CallExpr); ok && len(c.TypeArgs) == 0 &&
			t.cr.ForeignMethods[c] == nil && t.isYieldCall(source) {
			if rt := t.typeOf(c); rt != nil && rt.Kind == check.TkSequence && !t.holdsReleasable(rt) {
				return t.expr(source)
			}
		}
	}
	if lt := t.listFillType(c); lt != nil {
		fn := t.listFillFn(lt, c)
		return eCall(fn, []T{t.expr(c.Args[0].Value), t.exprAs(c.Args[1].Value, typeArg(lt, lt.Elem, 0))})
	}
	if v, ok := t.yieldTerminal(c); ok {
		return v
	}
	c = t.asFunctionCall(c)
	if len(c.TypeArgs) > 0 {
		t.unsupported(c, "explicit type arguments")
		return bad
	}
	if arg, ok := t.sayArg(c); ok {
		return t.expr(arg)
	}
	if src, b, ok := t.fromBinder(c); ok {
		// `source.from(b)` names the elements of source b in the Query arguments that follow
		if t.dslAlias == nil {
			t.dslAlias = map[string]bool{}
		}
		t.dslAlias[b] = true
		return t.expr(src)
	}
	if a, ok := c.Func.(*parse.AttrExpr); ok && a.Attr.Name == "try" && len(c.Args) == 1 {
		if cv := check.ExactConversionOf(t.cr, c.Args[0].Value); cv != nil && cv.Kind == check.ExactTry {
			return t.exactTry(c, cv) // `T'try(x to U)`, both modes (R-02-UNIT-10)
		}
	}
	if !t.proof {
		if v, ok := t.callValue(c); ok {
			return v
		}
		if v, ok := t.tryConversion(c); ok {
			return v
		}
		if v, ok := t.codePointOfNumber(c); ok {
			return v
		}
		if _, nm := t.calleeSym(c); nm == "Task.start" || nm == "Task.detach" {
			if v, _, ok := t.taskStep(c, nm); ok {
				return v
			}
		}
	}
	if !t.proof || check.HardwareRawOp(t.cr, c) == "decode" {
		if v, ok := t.layoutDecode(c); ok {
			return v
		}
	}
	if v, ok := t.rawBytesCall(c); ok {
		return v
	}
	if r, _, ok := t.resultIndex(c); ok {
		return r
	}
	if v, ok := t.enumFromCode(c); ok {
		return v
	}
	if v, ok := t.layoutEncode(c); ok {
		return v
	}
	if result, ok := t.realListQuery(c); ok {
		return result
	}
	sym, name := t.calleeSym(c)
	if v, ok := t.hardwareWordCall(c, sym, name); ok {
		return v
	}
	// A bare imported or local class formatter may shadow the universe name.
	// As in native lowering, a definite receiver mismatch falls back to the
	// universal formatter and must not call the unrelated overload.
	if !t.proof && name == "to_string" && sym != nil && sym.Type != nil && len(c.Args) == 1 && len(sym.Type.Params) == 1 {
		if _, bare := c.Func.(*parse.IdentExpr); bare {
			param, arg := sym.Type.Params[0], t.typeOf(c.Args[0].Value)
			if param != nil && param.Kind == check.TkClass && arg != nil &&
				(arg.Kind != check.TkClass || (param.ClassName != "" && arg.ClassName != "" && param.ClassName != arg.ClassName)) {
				sym = nil
			}
		}
	}
	if v, ok := t.discreteEnumTypeCount(c, sym, name); ok {
		return v
	}
	if !t.proof && sym != nil && t.libPkg[declFn(sym)] == "Discrete" {
		if v, ok := t.discreteEnumParse(c, sym.Name); ok {
			return v
		}
		if v, ok := t.discreteIntegerParse(c, sym.Name); ok {
			return v
		}
	}
	if t.parseCall(c, sym, name) {
		return bad
	}
	if v, ok := t.parseTypedCall(c, sym, name); ok {
		return v
	}
	// Keep the public Core steps when the Args gateway changes its native ABI.
	if !t.proof && isArgsMember(sym) {
		switch sym.Name {
		case "arg_count":
			return t.gatewayStep("Args.arg_count", nil, tyIntegral, nil)
		case "program_name":
			return t.gatewayStep("Args.program_name", nil, t.ty(t.typeOf(c), c), nil)
		case "arg", "os_args":
			if sym.Type != nil && len(sym.Type.Params) == 1 && len(c.Args) == 1 {
				parameter := sym.Type.Params[0]
				return t.gatewayStep("Args."+sym.Name, []T{t.ty(parameter, c)}, t.ty(t.typeOf(c), c),
					[]T{t.exprAs(c.Args[0].Value, parameter)})
			}
		}
	}
	if v, ok := t.hostIntrinsicCall(c, sym); ok {
		return v
	}
	if v, ok := t.externalCall(c, sym); ok {
		return v
	}
	owned := t.ownerCall
	t.ownerCall = false
	if rt := t.typeOf(c); rt != nil && t.releasable(rt) && !owned {
		t.unsupported(c, "a Releasable value outside a `with` initialiser or a `return`")
		return bad
	}
	if !t.proof && name == "contains" && sym != nil && t.libPkg[declFn(sym)] == "Query" {
		// Map membership tests keys, including keys whose value is NONE.
		if v, ok := t.collectionIntrinsic(c, "contains_key"); ok {
			return v
		}
	}
	if sym != nil && !t.isQueryCount(sym) && !t.libQueryCount(sym, c) {
		if fd := declFn(sym); fd != nil {
			if t.relFn[fd] != nil {
				t.unsupported(c, "a call of a `release` function in an expression")
				return bad
			}
			if len(c.Args) == 1 && isFunctionParam(t.cr, c.Args[0].Value, t.relSelf) {
				if v, ok := t.releaseAccessor(c, sym, fd); ok {
					return v
				}
				t.unsupported(c, "passing a release receiver to anything but a direct field accessor")
				return bad
			}
			if rec, ok := t.fieldCtor(c, fd); ok {
				return rec
			}
			if core, ok := t.callee(fd); ok && !t.setForList(fd, c) {
				args, ok := t.orderArgs(c, fd.Params)
				if !ok {
					return bad
				}
				perm := t.sourcePerm(c)
				if !t.argsMatch(fd, args) {
					if name == "to_string" && len(args) == 1 {
						if v, ok := t.formatValue(args[0].Value, c); ok {
							return v
						}
						return bad
					}
					t.unsupported(c, "a call that the checker resolved to another overload of %s", sym.Name)
					return bad
				}
				spec := t.dslCaptureSpec(fd, c, args)
				t.nextSpec = spec
				core = t.instanceOf(fd, sym, c, args, core)
				t.nextSpec = nil
				isub := t.instSubst
				var es []T
				for i, a := range args {
					if a.Mutable {
						t.unsupported(c, "a `mutable` argument inside an expression")
					}
					if spec != nil && i == spec.param {
						continue
					}
					t.instSubst = isub
					es = append(es, t.argExpr(fd, i, a.Value))
				}
				if spec != nil {
					es = append(t.dslCapArgs(spec), es...)
					perm = nil
				}
				if t.proof {
					vs := make([]parse.Expr, len(args))
					for i, a := range args {
						vs[i] = a.Value
					}
					t.argHoist(c, fd, vs, es)
				}
				if probe == nil || !probe.snapshot {
					if v, ok := t.inSourceOrder(c, fd, perm, core, es, args); ok {
						return v
					}
				}
				es = append(t.capArgs(fd), es...)
				if !t.proof && fd.Yields {
					return t.yieldCallTerm(core, es, fd, c, probe)
				}
				return eCall(core, es)
			}
		}
	}
	rt := t.typeOf(c)
	if !t.proof && t.hintCollCall == c && t.hintColl != nil && (rt == nil || (rt.Kind == check.TkSequence || rt.Kind == check.TkSet) && typeArg(rt, rt.Elem, 0) == nil) {
		rt = t.hintColl // a collection constructor the checker leaves to its context
	}
	if !t.proof && sym != nil && sym.Kind == check.SymType && len(c.Args) > 0 && (rt == nil || (rt.Kind == check.TkSequence || rt.Kind == check.TkSet) && typeArg(rt, rt.Elem, 0) == nil) &&
		(sym.Name == "List" || sym.Name == "Set") {
		// a collection constructor the checker leaves to its context, with elements of one known type
		var el *check.TypeInfo
		for _, a := range c.Args {
			at := t.typeOf(a.Value)
			if at == nil || at.Kind == check.TkBad || a.Name.Name != "" || (el != nil && el != at) {
				el = nil
				break
			}
			el = at
		}
		if el != nil {
			kind := check.TkSequence
			if sym.Name == "Set" {
				kind = check.TkSet
			}
			rt = &check.TypeInfo{Kind: kind, Elem: el}
		}
	}
	if t.hintCall == c && t.hintTy != nil && sym != nil && sym.Kind == check.SymType && rt != nil && (rt.Kind == check.TkGroup || rt.Kind == check.TkClass) &&
		(rt.InstanceOf == nil || len(rt.Params) == 0 || !t.plainGroup(rt)) {
		// `value_b: Box(Small) = Box(item = 7)`: the checker types the constructor by the generic
		// group; the binding names the instance
		rt = t.hintTy
	}
	if sym != nil && sym.Kind == check.SymTypeParam && !t.proof && t.subst != nil && sym.Type != nil && sym.Type.Kind == check.TkTypeParam {
		// `T(x)` through a type parameter of an instance: the conversion to its concrete argument
		if ct := check.SubstituteInstance(t.cr, sym.Type, t.subst); ct != nil && ct.Kind != check.TkTypeParam {
			rt = ct
			sym = &check.Symbol{Name: sym.Name, Kind: check.SymType, Type: ct}
		}
	}
	if sym != nil && sym.Kind == check.SymType && rt != nil {
		switch rt.Kind {
		case check.TkGroup:
			return t.groupCtor(c, rt)
		case check.TkChar:
			// `CodePoint(b)` of a value of a glyph enumeration: the code point of the member's
			// glyph (R-02-GLYPH-6)
			if v, ok := t.glyphCode(c, rt); ok {
				return v
			}
			fallthrough
		case check.TkEnum:
			// `Base("A")`: a one-glyph literal names the member with that glyph, a
			// compile-time constant (R-02-GLYPH-5)
			if !t.proof && len(c.Args) == 1 && c.Args[0].Name.Name == "" && !c.Args[0].Mutable {
				if sl, ok := c.Args[0].Value.(*parse.StringLiteral); ok && !sl.IsFmt && !sl.IsTriple && len(sl.Text) >= 2 && !rt.EnumSubset && len(rt.EnumGlyphs) == len(rt.EnumNames) {
					for k, g := range rt.EnumGlyphs {
						if g != "" && g == sl.Text[1:len(sl.Text)-1] {
							return eVal(valLit(t.nameOf(rt), k))
						}
					}
				}
			}
			// `Day(d)` of a value of that very enumeration, `CodePoint(c)` of a code point:
			// the value itself (an integer or another enumeration is no conversion, R-02-CONV-4)
			if !t.proof && len(c.Args) == 1 && c.Args[0].Name.Name == "" && !c.Args[0].Mutable {
				if at := t.typeOf(c.Args[0].Value); at != nil && at.Kind == rt.Kind && (at == rt || t.nameOf(at) == t.nameOf(rt)) {
					return t.expr(c.Args[0].Value)
				}
			}
		case check.TkBoolean:
			// `Boolean(b)` of a Boolean is that Boolean (R-02-CONV-3)
			if !t.proof && len(c.Args) == 1 && c.Args[0].Name.Name == "" && !c.Args[0].Mutable {
				if at := t.typeOf(c.Args[0].Value); at != nil && at.Kind == check.TkBoolean {
					return t.expr(c.Args[0].Value)
				}
				if at := t.typeOf(c.Args[0].Value); !t.proof && at != nil && isIntLike(at) {
					// `Boolean(n)` of an integer: 0 is FALSE, 1 is TRUE, anything else a RangeOverflow
					// (the binding of n to 0..1, R-02-CONV-3)
					if !t.genDone["i2b"] {
						t.genDone["i2b"] = true
						t.gen = append(t.gen, fn("i2b", []T{param("x", tyIntegral, false)}, tyBoolean, nil, nil, []T{
							sDecl("v", tyRange("", big.NewInt(0), big.NewInt(1)), eVar("x")),
							sRet(ePrim("eq", eVar("v"), eVal(valInt(big.NewInt(1)))))}))
					}
					return eCall("i2b", []T{t.expr(c.Args[0].Value)})
				}
			}
		case check.TkClass:
			// a constructor's own construction call (parse desugarConstructors)
			// of a class proof mode reads as a record (scalarClass, proofTy)
			if t.proof && c.Synthetic && scalarClass(rt) {
				return t.groupCtor(c, rt)
			}
			if !t.proof && len(c.Args) == 0 && (rt.ClassName == "List" || rt.ClassName == "Set") && len(rt.Params) == 1 {
				// the library's own `class List(T)` / `class Set(T)` constructed empty (inside
				// package Collections): the empty built-in value, typed by its element
				if id, ok := c.Func.(*parse.IdentExpr); ok && t.cr.Refs[id] != nil && t.cr.Refs[id].Kind == check.SymType {
					view := &check.TypeInfo{Kind: check.TkSequence, Elem: rt.Params[0]}
					if rt.ClassName == "Set" {
						view = &check.TypeInfo{Kind: check.TkSet, Elem: rt.Params[0]}
					}
					return eCall(t.emptyOf(rt.ClassName, t.ty(view, c), c), nil)
				}
			}
			if _, _, ok := t.classCtor(c); ok && !t.proof && t.classOf(rt) != nil {
				return t.classRecord(c, rt, "")
			}
		case check.TkRange, check.TkByte, check.TkIntegral, check.TkCountable:
			rlo, rhi, bounded := intTypeBounds(rt)
			if !t.proof && !bounded && len(c.Args) == 1 && c.Args[0].Name.Name == "" && !c.Args[0].Mutable &&
				isIntLike(t.typeOf(c.Args[0].Value)) {
				// `Count(n)` / `Integral(n)` (R-02-COUNT-1): an `Integral` is any integer; a
				// `Count` is one in 0..2^63-1, checked by a generated conversion
				if rt.Kind == check.TkIntegral {
					if hwUnsigned64(rt) {
						if n, ok := intLit(c.Args[0].Value); ok && n.IsUint64() {
							return eVal(valInt(n))
						}
						return t.hardwareUint64Conversion(rt, c)
					}
					return t.expr(c.Args[0].Value)
				}
				if rt.Kind == check.TkCountable {
					hi := new(big.Int).Sub(new(big.Int).Lsh(big.NewInt(1), 63), big.NewInt(1))
					if n, ok := intLit(c.Args[0].Value); ok && n.Sign() >= 0 && n.Cmp(hi) <= 0 {
						return eVal(valInt(n))
					}
					return eCall(t.countConvFn(hi), []T{t.expr(c.Args[0].Value)})
				}
			}
			if !bounded || (!t.proof && check.IsIntegralCourier(rt)) || (t.proof && rt.Kind != check.TkRange) {
				break
			}
			if t.proof {
				rlo, rhi = big.NewInt(rt.Low), big.NewInt(rt.High)
			}
			if !t.proof && len(c.Args) == 1 && c.Args[0].Name.Name == "" && !c.Args[0].Mutable && c.Args[0].KeyExpr == nil {
				if at := t.typeOf(c.Args[0].Value); at != nil && at.Kind == check.TkBoolean {
					// `Byte(flag)`: 1 for TRUE and 0 for FALSE, then the range check of the target
					return eCall(t.convFn(rt, c), []T{t.boolToInt(t.expr(c.Args[0].Value))})
				}
			}
			// `T(n)` of an in-range literal is that literal; a conversion that
			// could fail has no core form outside a binding yet.
			if len(c.Args) == 1 && c.Args[0].Name.Name == "" && !c.Args[0].Mutable {
				if n, ok := intLit(c.Args[0].Value); ok && n.Cmp(rlo) >= 0 && n.Cmp(rhi) <= 0 {
					return eVal(valInt(n))
				}
			}
			// any other integer-valued argument: the call of a generated
			// function `conv'T(x: Integral) return T is return x`, whose result
			// check is the conversion's range check (R-02-CONV-2), at the call,
			// after the argument is evaluated
			if len(c.Args) == 1 && c.Args[0].Name.Name == "" && !c.Args[0].Mutable && c.Args[0].KeyExpr == nil &&
				t.intOperand(c.Args[0].Value) && !t.proof {
				return eCall(t.convFn(rt, c), []T{t.expr(c.Args[0].Value)})
			}
			t.unsupported(c, "a conversion to %s of anything but an in-range literal (argument of type %s)", t.nameOf(rt), argLabel(t, c))
			return bad
		case check.TkReal, check.TkDecimal:
			if !t.proof {
				if v, ok := t.numConversion(c, rt); ok {
					return v
				}
				t.unsupported(c, "a conversion to %s of anything but a literal, a value of the same format or a widened decimal (argument of type %s)", t.nameOf(rt), argLabel(t, c))
				return bad
			}
		case check.TkCollection:
			return t.mapLiteral(c, rt)
		case check.TkSequence, check.TkSet:
			if t.hintCollCall == c && t.hintColl != nil && t.hintColl.Kind == rt.Kind {
				rt = t.hintColl
			}
			var es []T
			for _, a := range c.Args {
				if a.Name.Name != "" || a.KeyExpr != nil || a.Mutable {
					t.unsupported(c, "a keyed or named collection element")
					return bad
				}
				if t.proof {
					// an `@T` element is promoted (R-08-PROMOTE-1): the core
					// states every promotion (finding #910)
					es = append(es, t.exprAs(a.Value, typeArg(rt, rt.Elem, 0)))
					continue
				}
				if et := typeArg(rt, rt.Elem, 0); et != nil && t.optPromotion(et, a.Value) {
					// `List(1.25, NONE)` of `@Money`: an `@T` element is promoted (R-08-PROMOTE-1)
					es = append(es, promoted(t.operandIn(a.Value, et)))
					continue
				}
				es = append(es, t.exprAs(a.Value, typeArg(rt, rt.Elem, 0)))
			}
			// A List of literals is one literal value, typed by its context
			// (Lean's `check` types a compound literal only in check mode).
			if vs, ok := literalVals(es); ok && rt.Kind == check.TkSequence {
				return eVal(valList(vs))
			}
			acc := eVal(valList(nil))
			op := "append"
			if rt.Kind == check.TkSet {
				acc, op = eVal(valSet(nil)), "insert"
			}
			if et := typeArg(rt, rt.Elem, 0); !t.proof && len(es) > 0 &&
				(!isIntLike(et) || et.Kind == check.TkByte || et.Named || check.IsRangeValue(et)) {
				// the empty literal is typed `List(CodePoint)` where nothing fixes its
				// type (Check `infer`): a call of a generated function whose result type
				// fixes it
				acc = eCall(t.emptyFn(rt, c), nil)
			}
			for _, e := range es {
				acc = ePrim(op, acc, e)
			}
			return acc
		}
	}
	if name == "round" || name == "Math.round" {
		if cv, mode := exactRoundCall(t.cr, c); cv != nil {
			return t.exactRound(c, cv, mode) // `round(x to U, …)`, both modes (R-02-UNIT-10)
		}
	}
	if !t.proof && (name == "round" || name == "Math.round") && (sym == nil || t.fnName[declFn(sym)] == "") {
		if v, ok := t.roundCall(c); ok {
			return v
		}
	}
	if !t.proof && (name == "fixed" || name == "Format.fixed") && (sym == nil || t.fnName[declFn(sym)] == "") {
		if v, ok := t.fixedCall(c); ok {
			return v
		}
	}

	if !t.proof && (name == "val" || name == "try_val" || name == "Discrete.val" || name == "Discrete.try_val") && len(c.Args) == 2 && (sym == nil || t.fnName[declFn(sym)] == "") {
		if v, ok := t.discreteVal(c, strings.TrimPrefix(name, "Discrete.")); ok {
			return v
		}
	}
	if !t.proof && (name == "succ" || name == "pred" || name == "ordinal" || name == "Discrete.succ" || name == "Discrete.pred" || name == "Discrete.ordinal") && len(c.Args) == 1 && c.Args[0].Name.Name == "" && !c.Args[0].Mutable && (sym == nil || t.fnName[declFn(sym)] == "") {
		if v, ok := t.discreteStep(c, strings.TrimPrefix(name, "Discrete.")); ok {
			return v
		}
	}
	if !t.proof && (name == "code" || name == "Discrete.code") && len(c.Args) == 1 && c.Args[0].Name.Name == "" && (sym == nil || t.fnName[declFn(sym)] == "") {
		if v, ok := t.discreteCode(c); ok {
			return v
		}
	}
	if (name == "to_string" || (!t.proof && (name == "Format.to_string" || t.discreteImage(c, name)))) && len(c.Args) == 1 && c.Args[0].Name.Name == "" && (sym == nil || t.fnName[declFn(sym)] == "") {
		if v, ok := t.formatValue(c.Args[0].Value, c); ok {
			return v
		}
		return bad
	}
	if !t.proof && (sym == nil || t.fnName[declFn(sym)] == "" || t.setForList(declFn(sym), c)) {
		if v, ok := t.collectionIntrinsic(c, name); ok {
			return v
		}
		if v, ok := t.libraryOp(c, name); ok {
			return v
		}
	}
	if v, ok := t.listLengthMeasure(c, sym, name); ok {
		return v
	}
	if name == "count" && len(c.Args) == 1 && !t.proof {
		arg := c.Args[0].Value
		rt := t.typeOf(arg)
		if check.IsRangeValue(rt) && rangeValueElemOK(rt.Elem) {
			return t.rangeCount(arg, rt)
		}
		if rt != nil && rt.Kind == check.TkRef && check.IsRangeValue(rt.Elem) &&
			(sym == nil || sym.Kind == check.SymFunction && sym.Decl == nil) && positionalArgs(c) {
			if static := t.staticConstPath(arg); static != nil && static.Present != nil {
				v := static.Present
				if v.IsRange && check.IsRangeValue(v.Type) && rangeValueElemOK(v.Type.Elem) {
					bound := func(n int64) T {
						if check.IsWord(v.Type.Elem) {
							return eVal(valInt(new(big.Int).SetUint64(uint64(n))))
						}
						return eVal(valInt(big.NewInt(n)))
					}
					rangeValue := t.rangeRecord(v.Type, bound(v.RangeLo), bound(v.RangeHi))
					return eCall(t.rangeCountFn(v.Type), []T{rangeValue})
				}
			}
			t.unsupported(c, "count of an optional range without a statically present range value")
			return bad
		}
	}
	simple := map[string]string{
		"count": "count", "first": "first", "last": "last", "contains": "contains",
		"Math.quotient": "quot", "Math.remainder": "rem", "quotient": "quot", "remainder": "rem",
	}
	if op, ok := simple[name]; ok && (sym == nil || t.fnName[declFn(sym)] == "" || t.isQueryCount(sym) || t.libQueryCount(sym, c) || t.setForList(declFn(sym), c)) &&
		!(t.proof && name == "count" && len(c.Args) == 1 && !t.coreCountable(c.Args[0].Value)) {
		if (name == "first" || name == "last") && len(c.Args) == 1 {
			// §17 declares first/last on List only (R-17-LIST-2, R-17-QUERY-3;
			// finding #478): the core's `first`/`last` take a list.
			if at := t.typeOf(c.Args[0].Value); at == nil || at.Kind != check.TkSequence {
				if !t.proof && c.Args[0].Name.Name == "" && !c.Args[0].Mutable && at != nil {
					// a Set or a Map read as the List of its elements (entries) in ascending order
					// (R-07-COLL-4); the element of a Map is the checker's KeyValue group
					switch {
					case at.Kind == check.TkSet && t.keyOrdered(typeArg(at, at.Elem, 0)):
						return ePrim(name, eCall(t.setListFn(at, c), []T{t.expr(c.Args[0].Value)}))
					case at.Kind == check.TkCollection && t.keyOrdered(typeArg(at, at.Key, 0)):
						if rt := t.typeOf(c); rt != nil {
							return ePrim(name, eCall(t.mapEntriesFn(at, t.ty(rt, c), c), []T{t.expr(c.Args[0].Value)}))
						}
					}
				}
				t.unsupported(c, "%s of anything but a List (§17 declares it on List only)", name)
				return bad
			}
		}
		if name == "contains" && len(c.Args) >= 1 {
			// the core's `contains` is set membership; List.contains
			// (R-17-LIST-8) is a scan the core has no primitive for
			if at := t.typeOf(c.Args[0].Value); at != nil && at.Kind == check.TkSequence {
				t.unsupported(c, "contains on a List")
				return bad
			}
		}
		if name == "count" && len(c.Args) == 1 && !t.proof && c.Args[0].Name.Name == "" && !c.Args[0].Mutable {
			if at := t.typeOf(c.Args[0].Value); at != nil && at.Kind == check.TkSequence && t.releasable(typeArg(at, at.Elem, 0)) {
				// the length of a collection of handles: read in place by a function that borrows it
				// (a handle is borrowed only as an argument, R-15-WITH)
				fname := t.helperName("count_of", at)
				if !t.genDone[fname] {
					t.genDone[fname] = true
					lty := t.ty(at, c)
					t.gen = append(t.gen, fn(fname, []T{param("s", lty, false)}, tyIntegral, nil, nil, []T{sRet(ePrim("count", eVar("s")))}))
				}
				return eCall(fname, []T{t.expr(c.Args[0].Value)})
			}
		}
		var es []T
		for _, a := range c.Args {
			if a.Name.Name != "" || a.Mutable {
				t.unsupported(c, "a named or `mutable` argument to %s", name)
				return bad
			}
			es = append(es, t.expr(a.Value))
		}
		if op == "quot" || op == "rem" {
			if rt := t.typeOf(c); t.proof && boundedIntType(rt) {
				// §17.4: quotient(a: T: Discrete, b: T) return T. An
				// argument T does not type already (a literal, an integer
				// intermediate) is bound to T, and the result is a T: each a
				// binding (FX14).
				ty := t.ty(rt, c)
				lo, hi, bounded := intTypeBounds(rt)
				if m, ok := ty.(map[string]T); ok {
					if r, ok := m["range"].(map[string]T); ok {
						if ex, ok := r["except"].([]T); ok && len(ex) > 0 {
							bounded = false // a range with holes: no static membership
						}
					}
				}
				for i, a := range c.Args {
					if isLiteralArgExprCore(a.Value) {
						// a literal in T is a T as it stands (kept a constant,
						// so the divisor's facts hold); one outside T is the
						// failing binding
						if v, ok := litIntTerm(es[i]); ok && bounded && v.Cmp(lo) >= 0 && v.Cmp(hi) <= 0 {
							continue
						}
						es[i] = eConv(ty, es[i], 0)
					} else if check.IsIntegerIntermediate(t.cr, a.Value) {
						es[i] = eConv(ty, es[i], 0)
					}
				}
				if bounded && staticDivisionInT(op, es[1], lo, hi) {
					// by a positive literal c the result lies in T by T's
					// bounds alone (the dividend is a T): no obligation, and
					// the prim stays bare so its quotient facts hold
					return ePrim(op, es...)
				}
				return eConv(ty, ePrim(op, es...), 0)
			}
		}
		return ePrim(op, es...)
	}
	// the persistent collection updates (§17.1): a new collection, the argument unchanged
	if sym == nil || t.fnName[declFn(sym)] == "" {
		if op, ok := t.collectionUpdate(c, name); ok {
			var es []T
			for i, a := range c.Args {
				if a.Name.Name != "" || a.Mutable {
					t.unsupported(c, "a named or `mutable` argument to %s", name)
					return bad
				}
				if ct := t.typeOf(c.Args[0].Value); i == len(c.Args)-1 && i > 0 && ct != nil {
					et := typeArg(ct, ct.Elem, 0)
					if ct.Kind == check.TkCollection {
						et = typeArg(ct, ct.Value, 1)
					}
					if t.proof {
						// The element (a Map's value) is bound to its type.
						es = append(es, t.exprAs(a.Value, et))
						continue
					}
					if op == "append" {
						if v := t.promoteOptionalScalar(et, a.Value); v != nil {
							es = append(es, v)
							continue
						}
					}
				}
				if t.proof && name == "put" && i == 1 {
					mt := t.typeOf(c.Args[0].Value)
					es = append(es, t.mapKey(a.Value, typeArg(mt, mt.Key, 0)))
				} else {
					es = append(es, t.expr(a.Value))
				}
			}
			if op == "append" && len(es) == 2 && t.textAndCodePoint(t.typeOf(c.Args[0].Value), t.typeOf(c.Args[1].Value)) {
				return ePrim("concat", es[0], t.cpText(es[1]))
			}
			return ePrim(op, es...)
		}
	}
	if v, ok := t.bitsCall(c, sym, name); ok {
		return v
	}
	if v, ok := t.slotCall(c, sym); ok {
		return v
	}
	if v, ok := t.wordCall(c, sym); ok {
		return v
	}
	if v, _, ok := t.taskStep(c, name); ok {
		return v
	}
	t.unsupported(c, "a call of %s (library, gateway or function value)", name)
	return bad
}

// coreCountable: e is a value the core's `count` takes (a list, a string
// among them, a set or a map); `count(q)` of anything else (a class's own `count`, e.g.
// PriorityQueue's, R-17-PQ-2) is a call of that function (finding #897).
func (t *translator) coreCountable(e parse.Expr) bool {
	at := t.typeOf(e)
	if at == nil {
		return true
	}
	switch at.Kind {
	case check.TkSequence, check.TkSet, check.TkCollection:
		return true
	}
	return false
}

// qualifiedCollectionUpdate: c is `Pkg.f(xs, ...)` of a Core package's
// function f with no declaration of its own (a compiler-provided
// operation) that is a persistent collection update (collectionUpdate),
// e.g. `Collections.append(held, elem)`: the same operation as the bare
// call `append(held, elem)`. The qualified form is how a class that
// declares its own `append` names Core's (R-11-SHADOW-1, finding #2260).
func (t *translator) qualifiedCollectionUpdate(c *parse.CallExpr) bool {
	f, ok := c.Func.(*parse.MemberExpr)
	if !ok {
		return false
	}
	pkg, ok := f.Object.(*parse.IdentExpr)
	if !ok {
		return false
	}
	ps := t.cr.Refs[pkg]
	if ps == nil || ps.Kind != check.SymPackage || ps.Members == nil {
		return false
	}
	ms := ps.Members.Symbols[f.Member.Name]
	if len(ms) == 0 || ms[0] == nil || ms[0].Kind != check.SymFunction || declFn(ms[0]) != nil {
		return false
	}
	_, ok = t.collectionUpdate(c, f.Member.Name)
	return ok
}

// collectionUpdate recognises `append(xs, v)` on a List, `add(s, v)` on a Set
// and `put(m, k, v)` on a Map: the core primitives `append` and `insert`.
func (t *translator) collectionUpdate(c *parse.CallExpr, name string) (string, bool) {
	if len(c.Args) == 0 {
		return "", false
	}
	at := t.typeOf(c.Args[0].Value)
	if at == nil {
		return "", false
	}
	switch {
	case name == "append" && len(c.Args) == 2 && at.Kind == check.TkSequence:
		return "append", true
	case name == "add" && len(c.Args) == 2 && at.Kind == check.TkSet:
		return "insert", true
	case name == "put" && len(c.Args) == 3 && at.Kind == check.TkCollection:
		return "insert", true
	}
	return "", false
}

// mapLiteral translates `Map()` and `Map(k1 = v1, …)` with distinct literal keys
// as insertions into the empty map, in order. Computed keys that may repeat
// raise DuplicateKey (R-07-LIT-13), which the core's `insert` does not, so a
// literal whose keys are not distinct literals is not translated.
func (t *translator) mapLiteral(c *parse.CallExpr, mt *check.TypeInfo) T {
	t.ty(mt, c) // the key type needs a core order
	kt := typeArg(mt, mt.Key, 0)
	acc := eVal(valMap(nil))
	if !t.proof && len(c.Args) > 0 {
		// typed by the map's own type, as a Map literal in a context that fixes none (a group
		// field, an argument) is not typed by its entries (Check `infer`)
		acc = eCall(t.emptyOf("Map", t.ty(mt, c), c), nil)
	}
	seen := map[string]bool{}
	type entry struct{ key, val T }
	var entries []entry
	checked := false // a key that may repeat: the literal is built by `mapLit'` (DuplicateKey)
	for _, a := range c.Args {
		if a.Mutable || a.From {
			t.unsupported(c, "a `mutable` or template argument of a Map literal")
			return bad
		}
		var key T
		switch {
		case a.KeyExpr != nil:
			key = t.expr(a.KeyExpr)
		case a.KeyText && kt != nil && check.IsText(kt):
			key = t.textLit(a.Name.Name)
		case a.KeyText && isIntLike(kt):
			n, ok := parseInt(a.Name.Name)
			if !ok {
				t.unsupported(c, "a Map literal key %s", a.Name.Name)
				return bad
			}
			key = eVal(valInt(n))
		case a.KeyText && !t.proof && kt != nil && kindOf(kt) != nkNone && keyLitOK(t, a.Name.Name, kt, &key):
		case a.KeyText && !t.proof && kt != nil && kt.Kind == check.TkEnum && !kt.EnumSubset && enumKey(t, a.Name.Name, kt, &key):
		default:
			t.unsupported(c, "a Map literal argument that is not a `key = value` pair")
			return bad
		}
		kv, ok := literalVals([]T{key})
		if !ok {
			if t.proof {
				t.unsupported(c, "a Map literal with a computed key (DuplicateKey, R-07-LIT-13)")
				return bad
			}
			checked = true
		} else {
			enc, err := Encode(kv[0])
			if err != nil || seen[string(enc)] {
				if t.proof {
					t.unsupported(c, "a Map literal with a repeated key (DuplicateKey, R-07-LIT-13)")
					return bad
				}
				checked = true
			}
			seen[string(enc)] = true
		}
		vt := typeArg(mt, mt.Value, 1)
		var val T
		switch {
		case t.proof:
			val = t.expr(a.Value)
		case t.optPromotion(vt, a.Value):
			// `Map(1 = 1.25, 2 = NONE)` of `@Money` values: an `@T` value is promoted (R-08-PROMOTE-1)
			val = promoted(t.operandIn(a.Value, vt))
		default:
			val = t.exprAs(a.Value, vt)
		}
		entries = append(entries, entry{key, val})
	}
	if checked {
		return t.mapLitChecked(c, mt, len(entries), func(i int) (T, T) { return entries[i].key, entries[i].val })
	}
	for _, e := range entries {
		acc = ePrim("insert", acc, e.key, e.val)
	}
	return acc
}

// mapLitChecked is a Map literal whose keys may repeat: a call of the generated function
// `mapLit'<n>'<Map>` that inserts the entries in order and raises DuplicateKey on a key already
// present (R-07-LIT-13, finding #2038). The keys and values are its arguments, evaluated first.
func (t *translator) mapLitChecked(c *parse.CallExpr, mt *check.TypeInfo, n int, entry func(i int) (T, T)) T {
	mty := t.ty(mt, c)
	enc, _ := Encode(mty)
	h := fnv.New32a()
	h.Write(enc)
	name := fmt.Sprintf("mapLit'%d'%08x", n, h.Sum32())
	kty := t.ty(typeArg(mt, mt.Key, 0), c)
	vty := t.ty(typeArg(mt, mt.Value, 1), c)
	var params, args []T
	body := []T{sDecl("m", mty, eCall(t.emptyOf("Map", mty, c), nil))}
	for i := 0; i < n; i++ {
		k, v := entry(i)
		kn, vn := fmt.Sprintf("k%d", i), fmt.Sprintf("v%d", i)
		params = append(params, param(kn, kty, false), param(vn, vty, false))
		args = append(args, k, v)
		body = append(body,
			sCond(ePrim("contains", eVar("m"), eVar(kn)), []T{sRaise("duplicateKey")}, nil),
			sAssign("m", ePrim("insert", eVar("m"), eVar(kn), eVar(vn))))
	}
	body = append(body, sRet(eVar("m")))
	if !t.genDone[name] {
		t.genDone[name] = true
		t.gen = append(t.gen, fn(name, params, mty, nil, nil, body))
	}
	return eCall(name, args)
}

// literalVals unwraps expressions that are all `val` terms.
func literalVals(es []T) ([]T, bool) {
	vs := make([]T, len(es))
	for i, e := range es {
		m, ok := e.(map[string]T)
		if !ok {
			return nil, false
		}
		v, ok := m["val"].(map[string]T)
		if !ok {
			return nil, false
		}
		vs[i] = v["v"]
	}
	return vs, true
}

func declFn(s *check.Symbol) *parse.FunctionDecl {
	// a parameter or a type parameter records its enclosing function as
	// its Decl: calling it (`field(x)`, `N(x)`) is not a call of that
	// function (finding #830)
	if s.Kind == check.SymParameter || s.Kind == check.SymTypeParam {
		return nil
	}
	fd, _ := s.Decl.(*parse.FunctionDecl)
	return fd
}

// groupCtor translates `G(a, b)`, `G(x = a, y = b)` and the template form
// `G(tmpl, y = b)` (R-04-TEMPLATE-1: every field not named is copied from
// tmpl). The template form is recognised as the lowerer does: a first
// positional argument whose type is the group itself.
func (t *translator) groupCtor(c *parse.CallExpr, gt *check.TypeInfo) T {
	if !t.proof && t.subst != nil {
		gt = t.substGroupArgs(gt, t.subst, 0)
	}
	if gt.Kind == check.TkGroup && !t.plainGroup(gt) {
		t.unsupported(c, "a constructor of a generic group")
		return bad
	}
	args := c.Args
	var tmpl string
	var tmplT T // the template's term: a renamed or narrowed variable reads as its binder
	if len(args) > 0 && args[0].Name.Name == "" && !args[0].Mutable && args[0].KeyExpr == nil {
		if tt := t.typeOf(args[0].Value); tt != nil && tt.Kind == gt.Kind &&
			check.DisplayName(t.cr, tt) == check.DisplayName(t.cr, gt) {
			// The core has no `let`: a template read once per copied field
			// must be a variable, so reading it again changes nothing.
			id, ok := args[0].Value.(*parse.IdentExpr)
			if sym := t.cr.Refs[id]; !ok || sym == nil || (sym.Kind != check.SymVariable && sym.Kind != check.SymParameter) {
				t.unsupported(c, "a constructor template that is not a variable")
				return bad
			}
			tmpl, tmplT, args = local(id.Name.Name), t.ident(id), args[1:]
		}
	}
	vals := map[string]parse.Expr{}
	for i, a := range args {
		switch {
		case a.Mutable || a.KeyExpr != nil:
			t.unsupported(c, "a `mutable` or keyed constructor argument")
			return bad
		case a.Name.Name != "":
			vals[a.Name.Name] = a.Value
		case tmpl != "":
			t.unsupported(c, "a positional argument after a constructor template")
			return bad
		case i < len(gt.Fields):
			vals[gt.Fields[i].Name] = a.Value
		}
	}
	fs := t.layout(gt)
	names := make([]string, len(fs))
	es := make([]T, len(fs))
	for i, f := range fs {
		names[i] = f.Name
		v, ok := vals[f.Name]
		ft := t.instanceGroupField(gt, f.Type)
		switch {
		case ok && !t.proof && check.IsSinkBudget(ft):
			es[i] = t.sinkBudget(v)
		case ok && t.optPromotion(ft, v):
			// a `T` value for an `@T` field is promoted (R-08-PROMOTE-1), as an
			// argument for an `@T` parameter is (argExpr)
			es[i] = promoted(t.operandIn(v, ft))
		case ok:
			es[i] = t.exprAs(v, ft)
		case tmpl != "":
			es[i] = eField(tmplT, f.Name)
		case !t.proof && gt == check.UniverseSinkRecord("SinkResult") && f.Name == "annotations":
			es[i] = eVal(valMap(nil))
		case !t.proof && gt == check.UniverseSinkRecord("SinkResult") && f.Name == "exit_code":
			es[i] = eVal(valNone)
		case !t.proof && gt == check.UniverseSinkRecord("SinkOptions") && f.Name == "priority":
			es[i] = eVal(valInt(big.NewInt(0)))
		case !t.proof && gt == check.UniverseSinkRecord("SinkOptions") && check.IsSinkBudget(ft):
			// R-15-SINK-15: the default registration budget is five seconds.
			es[i] = eVal(valInt(big.NewInt(5_000_000)))
		default:
			if d := t.fieldDefault(gt, f.Name); d != nil {
				// the declared default `name: T = value` (R-04-DEF-1), a constant expression of
				// the group's own unit
				cr := t.gdeclCR[t.groupDecl(gt)]
				t.withCR(cr, func() { es[i] = t.exprAs(d, ft) })
				break
			}
			t.unsupported(c, "field %s left to its default", f.Name)
			return bad
		}
	}
	name := t.nameOf(gt)
	if gt.Kind == check.TkClass {
		name = t.classRecordName(gt)
	}
	return eRecord(name, names, es)
}

// sinkBudget reads the checked Duration through the owner's accessor. The
// SinkOptions record carries the same microsecond count as the native runtime.
func (t *translator) sinkBudget(value parse.Expr) T {
	duration := t.typeOf(value)
	for fd, pkg := range t.libPkg {
		if pkg != "Time" || fd.Name.Name != "total_microseconds" {
			continue
		}
		sym := t.crOf(fd).Symbols[fd]
		if sym == nil || sym.Type == nil || len(sym.Type.Params) != 1 || sym.Type.Params[0] != duration {
			continue
		}
		if name, ok := t.callee(fd); ok {
			return eCall(name, []T{t.expr(value)})
		}
	}
	t.unsupported(value, "a sink budget without Time.total_microseconds")
	return bad
}

// ---- statements -----------------------------------------------------------

// forwardListWrite carries an integer element into the following statement.
// The update still checks its index before control reaches that read.
func (t *translator) forwardListWrite(first parse.Stmt, steps []T, second parse.Stmt) ([]T, bool) {
	write, ok := first.(*parse.NameBindStmt)
	if !ok || len(steps) != 1 {
		return nil, false
	}
	next, ok := second.(*parse.NameBindStmt)
	if !ok {
		return nil, false
	}
	op, ok := next.RHS.(*parse.BinaryExpr)
	if !ok {
		return nil, false
	}
	target, ok := write.LHS.(*parse.IndexExpr)
	if !ok {
		return nil, false
	}
	read, ok := op.Left.(*parse.IndexExpr)
	if !ok {
		return nil, false
	}
	dst, dstOK := target.Array.(*parse.IdentExpr)
	src, srcOK := read.Array.(*parse.IdentExpr)
	targetIndex, targetIndexOK := target.Index.(*parse.IntLiteral)
	readIndex, readIndexOK := read.Index.(*parse.IntLiteral)
	if !dstOK || !srcOK || !targetIndexOK || !readIndexOK || targetIndex.Text != readIndex.Text {
		return nil, false
	}
	sym := t.cr.Refs[dst]
	if sym == nil || sym != t.cr.Refs[src] || sym.Type == nil ||
		sym.Type.Kind != check.TkSequence || check.IsBounded(sym.Type) {
		return nil, false
	}
	elem := t.typeOf(read)
	if !isIntLike(elem) {
		return nil, false
	}

	// Moving the value into a binding before the update is safe for
	// numeric expressions that cannot change the collection.
	arithmetic := true
	parse.Walk(write.RHS, func(n parse.Node) {
		switch n.(type) {
		case *parse.IdentExpr, *parse.IntLiteral, *parse.BinaryExpr, *parse.UnaryExpr:
		default:
			arithmetic = false
		}
	})
	stmt, _ := steps[0].(map[string]T)
	assign, _ := stmt["assign"].(map[string]T)
	value, _ := assign["e"].(map[string]T)
	prim, _ := value["prim"].(map[string]T)
	args, _ := prim["args"].([]T)
	if !arithmetic || prim["op"] != "update" || len(args) != 3 {
		return nil, false
	}

	t.fresh++
	saved := fmt.Sprintf("listWrite'%d", t.fresh)
	decl := sDecl(saved, t.ty(elem, write), args[2])
	decl.(map[string]T)["decl"].(map[string]T)["@at"] = t.at(write)
	args[2] = eVar(saved)
	if t.hoisted == nil {
		t.hoisted = map[parse.Expr]string{}
	}
	t.hoisted[read] = saved
	out := t.stmt(second)
	delete(t.hoisted, read)
	return append([]T{decl, steps[0]}, out...), true
}

func (t *translator) block(ss []parse.Stmt) []T {
	var out []T
	for i := 0; i < len(ss); i++ {
		s := ss[i]
		if name, rest, ok := t.earlyExit(s, ss[i+1:]); ok {
			// `if not x? <exit> end if; rest` is the core case on x
			// (R-08-CHECK-4): the `none` arm is the exit, the `some` arm the
			// rest of the block, x narrowed
			b := t.binder(name)
			exit := t.body(s.(*parse.IfStmt).Then)
			tail := t.narrowed(name, b, func() []T { return t.block(rest) })
			return append(out, sCase(t.guardScrut(name), []T{patNone, patSome(b)}, [][]T{exit, tail}))
		}
		if ops, ok := t.earlyExitOr(s, ss[i+1:]); ok && !t.proof {
			// `if not a? or not b? or C <abrupt>; rest`: the operands in turn, each `not x?` a case
			// on x whose `some` arm goes on with x narrowed, the body at every way out
			is := s.(*parse.IfStmt)
			var chain func(k int) []T
			chain = func(k int) []T {
				if k == len(ops) {
					return t.block(ss[i+1:])
				}
				if name, ok := t.guarded(ops[k], true); ok {
					b := t.binder(name)
					some := t.narrowed(name, b, func() []T { return chain(k + 1) })
					return []T{sCase(t.guardScrut(name), []T{patNone, patSome(b)}, [][]T{t.body(is.Then), some})}
				}
				return []T{sCond(t.expr(ops[k]), t.body(is.Then), chain(k+1))}
			}
			return append(out, chain(0)...)
		}
		if name, r, ok := t.earlyExitAnd(s, ss[i+1:]); ok && !t.proof {
			// `if not (x? and R) <return/panic>; rest`: the case on x, whose `some` arm tests R
			// with x narrowed, the rest following when R holds
			is := s.(*parse.IfStmt)
			b := t.binder(name)
			exit := t.body(is.Then)
			some := t.narrowed(name, b, func() []T {
				return []T{sCond(ePrim("not", t.expr(r)), t.body(is.Then), t.block(ss[i+1:]))}
			})
			return append(out, sCase(t.guardScrut(name), []T{patNone, patSome(b)}, [][]T{exit, some}))
		}
		if ex, ok := s.(*parse.ExitWhenStmt); ok && !t.rawAddressProof() && ex.Label.Name == "" && ex.Cond != nil {
			// `exit when not x?; rest`: the rest runs with x present (R-08-CHECK-4), as after an
			// early `return`: the core case on x, the `none` arm the exit. The proof reads the
			// same case, so x's present value is in its type's range (finding #2259)
			if name, ok := t.guarded(ex.Cond, true); ok {
				rest := ss[i+1:]
				if until, ok := guardTail(name, rest); ok {
					b := t.binder(name)
					some := t.narrowed(name, b, func() []T { return t.block(rest[:until]) })
					some = append(some, t.block(rest[until:])...)
					return append(out, sCase(t.guardScrut(name), []T{patNone, patSome(b)}, [][]T{{sExit}, some}))
				}
			}
		}
		if t.proof {
			if split, ok := t.splitEarlyReturn(s, ss[i+1:]); ok {
				return append(out, split...)
			}
		}
		if !t.proof && t.retTy == nil && i < len(ss)-1 {
			if cond, thenBlock, ok := procedureReturnGuard(s); ok {
				guard := &parse.IfStmt{
					Span: parse.NodeSpan(s), Cond: cond, Then: thenBlock, Else: &parse.Block{Stmts: ss[i+1:]},
				}
				return append(out, t.stmt0(guard)...)
			}
		}
		steps := t.stmt(s)
		if t.proof && i+1 < len(ss) {
			if forwarded, ok := t.forwardListWrite(s, steps, ss[i+1]); ok {
				out = append(out, forwarded...)
				i++
				continue
			}
		}
		out = append(out, steps...)
		if !t.proof && alwaysEnds(s) {
			// what follows can never run, and Lean's `Check` rejects it
			// (an unreachable statement)
			break
		}
	}
	return out
}

// procedureReturnGuard folds a chain of single-branch guards whose innermost
// body ends in a bare return. On that path the procedure ends. On every
// other path it continues after the outer guard.
func procedureReturnGuard(stmt parse.Stmt) (parse.Expr, *parse.Block, bool) {
	var cond parse.Expr
	for {
		x, ok := stmt.(*parse.IfStmt)
		if !ok || x.Else != nil || len(x.Elsifs) != 0 || x.Then == nil || len(x.Then.Stmts) == 0 {
			return nil, nil, false
		}
		if cond == nil {
			cond = x.Cond
		} else {
			cond = &parse.BinaryExpr{Op: scan.KW_AND, Left: cond, Right: x.Cond}
		}
		body := x.Then.Stmts
		if ret, ok := body[len(body)-1].(*parse.ReturnStmt); ok && len(ret.Values) == 0 {
			thenBlock := &parse.Block{Stmts: body[:len(body)-1]}
			return cond, thenBlock, !bareReturnIn(thenBlock)
		}
		if len(body) != 1 {
			return nil, nil, false
		}
		stmt = body[0]
	}
}

// splitBudget: the statements the proof-mode path splits (splitEarlyReturn) may add to a function.
const splitBudget = 120

// splitEarlyReturn (proof mode, finding #1357): `if A and B <body ending in return> end if; rest`
// is `if A then (if B then body else rest) else rest`, and `if A or B ...` is `if A then body
// else (if B then body else rest)`: the same program (`and`/`or` short-circuit, docs/spec/01_lexical.md), with
// the rest of the block once per way the condition can be false. The analysis joins the states
// after an `if`, which drops what only one way of the condition's falsity gives (`latch ==
// Locked or later < deadline` from `not (latch == Unlocked and later >= deadline)`); the split
// keeps each way as its own path. The split is bounded: at most three copies of the rest and of
// the body, and splitBudget statements added to a function.
func (t *translator) splitEarlyReturn(s parse.Stmt, rest []parse.Stmt) ([]T, bool) {
	x, ok := s.(*parse.IfStmt)
	if !ok || len(x.Elsifs) > 0 || x.Else != nil || x.Then == nil || len(x.Then.Stmts) == 0 || len(rest) == 0 {
		return nil, false
	}
	be, ok := x.Cond.(*parse.BinaryExpr)
	if !ok || (be.Op != scan.KW_AND && be.Op != scan.KW_OR) {
		return nil, false
	}
	switch x.Then.Stmts[len(x.Then.Stmts)-1].(type) {
	case *parse.ReturnStmt, *parse.PanicStmt:
	default:
		return nil, false
	}
	plain := true
	parse.Walk(x.Cond, func(n parse.Node) {
		if _, ok := n.(*parse.ExistenceExpr); ok {
			plain = false
		}
	})
	if !plain {
		return nil, false
	}
	var count func(c parse.Expr) (int, int)
	count = func(c parse.Expr) (int, int) {
		b, ok := c.(*parse.BinaryExpr)
		if !ok || (b.Op != scan.KW_AND && b.Op != scan.KW_OR) {
			return 1, 1
		}
		tl, rl := count(b.Left)
		tr, rr := count(b.Right)
		if b.Op == scan.KW_AND {
			return tl * tr, tl*rr + rl
		}
		return tl + rl*tr, rl * rr
	}
	nThen, nRest := count(x.Cond)
	if nThen > 3 || nRest > 3 {
		return nil, false
	}
	size := func(ns ...parse.Node) int {
		n := 0
		for _, m := range ns {
			parse.Walk(m, func(c parse.Node) {
				if _, ok := c.(parse.Stmt); ok {
					n++
				}
			})
		}
		return n
	}
	restNodes := make([]parse.Node, len(rest))
	for i, r := range rest {
		restNodes[i] = r
	}
	extra := (nThen-1)*size(x.Then) + (nRest-1)*size(restNodes...)
	if extra > t.splitLeft {
		return nil, false
	}
	t.splitLeft -= extra
	thenF := func() []T { return t.body(x.Then) }
	restF := func() []T { return t.block(rest) }
	var split func(c parse.Expr, thenF, restF func() []T) []T
	split = func(c parse.Expr, thenF, restF func() []T) []T {
		if b, ok := c.(*parse.BinaryExpr); ok {
			switch b.Op {
			case scan.KW_AND:
				return split(b.Left, func() []T { return split(b.Right, thenF, restF) }, restF)
			case scan.KW_OR:
				return split(b.Left, thenF, func() []T { return split(b.Right, thenF, restF) })
			}
		}
		return []T{sCond(t.expr(c), thenF(), restF())}
	}
	return split(x.Cond, thenF, restF), true
}

// alwaysEnds: every path through s returns or panics (a `case` is exhaustive, §6).
func alwaysEnds(s parse.Stmt) bool {
	switch x := s.(type) {
	case *parse.ReturnStmt, *parse.PanicStmt:
		return true
	case *parse.IfStmt:
		if x.Else == nil || !blockEnds(x.Then) || !blockEnds(x.Else) {
			return false
		}
		for _, e := range x.Elsifs {
			if !blockEnds(e.Body) {
				return false
			}
		}
		return true
	case *parse.CaseStmt:
		if len(x.Whens) == 0 {
			return false
		}
		for _, w := range x.Whens {
			if !blockEnds(w.Body) {
				return false
			}
		}
		return true
	case *parse.TryStmt:
		if !blockEnds(x.Body) {
			return false
		}
		if x.HandlerCase != nil {
			return alwaysEnds(x.HandlerCase)
		}
		return blockEnds(x.Handler)
	}
	return false
}

func blockEnds(b *parse.Block) bool {
	if b == nil {
		return false
	}
	for _, s := range b.Stmts {
		if alwaysEnds(s) {
			return true
		}
	}
	return false
}

// ifStmt translates an `if`. A `?` guard on an optional local x narrows x
// (R-08-CHECK-1, R-08-CHECK-6), and the core states the narrowing as a case
// on x whose `some` binder is x's present value in the narrowed statements:
//
//   - `if x? B else E` is `case x | some => B | none => E`;
//   - `if x? and c B else E` is `case x | some => (if c B else E) | none => E`;
//   - `if not x? B else E` is `case x | none => B | some => E`.
//
// Each form applies when the narrowed statements leave x unassigned (the
// narrowing then holds throughout them); otherwise the `if` is a plain
// conditional.
func (t *translator) ifStmt(x *parse.IfStmt) []T {
	els := func() []T {
		if len(x.Elsifs) > 0 && !t.proof {
			// the `elsif` is an `if` of its own, so its `x?` narrows (`if a? ... elsif b? ...`)
			ei := x.Elsifs[0]
			return t.stmt0(&parse.IfStmt{Cond: ei.Cond, Then: ei.Body, Elsifs: x.Elsifs[1:], Else: x.Else})
		}
		var els []T
		if x.Else != nil {
			els = t.body(x.Else)
		}
		for i := len(x.Elsifs) - 1; i >= 0; i-- {
			ei := x.Elsifs[i]
			els = []T{sCond(t.expr(ei.Cond), t.body(ei.Body), els)}
		}
		return els
	}
	var rest []parse.Node
	if x.Else != nil {
		rest = append(rest, x.Else)
	}
	for _, ei := range x.Elsifs {
		rest = append(rest, ei.Cond, ei.Body)
	}
	if name, ok := t.guarded(x.Cond, false); ok && !assignsIn(name, x.Then) {
		if t.presenceOnly(x.Cond, x.Then) {
			return []T{sCond(t.expr(x.Cond), t.body(x.Then), els())}
		}
		b := t.binder(name)
		then := t.narrowed(name, b, func() []T { return t.body(x.Then) })
		return []T{sCase(t.guardScrut(name), []T{patSome(b), patNone}, [][]T{then, els()})}
	}
	if be, ok := x.Cond.(*parse.BinaryExpr); ok && be.Op == scan.KW_AND {
		// `if a? and b? and c B else E`: the operands in turn, each `x?` a case on x whose `some`
		// arm goes on with x narrowed, E at every way out
		var ops []parse.Expr
		var flat func(e parse.Expr)
		flat = func(e parse.Expr) {
			if b, ok := e.(*parse.BinaryExpr); ok && b.Op == scan.KW_AND {
				flat(b.Left)
				flat(b.Right)
				return
			}
			ops = append(ops, e)
		}
		flat(be)
		okAll, guards := true, 0
		for _, o := range ops {
			if name, ok := t.guarded(o, false); ok {
				guards++
				if assignsIn(name, x.Then) {
					okAll = false
				}
				for _, p := range ops {
					if assignsIn(name, p) {
						okAll = false
					}
				}
			}
		}
		if okAll && guards > 0 {
			var chain func(k int) []T
			chain = func(k int) []T {
				if k == len(ops) {
					return t.body(x.Then)
				}
				if name, ok := t.guarded(ops[k], false); ok {
					b := t.binder(name)
					some := t.narrowed(name, b, func() []T { return chain(k + 1) })
					return []T{sCase(t.guardScrut(name), []T{patSome(b), patNone}, [][]T{some, els()})}
				}
				return []T{sCond(t.expr(ops[k]), chain(k+1), els())}
			}
			return chain(0)
		}
	}
	if name, ok := t.guarded(x.Cond, true); ok && len(rest) > 0 && !assignsInAll(name, rest) {
		then := t.body(x.Then)
		b := t.binder(name)
		some := t.narrowed(name, b, els)
		return []T{sCase(t.guardScrut(name), []T{patNone, patSome(b)}, [][]T{then, some})}
	}
	return []T{sCond(t.expr(x.Cond), t.body(x.Then), els())}
}

// presenceOnly reports whether a scalar existence guard needs no payload binder.
// A plain conditional also lets counted loops recognize an additive update.
func (t *translator) presenceOnly(cond parse.Expr, body *parse.Block) bool {
	guard, ok := cond.(*parse.ExistenceExpr)
	if !ok {
		return false
	}
	id, ok := guard.X.(*parse.IdentExpr)
	if !ok {
		return false
	}
	ty := t.typeOf(id)
	if ty == nil || ty.Kind != check.TkRef {
		return false
	}
	payload := typeArg(ty, ty.Elem, 0)
	if payload == nil || !isScalarRefPayload(payload) {
		return false
	}
	read := false
	parse.Walk(body, func(n parse.Node) {
		if use, ok := n.(*parse.IdentExpr); ok && use.Name.Name == id.Name.Name {
			read = true
		}
	})
	return !read
}

func assignsInAll(name string, ns []parse.Node) bool {
	for _, n := range ns {
		if assignsIn(name, n) {
			return true
		}
	}
	return false
}

// guarded: cond is the existence test `x?` (negated: `not x?`) of an optional
// local or parameter x; it returns x.
func (t *translator) guarded(cond parse.Expr, negated bool) (string, bool) {
	if negated {
		u, ok := cond.(*parse.UnaryExpr)
		if !ok || u.Op != scan.KW_NOT {
			return "", false
		}
		cond = u.X
	}
	ex, ok := cond.(*parse.ExistenceExpr)
	if !ok {
		return "", false
	}
	if m, ok := ex.X.(*parse.MemberExpr); ok {
		// Reuse the case binder in proof mode for stable paths through value records.
		if t.proof {
			for base := m.Object; ; {
				if ty := t.cr.TypeOf[base]; ty == nil || ty.Kind != check.TkGroup {
					return "", false
				}
				field, ok := base.(*parse.MemberExpr)
				if !ok {
					break
				}
				base = field.Object
			}
		}
		root, name := accessPath(m)
		if root == nil {
			return "", false
		}
		sym := t.cr.Refs[root]
		if sym == nil || (sym.Kind != check.SymVariable && sym.Kind != check.SymParameter) {
			return "", false
		}
		if ti := t.typeOf(m); ti == nil || ti.Kind != check.TkRef {
			return "", false
		}
		if t.pathFields == nil {
			t.pathFields = map[string]*parse.MemberExpr{}
		}
		t.pathFields[name] = m
		return name, true
	}
	id, ok := ex.X.(*parse.IdentExpr)
	if !ok {
		return "", false
	}
	sym := t.cr.Refs[id]
	if sym == nil || (sym.Kind != check.SymVariable && sym.Kind != check.SymParameter) ||
		sym.Type == nil || sym.Type.Kind != check.TkRef {
		return "", false
	}
	return id.Name.Name, true
}

// guardScrut is the core expression a guarded name is the case on: the variable, or the field
// of the (possibly narrowed) variable for an access path `x.f`.
func (t *translator) guardScrut(name string) T {
	if field := t.pathFields[name]; field != nil {
		if localField, ok := t.selfField(field); ok {
			return eVar(localField)
		}
		return eField(t.expr(field.Object), field.Member.Name)
	}
	return eVar(local(name))
}

// endsAbruptly: s leaves its block without falling through: a `return`, a `panic`, or an
// unconditional `exit` / `next` of the enclosing loop.
func endsAbruptly(s parse.Stmt) bool {
	switch x := s.(type) {
	case *parse.ReturnStmt, *parse.PanicStmt:
		return true
	case *parse.ExitWhenStmt:
		return x.Cond == nil && x.Label.Name == ""
	case *parse.NextWhenStmt:
		return x.Cond == nil
	}
	return false
}

// earlyExit: s is `if not x? <body> end if`, the body ending in a `return`
// or a `panic`, and the rest of its block leaves x unassigned, so x is
// narrowed in the rest (R-08-CHECK-4).
func (t *translator) earlyExit(s parse.Stmt, rest []parse.Stmt) (string, []parse.Stmt, bool) {
	x, ok := s.(*parse.IfStmt)
	if !ok || len(x.Elsifs) > 0 || x.Else != nil || x.Then == nil || len(x.Then.Stmts) == 0 {
		return "", nil, false
	}
	name, ok := t.guarded(x.Cond, true)
	if !ok {
		return "", nil, false
	}
	if !endsAbruptly(x.Then.Stmts[len(x.Then.Stmts)-1]) {
		return "", nil, false
	}
	for _, r := range rest {
		if assignsIn(name, r) {
			return "", nil, false
		}
	}
	return name, rest, true
}

// earlyExitAnd: s is `if not (x? and R) <body> end if`, the body ending in a `return` or a
// `panic`, and the rest of the block (and R) leaves x unassigned.
func (t *translator) earlyExitAnd(s parse.Stmt, rest []parse.Stmt) (string, parse.Expr, bool) {
	x, ok := s.(*parse.IfStmt)
	if !ok || len(x.Elsifs) > 0 || x.Else != nil || x.Then == nil || len(x.Then.Stmts) == 0 {
		return "", nil, false
	}
	u, ok := x.Cond.(*parse.UnaryExpr)
	if !ok || u.Op != scan.KW_NOT {
		return "", nil, false
	}
	be, ok := u.X.(*parse.BinaryExpr)
	if !ok || be.Op != scan.KW_AND {
		return "", nil, false
	}
	name, ok := t.guarded(be.Left, false)
	if !ok {
		return "", nil, false
	}
	if !endsAbruptly(x.Then.Stmts[len(x.Then.Stmts)-1]) {
		return "", nil, false
	}
	if assignsIn(name, be.Right) {
		return "", nil, false
	}
	for _, r := range rest {
		if assignsIn(name, r) {
			return "", nil, false
		}
	}
	return name, be.Right, true
}

// earlyExitOr: s is `if o1 or o2 or ... <body> end if`, the body ending abruptly, with at least
// one operand `not x?` of an optional local or parameter that nothing after it (the other
// operands, the rest of the block) assigns. It returns the operands in order.
func (t *translator) earlyExitOr(s parse.Stmt, rest []parse.Stmt) ([]parse.Expr, bool) {
	x, ok := s.(*parse.IfStmt)
	if !ok || len(x.Elsifs) > 0 || x.Else != nil || x.Then == nil || len(x.Then.Stmts) == 0 {
		return nil, false
	}
	if !endsAbruptly(x.Then.Stmts[len(x.Then.Stmts)-1]) {
		return nil, false
	}
	var ops []parse.Expr
	var flat func(e parse.Expr)
	flat = func(e parse.Expr) {
		if b, ok := e.(*parse.BinaryExpr); ok && b.Op == scan.KW_OR {
			flat(b.Left)
			flat(b.Right)
			return
		}
		ops = append(ops, e)
	}
	flat(x.Cond)
	if len(ops) < 2 {
		return nil, false
	}
	guards := 0
	for _, o := range ops {
		if name, ok := t.guarded(o, true); ok {
			guards++
			for _, r := range rest {
				if assignsIn(name, r) {
					return nil, false
				}
			}
			for _, p := range ops {
				if assignsIn(name, p) {
					return nil, false
				}
			}
		}
	}
	if guards == 0 {
		return nil, false
	}
	return ops, true
}

// guardTail finds how long an exit guard's binding remains usable. A direct
// root assignment can still read the binding on its right-hand side.
func guardTail(name string, rest []parse.Stmt) (int, bool) {
	root, _, _ := strings.Cut(name, ".")
	for i, stmt := range rest {
		if !assignsIn(name, stmt) {
			continue
		}
		if assign, ok := stmt.(*parse.NameBindStmt); ok {
			if target, ok := assign.LHS.(*parse.IdentExpr); ok && target.Name.Name == root {
				return i + 1, true
			}
		}
		return 0, false
	}
	return len(rest), true
}

// assignsIn: n may assign the variable name.
func assignsIn(name string, n parse.Node) bool {
	if n == nil {
		return false
	}
	if i := strings.IndexByte(name, '.'); i >= 0 {
		name = name[:i] // an access path `x.f` is assigned by an assignment of x
	}
	for _, a := range assignedVars(n) {
		if a == local(name) {
			return true
		}
	}
	return false
}

// approximatePresence reads the optional tag without comparing its float payload.
func (t *translator) approximatePresence(value parse.Expr, option *check.TypeInfo) T {
	ty := t.ty(option, value)
	encoded, _ := Encode(ty)
	name := fmt.Sprintf("approxPresent'%x", hashOf(string(encoded)))
	if !t.genDone[name] {
		t.genDone[name] = true
		body := []T{sCase(eVar("value"), []T{patNone, patSome("present")}, [][]T{
			{sRet(eVal(valBool(false)))},
			{sRet(eVal(valBool(true)))},
		})}
		t.gen = append(t.gen, fn(name, []T{param("value", ty, false)}, tyBoolean, nil, nil, body))
	}
	return eCall(name, []T{t.expr(value)})
}

func (t *translator) binder(name string) string {
	t.fresh++
	return fmt.Sprintf("%s__some_%d", local(strings.ReplaceAll(name, ".", "_")), t.fresh)
}

// narrowed translates with x narrowed to the binder b.
func (t *translator) narrowed(x, b string, f func() []T) []T {
	saved := t.narrow
	t.narrow = map[string]string{}
	for k, v := range saved {
		t.narrow[k] = v
	}
	t.narrow[x] = b
	defer func() { t.narrow = saved }()
	return f()
}

func (t *translator) body(b *parse.Block) []T {
	if b == nil {
		return nil
	}
	return t.block(b.Stmts)
}

func (t *translator) symFor(decl parse.Node, name string) *check.Symbol {
	for _, s := range t.declSym[decl] {
		if s.Name == name {
			return s
		}
	}
	if s := t.cr.Symbols[decl]; s != nil {
		return s
	}
	return nil
}

func (t *translator) varDecl(n parse.Node, name parse.Ident, init parse.Expr) []T {
	if init == nil {
		t.unsupported(n, "an uninitialised declaration of %s", name.Name)
		return nil
	}
	sym := t.symFor(n, name.Name)
	if sym == nil || sym.Type == nil {
		t.unsupported(n, "declaration of %s with no resolved type", name.Name)
		return nil
	}
	if d, ok := n.(*parse.TypedVarDecl); ok && check.IsHardwareRaw(sym.Type) &&
		!sym.Mutable && !d.CtorField && !t.cr.ReassignedLocals[d] {
		if raw, ok := t.rawBytesInitializer(init); ok {
			return []T{sDecl(local(name.Name), t.rawBytesType(n), raw)}
		}
	}
	if d, ok := n.(*parse.TypedVarDecl); ok && !sym.Mutable {
		if ty, value, ok := t.endpointPositionDecl(d, init); ok {
			return []T{sDecl(local(name.Name), ty, value)}
		}
	}
	if steps, ok := t.plainTake(n, &parse.IdentExpr{Name: name}, init, sym, true); ok {
		return steps
	}
	if t.optPromotion(sym.Type, init) {
		pre, v := t.promote(sym.Type, init, n)
		return append(pre, sDecl(local(name.Name), t.ty(sym.Type, n), v))
	}
	if pre, v, ok := t.boundedGrowth(init); ok {
		return append(pre, sDecl(local(name.Name), t.ty(sym.Type, n), v))
	}
	var value T
	if arg, ok := t.bindingConversion(init, sym.Type); ok {
		// The declaration checks the matching integer conversion.
		value = t.expr(arg)
	} else {
		value = t.exprAs(init, sym.Type)
	}
	if t.proof {
		t.rememberProofInteger(n, sym, value)
	} else if t.yieldIterableElem(sym.Type) != nil {
		t.rememberIterableSnapshot(n, sym, value)
	}
	return seededDecl(local(name.Name), t.ty(sym.Type, n), value)
}

// exprAs translates e where a value of type ti is expected: a numeric literal
// takes that float or decimal type (R-01-NUMLIT_TYPE), as it does in
// arithmetic and call arguments (numOperand), so `a: Coord = 1.5` binds a
// literal of Coord's format, not of the default one.
func (t *translator) exprAs(e parse.Expr, ti *check.TypeInfo) T {
	if v, ok := t.runtimeRawAddress(e, ti); ok {
		return v
	}
	if t.proof {
		if v, ok := t.proofBind(e, ti); ok {
			return v
		}
	}
	if _, entry := t.mapIterable(ti); entry != nil {
		return t.bindMapIterable(e, entry)
	}
	if elem := t.yieldIterableElem(ti); elem != nil {
		return t.bindYieldIterable(e, elem)
	}
	if !t.proof && ti != nil && ti.Kind == check.TkSet && !check.IsBounded(ti) {
		if at := t.typeOf(e); check.IsRangeValue(at) && rangeValueElemOK(at.Elem) {
			return eCall(t.rangeSetFn(at, ti, e), []T{t.expr(e)})
		}
	}
	if ti != nil && ti.Kind == check.TkSequence && !check.IsBounded(ti) {
		if c, ok := e.(*parse.CallExpr); ok {
			if prefix, ok := t.queryTakeList(c, ti); ok {
				return prefix
			}
		}
	}
	if !t.proof && ti != nil && ti.Kind == check.TkSequence && !check.IsBounded(ti) {
		if collected, ok := t.collectYieldIterable(e, ti); ok {
			return collected
		}
		if c, ok := e.(*parse.CallExpr); ok {
			if v, ok := t.queryOrder(c, ti); ok {
				return v
			}
			if v, ok := t.sortInlineList(c, ti); ok {
				return v
			}
		}
		if at := t.typeOf(e); check.IsRangeValue(at) && rangeValueElemOK(at.Elem) {
			// a range bound to a List: its elements (a Range is Iterable, R-09-RANGE-2)
			return eCall(t.rangeListFn(at, ti, e), []T{t.expr(e)})
		}
	}
	if !t.proof && check.IsRangeValue(ti) {
		if at := t.typeOf(e); check.IsRangeValue(at) && rangeValueElemOK(at.Elem) && rangeValueElemOK(ti.Elem) && t.rangeValueName(at) != t.rangeValueName(ti) {
			if r, ok := t.literalSignedRangeBinding(e, at, ti); ok {
				return r
			}
			// The checked List's positions all fit a destination admitting 1..MAX_LENGTH.
			// Construct it directly while the checked source of the bounds is still available.
			if x, ok := e.(*parse.AttrExpr); ok && ti.Elem.Kind == check.TkRange &&
				ti.Elem.Low <= 1 && ti.Elem.High >= maxLength.Int64() && t.plainRange(ti.Elem) {
				if r, ok := t.listPositionRange(x, ti); ok {
					return r
				}
			}
			// Other range conversions check the destination bounds (R-09-RANGE-1).
			return eCall(t.rangeConvFn(at, ti, e), []T{t.expr(e)})
		}
	}
	if !t.proof && ti != nil && ti.Kind == check.TkReal && !isNumLit(e) {
		if _, folded := t.cr.SingleFolds[e]; folded {
			v := t.expr(e)
			if check.IsSingle(ti) {
				return v
			}
			return t.fconv(v, ti)
		}
		if at := t.typeOf(e); at != nil && at.Kind == check.TkReal {
			if (digitsOf(at) <= 6) != (digitsOf(ti) <= 6) || !check.IsApproximate(ti) && at != ti && check.IsApproximate(at) {
				return t.fconv(t.expr(e), ti)
			}
			if _, isCall := e.(*parse.CallExpr); isCall && !check.IsApproximate(at) && check.IsApproximate(ti) {
				value := t.expr(e)
				// A library Real result can bind to a declared digits type.
				// Calls carry a nominal result. The same-format conversion
				// yields an anonymous float and the binding checks its range.
				form, _ := value.(map[string]T)
				if form["call"] != nil || form["callValue"] != nil || form["gateway"] != nil {
					return t.fconv(value, ti)
				}
				return value
			}
		}
	}
	if c, ok := e.(*parse.CallExpr); ok && !t.proof && ti != nil && (ti.Kind == check.TkGroup || ti.Kind == check.TkClass) && ti.InstanceOf != nil {
		t.hintCall, t.hintTy = c, ti
	}
	if c, ok := e.(*parse.CallExpr); ok && !t.proof && ti != nil && (ti.Kind == check.TkSequence || ti.Kind == check.TkSet) {
		// `List(Small(7))` bound to a `List(@Small)`: the elements are promoted (R-08-PROMOTE-1)
		if et := typeArg(ti, ti.Elem, 0); et != nil && et.Kind == check.TkRef {
			t.hintColl, t.hintCollCall = ti, c
		}
	}
	if c, ok := e.(*parse.CallExpr); ok && t.proof && ti != nil && ti.Kind == check.TkSequence {
		if id, ok := c.Func.(*parse.IdentExpr); ok && id.Name.Name == "List" && t.cr.Refs[id] != nil && t.cr.Refs[id].Kind == check.SymType {
			if et := typeArg(ti, ti.Elem, 0); et != nil && et.Kind == check.TkRef {
				if payload := typeArg(et, et.Elem, 0); payload != nil && isScalarRefPayload(payload) {
					t.hintColl, t.hintCollCall = ti, c
				}
			}
		}
	}
	if !t.proof && ti != nil && (ti.Kind == check.TkUnion || (ti.Kind == check.TkContract && len(ti.Cases) > 0)) {
		t.hintUnion = ti
		defer func() { t.hintUnion = nil }()
	}
	if cn, ok := t.listRangeConversion(e, ti); ok && t.noConv != e {
		t.noConv = e
		inner := t.exprAs(e, ti)
		t.noConv = nil
		return eCall(cn, []T{inner})
	}
	if t.proof {
		t.literalCtx(e, ti)
	}
	if r, ok := t.fillCall(e, ti); ok {
		return r
	}
	if r, ok := t.memberInjection(e, ti); ok {
		return r
	}
	if !t.proof && ti != nil && ti.Kind == check.TkUnion && t.inlining <= 8 {
		// a named constant bound to a union: its initialiser is the member value
		// (`HI = 100`, `u: SmallOrText = HI`), injected as a literal would be
		if id, ok := e.(*parse.IdentExpr); ok {
			if sym := t.cr.Refs[id]; sym != nil && sym.Kind == check.SymConstant {
				var init parse.Expr
				switch d := sym.Decl.(type) {
				case *parse.ConstDecl:
					init = d.Init
				case *parse.TypedVarDecl:
					init = d.Init
				}
				if init != nil && t.cr.TypeOf[init] != nil {
					t.inlining++
					r := t.exprAs(init, ti)
					t.inlining--
					return r
				}
			}
		}
	}
	if r, ok := t.yieldCollected(e, ti); ok {
		return r
	}
	if t.proof && t.typeOf(e) != nil && t.optPromotion(ti, e) {
		// a `T` value where an `@T` is expected (a group field, an
		// element): promoted (R-08-PROMOTE-1), as argExpr promotes
		return promoted(t.operandIn(e, ti))
	}
	if isNumLit(e) && kindOf(ti) != nkNone {
		return t.modularBound(e, ti, t.modularWrap(e, t.numOperand(e, ti))) // `n * S` on a circle is the residue of n (modular.go)
	}
	if !t.proof && ti != nil && (ti.Kind == check.TkSequence || ti.Kind == check.TkSet) {
		// the library's own `List()` / `Set()` (inside package Collections) where a List or Set is
		// declared: the empty built-in value of that type
		if c, ok := e.(*parse.CallExpr); ok && len(c.Args) == 0 {
			if id, ok := c.Func.(*parse.IdentExpr); ok && (id.Name.Name == "List" || id.Name.Name == "Set") {
				if raw := t.cr.TypeOf[c]; raw != nil && raw.Kind == check.TkClass && t.cr.Refs[id] != nil && t.cr.Refs[id].Kind == check.SymType {
					return eCall(t.emptyOf(id.Name.Name, t.ty(ti, e), e), nil)
				}
			}
		}
	}
	if !t.proof && ti != nil && (ti.Kind == check.TkSequence || ti.Kind == check.TkSet) && typeArg(ti, ti.Elem, 0) != nil {
		// `Set(1, 2)` where a `Set(Small)` is declared (a Map's value, say): the declared type
		// gives the elements the literal's own type leaves open
		if c, ok := e.(*parse.CallExpr); ok && len(c.Args) > 0 {
			if id, ok := c.Func.(*parse.IdentExpr); ok && (id.Name.Name == "List" || id.Name.Name == "Set") && t.cr.Refs[id] != nil && t.cr.Refs[id].Kind == check.SymType {
				if raw := t.typeOf(c); raw != nil && raw.Kind == ti.Kind && typeArg(raw, raw.Elem, 0) == nil {
					if t.litCtx == nil {
						t.litCtx = map[parse.Expr]*check.TypeInfo{}
					}
					t.litCtx[c] = ti
					defer delete(t.litCtx, c)
				}
			}
		}
	}
	if ti != nil && ti.Kind == check.TkCollection {
		// The destination gives a Map literal the key and value types used at binding.
		if c, ok := e.(*parse.CallExpr); ok {
			if id, ok := c.Func.(*parse.IdentExpr); ok && id.Name.Name == "Map" && t.cr.Refs[id] != nil && t.cr.Refs[id].Kind == check.SymType {
				if raw := t.typeOf(c); raw != nil && raw.Kind == check.TkCollection &&
					typeArg(ti, ti.Key, 0) != nil && typeArg(ti, ti.Value, 1) != nil {
					if !t.proof {
						return t.mapLiteral(c, ti)
					}
					if r, ok := t.mapLiteralProof(c, ti); ok {
						return r
					}
				}
			}
		}
	}
	if !t.proof && ti != nil && ti.Kind == check.TkFunc {
		if v, ok := t.funcValue(e, ti); ok {
			return v
		}
	}
	if !t.proof && kindOf(ti) != nkNone && t.numConstInit(e) != nil {
		return t.runNumOperand(e, ti)
	}
	if ti != nil && ti.Kind == check.TkRange && !t.proof {
		// a value of another range type bound to `ti` (a supertype's value, or a
		// sibling's): the core's `fits` is by name, so the binding is a call of the
		// generated conversion, whose result check is the binding's range check
		if at := t.typeOf(e); at != nil && (at.Kind == check.TkRange || at.Kind == check.TkByte) && !t.rangeFits(at, ti) {
			return eCall(t.convFn(ti, e), []T{t.expr(e)})
		}
	}
	r := t.expr(e)
	if t.proof {
		r = t.modularBound(e, ti, r)
	}
	if t.proof && textShaped(ti, 0) {
		r = t.typedByTarget(r, ti, e)
	}
	return r
}

// textShaped: ti holds no value a binding can reject but a text's elements: a text, an enumeration,
// a Boolean, or a List / Set / Map of such (finding #1520). A value of unknown source bound to
// such a type is a value of it (every code point of a String is valid by construction).
func textShaped(ti *check.TypeInfo, depth int) bool {
	if ti == nil || depth > 6 {
		return false
	}
	if check.IsText(ti) {
		return true
	}
	switch ti.Kind {
	case check.TkBoolean, check.TkEnum:
		return depth > 0
	case check.TkSequence, check.TkSet, check.TkRef:
		return textShaped(typeArg(ti, ti.Elem, 0), depth+1)
	case check.TkCollection:
		return textShaped(typeArg(ti, ti.Key, 0), depth+1) && textShaped(typeArg(ti, ti.Value, 1), depth+1)
	}
	return false
}

// typedByTarget: an expression the analysis does not model and the checker left untyped (an
// opaque term with no type), bound to the text-shaped type ti, is a value of ti: the static type
// of the binding (finding #1520).
func (t *translator) typedByTarget(r T, ti *check.TypeInfo, e parse.Expr) T {
	m, ok := r.(map[string]T)
	if !ok {
		return r
	}
	o, ok := m["opaque"].(map[string]T)
	if !ok || o["typed"] == true || o["ob"] != nil || o["conv"] == true || o["inlined"] == true || o["ty"] != nil {
		return r
	}
	if t.typeOf(e) != nil {
		return r
	}
	o["ty"], o["typed"] = t.ty(ti, e), true
	return r
}

// rangeFits: the core accepts a value of range type a where b is expected: an unnamed
// range, the same name, or a declared subtype (Check.fits).
func (t *translator) rangeFits(a, b *check.TypeInfo) bool {
	if !t.proof && b.Kind == check.TkByte {
		// Byte is a named range of the core: a named range of another name does not fit it
		return a == b || a.Kind == check.TkByte || !a.Named
	}
	if a == b || b.Kind != check.TkRange || !b.Named {
		return true
	}
	if a.Kind == check.TkByte || !a.Named {
		return a.Kind != check.TkByte
	}
	if t.nameOf(a) == t.nameOf(b) {
		return true
	}
	for p := a.Parent; p != nil && p.Kind == check.TkRange && p.Named; p = p.Parent {
		if t.nameOf(p) == t.nameOf(b) {
			return true
		}
	}
	return false
}

// boundedParamFacts states, for each parameter of fd of a bounded type
// (R-17-BOUNDED-2, finding #838), the fact `count(p) <= Capacity` as a
// requirement: the callee knows it at entry, and every call checks it as
// it checks any `require`. Each bounded value is made by a growth checked
// against its capacity (boundedGrowth), so the fact holds at every call.
func boundedParamFacts(fd *parse.FunctionDecl, fty *check.TypeInfo) []T {
	if fty == nil || fty.Kind != check.TkFunc || len(fty.Params) != len(fd.Params) {
		return nil
	}
	var facts []T
	for i, p := range fd.Params {
		bt := fty.Params[i]
		if !check.IsBounded(bt) {
			continue
		}
		switch bt.Kind {
		case check.TkSequence, check.TkSet, check.TkCollection:
		default:
			continue
		}
		facts = append(facts, ePrim("le", ePrim("count", eVar(local(p.Name.Name))), eVal(valInt(big.NewInt(bt.BoundedCap)))))
	}
	return facts
}

// boundedCheckTy is the bounded type whose capacity the value of e is
// checked against where it is made (check's BoundedChecks, R-17-BOUNDED-3),
// for a BoundedList, BoundedSet, BoundedMap or BoundedString; nil otherwise.
func boundedCheckTy(cr *check.CheckResult, e parse.Expr) *check.TypeInfo {
	bt := cr.BoundedChecks[e]
	if !check.IsBounded(bt) {
		return nil
	}
	switch bt.Kind {
	case check.TkSequence, check.TkSet, check.TkCollection:
		return bt
	}
	return nil
}

// boundedGrowth translates e, a value checked against a bounded capacity
// (R-17-BOUNDED-3, finding #553), at the statement that binds it: the value
// is bound to a hidden local, and its count to a hidden local of the range
// 0..Capacity. The core states the check the compiled code makes (a
// RangeOverflow when the value does not fit), and the proof layer proves
// it as it proves any range binding, so an unproven growth is E_UNPROVEN.
func (t *translator) boundedGrowth(e parse.Expr) ([]T, T, bool) {
	bt := boundedCheckTy(t.cr, e)
	if bt == nil {
		return nil, nil, false
	}
	if t.boundedAt == nil {
		t.boundedAt = map[parse.Expr]bool{}
	}
	t.boundedAt[e] = true
	v := t.expr(e)
	delete(t.boundedAt, e)
	t.fresh++
	tmp := fmt.Sprintf("bounded__%d", t.fresh)
	pre := seededDecl(tmp, t.ty(bt, e), v)
	pre = append(pre, sDecl(fmt.Sprintf("capacity__%d", t.fresh), tyRange("", big.NewInt(0), big.NewInt(bt.BoundedCap)), ePrim("count", eVar(tmp))))
	return pre, eVar(tmp), true
}

// plainTake translates `v: @V = take(mutable m, k)` and `v = take(mutable m, k)` of a plain Map m
// (R-17-MAP-10): v is the value at k, or NONE, and m loses the entry. The key is evaluated once.
func (t *translator) plainTake(x parse.Node, v *parse.IdentExpr, rhs parse.Expr, sym *check.Symbol, decl bool) ([]T, bool) {
	if t.proof {
		return nil, false
	}
	c, isCall := rhs.(*parse.CallExpr)
	if !isCall || len(c.Args) != 2 || !c.Args[0].Mutable || c.Args[1].Mutable || c.Args[1].Name.Name != "" {
		return nil, false
	}
	if id, isId := c.Func.(*parse.IdentExpr); !isId || id.Name.Name != "take" {
		return nil, false
	}
	mid, isM := c.Args[0].Value.(*parse.IdentExpr)
	if !isM || v.Name.Name == "_" {
		return nil, false
	}
	mt := t.typeOf(mid)
	if mt == nil || mt.Kind != check.TkCollection || check.IsBounded(mt) || t.holdsReleasable(mt) || !t.keyOrdered(typeArg(mt, mt.Key, 0)) {
		return nil, false
	}
	if vt := typeArg(mt, mt.Value, 1); vt == nil || vt.Kind == check.TkRef {
		return nil, false
	}
	t.fresh++
	key := fmt.Sprintf("take_key__%d", t.fresh)
	m := local(mid.Name.Name)
	got := ePrim("get", eVar(m), eVar(key))
	out := seededDecl(key, t.ty(typeArg(mt, mt.Key, 0), x), t.expr(c.Args[1].Value))
	if decl {
		ti := sym.Type
		if ti == nil {
			ti = t.typeOf(rhs)
		}
		if ti == nil {
			return nil, false
		}
		out = append(out, sDecl(local(v.Name.Name), t.ty(ti, x), got))
	} else {
		out = append(out, sAssign(local(v.Name.Name), got))
	}
	return append(out, sAssign(m, eCall(t.mapFilterFn(mt, x), []T{eVar(m), eVar(key)}))), true
}

// bindingConversion: init is the explicit scale-0 conversion T(e) of an
// integer-valued e to the declared type T itself (a range, Byte or integer
// type), which binds e to T exactly as a declaration of type T does
// (R-02-CONV-2); it returns e.
func (t *translator) bindingConversion(init parse.Expr, target *check.TypeInfo) (parse.Expr, bool) {
	c, ok := init.(*parse.CallExpr)
	if !ok || len(c.Args) != 1 || c.Args[0].Name.Name != "" || c.Args[0].Mutable || c.Args[0].KeyExpr != nil {
		return nil, false
	}
	sym, _ := t.calleeSym(c)
	if sym == nil || sym.Kind != check.SymType || t.typeOf(c) != target {
		return nil, false
	}
	switch target.Kind {
	case check.TkRange, check.TkByte:
	case check.TkIntegral, check.TkCountable:
		if target.WideLow == nil || target.WideHigh == nil {
			return nil, false
		}
	default:
		return nil, false
	}
	if !isIntLike(t.typeOf(c.Args[0].Value)) {
		return nil, false
	}
	if at := t.typeOf(c.Args[0].Value); !t.proof && (target.Kind == check.TkRange || target.Kind == check.TkByte) && (at.Kind == check.TkRange || at.Kind == check.TkByte) && !t.rangeFits(at, target) {
		return nil, false
	}
	return c.Args[0].Value, true
}

// hoistConversion (proof mode): the first subexpression e evaluates, found by
// descending through left operands and first arguments of plain calls, is a
// conversion T(a) of a variable or literal a that binds a to T
// (bindingConversion). It is hoisted to a fresh binding `decl c T a` before
// the statement, and e reads c in its place: nothing is evaluated before the
// conversion, a variable or literal has no effect and cannot panic, so the
// binding's range check is the conversion's, at the same point (R-02-CONV-2,
// finding #814 (b)). It returns the binding; t.expr then reads the local.
func (t *translator) hoistConversion(e parse.Expr, at parse.Node) ([]T, bool) {
	if !t.proof {
		return nil, false
	}
	cur := e
	viaCall := false
	for depth := 0; depth < 32; depth++ {
		switch x := cur.(type) {
		case *parse.BinaryExpr:
			cur = x.Left
			continue
		case *parse.CallExpr:
			if len(x.Args) == 0 || x.Args[0].Name.Name != "" || x.Args[0].Mutable || x.Args[0].KeyExpr != nil {
				return nil, false
			}
			if _, ok := x.Func.(*parse.IdentExpr); !ok {
				return nil, false
			}
			if arg, ok := t.bindingConversion(x, t.typeOf(x)); ok {
				switch arg.(type) {
				case *parse.IdentExpr, *parse.IntLiteral:
					if x == e {
						return nil, false
					}
					t.fresh++
					name := fmt.Sprintf("conv__%d", t.fresh)
					pre := []T{sDecl(name, t.ty(t.typeOf(x), at), t.expr(arg))}
					if t.hoisted == nil {
						t.hoisted = map[parse.Expr]string{}
					}
					t.hoisted[x] = name
					return pre, true
				}
			}
			if _, done := t.hoisted[x]; done {
				return nil, false
			}
			if rt := t.typeOf(x); !viaCall || (rt != nil && rt.Kind == check.TkGroup) {
				if pre, ok := t.hoistEnsuringCall(x, e, at); ok {
					return pre, true
				}
			}
			viaCall = true
			cur = x.Args[0].Value
			continue
		}
		return nil, false
	}
	return nil, false
}

// hoistEnsuringCall (proof mode, finding #1333): x is the first subexpression a
// statement evaluates and a call of a user function with an `ensure` and a
// numeric result, on variables or integer literals only, reached through left
// operands alone (an argument of another call stays: its reading as a call atom
// is kept). It is hoisted to a
// fresh binding `decl call c T f(args)` before the statement, and x reads c in
// its place: nothing is evaluated before the call, and a variable or literal
// has no effect and cannot panic, so the binding is the call at the same point;
// the result is the value the callee returned, which already has the result
// type, so the declaration's binding changes nothing. The prover then adds the
// callee's `ensure` facts at the binding (`callFacts`, R-11-ENSURE-1) whatever
// the callee's purity, as it does for `c = f(args)` written by hand. A call that
// is the whole expression (x == whole) is left: a `return f(y)` carries the
// ensure itself.
func (t *translator) hoistEnsuringCall(x *parse.CallExpr, whole parse.Expr, at parse.Node) ([]T, bool) {
	if x == whole {
		return nil, false
	}
	id, ok := x.Func.(*parse.IdentExpr)
	if !ok {
		return nil, false
	}
	sym := t.cr.Refs[id]
	if sym == nil || sym.Kind != check.SymFunction {
		return nil, false
	}
	fd, ok := sym.Decl.(*parse.FunctionDecl)
	if !ok || fd == nil || len(fd.Ensures) == 0 || len(fd.Params) != len(x.Args) {
		return nil, false
	}
	rt := t.typeOf(x)
	if rt == nil || !(isIntLike(rt) || rt.Kind == check.TkGroup) {
		return nil, false
	}
	for _, a := range x.Args {
		if a.Name.Name != "" || a.Mutable || a.KeyExpr != nil {
			return nil, false
		}
		// an argument hoisted before (a call of a group result, #1355) is a local now
		if _, done := t.hoisted[a.Value]; done {
			continue
		}
		switch av := a.Value.(type) {
		case *parse.IntLiteral:
		case *parse.IdentExpr:
			if s := t.cr.Refs[av]; s == nil || (s.Kind != check.SymVariable && s.Kind != check.SymParameter) {
				return nil, false
			}
		default:
			return nil, false
		}
	}
	t.fresh++
	name := fmt.Sprintf("call__%d", t.fresh)
	pre := []T{sDecl(name, t.ty(rt, at), t.expr(x))}
	if t.hoisted == nil {
		t.hoisted = map[parse.Expr]string{}
	}
	t.hoisted[x] = name
	return pre, true
}

// optPromotion: e, of a non-optional type, is stored where an optional
// `@T` is expected (R-08-PROMOTE-1).
func (t *translator) optPromotion(target *check.TypeInfo, e parse.Expr) bool {
	if target == nil || target.Kind != check.TkRef {
		return false
	}
	if t.cr.RecordFieldAddress[e] != nil {
		return false // a runtime record's field address: already the `@Byte` (R-16-INTR-17)
	}
	if _, ok := e.(*parse.NoneLit); ok {
		return false
	}
	if id, ok := e.(*parse.IdentExpr); ok {
		if sym := t.cr.Refs[id]; sym != nil && sym.Name == "NONE" && sym.Kind != check.SymVariable && sym.Kind != check.SymParameter {
			return false
		}
		if _, narrowed := t.narrow[id.Name.Name]; narrowed && !t.proof {
			return true // read through the `some` binder: a present value, promoted again
		}
	}
	et := t.typeOf(e)
	if c, ok := e.(*parse.CallExpr); ok && et == nil && t.proof {
		et = t.elemResult(c) // `xs.where(p).first_or()`, `get(xs, i)`: an `@T`
	}
	return et == nil || et.Kind != check.TkRef
}

// promoteOptionalScalar wraps a checked scalar that is stored in an optional
// collection slot. An already optional value is translated unchanged by the caller.
func (t *translator) promoteOptionalScalar(target *check.TypeInfo, e parse.Expr) T {
	if !t.optPromotion(target, e) {
		return nil
	}
	payload := typeArg(target, target.Elem, 0)
	if payload == nil || !isScalarRefPayload(payload) {
		return nil
	}
	return promoted(t.operandIn(e, target))
}

// argExpr translates the argument e of parameter i of fd; a `T` value
// passed for an `@T` parameter is promoted (R-08-PROMOTE-1): a literal to
// the literal `some v`, any other value by the primitive `some`.
func (t *translator) argExpr(fd *parse.FunctionDecl, i int, e parse.Expr) T {
	if i < len(fd.Params) && t.genericRun(fd) {
		if witness := t.typeWitness(fd, i); witness != "" {
			var actual *check.TypeInfo
			if sym := t.typeSymOf(e); sym != nil {
				actual = sym.Type
			} else if id, ok := e.(*parse.IdentExpr); ok {
				if sym := t.cr.Refs[id]; sym != nil && sym.Kind == check.SymTypeParam {
					actual = t.typeOf(id)
				}
			}
			if t.instSubst[witness] == nil || actual != t.instSubst[witness] {
				t.unsupported(e, "a type witness whose type does not match the inferred instance")
				return bad
			}
			return eVal(valBool(true))
		}
	}
	var pt *check.TypeInfo
	if !t.proof {
		if cr := t.crOf(fd); cr != nil {
			if sym := cr.Symbols[fd]; sym != nil && sym.Type != nil && sym.Type.Kind == check.TkFunc && i < len(sym.Type.Params) {
				if p := sym.Type.Params[i]; p != nil && p.Kind == check.TkSequence {
					if ifd, elem := t.iterableDecl(t.typeOf(e)); elem != nil {
						// a user Iterable class read through `List(T)`: the list of what its
						// `iterator` generator yields
						if core, ok := t.callee(ifd); ok {
							return eCall(core+"'all", []T{t.expr(e)})
						}
					}
					if at := t.typeOf(e); at != nil && at.Kind == check.TkSet && t.keyOrdered(typeArg(at, at.Elem, 0)) {
						// a Set read through Query's `List(T)` parameter: its elements in ascending
						// order, as the list the instance is typed on (R-07-COLL-4)
						if literal, ok := t.literalEnumSetList(e, at); ok {
							return literal
						}
						return eCall(t.setListFn(at, e), []T{t.expr(e)})
					}
					if at := t.typeOf(e); at != nil && at.Kind == check.TkCollection && t.keyOrdered(typeArg(at, at.Key, 0)) {
						// a Map read through `List(T)`: its key-value entries in ascending key order
						var et T
						if t.instSubst != nil {
							if pe := typeArg(p, p.Elem, 0); pe != nil {
								et = t.ty(check.SubstituteInstance(t.cr, pe, t.instSubst), e)
							}
						}
						return eCall(t.mapEntriesFn(at, et, e), []T{t.expr(e)})
					}
				}
			}
		}
	}
	if sym := t.cr.Symbols[fd]; sym != nil && sym.Type != nil && sym.Type.Kind == check.TkFunc && i < len(sym.Type.Params) {
		pt = sym.Type.Params[i]
	} else if cr := t.crOf(fd); !t.proof && cr != nil {
		if sym := cr.Symbols[fd]; sym != nil && sym.Type != nil && sym.Type.Kind == check.TkFunc && i < len(sym.Type.Params) {
			// a function of another unit: its parameter's type is read in its own unit
			pt = sym.Type.Params[i]
		}
	}
	if pt != nil && !t.proof && t.instSubst != nil {
		// a parameter of a generic instance has the type argument in place of the type parameter
		pt = check.SubstituteInstance(t.cr, pt, t.instSubst)
	}
	if pt != nil && !t.proof {
		pt = libraryView(pt)
	}
	if v, ok := t.dslArg(e, pt); ok {
		if cn, ok := t.listRangeConversion(e, pt); ok {
			return eCall(cn, []T{v})
		}
		return v
	}
	if raw, ok := t.runtimeRawAddress(e, pt); ok {
		return raw
	}
	if !t.optPromotion(pt, e) {
		if pt != nil && len(fd.Params) == 1 {
			if arg, ok := t.bindingConversion(e, pt); ok {
				// `f(T(e))` with f's one parameter of type T: binding the argument
				// to the parameter is the conversion's range check (R-02-CONV-2,
				// R-11-PARAM), and nothing is evaluated between the two (finding
				// #814 (b)(ii): the call stays pure)
				return t.expr(arg)
			}
		}
		return t.exprAs(e, pt)
	}
	return promoted(t.promotedOperand(t.operandIn(e, pt), pt, e))
}

// operandIn translates the value checked against T before promotion into @T.
// Numeric literals use the payload format in both translation modes.
func (t *translator) operandIn(e parse.Expr, pt *check.TypeInfo) T {
	if pt != nil && pt.Kind == check.TkRef {
		payload := typeArg(pt, pt.Elem, 0)
		if !t.proof || (kindOf(payload) != nkNone && isNumLit(e)) {
			return t.exprAs(e, payload)
		}
		if tagged, ok := t.memberInjection(e, payload); ok {
			return tagged
		}
	}
	return t.expr(e)
}

// promotedOperand: the operand of a promotion into the `@T` type pt, typed by T when it is
// text-shaped and the operand is an unmodelled value of unknown type (finding #1520).
func (t *translator) promotedOperand(x T, pt *check.TypeInfo, e parse.Expr) T {
	if t.proof && pt != nil && pt.Kind == check.TkRef && textShaped(typeArg(pt, pt.Elem, 0), 0) {
		return t.typedByTarget(x, typeArg(pt, pt.Elem, 0), e)
	}
	return x
}

// promoted: the term of a `T` value bound where `@T` is expected: `some` of
// it (a literal stays a value).
func promoted(x T) T {
	if m, ok := x.(map[string]T); ok {
		if v, ok := m["val"].(map[string]T); ok {
			return eVal(ctor("some", map[string]T{"v": v["v"]}))
		}
	}
	return ePrim("some", x)
}

// promote translates the promotion of e, a `T` value, to the optional
// target `@T` (R-08-PROMOTE-1). The core states every promotion: e is bound
// to a hidden local of type T, which checks it against T as the compiled
// store does (RangeOverflow outside T), and the stored value is the
// primitive `some` of that local. It returns the binding and the value.
func (t *translator) promote(target *check.TypeInfo, e parse.Expr, at parse.Node) ([]T, T) {
	if raw, ok := t.runtimeRawAddress(e, target); ok {
		return nil, raw
	}
	t.fresh++
	tmp := fmt.Sprintf("some__%d", t.fresh)
	pre := seededDecl(tmp, t.ty(typeArg(target, target.Elem, 0), at), t.operandIn(e, target))
	return pre, ePrim("some", eVar(tmp))
}

// seededDecl declares x: ty = e. A List or Set literal with elements that are
// not all literals translates to an `append`/`insert` chain on an empty
// literal, and Lean's `Check` types an empty literal only in check mode
// (`infer` gives it no type). As a declaration it is the empty literal, typed
// by the declaration, then one assignment per element, in element order: the
// same evaluations and the same panics, x not yet readable by any element.
func seededDecl(x string, ty, e T) []T {
	seed, steps := literalChain(e)
	if steps == nil {
		return []T{sDecl(x, ty, e)}
	}
	// the declaration types the empty literal: a seed that is a call of a generated
	// `empty'` function (emptyFn) is that literal here
	if c, ok := seed.(map[string]T); ok {
		if call, ok := c["call"].(map[string]T); ok {
			fnName, _ := call["fn"].(string)
			switch {
			case strings.HasPrefix(fnName, "empty'List'"):
				seed = eVal(valList(nil))
			case strings.HasPrefix(fnName, "empty'Set'"):
				seed = eVal(valSet(nil))
			case strings.HasPrefix(fnName, "empty'Map'"):
				seed = eVal(valMap(nil))
			}
		}
	}
	// A literal first Set member establishes nonemptiness even when
	// the following insertions may be duplicates.
	collectionType, _ := ty.(map[string]T)
	if collectionType["set"] != nil && steps[0].op == "insert" && len(steps[0].rest) == 1 {
		if member, ok := literalVals(steps[0].rest); ok {
			seed = eVal(valSet(member))
			steps = steps[1:]
		}
	}
	out := []T{sDecl(x, ty, seed)}
	for _, st := range steps {
		out = append(out, sAssign(x, ePrim(st.op, append([]T{eVar(x)}, st.rest...)...)))
	}
	return out
}

type chainStep struct {
	op   string
	rest []T
}

// literalChain splits e = op_n(... op_1(seed, a_1) ..., a_n), each op an
// `append` or `insert` and seed an empty List, Set or Map literal, into the
// seed and the steps, innermost first; steps is nil when e is not such a chain.
func literalChain(e T) (T, []chainStep) {
	var rev []chainStep
	cur := e
	for {
		m, ok := cur.(map[string]T)
		if !ok {
			break
		}
		p, ok := m["prim"].(map[string]T)
		if !ok {
			break
		}
		op, _ := p["op"].(string)
		args, _ := p["args"].([]T)
		if (op != "append" && op != "insert") || len(args) < 2 {
			break
		}
		rev = append(rev, chainStep{op, args[1:]})
		cur = args[0]
	}
	if len(rev) == 0 || !emptyCollection(cur) {
		return nil, nil
	}
	steps := make([]chainStep, len(rev))
	for i, st := range rev {
		steps[len(rev)-1-i] = st
	}
	return cur, steps
}

// emptyCollection reports whether e is the literal `[]` of a List, Set or Map.
func emptyCollection(e T) bool {
	m, ok := e.(map[string]T)
	if !ok {
		return false
	}
	if call, ok := m["call"].(map[string]T); ok {
		fnName, _ := call["fn"].(string)
		return strings.HasPrefix(fnName, "empty'List'") || strings.HasPrefix(fnName, "empty'Set'") ||
			strings.HasPrefix(fnName, "empty'Map'")
	}
	v, ok := m["val"].(map[string]T)
	if !ok {
		return false
	}
	w, ok := v["v"].(map[string]T)
	if !ok || len(w) != 1 {
		return false
	}
	for k, c := range w {
		cm, ok := c.(map[string]T)
		if !ok {
			return false
		}
		switch k {
		case "list", "set":
			xs, _ := cm["elems"].([]T)
			return len(xs) == 0
		case "map":
			xs, _ := cm["entries"].([]T)
			return len(xs) == 0
		}
	}
	return false
}

func (t *translator) stmt0(s parse.Stmt) []T {
	if !t.proof {
		if c := loanTopCall(s); c != nil {
			if _, done := t.loanTop[c]; !done {
				if pre, v, ok := t.loanHoist(c); ok {
					if t.loanTop == nil {
						t.loanTop = map[*parse.CallExpr]T{}
					}
					t.loanTop[c] = v
					out := t.stmt1(s)
					delete(t.loanTop, c)
					return append(pre, out...)
				}
			}
		}
	}
	return t.stmt1(s)
}

func (t *translator) stmt1(s parse.Stmt) []T {
	switch x := s.(type) {
	case *parse.TypedVarDecl:
		return t.withRangeSpan(t.varDecl(x, x.Name, x.Init), x, t.symFor(x, x.Name.Name), x.Init)
	case *parse.MutableVarDecl:
		return t.varDecl(x, x.Name, x.Init)
	case *parse.NameBindStmt:
		out := t.bind(x)
		if l, ok := x.LHS.(*parse.IdentExpr); ok && l.Name.Name != "_" {
			if sym := t.cr.Refs[l]; sym != nil && sym.Decl == parse.Node(x) {
				out = t.withRangeSpan(out, x, sym, x.RHS)
			}
		}
		return out
	case *parse.CompoundAssignStmt:
		id, ok := x.LHS.(*parse.IdentExpr)
		ops := map[scan.TokenKind]string{scan.PLUS_EQ: "add", scan.MINUS_EQ: "sub", scan.STAR_EQ: "mul", scan.STARSTAR_EQ: "pow"}
		op, okOp := ops[x.Op]
		if !ok || !okOp || !isIntLike(t.typeOf(x.LHS)) {
			t.unsupported(x, "compound assignment")
			return nil
		}
		cur, rhs := eVar(local(id.Name.Name)), t.expr(x.RHS)
		if op == "pow" {
			// `x **= e` is `x = x ** (e)` (R-01-OP_COMPOUND-6)
			p, ok := t.intPow(nil, x.LHS, x.RHS, cur, rhs)
			if !ok {
				t.unsupported(x, "compound assignment")
				return nil
			}
			return []T{sAssign(local(id.Name.Name), p)}
		}
		return []T{sAssign(local(id.Name.Name), t.compoundModular(x, ePrim(op, cur, rhs)))}
	case *parse.ExprStmt:
		if c, ok := x.Expr.(*parse.CallExpr); ok {
			return t.stmtCall(c)
		}
	case *parse.IfStmt:
		return t.ifStmt(x)
	case *parse.WhileStmt:
		if x.Label.Name != "" {
			t.unsupported(x, "a labelled loop")
		}
		c := t.expr(x.Cond)
		return []T{sWhile(c, t.exprs(x.Invariants), t.loopBody(x.Body, false))}
	case *parse.LoopStmt:
		if x.Label.Name != "" {
			t.unsupported(x, "a labelled loop")
		}
		return []T{sWhile(eVal(valBool(true)), nil, t.loopBody(x.Body, false))}
	case *parse.ForStmt:
		if out, ok := t.forEnum(x); ok {
			return out
		}
		if rg, ok := x.Iter.(*parse.RangeExpr); ok {
			return t.forRange(x, rg, nil)
		}
		if rg, et, ok := t.rangeValueIter(x.Iter); ok {
			return t.forRange(x, rg, et)
		}
		if rg, ok := t.positionsIter(x.Iter); ok && !t.proof {
			// `for i in xs'range`: the positions 1..count(xs), as an Integral
			if sym := t.symFor(x, x.Var.Name); sym != nil {
				if t.posLoopVars == nil {
					t.posLoopVars = map[*check.Symbol]bool{}
				}
				t.posLoopVars[sym] = true
			}
			return t.forRange(x, rg, &check.TypeInfo{Kind: check.TkIntegral})
		}
		return t.forEach(x)
	case *parse.ExitWhenStmt:
		if x.Label.Name != "" {
			t.unsupported(x, "a labelled exit")
		}
		if x.Cond == nil {
			return []T{sExit}
		}
		return []T{sCond(t.expr(x.Cond), []T{sExit}, nil)}
	case *parse.NextWhenStmt:
		var steps []T
		if n := len(t.loops); n > 0 {
			frame := t.loops[n-1]
			if frame.counted && len(frame.advance) == 0 {
				t.unsupported(x, "`next` in a `for` loop (it would skip the increment)")
				return nil
			}
			steps = append(steps, frame.advance...)
		}
		steps = append(steps, sNext)
		if x.Cond == nil {
			return steps
		}
		return []T{sCond(t.expr(x.Cond), steps, nil)}
	case *parse.DestructureStmt:
		return t.destructure(x)
	case *parse.YieldStmt:
		if t.yield != nil {
			return t.yieldStmt(x)
		}
	case *parse.YieldFromStmt:
		if t.yield != nil {
			return t.yieldFrom(x)
		}
	case *parse.ReturnStmt:
		if t.loanRet && !t.loanInRet {
			// the value-returning copy of a function with `mutable` parameters answers the result
			// together with the final values of the lent variables
			t.loanInRet = true
			out := t.stmt0(x)
			t.loanInRet = false
			if len(out) == 0 {
				return out
			}
			last, _ := out[len(out)-1].(map[string]T)
			if r, ok := last["ret"].(map[string]T); ok {
				fnames, es := []string{"r"}, []T{r["e"]}
				fd := t.loanFn
				for _, i := range t.loanMut {
					fnames = append(fnames, fmt.Sprintf("m%d", i))
					es = append(es, eVar(local(fd.Params[i].Name.Name)))
				}
				r["e"] = eRecord(t.loanRec, fnames, es)
			}
			return out
		}
		if t.yield != nil {
			// the end of a yield function: no more elements
			return []T{sRet(eVal(valNone))}
		}
		if !t.proof && t.multi != nil && len(x.Values) == 1 && len(t.multi) > 1 {
			if out, ok := t.returnMultiCall(x); ok {
				return out
			}
		}
		if t.multi != nil && len(x.Values) == len(t.multi) {
			fnames := make([]string, len(x.Values))
			es := make([]T, len(x.Values))
			for i, v := range x.Values {
				fnames[i] = fmt.Sprintf("r%d", i+1)
				es[i] = t.exprAs(v, t.multi[i])
			}
			return []T{sRet(eRecord(t.multiName, fnames, es))}
		}
		switch len(x.Values) {
		case 1:
			if t.retTy != nil && (t.releasable(t.retTy) || !t.proof &&
				(len(t.retTy.Cases) > 0 || t.retTy.Kind == check.TkRef && !t.retTy.RawAddress) &&
				t.holdsReleasable(t.retTy)) {
				return t.returnOwner(x.Values[0], x)
			}
			if t.optPromotion(t.retTy, x.Values[0]) {
				pre, v := t.promote(t.retTy, x.Values[0], x)
				return append(pre, sRet(v))
			}
			if pre, v, ok := t.boundedGrowth(x.Values[0]); ok {
				return append(pre, sRet(v))
			}
			if pre, ok := t.hoistConversion(x.Values[0], x); ok {
				// further hoists, innermost first: a call of a group result nested in
				// another (#1355) is hoisted once its argument is a local
				for i := 0; i < 8; i++ {
					more, ok := t.hoistConversion(x.Values[0], x)
					if !ok {
						break
					}
					pre = append(pre, more...)
				}
				return append(pre, sRet(t.expr(x.Values[0])))
			}
			if rec, ok := t.expandGroupReturn(x.Values[0]); ok {
				return []T{sRet(rec)}
			}
			return []T{sRet(t.exprAs(x.Values[0], t.retTy))}
		case 0:
			t.unsupported(x, "a `return` before the end of a procedure")
			return nil
		}
		t.unsupported(x, "returning several values")
		return nil
	case *parse.PanicStmt:
		if x.LocationID != nil {
			t.unsupported(x, "panic with a location")
		}
		return []T{t.panicStmt(x)}
	case *parse.AssertStmt:
		if t.proof {
			return []T{ctor("assert", map[string]T{"e": t.expr(x.Cond)})}
		}
		// `assert c`: AssertError (a logic panic) when c is false. A loop whose
		// invariant is c and whose body exits is exactly that check
		// (R-10-INVARIANT-2), and the proof layer must discharge it.
		return []T{sWhile(eVal(valBool(true)), []T{t.expr(x.Cond)}, []T{sExit})}
	case *parse.CaseStmt:
		return t.caseStmt(x)
	case *parse.TryStmt:
		return t.tryStmt(x)
	case *parse.WithStmt:
		return t.withStmt(x)
	case *parse.NestedFuncStmt:
		if !t.proof {
			return t.nestedFunc(x)
		}
	}
	t.unsupported(s, "statement %T", s)
	return nil
}

// expandGroupReturn (proof mode, finding #1337, R-11-RET-7): `return s` of a
// group variable `s` whose type is the function's result type is the group
// built from its own fields, `return T(f1 = s.f1, ...)` (a copy `T(from s)`
// is the same record, R-04-TEMPLATE-1), so the proof layer reads every field
// of the result as the field of `s` it copies: a fact about a field, a
// relation between two, a Boolean or enumeration field's value.
func (t *translator) expandGroupReturn(e parse.Expr) (T, bool) {
	if !t.proof {
		return nil, false
	}
	rets := t.curReturns()
	if len(rets) != 1 || rets[0] == nil || rets[0].Kind != check.TkGroup {
		return nil, false
	}
	retTy := rets[0]
	id, ok := e.(*parse.IdentExpr)
	if !ok {
		return nil, false
	}
	if t.returnQuantifiedGroupParameter(retTy, id) {
		return nil, false
	}
	et := t.typeOf(e)
	if et == nil || et.Kind != check.TkGroup {
		return nil, false
	}
	x, ok := t.expr(e).(map[string]T)
	if !ok || x["var"] == nil {
		return nil, false
	}
	ty, ok := t.groupTy(retTy, e).(map[string]T)
	if !ok {
		return nil, false
	}
	if ety, ok := t.groupTy(et, e).(map[string]T); !ok || !reflect.DeepEqual(ety, ty) {
		return nil, false
	}
	r, ok := ty["record"].(map[string]T)
	if !ok {
		return nil, false
	}
	name, _ := r["name"].(string)
	fs, _ := r["fields"].([]T)
	if name == "" || len(fs) == 0 {
		return nil, false
	}
	names := make([]string, len(fs))
	es := make([]T, len(fs))
	for i, f := range fs {
		p, ok := f.([]T)
		if !ok || len(p) != 2 {
			return nil, false
		}
		fn, ok := p[0].(string)
		if !ok {
			return nil, false
		}
		names[i], es[i] = fn, eField(x, fn)
	}
	return eRecord(name, names, es), true
}

// The invariant of an unchanged parameter with a quantified invariant is
// a call fact about the whole group. Keep the variable return when that
// invariant is the only ensure, so the call's argument still denotes the
// same value in the proof.
func (t *translator) returnQuantifiedGroupParameter(ty *check.TypeInfo, id *parse.IdentExpr) bool {
	sym := t.cr.Refs[id]
	if t.curFn == nil || sym == nil || sym.Kind != check.SymParameter || sym.Mutable || sym.Type != ty {
		return false
	}
	group := t.groupDecl(ty)
	if group == nil || len(group.Invariants) != 1 {
		return false
	}
	quantifier, ok := group.Invariants[0].(*parse.CallExpr)
	if !ok || quantifier.Quant == "" {
		return false
	}
	seen := false
	for _, clause := range t.curFn.Ensures {
		if _, none := clause.(*parse.NoneLit); none {
			continue
		}
		call, ok := clause.(*parse.CallExpr)
		if !ok || seen {
			return false
		}
		callee, _ := t.calleeSym(call)
		if callee == nil || callee.Name != parse.GroupInvariantName(group.Name.Name) {
			return false
		}
		seen = true
	}
	return seen
}

// panicStmt: `panic e`. In proof mode an explicit panic of a logic catalogue
// group carries the group (`logic`): R-15-CAT-6 says a logic panic is never
// raised in an accepted program, an explicit one included, so the proof layer
// must prove the statement unreachable. The core has no catalogue panic
// statement (its `panic` raises a user payload), so the execution translation
// keeps the payload form.
func (t *translator) panicStmt(x *parse.PanicStmt) T {
	if id, ok := x.Value.(*parse.IdentExpr); ok && !t.proof {
		if sym := t.cr.Refs[id]; sym != nil {
			if handler, ok := sym.Decl.(*parse.TryStmt); ok && sym.Name == handler.PanicVar.Name {
				t.unsupported(x, "re-raising a caught panic event")
				return nil
			}
		}
	}
	g := check.LogicPanicGroup(t.typeOf(x.Value))
	if c, ok := x.Value.(*parse.CallExpr); ok && g == "" {
		// `Panic.G(...)` / `G(...)` of a catalogue group under `use Panic`
		var name string
		switch f := c.Func.(type) {
		case *parse.MemberExpr:
			if o, ok := f.Object.(*parse.IdentExpr); ok && o.Name.Name == "Panic" {
				name = f.Member.Name
			}
		case *parse.IdentExpr:
			if sym := t.cr.Refs[f]; sym != nil && sym.Kind == check.SymType && sym.Type != nil && sym.Type.Kind == check.TkGroup && sym.Decl == nil {
				name = f.Name.Name
			}
		}
		if check.IsLogicPanicGroup(name) {
			g = name
		} else if name != "" && !t.proof {
			// a resource-class catalogue panic is caught by a handler's group arm (R-15-TRY-3):
			// the core's `raise` of that group (the user-payload form cannot match it)
			if ctor, ok := catalogueCtor[name]; ok && len(c.Args) == 0 {
				return sRaise(ctor)
			}
			t.unsupported(x, "an explicit panic of the catalogue group %s", name)
			return nil
		}
	}
	if g != "" {
		if !t.proof {
			// a logic group is the core's `raise` too: an obligation of the prover (R-15-CAT-6),
			// a panic no handler of a user payload catches
			if ctor, ok := catalogueCtor[g]; ok {
				if c, isCall := x.Value.(*parse.CallExpr); !isCall || len(c.Args) == 0 {
					return sRaise(ctor)
				}
			}
			t.unsupported(x, "an explicit panic of the logic catalogue group %s", g)
			return nil
		}
		// proof mode (finding #910): an obligation the analysis never
		// discharges where it is reached (R-15-CAT-6)
		return sOpaque([]T{t.expr(x.Value), eOpaque(nil, nil, "an explicit panic of a logic catalogue group",
			g+": explicit panic of a logic catalogue group is reachable (R-15-CAT-6)", false)},
			nil, nil, "an explicit panic of a logic catalogue group")[0]
	}
	return ctor("panic", map[string]T{"e": t.expr(x.Value), "record": nil, "site": t.panicSite(x)})
}

type loopFrame struct {
	counted bool
	advance []T // the counted loop's exit test and increment before a next
}

func (t *translator) loopBody(b *parse.Block, isFor bool, advance ...T) []T {
	t.loops = append(t.loops, loopFrame{counted: isFor, advance: advance})
	defer func() { t.loops = t.loops[:len(t.loops)-1] }()
	return t.body(b)
}

func (t *translator) bind(x *parse.NameBindStmt) []T {
	if steps, ok := t.mapOwnerBind(x); ok {
		return steps
	}
	if v, ok := x.LHS.(*parse.IdentExpr); ok {
		if sym := t.cr.Refs[v]; sym != nil {
			if steps, ok := t.plainTake(x, v, x.RHS, sym, sym.Decl == parse.Node(x)); ok {
				return steps
			}
		}
	}
	switch l := x.LHS.(type) {
	case *parse.IdentExpr:
		if l.Name.Name == "_" {
			return t.discard(x)
		}
		sym := t.cr.Refs[l]
		if sym != nil && sym.Decl == parse.Node(x) {
			ti := sym.Type
			if ti == nil {
				ti = t.typeOf(x.RHS)
			}
			if ti == nil || ti.Kind == check.TkIntegral {
				t.unsupported(x, "declaration of %s with no named type", l.Name.Name)
				return nil
			}
			if t.optPromotion(ti, x.RHS) {
				pre, v := t.promote(ti, x.RHS, x)
				return append(pre, sDecl(local(l.Name.Name), t.ty(ti, x), v))
			}
			if pre, v, ok := t.boundedGrowth(x.RHS); ok {
				return append(pre, sDecl(local(l.Name.Name), t.ty(ti, x), v))
			}
			return seededDecl(local(l.Name.Name), t.ty(ti, x), t.exprAs(x.RHS, ti))
		}
		if sym != nil && t.optPromotion(sym.Type, x.RHS) {
			pre, v := t.promote(sym.Type, x.RHS, x)
			return append(pre, sAssign(local(l.Name.Name), v))
		}
		if pre, v, ok := t.boundedGrowth(x.RHS); ok {
			return append(pre, sAssign(local(l.Name.Name), v))
		}
		var rhs T
		if sym != nil {
			rhs = t.exprAs(x.RHS, sym.Type)
		} else {
			rhs = t.expr(x.RHS)
		}
		if payload := t.unionWrites[x]; payload != "" {
			expr, _ := rhs.(map[string]T)
			injection, _ := expr["inject"].(map[string]T)
			tag := t.unionArmTy[payload].Name
			if injection["tag"] != tag {
				t.unsupported(x, "a narrowed assignment without its variant constructor")
				return nil
			}
			return []T{sAssign(payload, injection["payload"]), sAssign(local(l.Name.Name), eInject(tag, eVar(payload)))}
		}
		if seed, _ := literalChain(rhs); seed != nil && sym != nil && sym.Type != nil {
			// the chain is built in a hidden binding typed as the target (see seededDecl)
			t.fresh++
			tmp := fmt.Sprintf("lit__%d", t.fresh)
			return append(seededDecl(tmp, t.ty(sym.Type, x), rhs), sAssign(local(l.Name.Name), eVar(tmp)))
		}
		return []T{sAssign(local(l.Name.Name), rhs)}
	case *parse.IndexExpr:
		var rhs T
		at := t.typeOf(l.Array)
		switch {
		case t.proof && at != nil && at.Kind == check.TkSequence:
			// the stored element is bound to the element type, a `T` for an
			// `@T` element promoted (R-08-PROMOTE-1), as an append's is
			// (finding #2258: a group stored into a List(@G) lost its `@G`)
			rhs = t.exprAs(x.RHS, typeArg(at, at.Elem, 0))
		case at != nil && at.Kind == check.TkSequence:
			rhs = t.promoteOptionalScalar(typeArg(at, at.Elem, 0), x.RHS)
		case !t.proof && at != nil && at.Kind == check.TkCollection && check.IsBounded(at):
			vt := typeArg(at, at.Value, 1)
			if t.optPromotion(vt, x.RHS) {
				rhs = promoted(t.operandIn(x.RHS, vt))
			} else {
				rhs = t.exprAs(x.RHS, vt)
			}
		}
		if rhs == nil {
			rhs = t.expr(x.RHS)
		}
		if root, v, ok := t.storeInto(l, rhs); ok {
			return []T{sAssign(local(root), v)}
		}
		t.unsupported(x, "assignment to a subscript of a non-List variable")
		return nil
	}
	t.unsupported(x, "assignment to %T", x.LHS)
	return nil
}

// storeInto: the root variable and its new value once `lhs = rhs` is stored, where lhs is a chain of
// subscripts over a local variable (`xs[i] = v`, `xss[i][j] = v`, `m[k] = v`, `ms[i][k] = v`): each
// level rebuilds its container, `update(c, i, ...)` of a List and `insert(c, k, ...)` of a Map
// (`m[k] = v` is `m = put(m, k, v)`, R-07-COLL-3). A bounded Map checks
// the size of the result before replacing its binding (R-17-BOUNDED-3).
func (t *translator) storeInto(lhs parse.Expr, rhs T) (string, T, bool) {
	switch l := lhs.(type) {
	case *parse.IdentExpr:
		return l.Name.Name, rhs, true
	case *parse.IndexExpr:
		if _, isRange := l.Index.(*parse.RangeExpr); isRange {
			return "", nil, false
		}
		at := t.typeOf(l.Array)
		var op string
		switch {
		case at == nil:
			return "", nil, false
		case at.Kind == check.TkSequence:
			op = "update"
		case !t.proof && at.Kind == check.TkCollection:
			t.ty(at, l) // the key needs a core order
			op = "insert"
		default:
			return "", nil, false
		}
		if at.Kind == check.TkCollection && check.IsBounded(at) {
			key := t.exprAs(l.Index, typeArg(at, at.Key, 0))
			value := ePrim(op, t.expr(l.Array), key, rhs)
			return t.storeInto(l.Array, eCall(t.boundedCheckFn(at, l), []T{value}))
		}
		return t.storeInto(l.Array, ePrim(op, t.expr(l.Array), t.expr(l.Index), rhs))
	}
	return "", nil, false
}

// discard translates `_ = e` (R-01-DISCARD-2): `_` is not a variable, so
// this is no assignment. e's evaluation stays (it may panic); its value is
// bound to a hidden name nothing reads, as `say(e)` as a statement is. A
// simple e is dropped: evaluating it can neither panic nor change anything.
func (t *translator) discard(x *parse.NameBindStmt) []T {
	if simple(x.RHS) {
		// Translated only for its diagnostics: a simple expression may
		// still name something the core cannot express (a package constant,
		// whose read runs its initialiser and may panic).
		t.expr(x.RHS)
		return nil
	}
	ti := t.typeOf(x.RHS)
	if ti == nil || (t.proof && ti.Kind == check.TkIntegral) || ti.Kind == check.TkBad || ti.Kind == check.TkUnit {
		t.unsupported(x, "a discard `_ = e` of an expression with no named type")
		return nil
	}
	t.fresh++
	return []T{sDecl(fmt.Sprintf("discard__%d", t.fresh), t.ty(ti, x), t.expr(x.RHS))}
}

// stmtCall: a call as a statement — a loan call of a user function, or a
// collection operation on a lent variable rebinding it (rationale 27 §4,
// "s[i] = x, collection operations").
func (t *translator) stmtCall(c *parse.CallExpr) []T {
	c = t.asFunctionCall(c)
	// `say(e)` as a statement: e's evaluation stays (it may panic), its
	// value is bound to a hidden name nothing reads; a simple e is dropped.
	if arg, ok := t.sayArg(c); ok {
		t.lostOut = true
		if simple(arg) {
			t.expr(arg) // for its diagnostics only, as in discard
			return nil
		}
		if t.quietFmt(arg) {
			for _, part := range arg.(*parse.StringLiteral).Parts {
				if part.IsExpr {
					t.expr(part.Expr) // for its diagnostics only
				}
			}
			return nil
		}
		ti := t.typeOf(arg)
		if ti == nil || ti.Kind == check.TkIntegral || ti.Kind == check.TkBad {
			t.unsupported(c, "`say` of an expression with no named type, as a statement")
			return nil
		}
		t.fresh++
		return []T{sDecl(fmt.Sprintf("say__%d", t.fresh), t.ty(ti, c), t.expr(arg))}
	}
	if out, ok := t.releaseCall(c); ok {
		return out
	}
	sym, name := t.calleeSym(c)
	if t.parseCall(c, sym, name) {
		return nil
	}
	if v, res, ok := t.taskStep(c, name); ok {
		t.fresh++
		return []T{sDecl(fmt.Sprintf("slot__%d", t.fresh), res, v)}
	}
	if t.isPrintLine(c, sym, name) && len(c.Args) == 1 && c.Args[0].Name.Name == "" && !c.Args[0].Mutable {
		// Io.print_line(s) (#520): one step of the output gateway, its
		// answer bound to a hidden name nothing reads; the run's output is
		// the gateway log (rationale 27 §8).
		if ti := t.typeOf(c.Args[0].Value); (ti == nil || !check.IsText(ti)) && !t.toStringCall(c.Args[0].Value) {
			t.unsupported(c, "Io.print_line of a non-String argument")
			return nil
		}
		t.printed = true
		t.fresh++
		return []T{sDecl(fmt.Sprintf("out__%d", t.fresh), "boolean", eGateway(gwPrintLine, t.expr(c.Args[0].Value)))}
	}
	if sym != nil && !t.isQueryCount(sym) {
		if fd := declFn(sym); fd != nil {
			if core, ok := t.callee(fd); ok {
				args, ok := t.orderArgs(c, fd.Params)
				if !ok {
					return nil
				}
				if !t.proof && t.reordered(c, t.sourcePerm(c)) {
					t.unsupported(c, "named arguments out of parameter order with an argument that may have an effect, in a statement call (R-11-ARGORDER-1)")
					return nil
				}
				core = t.instanceOf(fd, sym, c, args, core)
				var as []T
				for i, a := range args {
					if a.Mutable {
						id, ok := a.Value.(*parse.IdentExpr)
						if !ok {
							t.unsupported(c, "a `mutable` argument that is not a variable")
							return nil
						}
						as = append(as, argLoan(local(id.Name.Name)))
					} else {
						as = append(as, argValue(t.argExpr(fd, i, a.Value)))
					}
				}
				for _, v := range t.capArgs(fd) {
					as = append([]T{argValue(v)}, as...)
				}
				return []T{sLoanCall(core, as)}
			}
		}
	}
	if !t.proof && procedureValueType(t.calledValueType(c.Func)) {
		if v, ok := t.callValue(c); ok {
			if isBad(v) {
				return nil
			}
			t.fresh++
			return []T{sDecl(fmt.Sprintf("procedure__%d", t.fresh), procedureUnitType(), v)}
		}
	}
	ops := map[string]string{"append": "append", "insert": "insert", "remove": "remove"}
	if op, ok := ops[name]; ok && len(c.Args) >= 2 && c.Args[0].Mutable {
		id, ok := c.Args[0].Value.(*parse.IdentExpr)
		if ok {
			es := []T{eVar(local(id.Name.Name))}
			for _, a := range c.Args[1:] {
				if a.Mutable || a.Name.Name != "" {
					t.unsupported(c, "a named or `mutable` argument to %s", name)
					return nil
				}
				if ct := t.typeOf(c.Args[0].Value); t.proof && op == "append" && ct != nil {
					// an `@T` element is promoted (R-08-PROMOTE-1, finding #910)
					es = append(es, t.exprAs(a.Value, typeArg(ct, ct.Elem, 0)))
					continue
				}
				es = append(es, t.expr(a.Value))
			}
			if op == "append" && len(es) == 2 && t.textAndCodePoint(t.typeOf(c.Args[0].Value), t.typeOf(c.Args[1].Value)) {
				return []T{sAssign(local(id.Name.Name), ePrim("concat", es[0], t.cpText(es[1])))}
			}
			return []T{sAssign(local(id.Name.Name), ePrim(op, es...))}
		}
	}
	if v, ok := t.slotCall(c, sym); ok {
		t.fresh++
		return []T{sDecl(fmt.Sprintf("slot__%d", t.fresh), t.slotRes, v)}
	}
	if v, res, ok := t.taskStep(c, name); ok {
		t.fresh++
		return []T{sDecl(fmt.Sprintf("slot__%d", t.fresh), res, v)}
	}
	t.unsupported(c, "a call of %s as a statement (library, gateway or function value)", name)
	return nil
}

// isPrintLine: c calls the standard library's Io.print_line (standard_source/Io).
func (t *translator) isPrintLine(c *parse.CallExpr, sym *check.Symbol, name string) bool {
	if name == gwPrintLine {
		return true
	}
	if name != "print_line" {
		return false
	}
	if sym != nil {
		if sym.Kind != check.SymFunction {
			return false
		}
		if sym.File != nil {
			return filepath.Base(filepath.Dir(sym.File.Name)) == "Io"
		}
	}
	m, ok := c.Func.(*parse.MemberExpr)
	if !ok {
		return false
	}
	pkg, ok := m.Object.(*parse.IdentExpr)
	if !ok || pkg.Name.Name != "Io" {
		return false
	}
	if sym != nil {
		return true
	}
	// An imported gateway can publish a signature without a declaration
	// that the run-mode translator can call as a Brava body.
	ns := t.cr.Refs[pkg]
	if ns == nil || !ns.Imported || ns.Members == nil {
		return false
	}
	members := ns.Members.Symbols[name]
	return len(members) == 1 && members[0] != nil && members[0].Kind == check.SymFunction
}

// simple: an expression that can be evaluated twice without changing the
// run — no calls, no subscripts, nothing that can panic.
func simple(e parse.Expr) bool {
	switch x := e.(type) {
	case *parse.IntLiteral, *parse.IdentExpr, *parse.BoolLit, *parse.AttrExpr:
		return true
	case *parse.UnaryExpr:
		return simple(x.X)
	case *parse.BinaryExpr:
		switch x.Op {
		case scan.PLUS, scan.MINUS, scan.STAR:
			return simple(x.Left) && simple(x.Right)
		}
	}
	return false
}

// quietFmt: a string literal, or an f-string whose interpolations are
// simple and not `delta`-typed (formatting a `delta` can raise
// ConversionOverflow), so evaluating it can neither panic nor change
// anything — a `say` of it as a statement can be dropped.
func (t *translator) quietFmt(e parse.Expr) bool {
	s, ok := e.(*parse.StringLiteral)
	if !ok {
		return false
	}
	for _, p := range s.Parts {
		if !p.IsExpr {
			continue
		}
		if !simple(p.Expr) {
			return false
		}
		if ti := t.typeOf(p.Expr); ti == nil || ti.Kind == check.TkDecimal || ti.Kind == check.TkBad {
			return false
		}
	}
	return true
}

// forRange translates `for i in lo..hi [step k]` (rationale 27 §4: "while
// from 'first up, or from 'last down for a negative step"):
//
//	if lo <= hi
//	    i: T = lo               (hi for a negative step)
//	    while true
//	        body
//	        if hi - k < i exit  (i < lo + k going down)
//	        i = i + k           (i - k going down)
//
// The exit test comes before the increment, so `i` never leaves lo..hi and a
// loop up to T'last raises no RangeOverflow.
//
// A bound that is a conversion `T(e)` of a simple `e` to a range type, or a
// bound `r'first` / `r'last` of a range value (rangeValueIter), is evaluated
// once before the loop, as Brava evaluates the range: `lo__N: T = T(e)`
// (finding #880), so the trip count of R-10-INVARIANT-1 is taken over the
// ranges of the bounds.
// elem: the range type a `T'range` or `Range(T)` iteration (rangeValueIter)
// takes its values from.
func (t *translator) forRange(x *parse.ForStmt, rg *parse.RangeExpr, elem *check.TypeInfo) []T {
	if x.Var2.Name != "" || x.Label.Name != "" {
		t.unsupported(x, "`for` over anything but an integer range")
		return nil
	}
	var pre []T
	var snapshot [2]T
	stableListSnapshot := false
	if !t.proof {
		lo, loAttr := rg.Low.(*parse.AttrExpr)
		hi, hiAttr := rg.High.(*parse.AttrExpr)
		if loAttr && hiAttr && lo.Attr.Name == "first" && hi.Attr.Name == "last" && lo.X == hi.X {
			rt := t.typeOf(lo.X)
			switch {
			case check.IsRangeValue(rt) && t.loopEnds[lo] && t.loopEnds[hi]:
				t.fresh++
				name := fmt.Sprintf("range__%d", t.fresh)
				pre = append(pre, sDecl(name, t.rangeValueTy(rt, lo), t.expr(lo.X)))
				snapshot = [2]T{eField(eVar(name), "lo"), eField(eVar(name), "hi")}
			case rt != nil && rt.Kind == check.TkSequence && !check.IsBounded(rt):
				t.fresh++
				name := fmt.Sprintf("length__%d", t.fresh)
				pre = append(pre, sDecl(name, tyIntegral, ePrim("count", t.expr(lo.X))))
				snapshot = [2]T{eVal(valInt(big.NewInt(1))), eVar(name)}
				if list, ok := lo.X.(*parse.IdentExpr); ok {
					stableListSnapshot = writesOnlyElements(list.Name.Name, x.Body)
				}
			}
		}
	}
	direct := map[string]bool{} // a bound read in place, not hoisted
	hoisted := map[string]bool{} // proof mode: a bound bound to a fresh local, never assigned
	stableSavedCount := map[string]bool{}
	bound := func(e parse.Expr, tag string) (T, bool) {
		if snapshot[0] != nil {
			if tag == "lo" {
				return snapshot[0], true
			}
			return snapshot[1], true
		}
		if (simple(e) && !t.rangeValueBound(e)) || (t.proof && t.isArgsCountCall(e)) {
			direct[tag] = true
			return t.expr(e), true
		}
		if v, ok := t.countOfVar(e); ok && (!assignsIn(v, x.Body) || writesOnlyElements(v, x.Body)) {
			// `count(xs)` of a list the body does not assign, or writes only
			// element by element (`xs[i] = v` keeps its length): read at each
			// test, it is the value the bound took on entry
			direct[tag] = true
			return t.expr(e), true
		}
		if !t.proof {
			// a bound that is a call or a subscript is evaluated once, before the loop, as the
			// range is (R-10-RANGE-1): bound to a local of its type, an integer
			// intermediate to an unbounded integer
			var bty T = tyIntegral
			if bt := t.typeOf(e); bt != nil && (bt.Kind == check.TkRange || bt.Kind == check.TkByte) {
				bty = t.ty(bt, x)
			}
			t.fresh++
			name := fmt.Sprintf("%s__%d", tag, t.fresh)
			value := t.expr(e)
			pre = append(pre, sDecl(name, bty, value))
			if v, ok := coreCountVariable(value); ok {
				stableSavedCount[tag] = writesOnlyElements(v, x.Body)
			}
			return eVar(name), true
		}
		var bty T
		if t.hoistedBound(e) {
			bt := t.typeOf(e)
			if a, ok := e.(*parse.AttrExpr); ok && t.rangeValueBound(e) {
				bt = t.typeOf(a.X).Elem
			}
			bty = t.ty(bt, x)
		} else if bt := t.typeOf(e); isIntLike(bt) && !t.rangeValueBound(e) {
			// any other integer bound (`f() - 1`, finding #2266) is
			// evaluated once, before the loop (the range is one value, R-10-LOOP-2), as the run
			// translation above does: bound to a local, an unbounded
			// integer, since an intermediate (`f() - 1`) need not lie in its
			// operands' type; the interval of its initialiser is the local's
			bty = tyIntegral
		} else {
			return nil, false
		}
		t.fresh++
		name := fmt.Sprintf("%s__%d", tag, t.fresh)
		pre = append(pre, sDecl(name, bty, t.expr(e)))
		hoisted[tag] = true
		return eVar(name), true
	}
	lo, ok1 := bound(rg.Low, "lo")
	hi, ok2 := bound(rg.High, "hi")
	if !ok1 || !ok2 {
		t.unsupported(x, "`for` range bounds with calls or subscripts")
		return nil
	}
	k, down, ok := literalLoopStep(x.Step)
	if !ok && !t.proof {
		// A checked, constant conversion to a word range can supply a full-width step.
		if call, isCall := x.Step.(*parse.CallExpr); isCall && len(call.Args) == 1 && positionalArgs(call) {
			if sym := t.typeSymOf(call.Func); sym != nil && check.IsWord(sym.Type) {
				if count, known := litIntTerm(t.expr(call.Args[0].Value)); known {
					lo, hi := check.WordBounds(sym.Type)
					if count.IsUint64() && count.Sign() > 0 && count.Uint64() >= lo && count.Uint64() <= hi {
						k, ok = count, true
					}
				}
			}
		}
	}
	if !ok {
		t.unsupported(x, "a `step` that is not a non-zero integer literal")
		return nil
	}
	var vt T
	startFits := false // vt holds every value of the lower bound
	sym := t.symFor(x, x.Var.Name)
	switch {
	case !t.proof && check.IsWord(elem):
		vt = t.wordRangeTy(elem)
	case sym != nil && sym.Type != nil && sym.Type.Kind == check.TkRange:
		vt = t.ty(sym.Type, x)
	case elem != nil:
		vt = t.ty(elem, x)
	case isIntLike(t.typeOf(rg.Low)) && t.typeOf(rg.Low).Kind == check.TkRange:
		vt = t.ty(t.typeOf(rg.Low), x)
	default:
		// the variable takes values lo..hi only (the loop is entered when
		// lo <= hi, and the exit test runs before each step), so an
		// anonymous range from the bounds' static intervals holds it
		lo, _, ok1 := t.staticItv(rg.Low)
		_, hi, ok2 := t.staticItv(rg.High)
		switch {
		case ok1 && ok2:
			if _, h1, _ := t.staticItv(rg.Low); h1.Cmp(hi) > 0 {
				hi = h1
			}
			vt = tyRange("", lo, hi) // anonymous: fits every integer type
			startFits = true
		case isIntLike(t.typeOf(rg.Low)) && isIntLike(t.typeOf(rg.High)):
			// a bound of unknown static interval (`i + 1` of an Integral
			// loop variable): the variable is an Integral, held between
			// the bounds by the invariants below
			vt = tyIntegral
			startFits = true
		default:
			t.unsupported(x, "a `for` variable with no named range type")
			return nil
		}
	}
	i := local(x.Var.Name)
	// The exit test `hi - i < k` is written `hi - k < i` (going down,
	// `i - lo < k` as `i < lo + k`): the same test on the core's unbounded
	// integers, with i alone on one side so the interval analysis can narrow
	// it, and prove the increment stays in lo..hi.
	kv := eVal(valInt(k))
	start, done, step := lo, ePrim("lt", ePrim("sub", hi, kv), eVar(i)), ePrim("add", eVar(i), kv)
	if down {
		start, done, step = hi, ePrim("lt", eVar(i), ePrim("add", lo, kv)), ePrim("sub", eVar(i), kv)
	}
	advance := []T{sCond(done, []T{sExit}, nil), sAssign(i, step)}
	var onNext []T
	if !t.proof {
		onNext = advance
	}
	body := append(t.loopBody(x.Body, true, onNext...), advance...)
	// The variable stays between the bounds at every head
	// (R-10-INVARIANT-1): `lo <= i` and `i <= hi`, invariants of the loop
	// the analysis proves like written ones (on entry from the start value
	// and lo <= hi, after an iteration from the failed exit test and the
	// step), so the body knows them. A saved collection count remains valid when the
	// body preserves the collection's length. Other bounds read in place must also
	// stay stable through the body.
	var invs []T
	if stableListSnapshot || stableSavedCount["lo"] || hoisted["lo"] || direct["lo"] && (t.stableIn(rg.Low, x.Body) || (t.proof && t.isArgsCountCall(rg.Low))) {
		invs = append(invs, ePrim("le", lo, eVar(i)))
	}
	if stableListSnapshot || stableSavedCount["hi"] || hoisted["hi"] || direct["hi"] && (t.stableIn(rg.High, x.Body) || t.lengthStableIn(rg.High, x.Body) || (t.proof && t.isArgsCountCall(rg.High))) {
		invs = append(invs, ePrim("le", eVar(i), hi))
	}
	invs = append(invs, t.exprs(x.Invariants)...)
	// a literal lower bound takes the shape below (`if lo <= hi`), whose scope pop
	// eliminates the counter before the branches' facts are joined (finding #1358)
	_, litLow := rg.Low.(*parse.IntLiteral)
	if t.proof && !down && startFits && !litLow {
		// the variable is declared at its start, then the loop entered when
		// it is at most hi: the same evaluations, the entry test on the
		// variable itself (so `i <= hi` holds on entry from that one fact,
		// whatever lo is); the outer `if TRUE` scopes the variable
		return append(pre, sCond(eVal(valBool(true)), []T{sDecl(i, vt, start),
			sCond(ePrim("le", eVar(i), hi), []T{sWhile(eVal(valBool(true)), invs, body)}, nil)}, nil))
	}
	return append(pre, sCond(ePrim("le", lo, hi),
		[]T{sDecl(i, vt, start), sWhile(eVal(valBool(true)), invs, body)}, nil))
}

// coreCountVariable recognizes the emitted count primitive on a variable.
func coreCountVariable(term T) (string, bool) {
	e, _ := term.(map[string]T)
	p, _ := e["prim"].(map[string]T)
	args, _ := p["args"].([]T)
	if p["op"] != "count" || len(args) != 1 {
		return "", false
	}
	a, _ := args[0].(map[string]T)
	v, _ := a["var"].(map[string]T)
	name, ok := v["x"].(string)
	return name, ok
}

// lengthStableIn: e is `count(xs)` of a list the block b writes only element
// by element, so its length, and the bound, stay.
func (t *translator) lengthStableIn(e parse.Expr, b *parse.Block) bool {
	v, ok := t.countOfVar(e)
	return ok && writesOnlyElements(v, b)
}

// writesOnlyElements: every write of the block b to the variable name is an
// element write `name[i] = v` (`name[i][j] = v`, `name[i] op= v`), which keeps
// its length; no whole assignment, destructuring, loan or method call.
func writesOnlyElements(name string, b *parse.Block) bool {
	if b == nil {
		return true
	}
	ok := true
	isName := func(e parse.Expr) bool {
		id, isID := e.(*parse.IdentExpr)
		return isID && local(id.Name.Name) == local(name)
	}
	elemWrite := func(lhs parse.Expr) bool {
		ix, isIx := lhs.(*parse.IndexExpr)
		return isIx && ix.Via == "" && local(rootIdent(lhs)) == local(name)
	}
	parse.Walk(b, func(n parse.Node) {
		switch x := n.(type) {
		case *parse.NameBindStmt:
			if local(rootIdent(x.LHS)) == local(name) && !elemWrite(x.LHS) {
				ok = false
			}
		case *parse.CompoundAssignStmt:
			if local(rootIdent(x.LHS)) == local(name) && !elemWrite(x.LHS) {
				ok = false
			}
		case *parse.DestructureStmt:
			for _, id := range x.Names {
				if local(id.Name) == local(name) {
					ok = false
				}
			}
		case *parse.CallExpr:
			for _, a := range x.Args {
				if a.Mutable && local(rootIdent(a.Value)) == local(name) {
					ok = false
				}
			}
			if m, isM := x.Func.(*parse.MemberExpr); isM && isName(m.Object) {
				ok = false
			}
		}
	})
	return ok
}

// stableIn: e reads no variable the block b assigns (a hoisted bound reads
// none: its temporary is not assigned).
func (t *translator) stableIn(e parse.Expr, b *parse.Block) bool {
	ok := true
	parse.Walk(e, func(n parse.Node) {
		if id, isID := n.(*parse.IdentExpr); isID {
			if sym := t.cr.Refs[id]; sym != nil && (sym.Kind == check.SymVariable || sym.Kind == check.SymParameter) && assignsIn(id.Name.Name, b) {
				ok = false
			}
		}
	})
	return ok
}

// rangeValueIter: `for i in T'range` over an integer range type T without
// holes is `for i in T'first..T'last`; `for i in r` over a value r of type
// `Range(T)` (R-09-RANGE-1, T an integer range without holes) is
// `for i in r'first..r'last`, its bounds values of T (finding #880). The
// iteration visits the range's values in ascending order (R-09-RANGE-6).
func (t *translator) rangeValueIter(e parse.Expr) (*parse.RangeExpr, *check.TypeInfo, bool) {
	bounds := func(x parse.Expr) *parse.RangeExpr {
		at := func(name string) *parse.AttrExpr {
			return &parse.AttrExpr{X: x, Attr: parse.Ident{Name: name}}
		}
		lo, hi := at("first"), at("last")
		if t.loopEnds == nil {
			t.loopEnds = map[*parse.AttrExpr]bool{}
		}
		t.loopEnds[lo], t.loopEnds[hi] = true, true
		return &parse.RangeExpr{Low: lo, High: hi}
	}
	if a, ok := e.(*parse.AttrExpr); ok && a.Attr.Name == "range" {
		if id, ok := a.X.(*parse.IdentExpr); ok {
			if sym := t.cr.Refs[id]; sym != nil && sym.Kind == check.SymType && sym.Type != nil &&
				sym.Type.Kind == check.TkRange && sym.Type.Elem == nil && t.holeFree(sym.Type, e) {
				return bounds(a.X), sym.Type, true
			}
		}
	}
	if rt := t.typeOf(e); rt != nil && rt.Kind == check.TkRange && isIntLike(rt.Elem) &&
		(t.holeFree(rt.Elem, e) || !t.proof && check.IsWord(rt.Elem)) {
		if t.proof && !simple(e) {
			return nil, nil, false
		}
		return bounds(e), rt.Elem, true
	}
	return nil, nil, false
}

// positionsIter translates the positions of an unbounded List or String.
// forRange snapshots the source length before entering the loop.
func (t *translator) positionsIter(e parse.Expr) (*parse.RangeExpr, bool) {
	a, ok := e.(*parse.AttrExpr)
	if !ok || a.Attr.Name != "range" {
		return nil, false
	}
	if id, ok := a.X.(*parse.IdentExpr); ok {
		if sym := t.cr.Refs[id]; sym != nil && sym.Kind == check.SymType {
			return nil, false
		}
	}
	if at := t.typeOf(a.X); at == nil || at.Kind != check.TkSequence || check.IsBounded(at) {
		return nil, false
	}
	return &parse.RangeExpr{Low: &parse.AttrExpr{X: a.X, Attr: parse.Ident{Name: "first"}},
		High: &parse.AttrExpr{X: a.X, Attr: parse.Ident{Name: "last"}}}, true
}

// holeFree: an integer range type whose core type has no `except` holes.
func (t *translator) holeFree(ti *check.TypeInfo, at parse.Node) bool {
	before := t.unsup
	ty := t.ty(ti, at)
	t.unsup = before
	return isScalarRangeTy(ty) && ty.(map[string]T)["range"] != nil
}

// rangeValueBound: a bound `r'first` / `r'last` that rangeValueIter made of
// a range value (not of a type, whose bounds are literals).
func (t *translator) rangeValueBound(e parse.Expr) bool {
	a, ok := e.(*parse.AttrExpr)
	if !ok || (a.Attr.Name != "first" && a.Attr.Name != "last") {
		return false
	}
	if id, ok := a.X.(*parse.IdentExpr); ok {
		if sym := t.cr.Refs[id]; sym != nil && sym.Kind == check.SymType {
			return false
		}
	}
	rt := t.typeOf(a.X)
	return rt != nil && rt.Kind == check.TkRange && rt.Elem != nil
}

// hoistedBound: a `for` range bound evaluated once before the loop: a range
// value's bound, or (proof mode) a conversion `T(e)` of a simple e to an
// integer range type.
func (t *translator) hoistedBound(e parse.Expr) bool {
	if t.rangeValueBound(e) {
		return t.proof
	}
	c, ok := e.(*parse.CallExpr)
	if !ok || !t.proof || len(c.Args) != 1 || c.Args[0].Name.Name != "" || c.Args[0].Mutable || !simple(c.Args[0].Value) {
		return false
	}
	id, ok := c.Func.(*parse.IdentExpr)
	if !ok {
		return false
	}
	sym := t.cr.Refs[id]
	ti := t.typeOf(c)
	return sym != nil && sym.Kind == check.SymType && ti != nil && ti.Kind == check.TkRange && ti.Elem == nil
}

// forEach translates `for x in xs` over a List, Set or Map (R-10-LOOP-4: a
// hidden `mutable` iterator, `while`, a loaned `next`), counted (finding #483):
//
//	src__N: C = xs
//	it__N: Iterator(T) = iterOf(src__N)
//	item__N: @T = NONE
//	if 1 <= count(src__N)
//	    k__N: 1..MAX_LENGTH = 1
//	    while true
//	        call next'N(mutable it__N, mutable item__N)
//	        case item__N
//	        when NONE => panic        (never: the iterator has count(src__N) elements)
//	        when x => body           (for k, v in m: entry__N, then k and v)
//	        if count(src__N) - 1 < k__N exit
//	        k__N = k__N + 1
//
// The hidden counter is the trip count of R-10-INVARIANT-1: the loop leaves by
// its test after exactly count(src__N) iterations, the shape of a counted range
// `for` (forRange), so the proof layer bounds the body's accumulators by the
// bounds it knows of the collection's count (a `require count(c) <= N` or
// `>= M`, else 0..MAX_LENGTH). The iterator yields every element before the
// counter runs out, so the `NONE` arm is unreachable; it is a panic, not an
// `exit`, because the loop then leaves by its test alone. A body with a `next`
// of this loop (which would skip the counter) keeps the uncounted form
//
//	it__N: Iterator(T) = iterOf(xs)
//	item__N: @T = NONE
//	while true
//	    call next'N(mutable it__N, mutable item__N)
//	    case item__N
//	    when NONE => exit
//	    when x => body
//
// with the generated loan target
//
//	function next'N(mutable it: Iterator(T), mutable item: @T) is
//	    item = iterNext(it)
//	    it = iterAdvance(it)
//
// The core's loans are statements, so the spec's `item: @T = next(mutable
// hidden)` lends `item__N` too; a `'` is never in a Brava identifier. A loan
// outside every `try` leaves its variables live, so `Check` accepts the loop
// (finding #482), and T5 relates it to its de-loaned form.
// A Set or Map iterates in ascending order (R-07-COLL-4), a Map by its
// key-value entries (R-17-MAP-9). A core `next` in the body reruns the loop
// head, which advances the iterator, so the body is an ordinary loop body.
func (t *translator) forEach(x *parse.ForStmt) []T {
	if out, ok := t.yieldFor(x); ok {
		return out
	}
	if x.Label.Name != "" || x.Step != nil {
		t.unsupported(x, "a labelled `for`, or a `step` over a collection")
		return nil
	}
	it := t.typeOf(x.Iter)
	if it != nil && it.Kind == check.TkClass {
		if out, ok := t.forUserIterator(x, it); ok {
			return out
		}
	}
	if out, ok := t.forIterableClass(x, it); ok {
		return out
	}
	mapSource, entry := t.mapIterable(it)
	if entry != nil {
		it = mapSource
	} else if elem := t.yieldIterableElem(it); elem != nil {
		return t.forYieldIterable(x, it, elem)
	}
	if it == nil || (it.Kind != check.TkSequence && it.Kind != check.TkSet && it.Kind != check.TkCollection) {
		t.unsupported(x, "`for` over anything but an integer range, a List, a Set, a Map or a String")
		return nil
	}
	isMap := it.Kind == check.TkCollection
	if (isMap && entry == nil) != (x.Var2.Name != "") {
		t.unsupported(x, "a `for` over a Map needs two variables, over a List or Set one")
		return nil
	}
	if !t.proof && it.Kind == check.TkSequence && x.Var2.Name == "" && typeArg(it, it.Elem, 0) == nil {
		// The checker can leave a List literal and its loop variable untyped.
		// Use the text element type or the numeric type fixed by the first element.
		if c, ok := x.Iter.(*parse.CallExpr); ok && len(c.Args) > 0 {
			var et *check.TypeInfo
			same := true
			for _, a := range c.Args {
				if a.Name.Name != "" || a.Mutable || a.KeyExpr != nil {
					same = false
					break
				}
				if kindOf(et) != nkNone && isNumLit(a.Value) {
					continue // the literal takes the established element type
				}
				at := t.typeOf(a.Value)
				if et == nil && at != nil && (check.IsText(at) || kindOf(at) != nkNone) {
					et = at
				} else if at == nil || (et != at && !(check.IsText(et) && check.IsText(at))) {
					same = false
					break
				}
			}
			if sym := t.symFor(x, x.Var.Name); same && et != nil && sym != nil {
				cp := *it
				cp.Elem = et
				cp.Params = []*check.TypeInfo{et}
				it = &cp
				if t.litCtx == nil {
					t.litCtx = map[parse.Expr]*check.TypeInfo{}
				}
				t.litCtx[c] = it
				defer delete(t.litCtx, c)
				parse.Walk(x.Body, func(n parse.Node) {
					if id, ok := n.(*parse.IdentExpr); ok && t.cr.Refs[id] == sym {
						t.litCtx[id] = et
					}
				})
			}
		}
	}
	t.ty(it, x) // the collection must translate: a Set element or Map key needs a core order
	var et, kt, vt T
	switch {
	case it.Kind == check.TkSequence, it.Kind == check.TkSet:
		et = t.ty(typeArg(it, it.Elem, 0), x)
	default:
		kt, vt = t.ty(typeArg(it, it.Key, 0), x), t.ty(typeArg(it, it.Value, 1), x)
		et = tyEntry(kt, vt)
	}
	t.fresh++
	n := t.fresh
	itName, item := fmt.Sprintf("it__%d", n), fmt.Sprintf("item__%d", n)
	src := t.expr(x.Iter)
	if entry != nil {
		src = eField(src, "source")
	}
	body := t.loopBody(x.Body, false)
	binder := local(x.Var.Name)
	arm := body
	if t.proof && !isMap && check.IsText(typeArg(it, it.Elem, 0)) {
		// a text element is declared in its type at the top of the element arm, marked
		// as text (`cpList`): the analysis knows its elements `CodePoint`s even when
		// the source is one it does not model (finding #1520)
		binder = fmt.Sprintf("elem__%d", n)
		arm = append([]T{sDecl(local(x.Var.Name), et, ePrim("cpList", eVar(binder)))}, body...)
	} else if !isMap && (isScalarRangeTy(et) || isScalarRecordTy(et)) {
		// the loop variable is declared in its element type at the top of the
		// element arm (`when elem__N => x: T = elem__N`): the binding conforms
		// it, so the trip-count rule knows `t = t + x` steps by T's range
		// (R-10-INVARIANT-1, Lean `declTops`, finding #876); a record of scalar
		// fields is declared the same way, so a field read `t = t + x.f` steps by
		// the field's range (finding #1329, Tokeneer P9)
		binder = fmt.Sprintf("elem__%d", n)
		arm = append([]T{sDecl(local(x.Var.Name), et, eVar(binder))}, body...)
	}
	if entry != nil {
		binder = fmt.Sprintf("entry__%d", n)
		fields := []string{"key", "value"}
		name := t.nameOf(entry)
		if !t.plainGroup(entry) {
			name = t.classRecordName(entry)
		}
		record := eRecord(name, fields, []T{eField(eVar(binder), "key"), eField(eVar(binder), "value")})
		arm = append([]T{sDecl(local(x.Var.Name), t.ty(entry, x), record)}, body...)
	} else if isMap {
		binder = fmt.Sprintf("entry__%d", n)
		arm = append([]T{
			sDecl(local(x.Var.Name), kt, eField(eVar(binder), "key")),
			sDecl(local(x.Var2.Name), vt, eField(eVar(binder), "value"))}, body...)
	}
	next := fmt.Sprintf("next'%d", n)
	t.gen = append(t.gen, fn(next,
		[]T{param("it", tyIter(et), true), param("item", tyOpt(et), true)}, nil, nil, nil,
		[]T{sAssign("item", ePrim("iterNext", eVar("it"))),
			sAssign("it", ePrim("iterAdvance", eVar("it")))}))
	if entry != nil || hasNext(arm) {
		loop := sWhile(eVal(valBool(true)), t.exprs(x.Invariants), []T{
			sLoanCall(next, []T{argLoan(itName), argLoan(item)}),
			sCase(eVar(item), []T{patNone, patSome(binder)}, [][]T{{sExit}, arm})})
		return []T{sDecl(itName, tyIter(et), ePrim("iterOf", src)), sDecl(item, tyOpt(et), eVal(valNone)), loop}
	}
	srcName, k := fmt.Sprintf("src__%d", n), fmt.Sprintf("k__%d", n)
	// A parameter that is not `mutable` keeps its value: the loop counts and
	// iterates it directly, so the proof layer sees which collection it is
	// and takes the trip count from that parameter's `require` alone
	// (R-10-INVARIANT-1). Anything else is copied first, as the iteration
	// sees its value at the loop's start.
	direct := false
	if id, ok := x.Iter.(*parse.IdentExpr); ok && entry == nil {
		if sym := t.cr.Refs[id]; sym != nil && sym.Kind == check.SymParameter && t.fixedParams[id.Name.Name] {
			direct = true
			srcName = local(id.Name.Name)
		}
	}
	one := eVal(valInt(big.NewInt(1)))
	count := ePrim("count", eVar(srcName))
	// The run counter only controls termination. Its increment does not
	// bind a collection position or a source-level count.
	counterTy := tyIntegral
	if t.proof {
		maxLength := new(big.Int).Lsh(big.NewInt(1), 32) // MAX_LENGTH, R-07-COLL-6
		counterTy = tyRange("", big.NewInt(1), maxLength)
	}
	// the arm of an ended iterator is unreachable (the count test below leaves first). In the run
	// mode its `panic` names the record `'ended`, which signals the resource panic
	// AllocationFailure and carries no effect of its own (rationale 27 section 8, "Effects of the
	// lowered `for`"): a bare payload would make the function `panics other`, and no closure of it
	// could be made at a type that says `panics none` (R-11-FNTYPE-2)
	ended := sPanic(eVal(valStr("for: the iterator ended before its count")))
	if !t.proof {
		ended = ctor("panic", map[string]T{"e": eVal(valStr("for: the iterator ended before its count")), "record": "'ended"})
	}
	loopBody := []T{
		sLoanCall(next, []T{argLoan(itName), argLoan(item)}),
		sCase(eVar(item), []T{patNone, patSome(binder)},
			[][]T{{ended}, arm}),
		sCond(ePrim("lt", ePrim("sub", count, one), eVar(k)), []T{sExit}, nil)}
	if !direct && check.IsBounded(it) {
		// A bounded source (BoundedList(T, N), BoundedSet, BoundedMap,
		// BoundedString) holds at most N elements (R-17-BOUNDED-2: every
		// growth is checked against the capacity, R-17-BOUNDED-3), so the
		// loop is counted by N (R-10-INVARIANT-1; Lean `forEachSpec`, its
		// bounded form): after the count test, a pass that reaches k = N
		// panics (none does: the count test has left by then), and the
		// counted test is `N - 1 < k`, never true past that panic. A
		// parameter that is not `mutable` keeps the plain form: its
		// `count(p) <= N` is a `require` (boundedParamFacts), which the
		// rule reads already.
		capm1 := eVal(valInt(big.NewInt(it.BoundedCap - 1)))
		loopBody = append(loopBody,
			sCond(ePrim("lt", capm1, eVar(k)),
				[]T{sPanic(eVal(valStr("for: a bounded collection holds more than its capacity")))}, nil),
			sCond(ePrim("lt", capm1, eVar(k)), []T{sExit}, nil))
	}
	loopBody = append(loopBody, sAssign(k, ePrim("add", eVar(k), one)))
	if endsTerminal(arm) {
		// the body always leaves the loop (`return`, `panic`): the counting steps after the
		// `case` could not be reached (Check: unreachable statement)
		loopBody = loopBody[:2]
	}
	loop := sWhile(eVal(valBool(true)), t.exprs(x.Invariants), loopBody)
	out := []T{sDecl(itName, tyIter(et), ePrim("iterOf", eVar(srcName))),
		sDecl(item, tyOpt(et), eVal(valNone)),
		sCond(ePrim("le", one, count),
			[]T{sDecl(k, counterTy, one), loop}, nil)}
	if !direct {
		out = append([]T{sDecl(srcName, t.ty(it, x), src)}, out...)
	}
	return out
}

// hasNext reports whether a translated block has a `next` of the loop it is
// the body of: outside every nested `while`, which catches its own.
func hasNext(b []T) bool {
	for _, s := range b {
		if s == sNext {
			return true
		}
		m, ok := s.(map[string]T)
		if !ok {
			continue
		}
		if c, ok := m["cond"].(map[string]T); ok {
			if hasNext(c["thenBranch"].([]T)) || hasNext(c["elseBranch"].([]T)) {
				return true
			}
		}
		if c, ok := m["case"].(map[string]T); ok {
			for _, a := range c["arms"].([]T) {
				if hasNext(a.([]T)[1].([]T)) {
					return true
				}
			}
		}
	}
	return false
}

// local is the core name of a user variable or parameter. A Brava
// identifier is letters and digits with single underscores between them
// (R-01-UNDERSCORE-1), so a name ending in `_` is never a user's; the core
// reserves `result` for a function's result (`ensure`, and the loan rewrite
// of T5: Deloan.lean, `NameOK`), so a user's `result` becomes `result_`.
func local(x string) string {
	if x == "result" {
		return "result_"
	}
	return x
}

// countOfVar: e is `count(v)` of a List, String, Set or Map variable v.
func (t *translator) countOfVar(e parse.Expr) (string, bool) {
	c, ok := e.(*parse.CallExpr)
	if !ok || !t.proof || len(c.Args) != 1 || c.Args[0].Name.Name != "" || c.Args[0].Mutable {
		return "", false
	}
	if f, ok := c.Func.(*parse.IdentExpr); !ok || f.Name.Name != "count" {
		return "", false
	}
	id, ok := c.Args[0].Value.(*parse.IdentExpr)
	if !ok {
		return "", false
	}
	sym := t.cr.Refs[id]
	if sym == nil || (sym.Kind != check.SymVariable && sym.Kind != check.SymParameter) {
		return "", false
	}
	switch at := t.typeOf(id); {
	case at == nil:
		return "", false
	case at.Kind == check.TkSequence, at.Kind == check.TkSet, at.Kind == check.TkCollection:
		return id.Name.Name, true
	}
	return "", false
}

// staticItv: the interval an integer expression of literals, variables of
// integer range types and `+ - *` lies in, from the declared types alone (a
// `for` variable's anonymous range, forRange).
func (t *translator) staticItv(e parse.Expr) (*big.Int, *big.Int, bool) {
	if n, ok := intLit(e); ok {
		return n, new(big.Int).Set(n), true
	}
	if _, ok := t.countOfVar(e); ok {
		return big.NewInt(0), new(big.Int).Lsh(big.NewInt(1), 32), true // 0..MAX_LENGTH
	}
	switch x := e.(type) {
	case *parse.IdentExpr:
		ti := t.typeOf(x)
		if ti == nil {
			return nil, nil, false
		}
		switch ti.Kind {
		case check.TkByte:
			return big.NewInt(0), big.NewInt(255), true
		case check.TkRange:
			if ti.BoundsUnresolved() {
				return nil, nil, false
			}
			return big.NewInt(ti.Low), big.NewInt(ti.High), true
		}
	case *parse.UnaryExpr:
		if x.Op == scan.MINUS {
			if lo, hi, ok := t.staticItv(x.X); ok {
				return new(big.Int).Neg(hi), new(big.Int).Neg(lo), true
			}
		}
	case *parse.BinaryExpr:
		al, ah, ok1 := t.staticItv(x.Left)
		bl, bh, ok2 := t.staticItv(x.Right)
		if !ok1 || !ok2 {
			return nil, nil, false
		}
		switch x.Op {
		case scan.PLUS:
			return new(big.Int).Add(al, bl), new(big.Int).Add(ah, bh), true
		case scan.MINUS:
			return new(big.Int).Sub(al, bh), new(big.Int).Sub(ah, bl), true
		case scan.STAR:
			cs := []*big.Int{new(big.Int).Mul(al, bl), new(big.Int).Mul(al, bh), new(big.Int).Mul(ah, bl), new(big.Int).Mul(ah, bh)}
			lo, hi := cs[0], cs[0]
			for _, c := range cs[1:] {
				if c.Cmp(lo) < 0 {
					lo = c
				}
				if c.Cmp(hi) > 0 {
					hi = c
				}
			}
			return lo, hi, true
		}
	}
	return nil, nil, false
}

func intLit(e parse.Expr) (*big.Int, bool) {
	neg := false
	if u, ok := e.(*parse.UnaryExpr); ok && u.Op == scan.MINUS {
		neg, e = true, u.X
	}
	lit, ok := e.(*parse.IntLiteral)
	if !ok {
		return nil, false
	}
	n, ok := parseInt(lit.Text)
	if ok && neg {
		n.Neg(n)
	}
	return n, ok
}

func (t *translator) caseStmt(x *parse.CaseStmt) []T {
	if r, ok := t.unionCase(x); ok {
		return r
	}
	st := t.typeOf(x.Subject)
	if st != nil && st.Kind == check.TkEnum && !st.EnumSubset {
		enum := t.nameOf(st)
		bodies := make([][]T, len(st.EnumNames))
		set := make([]bool, len(st.EnumNames))
		for _, w := range x.Whens {
			b := t.body(w.Body)
			if w.Pattern.Others {
				for k := range bodies {
					if !set[k] {
						bodies[k], set[k] = b, true
					}
				}
				continue
			}
			if w.Pattern.TypeName != nil {
				t.unsupported(x, "a type pattern")
				return nil
			}
			for _, v := range w.Pattern.Values {
				var lo, hi int
				if r, ok := v.(*parse.RangeExpr); ok {
					lo, hi = t.enumOrdinal(r.Low, st), t.enumOrdinal(r.High, st)
				} else {
					lo = t.enumOrdinal(v, st)
					hi = lo
				}
				if lo < 0 || hi < lo {
					t.unsupported(v, "a `when` choice without literal bounds of %s", enum)
					return nil
				}
				for k := lo; k <= hi; k++ {
					bodies[k], set[k] = b, true
				}
			}
		}
		var pats []T
		var bs [][]T
		for k := range bodies {
			if !set[k] {
				t.unsupported(x, "a non-exhaustive case")
				return nil
			}
			pats = append(pats, patLit(enum, k))
			bs = append(bs, bodies[k])
		}
		return []T{sCase(t.expr(x.Subject), pats, bs)}
	}
	// Scalar subject: an if-chain, which evaluates the subject once per test.
	var pre []T
	subj := func() T { return t.expr(x.Subject) }
	if !simple(x.Subject) {
		st := t.typeOf(x.Subject)
		if t.proof || st == nil {
			t.unsupported(x, "a case over a non-enumeration subject that is not a simple expression")
			return nil
		}
		// the subject is evaluated once, before the tests
		t.fresh++
		tmp := fmt.Sprintf("subject__%d", t.fresh)
		pre = []T{sDecl(tmp, t.ty(st, x), subj())}
		subj = func() T { return eVar(tmp) }
	}
	var els []T
	for i := len(x.Whens) - 1; i >= 0; i-- {
		w := x.Whens[i]
		b := t.body(w.Body)
		if w.Pattern.Others {
			els = b
			continue
		}
		if i == len(x.Whens)-1 && els == nil && !t.proof && w.Pattern.TypeName == nil {
			// a `case` is exhaustive (§6, checked): the last arm runs when no earlier one did, so a
			// function that returns in every arm of a case over a range ends in a return
			els = b
			continue
		}
		if w.Pattern.TypeName != nil {
			t.unsupported(x, "a type pattern")
			return nil
		}
		var test T
		for _, v := range w.Pattern.Values {
			var c T
			if r, ok := v.(*parse.RangeExpr); ok {
				c = ePrim("and", ePrim("le", t.expr(r.Low), subj()), ePrim("le", subj(), t.expr(r.High)))
			} else {
				c = ePrim("eq", subj(), t.expr(v))
			}
			if test == nil {
				test = c
			} else {
				test = ePrim("or", test, c)
			}
		}
		els = []T{sCond(test, b, els)}
	}
	if pre != nil {
		return append(pre, els...)
	}
	return els
}

func (t *translator) enumOrdinal(v parse.Expr, enum *check.TypeInfo) int {
	if sl, isLit := v.(*parse.StringLiteral); isLit && !sl.IsFmt && !sl.IsTriple && len(sl.Text) >= 2 && !enum.EnumSubset && len(enum.EnumGlyphs) == len(enum.EnumNames) {
		// a `when "A"` of a glyph enumeration names the member with that glyph (R-02-GLYPH-4)
		for k, g := range enum.EnumGlyphs {
			if g != "" && g == sl.Text[1:len(sl.Text)-1] {
				return k
			}
		}
		return -1
	}
	var name string
	switch x := v.(type) {
	case *parse.IdentExpr:
		name = x.Name.Name
		if s := t.cr.Refs[x]; s != nil {
			name = s.Name
		}
	case *parse.MemberExpr:
		// `Day.Monday`: the member of the enumeration the subject names
		obj, ok := x.Object.(*parse.IdentExpr)
		if !ok || t.cr.Refs[obj] == nil || t.cr.Refs[obj].Kind != check.SymType || t.cr.Refs[obj].Type == nil ||
			t.nameOf(t.cr.Refs[obj].Type) != t.nameOf(enum) {
			return -1
		}
		name = x.Member.Name
	default:
		return -1
	}
	for k, n := range enum.EnumNames {
		if n == name {
			return k
		}
	}
	return -1
}

// exprs translates each expression (a loop's `invariant` clauses).
func (t *translator) exprs(es []parse.Expr) []T {
	var out []T
	for _, e := range es {
		out = append(out, t.expr(e))
	}
	return out
}

// tryStmt: `try … when panic(e) …` (R-15-TRY-1..4) is the core's `try`.
// A handler without a `case` is one `others` arm; a `case e is` handler
// gives one arm per `when`: a catalogue group (Core.lean `Catch.group`),
// a payload group by its record name (`Catch.payload`), or `others`. Each
// arm binds e. The core catches only resource-class groups and user
// payloads (`catches`; R-15-TRY-4: a logic panic is never caught).
func (t *translator) tryStmt(x *parse.TryStmt) []T {
	observe, unsupported := t.panicObservation(x)
	if x.InfoVar.Name != "" && (t.proof || unsupported) {
		t.unsupported(x, "a `when panic(e, info)` handler (PanicInfo)")
		return nil
	}
	e := local(x.PanicVar.Name)
	cs, before := t.handlerDispatch(x)
	if !t.proof && !hasOthersCatch(cs) && t.raisesAny(x.Body, map[*parse.FunctionDecl]bool{}) {
		// the core requires the handlers of a `try` to cover every catchable panic its body can
		// raise (R-15-TRY-3, Lean `tryCovers`); a call through a function value that `panics any`
		// can raise any panic, which only `when others` covers (R-15-TRY-4)
		t.unsupported(x, "a `try` whose body calls through a function value that `panics any`, with no `when others` handler (bounded analysis: R-15-TRY-3)")
		return nil
	}
	body := t.body(x.Body)
	if observe && !t.proof {
		if t.panicViews == nil {
			t.panicViews = make(map[*parse.TryStmt]string)
		}
		t.panicViews[x] = t.binder("panic_view")
		defer delete(t.panicViews, x)
	}
	var hs []T
	prefix := t.block(before)
	if cs == nil {
		hs = append(hs, t.panicArm(x, "others", e, nil, t.body(x.Handler)))
	} else {
		id, ok := cs.Subject.(*parse.IdentExpr)
		if !ok || id.Name.Name != x.PanicVar.Name {
			t.unsupported(x, "a handler `case` over anything but the panic value")
			return nil
		}
		binder := t.cr.Refs[id]
		for _, w := range cs.Whens {
			switch {
			case w.Pattern.Others:
				hs = append(hs, t.panicArm(x, "others", e, nil, append(append([]T(nil), prefix...), t.body(w.Body)...)))
			case w.Pattern.TypeName != nil:
				nt, ok := w.Pattern.TypeName.(*parse.NamedType)
				if !ok || len(nt.Name) == 0 {
					t.unsupported(x, "a handler `when` of a type that is not named")
					return nil
				}
				if arm := t.catchOf(x, nt.Name[len(nt.Name)-1].Name, binder, e, prefix, w.Body); arm != nil {
					hs = append(hs, arm)
				}
			default:
				// `when G1, G2`: group names parsed as values.
				for _, v := range w.Pattern.Values {
					var name string
					switch g := v.(type) {
					case *parse.IdentExpr:
						name = g.Name.Name
					case *parse.MemberExpr:
						name = g.Member.Name
					}
					if arm := t.catchOf(x, name, binder, e, prefix, w.Body); arm != nil {
						hs = append(hs, arm)
					}
				}
			}
		}
	}
	return []T{ctor("try", map[string]T{"body": list(body), "handlers": list(hs)})}
}

// panicInfoBinder returns the handler that declares this PanicInfo identifier.
func (t *translator) panicInfoBinder(id *parse.IdentExpr) *parse.TryStmt {
	sym := t.cr.Refs[id]
	if sym == nil {
		return nil
	}
	stmt, ok := sym.Decl.(*parse.TryStmt)
	if ok && stmt.InfoVar.Name == sym.Name {
		return stmt
	}
	return nil
}

// catalogueCtor: the Core.lean `Catalogue` constructor of each group name
// (R-15-CAT-1).
var catalogueCtor = map[string]string{
	"RangeOverflow": "rangeOverflow", "DivisionByZero": "divisionByZero",
	"IndexOutOfRange": "indexOutOfRange", "EmptyCollection": "emptyCollection",
	"StepZero": "stepZero", "AssertError": "assertError",
	"AllocationFailure": "allocationFailure", "StackExhausted": "stackExhausted",
	"DuplicateKey": "duplicateKey", "ForeignFault": "foreignFault",
}

// catchOf translates one nominal catch arm and its optional checked payload view.
func (t *translator) catchOf(at *parse.TryStmt, name string, binder *check.Symbol, e string, prefix []T, b *parse.Block) T {
	prepend := func(body []T) []T { return append(append([]T(nil), prefix...), body...) }
	if g, ok := catalogueCtor[name]; ok {
		return t.panicArm(at, ctor("group", map[string]T{"g": g}), e, tyRecord(name, nil, nil), prepend(t.body(b)))
	}
	for ti, n := range t.typeName {
		if n != name || ti.Kind != check.TkGroup || !t.declared[ti] {
			continue
		}
		rn := t.nameOf(ti)
		reads := false
		if binder != nil && !t.proof {
			presence := make(map[*parse.IdentExpr]bool)
			parse.Walk(b, func(n parse.Node) {
				switch x := n.(type) {
				case *parse.ExistenceExpr:
					if id, ok := x.X.(*parse.IdentExpr); ok && t.panicPayloadView(id) != "" {
						presence[id] = true
					}
				case *parse.IdentExpr:
					reads = reads || t.cr.Refs[x] == binder && !presence[x]
				}
			})
		}
		if !reads {
			return t.panicArm(at, ctor("payload", map[string]T{"recordName": rn}), e, nil, prepend(t.body(b)))
		}

		mt, _ := t.ty(ti, at).(map[string]T)
		rt, ok := mt["record"].(map[string]T)
		if !ok {
			t.unsupported(at, "a caught payload view of %s without a concrete record layout", name)
			return nil
		}
		if t.catchTypes == nil {
			t.catchTypes = make(map[*check.Symbol]*check.TypeInfo)
		}
		saved := t.catchTypes[binder]
		t.catchTypes[binder] = ti
		arm := t.body(b)
		if saved == nil {
			delete(t.catchTypes, binder)
		} else {
			t.catchTypes[binder] = saved
		}
		view := t.binder("caught_payload")
		checked := sCase(eVar(view), []T{patSome(e), patNone}, [][]T{arm, {sRaise("foreignFault")}})
		catch := ctor("typedPayload", map[string]T{"recordName": rn, "fields": rt["fields"]})
		return t.panicArm(at, catch, view, tyOpt(mt), prepend([]T{checked}))
	}
	t.unsupported(at, "a handler `when` of %s (not a catalogue group or a declared payload group)", name)
	return nil
}

// isScalarRangeTy reports whether a core type is an integer range without
// excluded values or a bounded decimal: a scalar the analysis knows by its
// declared range (Lean `topOf`), which `forEach` declares its loop variable in.
func isScalarRangeTy(t T) bool {
	m, ok := t.(map[string]T)
	if !ok {
		return false
	}
	if r, ok := m["range"].(map[string]T); ok {
		ex, _ := r["except"].([]T)
		return len(ex) == 0
	}
	_, ok = m["decimal"]
	return ok
}

// isScalarRecordTy: a record type whose fields are all Boolean, enumeration or
// scalar ranges (no exceptions).
func isScalarRecordTy(t T) bool {
	m, ok := t.(map[string]T)
	if !ok {
		return false
	}
	r, ok := m["record"].(map[string]T)
	if !ok {
		return false
	}
	fs, _ := r["fields"].([]T)
	if len(fs) == 0 {
		return false
	}
	for _, f := range fs {
		p, ok := f.([]T)
		if !ok || len(p) != 2 {
			return false
		}
		if s, ok := p[1].(string); ok && s == "boolean" {
			continue
		}
		if fm, ok := p[1].(map[string]T); ok {
			if _, isEnum := fm["enum"]; isEnum {
				continue
			}
		}
		if !isScalarRangeTy(p[1]) {
			return false
		}
	}
	return true
}

// typeLabel names a type for a diagnostic.
func typeLabel(cr *check.CheckResult, ti *check.TypeInfo) string {
	if ti == nil {
		return "<unknown>"
	}
	return fmt.Sprintf("%v/%s", ti.Kind, check.DisplayName(cr, ti))
}

func argLabel(t *translator, c *parse.CallExpr) string {
	if len(c.Args) == 0 {
		return "none"
	}
	return typeLabel(t.cr, t.typeOf(c.Args[0].Value))
}

// textFn: the generated function that formats a value as its default string
// (R-17-FORMAT-4), made once. The core has no text primitive, so each is
// ordinary core code:
//
//	text'int(v: Integral) return String   decimal digits of |v|, then `-` if v < 0
//	text'bool(b: Boolean) return String   "TRUE" / "FALSE"
//	text'E(e: E) return String            the literal's name, for an enumeration E
func (t *translator) textFn(kind string, ti *check.TypeInfo, at parse.Node) string {
	name := "text'" + kind
	if kind == "enum" {
		name = "text'" + t.nameOf(ti)
	}
	if t.genDone[name] {
		return name
	}
	t.genDone[name] = true
	str := func(v string) T { return t.textLit(v) }
	switch kind {
	case "bool":
		t.gen = append(t.gen, fn(name, []T{param("b", tyBoolean, false)}, tyString, nil, nil, []T{
			sCond(eVar("b"), []T{sRet(str("TRUE"))}, []T{sRet(str("FALSE"))})}))
	case "enum":
		var body []T
		for k, lit := range ti.EnumNames {
			if k < len(ti.EnumGlyphs) && ti.EnumGlyphs[k] != "" {
				// formatted as text, a glyph variant appears as its glyph (R-02-GLYPH-7)
				lit = ti.EnumGlyphs[k]
			}
			body = append(body, sCond(ePrim("eq", eVar("e"), eVal(valLit(t.nameOf(ti), k))), []T{sRet(str(lit))}, nil))
		}
		body = append(body, sRet(str("")))
		t.gen = append(t.gen, fn(name, []T{param("e", t.ty(ti, at), false)}, tyString, nil, nil, body))
	default:
		n := func(k int64) T { return eVal(valInt(big.NewInt(k))) }
		// Keep the actual digit literal in each concatenation.
		put := func(k int64) T {
			return sAssign("s", ePrim("concat", str(fmt.Sprint(k)), eVar("s")))
		}
		digit := []T{put(9)}
		for k := int64(8); k >= 0; k-- {
			digit = []T{sCond(ePrim("eq", eVar("d"), n(k)), []T{put(k)}, digit)}
		}
		step := []T{sDecl("d", tyIntegral, ePrim("rem", eVar("m"), n(10)))}
		step = append(step, digit...)
		step = append(step,
			sAssign("m", ePrim("quot", eVar("m"), n(10))),
			sCond(ePrim("eq", eVar("m"), n(0)), []T{sExit}, nil),
		)
		body := []T{
			sDecl("s", tyString, str("")),
			sDecl("m", tyIntegral, eVar("v")),
			sCond(ePrim("lt", eVar("v"), n(0)), []T{sAssign("m", ePrim("sub", n(0), eVar("v")))}, nil),
			sWhile(eVal(valBool(true)), nil, step),
			sCond(ePrim("lt", eVar("v"), n(0)), []T{sAssign("s", ePrim("concat", str("-"), eVar("s")))}, nil),
			sRet(eVar("s")),
		}
		t.gen = append(t.gen, fn(name, []T{param("v", tyIntegral, false)}, tyString, nil, nil, body))
	}
	return name
}

// destructure translates `a, b = f(x)` (or the declaring form `q: T, r: T = f(x)`)
// of a function with several results: the call's record is bound to a hidden
// local, and each target reads its field (a declaration binds it, so the
// target's own range check applies; `_` reads nothing).
func (t *translator) destructure(x *parse.DestructureStmt) []T {
	c, ok := x.RHS.(*parse.CallExpr)
	if !ok {
		t.unsupported(x, "a destructuring of something other than a call")
		return nil
	}
	sym, _ := t.calleeSym(c)
	if sym == nil || sym.Type == nil || sym.Type.Kind != check.TkFunc || len(sym.Type.Returns) != len(x.Names) {
		t.unsupported(x, "a destructuring of a call that does not return %d values", len(x.Names))
		return nil
	}
	fd := declFn(sym)
	retName := ""
	if fd != nil {
		retName = "Ret'" + fd.Name.Name
	} else if ef, ok := sym.Decl.(*parse.ExternalFunction); ok && !t.proof {
		retName = "Ret'" + t.gatewayNameOf(ef) // the record of a gateway binding's results (gateway_ext.go)
	}
	if retName == "" {
		t.unsupported(x, "a destructuring of a library or gateway call")
		return nil
	}
	if t.proof && !t.multiResults(fd, sym.Type) {
		// the callee's several results are no record here (finding #815): the
		// destructuring is outside the proof fragment, read as opaque
		t.unsupported(x, "a destructuring of a call with several results (proof mode)")
		return nil
	}
	// proof mode: each name binds its result as a declaration or an
	// assignment does, so a target narrower than the result's type is an
	// obligation (R-00-VERIFY-4 item 1, finding #2095; it was read as
	// opaque, taking the name at its declared type, finding #815)
	slot := fd != nil && fd.Body == nil && (fd.IsExternal || fd.IsSeparate) && !t.proof
	savedSubst := t.subst
	defer func() { t.subst = savedSubst }()
	if slot {
		// a slot with several results (`channel()`): a generic one is instantiated at the targets'
		// declared types
		sub := map[string]*check.TypeInfo{}
		for i, r := range sym.Type.Returns {
			if i < len(x.Types) && x.Types[i] != nil {
				if tt := t.cr.TypeOf[x.Types[i]]; tt != nil {
					if s, ok := check.CallTypeArgsResult(nil, []*check.TypeInfo{r}, nil, tt); ok {
						for k, v := range s {
							sub[k] = v
						}
					}
				}
			}
		}
		if len(sub) > 0 {
			t.slotSubst = sub
			defer func() { t.slotSubst = nil }()
			t.subst = sub
		}
	}
	call := t.expr(c)
	// a generic callee's results are its instance's: the type arguments the
	// call fixes replace its type parameters (`both(Big(1), Big(2))` returns
	// two Bigs), so each name binds a value of the instance's result type
	rets := sym.Type.Returns
	if fd != nil && !slot && hasTypeParam(sym.Type, map[*check.TypeInfo]bool{}) {
		args := make([]parse.Expr, len(c.Args))
		for i, a := range c.Args {
			args[i] = a.Value
		}
		if sub, _, ok := t.callTypeArgs(fd, c, args); ok && len(sub) > 0 {
			rets = make([]*check.TypeInfo, len(sym.Type.Returns))
			for i, r := range sym.Type.Returns {
				rets[i] = check.SubstituteInstance(t.cr, r, sub)
			}
		}
	}
	fnames := make([]string, len(x.Names))
	ftys := make([]T, len(x.Names))
	for i, r := range rets {
		fnames[i] = fmt.Sprintf("r%d", i+1)
		ftys[i] = t.ty(r, x)
	}
	if slot {
		retName = slotRetName(fd.Name.Name, ftys)
	}
	t.fresh++
	tmp := fmt.Sprintf("destr__%d", t.fresh)
	out := []T{sDecl(tmp, tyRecord(retName, fnames, ftys), call)}
	for i, id := range x.Names {
		if id.Name == "_" {
			continue
		}
		field := eField(eVar(tmp), fnames[i])
		tsym := t.symFor(x, id.Name)
		typed := i < len(x.Types) && x.Types[i] != nil
		if tsym != nil && tsym.Type != nil && (tsym.Decl == parse.Node(x) || typed) {
			out = append(out, sDecl(local(id.Name), t.ty(tsym.Type, x), field))
		} else if typed {
			out = append(out, sDecl(local(id.Name), t.ty(rets[i], x), field))
		} else {
			if !t.localNamed(id.Name) {
				t.unsupported(x, "a destructuring target %s that names no local (it is the name of a function)", id.Name)
				return nil
			}
			out = append(out, sAssign(local(id.Name), field))
		}
	}
	return out
}

// equalityKey: e is a value of a class that defines `equality_key`, which the derived
// `==` compares instead of the fields (R-06-HASH-3, #605); the core's `eq` is structural.
// It returns the core function of the key.
func (t *translator) equalityKey(e parse.Expr) (string, bool) {
	ti := t.typeOf(e)
	if ti == nil || ti.Kind != check.TkClass {
		return "", false
	}
	for fd := range t.fnName {
		if fd.Name.Name != "equality_key" || len(fd.Params) != 1 {
			continue
		}
		if sym := t.cr.Symbols[fd]; sym != nil && sym.Type != nil && len(sym.Type.Params) == 1 && sym.Type.Params[0] == ti {
			return t.callee(fd)
		}
	}
	// a class that gives only `order_key` has its `==` derived from it too (§6.4.2)
	for fd := range t.fnName {
		if fd.Name.Name != "order_key" || len(fd.Params) != 1 {
			continue
		}
		if sym := t.cr.Symbols[fd]; sym != nil && sym.Type != nil && len(sym.Type.Params) == 1 && sym.Type.Params[0] == ti {
			if hasEqKey := func() bool {
				for g := range t.fnName {
					if g.Name.Name == "equality_key" {
						if gs := t.cr.Symbols[g]; gs != nil && gs.Type != nil && len(gs.Type.Params) == 1 && gs.Type.Params[0] == ti {
							return true
						}
					}
				}
				return false
			}(); !hasEqKey {
				return t.callee(fd)
			}
		}
	}
	return "", false
}

// argsMatch: each argument has the kind of its parameter's type. The checker
// can resolve `to_string(s)` to a prelude overload that the translation, which
// finds a callee by its name, would read as the user's function of that name.
func (t *translator) argsMatch(fd *parse.FunctionDecl, args []parse.Argument) bool {
	sym := t.cr.Symbols[fd]
	if sym == nil || sym.Type == nil || sym.Type.Kind != check.TkFunc || len(sym.Type.Params) != len(args) {
		return true
	}
	for i, a := range args {
		pt, at := sym.Type.Params[i], t.typeOf(a.Value)
		if pt == nil || at == nil || pt.Kind == check.TkBad || at.Kind == check.TkBad {
			continue
		}
		// a coarse kind: strings, Booleans, classes, groups, enumerations and the
		// integer types; anything else (unions, optionals, parameters) converts
		kind := func(ti *check.TypeInfo) int {
			switch {
			case isIntLike(ti):
				return 1
			case check.IsText(ti):
				return 2
			case ti.Kind == check.TkBoolean:
				return 3
			case ti.Kind == check.TkClass && (ti.ClassName == "List" || ti.ClassName == "Set" || ti.ClassName == "Map") && len(ti.Params) > 0:
				// the library's own `class List(T)` names the built-in collection (R-17-COLL-3)
				return 0
			case ti.Kind == check.TkClass:
				return 4
			case ti.Kind == check.TkGroup:
				return 5
			case ti.Kind == check.TkEnum:
				return 6
			}
			return 0
		}
		if kp, ka := kind(pt), kind(at); kp != 0 && ka != 0 && kp != ka {
			return false
		}
	}
	return true
}

// localNamed: some variable or parameter of the unit is called name.
func (t *translator) localNamed(name string) bool {
	for _, sc := range t.cr.Scopes {
		for _, s := range sc.Symbols[name] {
			if s != nil && (s.Kind == check.SymVariable || s.Kind == check.SymParameter) {
				return true
			}
		}
	}
	return false
}

// textAndCodePoint: (proof mode) `lt` is a String and `et` a code point.
func (t *translator) textAndCodePoint(lt, et *check.TypeInfo) bool {
	return lt != nil && et != nil && lt.Kind == check.TkSequence && check.IsText(lt) &&
		et.Kind == check.TkChar
}

// cpText: the one-character text of the code point e, marked as text (`cpList`): the core
// evaluation checks e a valid code point, and the analysis knows the element a `CodePoint`
// whatever interval or unknown value e has (finding #1520).
func (t *translator) cpText(e T) T {
	if literal, ok := e.(map[string]T); ok && literal["val"] != nil {
		if n, ok := litIntTerm(e); ok && n.IsUint64() && n.Uint64() <= utf8.MaxRune && utf8.ValidRune(rune(n.Uint64())) {
			return t.textLit(string(rune(n.Uint64())))
		}
	}
	singleton := ePrim("append", eVal(valList(nil)), e)
	if !t.proof {
		return singleton
	}
	return ePrim("cpList", singleton)
}

// textLit: the `List(CodePoint)` text of an f-string piece; in proof mode the marked
// literal (`cpList`), else the plain list of code points.
func (t *translator) textLit(s string) T {
	if t.proof {
		return ePrim("cpList", eVal(valStr(s)))
	}
	return eVal(valStr(s))
}

// formatValue translates the default text of e (R-17-FORMAT-1..4), for an f-string
// interpolation or a call of `to_string`: a String as itself, an integer in decimal,
// a Boolean as TRUE / FALSE, an enumeration as its literal's name, a decimal or a
// float by the core primitive `text` (exact places; shortest round-trip), a code
// point by `textCp`. The second result is false (and the construct reported) for any
// other type.
func (t *translator) formatValue(e parse.Expr, at parse.Node) (T, bool) {
	ti := t.typeOf(e)
	switch {
	case ti != nil && check.IsText(ti):
		return t.expr(e), true
	case !t.proof && check.IsRangeValue(ti):
		return t.fmtTerm(ti, t.expr(e), at)
	case !t.proof && ti != nil && ti.Kind == check.TkSequence && typeArg(ti, ti.Elem, 0) != nil && typeArg(ti, ti.Elem, 0).Kind == check.TkChar:
		// a List of a code-point subset is a String: it interpolates as its text (R-02-SUBSET-3)
		return t.expr(e), true
	case ti != nil && ti.Kind == check.TkChar:
		return ePrim("textCp", t.expr(e)), true
	case t.intOperand(e):
		return eCall(t.textFn("int", nil, at), []T{t.expr(e)}), true
	case ti != nil && ti.Kind == check.TkBoolean:
		return eCall(t.textFn("bool", nil, at), []T{t.expr(e)}), true
	case ti != nil && ti.Kind == check.TkEnum && !ti.EnumSubset:
		return eCall(t.textFn("enum", ti, at), []T{t.expr(e)}), true
	case ti != nil && (ti.Kind == check.TkDecimal || ti.Kind == check.TkReal):
		return ePrim("text", t.expr(e)), true
	case !t.proof && ti != nil && (ti.Kind == check.TkGroup || ti.Kind == check.TkSequence || ti.Kind == check.TkSet || ti.Kind == check.TkCollection):
		if v, ok := t.fmtTerm(ti, t.expr(e), at); ok {
			return v, true
		}
		return nil, false
	}
	if ti != nil && ti.Kind == check.TkClass && !t.proof {
		if name, ok := t.classFormatter(ti); ok {
			return eCall(name, []T{t.expr(e)}), true
		}
	}
	if ti != nil && ti.Kind == check.TkClass {
		t.unsupported(at, "an f-string interpolating a value of the class type %s (a class has no default text in the core)", typeLabel(t.cr, ti))
		return nil, false
	}
	t.unsupported(at, "an f-string interpolating a value of type %s", typeLabel(t.cr, ti))
	return nil, false
}

// classFormatter finds the declared formatter for a class in the current unit
// or a consumed package. Exact parameter identity keeps same-named classes in
// different packages distinct.
func (t *translator) classFormatter(ti *check.TypeInfo) (string, bool) {
	matches := func(fd *parse.FunctionDecl, cr *check.CheckResult) bool {
		if fd.Name.Name != "to_string" || len(fd.Params) != 1 {
			return false
		}
		sym := cr.Symbols[fd]
		return sym != nil && sym.Type != nil && len(sym.Type.Params) == 1 && sym.Type.Params[0] == ti &&
			len(sym.Type.Returns) == 1 && check.IsText(sym.Type.Returns[0]) && !t.genericRun(fd)
	}
	for fd := range t.fnName {
		if matches(fd, t.crOf(fd)) {
			return t.callee(fd)
		}
	}
	if owner := t.classOf(ti); owner != nil && owner.decl != nil {
		for _, member := range owner.decl.Public {
			if fd, ok := member.(*parse.FunctionDecl); ok && matches(fd, t.crOf(fd)) {
				return t.callee(fd)
			}
		}
	}
	return "", false
}

// boundedIntType: an integer type with declared bounds (a range, Byte, a
// word or wide range) — not the exact Integral courier.
func boundedIntType(ti *check.TypeInfo) bool {
	if ti == nil || check.IsIntegralCourier(ti) {
		return false
	}
	switch ti.Kind {
	case check.TkRange, check.TkByte:
		return true
	case check.TkIntegral, check.TkCountable:
		return ti.WideLow != nil && ti.WideHigh != nil || check.IsWord(ti)
	}
	return false
}

// isLiteralArgExprCore: an integer or real literal, possibly negated.
func isLiteralArgExprCore(e parse.Expr) bool {
	switch v := e.(type) {
	case *parse.IntLiteral, *parse.RealLiteral:
		return true
	case *parse.UnaryExpr:
		return isLiteralArgExprCore(v.X)
	}
	return false
}

// staticDivisionInT: the quotient (op "quot") or remainder ("rem") of any
// a in lo..hi by the divisor term d, a positive integer literal c, lies in
// lo..hi: the quotient in floor(lo/c)..floor(hi/c), the remainder in
// 0..c-1.
func staticDivisionInT(op string, d T, lo, hi *big.Int) bool {
	c, ok := litIntTerm(d)
	if !ok || c.Sign() <= 0 {
		return false
	}
	var rlo, rhi *big.Int
	if op == "quot" {
		rlo = new(big.Int).Div(lo, c) // Euclidean, c > 0: the floor
		rhi = new(big.Int).Div(hi, c)
	} else {
		rlo = big.NewInt(0)
		rhi = new(big.Int).Sub(c, big.NewInt(1))
		if hi.Sign() >= 0 && hi.Cmp(rhi) < 0 && lo.Sign() >= 0 {
			rhi = hi // a non-negative a below c is its own remainder
		}
	}
	return rlo.Cmp(lo) >= 0 && rhi.Cmp(hi) <= 0
}

// intTypeBounds: the declared bounds of a bounded integer type.
func intTypeBounds(ti *check.TypeInfo) (lo, hi *big.Int, ok bool) {
	if lo, hi, ok := check.ExactBounds(ti); ok {
		return lo, hi, true
	}
	switch ti.Kind {
	case check.TkByte:
		return big.NewInt(0), big.NewInt(255), true
	case check.TkRange:
		if ti.BoundsUnresolved() {
			// the library's `0..Count'last`: a plain 64-bit integer (ty0)
			return big.NewInt(math.MinInt64), big.NewInt(math.MaxInt64), true
		}
		return big.NewInt(ti.Low), big.NewInt(ti.High), true
	}
	return nil, nil, false
}

// textOperand: (proof mode) a text operand of `&`. The text a call returns is marked as text
// (`cpList`): the analysis knows its elements CodePoints whatever the callee is (a contract
// method of a generic body, an iterator's value), and keeps the length it knows (finding #1520).
func (t *translator) textOperand(e parse.Expr) T {
	r := t.expr(e)
	if _, ok := e.(*parse.CallExpr); ok {
		return ePrim("cpList", r)
	}
	if t.typeOf(e) == nil {
		// an operand the checker left untyped (a field of a dispatched payload)
		return ePrim("cpList", r)
	}
	return r
}

// textOrUnknown: ti is a text or has no type the checker recorded (a contract-method call of a
// generic body, a library call): a `&` with a text on its other side concatenates texts.
func textOrUnknown(ti *check.TypeInfo) bool {
	return ti == nil || ti.Kind == check.TkBad || check.IsText(ti)
}

// textLiteralType: the type of a `List(...)`, `Set(...)` or `Map(...)` literal whose element, key or
// value type the checker left unset, where the literal's texts say it (proof mode): the same
// collection with that slot the texts' type, so a text element is a List of CodePoints and a
// Map literal translates (finding #1520). ti otherwise.
func (t *translator) textLiteralType(e parse.Node, ti *check.TypeInfo) *check.TypeInfo {
	c, ok := e.(*parse.CallExpr)
	if !ok || ti == nil || len(c.Args) == 0 || c.Func == nil {
		return ti
	}
	id, ok := c.Func.(*parse.IdentExpr)
	if !ok {
		return ti
	}
	texts := func(es []parse.Expr) bool {
		if len(es) == 0 {
			return false
		}
		for _, x := range es {
			at := t.cr.TypeOf[x]
			if at == nil || !check.IsText(at) {
				return false
			}
		}
		return true
	}
	switch {
	case (id.Name.Name == "List" && ti.Kind == check.TkSequence || id.Name.Name == "Set" && ti.Kind == check.TkSet) &&
		typeArg(ti, ti.Elem, 0) == nil:
		var es []parse.Expr
		for _, a := range c.Args {
			if a.Name.Name != "" || a.KeyExpr != nil || a.KeyText || a.Mutable || a.From {
				return ti
			}
			es = append(es, a.Value)
		}
		if !texts(es) {
			return ti
		}
		cp := *ti
		cp.Elem = t.cr.TypeOf[es[0]]
		return &cp
	case id.Name.Name == "Map" && ti.Kind == check.TkCollection && (typeArg(ti, ti.Key, 0) == nil || typeArg(ti, ti.Value, 1) == nil):
		var ks, vs []parse.Expr
		keyText := true
		for _, a := range c.Args {
			if a.Mutable || a.From {
				return ti
			}
			switch {
			case a.KeyExpr != nil:
				ks = append(ks, a.KeyExpr)
				keyText = false
			case a.KeyText && a.KeyString:
			default:
				return ti
			}
			vs = append(vs, a.Value)
		}
		cp := *ti
		changed := false
		if typeArg(ti, ti.Key, 0) == nil {
			if len(ks) == 0 && keyText {
				cp.Key, changed = check.StringType(), true
			} else if len(ks) == len(c.Args) && texts(ks) {
				cp.Key, changed = t.cr.TypeOf[ks[0]], true
			}
		}
		if typeArg(ti, ti.Value, 1) == nil && texts(vs) {
			cp.Value, changed = t.cr.TypeOf[vs[0]], true
		}
		if changed {
			return &cp
		}
	}
	return ti
}

// imageForm: m is the member of `x.image()` (no argument) or of `Discrete.image(x)` (a call of the
// package function).
func (t *translator) imageForm(m *parse.MemberExpr, nargs int) bool {
	if nargs == 0 {
		return true
	}
	if id, ok := m.Object.(*parse.IdentExpr); ok && nargs == 1 {
		sym := t.cr.Refs[id]
		return sym != nil && sym.Kind == check.SymPackage
	}
	return false
}

// emptyFn: the generated function `empty'T() return T is return <empty>` of the
// collection type rt, whose result type gives an empty literal its type.
func (t *translator) emptyFn(rt *check.TypeInfo, at parse.Node) string {
	// named by the type's whole encoding: `List(Nest)` and `List(Set(Small))` display alike
	enc, _ := Encode(t.ty(rt, at))
	name := fmt.Sprintf("empty'List'%x", hashOf(string(enc)))
	if rt.Kind == check.TkSet {
		name = fmt.Sprintf("empty'Set'%x", hashOf(string(enc)))
	}
	if t.genDone[name] {
		return name
	}
	t.genDone[name] = true
	var lit T = eVal(valList(nil))
	if rt.Kind == check.TkSet {
		lit = eVal(valSet(nil))
	}
	t.gen = append(t.gen, fn(name, nil, t.ty(rt, at), nil, nil, []T{sRet(lit)}))
	return name
}

// toStringCall: e is `to_string(x)` / `Format.to_string(x)`, whose result the checker
// leaves untyped: formatValue gives it its core text.
func (t *translator) toStringCall(e parse.Expr) bool {
	c, ok := e.(*parse.CallExpr)
	if !ok || len(c.Args) != 1 || c.Args[0].Name.Name != "" {
		return false
	}
	_, name := t.calleeSym(c)
	return name == "to_string" || name == "Format.to_string" || (!t.proof && t.discreteImage(c, name))
}

// discreteEnumParse lowers the two Discrete parsers for a concrete enumeration.
// Like native lowering, it compares against the full declared member names.
func (t *translator) discreteEnumParse(c *parse.CallExpr, op string) (T, bool) {
	if (op != "parse" && op != "try_parse") || len(c.Args) != 2 || !positionalArgs(c) {
		return nil, false
	}
	witness := t.typeSymOf(c.Args[0].Value)
	if witness == nil || witness.Type == nil || witness.Type.Kind != check.TkEnum ||
		witness.Type.EnumSubset || len(witness.Type.EnumNames) == 0 {
		return nil, false
	}
	enum := t.nameOf(witness.Type)
	isTry := op == "try_parse"
	member := func(index int) T {
		value := eVal(valLit(enum, index))
		if isTry {
			return eInject("Ok", eRecord("Ok", []string{"value"}, []T{value}))
		}
		return value
	}
	arg := c.Args[1].Value
	if literal, ok := arg.(*parse.StringLiteral); ok && !literal.IsFmt && !literal.IsTriple {
		if index := slices.Index(witness.Type.EnumNames, parse.StringLiteralBody(literal.Text)); index >= 0 {
			return member(index), true
		}
	}
	name := "discrete_" + op + "'" + enum
	if !t.genDone[name] {
		t.genDone[name] = true
		body := make([]T, 0, len(witness.Type.EnumNames)+1)
		for index, spelling := range witness.Type.EnumNames {
			test := ePrim("eq", eVar("s"), t.textLit(spelling))
			body = append(body, sCond(test, []T{sRet(member(index))}, nil))
		}
		result := t.ty(witness.Type, c)
		if isTry {
			result = t.ty(t.typeOf(c), c)
			errorText := t.textLit("unrecognised value")
			body = append(body, sRet(eInject("Err", eRecord("Err", []string{"error"}, []T{errorText}))))
		} else {
			body = append(body, sRaise("assertError"))
		}
		t.gen = append(t.gen, fn(name, []T{param("s", tyString, false)}, result, nil, nil, body))
	}
	return eCall(name, []T{t.expr(arg)}), true
}

// discreteEnumTypeCount folds the member count of a checked ordinary enum witness.
func (t *translator) discreteEnumTypeCount(c *parse.CallExpr, sym *check.Symbol, name string) (T, bool) {
	if name != "count" && name != "Discrete.count" || len(c.Args) != 1 || !positionalArgs(c) {
		return nil, false
	}
	witness := t.typeSymOf(c.Args[0].Value)
	if witness == nil || witness.Type == nil || witness.Type.Kind != check.TkEnum ||
		witness.Type.EnumSubset || len(witness.Type.EnumNames) == 0 {
		return nil, false
	}
	if sym == nil {
		call, ok := c.Func.(*parse.MemberExpr)
		if !ok || call.Member.Name != "count" {
			return nil, false
		}
		id, ok := call.Object.(*parse.IdentExpr)
		if !ok || id.Name.Name != "Discrete" {
			return nil, false
		}
		pkg := t.cr.Refs[id]
		if pkg == nil || pkg.Kind != check.SymPackage || pkg.Members == nil {
			return nil, false
		}
		members := pkg.Members.Symbols[call.Member.Name]
		if len(members) != 1 {
			return nil, false
		}
		sym = members[0]
	}
	if sym == nil || sym.Kind != check.SymFunction {
		return nil, false
	}
	if fd := declFn(sym); fd != nil {
		pkg := t.libPkg[fd]
		if t.proof {
			pkg = t.px.libPkg[fd]
		}
		if pkg != "Discrete" || fd.Body != nil || fd.IsExternal || fd.IsSeparate || fd.IntrinsicName != "" {
			return nil, false
		}
	}
	return eVal(valInt(big.NewInt(int64(len(witness.Type.EnumNames))))), true
}

// discreteImage recognizes the discrete values whose images use the default formatter
// (R-17-DISC-1): enumeration names, decimal integers, and TRUE / FALSE.
func (t *translator) discreteImage(c *parse.CallExpr, name string) bool {
	if name != "Discrete.image" && name != "image" || len(c.Args) != 1 || c.Args[0].Name.Name != "" || c.Args[0].Mutable {
		return false
	}
	at := t.typeOf(c.Args[0].Value)
	return at != nil && (at.Kind == check.TkBoolean || at.Kind == check.TkEnum && !at.EnumSubset || isIntLike(at))
}

// asFunctionCall: (run mode) the method call `x.f(args)` the checker resolved to a
// function f (a class's, a group's or a library's) as the call `f(x, args)`, whose
// receiver is its first argument, as the language defines it (R-04-METHOD-1). Any
// other call is returned as it is.
func (t *translator) asFunctionCall(c *parse.CallExpr) *parse.CallExpr {
	if t.proof {
		return c
	}
	if s, ok := t.methodSyn[c]; ok {
		return s
	}
	m, ok := c.Func.(*parse.MemberExpr)
	if !ok {
		return c
	}
	sym := t.cr.MethodOverload[c]
	if sym == nil {
		sym = t.cr.CoreMethodOverload[c]
	}
	if sym != nil && declFn(sym) == nil {
		return c
	}
	if id, ok := m.Object.(*parse.IdentExpr); ok {
		if s := t.cr.Refs[id]; s != nil && s.Kind != check.SymVariable && s.Kind != check.SymParameter &&
			!(s.Kind == check.SymConstant && sym != nil) { // `DIGITS.capture("a")`: a method of a constant
			return c
		}
		if t.cr.Refs[id] == nil {
			return c
		}
	}
	if sym == nil {
		// `items.count()` of a built-in collection or string: the method form of the
		// library function `count(items)`, named by its member
		if ot := t.typeOf(m.Object); ot == nil || (ot.Kind != check.TkCollection && ot.Kind != check.TkSequence && ot.Kind != check.TkSet) {
			// a user class that implements Iterable reads as its elements (Query over the class)
			if d, _ := t.iterableDecl(ot); d == nil {
				return c
			}
		}
	}
	cc := *c
	cc.Func = &parse.IdentExpr{Name: m.Member}
	recv := parse.Argument{Value: m.Object}
	if sym != nil {
		if fd := declFn(sym); len(fd.Params) > 0 && fd.Params[0].Mutable {
			recv.Mutable = true
		}
	}
	cc.Args = append([]parse.Argument{recv}, c.Args...)
	if sym != nil {
		t.cr.Overload[&cc] = sym
	}
	if ti, ok := t.cr.TypeOf[c]; ok {
		t.cr.TypeOf[&cc] = ti
	}
	if t.methodSyn == nil {
		t.methodSyn = map[*parse.CallExpr]*parse.CallExpr{}
	}
	t.methodSyn[c] = &cc
	t.methodSyn[&cc] = &cc
	return &cc
}

// tryConversion: `T'try(x)` of an integer range type T and an integer x is the optional
// conversion (R-02-CONV-6): NONE outside T's bounds, else x. The call of a generated
// function `try'T(x: Integral) return @T` states it.
func (t *translator) tryConversion(c *parse.CallExpr) (T, bool) {
	a, ok := c.Func.(*parse.AttrExpr)
	if !ok || a.Attr.Name != "try" || len(c.Args) != 1 || c.Args[0].Name.Name != "" || c.Args[0].Mutable {
		return nil, false
	}
	id, ok := a.X.(*parse.IdentExpr)
	if !ok {
		return nil, false
	}
	sym := t.cr.Refs[id]
	if sym == nil || sym.Kind != check.SymType || sym.Type == nil {
		return nil, false
	}
	rt := sym.Type
	if cv := check.ExactConversionOf(t.cr, c.Args[0].Value); cv != nil && cv.Kind == check.ExactTry {
		return t.exactTry(c, cv), true // `T'try(x to U)` (R-02-UNIT-10)
	}
	if v, ok := t.glyphTry(c, rt); ok {
		return v, true
	}
	if v, ok := t.tryToReal(c, rt); ok {
		return v, true
	}
	if v, ok := t.tryWithin(c, rt); ok {
		return v, true
	}
	lo, hi, bounded := intTypeBounds(rt)
	if !bounded || check.IsIntegralCourier(rt) || !t.intOperand(c.Args[0].Value) {
		return nil, false
	}
	name := "try'" + t.nameOf(rt)
	if !t.genDone[name] {
		t.genDone[name] = true
		body := []T{
			sCond(ePrim("lt", eVar("x"), eVal(valInt(lo))), []T{sRet(eVal(valNone))}, nil),
			sCond(ePrim("lt", eVal(valInt(hi)), eVar("x")), []T{sRet(eVal(valNone))}, nil),
			sRet(promoted(eVar("x"))),
		}
		t.gen = append(t.gen, fn(name, []T{param("x", tyIntegral, false)}, tyOpt(t.ty(rt, c)), nil, nil, body))
	}
	return eCall(name, []T{t.expr(c.Args[0].Value)}), true
}

// collectionIntrinsic: the Collections operations the core has a primitive or a
// short definition for: `get` of a Map (`get`) and of a List (a generated function
// answering NONE out of range), and `contains_key` of a Map (`contains`).
func (t *translator) collectionIntrinsic(c *parse.CallExpr, name string) (T, bool) {
	if len(c.Args) != 2 || c.Args[0].Name.Name != "" || c.Args[1].Name.Name != "" || c.Args[0].Mutable || c.Args[1].Mutable {
		return nil, false
	}
	at := t.typeOf(c.Args[0].Value)
	if at == nil {
		return nil, false
	}
	switch {
	case (name == "get" && at.Kind == check.TkCollection || name == "get" && at.Kind == check.TkSequence) &&
		(typeArg(at, at.Value, 1) != nil && typeArg(at, at.Value, 1).Kind == check.TkRef && at.Kind == check.TkCollection ||
			typeArg(at, at.Elem, 0) != nil && typeArg(at, at.Elem, 0).Kind == check.TkRef && at.Kind == check.TkSequence):
		// `get` of a collection whose elements are optional is the element's own optional, NONE for a
		// missing position or key and for a present NONE alike (R-08-MAP_OPT-1, R-08-MAP_OPT-3)
		rt := t.typeOf(c)
		if t.proof || rt == nil || rt.Kind != check.TkRef {
			t.unsupported(c, "get of a collection whose elements are optional")
			return bad, true
		}
		fnName := "getflat'" + check.DisplayName(t.cr, at)
		if !t.genDone[fnName] {
			t.genDone[fnName] = true
			ct := t.ty(at, c)
			rty := t.ty(rt, c)
			if at.Kind == check.TkSequence {
				body := []T{
					sCond(ePrim("lt", eVar("k"), eVal(valInt(big.NewInt(1)))), []T{sRet(eVal(valNone))}, nil),
					sCond(ePrim("lt", ePrim("count", eVar("c")), eVar("k")), []T{sRet(eVal(valNone))}, nil),
					sRet(ePrim("index", eVar("c"), eVar("k"))),
				}
				t.gen = append(t.gen, fn(fnName, []T{param("c", ct, false), param("k", tyIntegral, false)}, rty, nil, nil, body))
			} else {
				body := []T{
					sCase(ePrim("get", eVar("c"), eVar("k")), []T{patSome("v"), patNone}, [][]T{
						{sRet(eVar("v"))},
						{sRet(eVal(valNone))},
					}),
				}
				t.gen = append(t.gen, fn(fnName, []T{param("c", ct, false), param("k", t.ty(typeArg(at, at.Key, 0), c), false)}, rty, nil, nil, body))
			}
		}
		return eCall(fnName, []T{t.expr(c.Args[0].Value), t.expr(c.Args[1].Value)}), true
	case name == "get" && at.Kind == check.TkCollection:
		t.ty(at, c)
		return ePrim("get", t.expr(c.Args[0].Value), t.mapKey(c.Args[1].Value, typeArg(at, at.Key, 0))), true
	case name == "contains_key" && at.Kind == check.TkCollection:
		t.ty(at, c)
		return ePrim("contains", t.expr(c.Args[0].Value), t.expr(c.Args[1].Value)), true
	case name == "get" && at.Kind == check.TkSequence && t.intOperand(c.Args[1].Value):
		fnName := "get'" + check.DisplayName(t.cr, at)
		if !t.genDone[fnName] {
			t.genDone[fnName] = true
			lt := t.ty(at, c)
			body := []T{
				sCond(ePrim("lt", eVar("i"), eVal(valInt(big.NewInt(1)))), []T{sRet(eVal(valNone))}, nil),
				sCond(ePrim("lt", ePrim("count", eVar("xs")), eVar("i")), []T{sRet(eVal(valNone))}, nil),
				sRet(promoted(ePrim("index", eVar("xs"), eVar("i")))),
			}
			t.gen = append(t.gen, fn(fnName, []T{param("xs", lt, false), param("i", tyIntegral, false)},
				tyOpt(t.ty(typeArg(at, at.Elem, 0), c)), nil, nil, body))
		}
		return eCall(fnName, []T{t.expr(c.Args[0].Value), t.expr(c.Args[1].Value)}), true
	}
	return nil, false
}

// fmtTerm: the default text (R-17-FORMAT-1..5) of the core term x of type ti. A group
// prints `Name(field = value, ...)`, a List `List(a, b)`, a Set `Set(a, b)` and a Map
// `Map(k = v)` in ascending key order, each entry in its own default form, by a
// generated function per type; the scalar forms are those of formatValue.
func (t *translator) fmtTerm(ti *check.TypeInfo, x T, at parse.Node) (T, bool) {
	switch {
	case ti == nil:
	case check.IsText(ti):
		return x, true
	case ti.Kind == check.TkChar:
		return ePrim("textCp", x), true
	case check.IsRangeValue(ti) && !t.proof && rangeValueElemOK(ti.Elem):
		return eCall(t.rangeTextFn(ti, at), []T{x}), true
	case isIntLike(ti):
		return eCall(t.textFn("int", nil, at), []T{x}), true
	case ti.Kind == check.TkBoolean:
		return eCall(t.textFn("bool", nil, at), []T{x}), true
	case ti.Kind == check.TkEnum && !ti.EnumSubset:
		return eCall(t.textFn("enum", ti, at), []T{x}), true
	case ti.Kind == check.TkDecimal || ti.Kind == check.TkReal:
		return ePrim("text", x), true
	case ti.Kind == check.TkGroup && t.plainGroup(ti):
		return eCall(t.groupTextFn(ti, at), []T{x}), true
	case ti.Kind == check.TkSequence && !check.IsBounded(ti):
		return eCall(t.listTextFn(ti, at), []T{x}), true
	case (ti.Kind == check.TkSet || ti.Kind == check.TkCollection) && !check.IsBounded(ti):
		name, ok := t.orderedCollectionTextFn(ti, at)
		if !ok {
			return nil, false
		}
		return eCall(name, []T{x}), true
	}
	t.unsupported(at, "an f-string interpolating a value of type %s", typeLabel(t.cr, ti))
	return nil, false
}

// groupTextFn: `text'G(g: G) return String` for a group G.
func (t *translator) groupTextFn(gt *check.TypeInfo, at parse.Node) string {
	name := "text'" + t.nameOf(gt)
	if t.genDone[name] {
		return name
	}
	t.genDone[name] = true
	var acc T = t.textLit(t.nameOf(gt) + "(")
	if gt.InstanceOf != nil {
		acc = t.textLit(check.DisplayName(t.cr, gt.InstanceOf) + "(")
	}
	for i, f := range t.layout(gt) {
		sep := ""
		if i > 0 {
			sep = ", "
		}
		acc = ePrim("concat", acc, t.textLit(sep+f.Name+" = "))
		v, ok := t.fmtTerm(t.instanceGroupField(gt, f.Type), eField(eVar("g"), f.Name), at)
		if !ok {
			return name
		}
		acc = ePrim("concat", acc, v)
	}
	acc = ePrim("concat", acc, t.textLit(")"))
	t.gen = append(t.gen, fn(name, []T{param("g", t.ty(gt, at), false)}, tyString, nil, nil, []T{sRet(acc)}))
	return name
}

// listTextFn: `text'List(xs: List(E)) return String`, the entries in order.
func (t *translator) listTextFn(lt *check.TypeInfo, at parse.Node) string {
	name := "text'" + check.DisplayName(t.cr, lt)
	if t.genDone[name] {
		return name
	}
	t.genDone[name] = true
	et := typeArg(lt, lt.Elem, 0)
	one := eVal(valInt(big.NewInt(1)))
	item, ok := t.fmtTerm(et, ePrim("index", eVar("xs"), eVar("i")), at)
	if !ok {
		return name
	}
	body := []T{
		sDecl("s", tyString, t.textLit("List(")),
		sDecl("i", tyIntegral, one),
		sWhile(ePrim("le", eVar("i"), ePrim("count", eVar("xs"))),
			[]T{ePrim("le", one, eVar("i"))}, []T{
				sCond(ePrim("lt", one, eVar("i")), []T{sAssign("s", ePrim("concat", eVar("s"), t.textLit(", ")))}, nil),
				sAssign("s", ePrim("concat", eVar("s"), item)),
				sAssign("i", ePrim("add", eVar("i"), one)),
			}),
		sAssign("s", ePrim("concat", eVar("s"), t.textLit(")"))),
		sRet(eVar("s")),
	}
	t.gen = append(t.gen, fn(name, []T{param("xs", t.ty(lt, at), false)}, tyString, nil, nil, body))
	return name
}

// orderedCollectionTextFn writes a Set or Map through its existing ordered iterator.
func (t *translator) orderedCollectionTextFn(ct *check.TypeInfo, at parse.Node) (string, bool) {
	name := t.helperName("text", ct)
	if t.genDone[name] {
		return name, true
	}
	t.genDone[name] = true
	cty := t.ty(ct, at)
	item := eVar("entry")
	prefix := "Set("
	var entryType, fieldText T
	if ct.Kind == check.TkSet {
		et := typeArg(ct, ct.Elem, 0)
		entryType = t.ty(et, at)
		var ok bool
		fieldText, ok = t.fmtTerm(et, item, at)
		if !ok {
			return "", false
		}
	} else {
		prefix = "Map("
		kt, vt := typeArg(ct, ct.Key, 0), typeArg(ct, ct.Value, 1)
		entryType = tyEntry(t.ty(kt, at), t.ty(vt, at))
		k, ok := t.fmtTerm(kt, eField(item, "key"), at)
		if !ok {
			return "", false
		}
		v, ok := t.fmtTerm(vt, eField(item, "value"), at)
		if !ok {
			return "", false
		}
		fieldText = ePrim("concat", ePrim("concat", k, t.textLit(" = ")), v)
	}
	text := eVar("text")
	body := []T{sDecl("text", tyString, t.textLit(prefix)), sDecl("separator", tyString, t.textLit(""))}
	body = append(body, t.eachOf("items", entryType, "entry", []T{
		sAssign("text", ePrim("concat", ePrim("concat", text, eVar("separator")), fieldText)),
		sAssign("separator", t.textLit(", ")),
	})...)
	body = append(body, sRet(ePrim("concat", text, t.textLit(")"))))
	t.gen = append(t.gen, fn(name, []T{param("items", cty, false)}, tyString, nil, nil, body))
	return name, true
}

// keyLitOK: the key text of a Map literal (`0.10 = 1`) as a literal of the decimal or float
// key type kt.
func keyLitOK(t *translator, text string, kt *check.TypeInfo, out *T) bool {
	r, ok := ratOfText(text, false)
	if !ok {
		return false
	}
	v, ok := numLitRat(r, kt)
	if !ok {
		return false
	}
	*out = eVal(v)
	return true
}

// enumKey: the key text of a Map literal (`Mon = 1`) as a literal of the enumeration kt.
func enumKey(t *translator, text string, kt *check.TypeInfo, out *T) bool {
	for k, n := range kt.EnumNames {
		if n == text {
			*out = eVal(valLit(t.nameOf(kt), k))
			return true
		}
	}
	return false
}

// endsInInfiniteLoop: the last statement is `loop` or `while TRUE`: only a `return` or a panic
// leaves it.
func endsInInfiniteLoop(stmts []parse.Stmt) bool {
	if len(stmts) == 0 {
		return false
	}
	switch x := stmts[len(stmts)-1].(type) {
	case *parse.LoopStmt:
		return !hasExit(x.Body)
	case *parse.WhileStmt:
		if b, ok := x.Cond.(*parse.BoolLit); ok && b.Val {
			return !hasExit(x.Body)
		}
		if id, ok := x.Cond.(*parse.IdentExpr); ok && id.Name.Name == "TRUE" {
			return !hasExit(x.Body)
		}
	}
	return false
}

// hasExit: a block holds an `exit` or `exit when` (of the loop it is in, or a nested one).
func hasExit(b *parse.Block) bool {
	found := false
	parse.Walk(b, func(n parse.Node) {
		if _, ok := n.(*parse.ExitWhenStmt); ok {
			found = true
		}
	})
	return found
}

// setForList: the call passes a Set or a Map as the first argument of a function whose first
// parameter is a List (Core's `contains(seen, x)` of a Set inside Query): the checker resolves it
// to the library operation of the collection, which the run-mode library operations translate.
func (t *translator) setForList(fd *parse.FunctionDecl, c *parse.CallExpr) bool {
	if t.proof || len(c.Args) == 0 {
		return false
	}
	sym := t.cr.Symbols[fd]
	if sym == nil || sym.Type == nil || sym.Type.Kind != check.TkFunc || len(sym.Type.Params) == 0 {
		return false
	}
	pt, at := sym.Type.Params[0], t.typeOf(c.Args[0].Value)
	if pt == nil || at == nil || pt.Kind != check.TkSequence || (at.Kind != check.TkSet && at.Kind != check.TkCollection) {
		return false
	}
	if at.Kind == check.TkCollection && t.keyOrdered(typeArg(at, at.Key, 0)) {
		switch fd.Name.Name {
		case "contains", "count", "remove", "merge", "keys", "values", "clear", "get", "contains_key", "is_empty", "put", "add":
		default:
			return false
		}
	}
	if at.Kind == check.TkSet && t.keyOrdered(typeArg(at, at.Elem, 0)) {
		// the Set's own operations stay the collection's; any other Query function reads the
		// elements in ascending order as a List (argExpr)
		switch fd.Name.Name {
		case "contains", "count", "add", "remove", "merge", "intersect", "difference", "clear", "is_empty":
		default:
			return false
		}
	}
	return true
}

// endsTerminal: the last statement of a translated block is a `return` or a `panic`.
func endsTerminal(b []T) bool {
	if len(b) == 0 {
		return false
	}
	m, ok := b[len(b)-1].(map[string]T)
	if !ok {
		return false
	}
	_, r := m["ret"]
	_, p := m["panic"]
	return r || p
}

// handlerDispatch recognises a handler that ends with a case on its own payload.
// The catch selects that arm using the original panic before running the prefix.
func (t *translator) handlerDispatch(x *parse.TryStmt) (*parse.CaseStmt, []parse.Stmt) {
	if x.HandlerCase != nil {
		return x.HandlerCase, nil
	}
	if x.Handler == nil || len(x.Handler.Stmts) == 0 || (t.proof && len(x.Handler.Stmts) != 1) {
		return nil, nil
	}
	last := len(x.Handler.Stmts) - 1
	cs, ok := x.Handler.Stmts[last].(*parse.CaseStmt)
	if !ok {
		return nil, nil
	}
	id, ok := cs.Subject.(*parse.IdentExpr)
	if !ok || id.Name.Name != x.PanicVar.Name {
		return nil, nil
	}
	if sym := t.cr.Refs[id]; last != 0 && (sym == nil || sym.Decl != x) {
		return nil, nil
	}
	for _, s := range x.Handler.Stmts[:last] {
		for _, name := range assignedVars(s) {
			if name == local(id.Name.Name) {
				return nil, nil
			}
		}
	}
	return cs, x.Handler.Stmts[:last]
}

func hasOthersCatch(cs *parse.CaseStmt) bool {
	if cs == nil {
		return true
	}
	for _, w := range cs.Whens {
		if w.Pattern.Others {
			return true
		}
	}
	return false
}

// raisesAny: n calls a function value of a type that `panics any`, or a function of the program
// that does (transitively, seen guards recursion).
func (t *translator) raisesAny(n parse.Node, seen map[*parse.FunctionDecl]bool) bool {
	found := false
	parse.Walk(n, func(m parse.Node) {
		c, ok := m.(*parse.CallExpr)
		if !ok || found {
			return
		}
		if id, ok := c.Func.(*parse.IdentExpr); ok {
			sym := t.cr.Refs[id]
			if sym != nil && (sym.Kind == check.SymVariable || sym.Kind == check.SymParameter) {
				if ft := t.typeOf(id); ft == nil {
					ft = sym.Type
				} else if ft.Kind == check.TkFunc && ft.FnPanicsAny {
					found = true
					return
				}
				if sym.Type != nil && sym.Type.Kind == check.TkFunc && sym.Type.FnPanicsAny {
					found = true
					return
				}
			}
		}
		sym, _ := t.calleeSym(t.asFunctionCall(c))
		if sym == nil {
			return
		}
		if fd := declFn(sym); fd != nil && !seen[fd] && fd.Body != nil {
			seen[fd] = true
			if t.raisesAny(fd.Body, seen) {
				found = true
			}
		}
	})
	return found
}

// slotCall translates a checked deterministic provider body as a Core call.
// Other separate and external declarations are gateway steps whose result
// comes from the oracle. A procedure's gateway step answers a Boolean.
func (t *translator) slotCall(c *parse.CallExpr, sym *check.Symbol) (T, bool) {
	return t.slotCallAs(c, sym, nil)
}

// slotCallAs is slotCall with the core result type `as` in place of the declared one (a slot that
// returns a Releasable class is a step answering `boolean`, slotOwner).
func (t *translator) slotCallAs(c *parse.CallExpr, sym *check.Symbol, as T) (T, bool) {
	if t.proof || sym == nil {
		return nil, false
	}
	fd := declFn(sym)
	if fd == nil || !(fd.IsSeparate || fd.IsExternal) || fd.Body != nil {
		return nil, false
	}
	fs := t.crOf(fd).Symbols[fd]
	if fs == nil || fs.Type == nil || fs.Type.Kind != check.TkFunc || len(c.Args) != len(fd.Params) {
		t.unsupported(c, "a call of the slot %s with several results", fd.Name.Name)
		return bad, true
	}
	args, ok := t.orderArgs(c, fd.Params)
	if !ok {
		return bad, true
	}
	// a generic slot (`Channel.send(c: Sender(T), value: T)`) is one step per instance: the type
	// parameters are fixed by the arguments (or by the targets of a binding of several results,
	// slotSubst) and every type of the step is read at them
	savedSubst := t.subst
	defer func() { t.subst = savedSubst }()
	generic := false
	for _, p := range append(append([]*check.TypeInfo{}, fs.Type.Params...), fs.Type.Returns...) {
		if hasTypeParam(p, map[*check.TypeInfo]bool{}) {
			generic = true
		}
	}
	if generic {
		sub := t.slotSubst
		if sub == nil {
			vs := make([]parse.Expr, len(args))
			for i, a := range args {
				vs[i] = a.Value
			}
			sub, _, _ = t.callTypeArgs(fd, c, vs)
			if len(sub) == 0 {
				sub = unitInstanceSubst(fs.Type.Params, args, t)
			}
		}
		if len(sub) == 0 {
			t.unsupported(c, "a call of the generic slot %s whose type arguments are not fixed by its arguments", fd.Name.Name)
			return bad, true
		}
		t.subst = sub
	}
	var ps, es []T
	for i, a := range args {
		if a.Mutable {
			t.unsupported(c, "a `mutable` argument of the slot %s", fd.Name.Name)
			return bad, true
		}
		if pt := fs.Type.Params[i]; pt != nil && (t.releasable(pt) || t.holdsReleasable(pt)) {
			// a resource the step operates on (`send(out, v)`): a handle is no gateway parameter
			// (the host cannot hold a core handle); the owner is borrowed, so the step does not
			// carry it
			if _, ok := a.Value.(*parse.IdentExpr); !ok {
				t.unsupported(c, "an argument of the slot %s that holds a resource and is not a name", fd.Name.Name)
				return bad, true
			}
			continue
		}
		ps = append(ps, t.ty(fs.Type.Params[i], c))
		if pt := fs.Type.Params[i]; pt != nil && t.subst != nil && t.unresolvedType(a.Value) {
			// a `List(...)` argument the checker leaves to its context: the parameter's instance
			if it := check.SubstituteInstance(t.crOf(fd), pt, t.subst); it != nil {
				if ac, ok := a.Value.(*parse.CallExpr); ok && (it.Kind == check.TkSequence || it.Kind == check.TkSet) {
					t.hintColl, t.hintCollCall = it, ac
				}
				es = append(es, t.exprAs(a.Value, it))
				continue
			}
		}
		es = append(es, t.argExpr(fd, i, a.Value))
	}
	res := t.slotResult(sym)
	if as != nil {
		res = as
	} else if len(fs.Type.Returns) > 1 {
		// several results: one answer, the record of them (the destructuring reads its fields)
		fnames := make([]string, len(fs.Type.Returns))
		ftys := make([]T, len(fs.Type.Returns))
		for i, r := range fs.Type.Returns {
			fnames[i] = fmt.Sprintf("r%d", i+1)
			ftys[i] = t.ty(r, c)
		}
		res = tyRecord(slotRetName(fd.Name.Name, ftys), fnames, ftys)
	}
	name := fd.Name.Name
	if p := t.libPkg[fd]; p != "" {
		name = p + "." + name
	}
	t.slotRes = res
	if impl := t.providers[fd]; impl.Decl != nil && as == nil &&
		(impl.PurePackage || t.deterministicProvider(impl.Decl)) {
		core, ok := t.callee(impl.Decl)
		if !ok {
			t.unsupported(c, "a checked provider body of the slot %s", fd.Name.Name)
			return bad, true
		}
		if v, reordered := t.inSourceOrder(c, fd, t.sourcePerm(c), core, es, args); reordered {
			return v, true
		}
		return eCall(core, es), true
	}
	return t.gatewayStep(name, ps, res, es), true
}

// gatewayStep: the step `name(es)` of the gateway with the parameter types ps and the answer type
// res; two signatures under one name are two gateways (`name__2`).
func (t *translator) gatewayStep(name string, ps []T, res T, es []T) T {
	enc, _ := Encode(map[string]T{"p": ps, "r": res})
	sig := string(enc)
	if t.gwSig == nil {
		t.gwSig = map[string]string{}
	}
	base := name
	for k := 2; ; k++ {
		if old, seen := t.gwSig[name]; !seen {
			t.gwSig[name] = sig
			t.userGws = append(t.userGws, gateway(name, ps, res))
			break
		} else if old == sig {
			break
		}
		name = fmt.Sprintf("%s__%d", base, k)
	}
	return eGateway(name, es...)
}

// slotResult: the core result type of a slot: its single result, or `boolean` (the answer of a
// gateway with no result).
func (t *translator) slotResult(sym *check.Symbol) T {
	fd := declFn(sym)
	if fd == nil {
		return "boolean"
	}
	fs := t.crOf(fd).Symbols[fd]
	if fs == nil || fs.Type == nil || len(fs.Type.Returns) != 1 || fs.Type.Returns[0] == nil || fs.Type.Returns[0].Kind == check.TkUnit {
		return "boolean"
	}
	rt := fs.Type.Returns[0]
	if t.subst != nil {
		if r := check.SubstituteInstance(t.cr, rt, t.subst); r != nil && r.Kind == check.TkUnit {
			return "boolean" // a generic result at the unit type: no answer, as a slot with none
		}
	}
	return t.ty(rt, fd)
}

// fieldDefault: the default expression of the field name of the group gt, or nil.
func (t *translator) fieldDefault(gt *check.TypeInfo, name string) parse.Expr {
	if t.proof {
		return nil
	}
	gd := t.groupDecl(gt)
	if gd == nil {
		return nil
	}
	for _, f := range gd.Fields {
		if f.Name.Name == name {
			return f.Default
		}
	}
	return nil
}

// countConvFn: `conv'Count(x: Integral) return Integral` with `require 0 <= x <= 2^63-1`: the
// range check of `Count(n)`, the obligation the caller's.
func (t *translator) countConvFn(hi *big.Int) string {
	name := "conv'Count"
	if t.genDone[name] {
		return name
	}
	t.genDone[name] = true
	require := []T{
		ePrim("le", eVal(valInt(big.NewInt(0))), eVar("x")),
		ePrim("le", eVar("x"), eVal(valInt(hi))),
	}
	t.gen = append(t.gen, fn(name, []T{param("x", tyIntegral, false)}, tyIntegral, require, nil, []T{sRet(eVar("x"))}))
	return name
}

// discreteCode: `Discrete.code(v)` (R-02-CODE-3): the number of a `code` enumeration member, or
// the Unicode scalar value of a CodePoint (the core's own representation of one).
func (t *translator) discreteCode(c *parse.CallExpr) (T, bool) {
	at := t.typeOf(c.Args[0].Value)
	if at == nil {
		return nil, false
	}
	switch {
	case at.Kind == check.TkChar:
		return t.expr(c.Args[0].Value), true
	case at.Kind == check.TkEnum && !at.EnumSubset && len(at.EnumCodes) == len(at.EnumNames) && len(at.EnumCodes) > 0:
		name := "code'" + t.nameOf(at)
		if !t.genDone[name] {
			t.genDone[name] = true
			enum := t.nameOf(at)
			var pats []T
			var bodies [][]T
			for k, code := range at.EnumCodes {
				pats = append(pats, patLit(enum, k))
				bodies = append(bodies, []T{sRet(eVal(valInt(big.NewInt(code))))})
			}
			t.gen = append(t.gen, fn(name, []T{param("x", t.ty(at, c), false)}, tyIntegral, nil, nil,
				[]T{sCase(eVar("x"), pats, bodies)}))
		}
		return eCall(name, []T{t.expr(c.Args[0].Value)}), true
	}
	return nil, false
}

// libraryDecl (run mode): the checker resolves a call of a function of a library class to a stub
// with no declaration and no signature (the universe's `enqueue`, `peek`, ...). The function of
// the loaded package that declares it with a Brava body is the one the core translates: found
// by name, arity and the class of the arguments.
func (t *translator) libraryDecl(stub *check.Symbol, c *parse.CallExpr) *check.Symbol {
	if len(t.others) == 0 || len(c.Args) == 0 {
		return nil
	}
	// only a call whose first argument is a value of a class
	a0 := t.typeOf(c.Args[0].Value)
	if a0 == nil || a0.Kind != check.TkClass && a0.Kind != check.TkSequence && a0.Kind != check.TkSet && a0.Kind != check.TkCollection {
		return nil
	}
	if t.libIndex == nil {
		t.libIndex = map[string][]*parse.FunctionDecl{}
		var fds []*parse.FunctionDecl
		for fd := range t.others {
			if fd.Body != nil && t.libPkg[fd] != "" {
				fds = append(fds, fd)
			}
		}
		sort.Slice(fds, func(i, j int) bool {
			a, b := fds[i], fds[j]
			if t.libPkg[a] != t.libPkg[b] {
				return t.libPkg[a] < t.libPkg[b]
			}
			return a.Name.Span.Start < b.Name.Span.Start
		})
		for _, fd := range fds {
			t.libIndex[fd.Name.Name] = append(t.libIndex[fd.Name.Name], fd)
		}
	}
	var found *check.Symbol
	for _, fd := range t.libIndex[stub.Name] {
		cr := t.others[fd]
		fs := cr.Symbols[fd]
		if fs == nil || fs.Type == nil || fs.Type.Kind != check.TkFunc || len(fs.Type.Params) != len(c.Args) {
			continue
		}
		p0 := fs.Type.Params[0]
		if p0 == nil {
			continue
		}
		if d, _ := t.iterableDecl(a0); d != nil && p0.Kind == check.TkSequence && t.libPkg[fd] == "Query" {
			// a user Iterable class read through Query's `List(T)`
		} else if a0.Kind == check.TkClass {
			if p0.Kind != check.TkClass || p0.ClassName == "" || p0.ClassName != a0.ClassName {
				continue
			}
		} else if t.libPkg[fd] != "Query" || p0.Kind != a0.Kind && !(p0.Kind == check.TkSequence && (a0.Kind == check.TkSet || a0.Kind == check.TkCollection)) {
			// a collection receiver: a function of Query over a collection of that kind
			continue
		}
		if found != nil {
			// overloads that differ by the constraint of a result type parameter (Query's
			// `sum` / `average` over Discrete, Approximate or Exact values): the call's result
			// type picks one
			if want := resultConstraint(t.callResultHint(c)); want != "" {
				fa, fb := t.fnConstraint(found), t.fnConstraint(fs)
				if fa == want && fb != want {
					continue
				}
				if fb == want && fa != want {
					found = fs
					continue
				}
			}
			return nil // overloads of the class function: the call stays unresolved
		}
		found = fs
	}
	return found
}

// resultConstraint: the constraint (`Discrete`, `Approximate`, `Exact`) a result of type ti satisfies.
func resultConstraint(ti *check.TypeInfo) string {
	switch {
	case ti == nil:
		return ""
	case ti.Kind == check.TkReal:
		return "Approximate"
	case ti.Kind == check.TkDecimal:
		return "Exact"
	case isIntLike(ti):
		return "Discrete"
	}
	return ""
}

// fnConstraint: the constraint of the result type parameter of the function value parameter of fs
// (`field: function(T) return N: Discrete`), "" when none.
func (t *translator) fnConstraint(fs *check.Symbol) string {
	fd := declFn(fs)
	if fd == nil {
		return ""
	}
	out := ""
	for _, p := range fd.Params {
		parse.Walk(p.Typ, func(n parse.Node) {
			if ct, ok := n.(*parse.ConstrainedType); ok {
				if nt, ok := ct.Constraint.(*parse.NamedType); ok && len(nt.Name) == 1 {
					out = nt.Name[0].Name
				}
			}
		})
	}
	return out
}

// unsignedBitsResult keeps the width of an unsigned bitwise or right-shift
// result, which already fits the word. The modulo makes the bound explicit
// at the generated helper's typed return.
func unsignedBitsResult(value T, width int) (T, T) {
	modulus := new(big.Int).Lsh(big.NewInt(1), uint(width))
	high := new(big.Int).Sub(modulus, big.NewInt(1))
	return tyRange("", big.NewInt(0), high), ePrim("rem", value, eVal(valInt(modulus)))
}

// bitsCall generates the exact Bits operations in run mode (R-17-BITS-3..5).
// Signed bitwise operators use the two's-complement word; shifts use a
// power of two with the operand type's checked shift-count bounds.
func (t *translator) bitsCall(c *parse.CallExpr, sym *check.Symbol, name string) (T, bool) {
	if t.proof {
		return nil, false
	}
	if sym != nil && declFn(sym) != nil && declFn(sym).Body != nil {
		return nil, false
	}
	op := strings.TrimPrefix(name, "Bits.")
	arity := map[string]int{"bit_and": 2, "bit_or": 2, "bit_xor": 2, "shift_left": 2, "shift_right": 2,
		"multiply_high": 2, "multiply_low": 2, "leading_zeros": 1, "bit_not": 1}
	n, ok := arity[op]
	if !ok || len(c.Args) != n {
		return nil, false
	}
	for _, a := range c.Args {
		if a.Name.Name != "" || a.Mutable {
			return nil, false
		}
	}
	// the widest operand type fixes the number of binary digits
	maxHi := big.NewInt(0)
	signedW := 0
	var leftType *check.TypeInfo
	args := make([]T, n)
	for i, a := range c.Args {
		ti := t.typeOf(a.Value)
		if ti == nil || !isIntLike(ti) {
			return nil, false
		}
		lo, hi, known := intTypeBounds(ti)
		if !known {
			if n, ok := intLit(a.Value); ok {
				lo, hi, known = n, n, true
				if op == "shift_left" || op == "shift_right" {
					// a literal takes the width of the type it is bound to, known only at the
					// binding: the widest word, the result's range check does the rest
					hi = new(big.Int).Sub(new(big.Int).Lsh(big.NewInt(1), 64), big.NewInt(1))
				}
			}
		}
		shiftAmount := i == 1 && (op == "shift_left" || op == "shift_right")
		if !known && !shiftAmount {
			t.unsupported(c, "%s of an operand with no declared range", op)
			return bad, true
		}
		if known {
			if lo.Sign() < 0 && !shiftAmount {
				w := check.IntegerRangeBits(lo, hi)
				if w > 128 {
					t.unsupported(c, "%s on a signed type wider than 128 bits", op)
					return bad, true
				}
				signedW = max(signedW, w)
				if i == 0 {
					leftType = ti
				}
			}
			if !shiftAmount && hi.Cmp(maxHi) > 0 {
				maxHi = hi
			}
		}
		args[i] = t.expr(a.Value)
	}
	if op == "bit_not" && signedW > 0 {
		// the complement of a two's-complement word: -1 - a
		return ePrim("sub", eVal(valInt(big.NewInt(-1))), args[0]), true
	}
	if op == "bit_not" {
		// the complement within the type's word: `hi - a` for a range 0 .. 2**k - 1
		_, hi, _ := intTypeBounds(t.typeOf(c.Args[0].Value))
		if hi == nil || new(big.Int).And(new(big.Int).Add(hi, big.NewInt(1)), hi).Sign() != 0 {
			t.unsupported(c, "bit_not of a type whose range is not 0 .. 2**k - 1")
			return bad, true
		}
		return ePrim("sub", eVal(valInt(hi)), args[0]), true
	}
	nbits := maxHi.BitLen()
	if signedW > 0 {
		nbits = signedW
	}
	if nbits == 0 {
		nbits = 1
	}
	zero, one, two := eVal(valInt(big.NewInt(0))), eVal(valInt(big.NewInt(1))), eVal(valInt(big.NewInt(2)))
	pow2 := func(e T) T { return ePrim("ipow", two, e) }
	hash := fmt.Sprintf("%s'%d", op, nbits)
	if signedW > 0 {
		hash = fmt.Sprintf("%s's%d", op, nbits)
	}
	shiftResult := tyIntegral
	if op == "shift_left" && leftType != nil {
		if _, _, bounded := intTypeBounds(leftType); bounded {
			shiftResult = t.ty(leftType, c)
			encoded, _ := Encode(shiftResult)
			hash = fmt.Sprintf("%s'%x", hash, hashOf(string(encoded)))
		}
	}
	if !t.genDone[hash] {
		t.genDone[hash] = true
		p := func(n string) T { return param(n, tyIntegral, false) }
		var f T
		switch op {
		case "bit_and", "bit_or", "bit_xor":
			x, y := ePrim("rem", eVar("a"), two), ePrim("rem", eVar("b"), two)
			xy := ePrim("mul", eVar("x"), eVar("y"))
			var bit T
			switch op {
			case "bit_and":
				bit = xy
			case "bit_or":
				bit = ePrim("sub", ePrim("add", eVar("x"), eVar("y")), xy)
			default:
				bit = ePrim("sub", ePrim("add", eVar("x"), eVar("y")), ePrim("mul", two, xy))
			}
			wordMod := ePrim("ipow", two, eVal(valInt(big.NewInt(int64(nbits)))))
			asWord := func(v string) T { // the unsigned word of a two's-complement value
				if signedW == 0 {
					return eVar(v)
				}
				return ePrim("rem", ePrim("add", eVar(v), wordMod), wordMod)
			}
			var tail []T
			if signedW > 0 {
				half := ePrim("ipow", two, eVal(valInt(big.NewInt(int64(nbits-1)))))
				tail = []T{sCond(ePrim("le", half, eVar("r")), []T{sAssign("r", ePrim("sub", eVar("r"), wordMod))}, nil)}
			}
			body := []T{
				sDecl("r", tyIntegral, zero), sDecl("w", tyIntegral, one), sDecl("i", tyIntegral, one),
				sDecl("a", tyIntegral, asWord("a0")), sDecl("b", tyIntegral, asWord("b0")),
				sWhile(eVal(valBool(true)), nil, []T{
					sCond(ePrim("lt", eVal(valInt(big.NewInt(int64(nbits)))), eVar("i")), []T{sExit}, nil),
					sDecl("x", tyIntegral, x), sDecl("y", tyIntegral, y),
					sAssign("r", ePrim("add", eVar("r"), ePrim("mul", bit, eVar("w")))),
					sAssign("w", ePrim("mul", eVar("w"), two)),
					sAssign("a", ePrim("quot", eVar("a"), two)),
					sAssign("b", ePrim("quot", eVar("b"), two)),
					sAssign("i", ePrim("add", eVar("i"), one)),
				}),
			}
			body = append(body, tail...)
			result, value := tyIntegral, eVar("r")
			if signedW == 0 {
				result, value = unsignedBitsResult(value, nbits)
			}
			body = append(body, sRet(value))
			f = fn(hash, []T{p("a0"), p("b0")}, result, nil, nil, body)
		case "shift_left", "shift_right":
			amount := tyIntegral
			var require []T
			if signedW > 0 {
				// Checking the parameter at its binding reports RangeOverflow
				// and gives the prover the same upper and lower bounds.
				amount = tyRange("", big.NewInt(0), big.NewInt(int64(nbits-1)))
			} else {
				require = []T{ePrim("le", zero, eVar("n")), ePrim("lt", eVar("n"), eVal(valInt(big.NewInt(int64(nbits)))))}
			}
			prim := "mul"
			if op == "shift_right" {
				prim = "quot"
			}
			value := ePrim(prim, eVar("a"), pow2(eVar("n")))
			if op == "shift_right" && signedW == 0 {
				shiftResult, value = unsignedBitsResult(value, nbits)
			}
			f = fn(hash, []T{p("a"), param("n", amount, false)}, shiftResult, require, nil, []T{sRet(value)})
		case "multiply_high", "multiply_low":
			w := pow2(eVal(valInt(big.NewInt(64))))
			prim := "quot"
			if op == "multiply_low" {
				prim = "rem"
			}
			f = fn(hash, []T{p("a"), p("b")}, tyIntegral, nil, nil,
				[]T{sRet(ePrim(prim, ePrim("mul", eVar("a"), eVar("b")), w))})
		case "leading_zeros":
			f = fn(hash, []T{p("a0")}, tyIntegral, nil, nil, []T{
				sDecl("v", tyIntegral, eVar("a0")), sDecl("r", tyIntegral, eVal(valInt(big.NewInt(64)))),
				sWhile(eVal(valBool(true)), nil, []T{
					sCond(ePrim("le", eVar("v"), zero), []T{sExit}, nil),
					sAssign("v", ePrim("quot", eVar("v"), two)),
					sAssign("r", ePrim("sub", eVar("r"), one)),
				}),
				sRet(eVar("r")),
			})
		}
		t.gen = append(t.gen, f)
	}
	return eCall(hash, args), true
}

// glyphEnum: ti is a plain enumeration whose every member has a one-code-point glyph.
func glyphEnum(ti *check.TypeInfo) ([]int64, bool) {
	if ti == nil || ti.Kind != check.TkEnum || ti.EnumSubset || len(ti.EnumGlyphs) != len(ti.EnumNames) || len(ti.EnumNames) == 0 {
		return nil, false
	}
	codes := make([]int64, len(ti.EnumGlyphs))
	for k, g := range ti.EnumGlyphs {
		rs := []rune(g)
		if len(rs) != 1 {
			return nil, false
		}
		codes[k] = int64(rs[0])
	}
	return codes, true
}

// glyphCode: `CodePoint(b)` of a glyph-enumeration value `b`, the call of a generated function
// that answers the code point of the member's glyph.
func (t *translator) glyphCode(c *parse.CallExpr, rt *check.TypeInfo) (T, bool) {
	if t.proof || len(c.Args) != 1 || c.Args[0].Name.Name != "" || c.Args[0].Mutable {
		return nil, false
	}
	at := t.typeOf(c.Args[0].Value)
	codes, ok := glyphEnum(at)
	if !ok {
		return nil, false
	}
	name := "glyph'" + t.nameOf(at)
	if !t.genDone[name] {
		t.genDone[name] = true
		enum := t.nameOf(at)
		var pats []T
		var bodies [][]T
		for k, code := range codes {
			pats = append(pats, patLit(enum, k))
			bodies = append(bodies, []T{sRet(eVal(valInt(big.NewInt(code))))})
		}
		t.gen = append(t.gen, fn(name, []T{param("x", t.ty(at, c), false)}, t.ty(rt, c),
			nil, nil, []T{sCase(eVar("x"), pats, bodies)}))
	}
	return eCall(name, []T{t.expr(c.Args[0].Value)}), true
}

// glyphTry: `E'try(c)` of a glyph enumeration E and a code point c: the member whose glyph is
// c, or NONE (R-02-GLYPH-6).
func (t *translator) glyphTry(c *parse.CallExpr, rt *check.TypeInfo) (T, bool) {
	if t.proof {
		return nil, false
	}
	codes, ok := glyphEnum(rt)
	if !ok {
		return nil, false
	}
	at := t.typeOf(c.Args[0].Value)
	if at == nil || at.Kind != check.TkChar {
		return nil, false
	}
	enum := t.nameOf(rt)
	name := "try'" + enum
	if !t.genDone[name] {
		t.genDone[name] = true
		var body []T
		for k, code := range codes {
			body = append(body, sCond(ePrim("eq", eVar("x"), eVal(valInt(big.NewInt(code)))),
				[]T{sRet(promoted(eVal(valLit(enum, k))))}, nil))
		}
		body = append(body, sRet(eVal(valNone)))
		t.gen = append(t.gen, fn(name, []T{param("x", t.ty(at, c), false)}, tyOpt(t.ty(rt, c)), nil, nil, body))
	}
	return eCall(name, []T{t.expr(c.Args[0].Value)}), true
}

// enumFromCode reads the checked static member selection T'code(n).
func (t *translator) enumFromCode(c *parse.CallExpr) (T, bool) {
	if check.CodeAttrCall(c) == nil || len(c.Args) != 1 || !positionalArgs(c) {
		return nil, false
	}
	ti := t.typeOf(c)
	if ti == nil || ti.Kind != check.TkEnum || ti.EnumSubset {
		return nil, false
	}
	code, ok := parse.StaticInt(c.Args[0].Value)
	if !ok {
		return nil, false
	}
	ordinal := check.CodeOrdinal(ti, code)
	if ordinal < 0 {
		return nil, false
	}
	return eVal(valLit(t.nameOf(ti), ordinal)), true
}

// codePointOfNumber: `CodePoint'code(n)` is a checked scalar literal for static n
// and returns @CodePoint for run-time n (R-02-CODE-3).
func (t *translator) codePointOfNumber(c *parse.CallExpr) (T, bool) {
	a, ok := c.Func.(*parse.AttrExpr)
	if !ok || a.Attr.Name != "code" || len(c.Args) != 1 || c.Args[0].Name.Name != "" || c.Args[0].Mutable {
		return nil, false
	}
	id, ok := a.X.(*parse.IdentExpr)
	if !ok {
		return nil, false
	}
	sym := t.cr.Refs[id]
	if sym == nil || sym.Kind != check.SymType || sym.Type == nil || sym.Type.Kind != check.TkChar || !t.intOperand(c.Args[0].Value) {
		return nil, false
	}
	if rt := t.typeOf(c); rt != nil && rt.Kind == check.TkRef {
		// a run-time `n` gives `@CodePoint`: NONE when `n` is not a scalar value (R-02-CODE-3)
		name := "cp'try'code"
		if !t.genDone[name] {
			t.genDone[name] = true
			lo, hi := eVal(valInt(big.NewInt(0))), eVal(valInt(big.NewInt(0x10FFFF)))
			sLo, sHi := eVal(valInt(big.NewInt(0xD800))), eVal(valInt(big.NewInt(0xDFFF)))
			codePoint := t.ty(sym.Type, c)
			present := []T{sDecl("y", codePoint, eVar("x")), sRet(promoted(eVar("y")))}
			body := []T{
				sCond(ePrim("lt", eVar("x"), lo), []T{sRet(eVal(valNone))}, nil),
				sCond(ePrim("lt", hi, eVar("x")), []T{sRet(eVal(valNone))}, nil),
				// Keep each successful scalar interval separate at its checked binding.
				sCond(ePrim("lt", eVar("x"), sLo), present, nil),
				sCond(ePrim("le", eVar("x"), sHi), []T{sRet(eVal(valNone))}, nil),
			}
			t.gen = append(t.gen, fn(name, []T{param("x", tyIntegral, false)}, tyOpt(codePoint), nil, nil, append(body, present...)))
		}
		return eCall(name, []T{t.expr(c.Args[0].Value)}), true
	}
	n, ok := parse.StaticInt(c.Args[0].Value)
	if !ok {
		return nil, false
	}
	return eVal(valInt(big.NewInt(n))), true
}

// discreteStep: `succ(v)`, `pred(v)` and `ordinal(v)` of a value of an enumeration or of an
// integer range without holes (R-17-DISC-1, R-17-DISC-2). `succ` of the last and `pred` of the
// first value is a RangeOverflow, as in the library: the enumeration forms state it by binding 1
// to the range 0..0; the range forms bind the neighbour to the type itself.
func (t *translator) discreteStep(c *parse.CallExpr, op string) (T, bool) {
	at := t.typeOf(c.Args[0].Value)
	if at == nil {
		return nil, false
	}
	arg := []T{t.expr(c.Args[0].Value)}
	switch {
	case at.Kind == check.TkEnum && !at.EnumSubset && len(at.EnumNames) > 0:
		enum := t.nameOf(at)
		name := op + "'" + enum
		if !t.genDone[name] {
			t.genDone[name] = true
			n := len(at.EnumNames)
			x := eVar("x")
			var pats, requires, ensures, body []T
			var arms [][]T
			for k := 0; k < n; k++ {
				pats = append(pats, patLit(enum, k))
				switch {
				case op == "ordinal":
					arms = append(arms, []T{sRet(eVal(valInt(big.NewInt(int64(k + 1)))))})
				case op == "succ" && k+1 < n:
					arms = append(arms, []T{sRet(eVal(valLit(enum, k+1)))})
				case op == "pred" && k > 0:
					arms = append(arms, []T{sRet(eVal(valLit(enum, k-1)))})
				case at.EnumCyclic && op == "succ":
					// a cyclic enumeration has no last value: the first follows it (R-02-CYCLIC-1)
					arms = append(arms, []T{sRet(eVal(valLit(enum, 0)))})
				case at.EnumCyclic && op == "pred":
					arms = append(arms, []T{sRet(eVal(valLit(enum, n-1)))})
				default:
					zero, one := eVal(valInt(big.NewInt(0))), eVal(valInt(big.NewInt(1)))
					overflow := sDecl("edge", tyRange("", big.NewInt(0), big.NewInt(0)), ePrim("add", zero, one))
					if t.proof {
						// Check the endpoint at the call and refine it before the case.
						edge := eVal(valLit(enum, k))
						requires = append(requires, ePrim("ne", x, edge))
						body = append(body, sCond(ePrim("eq", x, edge), []T{overflow}, nil))
						arms = append(arms, []T{sRet(edge)})
					} else {
						arms = append(arms, []T{overflow, sRet(x)})
					}
				}
			}
			var res T = t.ty(at, c)
			if op == "ordinal" {
				res = tyIntegral
			}
			if t.proof && op != "ordinal" {
				if t.px.instNames == nil {
					t.px.instNames = map[string]bool{}
				}
				t.px.instNames[name] = true
				if n > 1 && !at.EnumCyclic {
					excluded := n - 1
					if op == "succ" {
						excluded = 0
					}
					ensures = []T{ePrim("ne", eVar("result"), eVal(valLit(enum, excluded)))}
				}
			}
			body = append(body, sCase(x, pats, arms))
			t.gen = append(t.gen, fn(name, []T{param("x", t.ty(at, c), false)}, res, requires, ensures, body))
		}
		return eCall(name, arg), true
	case (at.Kind == check.TkRange || at.Kind == check.TkByte) && isIntLike(at):
		lo, hi, ok := intTypeBounds(at)
		if !ok || !t.plainRange(at) {
			return nil, false
		}
		ty := t.ty(at, c)
		name := op + "'" + t.nameOf(at)
		if !t.genDone[name] {
			t.genDone[name] = true
			one := eVal(valInt(big.NewInt(1)))
			var body []T
			switch op {
			case "ordinal":
				body = []T{sRet(ePrim("add", ePrim("sub", eVar("x"), eVal(valInt(lo))), one))}
			case "succ":
				body = []T{sDecl("y", ty, ePrim("add", eVar("x"), one)), sRet(eVar("y"))}
				if check.WrapsAtEnds(at) {
					// an integer type on a modular scale: the last residue is followed by the first
					body = append([]T{sCond(ePrim("eq", eVar("x"), eVal(valInt(hi))), []T{sRet(eVal(valInt(lo)))}, nil)}, body...)
				}
			default:
				body = []T{sDecl("y", ty, ePrim("sub", eVar("x"), one)), sRet(eVar("y"))}
				if check.WrapsAtEnds(at) {
					body = append([]T{sCond(ePrim("eq", eVar("x"), eVal(valInt(lo))), []T{sRet(eVal(valInt(hi)))}, nil)}, body...)
				}
			}
			var res T = ty
			if op == "ordinal" {
				res = tyIntegral
			}
			t.gen = append(t.gen, fn(name, []T{param("x", ty, false)}, res, nil, nil, body))
		}
		return eCall(name, arg), true
	}
	return nil, false
}

// plainRange: the integer type has no excluded holes (every integer between its bounds is a value).
func (t *translator) plainRange(ti *check.TypeInfo) bool {
	if m, ok := t.ty(ti, nil).(map[string]T); ok {
		if r, ok := m["range"].(map[string]T); ok {
			if ex, ok := r["except"].([]T); ok && len(ex) > 0 {
				return false
			}
		}
	}
	return true
}

// discreteVal: `val(T, n)` and `try_val(T, n)` of an enumeration or an integer range without holes
// (R-17-DISC-2, R-17-DISC-3): the value at the 1-based position n. `val` outside 1..count(T) is a
// RangeOverflow (the range forms bind the value to the type; the enumeration form binds 1 to the
// range 0..0), `try_val` answers NONE.
func (t *translator) discreteVal(c *parse.CallExpr, op string) (T, bool) {
	if c.Args[0].Name.Name != "" || c.Args[1].Name.Name != "" || c.Args[0].Mutable || c.Args[1].Mutable {
		return nil, false
	}
	id, ok := c.Args[0].Value.(*parse.IdentExpr)
	if !ok {
		return nil, false
	}
	sym := t.cr.Refs[id]
	if sym == nil || sym.Kind != check.SymType || sym.Type == nil || !t.intOperand(c.Args[1].Value) {
		return nil, false
	}
	at := sym.Type
	one := eVal(valInt(big.NewInt(1)))
	try := op == "try_val"
	if t.proof && try {
		return nil, false
	}
	var ordinalType T = tyIntegral
	var res T
	var body []T
	name := op + "'" + t.nameOf(at)
	switch {
	case at.Kind == check.TkEnum && !at.EnumSubset && len(at.EnumNames) > 0:
		if t.proof {
			ordinalType = tyRange("ordinal for "+t.nameOf(at), big.NewInt(1), big.NewInt(int64(len(at.EnumNames))))
		}
		enum := t.nameOf(at)
		res = t.ty(at, c)
		out := res
		if try {
			out = tyOpt(res)
		}
		res = out
		for k := range at.EnumNames {
			var lit T = eVal(valLit(enum, k))
			if try {
				lit = promoted(lit)
			}
			body = append(body, sCond(ePrim("eq", eVar("n"), eVal(valInt(big.NewInt(int64(k+1))))), []T{sRet(lit)}, nil))
		}
		if try {
			body = append(body, sRet(eVal(valNone)))
		} else {
			body = append(body,
				sDecl("edge", tyRange("", big.NewInt(0), big.NewInt(0)), ePrim("add", eVal(valInt(big.NewInt(0))), one)),
				sRet(eVal(valLit(enum, 0))))
		}
	case (at.Kind == check.TkRange || at.Kind == check.TkByte) && isIntLike(at):
		lo, hi, ok := intTypeBounds(at)
		if !ok || !t.plainRange(at) {
			return nil, false
		}
		if t.proof {
			// On a contiguous range, binding low + n - 1 checks precisely
			// that the one-based ordinal is between 1 and the cardinality.
			offset := ePrim("sub", t.expr(c.Args[1].Value), one)
			return eConv(t.ty(at, c), ePrim("add", eVal(valInt(lo)), offset), 0), true
		}
		ty := t.ty(at, c)
		val := ePrim("sub", ePrim("add", eVal(valInt(lo)), eVar("n")), one)
		if try {
			res = tyOpt(ty)
			body = []T{
				sCond(ePrim("lt", eVar("n"), one), []T{sRet(eVal(valNone))}, nil),
				sCond(ePrim("lt", eVal(valInt(new(big.Int).Add(new(big.Int).Sub(hi, lo), big.NewInt(1)))), eVar("n")), []T{sRet(eVal(valNone))}, nil),
				sDecl("y", ty, val), sRet(promoted(eVar("y")))}
		} else {
			res = ty
			body = []T{
				sCond(ePrim("lt", eVar("n"), one), []T{sDecl("edge", tyRange("", big.NewInt(0), big.NewInt(0)), ePrim("add", eVal(valInt(big.NewInt(0))), one))}, nil),
				sDecl("y", ty, val), sRet(eVar("y"))}
		}
	default:
		return nil, false
	}
	if !t.genDone[name] {
		t.genDone[name] = true
		t.gen = append(t.gen, fn(name, []T{param("n", ordinalType, false)}, res, nil, nil, body))
	}
	ordinal := t.expr(c.Args[1].Value)
	if t.proof {
		ordinal = eConv(ordinalType, ordinal, 0)
	}
	return eCall(name, []T{ordinal}), true
}

// wordCall: a call of a function declared `is intrinsic "brava.as_word"` (the Parse package's
// conversions between the Parser layouts, a thunk's word): the value read as another type of the
// same machine word. The core's types of Parser(T) for every T are one node layout, so the
// conversion is its argument (the first argument; later ones only bind a type).
func (t *translator) wordCall(c *parse.CallExpr, sym *check.Symbol) (T, bool) {
	if t.proof || sym == nil {
		return nil, false
	}
	fd := declFn(sym)
	if fd == nil || fd.IntrinsicName != "brava.as_word" {
		return nil, false
	}
	if v, ok := t.pvConversion(c, fd); ok {
		return v, true
	}
	if len(c.Args) == 0 {
		return nil, false
	}
	if fd.Name.Name == "thunk_word" && len(c.Args) == 1 {
		// the machine word that names a closure is an address: the oracle's answer, a function of
		// the closure value (one gateway step `Parse.thunk_word`, rationale 27 section 8)
		ft := t.typeOf(c.Args[0].Value)
		rt := t.typeOf(c)
		if ft == nil || rt == nil {
			t.unsupported(c, "the word of a closure with no resolved type")
			return bad, true
		}
		ps := []T{t.ty(ft, c)}
		res := t.ty(rt, c)
		enc, _ := Encode(map[string]T{"p": ps, "r": res})
		const name = "Parse.thunk_word"
		if t.gwSig == nil {
			t.gwSig = map[string]string{}
		}
		if _, seen := t.gwSig[name]; !seen {
			t.gwSig[name] = string(enc)
			t.userGws = append(t.userGws, gateway(name, ps, res))
		}
		return eGateway(name, t.expr(c.Args[0].Value)), true
	}
	if rt := t.typeOf(c); rt != nil && t.typeOf(c.Args[0].Value) != nil {
		a, _ := Encode(t.ty(rt, c))
		b, _ := Encode(t.ty(t.typeOf(c.Args[0].Value), c))
		if string(a) != string(b) {
			t.unsupported(c, "a machine-word reading %s between two core types", fd.Name.Name)
			return bad, true
		}
	}
	return t.expr(c.Args[0].Value), true
}

// hasLibPkg: the program loads the library package pkg.
func (t *translator) hasLibPkg(pkg string) bool {
	if t.libPkgSeen == nil {
		t.libPkgSeen = map[string]bool{}
		for _, p := range t.libPkg {
			t.libPkgSeen[p] = true
		}
	}
	return t.libPkgSeen[pkg]
}

// accessPath returns the local name and dotted key of a stable member read.
func accessPath(e parse.Expr) (*parse.IdentExpr, string) {
	switch x := e.(type) {
	case *parse.IdentExpr:
		return x, x.Name.Name
	case *parse.MemberExpr:
		if root, name := accessPath(x.Object); root != nil {
			return root, name + "." + x.Member.Name
		}
	}
	return nil, ""
}

// narrowedPath reports whether an enclosing guard narrowed the read.
func (t *translator) narrowedPath(e parse.Expr) bool {
	_, path := accessPath(e)
	_, ok := t.narrow[path]
	return ok
}

// mapAtList: `m.at(keys)` of a Map, the List of the values of the keys in order (R-09-IDX-13); a
// key the map lacks panics as a subscript does. A generated function `mapAt'<Map>` loops over
// the keys.
func (t *translator) mapAtList(x *parse.IndexExpr, mt *check.TypeInfo) T {
	mty := t.ty(mt, x)
	enc, _ := Encode(mty)
	h := fnv.New32a()
	h.Write(enc)
	name := fmt.Sprintf("mapAt'%08x", h.Sum32())
	kty := t.ty(typeArg(mt, mt.Key, 0), x)
	vty := t.ty(typeArg(mt, mt.Value, 1), x)
	lk := tyList(kty)
	lv := tyList(vty)
	if !t.genDone[name] {
		t.genDone[name] = true
		one := eVal(valInt(big.NewInt(1)))
		body := []T{
			sDecl("out", lv, eCall(t.emptyOf("List", lv, x), nil)),
			sDecl("i", tyIntegral, one),
			sWhile(ePrim("le", eVar("i"), ePrim("count", eVar("ks"))), nil, []T{
				sAssign("out", ePrim("append", eVar("out"), ePrim("mapAt", eVar("m"), ePrim("index", eVar("ks"), eVar("i"))))),
				sAssign("i", ePrim("add", eVar("i"), one)),
			}),
			sRet(eVar("out")),
		}
		t.gen = append(t.gen, fn(name, []T{param("m", mty, false), param("ks", lk, false)}, lv, nil, nil, body))
	}
	return eCall(name, []T{t.expr(x.Array), t.expr(x.Index)})
}

// slotRetName: the record type of the results of an instance of the slot name: the name carries the
// types of the results, so two instances of a generic slot have two records.
func slotRetName(name string, ftys []T) string {
	enc, _ := Encode(ftys)
	return fmt.Sprintf("Ret'%s'%x", name, hashOf(string(enc)))
}

// taskStep (rationale 27 section 8): `Task.start(scope, f, args...)` and `Task.detach(scope, f, args...)`
// start the task `f(args...)` in a scope. The host runs the task, so the core sees one gateway step
// over the scope and the arguments the task takes over (an owner passes as a borrowed argument, the
// scope's `with` releases it): `Task.detach` answers `boolean`, `Task.start` the handle record
// `Task(T)`. The function `f` is translated as any function of the program, but nothing of it runs
// in the core. Only a plain function name is accepted for `f`.
func (t *translator) taskStep(c *parse.CallExpr, name string) (T, T, bool) {
	if t.proof || (name != "Task.start" && name != "Task.detach") || len(c.Args) < 2 {
		return nil, nil, false
	}
	if id, ok := c.Args[1].Value.(*parse.IdentExpr); !ok || t.typeOf(id) == nil || t.typeOf(id).Kind != check.TkFunc {
		t.unsupported(c, "%s of anything but a named function", name)
		return bad, bad, true
	}
	var ps, es []T
	for i, a := range c.Args {
		if i == 1 {
			continue
		}
		if a.Mutable || a.Name.Name != "" {
			t.unsupported(c, "a named or `mutable` argument to %s", name)
			return bad, bad, true
		}
		at := t.typeOf(a.Value)
		if at == nil {
			t.unsupported(c, "an argument of %s of unknown type", name)
			return bad, bad, true
		}
		if t.releasable(at) || t.holdsReleasable(at) {
			// an owner the task takes over: a handle is no gateway parameter (the host cannot hold a
			// core handle), the owner's `with` still releases it, so the step does not carry it
			if _, ok := a.Value.(*parse.IdentExpr); !ok {
				t.unsupported(c, "an argument of %s that holds a resource and is not a name", name)
				return bad, bad, true
			}
			continue
		}
		ps = append(ps, t.ty(at, c))
		es = append(es, t.expr(a.Value))
	}
	var res T = "boolean"
	if name == "Task.start" {
		if rt := t.typeOf(c); rt != nil && rt.Kind != check.TkBad {
			res = t.ty(rt, c)
		} else if ft := t.typeOf(c.Args[1].Value); len(ft.Returns) == 1 && ft.Returns[0] != nil {
			// the handle of the task function's result type, named as the instance of Task(R)
			res = tyRecord("Task("+check.DisplayName(t.cr, ft.Returns[0])+")", nil, nil)
		} else {
			// the task function returns nothing: the handle is `Task(Unit)`
			res = tyRecord("Task(Unit)", nil, nil)
		}
	}
	return t.gatewayStep(name, ps, res, es), res, true
}

// unitInstanceSubst: the type arguments of a generic slot called on the generic class written with no
// argument (`Task()`, the instance at the unit type): each type parameter of that parameter's
// instance is the unit.
func unitInstanceSubst(params []*check.TypeInfo, args []parse.Argument, t *translator) map[string]*check.TypeInfo {
	sub := map[string]*check.TypeInfo{}
	for i, p := range params {
		if p == nil || i >= len(args) || p.InstanceOf == nil && p.Kind != check.TkClass {
			continue
		}
		at := t.typeOf(args[i].Value)
		if at == nil || at.Kind != check.TkClass || len(at.Params) != 0 || at.InstanceOf != nil {
			continue
		}
		for _, q := range p.Params {
			if q != nil && q.Kind == check.TkTypeParam {
				sub[q.ParamName] = &check.TypeInfo{Kind: check.TkUnit}
			}
		}
	}
	return sub
}

// hostConstant: a package constant with no initialiser (`Platform.OS`: the target the program runs
// on) is a value the host supplies, so the run reads it as the answer of the gateway of its name, a
// guarded oracle answer of its declared type (every answer the theorems quantify over).
func (t *translator) hostConstant(pkg, sym *check.Symbol, ti *check.TypeInfo, at parse.Node) (T, bool) {
	var init parse.Expr
	switch d := sym.Decl.(type) {
	case *parse.ConstDecl:
		init = d.Init
	case *parse.TypedVarDecl:
		init = d.Init
	default:
		return nil, false
	}
	if init != nil || t.proof {
		return nil, false
	}
	if ti == nil {
		ti = sym.Type
	}
	if ti == nil {
		return nil, false
	}
	return t.gatewayStep(pkg.Name+"."+sym.Name, nil, t.ty(ti, at), nil), true
}

// userOperator: `a + b`, `a - b`, `a * b` whose left operand is a class or group with an operator
// function of that name over the operand types (R-01-OP_OVERLOAD-1) is a call of it.
func (t *translator) userOperator(x *parse.BinaryExpr) (T, bool) {
	lt, rt := t.typeOf(x.Left), t.typeOf(x.Right)
	if lt == nil || rt == nil || (lt.Kind != check.TkClass && lt.Kind != check.TkGroup) {
		return nil, false
	}
	op := map[scan.TokenKind]string{scan.PLUS: "+", scan.MINUS: "-", scan.STAR: "*"}[x.Op]
	same := func(a, b *check.TypeInfo) bool {
		if a == b {
			return true
		}
		if a == nil || b == nil || a.Kind != b.Kind {
			return false
		}
		return (a.Kind == check.TkClass || a.Kind == check.TkGroup) && len(a.Fields) > 0 && t.nameOf(a) == t.nameOf(b)
	}
	aggregate := rt.Kind == check.TkClass || rt.Kind == check.TkGroup
	match := func(fd *parse.FunctionDecl, cr *check.CheckResult) bool {
		if fd == nil || fd.Name.Name != op || len(fd.Params) != 2 || cr == nil {
			return false
		}
		sym := cr.Symbols[fd]
		if sym == nil || sym.Type == nil || len(sym.Type.Params) != 2 || len(sym.Type.Returns) != 1 || !same(sym.Type.Params[0], lt) {
			return false
		}
		p1 := sym.Type.Params[1]
		if aggregate {
			return same(p1, rt)
		}
		return p1 != nil && p1.Kind != check.TkClass && p1.Kind != check.TkGroup
	}
	call := func(fd *parse.FunctionDecl) (T, bool) {
		core, ok := t.callee(fd)
		if !ok {
			return nil, false
		}
		return eCall(core, []T{t.expr(x.Left), t.expr(x.Right)}), true
	}
	for fd := range t.fnName {
		if match(fd, t.cr) {
			return call(fd)
		}
	}
	for fd, cr := range t.others {
		if match(fd, cr) {
			return call(fd)
		}
	}
	return nil, false
}

// unresolvedType reports whether the checker left any collection type
// arguments for the expression's context to supply.
func (t *translator) unresolvedType(e parse.Expr) bool {
	rt := t.typeOf(e)
	if rt != nil && rt.Kind == check.TkCollection {
		return typeArg(rt, rt.Key, 0) == nil || typeArg(rt, rt.Value, 1) == nil
	}
	return rt == nil || (rt.Kind == check.TkSequence || rt.Kind == check.TkSet) && typeArg(rt, rt.Elem, 0) == nil
}

// rawAddressProof: the proof of a runtime unit, where an optional `@Byte` is
// a raw address and not a Byte (R-00-TIER-4): its narrowing by `x?` is not
// read as the present Byte value (finding #2259 narrows the value of any
// other optional in both modes).
func (t *translator) rawAddressProof() bool {
	return t.proof && t.cr != nil && t.cr.RuntimeUnit
}

// runtimeRawAddress is the runtime unit's raw-memory carve-out in proof mode
// (check.rule_bind_types: `@Byte` is the raw address of a heap value, so a
// List, a String among them, a Set, a Map or a Channel binds to an `@Byte`
// parameter or local). The binding reinterprets the value's storage; it
// converts no element, so it raises no obligation: proof stops at the
// runtime's raw memory (R-00-TIER-4, R-16-INTR-16). The address is opaque.
func (t *translator) runtimeRawAddress(e parse.Expr, ti *check.TypeInfo) (T, bool) {
	if !t.proof || !t.cr.RuntimeUnit || ti == nil || ti.Kind != check.TkRef || ti.Elem == nil || ti.Elem.Kind != check.TkByte {
		return nil, false
	}
	at := t.typeOf(e)
	if at == nil {
		return nil, false
	}
	switch check.AsList(at).Kind {
	case check.TkSequence, check.TkSet, check.TkCollection, check.TkChannel:
		return eOpaque(t.ty(ti, e), nil, "the raw address of a runtime heap value (R-00-TIER-4)", "", true), true
	}
	return nil, false
}

// namedNumberAs: in proof mode a named number bound to a float or decimal
// slot is its exact value in the slot's type, as the literal is
// (R-02-NAMEDNUM-4, finding #2926).
func (t *translator) namedNumberAs(e parse.Expr, ti *check.TypeInfo) (T, bool) {
	id, ok := e.(*parse.IdentExpr)
	if !t.proof || kindOf(ti) == nkNone || !ok {
		return nil, false
	}
	sym := t.cr.Refs[id]
	if sym == nil || sym.Kind != check.SymConstant {
		return nil, false
	}
	if cd, ok := sym.Decl.(*parse.ConstDecl); !ok || cd.Typ != nil {
		return nil, false
	}
	r, ok := t.inlineConstant(id, ti)
	if !ok {
		return nil, false
	}
	if m, isMap := r.(map[string]T); isMap {
		if _, isVal := m["val"]; isVal {
			return r, true
		}
	}
	return nil, false
}

// proofBind is what proof mode binds e to a slot of type ti by its value or
// its range: the obligation of a range bind, or a named number's exact value.
func (t *translator) proofBind(e parse.Expr, ti *check.TypeInfo) (T, bool) {
	if v, ok := t.rangeBindObligation(e, ti); ok {
		return v, true
	}
	return t.namedNumberAs(e, ti)
}
