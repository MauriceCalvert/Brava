package lower

import (
	"bravac/lower/facts"
	"fmt"
	"math/big"
	"os"
	"runtime"
	"slices"
	"strconv"
	"strings"

	"bravac/check"
	"bravac/lower/ir"
	"bravac/oir"
	"bravac/parse"
	"bravac/scan"
)

// The OIR emitter (phase P5, docs/implement/rc_migration_plan.md 1.5 and 3.3 P5; D-RC-5:
// full ANF with a new emitter). It writes one function from its completed
// and validated OIR: control flow from the OIR's blocks, every variable a
// stack slot (mem2reg promotes them), every instruction by its class, its
// operation and its operands' values, every copy and drop where the OIR
// placed it. It never lowers a source expression: an operation's operands
// are OIR variables, and the source node is read only for what the
// operation is (its operator, its callee, its literal, its type).
//
// Coverage grows by operation and by representation: an instruction or a
// variable type the emitter does not carry refuses the whole function
// (oirRefusal, recovered by run), which the old lowering then takes. What
// it carries today (the P5 slice, widened by r7b and r7c):
//
//   - types: Boolean, integer ranges and Integral on the 64-bit word,
//     wide ranges and the 128-bit Integral (i128), unsigned 64-bit
//     words, Byte (i8), CodePoint, enumerations, binary64 and binary32
//     reals, delta values (i128 scaled), String, `@T` (inline option or
//     the pointer), Lists of any of those (counted elements included),
//     Sets of scalars or Strings, Maps of scalar or String keys,
//     function values (closure records), groups, classes (Releasable
//     ones linear: moved and borrowed only), generic instances of the
//     unit's own, counted unions;
//   - statements: every control-flow form the builder lowers to blocks
//     (if/elsif/else, case over a discrete value or a union, loop,
//     while, for over a range (with a step), a List, a String or
//     `xs'range`, exit, next, return of one value or several), bindings
//     and assignments, destructuring, compound assignment, assert,
//     require, ensure, panics of a String or a typed payload;
//   - operations: literals, arithmetic and comparisons as the old path
//     computes them (realArithV, emitDeltaMulDiv, emitOverflowArith),
//     conversions, f-strings, String and List `&`, calls of the unit's
//     functions and generic instances (loans included), constructors,
//     calls of another unit's Brava functions, of runtime-served
//     externals of scalars and Strings, of intrinsic-bound functions
//     (one routing predicate each, shared with lowerCall, call_plain.go),
//     calls through function values, the Set and Map operations,
//     group/List/variant construction, injections, copy with changes,
//     fields and variant payload fields, `count`, `xs[i]`, `s[i]`,
//     `append` (D-RC-4: in place when the run-time count says the holder
//     is the sole one, else a copy), Math.quotient/remainder, type
//     attributes, Io.print_line / Io.print.
//
// Panics: longjmp, as the old path, until P6 (D-RC-14). The OIR's panic
// edges are not emitted; a panic leaves the frame's owned values to the
// program's end, as an old frame does today (#793).

type oirRefusal string

type oirEmitter struct {
	// callBlock, callAt: the block and index of the call instruction being
	// emitted (call), for the rebinding test of rebind.go
	callBlock *oir.Block
	callAt    int
	// fieldDefer: in a template constructor's in-place variant, the
	// collection field rebuilt from itself whose append is finished at
	// the closing construction (rebind.go fieldAppendDefer, finding #2281),
	// by the variable the construction takes
	fieldDefer map[int]fieldDeferred
	// coro: the body of a lazy generator (lazy.go): its entry takes the
	// iterator and the stream, each yield suspends
	coro bool
	// viewOp is the operation being emitted whose Iterable operands are
	// read as Lists (iterView), with their views; rawArg: operands it
	// passes as they are (an Iterable(T) parameter of a call)
	viewOp *oir.Instr
	views  map[int]value
	rawArg map[int]bool
	// listRes: the Iterable results of calls bound to a List variable,
	// each made the List it accumulates by its call (the call's panic
	// edge the collection's); listAt: the one being defined (lazy.go)
	listRes map[int]*check.TypeInfo
	listAt  int
	// fitProven: the copy being fitted binds a value proven inside the
	// variable's type (provenInterval), so fitWide adds no check.
	fitProven      bool
	approxBindings map[*parse.BinaryExpr]*check.TypeInfo
	// bytesAt: the results of `s.bytes()`, the List(Byte) of the String's
	// UTF-8 encoding, iterated (the only use carried)
	bytesAt map[int]bool
	// staticAt are the variables a package constant's static List is
	// read into (static_const.go).
	staticAt map[int]*check.StaticValue
	// bigAt: the variables holding an Integral named number past the
	// signed word (its exact value)
	bigAt map[int]*big.Int
	// staticAgg are the variables a package constant's static range value
	// or optional scalar is read into (findings #1475, #1476)
	staticAgg map[int]*check.StaticValue
	l         *lowerer
	fd        *parse.FunctionDecl
	f         *oir.Func
	u         *oir.Unit
	name      string
	sig       ir.Signature
	fn        *ir.Function

	ti   []*check.TypeInfo // each variable's type
	ll   []string          // each variable's LLVM type
	slot []string          // each variable's stack slot (a `mutable` parameter: the caller's)
	used []bool

	debugDropSlot string // holds an owned value while its debugger-visible slot is cleared

	reach       []bool
	peeps       map[int]*peepDiamond // LR7: the diamonds emitted as selects (oir_select.go)
	params      map[int]int      // variable -> parameter index
	rng         map[int][2]int   // a range value: its bounds' variables (no run-time representation)
	posRange    map[int]int      // `xs\'range`: the List or String whose positions it ranges over
	posCount    map[int]value    // the count of a posRange's List, read where the range is
	typeRng     map[int][2]int64 // a discrete type's `T'range`: its static first and last values (iterated only)
	typeRngTI   map[int]*check.TypeInfo
	asTypedAt   map[int]bool                   // Parse's as_typed result, typed by its destination (typeNones)
	typeHoles   map[int][]memberRun            // a holed type's `T'range` (typeRng: its member positions 0 .. n-1)
	packs       map[string]bool                // registers holding the pack of a call of several results (unpack, W3)
	emptyAt     map[int]check.TypeKind         // an empty collection literal typed by its destination (typeNones)
	genericAt   map[int]*check.TypeInfo        // a generic group's construction typed by the instance it is bound to (typeNones)
	typeRngWide map[int][2]*big.Int            // `T'range` of a 128-bit or word type read as a value: its exact bounds
	frameSyms   map[string]*check.Symbol       // the frame locals (inline BoundedLists) by name (oir_frame.go)
	frameTemp   map[int]bool                   // the frame blocks that are a call's result, not a local (frameTemps)
	frame       map[int]*oirFrame              // their variables' blocks
	pqf         map[int]*pqFrame               // the frame-form BoundedPriorityQueue locals' variables (bounded_pq.go)
	pqOps       map[*parse.CallExpr]check.PQOp // the calls run in place on them
	pqTmp       map[int]bool                   // the temporaries their rebindings bind
	pqChecks    []*oir.Instr                   // the capacity checks of the rebinding being emitted
	fgroup      map[int]*frameGroup            // the frame groups (oir_frame_group.go)
	vpExpect    *oir.Instr                     // a call that must be written through its by-value-parameter variant (inline_value_vp.go)
	vpPending   [][2]int                      // the payload-pointer parameters a by-value-parameter variant copies at its entry (value, parameter index)
	sretInl     *frameGroup                    // the by-value variable the call being emitted writes its result into (sub-step 7.4)
	inlDefOn    bool                           // the instruction being emitted is a call defining the by-value variable inlDefV
	inlDefV     int
	inlStored   bool // ... and e.store has given it its value
	inlInPlace  bool // ... and the call's result, a block or null for an optional, is its slot's value (inline_value_opt.go)
	inlTake     map[*oir.Instr]bool            // the reads of a by-value variable that move its reference out (oir_inline_value.go inlineTake)
	escape      map[int]value                  // a frame local's heap copy read by the instruction being emitted
	escapeDrop  map[int]bool                   // the escape copies of borrowed operands, dropped after the instruction (takeEscapeCopy)
	sretBlock   string                         // the frame block the call being emitted writes its result into (.sret)
	selects     map[*parse.SelectStmt]*oirSelect
	litBlock    string                    // the frame block a Set or Map literal is built in (frameLiteral)
	fieldLit    map[int]*oir.Instr        // a literal written into an inline field's block by its construction (inlineFieldLits)
	rangeBinds  map[parse.Expr]bool       // the range values checked at their binding (RangeBindChecks): checked yet (rangeBindAt)
	sinkDrop    map[*oir.Instr]*oir.Instr // an object's drop emitted after this instruction (inlineFieldInPlace)
	sinkOwn     map[*oir.Instr]*oir.Instr // under panics by return: a sunk drop this instruction's edge runs first (#1165)
	iterHold    map[int]int               // an iterator over an inline field read in place: the object it holds (inlineFieldInPlace)
	holdSlot    map[int]string            // that iterator's slot holding the object's reference
	// viewSlots: a borrowed iterator over a Map, its slots holding the Map
	// and the ordered view it walks, a copy given back at its drop
	// (coll_ordered, finding #2091)
	viewSlots map[int][2]string
	iter      map[int]*oirIter    // an iterator's state
	mutable   map[int]bool        // a `mutable` binding (debug: its in-place updates assert the sole holder)
	skip      map[*oir.Instr]bool // instructions an earlier one emitted (the D-RC-4 rewrite)
	// pins: by make-unique (oir.Instr.Pin), the frame slots it keeps the
	// loop's list's words in (seqPin, finding #2178)
	pins      map[int]seqPin
	fusedBin  map[*oir.Instr]*oir.Instr // a fused `round(a * b, to = T)`: the product's instruction, not emitted (fusedRounds)
	panicRec  map[int]bool              // the record of the builder's synthetic exit (never runs), or of a panic statement
	panicStmt map[int]*oir.Instr        // a panic statement's record: its instruction
	whens     map[*parse.Block]*parse.WhenClause
	borCall   map[*oir.Instr]bool // calls of a projection read as a borrow (borrow_result.go)
	borrowed  map[int]bool // a projection or iterator read as a borrow (borrows): no copy, no drop
	token     map[int]bool // a take's token (rule T, take.go): its drop frees the cell alone
	tokenHeld map[int]bool // a token whose cell keeps a counted field (Instr.Kept): its drop releases the object
	injSeen   map[*oir.Instr]int
	noneAt    map[int]bool // a NONE the checker left untyped
	reboxAt   map[int]int  // a representation change's result: its source (typed by its destination, typeNones)
	ownAt     map[int]int  // a prim:own result: its source (typed by the binding's destination through it, typeNones)
	linear    map[int]bool // a Releasable object (moved and borrowed, never dropped here)
	curBlock  *oir.Block   // the block being emitted
	results   []int        // the values an ensure clause's `f'result` reads
	injNext   map[parse.Expr]int
	narrowF   map[*parse.MemberExpr]variantLayout
	wide      map[*parse.BinaryExpr]wideRole // integer arithmetic evaluated at 128 bits (lowerWide)
	wideConst map[*parse.BinaryExpr]string   // a static operand of it: its exact immediate
	wideCalls map[*parse.CallExpr]bool       // Math.quotient / remainder evaluated at 128 bits
	retTI     *check.TypeInfo
	isMain    bool

	// (r7s-a) W3 facts of the concurrency forms, and a clause's temporaries
	selCells    map[string]bool // a select branch's stash of a counted message: a load of it is the received reference
	clauseTemps *[]clauseTemp   // while a require / ensure clause is evaluated: the objects it made (dropped after it)
	// retMade: the results a `prim:ret-make` made (fitted, range-checked,
	// off the frame), which the return only returns (#1067)
	retMade       map[int]bool
	sretMade      map[int]bool // the results an update wrote straight into the result slot (frameFromUpdate)
	iterLists     map[*check.TypeInfo]*check.TypeInfo // an Iterable(T)'s List(T), by T (iterableList)
	iterElemLists map[*check.TypeInfo]*check.TypeInfo // a List(Iterable(T))'s List(List(T)), by the List type
	iterVar       map[int]bool                        // a variable declared an Iterable(T): it takes only a List (iterableFrom)

	// a nested function's captures (oirEmitNested), the environment a
	// call of a nested function passes, and the environment and closure
	// record slots of each call or function value of a nested function
	// this function makes (nestedSlots)
	nest     *oirNest
	yieldTI  *check.TypeInfo
	deltaLit map[parse.Expr]*check.TypeInfo
	// modOut: the circle a variable's value was reduced into by a modular
	// instruction (modular.go): it needs no range check where it is bound
	// to a type holding every residue of that circle
	modOut map[int]*check.Scale
	witness  map[int]*check.Symbol // variables of a type named as an argument
	qElem    *oirQElem             // a query step's element, while its argument is evaluated
	qArgs    []oir.Arg             // the locals that argument reads
	// qOuter are the elements of the scans a nested scan sits in, the
	// outermost first (clauseQuant): a binder of an enclosing scan is
	// read from here while the inner predicate is evaluated (R-09-QUERY-3)
	qOuter []*oirQElem
	// qOwn gives back, on a raise inside a query step's element-bound
	// argument, what the step holds (the result it is building); nil
	// where nothing is held
	qOwn   func()
	envArg string
	envFor map[*oir.Instr]string
	cloFor map[*oir.Instr]string
	cloUse map[*oir.Instr]*oir.Instr

	// for W3: the counted variables' slots and the borrowed parameters'
	counted              map[string]bool
	borrow               map[string]bool
	owns                 map[string]bool   // the slots of owned parameters (finding #1277)
	instCall             bool              // the call being emitted is a generic instance's (its symbol has no owned entry)
	borrowedContractCall bool              // contract operands use the borrow convention even after specialization
	ownCalls             map[string][]bool // the callees called by their owned entry, with each argument's flag

	// P6 (oir_p6.go): the sites the marked lines belong to, and whether
	// the function's panic exit is reached
	p6Sites     []p6Site
	p6ExitUsed  bool
	p6Buf       map[int]string     // a handler's record: its saved panic state's frame buffer
	p6Recovered map[int]string     // a `try` handler's record of a panic it took: the buffer whose payload its drop releases (#1066)
	p6Payload   map[int]*oir.Instr // a handler's payload binder (read by its case only): its record's CRecv
	p6HasTry    bool
	p6Lands     []p6Land // the landings of an instruction's own fresh references (p6Own)
	p6Outer     []p6Site // the sites p6Own entered, innermost last
}

type oirIter struct {
	lazy    bool // over an Iterable value: a List or a lazy stream (lazy.go)
	hasStep bool
	step    int // a range's `step` variable
	list    bool
	mapKV   bool              // `for k, v in m` over a Map: two slots per entry (lowerForSeq, #102)
	pack    []*check.TypeInfo // `for a, b in f()` over a stream of packs: the parts (nextPack)
	val     *check.TypeInfo
	cur     string // the current position's slot (a range: the next value; a List: 0-based index)
	hi      string // a range's last value's slot
	elem    *check.TypeInfo
	typed   bool        // `T'range` of a discrete type: elem is T
	rv      bool        // a range value held in a variable: its bounds (oir_range.go)
	cls     bool        // a class implementing Iterator(T) (R-10-LOOP-4): next(mutable it) per step
	stream  string      // a class implementing Iterable(T): its `iterator` yield function's mangled name; the loop walks the stream it returns
	next    funcEntry   // its `next`
	runs    []memberRun // a type with holes: the cursor walks member positions, each mapped to its member (emitMemberAt)
	w       string      // a range's cursor width: "" (the word) or "i128" (a 128-bit range, iterRep)
	u       bool        // a range's cursor reads unsigned (an unsigned word or 128-bit range)
	nonneg  bool        // a unit-step range's first value is a constant, not negative (iterUnit; K1's nuw)
}

func newOIREmitter(l *lowerer, fd *parse.FunctionDecl, f *oir.Func, u *oir.Unit, name string, sig ir.Signature) *oirEmitter {
	return &oirEmitter{l: l, fd: fd, f: f, u: u, name: name, sig: sig}
}

func (e *oirEmitter) refuse(format string, a ...any) {
	r := fmt.Sprintf(format, a...)
	if w := os.Getenv("OIR_REFUSE_STACK"); w != "" && strings.Contains(r, w) {
		fmt.Fprintf(os.Stderr, "oir-refuse: %s: %s\n", e.fd.Name.Name, r)
		debugStack()
	}
	panic(oirRefusal(r))
}

// run emits the function into a detached ir.Function; nil and the reason
// when the emitter refuses it. The lowerer's builder is restored either
// way.
func (e *oirEmitter) run() (fn *ir.Function, reason string) {
	l := e.l
	savedFn, savedBlock := l.b.Fn, l.b.Block
	savedSig, savedFd, savedSite, savedNoted := l.curSig, l.curFd, l.siteFn, l.siteNoted
	defer func() {
		l.b.Fn, l.b.Block = savedFn, savedBlock
		l.curSig, l.curFd, l.siteFn, l.siteNoted = savedSig, savedFd, savedSite, savedNoted
		if r := recover(); r != nil {
			if rs, ok := r.(oirRefusal); ok {
				fn, reason = nil, string(rs)
				return
			}
			panic(r)
		}
	}()
	e.fn = &ir.Function{Name: e.name, Sig: e.sig.Clone()}
	l.b.Enter(e.fn)
	l.curSig, l.curFd = e.sig.String(), e.fd
	l.siteFn, l.siteNoted = l.raiseSiteFunction(e.fd, e.name), false
	e.setup()
	if why := e.boundedInlineWhy(); why != "" {
		e.refuse("%s", why)
	}
	e.narrowedFields()
	e.deltaLiterals()
	e.fusedRounds()
	e.wideNodes()
	oir.Walk(e.fd, func(n parse.Node) bool {
		l.markIntermediates(n) // as the old lowering marks them
		return true
	})
	e.types()
	e.findApproxBindings()
	if l.p6() {
		e.p6Binders()
	}
	e.frames()
	e.pqFrames()
	e.inlineValues()
	e.frameGroups()
	e.inlineFieldLits()
	e.borrows()
	e.listResults()
	e.emitBody()
	if l.p6() {
		e.p6Pass()
	}
	return e.fn, ""
}

// findApproxBindings records direct local bindings of a floating
// arithmetic result. The slot's type owns the range check.
func (e *oirEmitter) findApproxBindings() {
	for bi, block := range e.f.Blocks {
		if !e.reach[bi] {
			continue
		}
		for _, in := range block.Instrs {
			if in.Op != oir.ICopy || len(in.T) != 1 || e.f.Vars[in.T[0]].Name == "" {
				continue
			}
			x, ok := bindValueExpr(in.Src).(*parse.BinaryExpr)
			if !ok || !isArithOp(x.Op) {
				continue
			}
			src, dst := e.exprTI(x), e.ti[in.T[0]]
			if src == dst || !check.IsApproximate(src) || !check.IsApproximate(dst) ||
				check.IsSingle(src) != check.IsSingle(dst) || !dst.HasRealBounds || dst.HardwareName != "" {
				continue
			}
			if e.approxBindings == nil {
				e.approxBindings = make(map[*parse.BinaryExpr]*check.TypeInfo)
			}
			e.approxBindings[x] = dst
		}
	}
}

// ---- set-up: reachability, parameters ------------------------------------

func (e *oirEmitter) setup() {
	f := e.f
	n := len(f.Vars)
	e.ti = make([]*check.TypeInfo, n)
	e.ll = make([]string, n)
	e.slot = make([]string, n)
	e.used = make([]bool, n)
	e.params = map[int]int{}
	e.rng = map[int][2]int{}
	e.posRange = map[int]int{}
	e.typeRng = map[int][2]int64{}
	e.typeRngTI = map[int]*check.TypeInfo{}
	e.noneAt = map[int]bool{}
	e.linear = map[int]bool{}
	e.iter = map[int]*oirIter{}
	e.mutable = map[int]bool{}
	e.skip = map[*oir.Instr]bool{}
	e.panicRec = map[int]bool{}
	e.panicStmt = map[int]*oir.Instr{}
	e.counted = map[string]bool{}
	e.borrow = map[string]bool{}
	e.owns = map[string]bool{}
	e.ownCalls = map[string][]bool{}
	e.retTI = returnType(e.l.cr, e.fd)
	if e.fd.Yields {
		// a generator returns the List of the values it yields
		e.retTI = e.yieldList()
	}
	e.isMain = e.fd.Name.Name == "main" && e.name == "@brava_main"
	// normal reachability (panic edges excluded: longjmp until P6)
	e.reach = make([]bool, len(f.Blocks))
	work := []int{0}
	e.reach[0] = true
	for len(work) > 0 {
		b := work[len(work)-1]
		work = work[:len(work)-1]
		for _, s := range f.Blocks[b].Succs() {
			if !e.reach[s] {
				e.reach[s] = true
				work = append(work, s)
			}
		}
	}
	if e.l.p6() {
		// propagation by return: the panic edges are emitted (oir_p6.go)
		e.p6Setup()
	}
	sym := e.l.cr.Symbols[e.fd]
	ncap := 0
	if e.nest != nil {
		ncap = len(e.nest.caps)
	}
	if len(f.Params) != len(e.fd.Params)+ncap {
		e.refuse("params") // a type parameter
	}
	for i, p := range f.Params {
		e.params[p.V] = i
		var pt *check.TypeInfo
		if sym != nil && sym.Type != nil && i < len(sym.Type.Params) {
			pt = sym.Type.Params[i]
		}
		if i >= len(e.fd.Params) {
			// a capture: borrowed, read through the environment
			name := e.nest.caps[i-len(e.fd.Params)]
			if f.Vars[p.V].Name != name || p.Loan || p.Own {
				e.refuse("capture-param")
			}
			pt = e.nest.ti[name]
		}
		if p.TypeArg {
			continue // a type parameter's slot: never read (no type, no slot)
		}
		if pt == nil {
			e.refuse("param-type")
		}
		e.setType(p.V, pt)
		if p.Loan {
			e.mutable[p.V] = true
		}
		if p.Own && !e.linear[p.V] && !e.countedTI(pt) && !e.uncountedRef(pt) {
			// a Releasable a constructor takes by move (R-15-WITH-22): a
			// linear object, its slot the callee's to move into the new
			// object (never dropped here: its release is `with`'s and the
			// release walk's); a counted value the function takes by move
			// (finding #1277) is an owned variable like a local; any other
			// owned parameter is not carried
			e.refuse("owned-param")
		}
	}
}

// ---- types ---------------------------------------------------------------

// nestedListKey reports whether a Set element or Map key of type el is a
// List compared and ordered by content through the nested functions
// (slotEqFn, slotLtFn: a List of Lists, of Sets, of Maps, of groups; finding
// #1621), its slot owning its reference as a List's does (D-RC-2).
func (e *oirEmitter) nestedListKey(el *check.TypeInfo) bool {
	el = check.AsList(el)
	if el == nil || !deepElem(el, false) || !e.countedTI(el) {
		return false
	}
	switch el.Kind {
	case check.TkSequence, check.TkSet, check.TkCollection:
		// (a Set or Map element is no legal key itself, R-07-COLL-KEY-1; it
		// reaches here as the `seen` Set of a generic over an Equatable T,
		// Query.distinct: compared by content, never ordered)
		return true
	}
	return false
}

// llOf is the LLVM type of the emitter's slice for ti, or "".
func (e *oirEmitter) llOf(ti *check.TypeInfo) string {
	if ti == nil {
		return ""
	}
	ti = check.AsList(ti) // a String is a List(CodePoint) (R-03-STRING-4)
	if check.IsRangeValue(ti) {
		// a range value (FX2, #1075): its two bounds (oir_range.go)
		if e.rangeElemCarried(ti.Elem) {
			return ir.RangeRep(ti.Elem)
		}
		return ""
	}
	switch ti.Kind {
	case check.TkBoolean:
		return "i1"
	case check.TkIntegral, check.TkCountable, check.TkRange:
		if check.IsWide(ti) {
			// a wide range, or an `Integral` parameter carried at 128 bits
			// (R-02-INT_RANGE-3, findings #514/#563): the signed 128-bit
			// word; one read past it (#722) is not carried yet
			// (an unsigned one, #722, is the same word read unsigned:
			// each consumer reads it by its type, readsWideUnsigned, and
			// the old path's value cores by the register's mark, which
			// load and plain set)
			return "i128"
		}
		if check.IsWord(ti) {
			// an unsigned 64-bit word (Bits.Word64, R-17-BITS-3): its
			// bits on the word, read unsigned where it is read
			return "i64"
		}
		if ti.HwBits > 64 {
			// (a Hardware word past 64 bits is not carried)
			return ""
		}
		// (an unsigned 64-bit Hardware word, Hardware.Uint64, is its bits
		// on the word, as ir.LLVMType carries it: bound, passed to a
		// foreign function and converted by the old path's value core;
		// an operator or a format reading it is not carried, hwU64)
		// a Hardware integer word of 8 to 64 bits (§17.4a) is carried at
		// the Brava computation width, the 64-bit word, its range checked
		// where it is bound, as ir.LLVMType and the old path carry it
		return "i64"
	case check.TkEnum:
		return ir.EnumStorage(len(ti.EnumNames)) // the 0-based ordinal
	case check.TkByte:
		if ti.HwBits != 0 {
			return ""
		}
		return "i8"
	case check.TkChar:
		return "i64" // a CodePoint: its scalar value (R-03-STRING-1)
	case check.TkDecimal:
		return "i128" // a delta value, scaled by 10^DecScale (§2.3)
	case check.TkReal:
		// a binary64 real; a digits 1..6 one (binary32 rounding after
		// every operation, lowerExprV's producesSingle) is not carried yet
		if ti.HwBits != 0 {
			return ""
		}
		return "double" // a digits 1..6 value: binary32-rounded where produced (single)
	case check.TkSequence:
		// a BoundedList outside a frame block is its counterpart's seq,
		// counted like it (boundedInlineWhy)
		if e.l.cr.RuntimeUnit {
			// a runtime unit's List value is static data, a literal (its
			// text: a List(CodePoint)) or a package constant: immortal,
			// held as its seq's address (runtimeStatic)
			if e.runtimeStatic(ti) {
				return "ptr"
			}
			return ""
		}
		el := setElemType(ti)
		if el == nil {
			return ""
		}
		switch e.llOf(el) {
		case "i64", "ptr", "i1", "i8", "i32", "double":
			// a word or a pointer per slot; a counted element's slot owns
			// its reference by the List's descriptor (D-RC-2)
		case "i128", ir.RangeRep64, ir.RangeRepWide:
			// a 128-bit element (a delta, a wide range) or a range value:
			// its slot owns a box (isBoxedElem; the descriptor's `W`
			// part), made fresh by every slotEncode, read back by
			// slotDecode
			if !isBoxedElem(el) {
				return ""
			}
		default:
			// an optional scalar `@T`: its slot owns the option's box
			// (isOptElem, #1005), made fresh by every slotEncode, read
			// back by slotDecode (a null slot is NONE)
			if !isOptElem(el) {
				return ""
			}
		}
		if !e.l.holdsEnds(ti, 0) {
			return ""
		}
		return "ptr"
	case check.TkSet:
		// a Set of scalars or Strings: the List's seq in ascending order
		// (R-07-COLL-4), compared by value or by content (set_*_str); an
		// element compared by an equality function is not carried yet
		if e.l.cr.RuntimeUnit {
			return ""
		}
		// a group, class or 128-bit element compares by its
		// equality function (collKeyEq, the old path's `_eq` kernels), its
		// slot owning its reference or box as a List's does (D-RC-2)
		el := setElemType(ti)
		if el == nil || el.Kind == check.TkReal {
			return ""
		}
		switch e.llOf(el) {
		case "i64", "i1", "i8", "i32":
		case "ptr":
			if !seqByContent(el) && !e.nestedListKey(el) && !((el.Kind == check.TkGroup || el.Kind == check.TkClass || el.Kind == check.TkUnion) && e.countedTI(el)) {
				return ""
			}
		case "i128":
			if !isBoxedElem(el) {
				return ""
			}
		default:
			return "" // (an optional element's box is not carried in a Set)
		}
		if _, eq := e.l.collKeyEq(ti); eq != slotByFn(el) {
			return "" // (an element compared by content needs its equality function)
		}
		return "ptr"
	case check.TkCollection:
		// a Map of scalar or String keys: the seq of its entries in key
		// order, a value slot owning its reference by the descriptor
		// (D-RC-2); a key compared by an equality function, a 128-bit or
		// real key or value is not carried yet
		if e.l.cr.RuntimeUnit || hasTypeParam(ti) {
			return ""
		}
		// a group, class or 128-bit key compares by its equality function
		// (collKeyEq, the `_eq` kernels) and is moved into its slot; a
		// 128-bit value's slot owns its box (isBoxedElem)
		kt, vt := collKeyType(ti), collValueType(ti)
		if kt == nil || vt == nil || kt.Kind == check.TkReal {
			return ""
		}
		switch e.llOf(kt) {
		case "i64", "i1", "i8", "i32":
		case "ptr":
			if !seqByContent(kt) && !e.nestedListKey(kt) && !((kt.Kind == check.TkGroup || kt.Kind == check.TkClass || kt.Kind == check.TkUnion) && e.countedTI(kt)) {
				return ""
			}
		case "i128":
			if !isBoxedElem(kt) {
				return ""
			}
		default:
			return ""
		}
		if _, eq := e.l.collKeyEq(ti); eq != slotByFn(kt) {
			return ""
		}
		switch e.llOf(vt) {
		case "i64", "i1", "i8", "i32", "double", "ptr":
		case "i128", ir.RangeRep64, ir.RangeRepWide:
			if !isBoxedElem(vt) {
				return ""
			}
		default:
			if !isOptElem(vt) {
				return "" // (an optional scalar value: its slot owns the option's box, isOptElem)
			}
		}
		// (Releasable values: a replace, a remove and a clear release them,
		// releasingMapOp)
		return "ptr"
	case check.TkRef:
		// `@T` (§8): an inline option `{i1, T}` of a scalar T, the pointer
		// itself (NONE = null) of a pointer-shaped one, as the old path
		// represents it (ir.LLVMType)
		el := ti.Elem
		if el == nil {
			return ""
		}
		if e.l.cr.RuntimeUnit && ir.LLVMType(ti) == "ptr" {
			// the runtime's `@T` (`@Byte`): a raw machine address, owning
			// nothing (the Store's own memory, D-RC-11; a Raw kind)
			return "ptr"
		}
		inner := e.llOf(el)
		want := ir.LLVMType(ti)
		switch {
		case inner == "":
			return ""
		case inner == "ptr" && want == "ptr":
			return "ptr"
		case want == "{i1, "+inner+"}":
			return want
		}
		return ""
	case check.TkUnion:
		// a counted union's value: a variant box `{tag, payload}` with
		// its descriptor (finding #853)
		if len(ti.Params) == 0 && e.l.ordinalUnion(ti) {
			// a union of nullary variants with no layout (the universe's
			// SinkOutcome): its variant's ordinal in a pointer word, as
			// the old path carries it (lowerIdent's legacy ordinal), no
			// object and no count
			return "ptr"
		}
		if hasTypeParam(ti) || len(ti.Params) > 0 || e.l.countedUnion(ti) == nil {
			// (a copy of a counted union's TypeInfo, a generic instance's
			// type argument, is that union: countedUnion finds it by its
			// cases, as the walks do)
			return ""
		}
		return "ptr"
	case check.TkContract:
		// a Result instance (finding #854): a counted variant box
		// `{tag, payload}` whose payload slot is the 64-bit word, a
		// pointer or a short integer in it (registerBuiltinResultLayout);
		// a real or 128-bit payload is not carried yet. A compiler-provided
		// iterator is its counted cell (iterator.go).
		if e.l.isIteratorCell(ti) {
			return "ptr"
		}
		if !resultInst(ti) {
			return ""
		}
		for _, c := range ti.Cases {
			switch e.llOf(c.Fields[0].Type) {
			case "i64", "i1", "i8", "i32", "ptr", "double", "i128":
			default:
				return ""
			}
		}
		return "ptr"
	case check.TkChannel:
		// a gateway callback value (§16.4): its entry of the callback table, whose object holds
		// the ring the trampoline fills (lowerCallbackNew). The value is
		// outside the counts in both paths: a foreign caller may reach
		// it at any time, so it lives to the program's end. Carried for
		// one scalar value per call (a several-parameter push delivers a
		// pack, callbackMulti).
		if ti.Callback == nil {
			return ""
		}
		if callbackMulti(ti) {
			// a push of several parameters delivers a block of word cells
			// (callbackParts), each a scalar or a foreign pointer
			for _, pt := range ti.CallbackParams {
				switch e.llOf(pt) {
				case "i64", "i1", "i8", "i32", "double", "float", "ptr":
					if e.countedTI(pt) {
						return ""
					}
				default:
					return ""
				}
			}
			return "ptr"
		}
		switch e.llOf(chanElemTI(ti)) {
		case "i64", "i1", "i8", "i32", "double":
			return "ptr"
		case "ptr":
			// a pointer element: a foreign pointer, a String (outside the
			// counts), or a counted value a pull callback's ring owns a
			// reference to while it holds it (#1261, callbackOpV)
			if ti.Callback.Kind == parse.CallbackPull || !e.countedTI(chanElemTI(ti)) {
				return "ptr"
			}
		}
		return ""
	case check.TkResults:
		// a pack of a `yield a, b` stream (packTI): a raw seq, owned by
		// the stream's slot (its descriptor frees it)
		if isPackTI(ti) {
			return "ptr"
		}
		return ""
	case check.TkFunc:
		// a function value: a closure record (closure.go), a top-level
		// function's a private constant, owning nothing (the OIR's Raw)
		if hasTypeParam(ti) || mentionsTypeParamFn(ti) {
			return ""
		}
		return "ptr"
	case check.TkGroup, check.TkClass:
		// an object with its layout, counted by the Store (a group value
		// or a class instance, R-00-PERF-3); its fields are reached only
		// by the operations on it
		// (a generic instance's: its erased slots are read only where
		// their storage is the value's own, field and constructGroup)
		if e.l.chanEndSide(ti) >= 0 {
			// a channel end (§13.1): the channel record's address; each
			// holder's reference is counted on its side of the record
			// (R-13-CLIFE-1, brava_rt_chan_retain / release through the
			// walks), whatever its element; an operation on an end whose
			// element the emitter does not carry (a boxed option or
			// 128-bit value) refuses there (chanOp, chanElemLL)
			if hasTypeParam(ti) || !concreteTI(chanElemTI(ti)) || hasTypeParam(chanElemTI(ti)) {
				return ""
			}
			return "ptr"
		}
		if e.l.p6() && e.releasableClass(ti) {
			// a Releasable object, this unit's or a consumed package's (a
			// task scope): linear, a pointer whatever its layout here
			return "ptr"
		}
		if e.l.taskHandle(ti) {
			// a Task(T) handle (§13.2.2): the runtime's token, outside the
			// counts, whatever its T (oir_task.go)
			return "ptr"
		}
		if hasTypeParam(ti) {
			return ""
		}
		if check.IsHardwareRaw(ti) {
			return "ptr" // a raw seq: its bit length, then its bytes (lowerHardwareRawCall)
		}
		if e.l.externalClass(ti) {
			return "ptr" // the runtime's storage (StringBuilder), counted in its header (P8)
		}
		if _, ok := e.l.layoutForTypeInfo(ti); !ok {
			if e.fieldless(ti) {
				// an object of no fields: the old path's, a pointer to
				// an empty object outside the counts (holdsEnds)
				return "ptr"
			}
			return ""
		}
		if len(ti.Params) == 0 && e.releasableClass(ti) {
			// a Releasable object: linear (R-00-RC-9), outside the counts;
			// the emitter moves and borrows it, and refuses its drop (its
			// release, which `with` and the release walk own)
			return "ptr"
		}
		if !e.l.holdsEnds(ti, 0) {
			if gl, _ := e.l.layoutForTypeInfo(ti); gl.runtimeRecord {
				// a record the runtime builds and owns (PanicRecord,
				// PanicInfo): borrowed, outside the counts as on the old
				// path (countedTI is false: never dup'd or dropped)
				return "ptr"
			} else if e.parsedValue(ti) {
				// Parse's ParsedValue (finding #527): no object, the word
				// of a value of any type the compiler converts where a
				// typed parser is made or read (parse_typed.go); a moved
				// value outside the counts, as on the old path (holdsEnds)
				return "ptr"
			}
			return ""
		}
		return "ptr"
	}
	return ""
}

// parsedValue reports Parse's ParsedValue (finding #527): the word of a
// value of any type, outside the counts (holdsEnds).
func (e *oirEmitter) parsedValue(ti *check.TypeInfo) bool {
	if ti == nil || ti.Kind != check.TkClass || len(ti.Params) != 0 {
		return false
	}
	gl, ok := e.l.layoutForTypeInfo(ti)
	return ok && gl.typeName == "ParsedValue"
}

// releasableClass: ti is a Releasable class, this unit's or a consumed
// package's (a task scope): the checker's predicate from the function's
// scope, as the builder's representation reads it.
func (e *oirEmitter) releasableClass(ti *check.TypeInfo) bool {
	if ti == nil || ti.Kind != check.TkClass {
		return false
	}
	return e.l.implementsReleasable(ti) || check.IsReleasableType(e.l.cr, e.l.cr.Scopes[e.fd], ti)
}

// releasableElem is the element type of a Releasable collection (R-15-WITH-10):
// a List's element or a Map's value that is a Releasable class; nil for any
// other type.
func (e *oirEmitter) releasableElem(ti *check.TypeInfo) *check.TypeInfo {
	if ti == nil {
		return nil
	}
	var el *check.TypeInfo
	switch ti.Kind {
	case check.TkSequence:
		el = setElemType(ti)
	case check.TkCollection:
		el = collValueType(ti)
	case check.TkRef:
		el = ti.Elem // a taken `@T` (R-15-WITH-30)
	}
	if e.releasableClass(el) {
		return el
	}
	return nil
}

// countedTI: a value of type ti is counted by the Store (the old path's
// holders). In a runtime unit a List value of code points is a literal
// (immortal storage, runtimeStatic), counted by nothing.
// uncountedRef: a reference-kind type with no counted part (a class or group
// of words): an owned parameter of it is nothing to count, and the body's
// drop of it is the no-op of every uncounted value.
func (e *oirEmitter) uncountedRef(ti *check.TypeInfo) bool {
	if ti == nil {
		return false
	}
	switch ti.Kind {
	case check.TkClass, check.TkGroup:
		return !e.countedTI(ti)
	}
	return false
}

func (e *oirEmitter) countedTI(ti *check.TypeInfo) bool {
	if e.l.runtime && e.runtimeStatic(ti) {
		return false
	}
	return ti != nil && e.l.holdsEnds(ti, 0)
}

// runtimeStatic: in a runtime unit, a value of type ti is a text literal,
// a List of code points in static storage (the runtime's own Lists are
// `@Byte`, and its text literals the only List values it writes).
func (e *oirEmitter) runtimeStatic(ti *check.TypeInfo) bool {
	return e.l.cr.RuntimeUnit && check.IsCodePointList(check.AsList(ti))
}

func (e *oirEmitter) setType(v int, ti *check.TypeInfo) bool {
	if e.ti[v] != nil {
		return false
	}
	if e.l.instSubst != nil && ti != nil && (ti.Kind == check.TkTypeParam || hasTypeParam(ti) || ti.Kind == check.TkRef) {
		// a generic instance: the checker's type over the instance's
		// type arguments (substInstance; lowerGenericInstance rebinds
		// only the function's own type-parameter nodes)
		ti = e.l.substInstance(ti, e.l.instSubst, 0)
	}
	ti = e.l.builtinCollection(ti)
	if lt := e.iterableList(ti); lt != ti {
		if e.iterVar == nil {
			e.iterVar = map[int]bool{}
		}
		e.iterVar[v] = true
		ti = lt
	}
	if ti != nil && ti.Kind == check.TkSequence && !check.IsBounded(ti) {
		// a List of Iterable(T) elements (`List(Iterable(KeyValue(K, V)))`,
		// R-09-IDX-8): each element is the List it accumulates
		// (iterableList), so the List is a List of those Lists
		if el := setElemType(ti); el != nil && !e.l.isIteratorCell(el) && iterableElemType(e.l.cr, el) != nil {
			if e.iterElemLists == nil {
				e.iterElemLists = map[*check.TypeInfo]*check.TypeInfo{}
			}
			lt, ok := e.iterElemLists[ti]
			if !ok {
				inner := e.iterableList(el)
				lt = &check.TypeInfo{Kind: check.TkSequence, Elem: inner, Params: []*check.TypeInfo{inner}}
				e.iterElemLists[ti] = lt
			}
			ti = lt
		}
	}
	ll := e.llOf(ti)
	if ll == "" {
		switch {
		case ti != nil && (ti.Kind == check.TkSequence || ti.Kind == check.TkSet) && ti.BoundedCap == 0:
			if os.Getenv("OIR_WHY") != "" {
				fmt.Fprintf(os.Stderr, "oir-why: %s var %d %q type %s\n", e.fd.Name.Name, v, e.f.Vars[v].Name, check.DisplayName(e.l.cr, ti))
				fmt.Fprintf(os.Stderr, "oir-why:   def %s\n", e.defWhy(v))
			}
			e.refuse("type-%s-of-%s", typeName(ti), typeName(setElemType(ti)))
		case ti != nil && ti.Kind == check.TkCollection && ti.BoundedCap == 0:
			e.refuse("type-map-%s-%s", typeName(collKeyType(ti)), typeName(collValueType(ti)))
		}
		if ti != nil && (ti.Kind == check.TkClass || ti.Kind == check.TkGroup) {
			if os.Getenv("OIR_WHY") != "" {
				fmt.Fprintf(os.Stderr, "oir-why: %s var %d %q type %s params %d base %q fields %d inst %v\n", e.fd.Name.Name, v, e.f.Vars[v].Name, check.DisplayName(e.l.cr, ti), len(ti.Params), e.l.baseTypeName(ti), len(ti.Fields), e.l.instSubst != nil)
				fmt.Fprintf(os.Stderr, "oir-why:   def %s\n", e.defWhy(v))
			}
			e.refuse("type-%s-%s", typeName(ti), e.objectWhy(ti))
		}
		if os.Getenv("OIR_WHY") != "" && ti != nil {
			fmt.Fprintf(os.Stderr, "oir-why: %s var %d %q type %s\n", e.fd.Name.Name, v, e.f.Vars[v].Name, check.DisplayName(e.l.cr, ti))
			if ti.Kind == check.TkRef && ti.Elem != nil {
				fmt.Fprintf(os.Stderr, "oir-why:   ref elem %s inner %q want %q disp %s elem %s\n", typeName(ti.Elem), e.llOf(ti.Elem), ir.LLVMType(ti), check.DisplayName(e.l.cr, ti), typeName(setElemType(ti.Elem)))
			}
			if ti.Kind == check.TkContract {
				fmt.Fprintf(os.Stderr, "oir-why:   result %v params %d\n", resultInst(ti), len(ti.Params))
				for _, c := range ti.Cases {
					if len(c.Fields) > 0 {
						fmt.Fprintf(os.Stderr, "oir-why:   case field %s ll %q\n", check.DisplayName(e.l.cr, c.Fields[0].Type), e.llOf(c.Fields[0].Type))
					}
				}
			}
		}
		e.refuse("type-%s", typeName(ti))
	}
	k := e.f.Vars[v].Kind
	// (a NONE literal typed by its destination, an inline option `{i1, T}`
	// the builder took as a reference: it owns nothing either way)
	noneOpt := e.noneAt[v] && k.Ref && ti.Kind == check.TkRef && isInlineOpt(ll)
	// (a value the builder found untyped and took as counted, which the
	// emitter types as a scalar: the copies and drops the OIR placed for
	// it are no operations on a scalar, build.go poly)
	polyScalar := k.Ref && ll != "ptr" && !e.countedTI(ti) && e.polyOrigin(v)
	if k.Ref != (ll == "ptr") && !polyScalar && !(ti.Kind == check.TkFunc && !k.Ref) && !(e.l.cr.RuntimeUnit && ti.Kind == check.TkRef && !k.Ref) && !noneOpt {
		if os.Getenv("OIR_WHY") != "" {
			fmt.Fprintf(os.Stderr, "oir-why: %s kind-mismatch var %d %q ll %s ref %v"+"\n", e.fd.Name.Name, v, e.f.Vars[v].Name, ll, k.Ref)
			fmt.Fprintf(os.Stderr, "oir-why:   def %s\n", e.defWhy(v))
			debugStack()
		}
		e.refuse("kind-mismatch-%s", typeName(ti))
	}
	if k.Ref && e.u.Linear(k) {
		if !e.releasableClass(ti) && e.releasableElem(ti) == nil {
			e.refuse("linear-%s", typeName(ti))
		}
		e.linear[v] = true
	}
	e.ti[v], e.ll[v] = ti, ll
	return true
}

// iterableList is ti, or for an `Iterable(T)` the List(T) its value is at
// run time (§6.4.1): a yield function's stream, a List promoted to an
// Iterable and a query pipeline bound to one are all the sequence they
// accumulate (both paths: iteratorSource, receiverElemInfo), so the
// value is held, copied, dropped and iterated as that List. One List type
// per element type.
func (e *oirEmitter) iterableList(ti *check.TypeInfo) *check.TypeInfo {
	if e.l.isIteratorCell(ti) {
		return ti // a compiler-provided iterator is its cell, no List
	}
	et := iterableElemType(e.l.cr, ti)
	if et == nil {
		return ti
	}
	if e.l.instSubst != nil && (et.Kind == check.TkTypeParam || hasTypeParam(et)) {
		et = e.l.substInstance(et, e.l.instSubst, 0)
	}
	return e.iterListOf(et)
}

// iterListOf is the List type of an `Iterable(et)` value (iterableList):
// one per element type, which isIterTI tells from any other List.
func (e *oirEmitter) iterListOf(et *check.TypeInfo) *check.TypeInfo {
	if e.iterLists == nil {
		e.iterLists = map[*check.TypeInfo]*check.TypeInfo{}
	}
	if lt, ok := e.iterLists[et]; ok {
		return lt
	}
	lt := &check.TypeInfo{Kind: check.TkSequence, Elem: et}
	e.iterLists[et] = lt
	return lt
}

// iterableFrom refuses an Iterable(T) variable t given a value a that is
// no List: an Iterable's value is the List it accumulates (iterableList),
// so a String, a range or an object of a class implementing Iterable
// bound to one would be iterated as a List (finding #1010).
func (e *oirEmitter) iterableFrom(t, a int) {
	// (a Set is its ascending seq, the List of its elements, R-07-COLL-4:
	// it is held as that List, as iterableArg reads it)
	if e.iterVar[t] && (e.ti[a] == nil || (e.ti[a].Kind != check.TkSequence && e.ti[a].Kind != check.TkSet)) {
		e.refuse("iterable-from-%s", typeName(e.ti[a]))
	}
}

// iterableArg refuses an argument v of a parameter of type pt that is an
// Iterable(T) when v is no List (iterableFrom's rule at a call).
func (e *oirEmitter) iterableArg(pt *check.TypeInfo, v int) {
	if e.rawArg != nil && iterableElemType(e.l.cr, pt) != nil && !e.l.isIteratorCell(pt) {
		e.rawArg[v] = true // the callee takes the Iterable as it is (lazy.go)
	}
	// (a Set is its ascending seq: borrowed by the call, it is read as
	// the List of its elements, R-07-COLL-4)
	if iterableElemType(e.l.cr, pt) != nil && !e.l.isIteratorCell(pt) && (e.ti[v] == nil || (e.ti[v].Kind != check.TkSequence && e.ti[v].Kind != check.TkSet)) {
		e.refuse("iterable-arg-%s", typeName(e.ti[v]))
	}
}

// objectWhy names why an object type is not carried (the refusal's
// detail): an erased type parameter, no layout, or no count.
func (e *oirEmitter) objectWhy(ti *check.TypeInfo) string {
	if hasTypeParam(ti) {
		return "erased"
	}
	gl, ok := e.l.layoutForTypeInfo(ti)
	switch {
	case !ok:
		return "no-layout"
	case gl.typeName == "ParsedValue":
		return "parsed-value"
	case len(ti.Params) > 0:
		return "instance-uncounted"
	}
	return "uncounted"
}

func typeName(ti *check.TypeInfo) string {
	if ti == nil {
		return "nil"
	}
	return kindNames[ti.Kind]
}

var kindNames = map[check.TypeKind]string{
	check.TkBad: "bad", check.TkUnit: "unit", check.TkBoolean: "boolean", check.TkIntegral: "integral",
	check.TkCountable: "countable", check.TkReal: "real", check.TkChar: "char",
	check.TkByte: "byte", check.TkRange: "range", check.TkEnum: "enum", check.TkGroup: "group",
	check.TkClass: "class", check.TkUnion: "union", check.TkSequence: "list", check.TkSet: "set",
	check.TkCollection: "map", check.TkChannel: "channel", check.TkRef: "ref", check.TkFunc: "func",
	check.TkTypeParam: "typeparam", check.TkContract: "contract", check.TkPackage: "package",
	check.TkDecimal: "decimal",
}

var boolTI = &check.TypeInfo{Kind: check.TkBoolean}
var integralTI = &check.TypeInfo{Kind: check.TkIntegral}

// exprTI is the checker's type of e, over a generic instance's type
// arguments.
func (e *oirEmitter) exprTI(x parse.Expr) *check.TypeInfo {
	ti := e.exprTI0(x)
	if e.l.instSubst != nil && ti != nil && (ti.Kind == check.TkTypeParam || hasTypeParam(ti) || ti.Kind == check.TkRef) {
		ti = e.l.substInstance(ti, e.l.instSubst, 0)
	}
	return e.l.builtinCollection(ti)
}

func (e *oirEmitter) exprTI0(x parse.Expr) *check.TypeInfo {
	if ti := e.l.cr.TypeOf[x]; ti == nil || ti.Kind == check.TkBad || ((ti.Kind == check.TkGroup || ti.Kind == check.TkClass) &&
		(hasTypeParam(ti) || (len(ti.Params) == 0 && e.l.cr.ExprTypes[x] != nil && e.l.cr.GenericBase(e.l.cr.ExprTypes[x]) == ti))) {
		// a generic construction or call typed by its destination's
		// instance (the checker's recordGenericDest)
		if wt := e.l.cr.ExprTypes[x]; wt != nil && (wt.Kind == check.TkGroup || wt.Kind == check.TkClass) && len(wt.Params) > 0 && (!hasTypeParam(wt) || e.l.instSubst != nil) {
			return wt
		}
	}
	if ti := e.l.cr.TypeOf[x]; ti != nil && ti.Kind == check.TkContract && hasTypeParam(ti) {
		// a generic call's Result typed by its destination's instance
		// (recordGenericDest for a Result, `build(p)`)
		if wt := e.l.cr.ExprTypes[x]; resultInst(wt) {
			return wt
		}
	}
	if ti := e.l.cr.TypeOf[x]; ti != nil && (ti.Kind == check.TkTypeParam || (ti.Kind == check.TkRef && ti.Elem != nil && ti.Elem.Kind == check.TkTypeParam)) {
		if wt := e.l.cr.ExprTypes[x]; wt != nil && wt.Kind != check.TkTypeParam && wt.Kind != check.TkBad {
			return wt // witnessResult
		}
	}
	if ti := e.l.cr.TypeOf[x]; ti != nil && ti.Kind != check.TkBad {
		return ti
	}
	if ti := e.l.cr.ExprTypes[x]; ti != nil && ti.Kind != check.TkBad {
		return ti
	}
	if ti := e.l.cr.InstTypes[x]; ti != nil {
		return ti // a generic call or field read over the types its operands bind
	}
	if ti := e.l.exprTypeInfo(x); ti != nil && ti.Kind != check.TkBad {
		return ti
	}
	return nil
}

// types gives every variable used in reachable code its type, from the
// instruction that defines it, to a fixed point (a definition may sit in
// a block after a use's in the block order).
func (e *oirEmitter) types() {
	if len(e.l.cr.RangeBindChecks) > 0 {
		// a range value bound to a Range(T) of a narrower element is
		// checked at the binding (FX2, emitRangeBindCheck): where the
		// instruction computing the bound expression is emitted
		// (rangeBindAt); every such expression of the function must meet
		// one, else the function is refused (emitBody)
		forEachNode(e.fd, func(n parse.Node) {
			if x, ok := n.(parse.Expr); ok && e.l.cr.RangeBindChecks[x] != nil {
				if e.rangeBinds == nil {
					e.rangeBinds = map[parse.Expr]bool{}
				}
				e.rangeBinds[x] = false
			}
		})
	}
	for again := true; again; {
		for changed := true; changed; {
			changed = false
			for bi, b := range e.f.Blocks {
				if !e.reach[bi] {
					continue
				}
				for _, in := range b.Instrs {
					if e.typeInstr(in) {
						changed = true
					}
				}
			}
		}
		again = e.typeNones()
	}
	for bi, b := range e.f.Blocks {
		if !e.reach[bi] {
			continue
		}
		mark := func(v int) {
			e.used[v] = true
			if e.ti[v] == nil && !e.isRange(v) && e.iter[v] == nil && !e.panicRec[v] {
				if os.Getenv("OIR_WHY") != "" {
					fmt.Fprintf(os.Stderr, "oir-why: %s untyped-var %d %q def %s\n", e.fd.Name.Name, v, e.f.Vars[v].Name, e.defWhy(v))
					if src, ok := e.reboxAt[v]; ok {
						fmt.Fprintf(os.Stderr, "oir-why:   rebox of %d (%q ll %q)\n", src, typeName(e.ti[src]), e.ll[src])
						for _, b := range e.f.Blocks {
							for _, in := range b.Instrs {
								if (in.Op == oir.ICopy || in.Op == oir.IMove) && len(in.Args) == 1 && in.Args[0].V == v {
									fmt.Fprintf(os.Stderr, "oir-why:   into %d %q (%q ll %q)\n", in.T[0], e.f.Vars[in.T[0]].Name, typeName(e.ti[in.T[0]]), e.ll[in.T[0]])
								}
							}
						}
					}
				}
				e.refuse("untyped-var-%d", v)
			}
		}
		for _, in := range b.Instrs {
			for _, t := range in.T {
				mark(t)
			}
			for _, a := range in.Args {
				mark(a.V)
			}
		}
		switch b.Term.Tag {
		case oir.TCbr, oir.TSwitch:
			mark(b.Term.X)
		case oir.TRet:
			for _, x := range b.Term.Xs {
				mark(x)
			}
		}
	}
}

func (e *oirEmitter) isRange(v int) bool {
	_, ok := e.rng[v]
	_, pos := e.posRange[v]
	_, typ := e.typeRng[v]
	return ok || pos || typ
}

// typeInstr types the variables in defines; it reports a new type.
func (e *oirEmitter) typeInstr(in *oir.Instr) bool {
	changed := false
	set := func(v int, ti *check.TypeInfo) {
		if e.setType(v, ti) {
			changed = true
		}
	}
	if in.Op == oir.IOp && (in.Class == oir.CGet && in.What == "take-apart" || in.Class == oir.CNew && in.What == "reuse") {
		return e.typeTake(in) // rule T (take.go)
	}
	switch in.Op {
	case oir.IConst:
		t := in.T[0]
		if e.ti[t] != nil {
			return false
		}
		if in.HasWord && in.WordType != nil {
			set(t, in.WordType) // a folded scalar constant (#1090)
			return changed
		}
		if in.Static != nil && in.Static.Big != nil {
			// a named number past the signed 64-bit word: its exact value at
			// 128 bits
			ti := wideTI
			if in.Static.Big.BitLen() == 128 {
				ti = uwideTI
			}
			if e.bigAt == nil {
				e.bigAt = map[int]*big.Int{}
			}
			e.bigAt[t] = in.Static.Big
			set(t, ti)
			return changed
		}
		if in.Static != nil && in.WordType != nil {
			e.setStaticAgg(t, in.Static) // a range or an optional scalar (#1475, #1476)
			set(t, in.WordType)
			return changed
		}
		if src, ok := in.Src.(parse.Expr); ok {
			if _, fold := e.l.cr.SingleFolds[src]; fold {
				set(t, realTI)
				return changed
			}
			if _, fold := e.l.cr.DeltaFold[src]; fold {
				// a delta fold (the builder's konst): the delta type it
				// is bound to
				if ti := e.deltaFoldTI(src); ti != nil {
					set(t, ti)
					return changed
				}
			}
		}
		if sv := e.l.staticAggregateOf(in.Src); sv != nil {
			// a used package's constant of such a type, read by name
			e.setStaticAgg(t, sv)
			set(t, sv.Type)
			return changed
		}
		switch x := in.Src.(type) {
		case *parse.IntLiteral:
			if dt := e.deltaLit[x]; dt != nil {
				set(t, dt) // a literal operand of delta arithmetic: the delta's scale
				return changed
			}
			ti := e.exprTI(x)
			if ti != nil && ti.Kind == check.TkRef {
				ti = ti.Elem // promoted where it is bound (fit)
			}
			if ti == nil || plainIntegral(ti) {
				ti = integralTI
			}
			if !intLiteralFitsWord(x.Text) && ti.Kind != check.TkDecimal && !check.IsWideUnsigned(ti) {
				// a literal past the signed 64-bit word: its exact value at
				// 128 bits (R-02-INT_RANGE-3); a literal of an unsigned
				// 128-bit type keeps it (its bits, read unsigned, konst),
				// and one past the signed 128-bit word reads unsigned
				ti = wideTI
				if v, ok := new(big.Int).SetString(strings.ReplaceAll(x.Text, "_", ""), 0); ok && v.BitLen() == 128 {
					ti = uwideTI
				}
			}
			set(t, ti)
		case *parse.UnaryExpr:
			// a negated literal past the signed word (negatedWideLiteral):
			// its value -2 ** 63 fits the 64-bit word, any other the
			// 128-bit one; a delta keeps its scale
			ti := e.exprTI(x)
			if ti != nil && ti.Kind == check.TkRef {
				ti = ti.Elem
			}
			if ti == nil || plainIntegral(ti) {
				ti = integralTI
			}
			if ti.Kind != check.TkDecimal {
				lit, _ := x.X.(*parse.IntLiteral)
				v, ok := new(big.Int), false
				if lit != nil {
					_, ok = v.SetString(strings.ReplaceAll(lit.Text, "_", ""), 0)
				}
				if !ok || !new(big.Int).Neg(v).IsInt64() || e.llOf(ti) != "i64" {
					ti = wideTI
				}
			}
			set(t, ti)
		case *parse.BoolLit:
			set(t, boolTI)
		case *parse.RealLiteral:
			if dt := e.deltaLit[x]; dt != nil {
				set(t, dt) // a literal operand of delta arithmetic: the delta's scale
				return changed
			}
			ti := e.exprTI(x)
			if ti != nil && ti.Kind == check.TkRef {
				ti = ti.Elem
			}
			if ti == nil || (e.llOf(ti) != "double" && e.llOf(ti) != "i128") {
				e.refuse("literal-real-typed-%s", typeName(ti))
			}
			set(t, ti)
		case *parse.NoneLit:
			ti := e.exprTI(x)
			if ti == nil {
				e.noneAt[t] = true // typed by its destination (typeNones)
				return changed
			}
			if ti.Kind != check.TkRef {
				e.refuse("none-typed-%s", typeName(ti))
			}
			set(t, ti)
		case *parse.StringLiteral:
			ti := e.exprTI(x)
			if ti != nil && ti.Kind == check.TkChar && check.GlyphLiteralCode(x) >= 0 && !x.IsFmt {
				set(t, ti) // a one-glyph literal typed as a CodePoint
				return changed
			}
			if ti != nil && ti.Kind == check.TkEnum && !x.IsFmt && glyphMemberOrdinal(ti, x) >= 0 {
				set(t, ti) // a one-glyph literal typed as a glyph enumeration's member (#431)
				return changed
			}
			if !check.IsCodePointList(ti) {
				e.refuse("literal-string-typed-%s", typeName(ti))
			}
			set(t, ti)
		case *parse.MemberExpr:
			if sym := oir.TypeNamed(e.l.cr, x); sym != nil {
				// `Pkg.T` named as an argument: no value, as a bare type
				// name (witnessUse)
				if e.witness == nil {
					e.witness = map[int]*check.Symbol{}
				}
				e.witness[t] = sym
				set(t, integralTI)
				return changed
			}
			if fs := oir.QualifiedFunction(e.l.cr, x); fs != nil {
				set(t, fs.Type) // `Pkg.f` in value position (its closure record)
				return changed
			}
			// a qualified enumeration literal `Day.Monday`
			ti := e.exprTI(x)
			if _, pt, ok := e.l.platformMember(x); ok {
				set(t, pt) // a build-target fact (lowerPlatformMember)
				return changed
			}
			if _, ok := e.codePointMember(x); ok {
				set(t, &check.TypeInfo{Kind: check.TkChar}) // `CodePoint.Tab` (R-02-CODE-2)
				return changed
			}
			if ts := oir.TypeNamed(e.l.cr, x.Object); (ti == nil || ti.Kind != check.TkEnum) && ts != nil && ts.Type.Kind == check.TkEnum {
				ti = ts.Type // the enumeration the qualifier names
			}
			if ti == nil || ti.Kind != check.TkEnum || enumOrdinal(ti, x.Member.Name) < 0 {
				e.refuse("const-member")
			}
			set(t, ti)
		case *parse.IdentExpr:
			// a constant read where it is used: TRUE, FALSE, an
			// enumeration literal, a package constant or named number of
			// a scalar type
			sym := e.l.cr.Refs[x]
			if sym != nil && sym.Kind == check.SymTypeParam && sym.Type != nil && e.l.instSubst != nil {
				instance := *sym
				instance.Kind = check.SymType
				instance.Type = e.l.substInstance(sym.Type, e.l.instSubst, 0)
				sym = &instance
			}
			if sym != nil && sym.Kind == check.SymType && sym.Type != nil {
				// a type named as an argument (`Discrete.val(Day, n)`): no
				// value; the call that reads it takes the type (witnessUse)
				if e.witness == nil {
					e.witness = map[int]*check.Symbol{}
				}
				e.witness[t] = sym
				set(t, integralTI)
				return changed
			}
			if sym != nil && sym.Kind == check.SymFunction && sym.Type != nil && sym.Type.Kind == check.TkFunc {
				// a function in value position (its closure record)
				if _, ok := sym.Decl.(*parse.FunctionDecl); !ok {
					e.refuse("function-value-decl")
				}
				set(t, sym.Type)
				return changed
			}
			if sym == nil || sym.Kind != check.SymConstant {
				e.refuse("const-ident")
			}
			if sym.Name == "TRUE" || sym.Name == "FALSE" {
				set(t, boolTI)
				return changed
			}
			if isNoneSym(sym) {
				ti := e.exprTI(x)
				if ti == nil {
					e.noneAt[t] = true // typed by its destination (typeNones)
					return changed
				}
				if ti.Kind != check.TkRef {
					e.refuse("none-typed-%s", typeName(ti))
				}
				set(t, ti)
				return changed
			}
			if ti := e.exprTI(x); ti != nil && ti.Kind == check.TkEnum {
				if enumOrdinal(ti, sym.Name) < 0 {
					e.refuse("const-enum")
				}
				set(t, ti)
				return changed
			}
			if check.IsCodePointMember(sym) {
				if _, ok := check.CodePointMemberCode(sym.Name); ok {
					set(t, &check.TypeInfo{Kind: check.TkChar}) // `Tab` (R-02-CODE-2)
					return changed
				}
			}
			// every package constant with an initialiser is read by
			// oir.constantRead (an IConst or static data); none reaches here
			e.refuse("const-ident-decl")
		default:
			e.refuse("const-%s", nodeName(in.Src))
		}
	case oir.ICopy, oir.IMove:
		t, a := in.T[0], in.Args[0].V
		if e.ti[t] != nil {
			return false
		}
		if e.f.Vars[t].Name != "" {
			switch d := in.Src.(type) {
			case *parse.TypedVarDecl:
				set(t, e.declTI(d, d.Typ))
				return changed
			case *parse.MutableVarDecl:
				e.mutable[t] = true
				set(t, e.declTI(d, d.Typ))
				return changed
			case *parse.FunctionDecl:
				// a borrowed parameter the body reassigns: its local
				if e.ti[a] != nil {
					set(t, e.ti[a])
				}
				return changed
			case *parse.DestructureStmt:
				// a declaring target takes its declared type, the result
				// binding to it (R-11-RET-4: checked by narrow, finding
				// #1123), not the result's
				if sym := e.l.destructureDeclSym(d, e.f.Vars[t].Name); sym != nil && sym.Type != nil && sym.Type.Kind != check.TkBad {
					set(t, sym.Type)
					return changed
				}
			}
		}
		if e.ti[a] != nil {
			set(t, e.ti[a])
		}
	case oir.IDrop:
	case oir.IOp:
		e.typeOp(in, set)
	}
	return changed
}

func (e *oirEmitter) declTI(d parse.Node, typ parse.TypeExpr) *check.TypeInfo {
	l := e.l
	if sym := l.cr.Symbols[d]; sym != nil && sym.Type != nil && sym.Type.Kind != check.TkBad {
		return sym.Type
	}
	if tv, ok := d.(*parse.TypedVarDecl); ok {
		if sym := l.localDeclSym(tv); sym != nil && sym.Type != nil && sym.Type.Kind != check.TkBad {
			return sym.Type
		}
	}
	if typ != nil {
		if ti := l.cr.TypeOf[typ]; ti != nil && ti.Kind != check.TkBad {
			return ti
		}
		if ti := l.resolveDeclType(typ); ti != nil && ti.Kind != check.TkBad {
			return ti
		}
	}
	e.refuse("decl-untyped")
	return nil
}

func (e *oirEmitter) typeOp(in *oir.Instr, set func(int, *check.TypeInfo)) {
	res := func(i int) int { return in.T[i] }
	if len(in.T) > 0 && e.ti[in.T[0]] != nil {
		return
	}
	if len(in.T) == 0 && ((in.Class == oir.CCall && (in.What == "release" || in.What == "drop-release")) || (in.Class == oir.CPrim && (in.What == "forget" || in.What == "with-suppress"))) {
		return // a `with`'s release (oir_p6.go)
	}
	switch in.Class {
	case oir.CCheck:
		return
	case oir.CRecv:
		if in.What == "panic-record" && in.Src == parse.Node(e.fd) {
			e.panicRec[res(0)] = true
			return
		}
		if _, ok := in.Src.(*parse.PanicStmt); ok && in.What == "panic-record" {
			// `panic s` of a String (R-15): the record is the task's
			// reserved block, filled from the payload (borrowed)
			e.panicRec[res(0)] = true
			e.panicStmt[res(0)] = in
			return
		}
		if in.What == "select-wait" {
			e.typeSelectWait(in, set)
			return
		}
		if e.l.p6() && in.What == "info" && len(in.Args) == 1 && e.p6InfoUsed(res(0)) {
			// a `try` handler's info read in the handler: a copy of the
			// caught panic's PanicInfo (handlerInfo), the runtime's record
			// type, outside the counts
			if ti := e.p6InfoType(in.Src); ti != nil {
				set(res(0), ti)
				return
			}
			e.refuse("p6-info-type")
		}
		if in.What == "payload-arm" || in.What == "payload-exists" {
			// a handler's payload read in a `when T` arm, typed T; its
			// presence test (oir/build.go narrowPayload, payloadOf)
			if len(in.Args) != 1 || !e.panicRec[in.Args[0].V] {
				e.refuse("recv-%s", in.What)
			}
			if in.What == "payload-exists" {
				set(res(0), boolTI)
				return
			}
			x, _ := in.Src.(parse.Expr)
			ts := oir.TypeNamed(e.l.cr, x)
			if ts == nil || ts.Type == nil {
				e.refuse("payload-arm-type")
			}
			set(res(0), ts.Type)
			return
		}
		if e.l.p6() && in.What == "payload" && len(in.Args) == 1 && e.p6InfoUsed(res(0)) && !e.p6CaseOnly(res(0)) {
			// a handler's payload read in the handler, of one type at
			// every read (the checker's, at each use)
			if ti := e.p6PayloadType(in.Src); ti != nil {
				set(res(0), ti)
				return
			}
			e.refuse("p6-payload-type")
		}
		if e.l.p6() && (in.What == "payload" || in.What == "info") && len(in.Args) == 1 && e.panicRec[in.Args[0].V] {
			// a handler's binder (oir_p6.go p6Binders)
			e.panicRec[res(0)] = true
			if in.What == "payload" {
				e.p6Payload[res(0)] = in
			}
			return
		}
		if in.What == "receive" && e.typeSelectReceive(in, set) {
			return
		}
		e.refuse("recv-%s", in.What)
	case oir.CPrim:
		switch in.What {
		case "yield-count":
			set(res(0), integralTI)
		case "yield-match":
			set(res(0), boolTI)
		case "yield-binding":
			set(res(0), in.BindType)
		case "old":
			if !e.l.contractChecks {
				e.refuse("prim-old")
			}
			set(res(0), e.ti[in.Args[0].V])
		case "preempt", "keep", "reraise", "debug-return":
			return
		case "with-ok", "with-value", "with-error":
			// a `with` taking apart its owning Result / optional
			// (R-15-WITH-33): the test, the payload, the error
			e.typeWithFail(in, set)
			return
		case "modular":
			set(res(0), e.modularTI(in))
		case "glyph-list":
			ti := e.exprTI(in.Src.(parse.Expr))
			if ti == nil || ti.Kind != check.TkSequence || glyphListElem(ti) == nil {
				e.refuse("glyph-list-type")
			}
			set(res(0), ti)
		case "parser-build":
			// a compile-time Parser converted to the BuiltParser(T) of its
			// slot (R-17-PARSE-24): the checker's instance
			bt := e.l.cr.ParserBuildTypes[in.Src.(parse.Expr)]
			if bt == nil {
				e.refuse("parser-build-untyped")
			}
			set(res(0), bt)
		case "binary":
			x, ok := in.Src.(*parse.BinaryExpr)
			if !ok {
				e.refuse("binary-src")
			}
			if _, c := e.wideConst[x]; c || e.wide[x] == wideInner || e.wide[x] == wideKeep {
				// exact at 128 bits: the expression's own type when it is
				// a wide one, else the signed 128-bit word
				if ti := e.exprTI(x); ti != nil && e.llOf(ti) == "i128" && ti.Kind != check.TkDecimal && (check.IsWideUnsigned(ti) || !e.l.exprReadsUnsigned(x)) {
					set(res(0), ti)
				} else if e.l.exprReadsUnsigned(x) {
					// its worst case lies past the signed 128-bit word,
					// inside the unsigned one (R-02-INT_RANGE-5, #722): the
					// unsigned 128-bit word, so every consumer reads its
					// i128 unsigned by its type, as a value of an unsigned
					// 128-bit range (readsWideUnsigned)
					set(res(0), uwideTI)
				} else {
					set(res(0), wideTI)
				}
				return
			}
			switch x.Op {
			case scan.EQEQ, scan.SLASHEQ, scan.LT, scan.GT, scan.LTEQ, scan.GTEQ, scan.KW_XOR:
				set(res(0), boolTI)
			default:
				ti := e.exprTI(x)
				if ti == nil || ti.Kind == check.TkByte {
					ti = integralTI // Byte arithmetic runs on the word (§2.8)
				}
				if !check.IsWord(ti) && e.llOf(ti) == "i64" && (wordLiteral(x.Left) || wordLiteral(x.Right)) {
					// arithmetic with a literal inside the unsigned word on
					// the word (binaryV): its bits read unsigned, as the old
					// path reads them (isWordExpr of the literal)
					ti = wordTI
				}
				set(res(0), ti)
			}
		case "unary":
			x, ok := in.Src.(*parse.UnaryExpr)
			if !ok {
				e.refuse("unary-src")
			}
			if x.Op == scan.KW_NOT {
				set(res(0), boolTI)
			} else {
				ti := e.exprTI(x)
				if ti == nil || ti.Kind == check.TkByte {
					ti = integralTI
				}
				if len(in.Args) == 1 {
					// the negation of a 128-bit operand (a literal past the
					// word, `-1208925819614629174706176`) is 128-bit too
					if at := e.ti[in.Args[0].V]; at != nil && e.llOf(at) == "i128" && e.llOf(ti) != "i128" {
						ti = at
					}
				}
				set(res(0), ti)
			}
		case "exists":
			set(res(0), boolTI)
		case "lr-index", "lr-tag", "lr-trip", "lr-inrange", "lr-gpos", "lr-gacc", "lr-budget", "lr-sym", "lr-abs":
			set(res(0), boolTI) // the loop pass's tests (loops.go)
		case "attr:range":
			// `xs'range` of a List or String: 1..count(xs), iterated only
			// (R51; a range value has no run-time representation)
			if x, ok := in.Src.(*parse.AttrExpr); ok && len(in.Args) == 0 && e.typeReceiver(x) {
				lo, hi, ok := e.typeRangeBounds(x)
				if rt := e.rangeValTI(x); !ok && e.isRangeVal(rt) && rt.Elem != nil &&
					(rt.Elem.Kind == check.TkRange || check.IsWide(rt.Elem) || check.IsWord(rt.Elem)) {
					if _, holed := memberRuns(rt.Elem); !holed {
						// `T'range` of a 128-bit or unsigned word type, read as
						// a value: its exact bounds (a loop over it walks the
						// range value, iterRep)
						if blo, bhi, ok128 := boundsI128(rt.Elem); ok128 {
							if e.typeRngWide == nil {
								e.typeRngWide = map[int][2]*big.Int{}
							}
							e.typeRngWide[res(0)] = [2]*big.Int{blo, bhi}
							set(res(0), rt)
							return
						}
					}
				}
				if _, isID := x.X.(*parse.IdentExpr); !ok && !isID {
					// `Pkg.T'range` (`Bits.Word64'range`) the checker left
					// untyped: the range value of the type the qualified
					// name names, its exact bounds
					if qt := e.qualifiedMemberType(x.X); qt != nil && (qt.Kind == check.TkRange || qt.Kind == check.TkIntegral) {
						if _, holed := memberRuns(qt); !holed {
							if blo, bhi, ok128 := boundsI128(qt); ok128 {
								if e.typeRngWide == nil {
									e.typeRngWide = map[int][2]*big.Int{}
								}
								e.typeRngWide[res(0)] = [2]*big.Int{blo, bhi}
								set(res(0), &check.TypeInfo{Kind: check.TkRange, Elem: qt})
								return
							}
						}
					}
				}
				if !ok {
					// a type with holes: its member positions 0 .. n-1, each
					// mapped to its member where the loop binds it
					// (lowerForAttrRange's, R-02-EXCEPT-2)
					xid, isID := x.X.(*parse.IdentExpr)
					if !isID {
						e.refuse("attr-range-qualified")
					}
					sym := e.l.cr.Refs[xid]
					runs, holed := memberRuns(sym.Type)
					if !holed || len(runs) < 2 {
						if os.Getenv("OIR_WHY") != "" {
							rt := e.rangeValTI(x)
							fmt.Fprintf(os.Stderr, "oir-why: attr-range-type %s rv %v carried %v\n", check.DisplayName(e.l.cr, sym.Type), rt, rt != nil && e.isRangeVal(rt))
						}
						e.refuse("attr-range-type")
					}
					n := int64(0)
					for _, r := range runs {
						n += r.hi - r.lo + 1
					}
					lo, hi = 0, n-1
					if e.typeHoles == nil {
						e.typeHoles = map[int][]memberRun{}
					}
					e.typeHoles[res(0)] = runs
				}
				e.typeRng[res(0)] = [2]int64{lo, hi}
				if xid, isID := x.X.(*parse.IdentExpr); isID {
					e.typeRngTI[res(0)] = e.l.cr.Refs[xid].Type
				} else {
					e.typeRngTI[res(0)] = e.qualifiedMemberType(x.X)
				}
				if ti := e.rangeValTI(x); e.isRangeVal(ti) {
					set(res(0), ti) // `T'range` as a value (oir_range.go)
				}
				return
			}
			if x, ok := in.Src.(*parse.AttrExpr); ok && len(in.Args) == 0 {
				// `Pkg.T'range` (`Bits.Word64'range`) read as a value: the
				// type's exact bounds, as for a bare type name
				if rt := e.rangeValTI(x); e.isRangeVal(rt) && rt.Elem != nil && rt.Elem.Kind == check.TkRange {
					if _, holed := memberRuns(rt.Elem); !holed {
						if blo, bhi, ok128 := boundsI128(rt.Elem); ok128 {
							if e.typeRngWide == nil {
								e.typeRngWide = map[int][2]*big.Int{}
							}
							e.typeRngWide[res(0)] = [2]*big.Int{blo, bhi}
							set(res(0), rt)
							return
						}
					}
				}
			}
			if len(in.Args) != 1 || e.ti[in.Args[0].V] == nil {
				e.refuse("attr-range-form")
			}
			at := e.ti[in.Args[0].V]
			if at.Kind != check.TkSequence || e.llOf(at) != "ptr" {
				e.refuse("attr-range-of-%s", typeName(at))
			}
			e.posRange[res(0)] = in.Args[0].V
			if ti := e.rangeValTI(in.Src.(parse.Expr)); e.isRangeVal(ti) {
				set(res(0), ti) // `xs'range` as a value: 1..count(xs)
			}
		case "attr:first", "attr:last", "attr:count":
			x, ok := in.Src.(*parse.AttrExpr)
			if xt := e.exprTI(x.X); ok && len(in.Args) == 1 && !e.isRange(in.Args[0].V) && e.ti[in.Args[0].V] == nil &&
				(check.IsRangeValue(xt) || (xt != nil && xt.Kind == check.TkRef && check.IsRangeValue(xt.Elem))) {
				return // its operand's type is not known yet (a later block's definition)
			}
			if ok && len(in.Args) == 1 && e.ti[in.Args[0].V] != nil && e.ti[in.Args[0].V].Kind == check.TkRef &&
				e.isRangeVal(e.ti[in.Args[0].V].Elem) && !e.isRange(in.Args[0].V) {
				// of an `@Range(T)` read inside its `?` guard: its payload's
				ti := e.ti[in.Args[0].V].Elem.Elem
				if in.What == "attr:count" || plainIntegral(ti) {
					ti = integralTI
				}
				set(res(0), ti)
				return
			}
			if ok && len(in.Args) == 1 && !e.isRange(in.Args[0].V) && e.isRangeVal(e.ti[in.Args[0].V]) {
				// of a range value held in a variable (oir_range.go)
				ti := e.ti[in.Args[0].V].Elem
				if in.What == "attr:count" || plainIntegral(ti) {
					ti = integralTI
				}
				set(res(0), ti)
				return
			}
			if ok && len(in.Args) == 1 {
				// `r'first` / `'last` / `'count` of a range value (no
				// run-time representation: its bounds' variables, rng)
				if bd, isRng := e.rng[in.Args[0].V]; isRng {
					ti := e.exprTI(x)
					if in.What == "attr:count" || ti == nil || plainIntegral(ti) {
						ti = integralTI
					}
					if e.ti[bd[0]] == nil || e.ti[bd[1]] == nil {
						e.refuse("attr-of-range-bounds")
					}
					set(res(0), ti)
					return
				}
			}
			if !ok || len(in.Args) != 0 || !e.typeReceiver(x) {
				if os.Getenv("OIR_WHY") != "" {
					fmt.Fprintf(os.Stderr, "oir-why: attr %s ok %v args %v src %T\n", in.What, ok, in.Args, in.Src)
					if len(in.Args) == 1 {
						fmt.Fprintf(os.Stderr, "oir-why:   ti %s\n", typeName(e.ti[in.Args[0].V]))
					}
				}
				e.refuse("prim-%s", in.What)
			}
			ti := e.exprTI(x)
			if id, ok := x.X.(*parse.IdentExpr); ti == nil && ok && in.What != "attr:count" {
				if sym := e.l.cr.Refs[id]; sym != nil && sym.Kind == check.SymType && sym.Type != nil {
					ti = sym.Type // `T'first` / `T'last`: a value of T
				}
			}
			if ti == nil && in.What != "attr:count" {
				ti = e.qualifiedMemberType(x.X) // `Pkg.T'last`
			}
			if ti == nil || plainIntegral(ti) || in.What == "attr:count" {
				ti = integralTI
			}
			set(res(0), ti)
		case "attr:bits", "attr:digits", "attr:ordinal", "attr:name", "attr:code", "attr:symbol":
			// a static attribute of a type or of an enumeration literal
			// (§2.9, lowerAttrExpr's fold): `Byte'bits`, `T'digits`,
			// `Monday'ordinal`, `Monday'name`, `Eff'code`
			x, ok := in.Src.(*parse.AttrExpr)
			if !ok || len(in.Args) != 0 || !(e.typeReceiver(x) || e.literalReceiver(x)) {
				e.refuse("prim-%s", in.What)
			}
			ti := e.exprTI(x)
			if in.What == "attr:name" || in.What == "attr:symbol" {
				ti = stringTI
			} else if ti == nil || plainIntegral(ti) {
				ti = integralTI
			}
			set(res(0), ti)
		case "constant:NONE":
			ti := e.exprTI(in.Src.(parse.Expr))
			if ti != nil && ti.Kind == check.TkUnion {
				set(res(0), ti) // a nullary variant named NONE is no Memory NONE
				return
			}
			if ti == nil {
				e.noneAt[res(0)] = true // typed by its destination (typeNones), as the literal
				return
			}
			if ti.Kind != check.TkRef {
				e.refuse("none-typed-%s", typeName(ti))
			}
			set(res(0), ti)
		case "concat", "format":
			ti := e.exprTI(in.Src.(parse.Expr))
			if in.What == "concat" && ti != nil && ti.Kind == check.TkSequence && e.llOf(ti) == "ptr" {
				set(res(0), ti) // a List `&` (§17.1)
				return
			}
			if in.What == "concat" && ti != nil && ti.Kind == check.TkSequence && len(in.Args) == 2 {
				// a List `&` the checker typed by an element it does not
				// carry (`List(1) & List(2, 3)`: literal elements): the
				// List of its operands' element type, when they agree
				at, bt := e.ti[in.Args[0].V], e.ti[in.Args[1].V]
				if at == nil || bt == nil {
					return // (typed in a later pass)
				}
				if at.Kind == check.TkSequence && bt.Kind == check.TkSequence && e.llOf(at) == "ptr" && e.llOf(bt) == "ptr" &&
					sameElemType(e.l, setElemType(at), setElemType(bt)) {
					set(res(0), at)
					return
				}
			}
			if in.What == "concat" && !check.IsParserClass(ti) && len(in.Args) == 2 {
				if at, bt := e.ti[in.Args[0].V], e.ti[in.Args[1].V]; check.IsParserClass(at) && check.IsParserClass(bt) && check.DisplayName(e.l.cr, at) == check.DisplayName(e.l.cr, bt) {
					ti = at // `p & q` of two Parsers the checker left untyped: a Parser
				}
			}
			if in.What == "concat" && check.IsParserClass(ti) && e.llOf(ti) == "ptr" {
				set(res(0), ti) // a Parser sequence `p & q` (§17.22, lowerParserSequence)
				return
			}
			if ti == nil || check.AsList(ti).Kind != check.TkSequence {
				e.refuse("%s-typed-%s", in.What, typeName(ti))
			}
			set(res(0), ti)
		case "compound":
			st := in.Src.(*parse.CompoundAssignStmt)
			if len(in.Args) > 0 && e.ti[in.Args[0].V] != nil {
				lt := e.ti[in.Args[0].V]
				if st.Op == scan.AMP_EQ || plainIntegral(lt) {
					set(res(0), lt)
				} else {
					set(res(0), integralTI)
				}
			}
		case "case-match":
			w := e.whenOf(in.Src)
			if e.p6Payload[in.Args[0].V] != nil && w != nil && !w.Pattern.Others {
				set(res(0), boolTI)
				return // a handler's dispatch on the payload's type (p6PanicMatch)
			}
			if w == nil || w.Pattern.TypeName != nil || w.Pattern.Others {
				e.refuse("case-pattern")
			}
			if cs := e.unionCases(in); cs != nil {
				if len(in.Args) != 1 {
					e.refuse("case-union-pattern")
				}
				for _, v := range w.Pattern.Values {
					if _, ok := e.l.patternVariantTag(v, cs); !ok {
						e.refuse("case-union-choice")
					}
				}
			} else if len(w.Pattern.Values) != len(in.Args)-1 {
				e.refuse("case-pattern")
			}
			set(res(0), boolTI)
		case "convert":
			call, ok := in.Src.(*parse.CallExpr)
			if !ok || len(call.Args) != 1 || len(in.Args) != 1 {
				e.refuse("convert-form")
			}
			ti := e.exprTI(call)
			if ts := oir.TypeNamed(e.l.cr, call.Func); ts != nil && (ti == nil || plainIntegral(ti)) {
				ti = ts.Type // `Hardware.Uint64(8)`: the type the qualified name names
			}
			if ti == nil {
				if sym := e.l.calleeSymOf(call); sym != nil && sym.Kind == check.SymType {
					ti = sym.Type
				}
			}
			if sym := e.l.calleeSymOf(call); sym != nil && sym.Kind == check.SymTypeParam && e.l.instSubst != nil {
				// `N(x)` in an instance: to the instance's type argument
				ti = e.l.substInstance(sym.Type, e.l.instSubst, 0)
			}
			if ti == nil || (e.llOf(ti) != "i64" && e.llOf(ti) != "i8" && e.llOf(ti) != "i128" && e.llOf(ti) != "double" &&
				!(ti.Kind == check.TkBoolean && e.llOf(ti) == "i1") && !hwScalarConversion(ti, e.llOf(ti))) {
				if os.Getenv("OIR_WHY") != "" && ti != nil {
					fmt.Fprintln(os.Stderr, "oir-why: convert-to", e.llOf(ti), ti.HardwareName, check.DisplayName(e.l.cr, ti))
				}
				e.refuse("convert-to-%s", typeName(ti))
			}
			set(res(0), ti)
		case "own":
			// a `mutable` binding's own value (oir build.go own): its
			// source's type; a source typed by its destination (an empty
			// literal, NONE) takes the binding's through it (typeNones)
			if len(in.Args) == 1 {
				if e.ownAt == nil {
					e.ownAt = map[int]int{}
				}
				e.ownAt[res(0)] = in.Args[0].V
				if e.ti[in.Args[0].V] != nil {
					set(res(0), e.ti[in.Args[0].V])
				}
			}
			return
		case "collect":
			// a value collected into the List slot of a storing binding
			// (CollectBinds, FX13 #1232): that List type
			lt := e.l.collectList(in.Src.(parse.Expr))
			if lt == nil {
				e.refuse("collect-slot")
			}
			set(res(0), lt)
		case "seq-of":
			// an operand of a Core collection call read as the List of its
			// elements (oirSeqOf, #1181)
			if len(in.Args) != 1 {
				e.refuse("seq-of-form")
			}
			lt := e.l.seqOfList(in.Src.(parse.Expr))
			if lt == nil {
				e.refuse("seq-of-untyped")
			}
			set(res(0), lt)
		case "text-codepoints":
			// a String read as the List of its code points (R-02-SUBSET-3)
			set(res(0), &check.TypeInfo{Kind: check.TkSequence, Elem: check.BuiltinTypes()["CodePoint"], Params: []*check.TypeInfo{check.BuiltinTypes()["CodePoint"]}})
		case "codepoint-text":
			// a List of code points bound to a String slot (R-02-SUBSET-3)
			set(res(0), stringTI)
		case "subset-widen":
			// a List of a glyph subset bound to a List of a wider one
			// (R-02-SUBSET-3): the destination the checker recorded
			if src, ok := in.Src.(parse.Expr); !ok || e.l.cr.SubsetWidens[src] == nil {
				e.refuse("subset-widen-dest")
			}
			set(res(0), e.l.cr.SubsetWidens[in.Src.(parse.Expr)])
		case "range-list":
			// a range value as a query's source: the List of its members
			// (reboxRange)
			if len(in.Args) != 1 || !e.rangeSource(in.Args[0].V) {
				e.refuse("range-list-source")
			}
			var el *check.TypeInfo
			if st := e.ti[in.Args[0].V]; st != nil && e.isRangeVal(st) {
				el = st.Elem
			}
			if el == nil {
				e.refuse("range-list-elem")
			}
			set(res(0), &check.TypeInfo{Kind: check.TkSequence, Elem: el})
		case "ret-make":
			// a return's result made in a `try`/`with` body (#1067): the
			// function's result type
			if e.retMade == nil {
				e.retMade = map[int]bool{}
			}
			e.retMade[res(0)] = true
			set(res(0), e.resultTI(in.Res))
		case "rebox":
			// a value moved between a scalar and a reference slot (the
			// builder's bind): typed by its destination (typeNones),
			// carried only when both sides share one representation and
			// own nothing (the runtime's String literal as an `@Byte`)
			if len(in.Args) != 1 {
				e.refuse("rebox-form")
			}
			if e.reboxAt == nil {
				e.reboxAt = map[int]int{}
			}
			e.reboxAt[res(0)] = in.Args[0].V
		case "range":
			x, ok := in.Src.(*parse.RangeExpr)
			if !ok || len(in.Args) != 2 || x.Low == nil || x.High == nil {
				e.refuse("range-form")
			}
			e.rng[res(0)] = [2]int{in.Args[0].V, in.Args[1].V}
			if ti := e.rangeValTI(x); e.isRangeVal(ti) {
				set(res(0), ti) // its value, where it is read as one (oir_range.go)
			}
		default:
			if _, ok := e.stringOpsConstant(in.Src); ok {
				set(res(0), stringTI) // StringOps.CRLF / NEWLINE: a String
				return
			}
			if strings.HasPrefix(in.What, "constant:") {
				if sv := e.l.staticConstOf(in.Src); sv != nil {
					if e.staticAt == nil {
						e.staticAt = map[int]*check.StaticValue{}
					}
					e.staticAt[res(0)] = sv
					if e.l.cr.RuntimeUnit {
						// the runtime carries no List value: its static
						// table is the raw address of the seq the runtime's
						// seq_* functions read (`@Byte`, inRuntimeUnit)
						set(res(0), &check.TypeInfo{Kind: check.TkRef, Elem: &check.TypeInfo{Kind: check.TkByte}, RawAddress: true})
						return
					}
					set(res(0), e.l.builtinCollection(sv.Type)) // static data (finding #1076)
					return
				}
				if _, pt, ok := e.l.platformMember(in.Src); ok {
					set(res(0), pt) // a build-target fact (lowerPlatformMember)
					return
				}
				ti := e.exprTI(in.Src.(parse.Expr))
				if ti == nil || ti.Kind != check.TkUnion {
					e.refuse("prim-%s", in.What)
				}
				set(res(0), ti) // a nullary variant read as a value
				return
			}
			e.refuse("prim-%s", in.What)
		}
	case oir.CCallInd:
		// a call through a function value: its type's result
		call, ok := in.Src.(*parse.CallExpr)
		if !ok || len(in.T) > 1 {
			e.refuse("call-ind-form")
		}
		if len(in.T) == 0 {
			return
		}
		ft := e.ti[in.Args[0].V]
		if ft == nil {
			return
		}
		if ft.Kind != check.TkFunc || len(ft.Returns) != 1 {
			e.refuse("call-ind-type")
		}
		rt := e.exprTI(call)
		if rt == nil {
			rt = ft.Returns[0]
		}
		if plainIntegral(rt) {
			rt = integralTI
		}
		if r0 := ft.Returns[0]; r0 != nil && r0.Kind == check.TkIntegral && fnABIType(r0) == "i128" {
			// a function type carries an `Integral` result as the 128-bit
			// word (fnABIType, #721): the exact value
			rt = wideTI
			if check.IsWide(r0) {
				rt = r0
			}
		}
		set(res(0), rt)
	case oir.CCall:
		if strings.HasSuffix(in.What, "-releasing") && len(in.T) == 0 {
			return // an update of a Releasable map in place (releasingMapOp)
		}
		call, ok := in.Src.(*parse.CallExpr)
		if !ok {
			e.refuse("call-src")
		}
		if len(in.T) == 0 {
			return
		}
		if ops := e.l.oirSeqCall[call]; ops != nil && len(in.T) == 1 && calleeNameOf(call) == "to_list" && len(call.Args) == 1 && ops[call.Args[0].Value] {
			// to_list of a materialised operand: the List of its elements
			set(res(0), e.l.seqOfList(call.Args[0].Value))
			return
		}
		if _, st, ok := e.l.toSetPlan(call); ok && len(in.T) == 1 {
			set(res(0), st) // lowerToSet's Set (oirToSet)
			return
		}
		if name := e.chanCall(call); name != "" {
			e.typeChanCall(in, call, name, set)
			return
		}
		if name := e.taskCall(call); name != "" {
			e.typeTaskCall(in, call, name, set)
			return
		}
		if e.l.panicRegister(call) {
			e.typeRegisterCall(in, set)
			return
		}
		if name := e.cancelCall(call); name != "" {
			e.typeCancelCall(in, call, name, set)
			return
		}
		if len(in.T) > 1 {
			// a call of several results (destructured, §11.1)
			sym := e.l.calleeSymOf(call)
			if sym == nil || sym.Type == nil || sym.Type.Kind != check.TkFunc || len(sym.Type.Returns) != len(in.T) {
				e.refuse("call-results-untyped")
			}
			rts := make([]*check.TypeInfo, len(sym.Type.Returns))
			for i, rt := range sym.Type.Returns {
				if rt != nil && mentionsTypeParam(rt) && e.l.instSubst == nil {
					// a generic callee's results over its arguments' types
					// (`both(a, b) return T, T`: the instance emitCall calls)
					r, wait := e.genericOver(sym, in, rt)
					if wait {
						return
					}
					if r != nil {
						rt = r
					}
				}
				if rt != nil && (plainIntegral(rt)) {
					rt = integralTI
				}
				rts[i] = rt
			}
			for i, rt := range rts {
				set(res(i), rt)
			}
			return
		}
		if sym := e.l.calleeSymOf(call); sym != nil && sym.Type != nil && len(sym.Type.Returns) > 1 {
			if fd, ok := sym.Decl.(*parse.FunctionDecl); ok && fd.Yields && yieldsTuples(fd) {
				// a tuple generator's call: its stream of packs (a generic
				// one's parts over its arguments' types, the instance
				// emitCall calls)
				parts := make([]*check.TypeInfo, len(sym.Type.Returns))
				for i, rt := range sym.Type.Returns {
					if rt != nil && mentionsTypeParam(rt) && e.l.instSubst == nil {
						r, wait := e.genericOver(sym, in, rt)
						if wait {
							return
						}
						rt = r
					}
					if rt == nil || mentionsTypeParam(rt) || !packPartLL(e.llOf(rt)) {
						e.refuse("call-pack-type")
					}
					parts[i] = rt
				}
				set(res(0), e.iterListOf(e.l.packTI(parts))) // (a List or a lazy stream: lazy.go)
				return
			}
		}
		if sym := e.l.calleeSymOf(call); sym != nil && sym.Type != nil && len(sym.Type.Returns) == 1 && sym.Type.Returns[0] != nil {
			if fd, ok := sym.Decl.(*parse.FunctionDecl); ok && fd.Yields && !yieldsTuples(fd) {
				// a generator's call: the List of what it yields (a
				// generic one's element over its arguments' types)
				el := sym.Type.Returns[0]
				if mentionsTypeParam(el) && e.l.instSubst == nil {
					rt, wait := e.genericOver(sym, in, el)
					if wait {
						return
					}
					if rt != nil {
						el = rt
					}
				}
				set(res(0), e.iterListOf(el)) // (a List or a lazy stream: lazy.go)
				return
			}
		}
		if e.methodMeasure(call) || isDiscreteCountCall(e.l, call) {
			set(res(0), integralTI) // `xs.count()`: an Integral, as count(xs); count(T) likewise
			return
		}
		if len(call.Args) == 1 && isOrdinalCallee(call.Func) && !isCodeCallee(call.Func) &&
			e.discreteBuiltin(call) && ordinalNeedsWide(e.exprTI(call.Args[0].Value)) {
			set(res(0), wideTI)
			return
		}
		if e.witnessUse(in) {
			wt := e.witness[in.Pos[0]].Type // Discrete.val(T, n): a T; try_val: an @T
			if isTryValCallee(call.Func) {
				wt = &check.TypeInfo{Kind: check.TkRef, Elem: wt}
			}
			if isDiscreteParseCallee(e.l, call) && isTryParse(call) {
				// try_parse: Result(T, String), the checker's instance
				wt = e.l.cr.ExprTypes[call]
				if !resultInst(wt) {
					e.refuse("try-parse-type")
				}
			}
			set(res(0), wt)
			return
		}
		if op := e.queryStep(call); op != "" {
			if rt := e.queryResultTI(in, op); rt != nil {
				set(res(0), rt)
			}
			return
		}
		if len(in.Pos) == 1 && in.Pos[0] >= 0 && e.ti[in.Pos[0]] == nil {
			if id, ok := call.Func.(*parse.IdentExpr); ok && id.Name.Name == "reverse" {
				return // (typed once its operand is: freeReverse)
			}
		}
		if e.freeReverse(call, in) {
			set(res(0), e.ti[in.Pos[0]]) // `reverse(xs)`: a List of xs's type
			return
		}
		if e.l.imageArg(call) != nil || isFormatToString(e.l, call) {
			set(res(0), stringTI) // image(x), Format.to_string(x): a String
			return
		}
		if check.ResultCtorTag(e.l.cr, call) >= 0 {
			// `Ok(v)` / `Err(x)`: the Result instance of its destination
			// (the checker's recordResultDest)
			rt := e.l.cr.ExprTypes[call]
			if !resultInst(rt) {
				e.refuse("result-ctor-untyped")
			}
			set(res(0), rt)
			return
		}
		if isBytesCall(call) && len(in.Args) == 1 && check.IsCodePointList(e.ti[in.Args[0].V]) && e.uses(res(0)) == 1 && e.iteratedOnly(res(0)) {
			if e.bytesAt == nil {
				e.bytesAt = map[int]bool{}
			}
			// `s.bytes()`: the new List(Byte) of s's UTF-8 encoding, for
			// its iteration (the encoding at the boundary it is)
			e.bytesAt[res(0)] = true
			set(res(0), byteListTI)
			return
		}
		if ft := e.fillOf(call); ft != nil {
			set(res(0), ft) // `List(T).fill(n, v)` (fillCall)
			return
		}
		if _, ht, ok := e.hwOp(call); ok {
			set(res(0), ht) // a Hardware fixed-width operation (hwOpCall)
			return
		}
		if m, ok := call.Func.(*parse.MemberExpr); ok && e.pkgQualified(m) == "Collections" && qualifiedListUpdate[m.Member.Name] && m.Member.Name != "contains" &&
			e.exprTI(call) == nil && len(in.Pos) == 2 && in.Pos[0] >= 0 {
			// `Collections.append(xs, v)`: the qualified spelling of the
			// compiler-provided operation (R-12-PROVIDED-1), the checker
			// leaving it untyped: the bare form's type, xs's List
			at := e.ti[in.Pos[0]]
			if at == nil {
				return // (typed once xs is)
			}
			if at.Kind == check.TkSequence && !check.IsBounded(at) {
				set(res(0), at)
				return
			}
		}
		if m, ok := call.Func.(*parse.MemberExpr); ok && e.pkgQualified(m) == "Collections" && e.exprTI(call) == nil && e.collBuiltin(call) {
			// `Collections.count(xs)` / `Collections.is_empty(xs)` the
			// checker left untyped (an f-string's interpolation): the bare
			// measure's type (R-12-PROVIDED-1)
			switch m.Member.Name {
			case "count":
				set(res(0), integralTI)
				return
			case "is_empty", "contains":
				set(res(0), boolTI)
				return
			case "merge", "intersect", "difference":
				// a combination of two collections of one type: that
				// type (finding #1269)
				if len(in.Pos) == 2 && in.Pos[0] >= 0 {
					if at := e.ti[in.Pos[0]]; at != nil {
						set(res(0), at)
					}
					return // (typed once the operand is)
				}
			}
		}
		ti := e.exprTI(call)
		if ti == nil {
			sym := e.l.calleeSymOf(call)
			if sym != nil && sym.Type == nil {
				if fd, ok := sym.Decl.(*parse.FunctionDecl); ok && fd != nil {
					if s2 := e.l.symOf(fd); s2 != nil && s2.Type != nil {
						sym = s2 // (the declaration's own symbol, typed)
					}
				}
			}
			if sym != nil && sym.Type != nil && sym.Type.Kind == check.TkFunc && len(sym.Type.Returns) == 1 && functionYieldsSym(sym) && e.l.instSubst == nil {
				// a generator's call the checker left untyped (Query's
				// `reverse(vs)`): the List of what it yields, over the
				// type parameters its arguments bind
				rt, wait := e.genericOver(sym, in, sym.Type.Returns[0])
				if wait {
					return
				}
				if rt != nil && !hasTypeParam(rt) {
					ti = &check.TypeInfo{Kind: check.TkSequence, Elem: rt, Params: []*check.TypeInfo{rt}}
				}
			} else if sym != nil && sym.Type != nil && sym.Type.Kind == check.TkFunc && len(sym.Type.Returns) == 1 {
				ti = sym.Type.Returns[0]
			} else if co := e.l.cr.CoreMethodOverload[call]; sym == nil && co != nil && co.Type != nil && co.Type.Kind == check.TkFunc &&
				len(co.Type.Returns) == 1 && !mentionsTypeParamFn(co.Type) {
				// a method-form call the checker resolved only by its
				// Core overload (`XML_NAME.capture("name")` in a constant's
				// initialiser): that function's result
				ti = co.Type.Returns[0]
			}
		}
		if ti != nil && hasTypeParam(ti) && len(ti.Params) == 1 && ti.Params[0].Kind == check.TkTypeParam && len(in.Pos) == 1 && e.l.instSubst != nil && e.asWordCall(call) {
			// Parse's `as_typed(p)`: a Parser(R) whose R no argument binds,
			// the type of its destination (typeNones: the instance's
			// result it is returned as, the binding it moves into)
			if e.asTypedAt == nil {
				e.asTypedAt = map[int]bool{}
			}
			e.asTypedAt[res(0)] = true
			return
		}
		if ti != nil && mentionsTypeParam(ti) && len(ti.Params) == 1 && ti.Params[0].Kind == check.TkTypeParam && len(in.Pos) >= 2 {
			if e.asWordCall(call) {
				// Parse's retyping conversions (as_typed_like, as_source,
				// as_built): the result's type argument is the second
				// operand's
				at := e.ti[in.Pos[1]]
				if at == nil {
					return // typed once that operand is
				}
				if len(at.Params) != 1 || hasTypeParam(at.Params[0]) {
					e.refuse("as-word-type")
				}
				ti = e.l.substInstance(ti, map[string]*check.TypeInfo{ti.Params[0].ParamName: at.Params[0]}, 0)
			}
		}
		if ti != nil && (mentionsTypeParam(ti) || hasTypeParam(ti)) && e.l.instSubst == nil {
			// a generic callee's result over the type parameters its
			// arguments bind (the instance emitCall calls: substSig)
			if rt, wait := e.genericResult(call, in); wait {
				return
			} else if rt != nil {
				ti = rt
			} else if lt, wait := e.sameListResult(call, in, ti); wait {
				return
			} else if lt != nil {
				ti = lt
			}
		}
		if ti == nil {
			if os.Getenv("OIR_WHY") != "" {
				sym := e.l.calleeSymOf(call)
				fmt.Fprintf(os.Stderr, "oir-why: %s call-untyped %s typeof %v overload %v method %v sym %v\n", e.fd.Name.Name, calleeNameOf(call), e.l.cr.TypeOf[call], e.l.cr.Overload[call] != nil, e.l.cr.MethodOverload[call] != nil, sym != nil)
				if et := e.l.cr.ExprTypes[call]; et != nil {
					fmt.Fprintln(os.Stderr, "oir-why:   exprtypes kind", et.Kind, "params", len(et.Params))
				}
				if it := e.l.cr.InstTypes[call]; it != nil {
					fmt.Fprintln(os.Stderr, "oir-why:   insttypes kind", it.Kind)
				}
				if sym != nil && sym.Type != nil {
					fmt.Fprintf(os.Stderr, "oir-why:   sym kind %v returns %d\n", sym.Type.Kind, len(sym.Type.Returns))
				} else if sym != nil {
					fmt.Fprintf(os.Stderr, "oir-why:   sym %v %T untyped\n", sym.Kind, sym.Decl)
				}
			}
			e.refuse("call-untyped-%s", calleeNameOf(call))
		}
		if e.wideCalls[call] && e.l.wideQuotientKept(call) {
			// Math.quotient / remainder of a wide operand: the exact
			// result at 128 bits (lowerMathIntegerCall)
			if ti == nil || e.llOf(ti) != "i128" || (e.l.exprReadsUnsigned(call) && !check.IsWideUnsigned(ti)) {
				ti = wideTI
				if e.l.exprReadsUnsigned(call) {
					ti = uwideTI // its exact result reads unsigned (#722)
				}
			}
			set(res(0), ti)
			return
		}
		if ti != nil && openTI(ti, 0) && e.l.instSubst == nil {
			if sym := e.l.calleeSymOf(call); sym != nil && sym.Type != nil && sym.Type.Kind == check.TkFunc && len(sym.Type.Params) == len(in.Pos) {
				subst := map[string]*check.TypeInfo{}
				fd, _ := sym.Decl.(*parse.FunctionDecl)
				for i, v := range in.Pos {
					if v < 0 || e.witness[v] == nil || e.witness[v].Type == nil {
						continue
					}
					if pt := sym.Type.Params[i]; pt != nil && pt.Kind == check.TkTypeParam {
						subst[pt.ParamName] = e.witness[v].Type
					} else if fd != nil && i < len(fd.Params) && fd.Params[i].TypeParam != nil {
						subst[fd.Params[i].TypeParamName()] = e.witness[v].Type // `to: type T`
					}
				}
				if len(subst) > 0 {
					if rt := e.l.substSig(ti, subst); rt != nil && !sigOpen(rt) && !openTI(rt, 0) {
						ti = rt
					} else if rt := e.l.substInstance(ti, subst, 0); rt != nil && !openTI(rt, 0) {
						ti = rt
					}
				}
			}
		}
		if ti != nil && (ti.Kind == check.TkClass || ti.Kind == check.TkGroup) && hasTypeParam(ti) && e.l.instSubst == nil {
			// an open generic call that is an argument of another generic
			// call (`enqueue(priority_queue(), 2.5)`, finding #977): the
			// parameter's type over the outer call's type arguments
			// (noteGenericArgDests), as its instance is
			if dt := e.l.callDestType(call); dt != nil && dt.Kind == ti.Kind && !hasTypeParam(dt) &&
				e.l.cr.GenericBase(dt) != nil && e.l.cr.GenericBase(dt) == e.l.cr.GenericBase(ti) {
				ti = dt
			}
		}
		if plainIntegral(ti) {
			ti = integralTI
			// a result carried at 128 bits (an `Integral` result of the
			// 128-bit word, #563): its storage is the callee's
			if sym := e.l.calleeSymOf(call); sym != nil && sym.Type != nil && sym.Type.Kind == check.TkFunc &&
				len(sym.Type.Returns) == 1 && check.IsWide(sym.Type.Returns[0]) {
				ti = sym.Type.Returns[0]
			}
		}
		set(res(0), ti)
	case oir.CNew:
		if in.What == "inject" {
			set(res(0), e.injectStep(in))
			return
		}
		if in.What == "yield-accumulator" || in.What == "gen-stream" {
			if selection, ok := in.Src.(*parse.IndexExpr); ok && in.What == "yield-accumulator" {
				lt := e.exprTI(selection)
				if lt == nil || lt.Kind != check.TkSequence {
					e.refuse("gather-typed")
				}
				set(res(0), lt)
			} else {
				set(res(0), e.yieldList())
			}
			return
		}
		call, ok := in.Src.(*parse.CallExpr)
		if !ok || in.What != "construct" {
			e.refuse("new-%s", in.What)
		}
		ti := e.exprTI(call)
		if ti == nil {
			// a package-qualified group constructor the checker left
			// untyped: a §15.6 catalogue value (`Panic.IndexOutOfRange(…)`,
			// `Panic.SinkTimeout(…)`), the group its name declares (the
			// old path's lowerCallQualifiedGroupCtor)
			// or a gateway's callback channel (`Gw.on_free(capacity = 4)`,
			// the type its declaration names)
			if mt := e.qualifiedMemberType(call.Func); mt != nil && (mt.Kind == check.TkGroup || (mt.Kind == check.TkChannel && mt.Callback != nil)) {
				ti = mt
			}
		}
		if lt := e.l.cr.LiteralColls[call]; lt != nil && (ti == nil || isCollKind(ti.Kind) && setElemType(ti) == nil) {
			// a bare collection literal (`List()`, `Map()`): the type of
			// the slot it is bound to (the checker's LiteralColls, P3)
			ti = lt
		}
		facadeList := ti != nil && ti.Kind == check.TkClass && hasTypeParam(ti) && e.l.facadeName(ti) == "List" && e.l.instSubst == nil
		if facadeList && len(in.Args) > 0 && e.ti[in.Args[0].V] == nil {
			return // its elements' type is not known yet (a later pass)
		}
		if ti != nil && (ti.Kind == check.TkSequence || facadeList) && (facadeList || setElemType(ti) == nil || (mentionsTypeParam(setElemType(ti)) && e.l.instSubst == nil)) && len(in.Args) > 0 && e.ti[in.Args[0].V] != nil {
			// (Collections' List(T) class the checker typed a literal
			// argument of a generic callee by, `sort(List(Vec(…), …))`:
			// likewise)
			// (or one the checker typed by a generic parameter's List(T):
			// the List of its elements' type, the instance the call takes)
			// an unbound List literal of elements (`xs.at(List(1, 3))`): a
			// List of its first element's type (the old path's
			// litElemType)
			et := e.ti[in.Args[0].V]
			for _, a := range in.Args[1:] {
				if at := e.ti[a.V]; at != et && !literalElemFits(at, et, e.llOf(et)) {
					e.refuse("list-literal-mixed")
				}
			}
			ti = &check.TypeInfo{Kind: check.TkSequence, Elem: et}
		}
		if ti != nil && isCollKind(ti.Kind) && setElemType(ti) == nil && collValueType(ti) == nil &&
			(len(in.Args) == 0 || ti.Kind == check.TkSet || ti.Kind == check.TkCollection) {
			// (a Set literal of untyped elements, `merge(s, Set(99, -99))`:
			// typed by the other operand, typeNones; its elements are
			// checked against that element type where it is built)
			// an empty literal no slot type reached (`List()` as a field
			// of a constructor inlined at a constant's read): typed by
			// its destination (typeNones), as NONE
			if e.emptyAt == nil {
				e.emptyAt = map[int]check.TypeKind{}
			}
			e.emptyAt[res(0)] = ti.Kind
			return
		}
		if ti != nil && (ti.Kind == check.TkUnion || (ti.Kind == check.TkChannel && ti.Callback != nil)) {
			set(res(0), ti) // (a gateway callback value: callbackNew)
			return
		}
		if ti != nil && ti.Kind == check.TkGroup && genericGroup(ti) && e.l.instSubst == nil && !call.CtorTemplate {
			// a generic group's construction the checker typed by the
			// generic (`Pair(key = 4, value = "x")` bound to an
			// `@Pair(Element, String)`): the instance it is bound to
			// (typeNones), whose fields type its arguments
			if e.genericAt == nil {
				e.genericAt = map[int]*check.TypeInfo{}
			}
			e.genericAt[res(0)] = ti
			return
		}
		if ti == nil || (ti.Kind != check.TkSequence && ti.Kind != check.TkSet && ti.Kind != check.TkCollection && ti.Kind != check.TkGroup && ti.Kind != check.TkClass) {
			e.refuse("new-%s", typeName(ti))
		}
		set(res(0), ti)
	case oir.CUpdate:
		if in.What == "yield" || in.What == "yield-from" {
			if _, selection := in.Src.(*parse.IndexExpr); selection {
				if lt := e.ti[in.Args[0].V]; lt != nil {
					set(res(0), lt)
				}
			} else {
				set(res(0), e.yieldList())
			}
			return
		}
		if in.What == "store-element" || in.What == "make-unique" {
			// `xs[i] = v` / `m[k] = v`: the updated collection; a loop's
			// make-unique: the list, sole held
			if bt := e.ti[in.Args[0].V]; bt != nil {
				set(res(0), bt)
			}
			return
		}
		if strings.HasPrefix(in.What, "store-field:") && rawRecord(e.ti[in.Args[0].V]) != nil {
			// `r.f = v` of a runtime record: the record's address again
			set(res(0), e.ti[in.Args[0].V])
			return
		}
		call, ok := in.Src.(*parse.CallExpr)
		if !ok || in.What != "copy-with-changes" || len(call.Args) == 0 || (!call.Args[0].From && !call.CtorTemplate && !(call.Synthetic && e.fd.Ctor != nil && e.fd.Ctor.Template)) {
			e.refuse("update-%s", in.What)
		}
		ti := e.exprTI(call)
		if ti == nil || (ti.Kind != check.TkGroup && ti.Kind != check.TkClass) {
			// (a class: the closing construction of a template
			// constructor, `copy_C(from old, …)`, §7.4.2)
			e.refuse("update-of-%s", typeName(ti))
		}
		set(res(0), ti)
	case oir.CGet:
		if strings.HasPrefix(in.What, "field-address:") {
			// a runtime record's field given as an address (R-16-INTR-17)
			set(res(0), &check.TypeInfo{Kind: check.TkRef, Elem: &check.TypeInfo{Kind: check.TkByte}, RawAddress: true})
			return
		}
		at := e.ti[in.Args[0].V]
		if at == nil {
			return
		}
		if in.What == "option-read" {
			set(res(0), at.Elem)
			return
		}
		if in.What == "narrow" {
			x, _ := in.Src.(*parse.IdentExpr)
			nt := e.l.cr.TypeOf[x]
			if x == nil || nt == nil {
				e.refuse("narrow-untyped")
			}
			if plainIntegral(nt) {
				nt = integralTI
			}
			set(res(0), nt)
			return
		}
		if x, ok := in.Src.(*parse.MemberExpr); ok && strings.HasPrefix(in.What, "field:") {
			if pt := presentObject(at); pt != nil && e.llOf(at) == "ptr" {
				// a field of an `@T` of an object the checker narrowed to
				// present (`if n.next? ... n.next.field_v`, §8.3): the
				// pointer is the object (NONE is null)
				at = pt
			}
			if at.Kind == check.TkRef && at.Elem != nil && at.Elem.Kind == check.TkUnion && e.llOf(at) == "ptr" && e.llOf(at.Elem) == "ptr" {
				if _, ok := e.narrowF[x]; ok {
					// a payload field of an `@U` narrowed to present and to
					// a variant by its case arm (unionCases): the union's box
					at = at.Elem
				}
			}
			if nt, narrowed := e.l.cr.NarrowedMembers[x]; narrowed {
				// a field read the checker narrowed (`cur.next` after
				// `exit when not cur.next?`): the present value of an
				// `@T` of an object, the same pointer
				ft := e.fieldTI(at, x.Member.Name)
				if vl, ok := e.narrowF[x]; ok {
					if j, found := vl.fieldPos(x.Member.Name); found && j < len(vl.fieldTypeInfos) {
						ft = vl.fieldTypeInfos[j]
					}
				}
				if nt != nil && ft != nil && ft.Kind == check.TkRef && presentObject(ft) == nil && isInlineOpt(e.llOf(ft)) {
					// an `@T` field of a scalar T narrowed to present (`if
					// g.f? ... g.f`): the field's option, read as its T
					// where an operation reads it (plain, fit unwrap it)
					set(res(0), ft)
					return
				}
				if nt != nil && ft != nil && ft.Kind == check.TkRef && check.IsCodePointList(check.AsList(ft.Elem)) && check.IsCodePointList(check.AsList(nt)) &&
					e.llOf(ft) == "ptr" && e.llOf(nt) == "ptr" {
					// an `@String` field narrowed to present (`if c.phone?
					// ... c.phone`): the same pointer, its String (NONE is
					// null; a String is not counted)
					set(res(0), nt)
					return
				}
				if nt != nil && ft != nil && ft.Kind == check.TkRef && ft.Elem == nt &&
					e.llOf(ft) == "ptr" && e.llOf(nt) == "ptr" {
					set(res(0), nt)
					return
				}
				if nt == nil || ft == nil || presentObject(ft) == nil || e.llOf(ft) != "ptr" || e.llOf(nt) != "ptr" || e.l.layoutTI(nt) != e.l.layoutTI(presentObject(ft)) {
					e.refuse("field-narrowed")
				}
				set(res(0), nt)
				return
			}
			if vl, ok := e.narrowF[x]; ok && resultInst(at) {
				// `r.value` / `r.error` in its variant's arm: that
				// variant's type argument
				if vl.tag < 0 || int(vl.tag) >= len(at.Cases) || at.Cases[vl.tag].Fields[0].Name != x.Member.Name {
					e.refuse("result-field")
				}
				ft := at.Cases[vl.tag].Fields[0].Type
				if plainIntegral(ft) {
					ft = integralTI
				}
				set(res(0), ft)
				return
			}
			if vl, ok := e.narrowF[x]; ok && at.Kind == check.TkUnion {
				j, found := vl.fieldPos(x.Member.Name)
				if !found || j >= len(vl.fieldTypeInfos) || vl.fieldTypeInfos[j] == nil {
					e.refuse("variant-field-untyped")
				}
				ft := vl.fieldTypeInfos[j]
				if plainIntegral(ft) {
					ft = integralTI
				}
				set(res(0), ft)
				return
			}
			if at.Kind != check.TkGroup && at.Kind != check.TkClass {
				e.refuse("field-of-%s", typeName(at))
			}
			ft := e.fieldTI(at, x.Member.Name)
			if ft == nil {
				e.refuse("field-untyped")
			}
			if plainIntegral(ft) {
				ft = integralTI
			}
			set(res(0), ft)
			return
		}
		if _, ok := in.Src.(*parse.IndexExpr); ok && in.What == "at" && len(in.Args) == 2 && e.isRange(in.Args[1].V) && at.Kind == check.TkSequence && !check.IsBounded(at) {
			// `xs.at(lo..hi)` of a List (R-09-IDX-6): the elements at those
			// positions, in order, as `xs[lo..hi]` gives them (rangeSliceV;
			// the checker leaves the selection untyped: the List of xs's
			// elements, pipelineElem's)
			set(res(0), at)
			return
		}
		if _, ok := in.Src.(*parse.IndexExpr); ok && (in.What == "index" || in.What == "slice") && len(in.Args) == 2 && e.isRange(in.Args[1].V) {
			// `xs[lo..hi]` / `slice(xs, lo..hi)`: a new value of xs's type
			ti := e.exprTI(in.Src.(parse.Expr))
			if ti == nil && at != nil && at.Kind == check.TkSequence {
				// untyped by the checker (a slice inside Collections' own
				// List operations, whose operand is the library class):
				// the operand's List type
				ti = at
			}
			if ti == nil || (ti.Kind != at.Kind && !(at.Kind == check.TkRef && ti.Kind == at.Elem.Kind)) {
				e.refuse("slice-typed")
			}
			set(res(0), ti)
			return
		}
		if _, ok := in.Src.(*parse.IndexExpr); ok && (in.What == "index" || in.What == "at") && len(in.Args) == 2 {
			if it := e.ti[in.Args[1].V]; it != nil && (it.Kind == check.TkSequence || it.Kind == check.TkSet) && !e.mapKeyIndex(in.Args[0].V, it) {
				// `xs[ks]` / `xs.at(ks)` with a List or Set of indexes:
				// a new List (gatherV); a Map's List key (a String) is one
				// key (mapKeyIndex)
				ti := e.exprTI(in.Src.(parse.Expr))
				if ti == nil || ti.Kind != check.TkSequence {
					e.refuse("gather-typed")
				}
				set(res(0), ti)
				return
			}
		}
		if _, ok := in.Src.(*parse.IndexExpr); !ok || in.What != "index" && in.What != "at-element" {
			e.refuse("get-%s", in.What)
		}
		if at.Kind == check.TkRef {
			at = check.AsList(at.Elem) // a narrowed `@T` (a String: its List)
		}
		if at.Kind == check.TkCollection {
			vt := collValueType(at)
			if vt != nil && (plainIntegral(vt)) {
				vt = integralTI
			}
			set(res(0), vt) // `m[k]`: the value under k
			return
		}
		if at.Kind != check.TkSequence {
			e.refuse("index-%s", typeName(at))
		}
		set(res(0), setElemType(at))
	case oir.CIter:
		if in.What == "coro-yield" || e.typeChunkOp(in, set) {
			return // (the loop pass's chunk ops: oir_chunk.go)
		}
		st, ok := in.Src.(*parse.ForStmt)
		if !ok {
			e.refuse("iter-src")
		}
		switch in.What {
		case "iterator":
			src := in.Args[0].V
			var glyphRuns []memberRun
			if _, literal := e.rng[src]; literal {
				if elem := check.RangeValueElem(e.l.cr, st.Iter); elem != nil && elem.Kind == check.TkChar {
					glyphRuns = e.rangeLoopCarried(elem)
				}
			}
			if st.Step != nil {
				// `for i in lo..hi step s`: the sign of s sets the
				// direction (R-10-STEP-2), a range only
				r, ok := e.rng[src]
				_, pos := e.posRange[src] // `xs'range step s`: 1..count(xs)
				_, typed := e.typeRng[src]
				rv := !ok && !pos && !typed && !e.isRange(src) && e.isRangeVal(e.ti[src])
				if len(in.Args) != 2 || (!ok && !pos && !rv && !typed) {
					e.refuse("for-step")
				}
				if e.iter[res(0)] == nil {
					var el *check.TypeInfo
					runs := glyphRuns
					if ok {
						el = e.ti[r[0]]
					}
					if rv {
						el = e.ti[src].Elem
						runs = e.rangeLoopCarried(el)
					}
					if typed {
						el, runs = e.typeRngTI[src], e.typeHoles[src]
					}
					e.iter[res(0)] = &oirIter{elem: el, hasStep: true, step: in.Args[1].V, rv: rv, typed: rv || typed, runs: runs}
				}
				if ok && e.iter[res(0)].elem == nil {
					e.iter[res(0)].elem = e.ti[r[0]]
				}
				e.iterRep(e.iter[res(0)], src)
				return
			}
			if len(in.Args) != 1 {
				e.refuse("for-args")
			}
			if _, ok := e.posRange[src]; ok {
				if e.iter[res(0)] == nil {
					e.iter[res(0)] = &oirIter{}
				}
				return
			}
			if _, ok := e.typeRng[src]; ok {
				if e.iter[res(0)] == nil {
					// the element is the discrete type itself (an
					// enumeration's member, not its ordinal)
					e.iter[res(0)] = &oirIter{elem: e.typeRngTI[src], typed: true, runs: e.typeHoles[src]}
				}
				return
			}
			if r, ok := e.rng[src]; ok {
				if e.iter[res(0)] == nil {
					e.iter[res(0)] = &oirIter{elem: e.ti[r[0]], runs: glyphRuns}
				}
				if e.iter[res(0)].elem == nil {
					e.iter[res(0)].elem = e.ti[r[0]] // (its bound typed in a later pass)
				}
				e.iterRep(e.iter[res(0)], src)
				return
			}
			if e.ti[src] == nil {
				return
			}
			if e.isRangeVal(e.ti[src]) {
				// a range value held in a variable (oir_range.go): its
				// bounds, its element its type's (lowerForRangeValue)
				runs := e.rangeLoopCarried(e.ti[src].Elem)
				if e.iter[res(0)] == nil {
					e.iter[res(0)] = &oirIter{elem: e.ti[src].Elem, rv: true, typed: true, runs: runs}
				}
				e.iterRep(e.iter[res(0)], src)
				return
			}
			if e.ti[src].Kind == check.TkCollection && e.llOf(e.ti[src]) == "ptr" {
				if st.Var2.Name == "" {
					e.refuse("for-over-map-one-var")
				}
				set(res(0), e.ti[src])
				e.iter[res(0)] = &oirIter{list: true, mapKV: true, elem: collKeyType(e.ti[src]), val: collValueType(e.ti[src])}
				return
			}
			if e.ti[src].Kind == check.TkClass {
				// a class implementing Iterator(T) (R-10-LOOP-4,
				// lowerForUserIterator): the iterator is a copy of the
				// object of its own, lent to `next` at each step; a
				// Releasable one is the old path's (its release)
				fd, ent, ok := e.l.userIteratorNext(st.Iter)
				if !ok && !e.linear[src] {
					// a class implementing Iterable(T) (§6.4.1): the loop
					// walks the List its `iterator` yield function returns,
					// a new List the loop owns (materialiseIterableClass,
					// finding #706); the object is only read
					if itf, isIt := e.l.userIterator(st.Iter); isIt && itf.mangled != "" {
						el := e.l.userIteratorElem(st.Iter)
						if el == nil || e.llOf(el) == "" || hasTypeParam(el) || (e.countedTI(el) && !seqByContent(el)) {
							e.refuse("for-over-iterable-elem")
						}
						// (its result is a List or a lazy stream: lazy.go)
						set(res(0), e.iterListOf(el))
						e.iter[res(0)] = &oirIter{list: true, elem: el, stream: itf.mangled, lazy: true}
						return
					}
				}
				if !ok || ent.mangled == "" || (e.linear[src] != e.l.implementsReleasable(e.ti[src])) {
					e.refuse("for-over-class")
				}
				var el *check.TypeInfo
				if fs := e.l.symOf(fd); fs != nil && fs.Type != nil && len(fs.Type.Returns) == 1 && fs.Type.Returns[0] != nil &&
					fs.Type.Returns[0].Kind == check.TkRef {
					el = fs.Type.Returns[0].Elem
				}
				if el == nil || e.llOf(el) == "" || hasTypeParam(el) {
					e.refuse("for-over-class-elem")
				}
				set(res(0), e.ti[src])
				e.iter[res(0)] = &oirIter{cls: true, next: ent, elem: el}
				return
			}
			sty := e.ti[src]
			if sty.Kind == check.TkRef && sty.Elem != nil &&
				(sty.Elem.Kind == check.TkSequence || sty.Elem.Kind == check.TkSet) && e.llOf(sty) == "ptr" && e.llOf(sty.Elem) == "ptr" {
				// a presence-narrowed `@List(T)` / `@Set(T)` (#1336): the
				// reference is the collection's own pointer, so the loop
				// iterates the collection and holds its own reference to it
				sty = sty.Elem
			}
			if sty.Kind != check.TkSequence && sty.Kind != check.TkSet {
				e.refuse("for-over-%s", typeName(sty))
			}
			set(res(0), sty)
			if el := setElemType(sty); isPackTI(el) {
				// `for a, b in f()` over a tuple generator's stream
				e.iter[res(0)] = &oirIter{list: true, pack: el.Returns, lazy: e.isIterTI(sty)}
				return
			}
			e.iter[res(0)] = &oirIter{list: true, elem: setElemType(sty), lazy: e.isIterTI(sty)}
		case "next":
			it := e.iter[in.Args[0].V]
			if it != nil && it.pack != nil {
				if len(in.T) != 1+len(it.pack) {
					e.refuse("for-vars")
				}
				set(res(0), boolTI)
				for i, pt := range it.pack {
					if plainIntegral(pt) {
						pt = integralTI
					}
					set(res(i+1), pt)
				}
				return
			}
			if it != nil && it.mapKV {
				if len(in.T) != 3 {
					e.refuse("for-vars")
				}
				kt, vt := it.elem, it.val
				if plainIntegral(kt) {
					kt = integralTI
				}
				if plainIntegral(vt) {
					vt = integralTI
				}
				set(res(0), boolTI)
				set(res(1), kt)
				set(res(2), vt)
				return
			}
			if len(in.T) != 2 {
				e.refuse("for-vars")
			}
			if it == nil {
				return
			}
			set(res(0), boolTI)
			if it.cls {
				el := it.elem
				if plainIntegral(el) {
					el = integralTI
				}
				set(res(1), el)
				return
			}
			el := it.elem
			if el == nil {
				el = integralTI
			}
			if it.typed && e.llOf(el) != "" {
				if plainIntegral(el) {
					el = integralTI
				}
				set(res(1), el)
				return
			}
			if !it.list && it.w == "i128" {
				// a 128-bit range's element (R-02-INT_RANGE-3): its bounds'
				// 128-bit type, or the signed 128-bit word, as its cursor
				if e.llOf(el) != "i128" {
					el = wideTI
				}
				set(res(1), el)
				return
			}
			if !it.list {
				// a range's element: its bounds' type, or Integral
				if el.Kind != check.TkRange {
					el = integralTI
				}
				if sym := e.l.cr.Symbols[st]; sym != nil && sym.Type != nil && e.llOf(sym.Type) == "i64" {
					el = sym.Type
				}
			}
			set(res(1), el)
		default:
			e.refuse("iter-%s", in.What)
		}
	default:
		e.refuse("class-%s", in.Class)
	}
}

// ---- emission ------------------------------------------------------------

func blockLabel(i int) string { return fmt.Sprintf("o.b%d", i) }

func (e *oirEmitter) emit(format string, a ...any) { e.l.b.Emit(format, a...) }

func (e *oirEmitter) reg() string { return e.l.b.FreshReg() }

func (e *oirEmitter) emitBody() {
	l := e.l
	l.b.StartBlock("entry")
	if e.isMain && !l.runtime {
		l.emitRTCall("void @brava_rt_program_start()")
	}
	if l.debugMode {
		for i, param := range e.f.Params {
			if i < len(e.fd.Params) && !param.TypeArg && e.ti[param.V] != nil {
				e.used[param.V] = true
			}
		}
	}
	for v := range e.f.Vars {
		if !e.used[v] || e.ti[v] == nil {
			continue
		}
		if pi, ok := e.params[v]; ok && e.f.Params[pi].Loan && !e.byValueLoan(v) {
			e.slot[v] = paramReg(e.fd.Params[pi].Name.Name)
			if e.ll[v] == "ptr" && e.countedTI(e.ti[v]) && !(e.linear[v] && e.ti[v].Kind != check.TkClass) {
				e.counted[e.slot[v]] = true
			}
			continue
		}
		e.slot[v] = fmt.Sprintf("%%o.v%d", v)
		if e.debugPointerOptionSlot(v) {
			// The next word holds the debugger-visible lifetime flag. A
			// null payload alone cannot distinguish NONE from a dead local.
			e.emit("%s = alloca ptr, i64 2", e.slot[v])
			e.setDebugOptionLive(v, false)
		} else {
			e.emit("%s = alloca %s", e.slot[v], e.ll[v])
		}
		if e.ll[v] == "ptr" {
			e.emit("store %sptr null, ptr %s", e.debugAccess(v), e.slot[v])
			// (a Releasable collection is linear, never retained: its
			// storage is given back by its release, p6ReleaseColl)
			if e.countedTI(e.ti[v]) && !e.borrowed[v] && !(e.linear[v] && e.ti[v].Kind != check.TkClass) {
				e.counted[e.slot[v]] = true
				if e.debugOwnerSlot(v) && e.debugDropSlot == "" {
					e.debugDropSlot = e.reg()
					e.emit("%s = alloca ptr", e.debugDropSlot)
					e.emit("store ptr null, ptr %s", e.debugDropSlot)
					e.counted[e.debugDropSlot] = true
				}
			}
		}
	}
	for v := range e.f.Vars {
		it := e.iter[v]
		if it == nil {
			continue
		}
		it.cur = fmt.Sprintf("%%o.it%d", v)
		w := e.iterW(it)
		e.allocIter(v, it, w)
		if it.list {
			// the walk's length, data pointer and capacity word (hoistListWords)
			it.hi = it.cur + ".hi"
			e.emit("%s = alloca i64", it.hi)
			e.emit("%s.data = alloca ptr", it.cur)
			e.emit("%s.capw = alloca i64", it.cur)
		}
		if !it.list {
			it.hi = it.cur + ".hi"
			e.emit("%s = alloca %s", it.hi, w)
			e.emit("%s.more = alloca i1", it.cur)
		}
		if it.hasStep {
			e.emit("%s.k = alloca %s", it.cur, w)
			e.emit("%s.t = alloca %s", it.cur, w)
			e.emit("%s.step = alloca %s", it.cur, w)
		}
	}
	if e.coro {
		e.coroParams()
	}
	for _, p := range e.f.Params {
		v, pi := p.V, e.params[p.V]
		if (p.Loan && !e.byValueLoan(v)) || !e.used[v] {
			continue
		}
		if pi >= len(e.fd.Params) {
			e.captureParam(v, pi)
			continue
		}
		if e.vpDeferBox(p, v, pi) {
			continue
		}
		e.emit("store %s%s %s, ptr %s", e.debugAccess(v), e.ll[v], paramReg(e.fd.Params[pi].Name.Name), e.slot[v])
		if p.Own && !e.linear[v] {
			// owned on entry: the caller's reference, the slot's to drop or
			// move (W3: w3Facts.owns)
			e.owns[e.slot[v]] = true
		} else if e.ll[v] == "ptr" && e.countedTI(e.ti[v]) {
			e.borrow[e.slot[v]] = true
		}
	}
	e.nestedSlots()
	e.frameBlocks()
	e.pqBlocks()
	e.frameGroupBlocks()
	e.vpEntryBoxes()
	e.emit("br label %%%s", blockLabel(0))
	e.findPeeps()
	for bi, b := range e.f.Blocks {
		if !e.reach[bi] {
			continue
		}
		l.b.StartBlock(blockLabel(bi))
		if strings.HasPrefix(b.Name, "lr.") {
			e.emit("; %s", b.Name) // a versioned loop's blocks (oir/loops.go), for the IR fixtures
		}
		for ii, in := range b.Instrs {
			if e.skip[in] {
				continue
			}
			e.curBlock = b
			if l.p6() {
				e.p6Mark(p6Site{in: p6RangeSite(b, ii, in)})
			}
			if d := e.sinkOwn[in]; d != nil && l.p6() {
				bb, jj := b, ii
				e.p6Own(func() { e.instr(bb, jj, d) })
				e.instr(b, ii, in)
				e.p6OwnEnd()
			} else {
				e.instr(b, ii, in)
			}
			if d := e.sinkDrop[in]; d != nil {
				e.instr(b, ii, d) // a drop sunk past this instruction (inlineFieldInPlace)
			}
		}
		if l.p6() {
			e.p6Mark(p6Site{term: &b.Term, blk: bi})
		}
		if d := e.peeps[bi]; d != nil {
			e.emitPeep(b, d)
		} else {
			e.term(b)
		}
		if l.p6() && b.Term.Tag == oir.TRet {
			e.p6RetLanding(bi, &b.Term)
		}
	}
	if l.p6() {
		e.p6EmitLands()
	}
	for x, done := range e.rangeBinds {
		if !done {
			_ = x
			e.refuse("range-bind-check") // a checked binding no instruction computed
		}
	}
}

// rangeBindAt checks the range value the instruction in computes for an
// expression bound to a `Range(T)` slot from a wider element type
// (RangeBindChecks, the old path's emitRangeBindCheck after lowerExprV):
// a non-empty range whose bounds are not T values panics RangeOverflow
// (R-02-ARITH-4); the value keeps its representation (refused when T's
// differs).
func (e *oirEmitter) rangeBindAt(in *oir.Instr) {
	x, ok := in.Src.(parse.Expr)
	if !ok || e.rangeBinds == nil || len(in.T) != 1 {
		return
	}
	done, want := e.rangeBinds[x]
	if !want || done {
		return
	}
	dst := e.l.cr.RangeBindChecks[x]
	t := in.T[0]
	if !ir.IsRangeRep(e.ll[t]) {
		return // (a bound of the range, not the value: the value's instruction follows)
	}
	v := e.l.emitRangeBindCheck(e.load(t), x, dst)
	if v.ty != e.ll[t] {
		e.refuse("range-bind-rep-%s", v.ty)
	}
	e.rangeBinds[x] = true
}

func (e *oirEmitter) load(v int) value {
	if x, ok := e.escape[v]; ok {
		return x // a frame local's heap copy (frameEscapes)
	}
	if e.viewOp != nil && !e.rawArg[v] && e.ll[v] == "ptr" && e.isIterTI(e.ti[v]) {
		if x, ok := e.views[v]; ok {
			return x
		}
		op := e.viewOp
		e.viewOp = nil
		raw := e.load(v)
		x := e.iterView(v, raw)
		for _, a := range op.Args {
			if a.V == v && a.M == oir.Consume {
				// the operation takes a reference: the operand becomes
				// the view, with a reference of its own, the stream's
				// given back (a raise of the operation leaves the
				// operand to its landing, as it is now)
				e.dup(x, e.ti[v])
				e.drop(raw, e.ti[v])
				e.store(v, x)
				break
			}
		}
		e.viewOp = op
		e.views[v] = x
		return x
	}
	if e.slot[v] == "" {
		e.refuse("no-slot-%d", v)
	}
	r := e.reg()
	e.l.b.EmitLoad(ir.Load{Dst: r, Ty: e.ll[v], Addr: e.slot[v], Volatile: e.debugAccess(v) != "", From: ir.LoadSlot, Type: e.ti[v]})
	if e.ll[v] == "i128" && check.IsWideUnsigned(e.ti[v]) {
		e.l.markUnsigned(r) // read unsigned by the old path's cores (#722)
	}
	return value{reg: r, ty: e.ll[v]}
}

func (e *oirEmitter) store(v int, x value) {
	if e.inlDefOn && v == e.inlDefV {
		// the result of a call defining a by-value variable: in its block
		// already (a result-slot variant), or a heap cell copied into it
		fg := e.fgroup[v]
		e.inlStored = true
		x = e.inlDefValue(v, fg, x)
	}
	if fr := e.frame[v]; fr != nil {
		if !e.frameTemp[v] || x.ty != "ptr" {
			e.refuse("frame-store") // a frame local is written in its block only (frameInstr)
		}
		// a call's temporary the result-slot variant or the in-place update
		// did not carry: the value built on the heap is copied into the
		// block and given back (frameTemps)
		fr.copyFrom(e.l, x.reg)
		e.drop(x, fr.ti)
		return
	}
	if x.ty != e.ll[v] {
		e.refuse("store-type-%s-%s", x.ty, e.ll[v])
	}
	if v == e.listAt && x.ty == "ptr" && x.reg != "null" {
		x.reg = e.l.lazyListed(x.reg, e.listRes[v]) // (lazy.go)
	}
	e.emit("store %s%s %s, ptr %s", e.debugAccess(v), e.ll[v], x.reg, e.slot[v])
	if e.debugPointerOptionSlot(v) {
		e.setDebugOptionLive(v, true)
	}
}

func (e *oirEmitter) debugPointerOptionSlot(v int) bool {
	return e.debugOwnerSlot(v) && e.countedTI(e.ti[v]) && check.DebugPointerOption(e.ti[v])
}

func (e *oirEmitter) setDebugOptionLive(v int, live bool) {
	flag := e.reg()
	e.emit("%s = getelementptr "+pInb+" ptr, ptr %s, i64 1", flag, e.slot[v])
	e.emit("store volatile i1 %t, ptr %s", live, flag)
}

func (e *oirEmitter) debugAccess(v int) string {
	name := e.f.Vars[v].Name
	if i, ok := e.params[v]; ok && e.l.debugMode && e.f.Params[i].Loan && check.DebugRecordOwner(e.ti[v]) {
		return "volatile "
	}
	if e.debugOwnerSlot(v) || e.l.debugMode && debugEditSlot(e.ti[v]) && name != "" && !strings.HasPrefix(name, ".") {
		// The debugger can change the slot between source instructions.
		return "volatile "
	}
	return ""
}

func (e *oirEmitter) debugOwnerSlot(v int) bool {
	if !e.l.debugMode {
		return false
	}
	name := e.f.Vars[v].Name
	_, parameter := e.params[v]
	ti := e.ti[v]
	heapBounded := check.DebugHeapBoundedCollection(ti)
	return !parameter && name != "" && !strings.HasPrefix(name, ".") && e.ll[v] == "ptr" &&
		!e.borrowed[v] && !e.linear[v] && (heapBounded || check.DebugCollectionOwner(ti) || check.DebugQueueOwner(ti) || check.DebugRecordOwner(ti) ||
		check.DebugUnionOwner(ti) || check.DebugPointerOption(ti))
}

// Check a binding while its source still has its original width. Checking
// after fit could accept a coerced byte after it has already wrapped.
func (e *oirEmitter) checkDebugScalarBinding(v int, src value, dst *check.TypeInfo) {
	if dst != nil && dst.Kind == check.TkRef && dst.Elem != nil && (e.ti[v] == nil || e.ti[v].Kind != check.TkRef) {
		dst = dst.Elem // a value wrapped into an option is bound to its payload's type
	}
	if !e.l.debugMode && v >= 0 && v < len(e.f.Vars) && (e.boundAs(v, dst) || e.boundInside(v, dst)) {
		return // a variable's value was checked where it was bound
	}
	e.checkDebugScalarValue(src, e.ti[v], dst)
}

// bindStore gives the value src of operand v the representation `to` of a
// field or slot of type dst: an element of a List, Set or Map (a key
// among them), a field of a group, class or variant, a union member or
// Result payload, an optional result's payload, a frame block's slot, a
// channel or queue buffer. Every such store goes through it (N1, value
// representation design 11; TestBindStoreEverySite): a narrow slot keeps
// only the value's low bytes, so the value must be in dst's range when
// it is stored.
//
// A value of another type is checked at the store (emitNarrowCheck,
// R-02-ARITH-4); a value of dst's own type, an arithmetic temporary
// among them, is checked where the proof did not discharge the binding
// (sameTypeBinding, finding #2109). A named variable of dst's type was
// checked where it was bound.
func (e *oirEmitter) bindStore(v int, src value, dst *check.TypeInfo, to string) value {
	e.sameTypeBinding(v, src, dst)
	return e.bindFit(src, e.ti[v], dst, to)
}

// bindStoreValue is bindStore for a value src of type from that no
// operand names (a `&` operand already loaded): a value of dst's own type
// is checked where the proof did not discharge the binding.
func (e *oirEmitter) bindStoreValue(src value, from, dst *check.TypeInfo, to string) value {
	d := dst
	if d != nil && d.Kind == check.TkRef && from != nil && from.Kind != check.TkRef {
		d = d.Elem
	}
	if from == d {
		e.checkDebugScalarValue(src, from, d)
	}
	return e.bindFit(src, from, dst, to)
}

// bindFit is the fit of a store, a value of another type than dst checked
// at the store (R-02-ARITH-4). Only bindStore and bindStoreValue call it.
func (e *oirEmitter) bindFit(src value, from, dst *check.TypeInfo, to string) value {
	x := e.fit(src, from, dst, to)
	if x.ty == "i64" && from != dst {
		e.l.emitNarrowCheck(dst, x)
	}
	return x
}

// sameTypeBinding checks the binding of operand v's value src to a slot
// of type dst (or an option of it) where v has dst's own type: a site
// checks a value of another type itself (emitNarrowCheck), and an
// arithmetic temporary of the slot's type was never checked. The proof
// covers it in a proven unit (finding #2109). bindStore calls it for every
// field and slot store; ICopy for a local option binding.
func (e *oirEmitter) sameTypeBinding(v int, src value, dst *check.TypeInfo) {
	d := dst
	if d != nil && d.Kind == check.TkRef && e.ti[v] != nil && e.ti[v].Kind != check.TkRef {
		d = d.Elem
	}
	if e.ti[v] == d {
		e.checkDebugScalarBinding(v, src, d)
	}
}

// bindChecks: a binding the proof did not discharge is checked at run
// time (R-00-VERIFY-2, finding #2109): in --debug-mode, and in every unit
// the proof did not cover. The runtime is the trusted base in every mode:
// the runtime unit, and a compiler-private runtime unit's code lowered into
// the consumer (RuntimeCollections' typed kernels, CheckResult.RuntimeUnit),
// whose `witness: T` is a dummy word that types the instance and need not
// lie in T. Its frees are reached from drops, which raise nothing
// (R-00-RC-3): a check there made every held walk of a List of a range
// type raise in --debug-mode (finding #2283).
func (e *oirEmitter) bindChecks() bool {
	if e.l.runtime || (e.l.cr != nil && e.l.cr.RuntimeUnit) {
		return false
	}
	return e.l.debugMode || !e.l.proven
}

// boundInside: v is a named variable whose type's bounds lie inside dst's,
// so its value (checked where it was bound) is a dst value.
func (e *oirEmitter) boundInside(v int, dst *check.TypeInfo) bool {
	if e.f.Vars[v].Name == "" && !e.retMade[v] {
		return false
	}
	slo, shi, ok1 := boundsI128(e.ti[v])
	dlo, dhi, ok2 := boundsI128(dst)
	return ok1 && ok2 && dlo.Cmp(slo) <= 0 && shi.Cmp(dhi) <= 0 && !check.IsWord(e.ti[v]) == !check.IsWord(dst)
}

func (e *oirEmitter) checkDebugScalarValue(src value, from, dst *check.TypeInfo) {
	if !e.bindChecks() || !debugEditScalar(dst) || !isIntType(src.ty) {
		return
	}
	lo, hi, ok := boundsI128(dst)
	if !ok {
		return
	}
	unsigned := check.IsWord(from) || check.IsWideUnsigned(from)
	if from != nil && from.Kind == check.TkRef && check.IsWideUnsigned(from.Elem) {
		unsigned = true
	}
	if low, _, ok := boundsOf(from); ok && intWidth(src.ty) < 64 && low >= 0 {
		unsigned = true
	}
	wide := e.l.liftI128(src, unsigned)
	if unsigned && src.ty == "i128" {
		e.l.markUnsigned(wide)
	}
	e.l.emitI128BoundCheck(wide, lo, hi, "RangeOverflow")
}

// dup and drop are the Store's count primitives for the value x of type
// ti, through the per-type walks both paths use (walkHeld).
func (e *oirEmitter) dup(x value, ti *check.TypeInfo) {
	if e.isIterTI(ti) && x.ty == "ptr" {
		e.l.lazyHelpers()
		e.emit("call void @brava_held_retain.iterable(ptr %s)", x.reg)
		return
	}
	if e.countedTI(ti) {
		e.l.walkHeld("retain", x, ti)
	}
}

func (e *oirEmitter) drop(x value, ti *check.TypeInfo) {
	if e.isIterTI(ti) && x.ty == "ptr" {
		// a List or a lazy stream: released by its header (lazy.go)
		e.l.lazyHelpers()
		e.emit("call void @brava_held_release.iterable(ptr %s)", x.reg)
		return
	}
	if e.countedTI(ti) {
		e.l.walkHeld("release", x, ti)
	}
}

// dropReplaced ends the old value cur of xs after a copying operation
// moved its elements into the result: a counted collection gives its
// reference back; a Releasable (linear) collection is not counted, its
// elements were moved (their release is the owner's), so only its own
// storage is freed (finding #1135).
func (e *oirEmitter) dropReplaced(cur value, ti *check.TypeInfo, xs int) {
	if e.linear[xs] && (ti.Kind == check.TkSequence || ti.Kind == check.TkCollection) && e.releasableElem(ti) != nil {
		e.l.emitRTCall("void @brava_rt_seq_free(ptr %s)", cur.reg)
		return
	}
	e.drop(cur, ti)
}

func (e *oirEmitter) instr(b *oir.Block, ii int, in *oir.Instr) {
	if in.NoCheck {
		e.l.elide++
		defer func() { e.l.elide-- }()
	}
	for _, a := range in.Args {
		if _, ok := e.typeRng[a.V]; ok && in.Op != oir.IDrop && (in.Class != oir.CIter || in.What != "iterator") && !e.isRangeVal(e.ti[a.V]) {
			e.refuse("attr-range-use") // `T'range` read as a value it is not built as (oir_range.go): a loop iterates it
		}
		if e.witness[a.V] != nil && !e.witnessUse(in) && !e.glyphUse(in) && !e.roundToUse(in, a.V) && !e.typeParamArg(in, a.V) && !e.discreteCountUse(in) && !e.layoutUse(in) {
			e.refuse("type-witness") // a type named as an operand: only the operations that read it take it
		}
	}
	if in.Op == oir.IDrop && len(in.Args) == 1 && e.fgroup[in.Args[0].V] != nil {
		if fg := e.fgroup[in.Args[0].V]; fg.inl != nil {
			e.l.dropRefClear(fg.inl, fg.value) // a by-value variable's drop: its reference, if it holds one
		}
		return // a frame group's block is never freed
	}
	if isMoveLike(in) {
		if fg := e.fgroup[in.Args[0].V]; fg != nil && fg.inl != nil {
			e.inlMove(in, fg) // a by-value variable's move or copy (oir_inline_value.go)
			return
		}
	}
	if in.Op == oir.ICopy && len(in.Args) == 1 && e.fgroup[in.Args[0].V] != nil {
		e.store(in.T[0], e.load(in.Args[0].V)) // a frame group's copy shares its block (no count)
		return
	}
	if e.pqInstr(b, ii, in) {
		return
	}
	if e.frameInstr(b, ii, in) {
		return
	}
	defer e.frameEscapes(in)()
	defer e.inlEscapes(in)()
	defer e.callGuards(in)()
	if e.l.p6() && in.Op != oir.IOp && in.Op != oir.IConst && len(in.Args) == 1 && e.panicRec[in.Args[0].V] {
		if buf := e.p6Recovered[in.Args[0].V]; in.Op == oir.IDrop && buf != "" {
			// the record of a panic a `try` handler took dies: the panic
			// is recovered and the payload's reference its state held is
			// released (#1066; a re-raise moves the record on instead)
			e.l.emitRTCall("void @brava_rt_panic_release_state(ptr %s)", buf)
		}
		return // a panic record has no value of its own: the state is the task's
	}
	switch in.Op {
	case oir.IConst:
		e.konst(in)
	case oir.ICopy:
		t, a := in.T[0], in.Args[0].V
		if e.linear[a] || e.linear[t] {
			e.refuse("copy-linear")
		}
		if e.iterToList(t, a, false) {
			return
		}
		e.iterableFrom(t, a)
		src := e.load(a)
		// A narrowing copy can discard bits before narrow sees the value.
		// Check the full value on the binding's range-check edge.
		if e.l.debugMode && e.f.Vars[t].Name != "" && isIntType(src.ty) && isIntType(e.ll[t]) &&
			intWidth(src.ty) > intWidth(e.ll[t]) && !e.boundAs(a, e.ti[t]) {
			if _, loopVariable := in.Src.(*parse.ForStmt); !loopVariable {
				e.checkDebugScalarBinding(a, src, e.ti[t])
			}
		}
		e.fitProven = e.f.Vars[t].Name != "" && e.l.provenWithinType(bindValueExpr(in.Src), e.ti[t])
		if dst := e.ti[t]; e.f.Vars[t].Name != "" && !e.fitProven && dst != nil && dst.Kind == check.TkRef {
			e.sameTypeBinding(a, src, dst) // a value wrapped into an option (#2109)
		}
		x := e.fit(src, e.ti[a], e.ti[t], e.ll[t])
		e.fitProven = false
		if dst := e.ti[t]; e.f.Vars[t].Name != "" && check.IsApproximate(dst) && dst.HardwareName == "" && (x.ty == "double" || x.ty == "float") {
			// An anonymous Real call result takes the destination's
			// precision and must fit its declared range.
			if call, ok := bindValueExpr(in.Src).(*parse.CallExpr); ok && x.ty == "double" {
				if from := e.exprTI(call); from != nil && from.Kind == check.TkReal && !check.IsApproximate(from) {
					x = e.l.singleResult(x, dst)
					e.l.emitFloatBoundCheckNamed(x.reg, dst, "RangeOverflow")
				}
			}
			x.reg = e.l.normalizeRealZero(x.reg, x.ty)
		}
		if e.ll[t] == "ptr" {
			e.dupCopy(t, x)
		} else {
			e.narrow(t, a, x, in.Src)
		}
		e.store(t, x)
	case oir.IMove:
		t, a := in.T[0], in.Args[0].V
		if e.iterToList(t, a, true) {
			if a != t && e.debugOwnerSlot(a) && e.counted[e.slot[a]] {
				e.emit("store volatile ptr null, ptr %s", e.slot[a])
				if e.debugPointerOptionSlot(a) {
					e.setDebugOptionLive(a, false)
				}
			}
			return
		}
		e.iterableFrom(t, a)
		x := e.fit(e.load(a), e.ti[a], e.ti[t], e.ll[t])
		e.store(t, x)
		if a != t && e.debugOwnerSlot(a) && e.counted[e.slot[a]] {
			e.emit("store volatile ptr null, ptr %s", e.slot[a])
			if e.debugPointerOptionSlot(a) {
				e.setDebugOptionLive(a, false)
			}
		}
	case oir.IDrop:
		a := in.Args[0].V
		if vs, ok := e.viewSlots[a]; ok {
			// the ordered view a borrowed Map iterator walked: a copy
			// given back (finding #2091)
			m, v := e.reg(), e.reg()
			e.l.b.EmitLoad(ir.Load{Dst: m, Ty: "ptr", Addr: vs[0]})
			e.l.b.EmitLoad(ir.Load{Dst: v, Ty: "ptr", Addr: vs[1]})
			e.l.emitCollOrderedDone(m, v)
			e.emit("store ptr %s, ptr %s", m, vs[1])
		}
		if o, ok := e.iterHold[a]; ok {
			// the object whose inline field the iterator walks: its hold
			// given back (inlineFieldInPlace)
			h := e.reg()
			e.l.b.EmitLoad(ir.Load{Dst: h, Ty: "ptr", Addr: e.holdSlot[a]})
			e.drop(value{reg: h, ty: "ptr"}, e.ti[o])
			e.emit("store ptr null, ptr %s", e.holdSlot[a])
		}
		if e.borrowed[a] {
			return // a borrow: its holder keeps the reference (borrows), a Releasable's too
		}
		if e.fieldLit[a] != nil {
			// a literal the construction writes straight into an inline
			// field's block (inlineFieldLits) is built by nothing before
			// that construction: the landing of an earlier argument's
			// panic edge has no reference of it to give back (#1470)
			return
		}
		if e.linear[a] && e.l.p6() {
			// a Releasable's drop is its release (R-00-RC-9): a `with`
			// binding left by a panic edge, a return or an exit
			if b.Name == "landing" {
				e.p6ReleaseUnwinding(a)
				return
			}
			e.p6ReleaseVar(a)
			return
		}
		if e.linear[a] {
			e.refuse("drop-linear") // a release: `with` and the walks own it
		}
		if e.isRange(a) && e.ti[a] == nil {
			return // a range (`lo..hi`, `xs'range`, `T'range`) has no run-time value
		}
		if it := e.iter[a]; it != nil && e.ti[a] == nil && !it.list && !it.cls {
			return // a range's iterator: its position slots, nothing counted
		}
		x := e.load(a)
		if e.debugOwnerSlot(a) && e.counted[e.slot[a]] {
			// Move the owner out of the debugger-visible slot before
			// releasing it. Its address must never outlive the List.
			e.emit("store ptr %s, ptr %s", x.reg, e.debugDropSlot)
			e.emit("store volatile ptr null, ptr %s", e.slot[a])
			if e.debugPointerOptionSlot(a) {
				e.setDebugOptionLive(a, false)
			}
			p := e.reg()
			e.l.b.EmitLoad(ir.Load{Dst: p, Ty: "ptr", Addr: e.debugDropSlot})
			x = value{reg: p, ty: "ptr"}
		}
		if e.token[a] {
			e.dropToken(a, x) // (rule T, take.go)
			return
		}
		e.drop(x, e.ti[a])
		if e.loanSlot(a) {
			// a loan dropped on the way to the panic exit (rule L): given
			// back null, which the caller's drop skips
			e.emit("store ptr null, ptr %s", e.slot[a])
		}
	case oir.IOp:
		switch in.Class {
		case oir.CNew, oir.CUpdate, oir.CIter:
			// (an Iterable stored, updated or iterated as it is)
		default:
			if !(in.Class == oir.CPrim && in.What == "ret-make") {
				e.viewOp, e.views, e.rawArg = in, map[int]value{}, map[int]bool{}
			}
		}
		e.listAt = -1
		if len(in.T) == 1 && e.listRes[in.T[0]] != nil {
			e.listAt = in.T[0]
		}
		e.op(b, ii, in)
		e.listAt = -1
		views := e.views
		e.viewOp, e.views, e.rawArg = nil, nil, nil
		e.endViews(in, views)
		e.rangeBindAt(in)
		for i, a := range in.Args {
			if a.M == oir.Loan && e.frame[a.V] != nil {
				e.frameLoanBack(a.V) // a frame local lent to the call (frameLoanCall)
			}
			if i == 0 && in.Class == oir.CUpdate && (in.What == "store-element" || in.What == "make-unique") {
				// The store (and a loop's make-unique) handles its owner slot itself. It may have
				// folded a move back into that same slot.
				continue
			}
			e.nullConsumedSlot(in, a)
		}
	default:
		e.refuse("opcode-%s", in.Op)
	}
}

// nullConsumedSlot nulls the slot an operation consumed from. A `mutable`
// parameter's reference given to an operation (rule L, oir termUses) leaves
// the caller's slot null, so that the panic exit gives the loan back
// droppable; a call that takes it nulls it itself (finding #3012: a
// construct consuming it left the pointer). A debug build also nulls the
// slot of a consumed owner the debugger may still show.
func (e *oirEmitter) nullConsumedSlot(in *oir.Instr, a oir.Arg) {
	if a.M != oir.Consume || a.V < 0 || slices.Contains(in.T, a.V) {
		return
	}
	if !in.Takes && e.loanSlot(a.V) {
		e.emit("store ptr null, ptr %s", e.slot[a.V])
	}
	if e.l.debugMode && e.debugOwnerSlot(a.V) && e.counted[e.slot[a.V]] {
		// A consuming operation can take the slot's last reference
		// without an explicit move or drop. Its source name may still
		// be visible to the debugger after that operation.
		e.emit("store volatile ptr null, ptr %s", e.slot[a.V])
		if e.debugPointerOptionSlot(a.V) {
			e.setDebugOptionLive(a.V, false)
		}
	}
}

// narrow is the range check of a binding (R-02-ARITH-4): a value bound to
// a named variable of a bounded type from a value of another type is
// checked at the store, as the old path checks it.
func (e *oirEmitter) narrow(t, a int, x value, src parse.Node) {
	if e.f.Vars[t].Name == "" || e.boundAs(a, e.ti[t]) {
		return
	}
	if sc := e.modOut[a]; sc != nil && check.ModularHolds(e.ti[t], sc) {
		return // a residue of the circle, bound to a type of every residue (R-02-MOD-3)
	}
	if e.l.provenWithinType(bindValueExpr(src), e.ti[t]) {
		return // proven inside the variable's type (provenInterval)
	}
	if _, isFor := src.(*parse.ForStmt); isFor {
		return
	}
	if from := e.ti[a]; from != nil && check.IsWord(from) && x.ty == "i64" && !check.IsWord(e.ti[t]) && e.ll[t] == "i64" {
		// an unsigned word bound to a signed target is judged by its own
		// reading (finding #1123: a Word64 past 2**63 destructured into a
		// signed 64-bit target read negative), as the old path's
		// bindResultCell judges it
		e.l.bindResultCell(from, e.ti[t], x, e.ll[t])
		return
	}
	if x.ty == "i128" && e.readsWideUnsigned(a) {
		// an unsigned 128-bit value bound to another type: checked by its
		// own reading at 136 bits (#722)
		lo, hi, ok := boundsI128(e.ti[t])
		if !ok {
			e.refuse("wide-unsigned-narrow-%s", typeName(e.ti[t]))
		}
		if slo, shi, ok := boundsI128(e.ti[a]); ok && lo.Cmp(slo) <= 0 && hi.Cmp(shi) >= 0 {
			return // the source's bounds lie inside the target's
		}
		if e.ll[t] != "i128" {
			e.refuse("wide-unsigned-narrow-%s", e.ll[t]) // (fit's narrowing to the slot's width is not carried here)
		}
		e.l.emitI136BoundCheck(x.reg, true, lo, hi, "RangeOverflow")
		return
	}
	if isIntType(x.ty) {
		e.l.emitNarrowCheck(e.ti[t], x)
	}
}

// setStaticAgg records that the variable t holds the constant aggregate
// of the static value sv (a range value or an optional scalar).
func (e *oirEmitter) setStaticAgg(t int, sv *check.StaticValue) {
	if e.staticAgg == nil {
		e.staticAgg = map[int]*check.StaticValue{}
	}
	e.staticAgg[t] = sv
}

func (e *oirEmitter) konst(in *oir.Instr) {
	t := in.T[0]
	if sv := e.staticAgg[t]; sv != nil {
		v := e.l.staticAggregateValue(sv)
		if v.ty != e.ll[t] {
			e.refuse("static-aggregate-%s-%s", v.ty, e.ll[t])
		}
		e.store(t, v)
		return
	}
	if b := e.bigAt[t]; b != nil {
		if e.ll[t] != "i128" {
			e.refuse("big-const-%s", e.ll[t])
		}
		v := new(big.Int).Set(b)
		if v.BitLen() == 128 { // read unsigned: the signed two's-complement text
			v.Sub(v, new(big.Int).Lsh(big.NewInt(1), 128))
		}
		e.store(t, value{reg: v.String(), ty: "i128"})
		return
	}
	if in.HasWord {
		if !isIntType(e.ll[t]) {
			e.refuse("folded-const-%s", e.ll[t])
		}
		e.store(t, value{reg: fmt.Sprint(in.Word), ty: e.ll[t]})
		return
	}
	if src, ok := in.Src.(parse.Expr); ok {
		if f, fold := e.l.cr.SingleFolds[src]; fold {
			e.store(t, value{reg: staticDouble(f), ty: "double"})
			return
		}
		if scaled, fold := e.l.cr.DeltaFold[src]; fold {
			// a static named-number value bound to a delta type: its
			// scaled i128, as lowerExprValue (finding #418)
			if e.ll[t] != "i128" || e.ti[t] == nil || e.ti[t].Kind != check.TkDecimal {
				e.refuse("delta-fold-%s", e.ll[t])
			}
			e.store(t, value{reg: scaled, ty: "i128"})
			return
		}
	}
	switch x := in.Src.(type) {
	case *parse.UnaryExpr:
		// a negated literal past the signed word (the builder's
		// negatedWideLiteral): its exact value in the target's
		// representation
		lit, ok := x.X.(*parse.IntLiteral)
		v, ok2 := new(big.Int), false
		if ok {
			_, ok2 = v.SetString(strings.ReplaceAll(lit.Text, "_", ""), 0)
		}
		if !ok2 || x.Op != scan.MINUS {
			e.refuse("const-unary")
		}
		v.Neg(v)
		if e.ti[t] != nil && e.ti[t].Kind == check.TkDecimal {
			v.Mul(v, new(big.Int).Exp(big.NewInt(10), big.NewInt(int64(e.ti[t].DecScale)), nil))
		}
		switch e.ll[t] {
		case "i128":
			if v.BitLen() > 128 || (v.BitLen() == 128 && v.Cmp(new(big.Int).Neg(new(big.Int).Lsh(big.NewInt(1), 127))) != 0) {
				e.refuse("int-literal-range")
			}
		case "i64":
			if !v.IsInt64() || (e.ti[t] != nil && e.ti[t].Kind == check.TkDecimal) {
				e.refuse("int-literal-range")
			}
		default:
			e.refuse("int-literal-%s", e.ll[t])
		}
		e.store(t, value{reg: v.String(), ty: e.ll[t]})
		return
	case *parse.IntLiteral:
		if x.UnitConv {
			e.refuse("unit-conversion-factor") // read through check.ExactConversionOf (R-02-UNIT-10)
		}
		if x.UnitOne && (e.ll[t] == "double" || e.ll[t] == "float") {
			// the quantity one of a unit operand, in a digits context
			// (R-02-UNIT-5): the one of that type
			e.store(t, realImmediate("1.0", e.ll[t] == "float"))
			return
		}
		if e.ll[t] == "double" && e.deltaLit[x] != nil {
			// a whole-number literal beside a digits point (a modular
			// amount's comparison, `nearest(p, to = q) > 0`): the same
			// number as a real, where it is exact
			if v, ok := new(big.Int).SetString(strings.ReplaceAll(x.Text, "_", ""), 0); ok && v.BitLen() <= 53 {
				e.store(t, realImmediate(v.String()+".0", false))
				return
			}
			e.refuse("int-literal-double")
		}
		if e.ti[t].Kind == check.TkDecimal {
			sc, ok := scaleIntLiteralToI128(x.Text, e.ti[t].DecScale)
			if !ok {
				e.refuse("delta-literal")
			}
			e.store(t, value{reg: sc, ty: "i128"})
			return
		}
		if !intLiteralFitsWord(x.Text) {
			v, ok := new(big.Int).SetString(strings.ReplaceAll(x.Text, "_", ""), 0)
			if ok && e.ll[t] == "i128" && v.BitLen() == 128 && check.IsWideUnsigned(e.ti[t]) {
				// a literal of an unsigned 128-bit type past the signed
				// word: its bits (#722; the slot reads unsigned)
				v.Sub(v, twoP128)
			}
			if !ok || e.ll[t] != "i128" || v.Cmp(maxI128) > 0 || v.Cmp(new(big.Int).Neg(new(big.Int).Add(maxI128, big.NewInt(1)))) < 0 {
				e.refuse("int-literal-range")
			}
			e.store(t, value{reg: v.String(), ty: "i128"})
			return
		}
		if !isIntType(e.ll[t]) {
			e.refuse("int-literal-%s", e.ll[t])
		}
		e.store(t, value{reg: normaliseIntLiteral(x.Text), ty: e.ll[t]})
	case *parse.RealLiteral:
		if e.ti[t].Kind == check.TkDecimal {
			sc, ok := scaleRealLiteralToI128(x.Text, e.ti[t].DecScale)
			if !ok {
				e.refuse("delta-literal")
			}
			e.store(t, value{reg: sc, ty: "i128"})
			return
		}
		e.store(t, realImmediate(x.Text, e.l.cr.IsSingleRealLiteral(x)))
	case *parse.BoolLit:
		if x.Val {
			e.store(t, vTrue)
		} else {
			e.store(t, vFalse)
		}
	case *parse.NoneLit:
		e.storeNone(t)
	case *parse.StringLiteral:
		if x.IsFmt {
			e.refuse("const-fmt")
		}
		if e.ti[t].Kind == check.TkChar {
			e.store(t, value{reg: fmt.Sprint(check.GlyphLiteralCode(x)), ty: "i64"})
			return
		}
		if e.ti[t].Kind == check.TkEnum {
			e.store(t, value{reg: fmt.Sprint(glyphMemberOrdinal(e.ti[t], x)), ty: e.ll[t]})
			return
		}
		e.store(t, e.l.lowerString(x))
	case *parse.MemberExpr:
		if e.witness[t] != nil {
			e.store(t, value{reg: "0", ty: "i64"}) // a type witness: its slot holds nothing read
			return
		}
		if e.platformRead(t, x) {
			return
		}
		if fs := oir.QualifiedFunction(e.l.cr, x); fs != nil {
			// `Pkg.f` in value position: its closure record
			v, ok := e.l.functionValueV(fs)
			if !ok || e.ll[t] != "ptr" {
				e.refuse("function-value")
			}
			e.store(t, v)
			return
		}
		if code, ok := e.codePointMember(x); ok {
			e.store(t, value{reg: fmt.Sprint(code), ty: "i64"}) // `CodePoint.Tab`: its code point
			return
		}
		e.store(t, value{reg: fmt.Sprint(enumOrdinal(e.ti[t], x.Member.Name)), ty: e.ll[t]})
	case *parse.IdentExpr:
		sym := e.l.cr.Refs[x]
		if e.witness[t] != nil {
			e.store(t, value{reg: "0", ty: "i64"}) // a type witness: its slot holds nothing read
			return
		}
		if fd := e.nestedFn(sym); fd != nil {
			e.nestedClosure(in, fd)
			return
		}
		if sym != nil && sym.Kind == check.SymFunction {
			// a function in value position: its closure record
			v, ok := e.l.functionValueV(sym)
			if !ok || e.ll[t] != "ptr" {
				e.refuse("function-value")
			}
			e.store(t, v)
			return
		}
		switch sym.Name {
		case "TRUE":
			e.store(t, vTrue)
			return
		case "FALSE":
			e.store(t, vFalse)
			return
		}
		if isNoneSym(sym) {
			e.storeNone(t)
			return
		}
		if e.ti[t].Kind == check.TkEnum {
			e.store(t, value{reg: fmt.Sprint(enumOrdinal(e.ti[t], sym.Name)), ty: e.ll[t]})
			return
		}
		if check.IsCodePointMember(sym) {
			if code, ok := check.CodePointMemberCode(sym.Name); ok {
				e.store(t, value{reg: fmt.Sprint(code), ty: "i64"}) // `Tab`: its code point
				return
			}
		}
		e.refuse("const-ident-%s", sym.Name) // (oir.constantRead reads every package constant)
	default:
		e.refuse("const-%s", nodeName(in.Src))
	}
}

func (e *oirEmitter) term(b *oir.Block) {
	t := &b.Term
	switch t.Tag {
	case oir.TGoto:
		e.emit("br label %%%s", blockLabel(t.To[0]))
	case oir.TCbr:
		c, _ := e.plain(t.X)
		if c.ty != "i1" {
			e.refuse("cbr-%s", c.ty)
		}
		e.emit("br i1 %s, label %%%s, label %%%s", c.reg, blockLabel(t.To[0]), blockLabel(t.To[1]))
	case oir.TRet:
		if e.isMain {
			// the process entry: the exit status is 0, or the ExitCode
			// main returns (R-14-MAIN-3, a 0..255 integer)
			code := "0"
			if len(t.Xs) == 1 && e.retMade[t.Xs[0]] {
				v, _ := e.plain(t.Xs[0])
				code = coerce(e.l.b, v, "i64") // checked where it was made
			} else if len(t.Xs) == 1 {
				v, vt := e.plain(t.Xs[0])
				if !isIntType(v.ty) || v.ty == "i128" || vt == nil {
					e.refuse("main-result-%s", v.ty)
				}
				code = coerce(e.l.b, v, "i64")
				if e.retTI != nil && !e.boundAs(t.Xs[0], e.retTI) {
					// the result is a binding (R-02-ARITH-4)
					e.l.emitNarrowCheck(e.retTI, value{reg: code, ty: "i64"})
				}
			} else if len(t.Xs) > 1 {
				e.refuse("main-results")
			}
			e.l.emitProgramEnd()
			e.l.emitRTCall("void @ExitProcess(i64 %s)", code)
			e.emit(pUnreachNoRet)
			return
		}
		switch len(t.Xs) {
		case 0:
			if len(e.fd.Returns) > 0 && !e.coro {
				e.refuse("ret-arity")
			}
			e.emit("ret void")
		case 1:
			if iterableElemType(e.l.cr, e.retTI) != nil && !e.l.isIteratorCell(e.retTI) && (e.ti[t.Xs[0]] == nil || (e.ti[t.Xs[0]].Kind != check.TkSequence && e.ti[t.Xs[0]].Kind != check.TkSet)) {
				// an Iterable(T) result is the List it accumulates: a
				// String, a range, a Set or an Iterable class's object is
				// materialised at the return by the old path (#1010)
				e.refuse("iterable-ret-%s", typeName(e.ti[t.Xs[0]]))
			}
			if sret := e.l.curSret; sret != "" {
				if info, ok := e.l.vretInfo(e.retTI); ok {
					e.retByValue(t.Xs[0], sret, info)
					return
				}
				// a result-slot variant (lowerSretReturn): the result
				// copied into the caller's block, which is returned; the
				// value the function owned is dropped
				c := inlineWords(e.retTI)
				if e.sretMade[t.Xs[0]] {
					// the update was made in the caller's block (frameFromUpdate)
					e.emit("ret ptr %s", sret)
					return
				}
				if fr := e.frame[t.Xs[0]]; fr != nil {
					e.l.inlineCopyFromTag(sret, fr.block, c, true, inlineTagOf(e.retTI))
				} else {
					x := e.load(t.Xs[0])
					if x.ty != "ptr" || c <= 0 {
						e.refuse("sret-result")
					}
					// (a result made in its body, #1067, has the
					// block's own type: its count fits)
					e.l.inlineCopyFromTag(sret, x.reg, c, !e.retMade[t.Xs[0]], inlineTagOf(e.retTI))
					e.drop(x, e.ti[t.Xs[0]])
				}
				e.emit("ret ptr %s", sret)
				return
			}
			if fg := e.fgroup[t.Xs[0]]; fg != nil && fg.inl != nil {
				// a result leaves the frame: a heap copy of the block
				e.escape = map[int]value{t.Xs[0]: {reg: e.boxVar(t.Xs[0], fg, false), ty: "ptr"}}
			}
			x := e.load(t.Xs[0])
			delete(e.escape, t.Xs[0])
			if e.retMade[t.Xs[0]] {
				// made, checked and off the frame in its body (#1067)
				e.emit("ret %s %s", x.ty, x.reg)
				return
			}
			if fr := e.frame[t.Xs[0]]; fr != nil {
				x = fr.clone(e.l) // a result leaves the frame: a heap copy
			}
			want := ir.LLVMType(e.retTI)
			if rt, xt := e.retTI, e.ti[t.Xs[0]]; rt != nil && rt.Kind == check.TkRef && xt != nil && xt.Kind != check.TkRef {
				x = e.bindStore(t.Xs[0], x, rt, want) // an optional result holds its payload
			} else {
				x = e.fit(x, e.ti[t.Xs[0]], e.retTI, want)
			}
			if (x.ty == "i64" || (x.ty == "i128" && e.retTI.Kind == check.TkDecimal)) && !e.boundAs(t.Xs[0], e.retTI) &&
				!e.l.provenWithinType(returnValueExpr(t.Src, 0, 1), e.retTI) {
				e.l.emitNarrowCheck(e.retTI, x)
			}
			e.emit("ret %s %s", x.ty, x.reg)
		default:
			e.retSeveral(t.Xs)
		}
	case oir.TPanic:
		if e.l.p6() && !e.syntheticRaise(b) {
			// the raise happened at its record (a panic statement's) or
			// at the call whose edge led here: the frame's panic exit
			e.p6ExitUsed = true
			e.emit("br label %%p6.exit")
			return
		}
		if in := e.panicStmt[t.X]; in != nil {
			e.raiseStmt(in)
			return
		}
		// the builder's well-formed exit of a path the checker proves
		// never runs (a function with a result falling off its end)
		if !e.syntheticRaise(b) {
			e.refuse("raise")
		}
		e.l.emitPanicStub("AssertError: control reached the end of " + e.fd.Name.Name + ", which the checker proved unreachable")
	case oir.TSwitch:
		e.switchTerm(t)
	default:
		e.refuse("term-%d", t.Tag)
	}
}

func (e *oirEmitter) syntheticRaise(b *oir.Block) bool {
	for _, in := range b.Instrs {
		if in.Op == oir.IOp && in.Class == oir.CRecv && in.What == "panic-record" && in.T[0] == b.Term.X {
			return in.Src == parse.Node(e.fd)
		}
	}
	return false
}

// intLiteralFitsWord reports an integer literal whose value is a signed
// 64-bit integer (a word's bit pattern past it is not in the slice).
func intLiteralFitsWord(text string) bool {
	clean := strings.ReplaceAll(text, "_", "")
	base := 10
	for _, p := range []struct {
		pre  string
		base int
	}{{"0x", 16}, {"0X", 16}, {"0b", 2}, {"0B", 2}, {"0o", 8}, {"0O", 8}} {
		if strings.HasPrefix(clean, p.pre) {
			clean, base = clean[2:], p.base
			break
		}
	}
	_, err := strconv.ParseInt(clean, base, 64)
	return err == nil
}

// boundAs reports a variable whose value is already bound to type ti, so
// in its range: a named variable or a parameter of that type. A temporary
// is an intermediate (R-02-ARITH-5), whatever the checker typed it: the
// binding checks it.
func (e *oirEmitter) boundAs(v int, ti *check.TypeInfo) bool {
	return (e.f.Vars[v].Name != "" || e.retMade[v]) && e.ti[v] == ti
}

// resultTI is the type of the function's result i.
func (e *oirEmitter) resultTI(i int) *check.TypeInfo {
	if len(e.fd.Returns) <= 1 {
		return e.retTI
	}
	sym := e.l.cr.Symbols[e.fd]
	if sym == nil || sym.Type == nil || i >= len(sym.Type.Returns) {
		e.refuse("ret-make-untyped")
		return nil
	}
	return sym.Type.Returns[i]
}

// retMadeAll: every result of t was made by a `prim:ret-make`.
func (e *oirEmitter) retMadeAll(xs []int) bool {
	for _, x := range xs {
		if !e.retMade[x] {
			return false
		}
	}
	return len(xs) > 0
}

// raiseStmt is `panic s` of a String payload: the site, then the
// runtime's raise of a user String (typed "String", R-15-TRY-4), whose
// status the frame's panic edge reads (D-RC-14).
func (e *oirEmitter) raiseStmt(in *oir.Instr) {
	st := in.Src.(*parse.PanicStmt)
	if call := in.Inline; call != nil {
		savedFn, savedFile := e.l.curFd, e.l.curFile
		e.l.curFd = call.Decl
		if e.l.debug != nil {
			if origin, ok := e.l.debug.decls[call.Decl]; ok {
				e.l.curFile = origin.file
			}
		} else if sym := e.l.cr.Symbols[call.Decl]; sym != nil && sym.File != nil {
			e.l.curFile = sym.File.Name
		}
		defer func() { e.l.curFd, e.l.curFile = savedFn, savedFile }()
	}
	if kind, cat := cataloguePanicKind(st.Value); cat {
		// `panic Panic.<Kind>(...)`: the catalogue panic by name, as the
		// compiler's own checks raise it (lowerPanicStmt's emitPanicMsg)
		if len(in.Args) != 0 {
			e.refuse("panic-catalogue-args")
		}
		e.l.emitRaise("void @brava_rt_panic(ptr %s, i64 0)", e.l.staticString(kind).reg)
		e.emit("store i64 0, ptr %s, "+pAl8+"", p6Word) // cleared while the frame drops (oir_p6.go)
		return
	}
	if len(in.Args) == 0 {
		e.refuse("panic-args")
	}
	v := in.Args[0].V
	if pt := e.ti[v]; pt != nil && !check.IsCodePointList(pt) && len(in.Args) == 1 {
		// a typed payload (a group, a class, a union, a scalar): the
		// runtime's typed raise, as the old path raises it (raiseTyped)
		switch {
		case e.ll[v] == "ptr" && (pt.Kind == check.TkGroup || pt.Kind == check.TkClass || pt.Kind == check.TkUnion):
		case e.ll[v] == "i64" || e.ll[v] == "i1" || e.ll[v] == "i8" || e.ll[v] == "double":
		case e.ll[v] == "i128":
			// a 128-bit payload travels in the reserved block's wide slot
			// (raiseTyped; the handler reads it back, payloadFromBits)
		default:
			e.refuse("panic-payload-%s", typeName(pt))
		}
		// under propagation by return the state owns a counted payload's
		// reference (the raise consumes it, W3) and releases it when the
		// panic is recovered (#1066)
		e.l.raiseTyped(st, e.load(v), e.ll[v] == "ptr" && e.countedTI(pt))
		e.emit("store i64 0, ptr %s, "+pAl8+"", p6Word) // cleared while the frame drops (oir_p6.go)
		return
	}
	if !check.IsCodePointList(e.ti[v]) || e.ll[v] != "ptr" {
		e.refuse("panic-payload-%s", typeName(e.ti[v]))
	}
	msg := e.load(v)
	loc := "0"
	if st.LocationID != nil {
		if len(in.Args) != 2 || e.ll[in.Args[1].V] != "i64" {
			e.refuse("panic-location")
		}
		loc = e.load(in.Args[1].V).reg
	}
	// (the runtime's own `panic(msg, loc)` raises a catalogue panic by
	// name, as the old path's lowerPanicStmt)
	entry := "@brava_rt_panic_user"
	if e.l.runtime {
		entry = "@brava_rt_panic"
	}
	e.l.emitPanicSite(st)
	e.l.emitRaise("void %s(ptr %s, i64 %s)", entry, msg.reg, loc)
	e.emit("store i64 0, ptr %s, "+pAl8+"", p6Word) // cleared while the frame drops (oir_p6.go)
}

// enumOrdinal is the 0-based ordinal of the member name of the enumeration
// ti (its parent's, for a subset), or -1.
func enumOrdinal(ti *check.TypeInfo, name string) int {
	if ti == nil {
		return -1
	}
	for i, n := range ti.EnumNames {
		if n == name {
			return i
		}
	}
	return -1
}

// whenOf is the `when` clause whose body is src (the builder's case-match
// test names the arm's body).
// caseArmRange reports whether src is a range written as a value of a
// `case` arm (`when lo..hi`).
func (e *oirEmitter) caseArmRange(src parse.Node) bool {
	x, ok := src.(*parse.RangeExpr)
	if !ok {
		return false
	}
	found := false
	oir.Walk(e.fd, func(n parse.Node) bool {
		if cs, ok := n.(*parse.CaseStmt); ok {
			for _, w := range cs.Whens {
				for _, v := range w.Pattern.Values {
					if v == parse.Expr(x) {
						found = true
					}
				}
			}
		}
		return !found
	})
	return found
}

func (e *oirEmitter) whenOf(src parse.Node) *parse.WhenClause {
	if e.whens == nil {
		e.whens = map[*parse.Block]*parse.WhenClause{}
		visit := func(n parse.Node) bool {
			if cs, ok := n.(*parse.CaseStmt); ok {
				for i := range cs.Whens {
					e.whens[cs.Whens[i].Body] = &cs.Whens[i]
				}
			}
			return true
		}
		oir.Walk(e.fd, visit)
		seen := map[*parse.FunctionDecl]bool{e.fd: true}
		for _, args := range e.f.InlineArgs {
			decl := args.Call.Decl
			if !seen[decl] {
				oir.Walk(decl, visit)
				seen[decl] = true
			}
		}
	}
	b, ok := src.(*parse.Block)
	if !ok {
		return nil
	}
	return e.whens[b]
}

// borrows finds the owned results the OIR gives a projection or an
// iterator (D-RC-12) that are only read while their holder certainly
// keeps the value: such a result is read as a borrow, its copy and its
// drop elided (a pair of count updates, atomic when shared). The value
// cannot change under the borrow: objects are immutable (§7.4.1, §4)
// and a List is a value. Two shapes:
//
//   - a field `t = o.f` whose every later use in its block is a read
//     (Val), ending at the drop of t, while o is not dropped, redefined,
//     consumed or lent in between;
//   - the iterator of a `for` over a borrowed parameter (never
//     redefined, never dropped in the frame).
func (e *oirEmitter) borrows() {
	e.borrowed, e.borCall = map[int]bool{}, map[*oir.Instr]bool{}
	for bi, b := range e.f.Blocks {
		if !e.reach[bi] {
			continue
		}
		for ii, in := range b.Instrs {
			// (a Releasable field read is a view too: its drop is no
			// release, the object it is read from owns it)
			if in.Op != oir.IOp || len(in.T) != 1 || len(in.Args) == 0 || !(e.countedTI(e.ti[in.T[0]]) || e.linear[in.T[0]]) {
				continue
			}
			t, src := in.T[0], in.Args[0].V
			switch {
			case e.linear[t] && e.linear[src] && e.releasableElem(e.ti[src]) != nil && e.ti[src].Kind != check.TkRef && in.What != "take":
				// an element read out of a Releasable collection is a
				// view: the collection owns it (R-15-WITH-17)
				e.borrowed[t] = true
			case in.Class == oir.CGet && strings.HasPrefix(in.What, "field:") && e.linear[t]:
				// a Releasable read out of a field is always a view (a
				// linear value is never copied out): its object releases
				// it, its drop is none (#1069: its drop on a normal path
				// is no release)
				e.borrowed[t] = true
			case in.Class == oir.CGet && strings.HasPrefix(in.What, "field:"):
				// An edit can release the old outer store while this field
				// is still in use. Take the child reference across a stop.
				editable := e.l.debugMode && (check.DebugRecordOwner(e.ti[src]) || check.DebugUnionOwner(e.ti[src]))
				if !editable && !e.borrowed[src] && !e.inlTake[in] && e.borrowSpan(b, ii, t, src) {
					e.borrowed[t] = true
				}
			case in.Class == oir.CIter && in.What == "iterator":
				if it := e.iter[t]; it != nil && (it.cls || it.stream != "") {
					continue // a mutable iterator copy or an independently owned stream
				}
				if pi, ok := e.params[src]; ok && !e.f.Params[pi].Loan && !e.f.Params[pi].Own && !e.isIterTI(e.ti[src]) {
					e.borrowed[t] = true
				}
			}
		}
		// the element of a `for` over a List, bound in the body and only
		// read there up to its drop while the iterator (which holds the
		// List, so the element) is untouched: a borrow of the List's slot
		for _, in := range b.Instrs {
			if in.Op != oir.IOp || in.Class != oir.CIter || in.What != "next" || len(in.T) != 2 || len(in.Args) != 1 {
				continue
			}
			el, itv := in.T[1], in.Args[0].V
			it := e.iter[itv]
			if e.linear[el] {
				// an element of a Releasable List is the List's: the loop
				// borrows it, and so does the variable it is bound to
				// (R-15-WITH-17)
				e.borrowed[el] = true
				if b.Term.Tag == oir.TCbr && b.Term.X == in.T[0] {
					if body := e.f.Blocks[b.Term.To[0]]; len(body.Instrs) > 0 {
						if mv := body.Instrs[0]; mv.Op == oir.IMove && len(mv.Args) == 1 && mv.Args[0].V == el {
							e.borrowed[mv.T[0]] = true
						}
					}
				}
				continue
			}
			if it == nil || !it.list || it.lazy || !e.countedTI(e.ti[el]) || b.Term.Tag != oir.TCbr || b.Term.X != in.T[0] {
				continue
			}
			body := e.f.Blocks[b.Term.To[0]]
			if len(body.Instrs) == 0 {
				continue
			}
			mv := body.Instrs[0]
			if mv.Op != oir.IMove || len(mv.Args) != 1 || mv.Args[0].V != el {
				continue
			}
			bv := mv.T[0]
			if e.uses(el) != 1 || e.mutable[bv] || !e.borrowSpan(body, 0, bv, itv) {
				continue
			}
			e.borrowed[el], e.borrowed[bv] = true, true
		}
	}
	if e.l.curBor {
		e.borResult() // (borrow_result.go)
	} else {
		e.borrowCursors()
	}
}

func (e *oirEmitter) borrowSpan(b *oir.Block, ii, t, o int) bool {
	for _, in := range b.Instrs[ii+1:] {
		if in.Op == oir.IDrop && in.Args[0].V == t {
			return true
		}
		for _, d := range in.T {
			if d == t || d == o {
				return false
			}
		}
		if in.Op == oir.IMove || in.Op == oir.IDrop {
			if in.Args[0].V == t || in.Args[0].V == o {
				return false
			}
		}
		for _, a := range in.Args {
			if (a.V == t || a.V == o) && a.M != oir.Val {
				return false
			}
		}
	}
	return false
}

// rangeSource reports a range the builder bound to a List slot: a range
// literal's bounds, or a range value of the 64-bit representation.
func (e *oirEmitter) rangeSource(v int) bool {
	if _, ok := e.rng[v]; ok {
		return true
	}
	return e.ti[v] != nil && e.isRangeVal(e.ti[v]) && ir.IsRangeRep(e.ll[v])
}

// reboxRange is a range bound to a List slot: a new List of its members
// in ascending order (materialiseRangeParts: none when empty, the members
// of a type with holes), each checked against the List's element type
// (checkRangeParts: RangeOverflow), owned.
func (e *oirEmitter) reboxRange(src, t int) {
	l := e.l
	et := setElemType(e.ti[t])
	if ll := e.llOf(et); ll != "i64" && ll != "i8" && ll != "i32" && (ll != "i128" || !check.IsWide(et)) {
		// (a Byte or an enumeration's member: its word in the slot, as
		// slotEncode widens it; a 128-bit member boxed in its slot;
		// checkRangeParts checks each against et)
		e.refuse("rebox-range-elem-%s", e.llOf(et))
	}
	var p rangeParts
	if bd, ok := e.rng[src]; ok {
		lo, lt := e.plain(bd[0])
		hi, ht := e.plain(bd[1])
		var elem *check.TypeInfo
		if lt == ht && lt != nil && lt.Kind == check.TkRange {
			elem = lt
		}
		// (an unsigned word or 128-bit bound is read unsigned, as the
		// range value's own parts are, splitRange; bounds of two readings
		// are not carried)
		ul := check.IsWord(lt) || check.IsWideUnsigned(lt)
		uh := check.IsWord(ht) || check.IsWideUnsigned(ht)
		switch {
		case ul != uh:
			e.refuse("rebox-range-bounds")
		case lo.ty == "i64" && hi.ty == "i64":
			p = rangeParts{lo: lo.reg, hi: hi.reg, bty: "i64", elem: elem, unsigned: ul}
		case isIntType(lo.ty) && isIntType(hi.ty) && (lo.ty == "i128" || hi.ty == "i128") && e.llOf(et) == "i128":
			// a 128-bit literal range (`Huge'last - 1..Huge'last`): its
			// bounds at 128 bits
			p = rangeParts{lo: l.liftI128(lo, ul), hi: l.liftI128(hi, uh), bty: "i128", elem: elem, unsigned: ul}
		case isIntType(lo.ty) && isIntType(hi.ty) && lo.ty != "i128" && hi.ty != "i128" && lt != nil && ht != nil && lt.Kind == check.TkEnum && ht.Kind == check.TkEnum:
			// an enumeration's literal range (`Day.Monday..Day.Sunday`):
			// its bounds are ordinals in the enumeration's storage,
			// widened to the word (an ordinal is never negative)
			wl, wh := e.reg(), e.reg()
			e.emit("%s = zext %s %s to i64", wl, lo.ty, lo.reg)
			e.emit("%s = zext %s %s to i64", wh, hi.ty, hi.reg)
			p = rangeParts{lo: wl, hi: wh, bty: "i64", elem: elem}
		default:
			e.refuse("rebox-range-bounds")
		}
	} else {
		p = e.rangePartsV(e.load(src), e.ti[src])
	}
	if (p.bty == "i128") != (e.llOf(et) == "i128") {
		// (a 128-bit range's members fill a List of 128-bit elements
		// only: a narrower element's check reads the word)
		e.refuse("rebox-range-rep")
	}
	l.checkRangeParts(facts.CheckRange, p, et)
	if p.bty == "i128" && isBoxedElem(et) {
		if runs, holed := memberRuns(et); !holed || len(runs) <= 1 {
			// each member's box is the List's own, released by its
			// descriptor (materialiseRangeParts describes the seq by the
			// element; the members were checked against et above)
			p.elem = et
		}
	}
	p.words = e.ti[t] != nil && check.AsList(e.ti[t]).Kind == check.TkSet
	seq := l.materialiseRangeParts(p)
	e.store(t, value{reg: seq, ty: "ptr"})
}

// ---- optionals (§8) ------------------------------------------------------

// plain loads v as an operation reads it: a `@T` variable read inside the
// scope of its `?` guard (NarrowedReads; the checker admits no other read
// of a `@T` as an operand) is its T, the payload of an inline option or
// the pointer itself.
func (e *oirEmitter) plain(v int) (value, *check.TypeInfo) {
	x, ti := e.load(v), e.ti[v]
	if ti != nil && ti.Kind == check.TkRef {
		x, ti = e.unwrapOpt(x), ti.Elem
		if x.ty == "i128" && check.IsWideUnsigned(ti) {
			e.l.markUnsigned(x.reg)
		}
	}
	if ti != nil && ti.Kind == check.TkByte && x.ty == "i8" {
		// integer arithmetic and comparison run on the word (§2.8); a
		// Byte is unsigned
		r := e.reg()
		e.emit("%s = zext i8 %s to i64", r, x.reg)
		x = value{reg: r, ty: "i64"}
	}
	return x, ti
}

func optPayload(ty string) (string, bool) {
	if strings.HasPrefix(ty, "{i1, ") && strings.HasSuffix(ty, "}") {
		return ty[len("{i1, ") : len(ty)-1], true
	}
	return "", false
}

func (e *oirEmitter) unwrapOpt(x value) value {
	pl, ok := optPayload(x.ty)
	if !ok {
		return x
	}
	r := e.reg()
	e.emit("%s = extractvalue %s %s, 1", r, x.ty, x.reg)
	return value{reg: r, ty: pl}
}

// fit gives x, a value of type from, the representation to of a
// destination of type toTI (a binding, an argument, a field, a result): a
// promotion T -> `@T` (R-08-PROMOTE-1) wraps a scalar, checked as a
// binding of T (R-02-ARITH-4); a narrowed `@T` read bound to a T unwraps
// it. A pointer-shaped T and its `@T` share the pointer.
func (e *oirEmitter) fit(x value, from, toTI *check.TypeInfo, to string) value {
	if widerRealIntoSingle(x, from, toTI, to) {
		// R-02-CONV-7: a conversion never rounds; the checker refuses it (#3496)
		panic("lower: a digits value of more than 6 digits stored in a single without round(x, to = T, mode): the checker refuses it")
	}
	promoted := toTI != nil && toTI.Kind == check.TkRef && (from == nil || from.Kind != check.TkRef)
	if promoted && isIntType(x.ty) && from != toTI.Elem {
		e.l.emitNarrowCheck(toTI.Elem, x)
	}
	if x.ty == "i8" && to == "i64" && from != nil && from.Kind == check.TkByte {
		r := e.reg()
		e.emit("%s = zext i8 %s to i64", r, x.reg)
		x = value{reg: r, ty: "i64"}
	}
	if promoted && isIntType(x.ty) {
		// a word promoted into a narrower option (`{i1, i8}` of a Byte,
		// finding #1005): range-checked above, carried at the payload's
		// width, as coerce boxes it on the old path
		if pl, _ := optPayload(to); isIntType(pl) && intWidth(pl) < intWidth(x.ty) {
			r := e.reg()
			e.emit("%s = trunc %s %s to %s", r, x.ty, x.reg, pl)
			x = value{reg: r, ty: pl}
		}
	}
	if w, ok := e.fitWide(x, from, toTI, to); ok {
		return w
	}
	if x.ty == "i64" && to == "i8" && toTI != nil && toTI.Kind == check.TkByte {
		// a word bound to a Byte: checked as the binding (R-02-ARITH-4)
		if from != toTI {
			e.l.emitNarrowCheck(toTI, x)
		}
		r := e.reg()
		e.emit("%s = trunc i64 %s to i8", r, x.reg)
		x = value{reg: r, ty: "i8"}
	}
	if x.ty == to {
		return x
	}
	if pl, ok := optPayload(to); ok && pl == "i128" && promoted && isIntType(x.ty) && x.ty != "i128" {
		// a narrower integer promoted into a 128-bit option (`@Int128` of
		// a Small, a literal): widened by its own reading (a word, a Byte
		// zero-extended), range-checked above
		x = value{reg: e.l.liftI128(x, check.IsWord(from) || (from != nil && from.Kind == check.TkByte) || unsignedNarrow(from)), ty: "i128"}
	}
	if pl, ok := optPayload(to); ok && pl == x.ty && promoted {
		t1, r := e.reg(), e.reg()
		e.emit("%s = insertvalue %s zeroinitializer, i1 true, 0", t1, to)
		e.emit("%s = insertvalue %s %s, %s %s, 1", r, to, t1, x.ty, x.reg)
		return value{reg: r, ty: to}
	}
	if pl, ok := optPayload(x.ty); ok && pl == to && from != nil && from.Kind == check.TkRef {
		return e.unwrapOpt(x)
	}
	if pl, ok := optPayload(x.ty); ok && from != nil && from.Kind == check.TkRef && from.Elem != nil && isIntType(pl) && isIntType(to) {
		// a narrowed option read as an integer of another width (`return
		// a` of an `@Small` under `a?`, into an Integral result): its
		// payload, then widened by the element's own reading
		return e.fit(e.unwrapOpt(x), from.Elem, toTI, to)
	}
	if os.Getenv("OIR_WHY") != "" {
		fmt.Fprintf(os.Stderr, "oir-why: %s fit %s -> %s (%s -> %s)"+"\n", e.fd.Name.Name, x.ty, to, typeName(from), typeName(toTI))
		debugStack()
	}
	e.refuse("fit-%s-%s", x.ty, to)
	return value{}
}

// fitWide brings an integer across the 128-bit boundary or into a
// narrower wide range, as a binding does (R-02-ARITH-4, toBindStorage /
// wideValue): a 64-bit value is extended by its reading (a Byte or a
// Boolean zero-extended) and checked against a bounded wide slot; a
// 128-bit value is checked against the slot's bounds (the signed 64-bit
// word for an unbounded Integral) and truncated to its storage. Not a
// delta value (its i128 is a scaled number).
func (e *oirEmitter) fitWide(x value, from, toTI *check.TypeInfo, to string) (value, bool) {
	l := e.l
	if (from != nil && from.Kind == check.TkDecimal) || (toTI != nil && toTI.Kind == check.TkDecimal) || !isIntType(x.ty) || !isIntType(to) {
		return value{}, false
	}
	check128 := func(reg string) {
		if toTI == nil || toTI == from || check.IsIntegralCourier(toTI) || e.fitProven {
			return
		}
		lo, hi, ok := boundsI128(toTI)
		if !ok {
			if to == "i128" {
				return
			}
			lo, hi = minI64, big.NewInt(1<<63-1) // Integral storage: the signed 64-bit word
		}
		if flo, fhi, ok := boundsI128(from); ok && flo.Cmp(lo) >= 0 && fhi.Cmp(hi) <= 0 {
			return // the source's own range lies inside the slot's
		}
		l.emitI128BoundCheck(reg, lo, hi, "RangeOverflow")
	}
	switch {
	case x.ty == "i64" && to == "i64" && check.IsWord(from) != check.IsWord(toTI) && toTI != nil && from != nil:
		// across an unsigned word's reading on the word: the value read
		// by its own type must fit the slot's (emitWordBindCheck, #506)
		ext := "sext"
		if check.IsWord(from) {
			ext = "zext"
		}
		r := e.reg()
		e.emit("%s = %s i64 %s to i128", r, ext, x.reg)
		check128(r)
		return x, true
	case x.ty != "i128" && to == "i128":
		ext := "sext"
		if x.ty == "i1" || (from != nil && (from.Kind == check.TkByte || check.IsWord(from))) {
			ext = "zext"
		}
		r := e.reg()
		e.emit("%s = %s %s %s to i128", r, ext, x.ty, x.reg)
		check128(r)
		return value{reg: r, ty: "i128"}, true
	case x.ty == "i128" && to != "i128":
		check128(x.reg)
		r := e.reg()
		e.emit("%s = trunc i128 %s to %s", r, x.reg, to)
		return value{reg: r, ty: to}, true
	case x.ty == "i128" && to == "i128" && toTI != from:
		check128(x.reg)
		return x, true
	}
	return value{}, false
}

// isNoneSym is Memory's NONE (§8, a universe constant).
func isNoneSym(sym *check.Symbol) bool {
	return sym != nil && sym.Name == "NONE" && sym.Kind == check.SymConstant && sym.Decl == nil
}

// storeNone stores NONE in v: a null pointer, or an absent inline option.
func (e *oirEmitter) storeNone(v int) {
	if e.ll[v] == "ptr" {
		e.store(v, vNull)
		return
	}
	if _, ok := optPayload(e.ll[v]); !ok {
		e.refuse("none-%s", e.ll[v])
	}
	e.store(v, value{reg: "zeroinitializer", ty: e.ll[v]})
}

// ---- several results (§11.1) ---------------------------------------------

// packable: a result travelling in the aggregate of several results
// (resultsType, finding #1092): a scalar in its own representation (an
// inline option and a 128-bit value included), an uncounted String, or a
// counted value whose reference the result owns (D-RC-12) and the
// caller's variable takes over (W3's pack rule). A Releasable result is
// not carried (its linear move is P6's).
func (e *oirEmitter) packable(ti *check.TypeInfo, ll string) bool {
	if ll != "ptr" {
		return ll != "" && ll != "void" // (a range value: its two bounds, owning nothing)
	}
	if ti == nil {
		return false
	}
	ti = check.AsList(ti)
	if e.runtimeStatic(ti) {
		return true // a runtime unit's text literal: its pointer
	}
	if e.parsedValue(ti) {
		return true // Parse's ParsedValue: a word outside the counts
	}
	switch ti.Kind {
	case check.TkSequence, check.TkSet, check.TkCollection, check.TkGroup, check.TkClass, check.TkUnion:
		// a Releasable object is linear and outside the counts: it moves
		// into the aggregate as a pointer and its owner is the caller's
		// `with` (R-15-WITH-31); a counted value is consumed into it
		return e.countedTI(ti) || e.releasableClass(ti)
	case check.TkRef:
		return presentObject(ti) != nil && e.countedTI(ti)
	}
	return false
}

// retSeveral returns several values as one aggregate (resultsType,
// finding #1092): each result fitted to its own representation and
// range-checked as a binding, the counted ones consumed into it.
func (e *oirEmitter) retSeveral(xs []int) {
	sym := e.l.cr.Symbols[e.fd]
	if sym == nil || sym.Type == nil || len(sym.Type.Returns) != len(xs) || len(e.fd.Returns) != len(xs) {
		e.refuse("ret-several-untyped")
	}
	aggTy := ir.LLVMType(resultsType(sym.Type.Returns))
	made := e.retMadeAll(xs)
	// every result is fitted and checked first, then the aggregate is
	// made: a check's raise takes the results' landing while each result
	// is still its slot's (P6: nothing is consumed before the last check);
	// results made in their body (#1067) are only returned
	vals := make([]value, len(xs))
	for i, v := range xs {
		if made {
			vals[i] = e.load(v)
			continue
		}
		rt := sym.Type.Returns[i]
		want := ir.LLVMType(rt)
		if !e.packable(rt, want) {
			e.refuse("ret-several-%s", typeName(rt))
		}
		x := e.fit(e.load(v), e.ti[v], rt, want)
		if (isIntType(x.ty) || x.ty == "i128" && rt.Kind == check.TkDecimal) && !e.boundAs(v, rt) {
			e.l.emitNarrowCheck(rt, x) // a result is a binding (R-02-ARITH-4)
		}
		if x.ty != want {
			e.refuse("ret-several-fit-%s", typeName(rt))
		}
		vals[i] = x
	}
	if e.l.curSret != "" {
		e.retTuple(xs, vals, sym.Type.Returns, made)
		return
	}
	agg := "zeroinitializer"
	for i, x := range vals {
		r := e.reg()
		e.emit("%s = insertvalue %s %s, %s %s, %d", r, aggTy, agg, x.ty, x.reg, i)
		agg = r
	}
	e.emit("ret %s %s", aggTy, agg)
}

// retTuple is a return in a tuple result-slot variant (tupEligible,
// lowerTupReturn): each bounded result is copied into the caller's block
// its cell names (a heap value then dropped; a frame local's block copied
// from), every other result stored in its cell as a word; the variant
// returns its block. vals are the results, fitted and checked.
func (e *oirEmitter) retTuple(xs []int, vals []value, rts []*check.TypeInfo, made bool) {
	sret := e.l.curSret
	// each result at its first cell (tupCellOffsets: a result wider than
	// a word takes its image's cells, finding #1120), as the callers
	// of both paths read them
	offs, _ := tupCellOffsets(rts)
	for i, x := range vals {
		cp := e.reg()
		e.emit("%s = getelementptr "+pInb+" i64, ptr %s, i64 %d", cp, sret, offs[i])
		if e.l.inlineResultType(rts[i]) {
			blk := e.reg()
			e.l.b.EmitLoad(ir.Load{Dst: blk, Ty: "ptr", Addr: cp})
			if x.ty != "ptr" {
				e.refuse("sret-tuple-result")
			}
			// a value of the block's own type: its count fits (a copy
			// that could raise here would follow the earlier results'
			// stores, which the results' landing would drop again)
			if src := e.ti[xs[i]]; !made && (src == nil || src.Kind != check.TkSequence || !check.IsBounded(src) || src.BoundedCap > rts[i].BoundedCap) {
				e.refuse("sret-tuple-fit-%s", typeName(src))
			}
			e.l.inlineCopyFromTag(blk, x.reg, inlineWords(rts[i]), false, inlineTagOf(rts[i]))
			if e.frame[xs[i]] == nil {
				e.drop(x, e.ti[xs[i]])
			}
			continue
		}
		switch {
		case x.ty == "i64":
			e.emit("store i64 %s, ptr %s", x.reg, cp)
		case x.ty == "double":
			e.emit("store i64 %s, ptr %s", slotEncode(e.l.b, x), cp)
		case x.ty == "i1" || x.ty == "i8" || x.ty == "ptr":
			e.emit("store i64 %s, ptr %s", coerce(e.l.b, x, "i64"), cp)
		case !resultWord(x.ty) && x.ty == resultLLVM(rts[i]) && !e.countedTI(rts[i]):
			// a result wider than a word: its image in its cells
			e.emit("store %s %s, ptr %s, "+pAl8+"", x.ty, x.reg, cp)
		default:
			e.refuse("sret-tuple-%s", x.ty)
		}
	}
	e.emit("ret ptr %s", sret)
}

// unpack reads the results of a call of several values from its
// aggregate agg (of LLVM type aggTy) into the variables ts; each counted
// result's reference passes to its variable (W3: e.packs).
func (e *oirEmitter) unpack(agg, aggTy string, ts []int, rts []*check.TypeInfo) {
	if e.packs == nil {
		e.packs = map[string]bool{}
	}
	e.packs[agg] = true
	for i, t := range ts {
		want := ir.LLVMType(rts[i])
		if !e.packable(rts[i], want) || want != e.ll[t] {
			e.refuse("unpack-%s", typeName(rts[i]))
		}
		r := e.reg()
		e.emit("%s = extractvalue %s %s, %d", r, aggTy, agg, i)
		e.store(t, value{reg: r, ty: want})
	}
}

// typeRangeBounds are the static first and last values of `T'range` of
// a discrete type T whose members are its whole window (lowerForAttrRange:
// an integer range by its bounds, an enumeration by its ordinals, an
// enumeration subset by its ordinal window); a type with holes, or with
// no static window, is not carried.
func (e *oirEmitter) typeRangeBounds(x *parse.AttrExpr) (int64, int64, bool) {
	id, ok := x.X.(*parse.IdentExpr)
	if !ok {
		return 0, 0, false
	}
	sym := e.l.cr.Refs[id]
	if sym == nil || sym.Kind != check.SymType || sym.Type == nil {
		return 0, 0, false
	}
	ti := sym.Type
	if runs, ok := memberRuns(ti); ok {
		if len(runs) != 1 {
			return 0, 0, false // members with holes: the loop binds the member at each position
		}
		return runs[0].lo, runs[0].hi, true
	}
	switch ti.Kind {
	case check.TkBoolean:
		return 0, 1, true // FALSE .. TRUE (R-02-CONV-2's 0 .. 1)
	case check.TkRange:
		if e.llOf(ti) != "i64" || check.IsWord(ti) {
			return 0, 0, false
		}
		return ti.Low, ti.High, ti.Low <= ti.High
	case check.TkEnum:
		if ti.EnumSubset {
			return ti.Low, ti.High, true
		}
		if td, ok := sym.Decl.(*parse.TypeDecl); ok {
			if et, ok := td.Body.(*parse.EnumType); ok && len(et.Variants) > 0 {
				return 0, int64(len(et.Variants) - 1), true
			}
		}
	}
	return 0, 0, false
}

// typeReceiver: an attribute of a type name (`T'first`), a static value.
func (e *oirEmitter) typeReceiver(x *parse.AttrExpr) bool {
	id, ok := x.X.(*parse.IdentExpr)
	if !ok {
		// `Pkg.T'first`: a type another package declares (lowerAttrExpr
		// folds it as a bare type name's)
		return e.qualifiedMemberType(x.X) != nil
	}
	sym := e.l.cr.Refs[id]
	// (a type parameter's in an instance, which the old path lowers the
	// same way: lowerAttrExpr)
	return sym != nil && (sym.Kind == check.SymType || (sym.Kind == check.SymTypeParam && e.l.instSubst != nil))
}

// staticAttr is a type attribute's static value (lowerAttrExpr's fold of
// a type receiver, which emits no instruction: a constant, as a static
// package constant is inlined at its read).
func (e *oirEmitter) staticAttr(in *oir.Instr) {
	x := in.Src.(*parse.AttrExpr)
	if len(in.Args) == 1 {
		if bd, ok := e.rng[in.Args[0].V]; ok {
			e.rangeValueAttr(in, bd)
			return
		}
		if a := in.Args[0].V; !e.isRange(a) && (e.isRangeVal(e.ti[a]) || (e.ti[a] != nil && e.ti[a].Kind == check.TkRef && e.isRangeVal(e.ti[a].Elem))) {
			// of a range value held in a variable (oir_range.go), or of
			// an `@Range(T)` read inside its `?` guard (plain: its
			// payload): lowerRangeAttr's reading of its representation
			rv, rt := e.plain(a)
			p := e.rangePartsV(rv, rt)
			t := in.T[0]
			switch in.What {
			case "attr:first", "attr:last":
				e.checkRangeEndpoint(p)
				b := p.lo
				if in.What == "attr:last" {
					b = p.hi
				}
				v := e.l.rangeElemValue(p, b)
				e.store(t, e.fit(v, rt.Elem, e.ti[t], e.ll[t]))
			case "attr:count":
				e.store(t, e.fit(e.l.rangeCount(p), integralTI, e.ti[t], e.ll[t]))
			default:
				e.refuse("prim-%s-of-range", in.What)
			}
			return
		}
	}
	n := len(e.l.b.Block.Lines)
	v := e.l.lowerAttrExpr(x)
	if (in.What == "attr:name" || in.What == "attr:symbol") && v.ty == "ptr" && len(e.l.b.Block.Lines) == n+1 &&
		strings.Contains(ir.Plain(e.l.b.Block.Lines[n]), "getelementptr inbounds i8, ptr @.strh.") {
		e.store(in.T[0], v) // a static String (staticString: immortal, allocates nothing)
		return
	}
	if len(e.l.b.Block.Lines) != n || v.reg == "" || strings.HasPrefix(v.reg, "%") {
		e.refuse("attr-not-static")
	}
	t := in.T[0]
	if v.ty != e.ll[t] {
		if !isIntType(v.ty) || !isIntType(e.ll[t]) || v.ty == "i128" {
			e.refuse("attr-type-%s-%s", v.ty, e.ll[t])
		}
		v = value{reg: v.reg, ty: e.ll[t]} // an integer literal fits its type's storage
	}
	e.store(t, v)
}

// rangeValueAttr is `r'first`, `r'last` or `r'count` of a range value
// lo..hi (R-09-RANGE-2): its bound, or hi - lo + 1 (0 when empty), from
// its bounds' variables.
func (e *oirEmitter) rangeValueAttr(in *oir.Instr, bd [2]int) {
	t := in.T[0]
	switch in.What {
	case "attr:first", "attr:last":
		if e.l.contractChecks {
			ax := in.Src.(*parse.AttrExpr)
			if ti := e.exprTI(ax.X); e.isRangeVal(ti) {
				lo, _ := e.plain(bd[0])
				hi, _ := e.plain(bd[1])
				e.checkRangeEndpoint(e.rangePartsV(e.rangeOf(lo, hi, ti.Elem), ti))
			}
		}
		v := bd[0]
		if in.What == "attr:last" {
			v = bd[1]
		}
		x, xt := e.plain(v)
		e.store(t, e.fit(x, xt, e.ti[t], e.ll[t]))
	default:
		lo, lt := e.plain(bd[0])
		hi, ht := e.plain(bd[1])
		if lo.ty != hi.ty || (lo.ty != "i64" && lo.ty != "i128") || lt == nil || ht == nil || e.ll[t] != "i64" ||
			check.IsWord(lt) || check.IsWord(ht) || check.IsWideUnsigned(lt) || check.IsWideUnsigned(ht) {
			e.refuse("attr-count-of-range")
		}
		// the old path's count (FX2 rangeCount): 0 when empty, the
		// members of a type with holes, RangeOverflow past the word
		var elem *check.TypeInfo
		if ax, ok := in.Src.(*parse.AttrExpr); ok {
			if rt := e.exprTI(ax.X); check.IsRangeValue(rt) {
				elem = rt.Elem
			}
		}
		e.store(t, e.l.rangeCount(rangeParts{lo: lo.reg, hi: hi.reg, bty: lo.ty, elem: elem}))
	}
}

// ---- unions (§5) -----------------------------------------------------------

// unionCases are the variants of a case-match's subject when it is a
// union (tag dispatch, lowerCase), else nil.
// presentUnion is the union U of v when v is an `@U` (its pointer the
// union's box, NONE null) that a case over it or one of its arms reads as
// present (`if not mode? ... case mode is`, R-08-NARROW-1: the checker
// accepts the case only where v is narrowed); else nil.
func (e *oirEmitter) presentUnion(v int) *check.TypeInfo {
	st := e.ti[v]
	if st != nil && st.Kind == check.TkRef && st.Elem != nil && st.Elem.Kind == check.TkUnion && e.ll[v] == "ptr" && e.llOf(st.Elem) == "ptr" {
		return st.Elem
	}
	return nil
}

func (e *oirEmitter) unionCases(in *oir.Instr) []check.UnionCase {
	subj := in.Args[0].V
	st := e.ti[subj]
	if pu := e.presentUnion(subj); pu != nil {
		st = pu
	}
	if st == nil || (st.Kind != check.TkUnion && !resultInst(st)) {
		return nil
	}
	cs := e.caseSubjectCases(in.Src)
	if cs == nil {
		e.refuse("case-union-cases")
	}
	return cs
}

// caseStmtOf is the case statement one of whose arm bodies is src.
func (e *oirEmitter) caseStmtOf(src parse.Node) *parse.CaseStmt {
	b, ok := src.(*parse.Block)
	if !ok {
		return nil
	}
	var out *parse.CaseStmt
	oir.Walk(e.fd, func(n parse.Node) bool {
		if cs, ok := n.(*parse.CaseStmt); ok {
			for i := range cs.Whens {
				if cs.Whens[i].Body == b {
					out = cs
				}
			}
		}
		return out == nil
	})
	return out
}

// memberPath is the tags leading from the union ut down to its member
// nt through members that are unions themselves (nil when nt is no
// member at any depth).
func memberPath(ut, nt *check.TypeInfo, depth int) []int { return oir.MemberPath(ut, nt, depth) }

// memberLayout is the layout of the member box of tag in the union ut
// (one payload field: the member's value).
func (e *oirEmitter) memberLayout(ut *check.TypeInfo, tag int) variantLayout {
	un := check.DisplayName(e.l.cr, ut)
	for _, cand := range e.l.variantLayouts {
		if cand.member && cand.unionName == un && cand.tag == int64(tag) {
			if !cand.counted || len(cand.fieldTypes) != 1 || cand.inlineCap(0) != 0 {
				break
			}
			return cand
		}
	}
	e.refuse("narrow-layout")
	return variantLayout{}
}

// narrowBox is the box of the member union nt inside the value box of
// the union ut, read through each enclosing member box (borrowed: the
// enclosing box holds it).
func (e *oirEmitter) narrowBox(in *oir.Instr, box value, ut, nt *check.TypeInfo) value {
	path := memberPath(ut, nt, 0)
	if path == nil {
		e.refuse("narrow-path")
	}
	cur := ut
	for _, tag := range path {
		e.checkDebugTag(in, box, cur, int64(tag))
		vl := e.memberLayout(cur, tag)
		if vl.fieldTypes[0] != "ptr" {
			e.refuse("narrow-path-payload")
		}
		fp, r := e.l.variantGEP(vl, box.reg, 0), e.reg()
		e.l.b.EmitLoad(ir.Load{Dst: r, Ty: "ptr", Addr: fp})
		box = value{reg: r, ty: "ptr"}
		cur = cur.Cases[tag].Type
	}
	return box
}

// caseSubjectCases finds the case statement whose arm body is src and
// returns its subject's variants.
func (e *oirEmitter) caseSubjectCases(src parse.Node) []check.UnionCase {
	b, ok := src.(*parse.Block)
	if !ok {
		return nil
	}
	var out []check.UnionCase
	oir.Walk(e.fd, func(n parse.Node) bool {
		if cs, ok := n.(*parse.CaseStmt); ok {
			for i := range cs.Whens {
				if cs.Whens[i].Body == b {
					out = e.l.unionSubjectCases(cs.Subject)
				}
			}
		}
		return out == nil
	})
	return out
}

// injectStep is the step of the checker's injection path an `inject`
// instruction applies (the builder emits one per step, innermost first,
// each with the injected expression as its source) and the union type
// it yields.
func (e *oirEmitter) injectStep(in *oir.Instr) *check.TypeInfo {
	st := e.injectPathStep(in)
	if st.Union == nil || e.llOf(st.Union) != "ptr" {
		e.refuse("inject-union")
	}
	return st.Union
}

func (e *oirEmitter) injectPathStep(in *oir.Instr) check.InjectStep {
	x, ok := in.Src.(parse.Expr)
	if !ok {
		e.refuse("inject-src")
	}
	path := e.l.cr.UnionInjections[x]
	if len(path) == 0 {
		e.refuse("inject-path")
	}
	if e.injSeen == nil {
		e.injSeen = map[*oir.Instr]int{}
		e.injNext = map[parse.Expr]int{}
	}
	k, ok := e.injSeen[in]
	if !ok {
		k = e.injNext[x]
		e.injNext[x] = k + 1
		e.injSeen[in] = k
	}
	if k >= len(path) {
		e.refuse("inject-steps")
	}
	return path[len(path)-1-k]
}

// inject wraps its operand (consumed) into the next union along the
// checker's path (injectAlong): a variant box tagged by the member, the
// value its payload.
func (e *oirEmitter) inject(in *oir.Instr) {
	l := e.l
	st := e.injectPathStep(in)
	vl, ok := l.variantLayouts[st.UnionName+"."+st.MemberName]
	if !ok {
		for _, cand := range l.variantLayouts {
			if cand.member && cand.unionName == st.UnionName && cand.tag == int64(st.Tag) {
				vl, ok = cand, true
				break
			}
		}
	}
	if !ok || !vl.counted || len(vl.fieldTypes) != 1 || vl.inlineCap(0) != 0 || in.Args[0].M != oir.Consume {
		e.refuse("inject-layout")
	}
	a := in.Args[0].V
	var pt *check.TypeInfo
	if st.Tag >= 0 && st.Tag < len(st.Union.Cases) {
		pt = st.Union.Cases[st.Tag].Type
	}
	if pt == nil {
		e.refuse("inject-member-type")
	}
	av := e.load(a)
	v := e.bindStore(a, av, pt, vl.fieldTypes[0]) // a member's value is a binding (#2109)
	obj := e.variantTarget(in.T[0], vl)
	e.emit("store %s %d, ptr %s", vl.tagType(), vl.tag, obj)
	fp := l.variantGEP(vl, obj, 0)
	l.storePayload(vl, fp, 0, v.reg)
	e.store(in.T[0], value{reg: obj, ty: "ptr"})
}

// constructVariant is a data variant `Move(dx = 1, dy = 2)` of the union
// ti: a variant box with its tag, each payload field moved in.
func (e *oirEmitter) constructVariant(in *oir.Instr, call *parse.CallExpr, ti *check.TypeInfo) {
	l := e.l
	name := calleeNameOf(call)
	vl, ok := l.unionVariantLayout(ti, name)
	if !ok || !vl.counted || vl.member || len(in.Args) != len(call.Args) || len(call.Args) != len(vl.fieldNames) || call.CtorTemplate {
		e.refuse("construct-variant")
	}
	idx := make([]int, len(call.Args))
	vals := make([]value, len(call.Args))
	for i, a := range call.Args {
		if a.KeyExpr != nil || a.From || a.Mutable || in.Args[i].M != oir.Consume {
			e.refuse("construct-variant-arg")
		}
		fname := a.Name.Name
		if fname == "" {
			fname = vl.fieldNames[i]
		}
		j, found := vl.fieldPos(fname)
		if !found {
			e.refuse("construct-variant-field")
		}
		var ft *check.TypeInfo
		if j < len(vl.fieldTypeInfos) {
			ft = vl.fieldTypeInfos[j]
		}
		if ft == nil || hasTypeParam(ft) {
			e.refuse("construct-variant-field-type")
		}
		idx[i] = j
		if vl.inlineCap(j) != 0 {
			// an inline payload field (finding #852 (d)): written into
			// its block below; a literal deferred to it has no value yet
			if e.fieldLit[in.Args[i].V] == nil {
				vals[i] = e.load(in.Args[i].V)
				if vals[i].ty != "ptr" {
					e.refuse("construct-variant-inline-%s", vals[i].ty)
				}
			}
			continue
		}
		fv := e.load(in.Args[i].V)
		vals[i] = e.bindStore(in.Args[i].V, fv, ft, vl.fieldTypes[j]) // a field's value is a binding (#2109)
	}
	// the capacity checks first, while every argument is still owned
	// (a check after an earlier copy-and-drop would raise into a landing
	// that drops it again, finding #1470)
	for i := range vals {
		if c := vl.inlineCap(idx[i]); c != 0 && e.fieldLit[in.Args[i].V] == nil {
			l.inlineCheckFits(vals[i], c)
		}
	}
	obj := e.variantTarget(in.T[0], vl)
	e.emit("store %s %d, ptr %s", vl.tagType(), vl.tag, obj)
	// each inline field's block initialised, its slot pointing at it, and
	// a literal written straight in (variantInlineStore): building one may
	// raise, so it comes before any argument is given to the object
	// (finding #1470)
	blks := make([]string, len(vals))
	for i := range vals {
		if c := vl.inlineCap(idx[i]); c != 0 {
			blk := l.initInlineBlock(l.variantInlineBlock(vl, obj, idx[i]), c, vl.inlineTag(idx[i]))
			blks[i] = blk
			fp := l.variantGEP(vl, obj, idx[i])
			e.emit("store ptr %s, ptr %s", blk, fp)
			if lit := e.fieldLit[in.Args[i].V]; lit != nil {
				if !e.frameLiteral(lit, &oirFrame{ti: check.AsList(vl.fieldTypeInfos[idx[i]]), c: c, block: blk}) {
					e.refuse("construct-variant-inline-literal")
				}
			}
		}
	}
	for i := range vals {
		if c := vl.inlineCap(idx[i]); c != 0 {
			// any other value copied then dropped
			a := in.Args[i].V
			if e.fieldLit[a] != nil {
				continue
			}
			l.inlineCopyFromTag(blks[i], vals[i].reg, c, false, vl.inlineTag(idx[i])) // checked above
			e.drop(vals[i], e.ti[a])
			continue
		}
		if vals[i].ty != vl.fieldTypes[idx[i]] {
			e.refuse("construct-variant-store-%s", vals[i].ty)
		}
		fp := l.variantGEP(vl, obj, idx[i])
		l.storePayload(vl, fp, idx[i], vals[i].reg)
	}
	e.store(in.T[0], value{reg: obj, ty: "ptr"})
}

// nullaryVariant is a variant with no payload (`Quit`, `Command.Quit`) of
// the union ti, read as a value: a tag-only box (lowerNullaryVariantRef).
func (e *oirEmitter) nullaryVariant(in *oir.Instr, name string, ti *check.TypeInfo) {
	if e.l.ordinalUnion(ti) {
		// an ordinal union's variant (SinkOutcome's `Continue`): its
		// ordinal in a pointer word (lowerIdent's legacy ordinal)
		for i, c := range ti.Cases {
			if c.Name == name && e.ll[in.T[0]] == "ptr" {
				e.store(in.T[0], value{reg: coerce(e.l.b, value{reg: strconv.Itoa(i), ty: "i64"}, "ptr"), ty: "ptr"})
				return
			}
		}
		e.refuse("nullary-variant")
	}
	vl, ok := e.l.unionVariantLayout(ti, name)
	if !ok || len(vl.fieldNames) != 0 || !vl.counted || vl.member {
		e.refuse("nullary-variant")
	}
	obj := e.variantTarget(in.T[0], vl)
	e.emit("store %s %d, ptr %s", vl.tagType(), vl.tag, obj)
	e.store(in.T[0], value{reg: obj, ty: "ptr"})
}

// narrowedFields maps each `s.f` field read inside a `when V` arm of a
// case over the union variable s to V's layout (lowerCase's narrowing:
// the payload field of the variant the arm selected). A bare read of the
// narrowed subject typed as other than the union refuses the function
// (the single-field shortcut, the payload as the subject, is not carried).
func (e *oirEmitter) narrowedFields() {
	e.narrowF = map[*parse.MemberExpr]variantLayout{}
	oir.Walk(e.fd, func(n parse.Node) bool {
		cs, ok := n.(*parse.CaseStmt)
		if !ok {
			return true
		}
		ut := e.l.cr.TypeOf[cs.Subject]
		if ut == nil || (ut.Kind != check.TkUnion && !resultInst(ut)) {
			return true
		}
		id, ok := cs.Subject.(*parse.IdentExpr)
		if !ok {
			// a field-path subject (`case p.body is`, finding #573): a
			// read `p.body.f` in an arm is the payload field of the arm's
			// variant, the path read again (narrowCaseArm's narrowPathKey)
			// while the path's root is not rebound in the arm
			e.narrowedPathFields(cs, ut)
			return true
		}
		subj := e.l.cr.Refs[id]
		if subj == nil {
			return true
		}
		for _, w := range cs.Whens {
			if w.Pattern.Others || len(w.Pattern.Values) != 1 {
				continue
			}
			vl, ok := e.l.caseArmLayout(cs.Subject, choiceVariantName(w.Pattern.Values[0]))
			if resultInst(ut) {
				// the universe's layouts, never a bare key a union of the
				// program may have claimed
				vl, ok = e.l.variantLayouts["Result."+choiceVariantName(w.Pattern.Values[0])]
			}
			if !ok {
				continue
			}
			oir.Walk(w.Body, func(m parse.Node) bool {
				switch x := m.(type) {
				case *parse.MemberExpr:
					if o, ok := x.Object.(*parse.IdentExpr); ok && e.l.cr.Refs[o] == subj {
						e.narrowF[x] = vl
						return false
					}
				case *parse.IdentExpr:
					if pm := e.l.oirBuilder().ArmPayload(x); pm != nil && e.l.cr.Refs[x] == subj {
						// a bare read of the subject that reads its sole
						// payload field (the builder's armPayload)
						e.narrowF[pm] = vl
					}
				}
				return true
			})
		}
		return true
	})
}

// narrowedPathFields maps the payload field reads of the arms of a case
// over a field path (`case p.body is` … `p.body.x`) to the arm's variant
// layout (narrowedFields for a path).
func (e *oirEmitter) narrowedPathFields(cs *parse.CaseStmt, ut *check.TypeInfo) {
	key := narrowPathKey(cs.Subject)
	if key == "" || resultInst(ut) {
		return
	}
	root := cs.Subject
	for {
		m, ok := root.(*parse.MemberExpr)
		if !ok {
			break
		}
		root = m.Object
	}
	rid, ok := root.(*parse.IdentExpr)
	if !ok || e.l.cr.Refs[rid] == nil {
		return
	}
	rsym := e.l.cr.Refs[rid]
	samePath := func(x parse.Expr) bool {
		if narrowPathKey(x) != key {
			return false
		}
		r := x
		for {
			m, ok := r.(*parse.MemberExpr)
			if !ok {
				break
			}
			r = m.Object
		}
		id, ok := r.(*parse.IdentExpr)
		return ok && e.l.cr.Refs[id] == rsym
	}
	for _, w := range cs.Whens {
		if w.Pattern.Others || len(w.Pattern.Values) != 1 {
			continue
		}
		vl, ok := e.l.caseArmLayout(cs.Subject, choiceVariantName(w.Pattern.Values[0]))
		if !ok {
			continue
		}
		rebound := false
		oir.Walk(w.Body, func(m parse.Node) bool {
			switch st := m.(type) {
			case *parse.NameBindStmt:
				if id, ok := st.LHS.(*parse.IdentExpr); ok && e.l.cr.Refs[id] == rsym {
					rebound = true
				}
			case *parse.CompoundAssignStmt:
				if id, ok := st.LHS.(*parse.IdentExpr); ok && e.l.cr.Refs[id] == rsym {
					rebound = true
				}
			}
			return !rebound
		})
		if rebound {
			continue
		}
		oir.Walk(w.Body, func(m parse.Node) bool {
			if x, ok := m.(*parse.MemberExpr); ok && samePath(x.Object) {
				e.narrowF[x] = vl
				return false
			}
			return true
		})
	}
}

// variantField is `s.f` of a union variable narrowed by its case arm: the
// payload field, owned (the read takes its own reference, D-RC-12).
func (e *oirEmitter) variantField(in *oir.Instr, x *parse.MemberExpr, vl variantLayout) {
	j, found := vl.fieldPos(x.Member.Name)
	obj := e.load(in.Args[0].V)
	ut := e.ti[in.Args[0].V]
	if pu := e.presentUnion(in.Args[0].V); pu != nil {
		ut = pu // an `@U` narrowed to present (unionCases)
	}
	if ot := e.l.cr.TypeOf[x.Object]; ot != nil && ot != ut && ot.Kind == check.TkUnion {
		obj = e.narrowBox(in, obj, ut, ot)
		ut = ot
	}
	e.checkDebugTag(in, obj, ut, vl.tag)
	if found && vl.inlineCap(j) != 0 && vl.fieldTypes[j] == "ptr" && e.ll[in.T[0]] == "ptr" {
		// an inline payload field (finding #852 (d)): its slot points at
		// the block (or at a decoded variant's heap List); a borrow reads
		// it in place, an owned read takes a heap copy (variantInlineRead)
		fp := e.l.variantGEP(vl, obj.reg, j)
		r := e.reg()
		e.l.b.EmitLoad(ir.Load{Dst: r, Ty: "ptr", Addr: fp})
		c := vl.inlineCap(j)
		wasBorrowed := e.borrowed[in.T[0]]
		inPlace := e.inlineFieldInPlace(in)
		if wasBorrowed && !inPlace {
			e.refuse("inline-field-borrow") // a borrow (borrows) of a read that is not in place
		}
		e.store(in.T[0], value{reg: e.l.inlineSlotRead(c, r, inPlace), ty: "ptr"})
		return
	}
	if !found || vl.inlineCap(j) != 0 || vl.fieldTypes[j] != e.ll[in.T[0]] {
		e.refuse("variant-field")
	}
	fp := e.l.variantGEP(vl, obj.reg, j)
	r := e.l.loadPayload(vl, fp, j, e.ti[in.T[0]])
	v := value{reg: r, ty: vl.fieldTypes[j]}
	if e.l.debugMode && e.l.cr.NarrowedMembers[x] != nil && (v.ty == "ptr" || isInlineOpt(v.ty)) {
		if !in.Raise {
			e.refuse("variant-option-payload-check-edge")
		}
		e.branchPanic(facts.CheckAssert, e.optionPresent(v).reg, "AssertError: read of an absent Option")
	}
	if !e.borrowed[in.T[0]] {
		e.dup(v, e.ti[in.T[0]])
	}
	e.store(in.T[0], v)
}

// constructResult is `Ok(v)` / `Err(x)` of the Result instance its
// destination types (the old path's lowerVariantConstructor on the
// universe's layouts): a variant box with its tag, the payload in the
// word slot. The call borrows its argument; the box takes its own
// reference to it.
func (e *oirEmitter) constructResult(in *oir.Instr, tag int) {
	l := e.l
	if len(in.T) != 1 || len(in.Pos) != 1 || !resultInst(e.ti[in.T[0]]) {
		e.refuse("result-ctor-form")
	}
	vl, ok := l.resultVariant(e.ti[in.T[0]], tag) // the instance's layout (inst_layout.go)
	if !ok {
		e.refuse("result-ctor-layout")
	}
	pt := e.ti[in.T[0]].Cases[tag].Fields[0].Type
	a := in.Pos[0]
	av := e.load(a)
	v := e.bindStore(a, av, pt, e.llOf(pt)) // a payload is a binding (#2109)
	e.dup(v, pt)
	obj := e.variantTarget(in.T[0], vl)
	e.emit("store %s %d, ptr %s", vl.tagType(), vl.tag, obj)
	fp := l.variantGEP(vl, obj, 0)
	w := coerce(l.b, v, vl.fieldTypes[0])
	l.storePayload(vl, fp, 0, w)
	e.store(in.T[0], value{reg: obj, ty: "ptr"})
}

// resultField is `r.value` / `r.error` of a Result narrowed by its case
// arm: the payload read at the instance's layout, owned (D-RC-12).
func (e *oirEmitter) resultField(in *oir.Instr, vl variantLayout) {
	t := in.T[0]
	obj := e.load(in.Args[0].V)
	e.checkDebugTag(in, obj, e.ti[in.Args[0].V], vl.tag)
	vl, ok := e.l.resultVariant(e.ti[in.Args[0].V], int(vl.tag)) // the instance's layout (inst_layout.go)
	if !ok {
		e.refuse("result-field-instance")
	}
	fp := e.l.variantGEP(vl, obj.reg, 0)
	r := e.l.loadPayload(vl, fp, 0, nil)
	v := value{reg: r, ty: vl.fieldTypes[0]}
	if e.ll[t] != v.ty {
		v = value{reg: coerce(e.l.b, v, e.ll[t]), ty: e.ll[t]}
	}
	if !e.borrowed[t] {
		e.dup(v, e.ti[t])
	}
	e.store(t, v)
}

func (e *oirEmitter) checkDebugTag(in *oir.Instr, obj value, ti *check.TypeInfo, want int64) {
	if !e.l.debugMode || !check.DebugCheckedUnion(ti) || obj.ty != "ptr" {
		return
	}
	if !in.Raise {
		e.refuse("variant-field-check-edge")
	}
	e.branchPanic(facts.CheckAssert, e.optionPresent(obj).reg, "AssertError: missing union value")
	tag, matches := e.l.unionTag(ti, obj.reg), e.reg()
	e.emit("%s = icmp eq i64 %s, %d", matches, tag, want)
	e.branchPanic(facts.CheckAssert, matches, "AssertError: union variant changed before payload read")
}

// sameListResult is the result of a generic callee `f(s: List(T), …)
// return List(T)` (Collections' `sort`) the checker typed over the
// library's List(T) because its argument is a List literal it typed so:
// the List type of that argument once the emitter has typed it (the
// literal's elements' type), the instance the call takes; wait while
// the argument is untyped.
func (e *oirEmitter) sameListResult(call *parse.CallExpr, in *oir.Instr, ti *check.TypeInfo) (*check.TypeInfo, bool) {
	if ti == nil || ti.Kind != check.TkClass || e.l.facadeName(ti) != "List" || len(ti.Params) != 1 || ti.Params[0].Kind != check.TkTypeParam {
		return nil, false
	}
	sym := e.l.calleeSymOf(call)
	if sym == nil || sym.Type == nil || sym.Type.Kind != check.TkFunc || len(sym.Type.Returns) != 1 || len(sym.Type.Params) == 0 || len(in.Pos) == 0 || in.Pos[0] < 0 {
		return nil, false
	}
	p0 := sym.Type.Params[0]
	r := sym.Type.Returns[0]
	same := func(t *check.TypeInfo) bool {
		return t != nil && len(t.Params) == 1 && t.Params[0].Kind == check.TkTypeParam && t.Params[0].ParamName == ti.Params[0].ParamName &&
			(t.Kind == check.TkSequence || (t.Kind == check.TkClass && e.l.facadeName(t) == "List"))
	}
	if !same(p0) || !same(r) {
		return nil, false
	}
	at := e.ti[in.Pos[0]]
	if at == nil {
		return nil, true
	}
	if at.Kind != check.TkSequence || setElemType(at) == nil || hasTypeParam(at) {
		return nil, false
	}
	return at, false
}

// glyphListElem is the glyph enumeration a List type ti holds, or nil.
func glyphListElem(ti *check.TypeInfo) *check.TypeInfo {
	el := ti.Elem
	if el == nil && len(ti.Params) > 0 {
		el = ti.Params[0]
	}
	if el == nil || el.Kind != check.TkEnum || el.EnumGlyphs == nil {
		return nil
	}
	return el
}

// functionYieldsSym reports a generator's symbol.
func functionYieldsSym(sym *check.Symbol) bool {
	fd, ok := sym.Decl.(*parse.FunctionDecl)
	return ok && fd != nil && fd.Yields
}

// methodForm reports a method-form call `v.f(args)` (its receiver not a
// package, a gateway or a type).
func (e *oirEmitter) methodForm(call *parse.CallExpr) bool {
	m, ok := call.Func.(*parse.MemberExpr)
	if !ok {
		return false
	}
	if id, ok := m.Object.(*parse.IdentExpr); ok {
		if s := e.l.cr.Refs[id]; s != nil && (s.Kind == check.SymPackage || s.Kind == check.SymGateway || s.Kind == check.SymType) {
			return false
		}
	}
	return true
}

// typeNones gives a NONE the checker left untyped the type of the
// optional it is bound to: a typed variable it is copied or moved into,
// the parameter of the unit's function it is passed to, the result it
// is returned as. It reports a new type.
func (e *oirEmitter) typeNones() bool {
	changed := false
	var give func(v int, ti *check.TypeInfo)
	give = func(v int, ti *check.TypeInfo) {
		if src, ok := e.ownAt[v]; ok && e.ti[v] == nil && ti != nil {
			give(src, ti) // through a mutable binding's prim:own to its source
			return
		}
		if k, ok := e.emptyAt[v]; ok && e.ti[v] == nil && ti != nil && ti.Kind == k && (!check.IsBounded(ti) || k != check.TkSequence) {
			// (a bounded Set or Map literal of untyped elements: the
			// bounded type, its capacity checked where it is bound)
			if e.setType(v, ti) {
				changed = true
			}
			return
		}
		if lt := e.iterableList(ti); lt != nil && lt != ti && lt.Kind == check.TkSequence {
			if _, ok := e.reboxAt[v]; ok {
				ti = lt // an `Iterable(T)` destination: its List (iterableList)
			}
		}
		if src, ok := e.reboxAt[v]; ok && e.ti[v] == nil && ti != nil && ti.Kind == check.TkSequence && e.rangeSource(src) &&
			concreteTI(setElemType(ti)) && e.llOf(ti) == "ptr" && !e.countedTI(setElemType(ti)) {
			// a range bound to a List (`ys: List(Acc) = 1..10`, an
			// `Iterable(T)` result): its members materialised (reboxRange)
			if e.setType(v, ti) {
				changed = true
			}
			return
		}
		if src, ok := e.reboxAt[v]; ok && e.ti[v] == nil && ti != nil && e.ti[src] != nil &&
			e.llOf(ti) != "" && e.llOf(ti) == e.ll[src] && !e.countedTI(ti) && !e.countedTI(e.ti[src]) {
			if e.setType(v, ti) {
				changed = true
			}
			return
		}
		if e.asTypedAt[v] && e.ti[v] == nil && ti != nil && hasTypeParam(ti) && e.l.instSubst != nil {
			ti = e.l.substInstance(ti, e.l.instSubst, 0)
		}
		if e.asTypedAt[v] && e.ti[v] == nil && ti != nil && check.IsParserClass(ti) && !hasTypeParam(ti) {
			if e.setType(v, ti) {
				changed = true
			}
			return
		}
		if g := e.genericAt[v]; g != nil && e.ti[v] == nil && ti != nil {
			dest := ti
			if dest.Kind == check.TkRef && dest.Elem != nil {
				dest = dest.Elem
			}
			if dest.Kind == check.TkGroup && !hasTypeParam(dest) && len(dest.Params) > 0 {
				if base := e.l.cr.GenericBase(dest); base != nil && (base == g || base == e.l.cr.GenericBase(g)) {
					if e.setType(v, dest) {
						changed = true
					}
					return
				}
			}
		}
		if e.noneAt[v] && e.ti[v] == nil && ti != nil && ti.Kind == check.TkRef {
			if e.setType(v, ti) {
				changed = true
			}
		}
	}
	for bi, b := range e.f.Blocks {
		if !e.reach[bi] {
			continue
		}
		for _, in := range b.Instrs {
			switch {
			case (in.Op == oir.ICopy || in.Op == oir.IMove) && len(in.Args) == 1:
				give(in.Args[0].V, e.ti[in.T[0]])
			case in.Op == oir.IOp && in.Class == oir.CIter && in.What == "coro-yield":
				if ets := e.coroElems(); len(ets) == len(in.Args) {
					for k, a := range in.Args {
						give(a.V, ets[k])
					}
				}
			case in.Op == oir.IOp && in.Class == oir.CUpdate && in.What == "yield" && len(in.Args) == 2 &&
				e.ti[in.Args[0].V] != nil && e.ti[in.Args[0].V].Kind == check.TkSequence && !isPackTI(setElemType(e.ti[in.Args[0].V])):
				// a yielded value: the stream's element type (`yield NONE`
				// of a `yield @Small` generator)
				give(in.Args[1].V, setElemType(e.ti[in.Args[0].V]))
			case in.Op == oir.IOp && in.Class == oir.CUpdate && in.What == "yield" && len(in.Args) > 2 &&
				e.ti[in.Args[0].V] != nil && e.ti[in.Args[0].V].Kind == check.TkSequence && isPackTI(setElemType(e.ti[in.Args[0].V])):
				// a value of `yield a, b`: its part's type (`yield v, NONE`
				// of a `yield Big, @Small` generator)
				parts := setElemType(e.ti[in.Args[0].V]).Returns
				for i, a := range in.Args[1:] {
					if i < len(parts) {
						give(a.V, parts[i])
					}
				}
			case in.Op == oir.IOp && in.Class == oir.CNew && in.What == "construct" &&
				e.ti[in.T[0]] != nil && (e.ti[in.T[0]].Kind == check.TkSequence || e.ti[in.T[0]].Kind == check.TkSet):
				// a List or Set literal's elements: its element type
				// (`List(1, NONE, 3)` of `@Small`)
				for _, a := range in.Args {
					give(a.V, setElemType(e.ti[in.T[0]]))
				}
			case in.Op == oir.IOp && in.Class == oir.CNew && in.What == "construct" &&
				e.ti[in.T[0]] != nil && e.ti[in.T[0]].Kind == check.TkCollection && len(in.Args)%2 == 0:
				// a Map literal's entries, key then value: the Map's key and
				// value types (`Map(1 = FALSE, 2 = NONE)` of `@Boolean`)
				for i := 0; i+1 < len(in.Args); i += 2 {
					give(in.Args[i].V, collKeyType(e.ti[in.T[0]]))
					give(in.Args[i+1].V, collValueType(e.ti[in.T[0]]))
				}
			case in.Op == oir.IOp && in.Class == oir.CNew && in.What == "construct":
				call, ok := in.Src.(*parse.CallExpr)
				gt := e.ti[in.T[0]]
				if ok && gt != nil && gt.Kind == check.TkUnion && len(call.Args) == len(in.Args) && !call.CtorTemplate {
					// a variant's payload fields: their types (`Bag(items =
					// Set(3, 3))` of a BoundedSet field)
					if vl, found := e.l.unionVariantLayout(gt, calleeNameOf(call)); found {
						for i := range call.Args {
							if j, ok := vl.payloadIndex(call, i); ok && j < len(vl.fieldTypeInfos) && vl.fieldTypeInfos[j] != nil && !hasTypeParam(vl.fieldTypeInfos[j]) {
								give(in.Args[i].V, vl.fieldTypeInfos[j])
							}
						}
					}
					continue
				}
				if !ok || gt == nil || (gt.Kind != check.TkGroup && gt.Kind != check.TkClass) || len(call.Args) != len(in.Args) {
					continue
				}
				for i, a := range call.Args {
					give(in.Args[i].V, groupFieldType(gt, a.Name.Name))
				}
			case in.Op == oir.IOp && len(in.Args) == 2 && isEqualityOf(in.Src):
				// `m == Map(k = v)`: an untyped collection literal compared
				// with a typed value takes its type
				a, b := in.Args[0].V, in.Args[1].V
				if at := e.ti[a]; at != nil && isCollKind(at.Kind) {
					give(b, at)
				}
				if bt := e.ti[b]; bt != nil && isCollKind(bt.Kind) {
					give(a, bt)
				}
			case in.Op == oir.IOp && in.Class == oir.CCall:
				call, ok := in.Src.(*parse.CallExpr)
				if !ok {
					continue
				}
				if n := calleeNameOf(call); (n == "append" || n == "prepend" || n == "contains" || n == "insert") && len(in.Pos) >= 1 && len(in.Args) >= 1 && e.methodForm(call) {
					// the method form `xs.append(NONE)`: the receiver is
					// the call's first operand
					if ct := e.ti[in.Args[0].V]; ct != nil && (ct.Kind == check.TkSequence || ct.Kind == check.TkSet) {
						if v := in.Pos[len(in.Pos)-1]; v >= 0 {
							give(v, setElemType(ct))
						}
						continue
					}
				}
				if n := calleeNameOf(call); (n == "append" || n == "prepend" || n == "contains" || n == "insert") && len(in.Pos) >= 2 && in.Pos[0] >= 0 {
					// a List or Set operation's element: the collection's
					// element type (`append(xs, NONE)` of `List(@T)`)
					if ct := e.ti[in.Pos[0]]; ct != nil && (ct.Kind == check.TkSequence || ct.Kind == check.TkSet) {
						if v := in.Pos[len(in.Pos)-1]; v >= 0 {
							give(v, setElemType(ct))
						}
						continue
					}
				}
				if n := calleeNameOf(call); (n == "first_or" || n == "last_or" || n == "single_or") && len(in.Pos) >= 1 && len(in.T) == 1 {
					// the default of a `first_or` / `last_or` / `single_or`
					// (`last_or(items, NONE)` of `List(@Count)`, free or
					// method form): the result's type, its element's `@T`
					if rt := e.ti[in.T[0]]; rt != nil && rt.Kind == check.TkRef {
						if v := in.Pos[len(in.Pos)-1]; v >= 0 {
							give(v, rt)
						}
					}
				}
				if n := calleeNameOf(call); (n == "merge" || n == "intersect" || n == "difference") && (len(in.Pos) == 2 || (len(in.Pos) == 3 && mergeResolveCall(call))) && in.Pos[0] >= 0 && in.Pos[1] >= 0 {
					// a collection combiner's operands share one type (the
					// Map merge's resolver, a third operand, aside: #2291)
					if a, b := e.ti[in.Pos[0]], e.ti[in.Pos[1]]; (a != nil && isCollKind(a.Kind)) || (b != nil && isCollKind(b.Kind)) {
						give(in.Pos[0], b)
						give(in.Pos[1], a)
						continue
					}
					if len(in.T) == 1 && e.ti[in.T[0]] != nil && isCollKind(e.ti[in.T[0]].Kind) {
						// both literals: the result's type (its destination's)
						give(in.Pos[0], e.ti[in.T[0]])
						give(in.Pos[1], e.ti[in.T[0]])
						continue
					}
				}
				if _, ps, _, _, ok := e.gatewayExternCall(call); ok {
					for i, v := range in.Pos {
						if i < len(ps) && v >= 0 {
							give(v, ps[i])
						}
					}
					continue
				}
				if _, ok := call.Func.(*parse.IdentExpr); !ok {
					// a gateway's own bodied function called qualified
					// (`Kernel32.create_event_w(NONE, 0, 0, NONE)` of the
					// Linux platform file) takes its parameters' types too
					mem, isMem := call.Func.(*parse.MemberExpr)
					if !isMem {
						continue
					}
					id, isId := mem.Object.(*parse.IdentExpr)
					if !isId || e.l.cr.Refs[id] == nil || e.l.cr.Refs[id].Kind != check.SymGateway {
						continue
					}
				}
				sym := e.l.calleeSymOf(call)
				if sym == nil || sym.Type == nil || sym.Type.Kind != check.TkFunc {
					continue
				}
				for i, v := range in.Pos {
					if i < len(sym.Type.Params) && v >= 0 {
						give(v, sym.Type.Params[i])
					}
				}
			}
		}
		if b.Term.Tag == oir.TRet && len(b.Term.Xs) == 1 {
			give(b.Term.Xs[0], e.retTI)
		}
		for _, in := range b.Instrs {
			if in.Op == oir.IOp && in.Class == oir.CPrim && in.What == "ret-make" && len(in.Args) == 1 {
				give(in.Args[0].V, e.resultTI(in.Res))
			}
		}
	}
	return changed
}

// uses counts the instructions (drops aside) and terminators that read v.
func (e *oirEmitter) uses(v int) int {
	n := 0
	for bi, b := range e.f.Blocks {
		if !e.reach[bi] {
			continue
		}
		for _, in := range b.Instrs {
			if in.Op == oir.IDrop {
				continue
			}
			for _, a := range in.Args {
				if a.V == v {
					n++
				}
			}
		}
		switch b.Term.Tag {
		case oir.TCbr, oir.TSwitch:
			if b.Term.X == v {
				n++
			}
		case oir.TRet:
			for _, x := range b.Term.Xs {
				if x == v {
					n++
				}
			}
		}
	}
	return n
}

// plainIntegral: an unbounded integer type the emitter carries on the
// 64-bit word as Integral (integralTI); a word type (read unsigned) and a
// 128-bit one keep their own type.
func plainIntegral(ti *check.TypeInfo) bool {
	return ti != nil && (ti.Kind == check.TkIntegral || ti.Kind == check.TkCountable) && !check.IsWord(ti) && !check.IsWide(ti)
}

// ---- nested functions (§11.6) ---------------------------------------------

// oirNest is a nested function's captures: the enclosing functions'
// variables it reads (oir.Builder.Captures), in its environment's order,
// and their types.
type oirNest struct {
	caps []string
	ti   map[string]*check.TypeInfo
}

// capType is the type of this function's variable name, for a nested
// function that captures it.
func (e *oirEmitter) capType(name string) *check.TypeInfo {
	for v, x := range e.f.Vars {
		if x.Name == name && e.ti[v] != nil {
			return e.ti[v]
		}
	}
	return nil
}

// nestedFn is the nested function sym names, or nil.
func (e *oirEmitter) nestedFn(sym *check.Symbol) *parse.FunctionDecl {
	if sym == nil || sym.Kind != check.SymFunction {
		return nil
	}
	fd, ok := sym.Decl.(*parse.FunctionDecl)
	if !ok || e.l.oirBuilder().Enclosing(fd) == nil {
		return nil
	}
	return fd
}

// nestedName is the emitted name of the nested function fd: its
// enclosing function's, dotted (oirEmitNested).
func (e *oirEmitter) nestedName(fd *parse.FunctionDecl) string {
	en, ok := e.l.oirNestName[e.l.oirBuilder().Enclosing(fd)]
	if !ok {
		e.refuse("nested-enclosing-name")
	}
	return en + "." + fd.Name.Name
}

// nestedSlots reserves, in the entry block, the environment of every
// call of a nested function this function makes and the environment and
// closure record of every nested function it passes as a value (the
// call it is passed to reads its captures, the builder's captureReads).
func (e *oirEmitter) nestedSlots() {
	e.envFor = map[*oir.Instr]string{}
	e.cloFor = map[*oir.Instr]string{}
	e.cloUse = map[*oir.Instr]*oir.Instr{}
	k := 0
	for bi, b := range e.f.Blocks {
		if !e.reach[bi] {
			continue
		}
		for ii, in := range b.Instrs {
			var fd *parse.FunctionDecl
			switch {
			case in.Op == oir.IOp && in.Class == oir.CCall:
				if call, ok := in.Src.(*parse.CallExpr); ok {
					fd = e.nestedFn(e.l.calleeSymOf(call))
				}
			case in.Op == oir.IConst:
				if id, ok := in.Src.(*parse.IdentExpr); ok {
					if fd = e.nestedFn(e.l.cr.Refs[id]); fd != nil {
						use := e.valueUse(b, ii, in.T[0])
						if use == nil {
							e.refuse("nested-value-use")
						}
						e.cloUse[in] = use
						clo := fmt.Sprintf("%%o.clo%d", k)
						e.emit("%s = alloca { ptr, ptr }", clo)
						e.cloFor[in] = clo
					}
				}
			}
			if fd == nil {
				continue
			}
			if n := len(e.l.oirBuilder().Captures(fd)); n > 0 {
				env := fmt.Sprintf("%%o.env%d", k)
				e.emit("%s = alloca [%d x ptr]", env, n)
				e.envFor[in] = env
			}
			k++
		}
	}
}

// valueUse is the call in b after ii that takes the function value v
// (a nested function passed to it); nil when v has any other use first.
func (e *oirEmitter) valueUse(b *oir.Block, ii, v int) *oir.Instr {
	for _, in := range b.Instrs[ii+1:] {
		for _, a := range in.Args {
			if a.V != v {
				continue
			}
			if in.Op == oir.IOp && (in.Class == oir.CCall || in.Class == oir.CCallInd) {
				return in
			}
			return nil
		}
	}
	return nil
}

// nestedEnv fills the environment env of the nested function fd at the
// instruction use, which reads fd's captures (the builder's
// captureReads): each slot holds the address of the variable's slot, so
// fd reads the value the variable holds when it is called (R-11-NEST-6).
// A call that also lends a variable fd captures is refused (the lent
// place changes under the call). The checker already rejects that
// capture (R-11-NEST-7: a `mutable` binding, the only kind that can be
// lent, is never captured), so a loan of another variable passed
// alongside is the valid case R-00-MUTABLE-13 names (finding #2268): the
// captured slots and the lent slot are distinct.
func (e *oirEmitter) nestedEnv(fd *parse.FunctionDecl, use *oir.Instr, env string) string {
	caps := e.l.oirBuilder().Captures(fd)
	if len(caps) == 0 {
		return "null"
	}
	if use == nil || env == "" {
		e.refuse("nested-env")
	}
	for _, a := range use.Args {
		if a.M != oir.Loan {
			continue
		}
		for _, name := range caps {
			if e.f.Vars[a.V].Name == name {
				e.refuse("nested-capture-loan")
			}
		}
	}
	for i, name := range caps {
		src := ""
		for _, a := range use.Args {
			if e.f.Vars[a.V].Name == name && e.slot[a.V] != "" {
				src = e.slot[a.V]
			}
		}
		if src == "" {
			e.refuse("nested-capture-%s", name)
		}
		sp := e.reg()
		e.emit("%s = getelementptr "+pInb+" [%d x ptr], ptr %s, i64 0, i64 %d", sp, len(caps), env, i)
		e.emit("store ptr %s, ptr %s", src, sp)
	}
	return env
}

// nestedClosure is a nested function fd in value position: its closure
// record `{ code, env }` on this frame (closure.go; nested functions are
// downward-only, R-11-NEST-2), the environment filled from the call it is
// passed to. A function whose own signature differs from the function
// type's ABI (an `Integral` carried at 128 bits) is refused: its record
// would need the thunk of a top-level one.
func (e *oirEmitter) nestedClosure(in *oir.Instr, fd *parse.FunctionDecl) {
	sym := e.l.symOf(fd)
	if sym == nil || sym.Type == nil {
		e.refuse("nested-value-type")
	}
	ir1, in1 := funcOwnLLVM(sym.Type)
	ir2, in2 := funcTypeLLVM(sym.Type)
	if ir1 != ir2 || strings.Join(in1, ",") != strings.Join(in2, ",") || e.ll[in.T[0]] != "ptr" {
		e.refuse("nested-value-abi")
	}
	env := e.nestedEnv(fd, e.cloUse[in], e.envFor[in])
	clo := e.cloFor[in]
	e.emit("store ptr %s, ptr %s", e.nestedName(fd), clo)
	ep := e.reg()
	e.emit("%s = getelementptr "+pInb+" { ptr, ptr }, ptr %s, i32 0, i32 1", ep, clo)
	e.emit("store ptr %s, ptr %s", env, ep)
	e.store(in.T[0], value{reg: clo, ty: "ptr"})
}

// ---- generators (R-11-YIELD) ------------------------------------------------

// yieldList is the List a generator returns: of the type it yields.
func (e *oirEmitter) yieldList() *check.TypeInfo {
	if e.yieldTI != nil {
		return e.yieldTI
	}
	sym := e.l.cr.Symbols[e.fd]
	if e.fd.Yields && yieldsTuples(e.fd) && sym != nil && sym.Type != nil && len(sym.Type.Returns) > 1 {
		// `yield a, b` (R-11-YIELD-2): a List of packs (lowerYield's
		// stream), each pack a raw seq of the values' cells
		rets := make([]*check.TypeInfo, len(sym.Type.Returns))
		for i, rt := range sym.Type.Returns {
			if e.l.instSubst != nil && rt != nil {
				rt = e.l.substInstance(rt, e.l.instSubst, 0)
			}
			if rt == nil || mentionsTypeParam(rt) || !packPartLL(e.llOf(rt)) {
				e.refuse("yield-pack-type")
			}
			rets[i] = rt
		}
		e.yieldTI = e.iterListOf(e.l.packTI(rets))
		return e.yieldTI
	}
	if !e.fd.Yields || sym == nil || sym.Type == nil || len(sym.Type.Returns) != 1 || sym.Type.Returns[0] == nil || yieldsTuples(e.fd) {
		e.refuse("yield-type")
	}
	e.yieldTI = e.iterListOf(sym.Type.Returns[0])
	return e.yieldTI
}

// packTI is the element type of a stream of `yield a, b` packs of the
// given parts (one per shape, so equal streams share it).
func (l *lowerer) packTI(parts []*check.TypeInfo) *check.TypeInfo {
	key := ""
	for _, p := range parts {
		key += fmt.Sprintf("%p,", p)
	}
	if l.packTIs == nil {
		l.packTIs = map[string]*check.TypeInfo{}
	}
	if ti, ok := l.packTIs[key]; ok {
		return ti
	}
	ti := &check.TypeInfo{Kind: check.TkResults, Returns: parts}
	l.packTIs[key] = ti
	return ti
}

// packPartLL: a pack part both paths keep in its word cell alike: a word,
// a pointer or a binary64 by bits, or the box of a 128-bit value, an
// optional scalar or a range value (slotEncode / slotDecode, lowerYield's
// toSlotForm; the pack's descriptor gives the box back, slotOwns)
func packPartLL(ll string) bool {
	switch ll {
	case "i64", "i1", "i8", "i32", "double", "ptr", "i128":
		return true
	}
	return isInlineOpt(ll) || ir.IsRangeRep(ll)
}

// isPackTI reports a pack of a `yield a, b` stream (packTI).
func isPackTI(ti *check.TypeInfo) bool {
	return ti != nil && ti.Kind == check.TkResults && len(ti.Returns) > 0 && len(ti.Params) == 0
}

// yieldAccumulator is the generator's List, empty, with the descriptor of
// its element type (the old path's entry).
func (e *oirEmitter) yieldAccumulator(in *oir.Instr) {
	et := setElemType(e.ti[in.T[0]])
	r := e.reg()
	if isPackTI(et) {
		// a stream of packs (lowerYield): its descriptor frees the packs
		d := e.l.packStreamDescriptor(et.Returns)
		if d == "" {
			e.refuse("yield-pack-descriptor")
		}
		e.l.emitSeqNewDesc(r, d)
		e.store(in.T[0], value{reg: r, ty: "ptr"})
		return
	}
	e.l.emitSeqNewDesc(r, e.l.collDescriptorOf(check.TkSequence, et))
	e.store(in.T[0], value{reg: r, ty: "ptr"})
}

// yield appends the yielded value to the accumulator, which is the
// generator's own (no other holder until it is returned): in place. The
// value is borrowed; its slot takes its own reference. `yield from xs`
// appends each element of the List xs, each taking its reference.
func (e *oirEmitter) yield(in *oir.Instr) {
	l := e.l
	acc := in.Args[0].V
	lt := e.ti[acc]
	et := setElemType(lt)
	// what one branch appends to the List xs (a register it may update
	// in place)
	var each func(xs string)
	var sel *check.TypeInfo
	if in.What == "yield" && isPackTI(et) {
		// `yield a, b`: a fresh pack of the values' cells (each counted
		// part its own reference, the values being borrowed), owned by
		// the stream's slot
		if len(in.Args) != 1+len(et.Returns) {
			e.refuse("yield-pack-form")
		}
		var checked []value
		if l.debugMode {
			checked = make([]value, len(et.Returns))
			for i, a := range in.Args[1:] {
				checked[i] = e.load(a.V)
				e.checkDebugScalarBinding(a.V, checked[i], et.Returns[i])
			}
		}
		pk := e.reg()
		l.emitSeqNewRaw(pk)
		for i, a := range in.Args[1:] {
			pt := et.Returns[i]
			var part value
			if checked != nil {
				part = checked[i]
			} else {
				part = e.load(a.V)
			}
			v := e.fit(part, e.ti[a.V], pt, e.llOf(pt))
			if v.ty == "i64" && e.ti[a.V] != pt {
				l.emitNarrowCheck(pt, v)
			}
			if l.slotOwns(pt) {
				e.dup(v, pt)
			}
			l.emitRTCall("void @brava_rt_seq_append(ptr %s, i64 %s)", pk, slotEncode(l.b, v))
		}
		cell := e.reg()
		e.emit("%s = ptrtoint ptr %s to i64", cell, pk)
		each = func(xs string) {
			l.emitRTCall("void @brava_rt_seq_append(ptr %s, i64 %s)", xs, cell)
		}
	} else if in.What == "yield" {
		if len(in.Args) != 2 {
			e.refuse("yield-form")
		}
		ev := e.checkedYieldValue(in.Args[1].V, et)
		each = func(xs string) {
			// the cell's own reference, given back if the append raises
			e.dup(ev, et)
			cell := slotEncode(l.b, ev)
			e.p6Own(func() { e.drop(ev, et) })
			l.emitRTCall("void @brava_rt_seq_append(ptr %s, i64 %s)", xs, cell)
			e.p6OwnEnd()
		}
	} else if ys, ok := in.Src.(*parse.YieldFromStmt); ok && l.rangeElemOf(ys.Iter) != nil {
		// `yield from a..b` (R-11-YIELD-4, -6: any Iterable): each member
		// of the range value, ascending, appended as `yield` appends a
		// value (a scalar: no reference to take); an empty range yields
		// nothing (finding #1275)
		elem := l.rangeElemOf(ys.Iter)
		sv := e.load(in.Args[1].V)
		if !ir.IsRangeRep(sv.ty) {
			e.refuse("yield-from-range-%s", sv.ty)
		}
		p := l.splitRange(sv, elem)
		if p.bty != "i64" {
			e.refuse("yield-from-wide-range")
		}
		le := "sle"
		if p.unsigned {
			le = "ule"
		}
		each = func(xs string) {
			pre := l.b.Block.Label
			head, latch, done := l.b.FreshLabel("o.yrhead"), l.b.FreshLabel("o.yrlatch"), l.b.FreshLabel("o.yrend")
			c := e.reg()
			e.emit("%s = icmp %s i64 %s, %s", c, le, p.lo, p.hi)
			e.emit("br i1 %s, label %%%s, label %%%s", c, head, done)
			l.b.StartBlock(head)
			i, nx := e.reg(), e.reg()
			e.emit("%s = phi i64 [ %s, %%%s ], [ %s, %%%s ]", i, p.lo, pre, nx, latch)
			word := value{reg: i, ty: "i64"}
			e.checkDebugScalarValue(word, elem, et)
			ev := e.fit(word, elem, et, e.llOf(et))
			if ev.ty == "i64" && elem != et {
				l.emitNarrowCheck(et, ev)
			}
			l.emitRTCall("void @brava_rt_seq_append(ptr %s, i64 %s)", xs, slotEncode(l.b, ev))
			e.emit("br label %%%s", latch)
			l.b.StartBlock(latch)
			last := e.reg()
			e.emit("%s = icmp eq i64 %s, %s", last, i, p.hi)
			e.emit("%s = add i64 %s, 1", nx, i)
			e.emit("br i1 %s, label %%%s, label %%%s", last, done, head)
			l.b.StartBlock(done)
		}
	} else {
		src := in.Args[1].V
		st := e.ti[src]
		if st == nil || st.Kind != check.TkSequence || e.llOf(st) != "ptr" {
			e.refuse("yield-from-%s", typeName(st))
		}
		sel = setElemType(st)
		bothStr := seqByContent(sel) && seqByContent(et) // Lists (Strings) of word elements
		if sel != et && (sel == nil || ((e.countedTI(sel) || e.countedTI(et)) && !bothStr) || e.llOf(sel) != e.llOf(et) || sel.Kind != et.Kind) {
			e.refuse("yield-from-elem")
		}
		if sel == et {
			// the accumulator followed by the source's elements: a new
			// List (the List `&`, concatV: each slot its own reference),
			// the old accumulator given back. One call, no loop in the
			// frame: an element loop inside the in-place test crossed a
			// join with the accumulator's register (W3 follows a
			// reference through a join only by its slot)
			cur := e.load(acc)
			r := e.concatV(cur, e.load(src), lt, st)
			e.drop(cur, lt)
			e.store(in.T[0], r)
			return
		}
		sv := e.load(src)
		n := l.seqCount(sv.reg)
		each = func(xs string) {
			pre := l.b.Block.Label
			head, body, latch, done := l.b.FreshLabel("o.yfhead"), l.b.FreshLabel("o.yfbody"), l.b.FreshLabel("o.yflatch"), l.b.FreshLabel("o.yfend")
			e.emit("br label %%%s", head)
			l.b.StartBlock(head)
			i, nx := e.reg(), e.reg()
			e.emit("%s = phi i64 [ 0, %%%s ], [ %s, %%%s ]", i, pre, nx, latch)
			c := e.reg()
			e.emit("%s = icmp slt i64 %s, %s", c, i, n)
			e.emit("br i1 %s, label %%%s, label %%%s", c, body, done)
			l.b.StartBlock(body)
			w := l.seqAt(sv.reg, i)
			ev := slotDecode(l.b, w, e.llOf(et))
			e.checkDebugScalarValue(ev, sel, et)
			if ev.ty == "i64" && sel != et {
				l.emitNarrowCheck(et, ev)
			}
			e.dup(ev, et)
			e.p6Own(func() { e.drop(ev, et) })
			l.emitRTCall("void @brava_rt_seq_append(ptr %s, i64 %s)", xs, w)
			e.p6OwnEnd()
			e.emit("br label %%%s", latch)
			l.b.StartBlock(latch)
			e.emit("%s = add i64 %s, 1", nx, i)
			e.emit("br label %%%s", head)
			l.b.StartBlock(done)
		}
	}
	// D-RC-4: the accumulator is updated in place when it is its value's
	// sole holder (always, until it is returned), tested at run time as
	// every in-place update is; else into a copy that replaces it
	l.ensureStoreHelpers()
	cur := e.load(acc)
	u := e.reg()
	e.emit("%s = call i1 @brava_store_unique(ptr %s)", u, cur.reg)
	inL, cpL, jn := l.b.FreshLabel("o.yinplace"), l.b.FreshLabel("o.ycopy"), l.b.FreshLabel("o.yielded")
	e.emit("br i1 %s, label %%%s, label %%%s", u, inL, cpL)
	l.b.StartBlock(inL)
	each(cur.reg)
	e.store(in.T[0], cur)
	e.emit("br label %%%s", jn)
	l.b.StartBlock(cpL)
	cur = e.load(acc) // this path's own read of the slot
	cp := e.l.emitCollCloneTI(cur, lt)
	e.drop(cur, lt)
	// the copy is the accumulator's before an append may raise: the
	// panic edge (which consumed nothing, W3) drops it, not the old List
	e.store(acc, cp)
	each(cp.reg)
	e.store(in.T[0], cp)
	e.emit("br label %%%s", jn)
	l.b.StartBlock(jn)
}

// narrowRead is a read of a union variable inside the `case` arm that
// narrowed it to one of its member types (§5.4, the builder's `narrow`
// projection): the member's payload in its variant box (the layout
// inject builds), owned (D-RC-12).
func (e *oirEmitter) narrowRead(in *oir.Instr) {
	l := e.l
	a, t := in.Args[0].V, in.T[0]
	ut := e.ti[a]
	x := in.Src.(*parse.IdentExpr)
	nt := l.cr.TypeOf[x]
	if ut != nil && ut.Kind == check.TkRef && ut.Elem != nil && ut.Elem.Kind == check.TkUnion && e.llOf(ut.Elem) == "ptr" {
		// an `@U` the arm reads present (its `?` test before the `case`):
		// the union's box (NONE is null)
		ut = ut.Elem
	}
	if ut == nil || ut.Kind != check.TkUnion || e.ll[a] != "ptr" {
		e.refuse("narrow-of-%s", typeName(ut))
	}
	tag := -1
	for i, c := range ut.Cases {
		if c.Type != nil && c.Type == nt {
			tag = i
		}
	}
	obj := e.load(a)
	if tag < 0 {
		// a member of a member union (`when Shape` then `when Circle` of
		// a `Shape | Text`): the inner union's box, then its member
		p := memberPath(ut, nt, 0)
		if len(p) < 2 {
			e.refuse("narrow-member")
		}
		inner := ut
		for _, k := range p[:len(p)-1] {
			inner = inner.Cases[k].Type
		}
		obj = e.narrowBox(in, obj, ut, inner)
		ut, tag = inner, p[len(p)-1]
	}
	un := check.DisplayName(l.cr, ut)
	var vl variantLayout
	found := false
	for _, cand := range l.variantLayouts {
		if cand.member && cand.unionName == un && cand.tag == int64(tag) {
			vl, found = cand, true
			break
		}
	}
	if !found || !vl.counted || len(vl.fieldTypes) != 1 || vl.inlineCap(0) != 0 {
		e.refuse("narrow-layout")
	}
	e.checkDebugTag(in, obj, ut, int64(tag))
	fp := e.l.variantGEP(vl, obj.reg, 0)
	r := e.l.loadPayload(vl, fp, 0, nil)
	v := e.fit(value{reg: r, ty: vl.fieldTypes[0]}, nt, e.ti[t], e.ll[t])
	e.dup(v, e.ti[t])
	e.store(t, v)
}

// fieldless: a group or class whose declaration names no field (a
// generic one over concrete arguments included), no channel end and no
// collection class: it has no layout, and the old path represents its
// value as an empty object outside the counts (holdsEnds is false for
// it; finding #976 records that it is never freed). A Releasable one is
// linear like every Releasable object (R-00-RC-9): moved and borrowed,
// its drop refused (P6).
func (e *oirEmitter) fieldless(ti *check.TypeInfo) bool {
	return ti != nil && (ti.Kind == check.TkClass || ti.Kind == check.TkGroup) && len(ti.Fields) == 0 &&
		!hasTypeParam(ti) && e.l.chanEndSide(ti) < 0 && !e.l.holdsEnds(ti, 0) &&
		e.l.facadeName(ti) == "" && e.l.declaresNoField(ti)
}

func debugStack() {
	b := make([]byte, 4096)
	n := runtime.Stack(b, false)
	os.Stderr.Write(b[:n])
}

// methodMeasure: `xs.count()` written as a
// method of a collection or String value with no function of that name
// for it (the universe's measure in method form, R-07-COLL-3): the same
// measure as `count(xs)`.
func (e *oirEmitter) methodMeasure(call *parse.CallExpr) bool {
	m, ok := call.Func.(*parse.MemberExpr)
	if !ok || len(call.Args) != 0 || e.l.cr.MethodOverload[call] != nil || e.l.cr.Overload[call] != nil {
		return false
	}
	if m.Member.Name != "count" {
		return false
	}
	if id, ok := m.Object.(*parse.IdentExpr); ok {
		if sym := e.l.cr.Refs[id]; sym != nil && (sym.Kind == check.SymPackage || sym.Kind == check.SymType) {
			return false
		}
	}
	if isYieldCall(e.l.cr, m.Object) {
		// `gen().count()`: the count of the List of the values the
		// generator yields (its call's value), as `count(gen())` counts
		// it
		return true
	}
	ot := e.l.cr.TypeOf[m.Object]
	if ot == nil || ot.Kind == check.TkBad {
		ot = e.l.cr.ExprTypes[m.Object] // a step of a chain
	}
	if ot == nil {
		return false
	}
	switch check.AsList(ot).Kind {
	case check.TkSequence, check.TkSet, check.TkCollection:
		return true
	}
	// an `Iterable(T)` value: the List it accumulates (iterableList), as
	// the checker types `it.count()`
	return check.IsIterableContract(e.l.cr, ot)
}

// deltaLiterals records each literal operand (possibly negated) of a
// binary operation whose other side is a delta value: lowerBinary lowers
// it at the delta's scale (deltaContextFor, tryDeltaLiteralConvert), the
// emitter types it as that delta.
func (e *oirEmitter) deltaLiterals() {
	e.deltaLit = map[parse.Expr]*check.TypeInfo{}
	oir.Walk(e.fd, func(n parse.Node) bool {
		if call, isCall := n.(*parse.CallExpr); isCall {
			e.modularCallLiterals(call)
			return true
		}
		x, ok := n.(*parse.BinaryExpr)
		if !ok {
			return true
		}
		ctx := e.l.deltaContextFor(x.Left, x.Right)
		if ctx == nil {
			ctx = e.modularAmountContext(x.Left)
		}
		if ctx == nil {
			ctx = e.modularAmountContext(x.Right)
		}
		if ctx == nil {
			return true
		}
		for _, op := range []parse.Expr{x.Left, x.Right} {
			if u, ok := op.(*parse.UnaryExpr); ok && u.Op == scan.MINUS {
				op = u.X
			}
			switch op.(type) {
			case *parse.IntLiteral, *parse.RealLiteral:
				if _, seen := e.deltaLit[op]; !seen {
					e.deltaLit[op] = ctx
				}
			}
		}
		return true
	})
}

// witnessUse: the instruction reads its type-witness operands as types
// (`Discrete.val(T, n)`, valV).
func (e *oirEmitter) witnessUse(in *oir.Instr) bool {
	if in.Op != oir.IOp || in.Class != oir.CCall {
		return false
	}
	call, ok := in.Src.(*parse.CallExpr)
	return ok && (isValCallee(call.Func) || isTryValCallee(call.Func) || isDiscreteParseCallee(e.l, call)) &&
		len(call.Args) == 2 && len(in.Pos) == 2 && e.witness[in.Pos[0]] != nil
}

// isDiscreteParseCallee: `Discrete.parse` / `try_parse` (or the bare
// names not bound to a function of the program's with a body), as
// lowerParseCall recognises them; the second result says try_parse.
func isDiscreteParseCallee(l *lowerer, call *parse.CallExpr) bool {
	name := ""
	switch f := call.Func.(type) {
	case *parse.MemberExpr:
		obj, ok := f.Object.(*parse.IdentExpr)
		if !ok || obj.Name.Name != "Discrete" {
			return false
		}
		name = f.Member.Name
	case *parse.IdentExpr:
		name = f.Name.Name
		if sym := l.cr.Refs[f]; sym != nil {
			if fd, ok := sym.Decl.(*parse.FunctionDecl); ok && fd != nil && fd.Body != nil {
				return false
			}
		}
	default:
		return false
	}
	return name == "parse" || name == "try_parse"
}

func isTryParse(call *parse.CallExpr) bool {
	switch f := call.Func.(type) {
	case *parse.MemberExpr:
		return f.Member.Name == "try_parse"
	case *parse.IdentExpr:
		return f.Name.Name == "try_parse"
	}
	return false
}

// stringOpsConstant: StringOps's line endings (CRLF, NEWLINE), bare after
// `use StringOps` or qualified: the text
// of each (stringOpsText), a static String like every literal.
func (e *oirEmitter) stringOpsConstant(src parse.Node) (string, bool) {
	name := ""
	switch x := src.(type) {
	case *parse.IdentExpr:
		if sym := e.l.cr.Refs[x]; sym == nil || !check.IsPackageMember(sym, "StringOps") {
			return "", false
		}
		name = x.Name.Name
	case *parse.MemberExpr:
		obj, ok := x.Object.(*parse.IdentExpr)
		if !ok || obj.Name.Name != "StringOps" {
			return "", false
		}
		if sym := e.l.cr.Refs[obj]; sym == nil || sym.Kind != check.SymPackage {
			return "", false
		}
		name = x.Member.Name
	default:
		return "", false
	}
	text, ok := stringOpsText[name]
	return text, ok
}

// discreteCountUse: `count(T)` / `Discrete.count(T)` of a discrete type
// (lowerDiscreteCountCall): the number of T's members, static; the type
// has no value.
func (e *oirEmitter) discreteCountUse(in *oir.Instr) bool {
	if in.Op != oir.IOp || in.Class != oir.CCall {
		return false
	}
	call, ok := in.Src.(*parse.CallExpr)
	return ok && isDiscreteCountCall(e.l, call)
}

func isDiscreteCountCall(l *lowerer, call *parse.CallExpr) bool {
	if len(call.Args) != 1 {
		return false
	}
	switch f := call.Func.(type) {
	case *parse.IdentExpr:
		if f.Name.Name != "count" {
			return false
		}
	case *parse.MemberExpr:
		obj, ok := f.Object.(*parse.IdentExpr)
		if !ok || obj.Name.Name != "Discrete" || f.Member.Name != "count" {
			return false
		}
	default:
		return false
	}
	id, ok := call.Args[0].Value.(*parse.IdentExpr)
	if !ok {
		return false
	}
	sym := l.cr.Refs[id]
	return sym != nil && sym.Kind == check.SymType && sym.Type != nil
}

// typeParamArg: the type v names is the argument of a type parameter of
// the callee (`find_first(Index, items, x)`, R-11-TYPEPARAM-1): the call
// instantiates by it, and its slot carries no value (the old path passes
// a null witness, lowerIdent's SymType arm).
func (e *oirEmitter) typeParamArg(in *oir.Instr, v int) bool {
	if in.Op != oir.IOp || in.Class != oir.CCall {
		return false
	}
	call, ok := in.Src.(*parse.CallExpr)
	if !ok || len(in.Pos) != len(call.Args) {
		return false
	}
	sym := e.l.calleeSymOf(call)
	if sym == nil {
		return false
	}
	fd, ok := sym.Decl.(*parse.FunctionDecl)
	if !ok || fd == nil {
		return false
	}
	for i, p := range in.Pos {
		if p == v && i < len(fd.Params) {
			// a type is no value: the checker admits it only where the
			// parameter introduces a type parameter
			return true
		}
	}
	return false
}

// roundToUse: the type v names is Math.round's `to = T` (R-02-CONV-8):
// the call reads the type, it has no value.
func (e *oirEmitter) roundToUse(in *oir.Instr, v int) bool {
	if in.Op != oir.IOp || in.Class != oir.CCall {
		return false
	}
	call, ok := in.Src.(*parse.CallExpr)
	if !ok || !e.l.isMathRoundCallee(call) || len(in.Pos) != len(call.Args) {
		return false
	}
	for i, a := range call.Args {
		if a.Name.Name == "to" && in.Pos[i] == v {
			return true
		}
	}
	return false
}

// glyphUse: `member_of(Glyphs)` / `boundary_of(Glyphs)` of Parse with the
// glyph type as its only argument (R-17-PARSE-7): the type names the
// intervals the compiler knows (lowerParseGlyphCall), it has no value.
func (e *oirEmitter) glyphUse(in *oir.Instr) bool {
	if in.Op != oir.IOp || in.Class != oir.CCall {
		return false
	}
	call, ok := in.Src.(*parse.CallExpr)
	if !ok || len(call.Args) != 1 || len(in.Pos) != 1 || e.witness[in.Pos[0]] == nil {
		return false
	}
	if m, isM := call.Func.(*parse.MemberExpr); isM && m.Member.Name == "member_of" && e.pkgQualified(m) == "" && len(in.Args) >= 1 &&
		e.ll[in.Args[0].V] == "ptr" && check.IsParserClass(e.ti[in.Args[0].V]) {
		// the chained `p.member_of(Glyphs)` (lowerParseGlyphCall's
		// operands: the receiver, then the type)
		ti := check.GlyphClassType(e.l.cr, call.Args[0].Value)
		return ti != nil && ti.Kind == check.TkChar
	}
	id, ok := call.Func.(*parse.IdentExpr)
	if !ok || (id.Name.Name != "member_of" && id.Name.Name != "boundary_of") {
		return false
	}
	if sym := e.l.cr.Refs[id]; sym != nil {
		if fd, ok := sym.Decl.(*parse.FunctionDecl); ok && fd.Body != nil && e.l.oirAuto.unit[fd] {
			return false // the program's own function
		}
	}
	ti := check.GlyphClassType(e.l.cr, call.Args[0].Value)
	return ti != nil && ti.Kind == check.TkChar
}

// presentObject is T of an `@T` whose T is a group or class (its present
// value is the object's pointer), else nil.
func presentObject(ti *check.TypeInfo) *check.TypeInfo {
	if ti != nil && ti.Kind == check.TkRef && ti.Elem != nil && (ti.Elem.Kind == check.TkGroup || ti.Elem.Kind == check.TkClass) {
		return ti.Elem
	}
	return nil
}

// boundedInlineWhy keeps on the old path a function the old path gives a
// frame block (R-17-BOUNDED-2, R-14-NOALLOC-3: creating, copying and
// growing a bounded value never allocates): a local the lowerer stores
// inline (inlineEligible, the old path's own decision per variable), and
// a `mutable` bounded parameter, whose slot may hold a caller's block
// that the old path grows in place (mutParamInPlace). Every other
// bounded value is its counterpart's heap value, counted and released
// like it (llOf), its growth checked against the capacity (the "bounded"
// check, emitBoundedCheck).
func (e *oirEmitter) boundedInlineWhy() string {
	l := e.l
	for _, p := range e.fd.Params {
		if p.From {
			if sym := l.cr.Symbols[e.fd]; sym != nil && sym.Type != nil {
				for i, q := range e.fd.Params {
					if q == p && i < len(sym.Type.Params) && check.IsBounded(sym.Type.Params[i]) {
						return "bounded-loan-param"
					}
				}
			}
		}
	}
	why := ""
	inline := func(name parse.Ident, sym *check.Symbol) {
		if why != "" || sym == nil || !check.IsBounded(sym.Type) {
			return
		}
		why = e.frameCandidate(name, sym) // a BoundedList local: a frame block (oir_frame.go)
	}
	oir.Walk(e.fd, func(n parse.Node) bool {
		switch st := n.(type) {
		case *parse.NestedFuncStmt:
			return false // its locals are its own (never inline: curNested)
		case *parse.TypedVarDecl:
			if endTypeSide(st.Typ) < 0 {
				inline(st.Name, l.localDeclSym(st))
			}
		case *parse.MutableVarDecl:
			if endTypeSide(st.Typ) < 0 {
				inline(st.Name, l.cr.Symbols[st])
			}
		case *parse.DestructureStmt:
			for i, name := range st.Names {
				if i < len(st.Types) && st.Types[i] != nil && name.Name != "_" {
					inline(name, l.destructureDeclSym(st, name.Name))
				}
			}
		}
		return why == ""
	})
	return why
}

// defWhy describes v's defining instructions (OIR_WHY diagnostics).
func (e *oirEmitter) defWhy(v int) string {
	var out []string
	for _, b := range e.f.Blocks {
		for _, in := range b.Instrs {
			for _, t := range in.T {
				if t == v {
					d := fmt.Sprintf("%v/%s/%s", in.Op, in.What, nodeName(in.Src))
					if c, ok := in.Src.(*parse.CallExpr); ok {
						d += ":" + calleeNameOf(c)
					}
					if x, ok := in.Src.(parse.Expr); ok {
						d += fmt.Sprintf(" [TypeOf %s ExprTypes %s]", check.DisplayName(e.l.cr, e.l.cr.TypeOf[x]), check.DisplayName(e.l.cr, e.l.cr.ExprTypes[x]))
					}
					out = append(out, d)
				}
			}
		}
	}
	return strings.Join(out, ",")
}

// literalReceiver: an attribute's receiver is an enumeration literal or a
// constant (`Monday'name`, `Eff'code`), not a value of the frame.
func (e *oirEmitter) literalReceiver(x *parse.AttrExpr) bool {
	if x.Attr.Name == "name" && check.InlineVariantName(e.l.cr, x.X) != "" {
		return true
	}
	id, ok := x.X.(*parse.IdentExpr)
	if !ok {
		return false
	}
	sym := e.l.cr.Refs[id]
	return sym != nil && sym.Kind == check.SymConstant
}

// codePointMember is the code point `CodePoint.Tab` names (a member of
// CodePoint's named code points, R-02-CODE-2; lowerMember's arm).
func (e *oirEmitter) codePointMember(x *parse.MemberExpr) (int64, bool) {
	id, ok := x.Object.(*parse.IdentExpr)
	if !ok {
		return 0, false
	}
	sym := e.l.cr.Refs[id]
	if sym == nil || sym.Kind != check.SymType || sym.Members == nil {
		return 0, false
	}
	ms := sym.Members.Symbols[x.Member.Name]
	if len(ms) == 0 || !check.IsCodePointMember(ms[0]) {
		return 0, false
	}
	return check.CodePointMemberCode(x.Member.Name)
}

// isEqualityOf: src is an `==` / `/=` comparison.
func isEqualityOf(src parse.Node) bool {
	x, ok := src.(*parse.BinaryExpr)
	return ok && (x.Op == scan.EQEQ || x.Op == scan.SLASHEQ)
}

// isBytesCall: `s.bytes()` in method form, which no function resolves
// (the String's UTF-8 bytes, §3.6).
func isBytesCall(call *parse.CallExpr) bool {
	m, ok := call.Func.(*parse.MemberExpr)
	return ok && m.Member.Name == "bytes" && len(call.Args) == 0
}

// iteratedOnly: v's reads are a `for` loop's iterator only.
func (e *oirEmitter) iteratedOnly(v int) bool {
	n := 0
	for _, b := range e.f.Blocks {
		for _, in := range b.Instrs {
			for _, a := range in.Args {
				if a.V != v {
					continue
				}
				if in.Op == oir.IDrop {
					continue
				}
				if in.Op != oir.IOp || in.Class != oir.CIter || in.What != "iterator" {
					return false
				}
				n++
			}
		}
		for _, x := range b.Term.Xs {
			if x == v {
				return false
			}
		}
	}
	return n == 1
}

// layoutUse: `Layout.decode(T, bytes)` reads its type operand as the
// type (layoutCall).
func (e *oirEmitter) layoutUse(in *oir.Instr) bool {
	call, ok := in.Src.(*parse.CallExpr)
	if !ok || in.Op != oir.IOp || in.Class != oir.CCall {
		return false
	}
	op := check.LayoutCallOp(e.l.cr, call)
	if j := check.JsonCallOp(e.l.cr, call); j == "json_schema" || j == "from_tape" {
		return true
	}
	return op == "decode" || op == "fingerprint_of" || op == "maximum_size_of" || check.HardwareRawOp(e.l.cr, call) == "decode"
}

// qualifiedMemberType is the type of the package member `Pkg.name`, or
// of the gateway's callback `Gw.name`, that x names, or nil.
func (e *oirEmitter) qualifiedMemberType(x parse.Expr) *check.TypeInfo {
	mem, ok := x.(*parse.MemberExpr)
	if !ok {
		return nil
	}
	id, ok := mem.Object.(*parse.IdentExpr)
	if !ok {
		return nil
	}
	ps := e.l.cr.Refs[id]
	if ps == nil {
		return nil
	}
	if gd, ok := ps.Decl.(*parse.GatewayDecl); ok && ps.Kind == check.SymGateway {
		for _, d := range gd.Decls {
			if cb, ok := d.(*parse.CallbackDecl); ok && cb.Name.Name == mem.Member.Name {
				if sym := e.l.cr.Symbols[cb]; sym != nil {
					return sym.Type
				}
			}
		}
		return nil
	}
	if ps.Kind != check.SymPackage || ps.Members == nil {
		return nil
	}
	ms := ps.Members.Symbols[mem.Member.Name]
	if len(ms) == 0 || ms[0] == nil || ms[0].Kind != check.SymType {
		return nil
	}
	return ms[0].Type
}

// deltaFoldTI is the delta type a DeltaFold expression is bound to: its
// own type when the checker typed it as that delta, else nil (refused by
// konst).
func (e *oirEmitter) deltaFoldTI(x parse.Expr) *check.TypeInfo {
	ti := e.l.cr.DeltaFoldType[x]
	if ti != nil && ti.Kind == check.TkDecimal {
		return ti
	}
	if os.Getenv("OIR_WHY") != "" {
		fmt.Fprintf(os.Stderr, "oir-why: delta fold typed %v\n", ti)
	}
	return nil
}

// genericGroup reports a generic group's own type (not an instance): a
// type parameter among its arguments, or a field of a type parameter.
func genericGroup(ti *check.TypeInfo) bool {
	if hasTypeParam(ti) {
		return true
	}
	if len(ti.Params) > 0 {
		return false
	}
	for _, f := range ti.Fields {
		if mentionsTypeParam(f.Type) {
			return true
		}
	}
	return false
}

// literalElemFits reports a List literal's later element of a literal's
// own type (an unbounded real, a plain Integral) beside a first element
// of the named type et (`List(Real15(3.5), -2.25, 7.0)`): the List is
// of et and each such element is checked against it where it is stored
// (the old path's litElemType).
func literalElemFits(at, et *check.TypeInfo, ll string) bool {
	if at == nil || et == nil {
		return false
	}
	switch {
	case at.Kind == check.TkReal && et.Kind == check.TkReal && !at.HasRealBounds && ll == "double":
		return true
	case plainIntegral(at) && et.Kind == check.TkRange && ll == "i64":
		return true
	}
	return false
}

// polyOrigin reports a variable every definition of which the checker left
// untyped or typed by an open type parameter (a generic call's `T`, a
// stream's untyped element, a measure of an untyped chain): the builder
// took it as counted (build.go poly, RepPoly), the emitter types it.
func (e *oirEmitter) polyOrigin(v int) bool {
	open := func(t *check.TypeInfo) bool {
		return t == nil || t.Kind == check.TkBad || t.Kind == check.TkTypeParam ||
			(t.Kind == check.TkRef && t.Elem != nil && t.Elem.Kind == check.TkTypeParam)
	}
	found := false
	for _, b := range e.f.Blocks {
		for _, in := range b.Instrs {
			for _, t := range in.T {
				if t != v {
					continue
				}
				found = true
				switch x := in.Src.(type) {
				case *parse.ForStmt:
					it := e.l.cr.TypeOf[x.Iter]
					// (an object of an Iterable class: the checker leaves its
					// element to the loop's iterator, userIteratorElem)
					if !open(it) && !(isCollKind(it.Kind) && open(setElemType(it))) && it.Kind != check.TkClass {
						return false
					}
				case parse.Expr:
					if !open(e.l.cr.TypeOf[x]) {
						return false
					}
				default:
					return false
				}
			}
		}
	}
	return found
}

// openTI: ti names a type parameter anywhere in it (its element, key,
// value or parameters), `@List(T)` included.
func openTI(ti *check.TypeInfo, depth int) bool {
	if ti == nil || depth > 8 {
		return false
	}
	if ti.Kind == check.TkTypeParam {
		return true
	}
	for _, p := range ti.Params {
		if openTI(p, depth+1) {
			return true
		}
	}
	return openTI(ti.Elem, depth+1) || openTI(ti.Key, depth+1) || openTI(ti.Value, depth+1)
}

// captureParam stores the capture at index pi of the nested function being
// emitted: its value where the enclosing function holds it, read when the
// function is called (R-11-NEST-6).
func (e *oirEmitter) captureParam(v, pi int) {
	k := pi - len(e.fd.Params)
	sp, addr, x := e.reg(), e.reg(), e.reg()
	e.emit("%s = getelementptr "+pInb+" [%d x ptr], ptr %%__env, i64 0, i64 %d", sp, len(e.nest.caps), k)
	e.l.b.EmitLoad(ir.Load{Dst: addr, Ty: "ptr", Addr: sp})
	e.l.b.EmitLoad(ir.Load{Dst: x, Ty: e.ll[v], Addr: addr})
	e.emit("store %s %s, ptr %s", e.ll[v], x, e.slot[v])
	if e.ll[v] == "ptr" && e.countedTI(e.ti[v]) {
		e.borrow[e.slot[v]] = true
	}
}

// widerRealIntoSingle: x, a double of a digits type wider than a single,
// where a digits 1..6 slot is required. Only round(x, to = T, mode) makes
// one (its result has the slot's type); every other path is a conversion
// that rounds silently (R-02-CONV-7).
func widerRealIntoSingle(x value, from, toTI *check.TypeInfo, to string) bool {
	return x.ty == "double" && to == "double" && toTI != nil && check.IsSingle(toTI) &&
		from != nil && check.IsApproximate(from) && !check.IsSingle(from) && from.FloatDigits > 6
}
