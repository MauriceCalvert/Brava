package oir

import (
	"fmt"
	"math"
	"math/big"
	"os"
	"runtime/debug"
	"slices"
	"sort"
	"strconv"
	"strings"

	"bravac/check"
	"bravac/parse"
	"bravac/scan"
)

// Refusal names the construct that keeps a function out of the OIR. In
// shadow mode a refusal is recorded, never raised (docs/implement/rc_migration_plan.md
// P4's loud-fail net).
type Refusal struct{ Reason string }

func (r *Refusal) Error() string { return "oir: refused: " + r.Reason }

type refusal string

// Result is one function's outcome.
type Result struct {
	Name    string
	Decl    *parse.FunctionDecl
	Func    *Func  // nil when refused
	Refused string // the refusal's reason
}

// The unit's descriptors (D-RC-2). Ownership needs only whether a value is
// counted and whether it is Releasable; the precise representation of each
// variable is its Rep (rep.go), for the emitter.
const (
	DescCounted = 0
	DescLinear  = 1
)

// NewUnit returns an empty unit with the fixed descriptor table.
func NewUnit(name string) *Unit {
	u := &Unit{Name: name}
	u.Desc("Counted", false)
	u.Desc("Releasable", true)
	return u
}

var kCounted = RefTo(DescCounted)

// Builder builds the OIR of one unit's functions from its checked AST.
type Builder struct {
	// CheckOld retains entry values for checked postconditions (every
	// build but the runtime's: R-00-VERIFY-11).
	CheckOld bool
	// CheckContracts: the lowerer evaluates the contract checks
	// (lowerer.contractChecks), so a read that may raise one, such as
	// the endpoint of an empty Range value, takes a panic edge.
	CheckContracts bool
	// Lazy selects how a yield function is built (R-11-YIELD-12): its
	// capture (the call: the precondition, then the Iterable holding the
	// arguments) or its coroutine body (lazy.go); LazyEager builds the
	// accumulator.
	Lazy LazyMode
	// CheckRefinedReads retains, in a debug build, the presence or tag
	// check of every read a refinement narrowed (check.DebugCheckedOption,
	// check.DebugCheckedUnion) and the trap of an exhaustive `case` that
	// matches no arm, although the narrowing made them redundant.
	CheckRefinedReads bool
	// Subst, while a generic instance is built, gives a type over the
	// instance's type arguments (nil otherwise)
	Subst func(*check.TypeInfo) *check.TypeInfo
	// SeqOf reports the operands of a Core collection call that are read
	// as the List of their elements (a range value, an Iterable class
	// object, a Map's entries; finding #1181): each is materialised by an
	// operation of its own (prim:seq-of: it allocates, so it raises),
	// owned and dropped after the call. (A String is a List already,
	// R-03-STRING-4.)
	SeqOf func(*parse.CallExpr) map[parse.Expr]bool
	// FreeForm gives the free call `f(v, args)` the method form `v.f(args)`
	// of a Core collection or Query function stands for (the old path's
	// methodQueryAsFree / coreMethodAsFree), or nil: built as that call
	FreeForm func(*parse.CallExpr) *parse.CallExpr
	// Catalogue reports a §15.6 catalogue constructor `Panic.<Kind>(...)`
	// (the lowering's cataloguePanicKind): `panic` of one raises that
	// catalogue panic by name and evaluates nothing (lowerPanicStmt)
	Catalogue func(parse.Expr) bool
	// SoleOK reports whether the call of fd may take its parameter p by
	// move as the rebinding of the operand's variable (sole.go, finding
	// #2285): the lowerer can emit fd's sole variant for it.
	SoleOK func(fd *parse.FunctionDecl, p int, call *parse.CallExpr) bool
	// SoleMask, while a sole variant is built, is the owned parameters of
	// the function being built (its checker mask and the sole parameter);
	// nil otherwise.
	SoleMask []bool
	// TakeOK reports whether the lowerer can take an object of the class
	// ti apart and rebuild into its cell (rule T, take.go): a layout of
	// plain fields; nil turns rule T off.
	TakeOK func(ti *check.TypeInfo) bool
	// NoTake turns rule T off for the function being built (the lowerer's
	// retry of a function whose takes its emitter refused).
	NoTake bool
	// ClassFunc is the lowerer's resolution of a call of a consumed
	// generic class's function by its first argument (classFuncByArg),
	// nil when the call is none: its owned parameters are the callee's.
	ClassFunc func(call *parse.CallExpr) *parse.FunctionDecl
	U         *Unit
	cr        *check.CheckResult
	rp        *repOracle
	// armPayload: a bare read of a case subject inside a `when V` arm of
	// a single-field variant V, in a position that reads a collection in
	// place (a `for` source, a subscript, a measure's operand): the
	// payload field read `s.f` it stands for (armFieldTypes)
	armPayload map[*parse.IdentExpr]*parse.MemberExpr
	// nested function declarations: their captured names (transitively)
	captures map[*parse.FunctionDecl][]string
	nestedOf map[*parse.FunctionDecl]*parse.FunctionDecl // nested -> enclosing
	// the symbols of the unit's declarations by declaration and name
	// (declSym), indexed once from the checker's scopes
	declSyms map[declKey]*check.Symbol
}

type declKey struct {
	d    parse.Node
	name string
}

// declSym is the checker's symbol of the binding name a declaration (a
// local, a destructuring) makes, where it records none in Symbols.
func (bl *Builder) declSym(d parse.Node, name string) *check.Symbol {
	if bl.declSyms == nil {
		bl.declSyms = map[declKey]*check.Symbol{}
		for _, sc := range bl.cr.Scopes {
			for n, syms := range sc.Symbols {
				for _, sym := range syms {
					if sym.Decl != nil {
						bl.declSyms[declKey{sym.Decl, n}] = sym
					}
				}
			}
		}
	}
	return bl.declSyms[declKey{d, name}]
}

// bindingType is the type of the binding name a declaration d makes: ti
// when the builder has it, else the checker's symbol's.
func (b *fbuild) bindingType(d parse.Node, name string, ti *check.TypeInfo) *check.TypeInfo {
	if ti != nil {
		return ti
	}
	if sym := b.bl.declSym(d, name); sym != nil && sym.Type != nil && sym.Type.Kind != check.TkBad {
		return b.inst(sym.Type)
	}
	return nil
}

// NewBuilder returns a builder for the unit checked as cr.
func NewBuilder(name string, cr *check.CheckResult) *Builder {
	return &Builder{U: NewUnit(name), cr: cr, rp: newRepOracle(cr),
		captures: map[*parse.FunctionDecl][]string{}, nestedOf: map[*parse.FunctionDecl]*parse.FunctionDecl{}}
}

// Functions lists every function of pkg with a body, nested functions
// included (each after its enclosing function), in source order.
func Functions(pkg *parse.Package) []*parse.FunctionDecl {
	var out []*parse.FunctionDecl
	var visit func(n parse.Node)
	var nested func(fd *parse.FunctionDecl)
	nested = func(fd *parse.FunctionDecl) {
		if fd.Body == nil {
			return
		}
		walk(fd.Body, func(n parse.Node) bool {
			if ns, ok := n.(*parse.NestedFuncStmt); ok && ns.Decl != nil && ns.Decl.Body != nil {
				out = append(out, ns.Decl)
				nested(ns.Decl)
				return false
			}
			return true
		})
	}
	visit = func(n parse.Node) {
		switch d := n.(type) {
		case *parse.FunctionDecl:
			if d.Body != nil && d.IntrinsicName == "" && !d.IsExternal && !d.IsSeparate {
				out = append(out, d)
				nested(d)
			}
		case *parse.ClassDecl:
			for _, m := range d.Public {
				visit(m)
			}
			for _, m := range d.Private {
				visit(m)
			}
		case *parse.PackageDecl:
			for _, m := range d.Decls {
				visit(m)
			}
		case *parse.GatewayDecl:
			for _, m := range d.Decls {
				visit(m)
			}
		}
	}
	for _, f := range pkg.Files {
		for _, d := range f.Decls {
			visit(d)
		}
	}
	return out
}

// Build builds fd's OIR, or refuses it. enclosing is the function fd is
// nested in (nil for a top-level function).
func (bl *Builder) Build(fd *parse.FunctionDecl, enclosing *parse.FunctionDecl) (fn *Func, err error) {
	b := &fbuild{bl: bl, cr: bl.cr, fd: fd, vars: map[string]int{}, exitBlock: -1}
	defer func() {
		if r := recover(); r != nil {
			if rs, ok := r.(refusal); ok {
				fn, err = nil, &Refusal{Reason: string(rs)}
				return
			}
			panic(r)
		}
	}()
	b.function(enclosing)
	if enclosing == nil && !fd.Yields {
		b.ruleT() // rule T (take.go)
	}
	return b.f, nil
}

// ---- per-function state --------------------------------------------------

type loopCtx struct {
	label          string
	cont, exit     int
	depth          int // len(scopes) where the loop starts: an exit or next leaves the scopes above it
	withs          int // len(withs) where the loop starts: an exit or next leaves the `with`s above it
	suspendedWiths int // producer scopes that stay live on next and close on exit
}

// withCtx is a `with` whose body is being built: an exit from the body (a
// return, or an exit or next of a loop outside it) releases its bindings
// first, as its normal end does (R-15-WITH-3, -13, -14).
type withCtx struct {
	tries     int       // len(tries) outside the with: where a release's panic goes
	leave     func()    // the bindings' releases
	cancel    func(int) // unwind a consumer panic from a suspended producer
	inline    *InlineCall
	scopeCopy *ScopeCopy
}

type tryCtx struct {
	pv, handler int
}

type fbuild struct {
	// wholeUnion: the identifier whose read is the variable itself, not the
	// member a `case` arm narrowed it to (narrowTarget)
	wholeUnion *parse.IdentExpr
	// rebind: the call the statement being built binds to a variable
	// (sole.go)
	rebind rebindCtx
	// rangeRefs: a range value whose bounds are counted (`"b".."cz"`):
	// its bounds, which a reader of the range reads where it reads it (the
	// range has no run-time value of its own: keepRangeBounds)
	rangeRefs map[int][]Arg
	// payloadPV is each try / with handler's panic record, by its
	// statement: a `when T` arm of a case over the handler's payload
	// binder reads the payload as T from it (narrowPayload)
	payloadPV map[parse.Stmt]int
	// payloadNarrow types the binder's reads inside such an arm
	payloadNarrow map[*parse.IdentExpr]*check.TypeInfo
	armFields     map[*parse.MemberExpr]*check.TypeInfo // payload field reads of narrowed case subjects (armFieldTypes)
	inPayload     map[*parse.IdentExpr]bool             // an arm payload read being built (expr)
	modActive     map[parse.Expr]bool                   // a circle's reduction whose operand is being built (modular)
	bl            *Builder
	cr            *check.CheckResult
	fd            *parse.FunctionDecl
	f             *Func
	cur           int
	vars          map[string]int // locals, parameters and captures by name (no shadowing, §11)
	// uniqueIn: the variables a loop's make-unique holds sole while its
	// body is built (hoistUnique)
	uniqueIn map[int]int
	pinOf    map[int]int // the make-unique number holding each variable (Instr.Pin)
	pins     int         // make-unique numbers given so far
	nestedFn int         // hasNestedFunc's answer: 0 not asked, 1 none, 2 some
	loops    []loopCtx
	tries    []tryCtx
	withs    []withCtx
	// yieldConsumer lowers a fused producer's yield into a consumer step.
	yieldConsumer func(parse.Node, []int)
	// yieldSources holds deferred producers used only by local consumers.
	yieldSources map[parse.Node]yieldLoopSource
	inline       *InlineCall
	scopeCopy    *ScopeCopy
	// the function's panic exit: the record variable and the block that
	// raises it to the caller (created at the first raising instruction)
	exitPV, exitBlock int
	acc               int // a generator's accumulator, -1 otherwise
	results           []int
	olds              map[string]int  // p'old snapshots
	borParams         map[string]bool // borrowed reference parameters (never redefined)
	// mutVars: the `mutable` variables and loan parameters, each its
	// value's sole holder from its binding on (R-00-MUTABLE-18: own)
	mutVars map[int]bool
	done    map[int]bool // blocks whose terminator is set
	scopes  [][]string   // the names each enclosing block declared
	// bounded are the locals of a bounded type (R-17-BOUNDED-2), which
	// the emitter may keep inline in the frame: a move into one copies the
	// block, a move out of one makes a heap copy (#1068)
	bounded map[int]bool
	// endVars are the bindings that hold a channel end (R-13-CLIFE-1):
	// each keeps its reference to the end of the block that declares it
	// (keepScopes); so does a binding whose address an external binding
	// returned (pinAddressed, R-16-ADDR-1)
	endVars map[int]bool
	// pinnedOuter are the addressed bindings no block declares (a
	// parameter the function owns): kept to every return
	pinnedOuter []int
}

func (b *fbuild) refuse(format string, a ...any) {
	r := fmt.Sprintf(format, a...)
	if oirDebug != "" && (oirDebug == "1" || oirDebug == r) {
		fmt.Fprintf(os.Stderr, "oir: %s refused %s\n%s\n", b.fd.Name.Name, r, debug.Stack())
	}
	panic(refusal(r))
}

var oirDebug = os.Getenv("OIR_DEBUG")

func (b *fbuild) block(name string) int { return b.f.NewBlock(name) }

// poly is the kind of a value the checker left untyped (the bodies of
// generic classes and functions, some operands): a counted value of an
// unknown representation (RepPoly). Reading a scalar as counted is the
// conservative side for ownership: it adds copies and drops the emitter
// drops again for a scalar, and never lets a reference pass uncounted.
// The function's record counts these nodes.
func (b *fbuild) poly(what string) Kind {
	b.f.Poly++
	return kCounted
}

func (b *fbuild) at(blk int) { b.cur = blk }

func (b *fbuild) add(in *Instr) *Instr {
	blk := b.inContext()
	in.Inline = b.inline
	in.ScopeCopy = b.scopeCopy
	blk.Instrs = append(blk.Instrs, in)
	return in
}

func (b *fbuild) inContext() *Block {
	if b.isDone() {
		b.cur = b.block("dead")
	}
	blk := b.f.Blocks[b.cur]
	pv, pb := -1, -1
	if n := len(b.tries); n > 0 {
		pv, pb = b.tries[n-1].pv, b.tries[n-1].handler
	}
	switch {
	case !blk.CtxSet:
		blk.CtxPV, blk.CtxPB, blk.CtxSet = pv, pb, true
	case blk.CtxPV != pv || blk.CtxPB != pb:
		// Ownership insertion can add a release between source
		// operations. Give it the handler in scope at that point.
		next := b.block("unwind.context")
		blk.Term = Term{Tag: TGoto, To: []int{next}}
		b.doneSet()[b.cur] = true
		b.at(next)
		blk = b.f.Blocks[next]
		blk.CtxPV, blk.CtxPB, blk.CtxSet = pv, pb, true
	}
	return blk
}

func (b *fbuild) isDone() bool { return b.doneSet()[b.cur] }

func (b *fbuild) doneSet() map[int]bool {
	if b.done == nil {
		b.done = map[int]bool{}
	}
	return b.done
}

func (b *fbuild) setTerm(t Term) {
	t.Inline = b.inline
	t.ScopeCopy = b.scopeCopy
	b.inContext().Term = t
	b.doneSet()[b.cur] = true
}

// rawOf is x as a scalar: a condition the builder could not type (a poly
// value) has its truth read from it.
func (b *fbuild) rawOf(x int) int {
	if b.f.Vars[x].Kind.Ref {
		return b.op1(CPrim, "test", nil, false, Raw, Arg{x, Val})
	}
	return x
}

func (b *fbuild) gotoB(to int) { b.setTerm(Term{Tag: TGoto, To: []int{to}}) }

func (b *fbuild) cbr(x, t, e int, at parse.Node) {
	x = b.rawOf(x)
	b.setTerm(Term{Tag: TCbr, X: x, To: []int{t, e}, Src: at})
}

// raiseTarget is the panic edge of an instruction at the current point:
// the innermost `try` handler, or the function's panic exit.
func (b *fbuild) raiseTarget() (pv, pb int) {
	if n := len(b.tries); n > 0 {
		return b.tries[n-1].pv, b.tries[n-1].handler
	}
	if b.exitBlock < 0 {
		b.exitPV = b.f.NewVar("panic", b.f.PanicKind)
		b.exitBlock = b.f.NewBlock("panic.exit")
		b.f.Blocks[b.exitBlock].Term = Term{Tag: TPanic, X: b.exitPV}
		b.doneSet()[b.exitBlock] = true
	}
	return b.exitPV, b.exitBlock
}

// op emits an IOp and returns its result variables.
func (b *fbuild) op(class Class, what string, src parse.Node, raise bool, results []Kind, args ...Arg) []int {
	in := &Instr{Op: IOp, Class: class, What: what, Args: args, Src: src}
	for _, k := range results {
		in.T = append(in.T, b.f.NewVar("", k))
	}
	if raise {
		in.Raise = true
		in.PV, in.PB = b.raiseTarget()
	}
	b.add(in)
	b.keepRangeBounds(src, args)
	return in.T
}

// keepRangeBounds: an operation that reads a range of counted bounds (a
// slice of a Set(String) by `"b".."cz"`) reads the bounds themselves, so
// they stay live until it has run: a `keep` that reads them follows it
// (phase P8: a String bound is counted; the range has no value of its own,
// the emitter reads its bounds where the range is read).
func (b *fbuild) keepRangeBounds(src parse.Node, args []Arg) {
	var keep []Arg
	for _, a := range args {
		keep = append(keep, b.rangeRefs[a.V]...)
	}
	for _, a := range keep {
		b.add(&Instr{Op: IOp, Class: CPrim, What: "keep", Args: []Arg{{a.V, Val}}, Src: src})
	}
}

func (b *fbuild) op1(class Class, what string, src parse.Node, raise bool, k Kind, args ...Arg) int {
	return b.op(class, what, src, raise, []Kind{k}, args...)[0]
}

func (b *fbuild) konst(k Kind, what string, src parse.Node) int {
	t := b.f.NewVar("", k)
	b.add(&Instr{Op: IConst, T: []int{t}, What: what, Src: src})
	return t
}

// bind moves (or, when the value is still needed, copies: Insert decides)
// the value of src into the variable dst.
func (b *fbuild) bind(dst, src int, at parse.Node) {
	if dst == src {
		return
	}
	if !b.f.Vars[dst].Kind.Ref && !b.f.Vars[src].Kind.Ref {
		if b.f.Vars[dst].Name != "" {
			if _, isFor := at.(*parse.ForStmt); !isFor {
				// a scalar bound to a named variable is checked against the
				// variable's range (R-02-ARITH-4): the check raises, on an
				// edge of its own (the copy that follows reads it)
				b.op(CCheck, "range", at, true, nil, Arg{src, Val})
			}
		}
		b.add(&Instr{Op: ICopy, T: []int{dst}, Args: []Arg{{src, Val}}, Src: at})
		return
	}
	if b.f.Vars[dst].Kind.Ref != b.f.Vars[src].Kind.Ref {
		// a scalar into a reference slot or back: a representation
		// change (an `@T` of a scalar, a bounded inline value) the rep
		// oracle classifies differently on the two sides
		k := b.f.Vars[dst].Kind
		t := b.op1(CPrim, "rebox", at, k.Ref, k, Arg{src, Val})
		if k.Ref {
			b.add(&Instr{Op: IMove, T: []int{dst}, Args: []Arg{{t, Consume}}, Src: at})
		} else {
			// a boxed intermediate (an exact Integral result) bound to a
			// named scalar is checked like any scalar binding
			// (R-02-ARITH-4): the check raises on an edge of its own,
			// which the copy's range lowering needs (finding #2249)
			if b.f.Vars[dst].Name != "" {
				if _, isFor := at.(*parse.ForStmt); !isFor {
					b.op(CCheck, "range", at, true, nil, Arg{t, Val})
				}
			}
			b.add(&Instr{Op: ICopy, T: []int{dst}, Args: []Arg{{t, Val}}, Src: at})
		}
		return
	}
	if b.f.Vars[dst].Kind != b.f.Vars[src].Kind {
		// a counted value into a Releasable slot or back (a kind the
		// builder took as poly): the representation the slot states
		t := b.op1(CPrim, "rebox", at, false, b.f.Vars[dst].Kind, Arg{src, Consume})
		b.add(&Instr{Op: IMove, T: []int{dst}, Args: []Arg{{t, Consume}}, Src: at})
		return
	}
	in := b.add(&Instr{Op: IMove, T: []int{dst}, Args: []Arg{{src, Consume}}, Src: at})
	if b.bounded[dst] || b.bounded[src] {
		// a bounded local may be a frame block (R-17-BOUNDED-2): the
		// binding copies a heap value into it, or a frame value out of
		// it onto the heap (AllocationFailure), so it raises on an edge
		// of its own (#1068; the copy Insert makes of a value still
		// needed keeps it)
		in.Raise = true
		in.PV, in.PB = b.raiseTarget()
		return
	}
}

// ---- types and kinds -----------------------------------------------------

func (b *fbuild) kind(ti *check.TypeInfo, what string) Kind {
	k, ok := b.bl.rp.kind(ti, b.scope())
	if !ok && ti != nil && ti.Kind == check.TkBad {
		return b.poly(what) // a type the checker could not resolve here
	}
	if !ok {
		if ti == nil {
			b.refuse("untyped-%s", what)
		}
		b.refuse("type-%s-%s", kindName(ti.Kind), what)
	}
	return k
}

func (b *fbuild) scope() *check.Scope {
	if b.inline != nil {
		return b.cr.Scopes[b.inline.Decl]
	}
	return b.cr.Scopes[b.fd]
}

func kindName(k check.TypeKind) string {
	names := [...]string{"bad", "unit", "boolean", "integral", "countable", "real", "char", "string", "byte",
		"range", "enum", "group", "class", "union", "list", "set", "map", "channel", "ref", "func",
		"typeparam", "contract", "package", "decimal"}
	if int(k) < len(names) {
		return names[k]
	}
	return fmt.Sprintf("%d", k)
}

// typeOf is the checker's type of e, recovered where the checker leaves it
// empty from the symbol of an identifier, the declared result of a callee
// or the element type of a collection.
func (b *fbuild) typeOf(e parse.Expr) *check.TypeInfo {
	return b.inst(b.typeOf0(e))
}

// inst is ti over the generic instance's type arguments when the builder
// builds one (Builder.Subst, set by the lowerer for the instance), else ti.
func (b *fbuild) inst(ti *check.TypeInfo) *check.TypeInfo {
	if b.bl.Subst == nil || ti == nil {
		return ti
	}
	return b.bl.Subst(ti)
}

func (b *fbuild) typeOf0(e parse.Expr) *check.TypeInfo {
	if id, ok := e.(*parse.IdentExpr); ok {
		if t := b.payloadNarrow[id]; t != nil {
			return t
		}
		if m := b.bl.armPayload[id]; m != nil && !b.inPayload[id] {
			if t := b.armFieldTypes()[m]; t != nil {
				return t // a single-field variant's payload read (notePayloadReads)
			}
		}
	}
	if call, ok := e.(*parse.CallExpr); ok {
		// a call of a generator returns the List of what it yields
		if fd := b.calleeDecl(call); fd != nil && fd.Yields {
			if ft := b.calleeType(call); ft != nil && len(ft.Returns) == 1 && ft.Returns[0] != nil {
				return &check.TypeInfo{Kind: check.TkSequence, Elem: ft.Returns[0]}
			}
		}
	}
	ti := b.cr.TypeOf[e]
	if it := b.cr.InstTypes[e]; it != nil && (ti == nil || ti.Kind == check.TkBad || ti.Kind == check.TkTypeParam ||
		(ti.Kind == check.TkRef && ti.Elem != nil && ti.Elem.Kind == check.TkTypeParam)) {
		// a generic call or instance field read typed by the type
		// arguments its receiver and arguments bind (check.InstTypes)
		return it
	}
	if ti != nil && (ti.Kind == check.TkTypeParam || (ti.Kind == check.TkRef && ti.Elem != nil && ti.Elem.Kind == check.TkTypeParam)) {
		// a call whose result is the type a type argument names: the
		// checker's ExprTypes (witnessResult)
		if wt := b.cr.ExprTypes[e]; wt != nil && wt.Kind != check.TkTypeParam && wt.Kind != check.TkBad {
			return wt
		}
	}
	if ti != nil && ti.Kind != check.TkBad {
		return ti
	}
	if ti := b.cr.ExprTypes[e]; ti != nil {
		return ti
	}
	switch x := e.(type) {
	case *parse.IdentExpr:
		if t, ok := b.cr.NarrowedReads[x]; ok {
			return t
		}
		if sym := b.cr.Refs[x]; sym != nil && sym.Type != nil && sym.Type.Kind != check.TkBad {
			return sym.Type
		}
	case *parse.CallExpr:
		if ft := b.calleeType(x); ft != nil && len(ft.Returns) == 1 {
			return ft.Returns[0]
		}
	case *parse.IndexExpr:
		if x.Via == "" {
			// (the array's type as the builder gives it: a collection
			// class's own List is the built-in one, builtinCollection)
			if at := check.AsList(b.typeOf(x.Array)); at != nil { // a String is a List(CodePoint)
				switch at.Kind {
				case check.TkSequence:
					if el := elemOf(at); el != nil {
						return el
					}
				case check.TkCollection:
					if at.Value != nil {
						return at.Value
					}
				}
			}
		}
	case *parse.MemberExpr:
		if t, ok := b.cr.NarrowedMembers[x]; ok {
			return t
		}
		if t := b.armFieldTypes()[x]; t != nil {
			return t
		}
		// a field of a group or class value the checker left the read
		// of untyped (`ps[2].field_y`): the field's declared type
		if ot := b.typeOf(x.Object); ot != nil && (ot.Kind == check.TkGroup || ot.Kind == check.TkClass) {
			for _, f := range ot.Fields {
				if f.Name == x.Member.Name && f.Type != nil && f.Type.Kind != check.TkBad && f.Type.Kind != check.TkTypeParam {
					return f.Type
				}
			}
		}
	}
	return nil
}

func elemOf(ti *check.TypeInfo) *check.TypeInfo {
	if ti.Elem != nil {
		return ti.Elem
	}
	if len(ti.Params) >= 1 {
		return ti.Params[0]
	}
	return nil
}

// exprKind is the kind of e's value; unit reports a value-less expression
// (a call of a function with no result).
func (b *fbuild) exprKind(e parse.Expr) (k Kind, unit bool) {
	ti := b.typeOf(e)
	if ti == nil {
		// the checker leaves some contract and operand nodes untyped; the
		// operator's typing rule gives the kind: a comparison, a test or
		// a Boolean operator is a Boolean, arithmetic has its left
		// operand's type (R-02-ARITH, §9)
		switch x := e.(type) {
		case *parse.BinaryExpr:
			switch x.Op {
			case scan.EQEQ, scan.SLASHEQ, scan.LT, scan.GT, scan.LTEQ, scan.GTEQ, scan.KW_AND, scan.KW_OR, scan.KW_XOR, scan.KW_IN:
				return Raw, false
			}
			return b.exprKind(x.Left)
		case *parse.UnaryExpr:
			if x.Op == scan.KW_NOT {
				return Raw, false
			}
			return b.exprKind(x.X)
		case *parse.ExistenceExpr, *parse.IntLiteral, *parse.RealLiteral, *parse.CharLiteral, *parse.BoolLit:
			return Raw, false
		}
	}
	if ti == nil {
		return b.poly(nodeName(e)), false
	}
	if ti.Kind == check.TkUnit {
		return Raw, true
	}
	return b.kind(ti, nodeName(e)), false
}

func nodeName(n parse.Node) string {
	s := fmt.Sprintf("%T", n)
	if len(s) > 7 && s[:7] == "*parse." {
		s = s[7:]
	}
	return s
}

// calleeType is the function type a call invokes, when the checker knows
// it.
func (b *fbuild) calleeType(call *parse.CallExpr) *check.TypeInfo {
	if sym := b.calleeSym(call); sym != nil && sym.Type != nil && sym.Type.Kind == check.TkFunc {
		return sym.Type
	}
	if ft := b.cr.TypeOf[call.Func]; ft != nil && ft.Kind == check.TkFunc {
		return ft
	}
	return nil
}

func (b *fbuild) calleeSym(call *parse.CallExpr) *check.Symbol { return calleeSymOf(b.cr, call) }

// calleeSymOf is calleeSym over a CheckResult: the declaration a call names.
func calleeSymOf(cr *check.CheckResult, call *parse.CallExpr) *check.Symbol {
	if s := cr.Overload[call]; s != nil {
		return s
	}
	if s := cr.MethodOverload[call]; s != nil {
		return s
	}
	// a method-form call `v.f(args)` of a used package's function (the
	// checker's ForeignMethods, or its Core overload by arity and types,
	// CoreMethodOverload): that function, as the emitter calls it
	if s := cr.ForeignMethods[call]; s != nil {
		return s
	}
	switch fn := call.Func.(type) {
	case *parse.IdentExpr:
		return cr.Refs[fn]
	case *parse.MemberExpr:
		if id, ok := fn.Object.(*parse.IdentExpr); ok {
			if ps := cr.Refs[id]; ps != nil && (ps.Kind == check.SymPackage || ps.Kind == check.SymGateway) && ps.Members != nil {
				if syms := ps.Members.Symbols[fn.Member.Name]; len(syms) == 1 {
					return syms[0]
				}
			}
		}
		if s := cr.CoreMethodOverload[call]; s != nil {
			return s
		}
	}
	return nil
}

// ownedArgsFit reports whether each argument at a parameter fd owns (mask
// m) is of the parameter's type family: a class's object for a class
// parameter, a collection for a collection one. A name the checker
// resolved to one declaration while the lowering calls another (a Core
// collection operation, `append(xs, v)` on a List, beside a consumed
// package's `append` on its Vector) does not hand its argument over: the
// operation the emitter writes takes what the OIR gives it.
func (b *fbuild) ownedArgsFit(call *parse.CallExpr, fd *parse.FunctionDecl, m []bool, method bool) bool {
	sym := b.calleeSym(call)
	if fd.Ctor != nil || sym == nil || sym.Type == nil || sym.Type.Kind != check.TkFunc {
		return true // (a class's function picked by its argument: ClassFunc's own check)
	}
	var exprs []parse.Expr
	if method {
		if mx, ok := call.Func.(*parse.MemberExpr); ok {
			exprs = append(exprs, mx.Object)
		}
	}
	for _, a := range call.Args {
		exprs = append(exprs, a.Value)
	}
	family := func(ti *check.TypeInfo) string {
		if ti == nil {
			return ""
		}
		ti = check.AsList(ti)
		n := check.DisplayName(b.cr, ti)
		if i := strings.IndexByte(n, '('); i >= 0 {
			n = n[:i]
		}
		switch ti.Kind {
		case check.TkSequence:
			return "List"
		case check.TkSet:
			return "Set"
		case check.TkCollection:
			return "Map"
		case check.TkClass:
			if len(ti.Fields) == 0 && (n == "List" || n == "Set" || n == "Map" || n == "String") {
				if n == "String" {
					return "List"
				}
				return n
			}
			return "class " + n
		}
		return fmt.Sprint(int(ti.Kind))
	}
	for i, own := range m {
		if !own || i >= len(exprs) || i >= len(sym.Type.Params) || exprs[i] == nil {
			continue
		}
		pt, at := sym.Type.Params[i], b.typeOf(exprs[i])
		if pt == nil || at == nil {
			continue
		}
		if pt.Kind == check.TkTypeParam || at.Kind == check.TkTypeParam {
			continue
		}
		builtin := func(f string) bool { return f == "List" || f == "Set" || f == "Map" }
		if fp, fa := family(pt), family(at); builtin(fp) != builtin(fa) {
			return false
		}
	}
	return true
}

func (b *fbuild) calleeDecl(call *parse.CallExpr) *parse.FunctionDecl {
	if sym := b.calleeSym(call); sym != nil && sym.Kind != check.SymParameter && sym.Kind != check.SymVariable {
		// (a parameter or local of function type names its enclosing
		// function as its declaration: `predicate(e)` inside Query's
		// `where` is no call of `where`, a generator)
		if fd, ok := sym.Decl.(*parse.FunctionDecl); ok {
			return fd
		}
	}
	return nil
}

// ---- the function --------------------------------------------------------

func (b *fbuild) function(enclosing *parse.FunctionDecl) {
	fd := b.fd
	b.f = &Func{Name: fd.Name.Name, Decl: fd, PanicKind: kCounted}
	b.acc = -1
	b.borParams = map[string]bool{}
	b.cur = b.f.NewBlock("entry")
	sym := b.cr.Symbols[fd]
	var pts []*check.TypeInfo
	if sym != nil && sym.Type != nil {
		pts = sym.Type.Params
	}
	assigned := assignedNames(fd)
	var copies []struct {
		name string
		v    int
	}
	for i, p := range fd.Params {
		var pt *check.TypeInfo
		if i < len(pts) {
			pt = pts[i]
		}
		if pt == nil {
			if ps := b.paramSym(p.Name.Name); ps != nil {
				pt = ps.Type
			}
		}
		if p.TypeParam != nil || (pt != nil && (pt.Kind == check.TkContract || pt.Kind == check.TkTypeParam) && b.typeParamName(p.Name.Name)) {
			// a parameter introducing a type parameter (`to: type U`,
			// `T: Equatable`): its slot carries no value, the body never
			// reads it
			v := b.f.NewVar(p.Name.Name, Raw)
			b.f.Params = append(b.f.Params, Param{V: v, Kind: Raw, TypeArg: true})
			continue
		}
		k := b.kind(pt, "param")
		v := b.f.NewVar(p.Name.Name, k)
		// a Releasable moved into a constructor (R-15-WITH-22) is owned by
		// the callee and not given back
		own := !p.Mutable && fd.Ctor != nil && b.bl.U.Linear(k)
		// a counted value the function takes by move (finding #1277), or
		// the sole variant's parameter (finding #2285)
		m := b.bl.ownedMask(fd)
		if b.bl.SoleMask != nil && enclosing == nil {
			m = b.bl.SoleMask
		}
		if i < len(m) && m[i] && b.bl.ownedBit(fd, k) {
			if own || enclosing != nil || p.Mutable || !k.Ref || b.bl.U.Linear(k) {
				b.refuse("owned-param-kind") // the checker's fact and the representation disagree
			}
			own = true
		}
		b.f.Params = append(b.f.Params, Param{V: v, Kind: k, Loan: p.Mutable, Own: own})
		if p.Mutable {
			b.markMutable(v)
		}
		b.vars[p.Name.Name] = v
		if k.Ref && !p.Mutable && !own {
			b.borParams[p.Name.Name] = true
			if assigned[p.Name.Name] {
				// a borrowed parameter the body reassigns becomes a local
				// owning its value (Lean's `bor` is never redefined here)
				copies = append(copies, struct {
					name string
					v    int
				}{p.Name.Name, v})
			}
		}
	}
	for _, c := range copies {
		l := b.f.NewVar(c.name, b.f.Vars[c.v].Kind)
		b.bind(l, c.v, fd)
		b.vars[c.name] = l
		delete(b.borParams, c.name)
	}
	// captures: borrowed, like parameters (R-11-NEST-5: read-only)
	if enclosing != nil {
		for _, name := range b.bl.captures[fd] {
			k := b.captureKind(name, enclosing)
			v := b.f.NewVar(name, k)
			b.f.Params = append(b.f.Params, Param{V: v, Kind: k})
			b.vars[name] = v
			if k.Ref {
				b.borParams[name] = true
			}
		}
	}
	// results
	if fd.Yields && b.bl.Lazy == LazyCapture {
		b.f.Results = []Kind{kCounted} // the Iterable: the captured arguments
	} else if fd.Yields && b.bl.Lazy == LazyCoroutine {
		// no result: each element goes to the iterator at its yield
	} else if fd.Yields {
		// the accumulated sequence (a generator of several values per
		// step, R-11-YIELD-2, accumulates their tuples): a counted value
		if ti := b.yieldListType(); ti != nil {
			b.f.Results = []Kind{b.kind(ti, "yield")}
		} else {
			b.f.Results = []Kind{kCounted}
		}
	} else if fd.Ctor != nil {
		b.f.Results = []Kind{b.kind(b.ctorType(), "ctor")}
	} else if sym != nil && sym.Type != nil {
		for _, r := range sym.Type.Returns {
			if r == nil || r.Kind == check.TkUnit {
				continue
			}
			b.f.Results = append(b.f.Results, b.kind(r, "result"))
		}
	} else if len(fd.Returns) > 0 {
		b.refuse("untyped-result")
	}
	for _, req := range fd.Requires {
		if _, none := req.(*parse.NoneLit); none || fd.Yields && b.bl.Lazy == LazyCoroutine {
			continue // (a generator's precondition is checked at its capture)
		}
		b.op(CCheck, "require", req, true, nil, b.clauseReads(req)...)
	}
	if b.bl.CheckOld {
		b.captureOld(fd)
	}
	if fd.Yields && b.bl.Lazy == LazyCapture {
		b.captureStream(fd)
		return
	}
	if fd.Yields && b.bl.Lazy == LazyEager {
		b.acc = b.op1(CNew, "yield-accumulator", fd, true, b.f.Results[0])
	}
	for _, l := range fd.Locals {
		switch d := l.(type) {
		case parse.Stmt:
			b.stmt(d)
		case *parse.ConstDecl:
			b.declare(d, d.Name.Name, d.Typ, d.Init)
		default:
			b.refuse("local-%s", nodeName(l))
		}
	}
	b.stmts(fd.Body)
	if !b.isDone() {
		// falling off the end
		switch {
		case b.acc >= 0:
			b.ret(nil, fd)
		case len(b.f.Results) == 0:
			b.ret(nil, fd)
		default:
			// a function with a result returns on every path (the
			// checker); a path the OIR's CFG keeps here (the no-match edge
			// of an exhaustive case) is given a well-formed exit, a raise
			pr := b.op1(CRecv, "panic-record", fd, false, b.f.PanicKind)
			b.raise(pr, fd)
		}
	}
}

func (b *fbuild) captureOld(fd *parse.FunctionDecl) {
	b.olds = map[string]int{}
	b.f.OldValues = b.olds
	b.f.OldFields = map[*parse.MemberExpr]int{}
	entryFields := map[string]int{}
	for _, ensure := range fd.Ensures {
		walk(ensure, func(n parse.Node) bool {
			if field, ok := n.(*parse.MemberExpr); ok {
				old, path := check.DebugOldField(b.cr, field)
				if old != nil {
					id := old.X.(*parse.IdentExpr)
					if src, ok := b.vars[id.Name.Name]; ok {
						key := id.Name.Name
						for i := len(path) - 1; i >= 0; i-- {
							key += "." + path[i].Member.Name
						}
						if snapshot, done := entryFields[key]; done {
							b.f.OldFields[field] = snapshot
							return false
						}
						for i := len(path) - 1; i >= 0; i-- {
							member := path[i]
							k := b.kind(b.typeOf(member), "old-record-field")
							src = b.op1(CGet, "field:"+member.Member.Name, member, false, k, Arg{src, Val})
						}
						if kind := b.f.Vars[src].Kind; kind.Ref {
							src = b.op1(CPrim, "old", field, true, kind, Arg{src, Val})
						}
						b.f.OldFields[field] = src
						entryFields[key] = src
						return false
					}
				}
			}
			if a, ok := n.(*parse.AttrExpr); ok && a.Attr.Name == "old" {
				if id, ok := a.X.(*parse.IdentExpr); ok {
					if v, ok := b.vars[id.Name.Name]; ok {
						if _, done := b.olds[id.Name.Name]; !done {
							kind := b.f.Vars[v].Kind
							b.olds[id.Name.Name] = b.op1(CPrim, "old", a, kind.Ref, kind, Arg{v, Val})
						}
					}
				}
			}
			return true
		})
	}
}

// typeParamName: name is a type parameter of the function being built
// (a parameter introducing one is named by it, R-11-TYPEPARAM-1).
func (b *fbuild) typeParamName(name string) bool {
	if sc := b.scope(); sc != nil {
		if s := sc.Lookup(name); s != nil && s.Kind == check.SymTypeParam {
			return true
		}
	}
	return false
}

func (b *fbuild) paramSym(name string) *check.Symbol {
	if sc := b.cr.Scopes[b.fd]; sc != nil {
		if syms := sc.Symbols[name]; len(syms) > 0 {
			return syms[0]
		}
	}
	return nil
}

func (b *fbuild) ctorType() *check.TypeInfo {
	if sym := b.cr.Symbols[b.fd]; sym != nil && sym.Type != nil && len(sym.Type.Returns) == 1 {
		return sym.Type.Returns[0]
	}
	b.refuse("ctor-untyped")
	return nil
}

func (b *fbuild) yieldListType() *check.TypeInfo {
	if sym := b.cr.Symbols[b.fd]; sym != nil && sym.Type != nil && len(sym.Type.Returns) == 1 && sym.Type.Returns[0] != nil {
		// the function yields values of its declared type: it returns
		// the List of them (R-11-YIELD-1)
		return &check.TypeInfo{Kind: check.TkSequence, Elem: sym.Type.Returns[0]}
	}
	return nil
}

// captureKind is the kind of the enclosing function's variable name.
func (b *fbuild) captureKind(name string, enclosing *parse.FunctionDecl) Kind {
	var ti *check.TypeInfo
	if sc := b.cr.Scopes[enclosing]; sc != nil {
		if syms := sc.Symbols[name]; len(syms) > 0 {
			ti = syms[0].Type
		}
	}
	if ti == nil {
		walk(enclosing, func(n parse.Node) bool {
			if ti != nil {
				return false
			}
			switch d := n.(type) {
			case *parse.TypedVarDecl:
				if d.Name.Name == name {
					ti = b.declType(d, d.Typ)
				}
			case *parse.MutableVarDecl:
				if d.Name.Name == name {
					ti = b.declType(d, d.Typ)
				}
			}
			return true
		})
	}
	if ti == nil {
		// a `for` variable, a `with` binding, …: its uses carry the type
		ti = b.capturedUseType(name)
	}
	return b.kind(ti, "capture")
}

func (b *fbuild) capturedUseType(name string) *check.TypeInfo {
	return useType(b, b.fd.Body, name)
}

// useType is the type of the first typed use of name in n.
func useType(b *fbuild, n parse.Node, name string) *check.TypeInfo {
	var ti *check.TypeInfo
	if n == nil {
		return nil
	}
	walk(n, func(x parse.Node) bool {
		if ti != nil {
			return false
		}
		if id, ok := x.(*parse.IdentExpr); ok && id.Name.Name == name {
			ti = b.typeOf(id)
		}
		return true
	})
	return ti
}

// assignedNames is the set of names a function body assigns (the
// targets of NameBindStmt, CompoundAssignStmt and DestructureStmt
// assignments, element and field stores included, by their root).
func assignedNames(fd *parse.FunctionDecl) map[string]bool {
	out := map[string]bool{}
	if fd.Body == nil {
		return out
	}
	walk(fd.Body, func(n parse.Node) bool {
		switch s := n.(type) {
		case *parse.NestedFuncStmt:
			return false
		case *parse.NameBindStmt:
			if r := rootName(s.LHS); r != "" {
				out[r] = true
			}
		case *parse.CompoundAssignStmt:
			if r := rootName(s.LHS); r != "" {
				out[r] = true
			}
		case *parse.DestructureStmt:
			for _, id := range s.Names {
				out[id.Name] = true
			}
		}
		return true
	})
	return out
}

func rootName(e parse.Expr) string {
	for {
		switch x := e.(type) {
		case *parse.IdentExpr:
			return x.Name.Name
		case *parse.MemberExpr:
			e = x.Object
		case *parse.IndexExpr:
			e = x.Array
		default:
			return ""
		}
	}
}

func (b *fbuild) declType(d parse.Node, typ parse.TypeExpr) *check.TypeInfo {
	return b.inst(b.declType0(d, typ))
}

func (b *fbuild) declType0(d parse.Node, typ parse.TypeExpr) *check.TypeInfo {
	if d != nil {
		if sym := b.cr.Symbols[d]; sym != nil && sym.Type != nil && sym.Type.Kind != check.TkBad {
			return sym.Type
		}
		if ti := b.cr.LocalTypes[d]; ti != nil && ti.Kind != check.TkBad && !mentionsBad(ti) {
			return ti
		}
	}
	if typ != nil {
		if ti := b.cr.TypeOf[typ]; ti != nil && ti.Kind != check.TkBad {
			return ti
		}
	}
	if d != nil {
		if ti := b.cr.TypeOf[d]; ti != nil && ti.Kind != check.TkBad {
			return ti
		}
	}
	if typ != nil {
		if ti := b.cr.TypeOf[typ]; ti != nil && ti.Kind != check.TkBad {
			return ti
		}
	}
	return nil
}

// writtenKind is the kind of a written type, where the checker recorded
// no type for a declaration (a generic body): the kind of the type its
// name resolves to, a counted value for an instance of a generic type or a
// type parameter (RepPoly), an `@T` of T.
func (b *fbuild) writtenKind(t parse.TypeExpr) (Kind, bool) {
	sc := b.scope()
	switch x := t.(type) {
	case *parse.NamedType:
		if len(x.Name) == 1 && len(x.Name[0].Name) == 1 {
			if b.bl.Subst != nil {
				// in an instance: the type argument's kind
				if ti := b.inst(&check.TypeInfo{Kind: check.TkTypeParam, ParamName: x.Name[0].Name}); ti != nil && ti.Kind != check.TkTypeParam {
					return b.bl.rp.kind(ti, sc)
				}
			}
			return kCounted, true // a type parameter
		}
		if sc == nil {
			return Kind{}, false
		}
		var sym *check.Symbol
		if len(x.Name) == 1 {
			sym = sc.Lookup(x.Name[0].Name)
		} else if ps := sc.Lookup(x.Name[0].Name); ps != nil && ps.Members != nil {
			if syms := ps.Members.Symbols[x.Name[len(x.Name)-1].Name]; len(syms) > 0 {
				sym = syms[0]
			}
		}
		if sym == nil || sym.Type == nil {
			return Kind{}, false
		}
		return b.bl.rp.kind(sym.Type, sc)
	case *parse.ParamType:
		base, ok := b.writtenKind(x.Base)
		if !ok {
			return kCounted, true // a generic instance: a counted value
		}
		return base, true
	case *parse.RefType:
		return b.writtenKind(x.Elem)
	case *parse.FuncType:
		return Raw, true
	}
	return Kind{}, false
}

// ---- statements ----------------------------------------------------------

func (b *fbuild) stmts(blk *parse.Block) {
	if blk == nil {
		return
	}
	b.pushScope()
	for _, s := range blk.Stmts {
		b.stmt(s)
	}
	b.popScope()
}

// Names are unique among the visible ones (no shadowing, §11), so the
// builder keys locals by name; a name's binding ends with its block (a
// sibling block, a later loop or a query binder may reuse the name).
func (b *fbuild) pushScope() { b.scopes = append(b.scopes, nil) }

func (b *fbuild) popScope() {
	n := len(b.scopes) - 1
	b.keepScopes(n)
	for _, name := range b.scopes[n] {
		delete(b.vars, name)
	}
	b.scopes = b.scopes[:n]
}

// markEnd records that the binding v of type ti holds a channel end
// (R-13-CLIFE-1).
func (b *fbuild) markEnd(v int, ti *check.TypeInfo) {
	if ti == nil || !b.f.Vars[v].Kind.Ref || !check.HoldsChannelEnd(b.cr, ti) {
		return
	}
	if b.endVars == nil {
		b.endVars = map[int]bool{}
	}
	b.endVars[v] = true
}

// keepScopes reads, at the current point, every end-holding binding the
// scopes from depth up declared (R-13-CLIFE-1: a binding's reference to
// a channel end is dropped when the block that declares it ends, by
// reaching its end or by a return, exit or next leaving it). The read is
// a `keep`, which borrows its operand and does nothing: the binding's
// liveness, and so its drop, reaches the block's end, where a last-use
// drop would close the channel early.
func (b *fbuild) keepScopes(depth int) {
	if len(b.endVars) == 0 {
		return
	}
	if depth == 0 {
		for _, v := range b.pinnedOuter {
			b.op(CPrim, "keep", nil, false, nil, Arg{v, Val})
		}
	}
	for i := len(b.scopes) - 1; i >= depth; i-- {
		for _, name := range b.scopes[i] {
			if v, ok := b.vars[name]; ok && b.endVars[v] {
				b.op(CPrim, "keep", nil, false, nil, Arg{v, Val})
			}
		}
	}
}

func (b *fbuild) bindName(name string, v int) {
	if _, ok := b.vars[name]; !ok && len(b.scopes) > 0 {
		b.scopes[len(b.scopes)-1] = append(b.scopes[len(b.scopes)-1], name)
	}
	b.vars[name] = v
}

func (b *fbuild) stmt(s parse.Stmt) {
	switch st := s.(type) {
	case *parse.TypedVarDecl:
		if b.deferYieldBinding(st) {
			return
		}
		b.declare(st, st.Name.Name, st.Typ, st.Init)
	case *parse.MutableVarDecl:
		b.declare(st, st.Name.Name, st.Typ, st.Init)
	case *parse.NameBindStmt:
		if b.releasingUpdate(st) {
			return
		}
		saved := b.rebind
		if rb, ok := b.rebindTarget(st); ok {
			b.rebind = rb
		} else {
			b.rebind = rebindCtx{}
		}
		v := b.expr(st.RHS)
		b.rebind = saved
		if id, ok := st.LHS.(*parse.IdentExpr); ok && !updatesOf(st.RHS, id.Name.Name) {
			// (an update of the variable itself, `xs = op(xs, …)`, is the
			// D-RC-4 rewrite: in place on a sole holder, else a new copy,
			// its result the variable's own either way)
			if dst, ok := b.vars[id.Name.Name]; ok {
				v = b.own(dst, v, st)
			}
		}
		b.store(st.LHS, v, st)
	case *parse.CompoundAssignStmt:
		b.compound(st)
	case *parse.DestructureStmt:
		b.destructure(st)
	case *parse.ExprStmt:
		b.exprStmt(st.Expr)
	case *parse.IfStmt:
		b.ifStmt(st)
	case *parse.CaseStmt:
		b.caseStmt(st, b.tryCaseRecord(st))
	case *parse.LoopStmt:
		b.loop(st.Label.Name, nil, nil, st.Body)
	case *parse.WhileStmt:
		b.loop(st.Label.Name, st.Cond, st.Invariants, st.Body)
	case *parse.ForStmt:
		b.forStmt(st)
	case *parse.ReturnStmt:
		var vs []int
		if call, ok := oneCall(st.Values); ok && len(b.f.Results) > 1 && b.acc < 0 {
			// `return f(…)` of a function with several results
			vs = b.call(call, b.f.Results)
		} else {
			for _, e := range st.Values {
				vs = append(vs, b.expr(e))
			}
		}
		b.ret(vs, st)
	case *parse.ExitWhenStmt:
		lc := b.loopFor(st.Label.Name)
		b.condJumpLeaving(st.Cond, lc.exit, lc.depth, lc.withs-lc.suspendedWiths)
	case *parse.NextWhenStmt:
		if len(b.loops) == 0 {
			b.refuse("next-outside-loop")
		}
		lc := b.loops[len(b.loops)-1]
		b.condJumpLeaving(st.Cond, lc.cont, lc.depth, lc.withs)
	case *parse.AssertStmt:
		c := b.expr(st.Cond)
		b.op(CCheck, "assert", st, true, nil, Arg{c, Val})
	case *parse.PanicStmt:
		b.panicStmt(st)
	case *parse.TryStmt:
		b.tryStmt(st)
	case *parse.WithStmt:
		b.withStmt(st)
	case *parse.YieldStmt:
		if b.yieldConsumer != nil {
			values := make([]int, 1+len(st.More))
			values[0] = b.expr(st.Value)
			for i, expr := range st.More {
				values[i+1] = b.expr(expr)
			}
			b.yieldConsumer(st, values)
			return
		}
		if b.bl.Lazy == LazyCoroutine && b.fd.Yields {
			values := []int{b.expr(st.Value)}
			for _, m := range st.More {
				values = append(values, b.expr(m))
			}
			b.coroYield(st, values)
			return
		}
		if b.acc < 0 {
			b.refuse("yield-outside-generator")
		}
		args := []Arg{{b.acc, Consume}, {b.expr(st.Value), Val}}
		for _, m := range st.More {
			args = append(args, Arg{b.expr(m), Val})
		}
		t := b.op1(CUpdate, "yield", st, true, b.f.Vars[b.acc].Kind, args...)
		b.bind(b.acc, t, st)
	case *parse.YieldFromStmt:
		if b.yieldConsumer != nil {
			if b.delegateYieldSource(st) {
				return
			}
			b.iterate(&parse.ForStmt{Span: st.Span, Var: parse.Ident{Name: "_"}, Iter: st.Iter}, func(_ []parse.Ident, _ []Kind, elements []int) {
				b.yieldConsumer(st, elements)
			})
			return
		}
		if b.bl.Lazy == LazyCoroutine && b.fd.Yields {
			b.coroYieldFrom(st)
			return
		}
		if b.acc < 0 {
			b.refuse("yield-outside-generator")
		}
		if ti := check.AsList(b.typeOf(st.Iter)); ti != nil {
			switch ti.Kind {
			case check.TkSet:
				b.yieldFromIterator(st, ti)
				return
			case check.TkCollection:
				if b.cr.CollectBinds[st.Iter] == nil {
					b.yieldFromIterator(st, ti)
					return
				}
			case check.TkClass:
				if check.IterableClassElement(b.cr, ti) != nil {
					b.yieldFromIterator(st, ti)
					return
				}
			case check.TkRange:
				if _, literal := st.Iter.(*parse.RangeExpr); !literal && check.RangeValueElem(b.cr, st.Iter) != nil {
					b.yieldFromIterator(st, ti)
					return
				}
			}
		}
		src := b.expr(st.Iter)
		t := b.op1(CUpdate, "yield-from", st, true, b.f.Vars[b.acc].Kind, Arg{b.acc, Consume}, Arg{src, Val})
		b.bind(b.acc, t, st)
	case *parse.SelectStmt:
		b.selectStmt(st)
	case *parse.RespondStmt:
		r := b.expr(st.Request)
		v := b.expr(st.Value)
		b.op(CCall, "respond", st, true, nil, Arg{r, Val}, Arg{v, Val})
	case *parse.NestedFuncStmt:
		// built as a function of its own (Functions); nothing runs here
	case *parse.SpawnStmt:
		b.refuse("spawn")
	default:
		b.refuse("stmt-%s", nodeName(s))
	}
}

func oneCall(es []parse.Expr) (*parse.CallExpr, bool) {
	if len(es) != 1 {
		return nil, false
	}
	c, ok := es[0].(*parse.CallExpr)
	return c, ok
}

func (b *fbuild) declare(d parse.Node, name string, typ parse.TypeExpr, init parse.Expr) {
	ti := b.declType(d, typ)
	var k Kind
	wk, written := Kind{}, false
	if ti == nil && typ != nil {
		// the written type decides a declaration's kind, before its
		// initialiser's (`m: Either = TagA(5)` is the union, not TagA)
		wk, written = b.writtenKind(typ)
	}
	if ti == nil && !written && init != nil {
		ti = b.typeOf(init)
	}
	switch {
	case ti != nil:
		k = b.kind(ti, "local")
	case written:
		k = wk
	default:
		k = b.poly("decl")
	}
	v := b.f.NewVar(name, k)
	b.markEnd(v, b.bindingType(d, name, ti))
	if k.Ref && check.IsBounded(b.bindingType(d, name, ti)) {
		if b.bounded == nil {
			b.bounded = map[int]bool{}
		}
		b.bounded[v] = true
		b.f.Vars[v].Bounded = true
	}
	if init == nil {
		if k.Ref {
			b.refuse("uninitialised-ref-local")
		}
		b.add(&Instr{Op: IConst, T: []int{v}, Src: d})
		b.bindName(name, v)
		return
	}
	x := b.expr(init)
	if _, mut := d.(*parse.MutableVarDecl); mut {
		b.markMutable(v)
		x = b.own(v, x, d)
	}
	b.bindName(name, v)
	b.bind(v, x, d)
}

// store assigns the value v to the place lhs: a variable (a move), or a
// field or element of a place (a functional update of the place's value,
// stored back: the D-RC-4 rewrite, docs/spec/design/rc_reliability.md 2.2).
func (b *fbuild) store(lhs parse.Expr, v int, at parse.Node) {
	switch x := lhs.(type) {
	case *parse.IdentExpr:
		if x.Name.Name == "_" {
			return // `_ = e`: the value is discarded (dropped where it dies)
		}
		dst, ok := b.vars[x.Name.Name]
		if !ok {
			b.refuse("assign-nonlocal")
		}
		if b.borParams[x.Name.Name] {
			b.refuse("assign-borrowed-param")
		}
		b.bind(dst, v, at)
	case *parse.IndexExpr:
		if x.Via != "" {
			b.refuse("store-via-%s", x.Via)
		}
		if id, ok := x.Array.(*parse.IdentExpr); ok && b.releasableMap(b.typeOf(x.Array)) {
			// `m[k] = v` on a Releasable map (R-15-WITH-24): in place on
			// m, the value moved in, the replaced one released
			mv, ok := b.vars[id.Name.Name]
			if !ok || b.borParams[id.Name.Name] {
				b.refuse("releasing-store-place")
			}
			idx := b.expr(x.Index)
			b.op(CCall, "store-releasing", at, true, nil, Arg{mv, Loan}, Arg{idx, Val}, Arg{v, Consume})
			b.lastInstr().Takes = b.bl.U.Linear(b.f.Vars[v].Kind)
			return
		}
		base := b.placeValue(x.Array)
		idx := b.expr(x.Index)
		k := b.f.Vars[base].Kind
		t := b.op1(CUpdate, "store-element", at, true, k, Arg{base, Consume}, Arg{idx, Val}, Arg{v, Consume})
		if id, ok := x.Array.(*parse.IdentExpr); ok && b.uniqueIn[b.vars[id.Name.Name]] > 0 {
			b.lastInstr().Unique = true
			b.lastInstr().Pin = b.pinOf[b.vars[id.Name.Name]]
		}
		b.store(x.Array, t, at)
	case *parse.MemberExpr:
		base := b.placeValue(x.Object)
		k := b.f.Vars[base].Kind
		t := b.op1(CUpdate, "store-field:"+x.Member.Name, at, true, k, Arg{base, Consume}, Arg{v, Consume})
		b.store(x.Object, t, at)
	default:
		b.refuse("store-%s", nodeName(lhs))
	}
}

// argValue is a call argument's operand: its value, or, for a runtime
// record's field given where the call takes an address (R-16-INTR-17,
// check's RecordFieldAddress), the field's address.
func (b *fbuild) argValue(e parse.Expr) int {
	if m, ok := e.(*parse.MemberExpr); ok && b.cr.RecordFieldAddress[e] != nil {
		obj := b.expr(m.Object)
		return b.op1(CGet, "field-address:"+m.Member.Name, m, false, Raw, Arg{obj, Val})
	}
	return b.expr(e)
}

// placeValue is the current value of a place, as an operand an update may
// consume: a variable itself, or a projection of its value (owned).
func (b *fbuild) placeValue(e parse.Expr) int {
	if id, ok := e.(*parse.IdentExpr); ok {
		if v, ok := b.vars[id.Name.Name]; ok {
			return v
		}
	}
	return b.expr(e)
}

func (b *fbuild) compound(st *parse.CompoundAssignStmt) {
	cur := b.expr(st.LHS)
	r := b.expr(st.RHS)
	k, unit := b.exprKind(st.LHS)
	if unit {
		b.refuse("compound-unit")
	}
	opName := "compound"
	if st.Op == scan.AMP_EQ {
		opName = "concat"
	}
	t := b.op1(CPrim, opName, st, true, k, Arg{cur, Val}, Arg{r, Val})
	b.store(st.LHS, t, st)
}

// destructureKinds is the kind of each result a destructuring (or a `with`
// binding of several results) takes from call, and the callee's type.
func (b *fbuild) destructureKinds(call *parse.CallExpr, st *parse.DestructureStmt) ([]Kind, *check.TypeInfo) {
	ft := b.calleeType(call)
	var ks []Kind
	if ft != nil && len(ft.Returns) == len(st.Names) {
		for i, r := range ft.Returns {
			if r != nil && r.Kind == check.TkTypeParam {
				// a generic callee's result `T` (`both(a, b) return T,
				// T`): the kind of its target, which the instance's type
				// argument is
				if k, ok := b.targetKind(st, i); ok {
					ks = append(ks, k)
					continue
				}
			}
			ks = append(ks, b.kind(r, "destructure"))
		}
	} else {
		// a callee the checker did not type (a callback's bridge): the
		// targets' declared kinds, else poly
		for i, id := range st.Names {
			if v, ok := b.vars[id.Name]; ok {
				ks = append(ks, b.f.Vars[v].Kind)
			} else if i < len(st.Types) && st.Types[i] != nil {
				if k, ok := b.writtenKind(st.Types[i]); ok {
					ks = append(ks, k)
					continue
				}
				ks = append(ks, b.poly("destructure"))
			} else {
				ks = append(ks, b.poly("destructure"))
			}
		}
	}
	return ks, ft
}

func (b *fbuild) destructure(st *parse.DestructureStmt) {
	call, ok := st.RHS.(*parse.CallExpr)
	if !ok {
		b.refuse("destructure-%s", nodeName(st.RHS))
	}
	ks, ft := b.destructureKinds(call, st)
	ts := b.call(call, ks)
	for i, id := range st.Names {
		if id.Name == "_" {
			continue
		}
		dst, ok := b.vars[id.Name]
		// a declaring destructure: each target its annotation, or the one
		// shared annotation (`first, second: Tally = pair()`)
		if (i < len(st.Types) && st.Types[i] != nil) || (!ok && len(st.Types) > 0) {
			dst = b.f.NewVar(id.Name, ks[i])
			ok = true
			ti := b.bindingType(st, id.Name, nil)
			if ti == nil && ft != nil && i < len(ft.Returns) {
				ti = ft.Returns[i]
			}
			b.markEnd(dst, ti)
		}
		if !ok {
			b.refuse("destructure-target")
		}
		b.bind(dst, b.own(dst, ts[i], st), st)
		b.bindName(id.Name, dst)
	}
}

func (b *fbuild) exprStmt(e parse.Expr) {
	if call, ok := e.(*parse.CallExpr); ok {
		k, unit := b.exprKindOpt(call)
		if unit {
			b.call(call, nil)
			return
		}
		b.call(call, []Kind{k})
		return
	}
	b.expr(e)
}

// exprKindOpt is exprKind for a call statement, whose result may be
// discarded (a Unit call, a multi-result call bound to `_`).
func (b *fbuild) exprKindOpt(call *parse.CallExpr) (Kind, bool) {
	ti := b.typeOf(call)
	if ti == nil {
		if ft := b.calleeType(call); ft != nil && len(ft.Returns) == 0 {
			return Raw, true
		}
		if m, ok := call.Func.(*parse.MemberExpr); ok && m.Member.Name == "release" {
			if id, ok := m.Object.(*parse.IdentExpr); ok && id.Name.Name == "Task" &&
				b.qualifier(m.Object) && len(call.Args) == 1 {
				return Raw, true
			}
			if b.qualifier(m.Object) && len(call.Args) == 1 {
				if field, ok := call.Args[0].Value.(*parse.MemberExpr); ok {
					if ti := b.typeOf(field); ti != nil && ti.Kind == check.TkClass &&
						check.IsReleasableType(b.cr, b.scope(), ti) {
						return Raw, true
					}
				}
			}
		}
		if k, ok := b.candidateKind(call); ok {
			return k, false
		}
		if oirDebug != "" {
			fmt.Fprintf(os.Stderr, "oir: untyped call %s (%T) at %d\n", calleeName(call), call.Func, call.Span.Start)
		}
		return b.poly("call"), false
	}
	if ti.Kind == check.TkUnit {
		return Raw, true
	}
	return b.kind(ti, "call"), false
}

func (b *fbuild) ifStmt(st *parse.IfStmt) {
	join := b.block("if.end")
	type arm struct {
		cond parse.Expr
		body *parse.Block
	}
	arms := []arm{{st.Cond, st.Then}}
	for _, e := range st.Elsifs {
		arms = append(arms, arm{e.Cond, e.Body})
	}
	for _, a := range arms {
		c := b.expr(a.cond)
		then := b.block("then")
		next := b.block("else")
		b.cbr(c, then, next, a.cond)
		b.at(then)
		b.stmts(a.body)
		if !b.isDone() {
			b.gotoB(join)
		}
		b.at(next)
	}
	b.stmts(st.Else)
	if !b.isDone() {
		b.gotoB(join)
	}
	b.at(join)
}

// caseStmt dispatches on the subject (read, borrowed) to the arms: each
// `when` is a test of the subject, the last unmatched path joins the end
// (an exhaustive case never takes it; the edge is well formed either way).
// reraise >= 0 is a try handler's record: an unmatched payload re-raises
// it instead.
func (b *fbuild) caseStmt(st *parse.CaseStmt, reraise int) {
	subj := b.wholeRead(st.Subject)
	join := b.block("case.end")
	for _, w := range st.Whens {
		if w.Pattern.Others {
			b.stmts(w.Body)
			if !b.isDone() {
				b.gotoB(join)
			}
			b.at(join)
			return
		}
		args := []Arg{{subj, Val}}
		for _, v := range w.Pattern.Values {
			if isTypeName(b.cr, v) || b.namesVariant(st.Subject, v) {
				continue
			}
			args = append(args, Arg{b.expr(v), Val})
		}
		// (an `@U` narrowed to present: a debug build tests its box)
		checkSubject := b.debugUnionRead(st.Subject) || b.debugOptionalRead(st.Subject)
		c := b.op1(CPrim, "case-match", w.Body, checkSubject, Raw, args...)
		arm := b.block("when")
		next := b.block("when.next")
		b.cbr(c, arm, next, w.Body)
		b.at(arm)
		restore := b.narrowPayload(st.Subject, w.Pattern, w.Body)
		b.stmts(w.Body)
		restore()
		if !b.isDone() {
			b.gotoB(join)
		}
		b.at(next)
	}
	if reraise >= 0 {
		// no arm matched: the handler's panic goes on unchanged
		// (R-15-TRY-9)
		b.op(CPrim, "reraise", st, false, nil, Arg{reraise, Val})
		b.raise(reraise, st)
	} else {
		if b.bl.CheckRefinedReads {
			// every `case` without `when others` is exhaustive
			// (R-10-CASE-1): a debug build traps where a change made at a
			// stop leaves the subject matching no arm
			b.op(CCheck, "case-unmatched", st, true, nil)
		}
		b.gotoB(join)
	}
	b.at(join)
}

// tryCaseRecord returns the panic record of the `try` whose payload binder
// st's subject names, else -1. A panic such a case does not match goes on
// unchanged (R-15-TRY-9): a member the inferred union missed (an analysis
// gap, R-15-TRY-11) re-raises, it never falls through the handler. A
// `with` handler is excluded: its panic always goes on after the handler
// (R-15-WITH-2), through the releases still owed.
func (b *fbuild) tryCaseRecord(st *parse.CaseStmt) int {
	id, ok := st.Subject.(*parse.IdentExpr)
	if !ok {
		return -1
	}
	sym := b.cr.Refs[id]
	if sym == nil {
		return -1
	}
	if d, ok := sym.Decl.(*parse.TryStmt); !ok || d.PanicVar.Name != sym.Name {
		return -1
	}
	if pv, ok := b.handlerRecord(id); ok {
		return pv
	}
	return -1
}

// namesVariant reports whether a `when` value names a variant of the
// union subject (`when Move`, `when Command.Quit`): the test reads the
// subject's tag, the name is no value to evaluate.
func (b *fbuild) namesVariant(subject, v parse.Expr) bool {
	ti := b.typeOf(subject)
	if ti == nil || len(ti.Cases) == 0 {
		return false
	}
	name := ""
	switch x := v.(type) {
	case *parse.IdentExpr:
		name = x.Name.Name
	case *parse.MemberExpr:
		name = x.Member.Name
	default:
		return false
	}
	for _, c := range ti.Cases {
		if c.Name == name {
			return true
		}
	}
	return false
}

// isTypeName reports whether a `when` value is a type (union dispatch by
// member type or variant name), which the case-match test reads by itself.
func isTypeName(cr *check.CheckResult, e parse.Expr) bool {
	if id, ok := e.(*parse.IdentExpr); ok {
		if sym := cr.Refs[id]; sym != nil && sym.Kind == check.SymType {
			return true
		}
	}
	// a package-qualified type name (`when Panic.StackExhausted`)
	if _, ok := e.(*parse.MemberExpr); ok && TypeNamed(cr, e) != nil {
		return true
	}
	return false
}

func (b *fbuild) loopFor(label string) loopCtx {
	for i := len(b.loops) - 1; i >= 0; i-- {
		if label == "" || b.loops[i].label == label {
			return b.loops[i]
		}
	}
	b.refuse("exit-outside-loop")
	return loopCtx{}
}

// condJump jumps to target when cond holds (or always).
func (b *fbuild) condJump(cond parse.Expr, target int) {
	if cond == nil {
		b.gotoB(target)
		b.at(b.block("after.jump"))
		return
	}
	c := b.expr(cond)
	cont := b.block("cont")
	b.cbr(c, target, cont, cond)
	b.at(cont)
}

// condJumpLeaving is condJump for an `exit` or `next` that leaves the
// scopes from depth up: their end-holding bindings are kept to the jump
// (keepScopes) on the edge that takes it.
func (b *fbuild) condJumpLeaving(cond parse.Expr, target, depth, withs int) {
	if !b.keepsFrom(depth) && len(b.withs) == withs {
		b.condJump(cond, target)
		return
	}
	edge := b.block("leave")
	if cond == nil {
		b.gotoB(edge)
	} else {
		c := b.expr(cond)
		cont := b.block("cont")
		b.cbr(c, edge, cont, cond)
		defer b.at(cont)
	}
	b.at(edge)
	b.leaveWiths(withs)
	b.keepScopes(depth)
	b.gotoB(target)
	if cond == nil {
		b.at(b.block("after.jump"))
	}
}

// leaveWiths releases the bindings of the `with`s from n up, innermost
// first, on a path that leaves their bodies: each release raises to the
// context outside its own `with` (R-15-WITH-13).
func (b *fbuild) leaveWiths(n int) {
	saved, inline, copy := b.tries, b.inline, b.scopeCopy
	for i := len(b.withs) - 1; i >= n && !b.isDone(); i-- {
		w := b.withs[i]
		b.tries = append([]tryCtx(nil), saved[:w.tries]...)
		b.inline, b.scopeCopy = w.inline, w.scopeCopy
		w.leave()
	}
	b.tries, b.inline, b.scopeCopy = saved, inline, copy
}

// keepsFrom reports an end-holding binding in the scopes from depth up.
func (b *fbuild) keepsFrom(depth int) bool {
	for i := len(b.scopes) - 1; i >= depth && len(b.endVars) > 0; i-- {
		for _, name := range b.scopes[i] {
			if v, ok := b.vars[name]; ok && b.endVars[v] {
				return true
			}
		}
	}
	return false
}

// loop builds `loop` / `while`: head (condition, invariants), body, back
// edge. extra runs at the end of each iteration before the back edge.
func (b *fbuild) loop(label string, cond parse.Expr, invs []parse.Expr, body *parse.Block) {
	h := b.block("loop.head")
	exit := b.block("loop.exit")
	defer b.hoistUnique(body, loopNodes(body, cond, invs)...)()
	rec := &Loop{Pre: b.cur, Head: h, Exit: exit, Cont: -1, Body: -1, Src: body, Kind: LoopWhile}
	b.f.Loops = append(b.f.Loops, rec)
	b.gotoB(h)
	b.at(h)
	for _, inv := range invs {
		c := b.expr(inv)
		b.op(CCheck, "invariant", inv, true, nil, Arg{c, Val})
	}
	if cond != nil {
		c := b.expr(cond)
		bodyB := b.block("loop.body")
		b.cbr(c, bodyB, exit, cond)
		b.at(bodyB)
	}
	// a back edge is a preemption point (a kill is a panic edge, plan 2.3)
	b.loops = append(b.loops, loopCtx{label: label, cont: h, exit: exit, depth: len(b.scopes), withs: len(b.withs)})
	rec.Body = b.cur
	b.stmts(body)
	b.loops = b.loops[:len(b.loops)-1]
	if !b.isDone() {
		b.op(CPrim, "preempt", body, true, nil)
		rec.Cont = b.cur
		b.gotoB(h)
	}
	b.at(exit)
}

// glyphEnumElem reports a List type of a glyph enumeration's members.
func glyphEnumElem(t *check.TypeInfo) bool {
	el := t.Elem
	if el == nil && len(t.Params) > 0 {
		el = t.Params[0]
	}
	return el != nil && el.Kind == check.TkEnum && el.EnumGlyphs != nil
}

// fnField reports a member expression naming a function-valued field of
// its object's group or class.
func (b *fbuild) fnField(m *parse.MemberExpr) bool {
	ot := b.typeOf(m.Object)
	if ot == nil || (ot.Kind != check.TkGroup && ot.Kind != check.TkClass) {
		return false
	}
	for _, f := range ot.Fields {
		if f.Name == m.Member.Name {
			return f.Type != nil && f.Type.Kind == check.TkFunc
		}
	}
	return false
}

// wideRangeBound reports a range literal `lo..hi` with a bound that may be
// carried at 128 bits (an `Integral` or `Count` value other than a
// literal): its iterator checks it into the word it walks.
func (b *fbuild) wideRangeBound(x parse.Expr) bool {
	r, ok := x.(*parse.RangeExpr)
	if !ok {
		return false
	}
	for _, e := range []parse.Expr{r.Low, r.High} {
		if _, lit := e.(*parse.IntLiteral); lit {
			continue
		}
		ti := b.typeOf(e)
		if ti == nil || ti.Kind == check.TkBad {
			return true // (an untyped bound: a call's `Integral` result)
		}
		if (ti.Kind != check.TkIntegral && ti.Kind != check.TkCountable) || check.IsWord(ti) {
			continue // (a word's loop walks the word)
		}
		return true // (an `Integral` value may be carried at 128 bits: a parameter, a call's result)
	}
	return false
}

// forStmt: the iteration protocol, the same for every source (D-RC-12):
// an iterator owning its own reference to the source (so the loop sees the
// source's value at entry, the snapshot), advanced by loan; each step
// returns whether an element exists and the element, owned.
func (b *fbuild) forStmt(st *parse.ForStmt) {
	body := func(names []parse.Ident, eks []Kind, elements []int) {
		for i, n := range names {
			if n.Name == "_" || n.Name == "" {
				continue
			}
			v := b.f.NewVar(n.Name, eks[i])
			b.bind(v, elements[i], st)
			b.bindName(n.Name, v)
		}
		b.stmts(st.Body)
	}
	if b.consumeYieldLoop(st, body) {
		return
	}
	if view, ok := st.Iter.(*parse.IndexExpr); ok && view.Via == "at" && len(st.Vars()) == 1 && st.Step == nil {
		if elem := b.atViewElement(view); elem != nil {
			b.iterateAtView(st, view, elem, nil, body)
			return
		}
	}
	b.iterate(st, body)
}

func (b *fbuild) atViewElement(view *parse.IndexExpr) *check.TypeInfo {
	collection := check.AsList(b.typeOf(view.Array))
	if collection == nil {
		return nil
	}
	switch collection.Kind {
	case check.TkSequence:
		return elemOf(collection)
	case check.TkCollection:
		if collection.Value == nil && len(collection.Params) == 2 {
			return collection.Params[1]
		}
		return collection.Value
	}
	return nil
}

// Snapshot the collection once and look up exactly the positions or keys
// requested by the consumer.
func (b *fbuild) iterateAtView(loop *parse.ForStmt, view *parse.IndexExpr, elem *check.TypeInfo, afterSelector func(), body func([]parse.Ident, []Kind, []int)) {
	src := b.expr(view.Array)
	snapshot := b.f.NewVar("", b.f.Vars[src].Kind)
	b.bind(snapshot, src, view.Array)
	positions := &parse.ForStmt{Span: loop.Span, Iter: view.Index, Var: parse.Ident{Name: "_"},
		Label: loop.Label, Invariants: loop.Invariants}
	selectItem := func(_ []parse.Ident, _ []Kind, keys []int) {
		k := b.kind(elem, "at-element")
		selected := b.op1(CGet, "at-element", view, true, k, Arg{snapshot, Val}, Arg{keys[0], Val})
		body(loop.Vars(), []Kind{k}, []int{selected})
	}
	source, deferred := b.yieldSources[view]
	if !deferred {
		selection := b.selectYieldSource(view.Index, yieldPlainScope)
		if selection.producer != nil && len(selection.elements) == 1 {
			source = b.prepareYieldSelection(selection)
		}
	}
	if source.producer != nil {
		if afterSelector != nil {
			afterSelector()
		}
		b.consumePreparedYieldLoop(positions, source, deferred, selectItem)
		return
	}
	b.iterateAfterSource(positions, afterSelector, selectItem)
}

// collectAtView consumes each position or key before advancing the selector.
func (b *fbuild) collectAtView(view *parse.IndexExpr, elem *check.TypeInfo) int {
	loop := &parse.ForStmt{Span: view.Span, Iter: view, Var: parse.Ident{Name: "_"}}
	kind := b.result(view)
	var out int
	allocate := func() {
		out = b.op1(CNew, "yield-accumulator", view, true, kind)
	}
	b.iterateAtView(loop, view, elem, allocate, func(_ []parse.Ident, _ []Kind, selected []int) {
		next := b.op1(CUpdate, "yield", view, true, kind, Arg{out, Consume}, Arg{selected[0], Val})
		b.bind(out, next, view)
	})
	return out
}

func (b *fbuild) yieldFromIterator(st *parse.YieldFromStmt, ti *check.TypeInfo) {
	loop := &parse.ForStmt{Span: st.Span, Iter: st.Iter, Var: parse.Ident{Name: "_"}}
	if ti.Kind == check.TkCollection {
		loop.Var2 = parse.Ident{Name: "_"}
	}
	b.iterate(loop, func(_ []parse.Ident, _ []Kind, elements []int) {
		args := []Arg{{b.acc, Consume}}
		for _, v := range elements {
			args = append(args, Arg{v, Val})
		}
		t := b.op1(CUpdate, "yield", st, true, b.f.Vars[b.acc].Kind, args...)
		b.bind(b.acc, t, st)
	})
}

func (b *fbuild) iterate(st *parse.ForStmt, body func([]parse.Ident, []Kind, []int)) {
	b.iterateAfterSource(st, nil, body)
}

func (b *fbuild) iterateAfterSource(st *parse.ForStmt, afterSource func(), body func([]parse.Ident, []Kind, []int)) {
	b.pushScope() // (the loop's own: a Releasable iterator's, below)
	defer b.popScope()
	src := b.expr(st.Iter)
	if afterSource != nil {
		afterSource()
	}
	itArgs := []Arg{{src, Val}}
	if st.Step != nil {
		itArgs = append(itArgs, Arg{b.expr(st.Step), Val})
	}
	itTI := b.typeOf(st.Iter)
	itKind := Raw
	if itTI == nil {
		itKind = b.poly("for-source")
	} else if k := b.kind(itTI, "for-source"); k.Ref {
		itKind = kCounted
		if b.bl.U.Linear(k) && itTI.Kind == check.TkClass {
			// a Releasable iterator object (R-11-YIELD-13): the loop's
			// hidden binding owns it, a `with mutable` binding released
			// when the loop ends by any path (R-10-LOOP-4)
			itKind = k
			itArgs[0].M = Consume
		}
	}
	// (a `step` is checked when the iteration starts: StepZero)
	// (a range literal's bound computed past the 64-bit word, an
	// `Integral` result, is checked into the word: RangeOverflow)
	it := b.op1(CIter, "iterator", st, itKind.Ref || st.Step != nil || b.wideRangeBound(st.Iter), itKind, itArgs...)
	rec := &Loop{Iter: b.lastInstr(), IterVar: it, Pre: b.cur, Src: st, Kind: LoopFor, Cont: -1, Body: -1}
	b.f.Loops = append(b.f.Loops, rec)
	linearIt := b.bl.U.Linear(itKind)
	if linearIt {
		// held to the loop's end by every path that leaves it (an exit, a
		// return: keepScopes), released there, not after its last step
		if b.endVars == nil {
			b.endVars = map[int]bool{}
		}
		b.endVars[it] = true
		b.bindName(fmt.Sprintf(".for.iter.%d", it), it)
	}
	// the element variables
	names := st.Vars()
	var eks []Kind
	for i, n := range names {
		eks = append(eks, b.forVarKind(st, n, i, itTI))
	}
	h := b.block("for.head")
	exit := b.block("for.exit")
	cont := b.block("for.next")
	defer b.hoistUnique(st, loopNodes(st.Body, nil, st.Invariants)...)()
	rec.Head, rec.Exit, rec.Cont = h, exit, cont
	b.gotoB(h)
	b.at(h)
	for _, inv := range st.Invariants {
		c := b.expr(inv)
		b.op(CCheck, "invariant", inv, true, nil, Arg{c, Val})
	}
	rs := b.op(CIter, "next", st, itKind.Ref, append([]Kind{Raw}, eks...), Arg{it, Loan})
	rec.Next = b.lastInstr()
	bodyB := b.block("for.body")
	rec.Body = bodyB
	b.cbr(rs[0], bodyB, exit, st)
	b.at(bodyB)
	b.pushScope()
	b.loops = append(b.loops, loopCtx{label: st.Label.Name, cont: cont, exit: exit, depth: len(b.scopes), withs: len(b.withs)})
	body(names, eks, rs[1:])
	b.loops = b.loops[:len(b.loops)-1]
	b.popScope()
	if !b.isDone() {
		b.gotoB(cont)
	}
	b.at(cont)
	b.op(CPrim, "preempt", st, true, nil)
	b.gotoB(h)
	b.at(exit)
}

// forVarKind is the kind of the i-th `for` variable.
func (b *fbuild) forVarKind(st *parse.ForStmt, n parse.Ident, i int, src *check.TypeInfo) Kind {
	var ti *check.TypeInfo
	if sym := b.cr.Symbols[st]; sym != nil && i == 0 && sym.Type != nil && sym.Type.Kind != check.TkBad {
		ti = sym.Type
	}
	if ti == nil && st.Body != nil {
		// the variable's uses in the body carry its type
		ti = useType(b, st.Body, n.Name)
	}
	if ti == nil && i == 0 {
		ti = check.RangeValueElem(b.cr, st.Iter)
	}
	if ti == nil && i == 0 && src != nil {
		switch check.AsList(src).Kind {
		case check.TkSequence, check.TkSet:
			ti = elemOf(check.AsList(src)) // a String's elements are CodePoints
		case check.TkContract:
			// an `Iterable(T)` value (the List it accumulates): T
			if check.IsIterableContract(b.cr, src) && len(st.Vars()) == 1 {
				ti = src.Params[0]
			}
		case check.TkRange, check.TkIntegral, check.TkCountable, check.TkEnum, check.TkChar, check.TkByte:
			ti = src
		}
	}
	if ti == nil && i == 0 && src != nil && src.Kind == check.TkClass && len(st.Vars()) == 1 {
		// a class implementing Iterator(T) (R-10-LOOP-4): the T of its
		// `next(mutable it) return @T`
		ti = b.classIterElem(src)
		if ti == nil {
			ti = check.IterableClassElement(b.cr, src)
		}
	}
	if ti == nil && src != nil && src.Kind == check.TkCollection && len(st.Vars()) == 2 {
		// `for k, v in m` over a Map: the entry's key, then its value
		// (an unused `_` included: the step's result has that type)
		kt, vt := src.Key, src.Value
		if kt == nil && len(src.Params) > 0 {
			kt = src.Params[0]
		}
		if vt == nil && len(src.Params) > 1 {
			vt = src.Params[1]
		}
		if i == 0 {
			ti = kt
		} else {
			ti = vt
		}
	}
	if ti == nil {
		// an unused loop variable: its value is a scalar or a reference
		// the step drops at once; a reference is the safe reading
		if src != nil && isScalarSource(src) {
			return Raw
		}
		return kCounted
	}
	return b.kind(ti, "for-var")
}

// classIterElem is the element type of the class cls implementing
// Iterator(T): the T of the one visible `next(mutable it: cls) return @T`;
// nil when there is not exactly one.
func (b *fbuild) classIterElem(cls *check.TypeInfo) *check.TypeInfo {
	sc := b.scope()
	if sc == nil {
		return nil
	}
	want := b.cr.DeclForType(cls)
	same := func(t *check.TypeInfo) bool {
		if t == cls {
			return true
		}
		if want != nil {
			return b.cr.DeclForType(t) == want
		}
		// (a class of a used package: its name and kind)
		return t != nil && t.Kind == check.TkClass && check.DisplayName(b.cr, t) == check.DisplayName(b.cr, cls)
	}
	var out *check.TypeInfo
	n := 0
	cands := sc.LookupAll("next")
	if ts := b.cr.SymbolForType(cls); ts != nil && ts.Scope != nil {
		// (a class of a used package: its package's `next`)
		cands = append(cands, ts.Scope.LookupAll("next")...)
	}
	seen := map[*parse.FunctionDecl]bool{}
	for _, sym := range cands {
		fd, ok := sym.Decl.(*parse.FunctionDecl)
		if ok && seen[fd] {
			continue
		}
		if ok {
			seen[fd] = true
		}
		if !ok || sym.Kind != check.SymFunction || sym.Type == nil || len(fd.Params) != 1 || !fd.Params[0].Mutable ||
			len(sym.Type.Params) != 1 || len(sym.Type.Returns) != 1 || fd.Yields {
			continue
		}
		if !same(sym.Type.Params[0]) {
			continue
		}
		r := sym.Type.Returns[0]
		if r == nil || r.Kind != check.TkRef || r.Elem == nil || r.Elem.Kind == check.TkBad || r.Elem.Kind == check.TkTypeParam {
			return nil
		}
		out = r.Elem
		n++
	}
	if n != 1 {
		return nil
	}
	return out
}

func isScalarSource(ti *check.TypeInfo) bool {
	switch ti.Kind {
	case check.TkRange, check.TkIntegral, check.TkCountable, check.TkEnum, check.TkChar, check.TkByte:
		return true
	}
	return false
}

func (b *fbuild) ret(vs []int, at parse.Node) {
	if b.acc >= 0 {
		vs = []int{b.acc}
	}
	if len(vs) != len(b.f.Results) {
		b.refuse("return-arity")
	}
	reboxed := false
	if len(b.tries) > 0 {
		// a return inside a `try` or `with` body makes its results there
		// (#1067): each result is fitted to the function's result type,
		// range-checked as a binding (R-02-ARITH-4) and taken out of a
		// frame block onto the heap by an instruction of its own, raising
		// to the body's handler, before the `with`s it leaves release
		// their bindings; the terminator then only returns them. A raise
		// there consumes nothing: the results are dropped by the
		// instruction's landing (D-RC-12), the body's handler runs.
		b.reboxResults(vs, at)
		reboxed = true
		for i, v := range vs {
			k := b.f.Results[i]
			m := Val
			if k.Ref {
				m = Consume
			}
			in := &Instr{Op: IOp, Class: CPrim, What: "ret-make", Args: []Arg{{v, m}}, Src: at, Res: i,
				T: []int{b.f.NewVar("", k)}, Raise: true}
			in.PV, in.PB = b.raiseTarget()
			b.add(in)
			vs[i] = in.T[0]
		}
	}
	// ensure clauses are checked at each normal return, reading the
	// results (f'result) and the snapshots (p'old)
	if len(b.fd.Ensures) > 0 {
		// In a debug build the return expression must read its source
		// before the postcondition runs. A breakpoint at the return may
		// edit a local or loan that supplies the result.
		if b.bl.CheckRefinedReads && !reboxed {
			for _, clause := range b.fd.Ensures {
				if _, none := clause.(*parse.NoneLit); none {
					continue
				}
				snapshotted := false
				for i, v := range vs {
					if k := b.f.Vars[v].Kind; !k.Ref {
						result := b.f.NewVar("", k)
						b.bind(result, v, at)
						vs[i] = result
						snapshotted = true
					}
				}
				if !snapshotted {
					for _, p := range b.f.Params {
						if p.Loan && !p.Kind.Ref {
							b.op(CPrim, "debug-return", at, false, nil, Arg{p.V, Val})
							break
						}
					}
				}
				break
			}
		}
		saved := b.results
		b.results = vs
		for _, e := range b.fd.Ensures {
			if _, none := e.(*parse.NoneLit); none {
				continue
			}
			in := &Instr{Op: IOp, Class: CCheck, What: "ensure", Src: e, Raise: true,
				Args: b.clauseReads(e), Rets: append([]int(nil), vs...)}
			in.PV, in.PB = b.raiseTarget()
			b.add(in)
			b.keepRangeBounds(e, in.Args)
		}
		b.results = saved
	}
	if !reboxed {
		b.reboxResults(vs, at)
	}
	// the handlers a raise at the return itself would meet: those outside
	// every `with` it leaves
	inTry := len(b.tries) > 0
	if len(b.withs) > 0 {
		inTry = b.withs[0].tries > 0
	}
	b.leaveWiths(0) // a return leaves every `with` (its releases may raise)
	// the snapshots die with the frame: read them once more so their
	// liveness reaches every return (Insert drops them there)
	b.keepScopes(0) // a return leaves every block (R-13-CLIFE-1)
	b.setTerm(Term{Tag: TRet, Xs: vs, Src: at, InTry: inTry})
	b.at(b.block("after.return"))
}

// reboxResults brings each result to the representation of its slot.
func (b *fbuild) reboxResults(vs []int, at parse.Node) {
	for i, v := range vs {
		if i < len(b.f.Results) && b.f.Vars[v].Kind != b.f.Results[i] {
			t := b.op1(CPrim, "rebox", at, b.f.Results[i].Ref, b.f.Results[i], Arg{v, Val})
			vs[i] = t
		}
	}
}

// clauseReads lists what a `require` or `ensure` clause reads: the
// parameters and locals it names, the results (f'result) and the
// snapshots (p'old). A contract clause is pure (R-11-REQUIRE-2): its
// evaluation is one check instruction borrowing them, whose temporaries
// are its own.
func (b *fbuild) clauseReads(e parse.Expr) []Arg {
	var out []Arg
	seen := map[int]bool{}
	add := func(v int) {
		if !seen[v] {
			seen[v] = true
			out = append(out, Arg{v, Val})
		}
	}
	walk(e, func(n parse.Node) bool {
		switch x := n.(type) {
		case *parse.MemberExpr:
			if v, ok := b.f.OldFields[x]; ok {
				add(v)
				return false
			}
		case *parse.AttrExpr:
			switch x.Attr.Name {
			case "result":
				for _, r := range b.results {
					add(r)
				}
				return false
			case "old":
				if id, ok := x.X.(*parse.IdentExpr); ok {
					if v, ok := b.olds[id.Name.Name]; ok {
						add(v)
						return false
					}
				}
			}
		case *parse.IdentExpr:
			if v, ok := b.vars[x.Name.Name]; ok {
				add(v)
			}
		}
		return true
	})
	return out
}

// raise sends the panic record pr to the innermost handler, or out.
func (b *fbuild) raise(pr int, at parse.Node) {
	if n := len(b.tries); n > 0 {
		t := b.tries[n-1]
		b.add(&Instr{Op: IMove, T: []int{t.pv}, Args: []Arg{{pr, Consume}}, Src: at})
		b.gotoB(t.handler)
	} else {
		b.setTerm(Term{Tag: TPanic, X: pr, Src: at})
	}
	b.at(b.block("after.panic"))
}

// reraiseHandler: `panic e` of a handler's own payload binder, in any arm.
// The caught panic goes on unchanged, its payload and PanicInfo as raised
// (R-15-TRY-10), as an unmatched payload does (R-15-TRY-9).
func (b *fbuild) reraiseHandler(pv int, st *parse.PanicStmt) {
	b.op(CPrim, "reraise", st, false, nil, Arg{pv, Val})
	b.raise(pv, st)
}

func (b *fbuild) panicStmt(st *parse.PanicStmt) {
	if b.bl.Catalogue != nil && b.bl.Catalogue(st.Value) {
		// a catalogue panic raised by name: no payload of the program's
		// (the old path's lowerPanicStmt evaluates nothing either)
		pr := b.op1(CRecv, "panic-record", st, false, b.f.PanicKind)
		b.raise(pr, st)
		return
	}
	if id, isID := st.Value.(*parse.IdentExpr); isID && st.LocationID == nil {
		if pv, ok := b.handlerRecord(id); ok {
			b.reraiseHandler(pv, st)
			return
		}
	}
	// the payload is consumed by the panic (ir.go): the record holds it,
	// and the handler binds it from there
	v := b.expr(st.Value)
	m := Val
	if b.f.Vars[v].Kind.Ref {
		m = Consume
	}
	args := []Arg{{v, m}}
	if st.LocationID != nil {
		args = append(args, Arg{b.expr(st.LocationID), Val})
	}
	// raising acquires nothing (R-15-SINK-20): the record is the task's
	// reserved block, filled from the payload
	pr := b.op1(CRecv, "panic-record", st, false, b.f.PanicKind, args...)
	b.raise(pr, st)
}

// tryStmt: the body's raising instructions have the handler as their
// panic edge; the handler owns the record and binds the payload and the
// info from it.
func (b *fbuild) tryStmt(st *parse.TryStmt) {
	pv := b.f.NewVar("panic."+st.PanicVar.Name, b.f.PanicKind)
	handler := b.block("try.handler")
	join := b.block("try.end")
	b.tries = append(b.tries, tryCtx{pv: pv, handler: handler})
	b.stmts(st.Body)
	b.tries = b.tries[:len(b.tries)-1]
	if !b.isDone() {
		b.gotoB(join)
	}
	b.at(handler)
	// the handler takes the panic (R-15-TRY-1/-4, R-15-CAT-6): a panic no
	// `try` recovers (a logic-class one) goes on from here unchanged, on
	// this check's edge, to the next handler out
	b.op(CCheck, "try-enter", st, true, nil, Arg{pv, Val})
	b.pushScope()
	var handlerScope parse.Node = st.Handler
	if st.HandlerCase != nil {
		handlerScope = st.HandlerCase
	}
	b.handlerBinders(pv, st.PanicVar, st.InfoVar, st, handlerScope)
	if st.HandlerCase != nil {
		b.caseStmt(st.HandlerCase, pv)
	} else {
		b.stmts(st.Handler)
	}
	b.popScope()
	if !b.isDone() {
		b.gotoB(join)
	}
	b.at(join)
}

func (b *fbuild) handlerBinders(pv int, payload, info parse.Ident, at, scope parse.Node) {
	if st, ok := at.(parse.Stmt); ok {
		if b.payloadPV == nil {
			b.payloadPV = map[parse.Stmt]int{}
		}
		b.payloadPV[st] = pv
	}
	if payload.Name != "" && payload.Name != "_" {
		k := b.binderKind(payload.Name, at)
		e := b.op1(CRecv, "payload", at, false, k, Arg{pv, Val})
		b.bindName(payload.Name, e)
		b.recordHandlerBinding(e, payload, scope)
	}
	if info.Name != "" && info.Name != "_" {
		// an info the handler may keep is copied onto the heap
		// (lower handlerInfo): the copy may raise AllocationFailure
		st, isTry := at.(*parse.TryStmt)
		keeps := isTry && check.HandlerKeepsInfo(b.cr, st)
		i := b.op1(CRecv, "info", at, keeps, kCounted, Arg{pv, Val})
		b.bindName(info.Name, i)
		b.recordHandlerBinding(i, info, scope)
	}
}

func (b *fbuild) recordHandlerBinding(v int, name parse.Ident, scope parse.Node) {
	b.f.HandlerBindings = append(b.f.HandlerBindings, HandlerBinding{v, name, scope, b.inline, b.scopeCopy})
}

// payloadOf reports the panic record of the handler whose payload binder
// x reads, outside an arm that narrows it.
func (b *fbuild) payloadOf(x parse.Expr) (int, bool) {
	id, ok := x.(*parse.IdentExpr)
	if !ok || b.payloadNarrow[id] != nil {
		return 0, false
	}
	return b.handlerRecord(id)
}

// handlerRecord reports the panic record of the handler whose payload
// binder id names, inside a narrowing arm or not.
func (b *fbuild) handlerRecord(id *parse.IdentExpr) (int, bool) {
	sym := b.cr.Refs[id]
	if sym == nil {
		return 0, false
	}
	var owner parse.Stmt
	switch d := sym.Decl.(type) {
	case *parse.TryStmt:
		if d.PanicVar.Name == sym.Name {
			owner = d
		}
	case *parse.WithStmt:
		if d.PanicVar.Name == sym.Name {
			owner = d
		}
	}
	if owner == nil {
		return 0, false
	}
	pv, ok := b.payloadPV[owner]
	return pv, ok
}

// narrowPayload: inside a `when T` arm of a case over a handler's payload
// binder (R-15-TRY-2/-3), the binder is the payload read as T, as the
// lowering's narrowPanicArm reads it: one read of the panic's state at the
// arm's entry (a reference of the arm's own, CRecv "payload-arm", typed by
// the arm's pattern), never at the handler's entry, where the payload may
// be of another type. The binder's reads in the arm are typed T. Returns
// the undo.
func (b *fbuild) narrowPayload(subject parse.Expr, p parse.WhenPattern, body *parse.Block) func() {
	pv, ok := b.payloadOf(subject)
	if !ok || p.Others || len(p.Values) != 1 {
		return func() {}
	}
	ts := TypeNamed(b.cr, p.Values[0])
	if ts == nil || ts.Type == nil {
		return func() {}
	}
	id := subject.(*parse.IdentExpr)
	subj := b.cr.Refs[id]
	// `panic e` re-raises the record itself (R-15-TRY-10, reraiseHandler):
	// it reads no payload, so it needs no narrowed read, which a
	// catalogue group (`when TaskCancelled`) could not give.
	reraised := map[*parse.IdentExpr]bool{}
	Walk(body, func(n parse.Node) bool {
		if st, ok := n.(*parse.PanicStmt); ok && st.LocationID == nil {
			if x, ok := st.Value.(*parse.IdentExpr); ok {
				reraised[x] = true
			}
		}
		return true
	})
	var reads []*parse.IdentExpr
	Walk(body, func(n parse.Node) bool {
		if x, ok := n.(*parse.IdentExpr); ok && b.cr.Refs[x] == subj && !reraised[x] {
			reads = append(reads, x)
		}
		return true
	})
	if len(reads) == 0 {
		return func() {}
	}
	if b.payloadNarrow == nil {
		b.payloadNarrow = map[*parse.IdentExpr]*check.TypeInfo{}
	}
	for _, x := range reads {
		b.payloadNarrow[x] = ts.Type
	}
	v := b.op1(CRecv, "payload-arm", p.Values[0], false, b.kind(ts.Type, "payload-arm"), Arg{pv, Val})
	b.recordHandlerBinding(v, id.Name, body)
	name := id.Name.Name
	prev, had := b.vars[name]
	b.vars[name] = v
	return func() {
		if had {
			b.vars[name] = prev
		} else {
			delete(b.vars, name)
		}
		for _, x := range reads {
			delete(b.payloadNarrow, x)
		}
	}
}

// binderKind is the kind of a handler's payload binder, from its uses.
func (b *fbuild) binderKind(name string, at parse.Node) Kind {
	ti := useType(b, at, name)
	if ti == nil {
		return kCounted // an unused binder: the payload, a value of the record
	}
	return b.kind(ti, "panic-binder")
}

// withStmt: each binding owns its value (a Releasable is linear); the
// normal end releases them in reverse order; an exit, a return or a panic
// edge out of the body drops (releases) them on the way (Insert).
func (b *fbuild) withStmt(st *parse.WithStmt) {
	b.pushScope()
	defer b.popScope()
	var bound, moved []int
	failBlk, failX := -1, -1
	for _, wb := range st.Bindings {
		if wb.Pack != nil {
			// several results of one call (R-15-WITH-31), bound together
			call, ok := wb.Init.(*parse.CallExpr)
			if !ok {
				b.refuse("with-pack-%s", nodeName(wb.Init))
			}
			ks, _ := b.destructureKinds(call, wb.Pack)
			ts := b.call(call, ks)
			for i, n := range wb.Pack.Names {
				v := b.f.NewVar(n.Name, ks[i])
				b.bind(v, ts[i], st)
				b.bindName(n.Name, v)
				if !movedIn(b.cr, st.Body, n.Name) {
					bound = append(bound, v)
				} else if ks[i].Ref && b.bl.U.Linear(ks[i]) {
					moved = append(moved, v)
				}
			}
			continue
		}
		ti := b.declType(nil, wb.Typ)
		if ti == nil && st.Fail != nil {
			// the payload of the owning Result / optional the failure arm
			// takes apart (R-15-WITH-33): the binding's declared type
			if sc := b.cr.Scopes[st]; sc != nil {
				if syms := sc.Symbols[wb.Name.Name]; len(syms) > 0 && syms[0].Type != nil {
					ti = b.inst(syms[0].Type)
				}
			}
			if ti == nil {
				b.refuse("with-fail-untyped")
			}
		}
		if ti == nil {
			ti = b.typeOf(wb.Init)
		}
		var k Kind
		if ti == nil {
			wk, ok := b.writtenKind(wb.Typ)
			if !ok {
				b.refuse("untyped-with")
			}
			k = wk
		} else {
			k = b.kind(ti, "with")
		}
		v := b.f.NewVar(wb.Name.Name, k)
		x := b.expr(wb.Init)
		if st.Fail != nil {
			// an owning Result / optional in transit (R-15-WITH-33):
			// its success moves the payload into the binding; its
			// failure runs the failure arm, built after the body
			x, failBlk, failX = b.withFailSplit(st, x, k)
		}
		b.bind(v, x, st)
		b.bindName(wb.Name.Name, v)
		if !movedIn(b.cr, st.Body, wb.Name.Name) {
			bound = append(bound, v)
		} else if k.Ref && b.bl.U.Linear(k) {
			// (a counted value moved away, a channel end moved into a
			// task, is dropped after its last use like any counted
			// value: kept alive to the `with`'s end it would hold its
			// side of the channel open, R-13-DET-3)
			moved = append(moved, v)
		}
	}
	// release(v) borrows v and raises on an edge of its own; the binding is
	// then forgotten (a release ends the value, so its own panic edge
	// must not release it again): on the normal exit that edge forgets it
	// and goes on out (R-15-WITH-13); during an unwind it records the
	// release's panic as suppressed and the next release runs
	// (R-15-WITH-14)
	releaseOne := func(v int, onPanic func(pvR int)) {
		pvR := b.f.NewVar("panic.release", b.f.PanicKind)
		land := b.block("with.release.panic")
		next := b.block("with.release.next")
		b.tries = append(b.tries, tryCtx{pv: pvR, handler: land})
		b.op(CCall, "release", st, true, nil, Arg{v, Val})
		b.tries = b.tries[:len(b.tries)-1]
		b.op(CPrim, "forget", st, false, nil, Arg{v, Consume})
		b.gotoB(next)
		b.at(land)
		b.op(CPrim, "forget", st, false, nil, Arg{v, Consume})
		onPanic(pvR)
		if !b.isDone() {
			b.gotoB(next)
		}
		b.at(next)
	}
	// the releases at an exit (the body's end, a return, an exit or
	// next leaving it), innermost first: a release's panic propagates
	// (R-15-WITH-13) once the bindings still owned are released, each
	// one's own panic recorded as suppressed in it (R-15-WITH-3: every
	// exit releases; R-15-WITH-14)
	var releaseFrom func(i int)
	releaseFrom = func(i int) {
		for ; i >= 0; i-- {
			if !b.f.Vars[bound[i]].Kind.Ref {
				continue
			}
			rest := i - 1
			releaseOne(bound[i], func(pvR int) {
				b.op(CCheck, "with-enter", st, false, nil, Arg{pvR, Val})
				for j := rest; j >= 0; j-- {
					if b.f.Vars[bound[j]].Kind.Ref {
						releaseOne(bound[j], func(pvS int) {
							b.op(CPrim, "with-suppress", st, false, nil, Arg{pvS, Val}, Arg{pvR, Val})
						})
					}
				}
				b.op(CPrim, "reraise", st, false, nil, Arg{pvR, Val})
				b.raise(pvR, st)
			})
		}
	}
	release := func() {
		releaseFrom(len(bound) - 1)
		if len(moved) == 0 || b.isDone() {
			return
		}
		// Keep an owner that may move on another path through this exit.
		// Ownership insertion discards the keep where the path already
		// consumed it. The remaining drop raises outside this with.
		kept := b.block("with.kept")
		b.gotoB(kept)
		b.at(kept)
		for _, v := range moved {
			b.op(CPrim, "keep", st, false, nil, Arg{v, Val})
		}
	}
	finishUnwind := func(pv int) {
		for i := len(bound) - 1; i >= 0; i-- {
			if b.f.Vars[bound[i]].Kind.Ref {
				releaseOne(bound[i], func(pvR int) {
					b.op(CPrim, "with-suppress", st, false, nil, Arg{pvR, Val}, Arg{pv, Val})
				})
			}
		}
		b.op(CPrim, "reraise", st, false, nil, Arg{pv, Val})
		b.raise(pv, st)
	}
	// A consumer panic uses the resource's release path outside the
	// producer's exception handlers.
	cancel := func(pv int) {
		b.op(CCheck, "with-enter", st, false, nil, Arg{pv, Val})
		finishUnwind(pv)
	}
	// the body's panic edge: the unwind (R-15-WITH-2, R-15-WITH-15): the
	// panic's state is kept aside, the handler (if any) runs, the bindings
	// still owned are released, and the panic goes on unchanged
	pv := b.f.NewVar("panic."+st.PanicVar.Name, b.f.PanicKind)
	unwind := b.block("with.unwind")
	join := b.block("with.end")
	b.withs = append(b.withs, withCtx{tries: len(b.tries), leave: release, cancel: cancel, inline: b.inline, scopeCopy: b.scopeCopy})
	b.tries = append(b.tries, tryCtx{pv: pv, handler: unwind})
	b.stmts(st.Body)
	b.tries = b.tries[:len(b.tries)-1]
	b.withs = b.withs[:len(b.withs)-1]
	if !b.isDone() {
		release()
		if !b.isDone() {
			b.gotoB(join)
		}
	}
	b.at(unwind)
	b.op(CCheck, "with-enter", st, false, nil, Arg{pv, Val})
	if st.Handler != nil {
		b.pushScope()
		b.handlerBinders(pv, st.PanicVar, parse.Ident{}, st, st.Handler)
		b.stmts(st.Handler)
		b.popScope()
	}
	if !b.isDone() {
		finishUnwind(pv)
	}
	if failBlk >= 0 {
		b.withFailArm(st, failBlk, failX)
		if !b.isDone() {
			b.gotoB(join)
		}
	}
	b.at(join)
}

// withFailSplit tests the owning Result or optional x a `with` with a
// failure arm received (R-15-WITH-33) and continues on its success, where
// the payload moves out of x (consumed) into a value of the binding's kind
// k. It returns that value, the failure arm's block, and x for the arm.
func (b *fbuild) withFailSplit(st *parse.WithStmt, x int, k Kind) (int, int, int) {
	var c int
	if st.Fail.None {
		c = b.op1(CPrim, "exists", st.Fail, false, Raw, Arg{x, Val})
	} else {
		c = b.op1(CPrim, "with-ok", st.Fail, false, Raw, Arg{x, Val})
	}
	ok := b.block("with.acquired")
	fail := b.block("with.failed")
	b.cbr(c, ok, fail, st.Fail)
	b.at(ok)
	return b.op1(CPrim, "with-value", st.Fail, false, k, Arg{x, Consume}), fail, x
}

// withFailArm is the failure arm of a `with` (R-15-WITH-33): nothing was
// acquired, so nothing is bound and nothing is released. `when Err(name)`
// reads the error out of the Result; an absent optional holds nothing and
// is ended where it is.
func (b *fbuild) withFailArm(st *parse.WithStmt, blk, x int) {
	b.at(blk)
	b.pushScope()
	defer b.popScope()
	if st.Fail.None {
		b.op(CPrim, "forget", st.Fail, false, nil, Arg{x, Consume})
	} else if st.Fail.Var.Name != "" && st.Fail.Var.Name != "_" {
		et := b.failErrType(st)
		ek := b.kind(et, "with-error")
		e := b.op1(CPrim, "with-error", st.Fail, false, ek, Arg{x, Val})
		v := b.f.NewVar(st.Fail.Var.Name, ek)
		b.bind(v, e, st.Fail)
		b.bindName(st.Fail.Var.Name, v)
	}
	b.stmts(st.Fail.Body)
}

// failErrType is the type of a `when Err(name)` binder: the checker's.
func (b *fbuild) failErrType(st *parse.WithStmt) *check.TypeInfo {
	if s := b.cr.Scopes[st.Fail]; s != nil {
		if syms := s.Symbols[st.Fail.Var.Name]; len(syms) > 0 && syms[0].Type != nil {
			return syms[0].Type
		}
	}
	b.refuse("with-error-untyped")
	return nil
}

// movedIn reports whether the body moves the `with` binding name away
// (into a constructor or a collection, by release(x); R-15-WITH-4): its
// `with` then releases nothing at the end.
func movedIn(cr *check.CheckResult, body *parse.Block, name string) bool {
	moved := false
	if body == nil || len(cr.ReleasableMoves) == 0 {
		return false
	}
	walk(body, func(n parse.Node) bool {
		if id, ok := n.(*parse.IdentExpr); ok && id.Name.Name == name && cr.ReleasableMoves[id] {
			moved = true
		}
		return !moved
	})
	return moved
}

func (b *fbuild) selectStmt(st *parse.SelectStmt) {
	var args []Arg
	for _, br := range st.Branches {
		switch {
		case br.Timeout != nil:
			args = append(args, Arg{b.expr(br.Timeout), Val})
		case br.Channel != nil:
			args = append(args, Arg{b.expr(br.Channel), Val})
		}
	}
	idx := b.op1(CRecv, "select-wait", st, true, Raw, args...)
	join := b.block("select.end")
	var arms []int
	for range st.Branches {
		arms = append(arms, b.block("select.arm"))
	}
	b.setTerm(Term{Tag: TSwitch, X: idx, To: arms, Src: st})
	ai := 0
	for i, br := range st.Branches {
		b.at(arms[i])
		b.pushScope()
		if br.Channel != nil && !br.IsSend && br.Var.Name != "" {
			ti := b.declType(nil, br.Typ)
			if ti == nil && br.Recv != nil {
				ti = b.typeOf(br.Recv)
			}
			k := b.kind(ti, "select-var")
			ch := args[ai].V
			var v int
			if check.RemoteLinkType(b.cr, b.scope(), b.typeOf(br.Channel)) == "RemoteReceiver" {
				v = b.op1(CCall, "take_ready_remote", br.Recv, true, k, Arg{ch, Val})
				b.lastInstr().Pos = []int{ch}
			} else {
				v = b.op1(CRecv, "receive", br.Recv, true, k, Arg{ch, Val})
			}
			nv := b.f.NewVar(br.Var.Name, k)
			b.bind(nv, v, st)
			b.bindName(br.Var.Name, nv)
		}
		if br.IsSend && br.Value != nil {
			v := b.expr(br.Value)
			b.op(CCall, "send", st, true, nil, Arg{args[ai].V, Val}, Arg{v, Val})
		}
		if br.Timeout != nil || br.Channel != nil {
			ai++
		}
		b.stmts(br.Body)
		b.popScope()
		if !b.isDone() {
			b.gotoB(join)
		}
	}
	b.at(join)
}

// ---- expressions ---------------------------------------------------------

// expr evaluates e and returns the variable holding its value: a local or
// parameter itself (a read), or a fresh temporary (owned when a reference).
func (b *fbuild) expr(e parse.Expr) int {
	if v, ok := b.modular(e); ok {
		return b.converted(e, v)
	}
	if id, ok := e.(*parse.IdentExpr); ok {
		b.armFieldTypes()
		if m := b.bl.armPayload[id]; m != nil && !b.inPayload[id] {
			// the single-field variant's payload, read as its field
			// (lowerCase's narrowCaseArm: the subject is its payload)
			if b.inPayload == nil {
				b.inPayload = map[*parse.IdentExpr]bool{}
			}
			b.inPayload[id] = true
			v := b.member(m)
			delete(b.inPayload, id)
			return v
		}
	}
	if _, ok := b.cr.SingleFolds[e]; ok {
		return b.converted(e, b.konst(Raw, "", e))
	}
	if _, ok := b.cr.DeltaFold[e]; ok {
		// a static named-number expression bound to a delta type, proven
		// exact by the checker (R-02-NAMEDNUM-4, finding #418): its scaled
		// value is a constant (the emitter's konst), never evaluated
		return b.converted(e, b.konst(Raw, "", e))
	}
	v := b.expr0(e)
	return b.converted(e, v)
}

// converted applies the checker's implicit conversions at e (the side
// tables that imply allocation, plan P4): a union injection wraps the
// value (consumed), a code-point list becomes a String, a Parser is
// prebuilt; a promotion to `@T` of a reference changes nothing.
func (b *fbuild) converted(e parse.Expr, v int) int {
	if steps := b.cr.UnionInjections[e]; len(steps) > 0 {
		k := kCounted
		if b.bl.U.Linear(b.f.Vars[v].Kind) {
			b.refuse("inject-releasable")
		}
		for range steps {
			v = b.op1(CNew, "inject", e, true, k, Arg{v, Consume})
		}
	}
	if dst := b.cr.CollectBinds[e]; dst != nil {
		// a value a storing binding collects into a List (a range value,
		// a String's code points; FX13 #1232): the new List, owned; the
		// source is only read
		v = b.op1(CPrim, "collect", e, true, kCounted, Arg{v, Val})
	} else if b.cr.TextCodePoints[e] {
		// a String bound to a List(CodePoint) slot (R-02-SUBSET-3, §17.3):
		// the new List of its code points, owned (finding #1181)
		v = b.op1(CPrim, "text-codepoints", e, true, kCounted, Arg{v, Val})
	}
	if b.cr.CodePointText[e] {
		v = b.op1(CPrim, "codepoint-text", e, true, kCounted, Arg{v, Val})
	}
	if b.cr.SubsetWidens[e] != nil {
		// a List of a glyph subset bound to a wider subset's List in other
		// slot widths (R-02-SUBSET-3): a new List of the slot's width
		v = b.op1(CPrim, "subset-widen", e, true, kCounted, Arg{v, Val})
	}
	if b.cr.ParserBuilds[e] {
		v = b.op1(CPrim, "parser-build", e, true, kCounted, Arg{v, Val})
	}
	if _, ok := b.cr.BoundedChecks[e]; ok {
		b.op(CCheck, "bounded", e, true, nil, Arg{v, Val})
	}
	if t := b.cr.PromoteChecks[e]; t != nil && !b.f.Vars[v].Kind.Ref {
		// a value bound to T where it is promoted to `@T`, injected into
		// a union through T, or given to a generic member of type T
		// (R-02-ARITH-4, #771, FX12 #1217): range-checked against T
		b.op(CCheck, "promote", e, true, nil, Arg{v, Val})
	}
	return v
}

func (b *fbuild) result(e parse.Expr) Kind {
	k, unit := b.exprKind(e)
	if unit {
		b.refuse("unit-value-%s", nodeName(e))
	}
	return k
}

func (b *fbuild) expr0(e parse.Expr) int {
	switch x := e.(type) {
	case *parse.IntLiteral, *parse.RealLiteral, *parse.CharLiteral, *parse.BoolLit:
		return b.konst(Raw, "", e)
	case *parse.NoneLit:
		k := Raw
		if ti := b.typeOf(e); ti != nil {
			k = b.kind(ti, "none")
		}
		return b.konst(k, "NONE", e)
	case *parse.StringLiteral:
		k := b.literalKind(e)
		if t := b.typeOf(e); !x.IsFmt && t != nil && t.Kind == check.TkSequence && glyphEnumElem(t) {
			// `"GATTACA"` as a List of a glyph enumeration (§2.5.1): a new
			// List built here (it allocates: it raises), owned
			return b.op1(CPrim, "glyph-list", e, true, kCounted)
		}
		if !x.IsFmt {
			if !k.Ref {
				return b.konst(Raw, "", e)
			}
			return b.konst(k, x.Text, e)
		}
		var args []Arg
		for _, p := range x.Parts {
			if p.IsExpr {
				args = append(args, Arg{b.expr(p.Expr), Val})
			}
		}
		return b.op1(CPrim, "format", e, true, k, args...)
	case *parse.IdentExpr:
		return b.ident(x)
	case *parse.BinaryExpr:
		if n, ok := check.ErasedQuantity(x); ok {
			return b.expr(n) // `n * U` is n: a unit costs nothing (R-02-UNIT-11)
		}
		if check.ExactConversionOf(b.cr, x) != nil {
			// `x to U` of an exact x (R-02-UNIT-10): an operation on x
			// alone, its factor a constant of the emitter's
			l := b.expr(x.Left)
			return b.op1(CPrim, "binary", e, b.mayRaiseArith(x), b.result(e), Arg{l, Val}, Arg{l, Val})
		}
		if x.Op == scan.KW_AND || x.Op == scan.KW_OR {
			return b.shortCircuit(x)
		}
		if a, bb, ok := b.doublingOperands(x); ok {
			// LR11: `2.0 * a * b` is computed as `a * (b + b)`
			l := b.expr(a)
			r := b.expr(bb)
			k := b.result(e)
			v := b.op1(CPrim, "binary", e, true, k, Arg{l, Val}, Arg{r, Val})
			b.lastInstr().Dbl = true
			return v
		}
		l := b.expr(x.Left)
		r := b.expr(x.Right)
		k := b.result(e)
		// an operator over references (a comparison of Strings, Lists,
		// groups, a user operator) is a call: it may raise
		raise := k.Ref || b.mayRaiseArith(x) || b.f.Vars[l].Kind.Ref || b.f.Vars[r].Kind.Ref
		return b.op1(CPrim, "binary", e, raise, k, Arg{l, Val}, Arg{r, Val})
	case *parse.UnaryExpr:
		if x.Op == scan.MINUS && negatedWideLiteral(x.X) {
			// a negated literal past the signed word (`-2 ** 63` written
			// out, a case arm's -2 ** 127): one constant, its value the
			// text's, as plainLiteral reads it (the literal alone does not
			// fit the 128-bit word the negation would be computed on)
			return b.konst(Raw, "", e)
		}
		v := b.expr(x.X)
		k := b.result(e)
		// a negation may raise, as `+ - *` may (mayRaiseArith): its exact
		// value is checked against the ceiling or where it is bound (a
		// 128-bit negation, isWideNeg); `not` raises nothing
		return b.op1(CPrim, "unary", e, k.Ref || x.Op == scan.MINUS, k, Arg{v, Val})
	case *parse.ConcatExpr:
		l := b.expr(x.Left)
		r := b.expr(x.Right)
		return b.op1(CPrim, "concat", e, true, b.result(e), Arg{l, Val}, Arg{r, Val})
	case *parse.RangeExpr:
		var args []Arg
		if x.Low != nil {
			args = append(args, Arg{b.expr(x.Low), Val})
		}
		if x.High != nil {
			args = append(args, Arg{b.expr(x.High), Val})
		}
		k := Raw
		if ti := b.typeOf(e); ti != nil {
			k = b.kind(ti, "range")
		}
		// (raising: a range value's bounds are checked against its
		// element type where it is bound, R-09-RANGE-1)
		r := b.op1(CPrim, "range", e, true, k, args...)
		var counted []Arg
		for _, a := range args {
			if b.f.Vars[a.V].Kind.Ref {
				counted = append(counted, a)
			}
		}
		if len(counted) > 0 {
			if b.rangeRefs == nil {
				b.rangeRefs = map[int][]Arg{}
			}
			b.rangeRefs[r] = counted
		}
		return r
	case *parse.ExistenceExpr:
		if pv, ok := b.payloadOf(x.X); ok {
			// `e?` of a handler's payload binder: whether the panic's
			// state holds a payload (the lowering's test of the value it
			// reads), from the record, at no particular type
			return b.op1(CRecv, "payload-exists", e, false, Raw, Arg{pv, Val})
		}
		v := b.expr(x.X)
		return b.op1(CPrim, "exists", e, false, Raw, Arg{v, Val})
	case *parse.AttrExpr:
		return b.attr(x)
	case *parse.MemberExpr:
		return b.member(x)
	case *parse.IndexExpr:
		if x.Via == "at" {
			if elem := b.atViewElement(x); elem != nil {
				if check.IsIterableContract(b.cr, b.typeOf(x.Index)) {
					return b.collectAtView(x, elem)
				}
				selection := b.selectYieldSource(x.Index, yieldPlainScope)
				if selection.producer != nil && len(selection.elements) == 1 {
					return b.collectAtView(x, elem)
				}
			}
		}
		a := b.expr(x.Array)
		i := b.expr(x.Index)
		what := "index"
		if x.Via != "" {
			what = x.Via
		}
		r := b.op1(CGet, what, e, true, b.result(e), Arg{a, Val}, Arg{i, Val})
		if id, ok := x.Array.(*parse.IdentExpr); ok && x.Via == "" && b.uniqueIn[b.vars[id.Name.Name]] > 0 {
			b.lastInstr().Unique = true // a read of a list a loop holds (hoistUnique)
			b.lastInstr().Pin = b.pinOf[b.vars[id.Name.Name]]
		}
		return r
	case *parse.CallExpr:
		k, unit := b.exprKindOpt(x)
		if unit {
			b.refuse("unit-call-as-value")
		}
		return b.call(x, []Kind{k})[0]
	}
	b.refuse("expr-%s", nodeName(e))
	return -1
}

// literalKind is the kind of a string literal: a String, or (typed by
// context, R9) a List of glyphs or one glyph member.
func (b *fbuild) literalKind(e parse.Expr) Kind {
	ti := b.typeOf(e)
	if ti == nil {
		return kCounted
	}
	return b.kind(ti, "literal")
}

// mayRaiseArith: an arithmetic operator whose result binds is checked at
// the binding (proven); a division-like or real operation is checked
// where it runs. Comparisons and Boolean operators never raise.
func (b *fbuild) mayRaiseArith(x *parse.BinaryExpr) bool {
	switch x.Op {
	case scan.EQEQ, scan.SLASHEQ, scan.LT, scan.GT, scan.LTEQ, scan.GTEQ, scan.KW_XOR, scan.KW_IN, scan.KW_NOT:
		return false
	}
	return true
}

func (b *fbuild) shortCircuit(x *parse.BinaryExpr) int {
	r := b.f.NewVar("", Raw)
	l := b.rawOf(b.expr(x.Left))
	b.add(&Instr{Op: ICopy, T: []int{r}, Args: []Arg{{l, Val}}, Src: x})
	right := b.block("sc.right")
	join := b.block("sc.end")
	if x.Op == scan.KW_AND {
		b.cbr(l, right, join, x.Left)
	} else {
		b.cbr(l, join, right, x.Left)
	}
	b.at(right)
	rv := b.rawOf(b.expr(x.Right))
	b.add(&Instr{Op: ICopy, T: []int{r}, Args: []Arg{{rv, Val}}, Src: x})
	b.gotoB(join)
	b.at(join)
	return r
}

func (b *fbuild) ident(x *parse.IdentExpr) int {
	name := x.Name.Name
	if name == "_" {
		b.refuse("read-discard")
	}
	if v, ok := b.vars[name]; ok {
		if b.bl.CheckRefinedReads && b.cr.NarrowedReads[x] != nil {
			// a debug build checks presence on the load the read takes
			// its payload from (check.DebugCheckedOption); a Releasable
			// payload is moved, never copied out, so its read stays the
			// variable's own
			sym := b.cr.Refs[x]
			if sym != nil && check.DebugCheckedOption(sym.Type) && b.cr.TypeOf[x] == sym.Type.Elem {
				if k := b.kind(sym.Type.Elem, "option-read"); !k.Ref || !b.bl.U.Linear(k) {
					return b.op1(CGet, "option-read", x, true, k, Arg{v, Val})
				}
			}
			if sym != nil && sym.Type != nil && sym.Type.Kind == check.TkRef && !sym.Type.RawAddress {
				// a Releasable or generic payload: the variable itself is
				// read, after a debug build tests its presence
				b.op(CCheck, "option-present", x, true, nil, Arg{v, Val})
			}
		}
		// a union read where a `case` arm narrowed it (§5.4): the
		// payload of the variant the arm selected, a projection
		// (an `@U` narrowed to present, then by a `case` arm: likewise)
		if nt := b.narrowTarget(x, v); nt != nil {
			return b.op1(CGet, "narrow", x, b.debugUnionRead(x), b.kind(nt, "narrow"), Arg{v, Val})
		}
		return v
	}
	sym := b.cr.Refs[x]
	if sym != nil && (sym.Kind == check.SymVariable || sym.Kind == check.SymParameter) && sym.Scope != nil && (sym.Scope.Kind == check.ScopeFunction || sym.Scope.Kind == check.ScopeBlock) {
		if oirDebug != "" {
			fmt.Fprintf(os.Stderr, "oir: unbound %s at %d\n", name, x.Span.Start)
		}
		b.refuse("unbound-local")
	}
	if sym != nil && sym.Kind == check.SymFunction {
		// a function as a value: a static code pointer, or a nested
		// function's closure (its captures are read by the call it is
		// passed to)
		return b.konst(Raw, "function:"+name, x)
	}
	if sym != nil && sym.Type != nil && (sym.Kind == check.SymType || sym.Kind == check.SymTypeParam && b.bl.Subst != nil) {
		// a type named as an argument (`Discrete.val(Day, n)`,
		// `Map(K, String).fill(v)`): no value; the call that reads it
		// takes the type
		return b.konst(Raw, name, x)
	}
	// a constant, an enumeration literal, a unit variant, a named number:
	// evaluated where it is read (package constants inline at read sites)
	if v, ok := b.constantRead(sym, x); ok {
		return v
	}
	ti := b.typeOf(x)
	if ti == nil {
		return b.op1(CPrim, "constant:"+name, x, true, b.poly("ident"))
	}
	if ti.Kind == check.TkFunc {
		return b.konst(Raw, "function:"+name, x)
	}
	k := b.kind(ti, "ident")
	if !k.Ref {
		return b.konst(Raw, name, x)
	}
	return b.op1(CPrim, "constant:"+name, x, true, k)
}

// MemberPath is the tags leading from the union ut down to its member nt
// through members that are unions themselves (nil when nt is no member at
// any depth).
func MemberPath(ut, nt *check.TypeInfo, depth int) []int {
	if ut == nil || ut.Kind != check.TkUnion || depth > 8 {
		return nil
	}
	for i, c := range ut.Cases {
		if c.Type != nil && c.Type == nt {
			return []int{i}
		}
	}
	for i, c := range ut.Cases {
		if c.Type != nil && c.Type.Kind == check.TkUnion {
			if p := MemberPath(c.Type, nt, depth+1); p != nil {
				return append([]int{i}, p...)
			}
		}
	}
	return nil
}

// wholeRead builds the read of x, an identifier read as the variable itself
// (narrowTarget).
func (b *fbuild) wholeRead(x parse.Expr) int {
	id, ok := x.(*parse.IdentExpr)
	if !ok {
		return b.expr(x)
	}
	saved := b.wholeUnion
	b.wholeUnion = id
	defer func() { b.wholeUnion = saved }()
	return b.expr(x)
}

// narrowTarget is the type a read of the union variable x (bound to v) is
// projected to, nil when it is the variable itself: the type the checker
// gave the read when a `case` arm narrowed it to a member. A member that is a
// union itself (`when Shape` of a `Shape | Text`) is projected to its own
// box too (R-05-COMPOSE-3, R-05-NARROW-2; finding 3052), except where the
// emitter finds the member by path from the variable: the subject of a case
// (caseMatch) and the object of a variant field read (variantField), which
// the builder marks (wholeUnion).
func (b *fbuild) narrowTarget(x *parse.IdentExpr, v int) *check.TypeInfo {
	sym := b.cr.Refs[x]
	if sym == nil || sym.Type == nil || !b.f.Vars[v].Kind.Ref {
		return nil
	}
	ut := sym.Type
	if ut.Kind == check.TkRef {
		ut = ut.Elem
	}
	nt := b.cr.TypeOf[x]
	if ut == nil || ut.Kind != check.TkUnion || nt == nil || nt == sym.Type || nt.Kind == check.TkBad || nt.Kind == check.TkRef {
		return nil
	}
	if nt.Kind == check.TkUnion && (b.wholeUnion == x || MemberPath(ut, nt, 0) == nil) {
		return nil
	}
	return nt
}

// negatedWideLiteral: x is an integer literal whose value is past the
// signed 64-bit word, so `-x` is folded to one constant (expr0).
func negatedWideLiteral(x parse.Expr) bool {
	lit, ok := x.(*parse.IntLiteral)
	if !ok {
		return false
	}
	v, ok := new(big.Int).SetString(strings.ReplaceAll(lit.Text, "_", ""), 0)
	return ok && v.BitLen() > 63
}

// plainLiteral: a literal, or a negated one (its value is the text's).
func plainLiteral(x parse.Expr) bool {
	switch c := x.(type) {
	case *parse.IntLiteral, *parse.BoolLit, *parse.RealLiteral, *parse.StringLiteral:
		return true
	case *parse.UnaryExpr:
		return plainLiteral(c.X)
	}
	return false
}

// attr: `x'first`, `T'count`, `xs'range`, `f'result`, `p'old`, …
// fieldRead reports a member expression that reads a field of a value:
// its innermost object is a variable of the function (not a package, a
// gateway or a type).
func (b *fbuild) fieldRead(m *parse.MemberExpr) bool {
	var root parse.Expr = m
	for {
		mm, ok := root.(*parse.MemberExpr)
		if !ok {
			break
		}
		root = mm.Object
	}
	id, ok := root.(*parse.IdentExpr)
	if !ok {
		return true // a call's or an element's field
	}
	_, isVar := b.vars[id.Name.Name]
	return isVar
}

func (b *fbuild) attr(x *parse.AttrExpr) int {
	switch x.Attr.Name {
	case "result":
		if b.results == nil {
			b.refuse("result-outside-ensure")
		}
		// f'result is the result itself (the attribute's first form)
		return b.results[0]
	case "old":
		if id, ok := x.X.(*parse.IdentExpr); ok {
			if v, ok := b.olds[id.Name.Name]; ok {
				return v
			}
		}
		b.refuse("old-form")
	}
	var args []Arg
	if id, ok := x.X.(*parse.IdentExpr); ok {
		if v, ok := b.vars[id.Name.Name]; ok {
			args = append(args, Arg{v, Val})
		}
	} else if m, isMember := x.X.(*parse.MemberExpr); !isMember || b.fieldRead(m) {
		// (a member expression is a type `Pkg.T`, unless it reads a
		// field of a variable: `holder.span'first`)
		if ti := b.cr.TypeOf[x.X]; ti != nil && ti.Kind != check.TkBad && ti.Kind != check.TkPackage {
			args = append(args, Arg{b.expr(x.X), Val})
		}
	}
	ti := b.typeOf(x)
	if ti == nil {
		// `T'first` / `T'last` of a type name are values of T, `T'count`
		// an integer, when the checker leaves the attribute untyped
		if id, ok := x.X.(*parse.IdentExpr); ok {
			if sym := b.cr.Refs[id]; sym != nil && (sym.Kind == check.SymType || (sym.Kind == check.SymTypeParam && b.bl.Subst != nil)) && sym.Type != nil {
				switch x.Attr.Name {
				case "first", "last":
					ti = b.inst(sym.Type) // (a type parameter's: the instance's type argument)
				case "count":
					ti = &check.TypeInfo{Kind: check.TkIntegral}
				}
			}
		}
	}
	if ti == nil {
		// `r'first` / `r'last` of a range value: a value of its element
		// type (FX2, #1075)
		if el := check.RangeValueElem(b.cr, x.X); el != nil && (x.Attr.Name == "first" || x.Attr.Name == "last") {
			ti = b.inst(el)
		} else if el := check.RangeValueElem(b.cr, x); el != nil && x.Attr.Name == "range" {
			ti = &check.TypeInfo{Kind: check.TkRange, Elem: b.inst(el)} // `T'range` / `xs'range`: a range value
		}
	}
	if ti == nil {
		// the attributes whose type is fixed (§2.9): a number, or the
		// member's name
		if _, isRange := x.X.(*parse.RangeExpr); isRange && (x.Attr.Name == "first" || x.Attr.Name == "last") {
			ti = &check.TypeInfo{Kind: check.TkIntegral} // `(10..20)'first`: a bound
		}
		switch x.Attr.Name {
		case "ordinal", "bits", "digits", "count", "length", "code":
			ti = &check.TypeInfo{Kind: check.TkIntegral}
		case "name":
			ti = check.StringType() // a String
		}
	}
	k := Kind{}
	if ti == nil {
		k = b.poly("attr")
	} else {
		k = b.kind(ti, "attr")
	}
	// `r'count` of a range value counts its members, a checked
	// subtraction that raises when the count leaves the word (lowerer
	// rangeCount): the read raises on an edge of its own
	debugEndpoint := b.bl.CheckContracts && (x.Attr.Name == "first" || x.Attr.Name == "last") &&
		check.RangeValueElem(b.cr, x.X) != nil
	// An attribute range can be checked against a narrower destination
	// where it is bound, just like a literal range.
	bindCheck := x.Attr.Name == "range" && b.cr.RangeBindChecks[x] != nil
	return b.op1(CPrim, "attr:"+x.Attr.Name, x, k.Ref || x.Attr.Name == "count" || debugEndpoint || bindCheck, k, args...)
}

// member: a qualified name (a package's constant or function, a type's
// variant), or a field projection (owned, D-RC-12).
func (b *fbuild) member(x *parse.MemberExpr) int {
	if TypeNamed(b.cr, x) != nil {
		// a type named as an argument (`Layout.decode(Wire.Frame, b)`):
		// no value; the call that reads it takes the type
		return b.konst(Raw, "type:"+x.Member.Name, x)
	}
	if b.qualifier(x.Object) {
		// `Gw.CONST` / `Pkg.CONST` of a constant this unit checked: its
		// initialiser, read where it is used (constantRead)
		if id, ok := x.Object.(*parse.IdentExpr); ok {
			if qs := b.cr.Refs[id]; qs != nil && (qs.Kind == check.SymGateway || qs.Kind == check.SymPackage) && qs.Members != nil {
				if ms := qs.Members.Symbols[x.Member.Name]; len(ms) == 1 {
					if v, ok := b.constantRead(ms[0], x); ok {
						return v
					}
				}
			}
		}
		if QualifiedFunction(b.cr, x) != nil {
			// `Pkg.f` in value position: its closure record, as a bare `f`
			return b.konst(Raw, "function:"+x.Member.Name, x)
		}
		ti := b.typeOf(x)
		if ts := TypeNamed(b.cr, x.Object); ti == nil && ts != nil && ts.Type.Kind == check.TkEnum && slices.Contains(ts.Type.EnumNames, x.Member.Name) {
			// `Weekday.Wed`, `Math.Rounding.HalfEven`: an enumeration
			// literal of the type it names
			return b.konst(Raw, x.Member.Name, x)
		}
		if ti == nil {
			return b.op1(CPrim, "constant:"+x.Member.Name, x, true, b.poly("qualified"))
		}
		if ti.Kind == check.TkFunc {
			return b.konst(Raw, "function:"+x.Member.Name, x)
		}
		k := b.kind(ti, "qualified")
		if !k.Ref {
			return b.konst(Raw, x.Member.Name, x)
		}
		return b.op1(CPrim, "constant:"+x.Member.Name, x, true, k)
	}
	obj := b.wholeRead(x.Object)
	k := b.result(x)
	ty := b.typeOf(x.Object)
	// a debug build checks the object's presence and tag and the field's
	// presence where a refinement narrowed them (the emitter decides by
	// the representation; the edge is kept for every candidate)
	checkTag := b.debugUnionRead(x.Object) || b.debugOptionalRead(x.Object) ||
		b.bl.CheckRefinedReads && (ty != nil && ty.Kind == check.TkRef || b.cr.NarrowedMembers[x] != nil)
	return b.op1(CGet, "field:"+x.Member.Name, x, k.Ref || checkTag, k, Arg{obj, Val})
}

// debugOptionalRead reports whether x is read from Option storage that a
// debug build tests for presence (an `@T` narrowed by its `?` guard).
func (b *fbuild) debugOptionalRead(x parse.Expr) bool {
	if !b.bl.CheckRefinedReads {
		return false
	}
	ti := b.typeOf(x)
	if id, ok := x.(*parse.IdentExpr); ok {
		if sym := b.cr.Refs[id]; sym != nil && sym.Type != nil {
			ti = sym.Type
		}
	}
	return ti != nil && ti.Kind == check.TkRef
}

func (b *fbuild) debugUnionRead(x parse.Expr) bool {
	if !b.bl.CheckRefinedReads {
		return false
	}
	ti := b.typeOf(x)
	if id, ok := x.(*parse.IdentExpr); ok {
		if sym := b.cr.Refs[id]; sym != nil && sym.Type != nil {
			ti = sym.Type
		}
	}
	if ti != nil && ti.Kind == check.TkRef {
		ti = ti.Elem
	}
	return check.DebugCheckedUnion(ti)
}

// qualifier reports whether e names a package or a type (the left side of
// a qualified name), not a value.
func (b *fbuild) qualifier(e parse.Expr) bool {
	switch x := e.(type) {
	case *parse.IdentExpr:
		if _, local := b.vars[x.Name.Name]; local {
			return false
		}
		if sym := b.cr.Refs[x]; sym != nil {
			switch sym.Kind {
			case check.SymPackage, check.SymType, check.SymGateway:
				return true
			}
			return false
		}
		if ti := b.cr.TypeOf[x]; ti == nil || ti.Kind == check.TkPackage {
			return true
		}
	case *parse.CallExpr:
		return TypeInstantiationIn(b.cr, x, b.bl.Subst != nil) // `List(Score).fill(n, v)`: the receiver names a type
	case *parse.MemberExpr:
		if ti := b.cr.TypeOf[x]; ti != nil && ti.Kind == check.TkPackage {
			return true
		}
		if TypeNamed(b.cr, x) != nil {
			return true // `Pkg.T` qualifying `Pkg.T.member`
		}
		return b.qualifier(x.Object) && b.cr.TypeOf[x] == nil
	}
	return false
}

// resultVariantCall reports a construction of the universe's Result(T, E)
// through its variants, `Ok(...)` / `Err(...)` or `Result.Ok(...)`: the
// built-in Result is no union declaration (its TypeInfo is the contract
// shape), so it reaches call rather than typeCall.
func (b *fbuild) resultVariantCall(call *parse.CallExpr) bool {
	name := ""
	switch fn := call.Func.(type) {
	case *parse.IdentExpr:
		name = fn.Name.Name
	case *parse.MemberExpr:
		id, ok := fn.Object.(*parse.IdentExpr)
		if !ok || id.Name.Name != "Result" {
			return false
		}
		if ts := b.cr.Refs[id]; ts == nil || ts.Kind != check.SymType {
			return false
		}
		name = fn.Member.Name
	default:
		return false
	}
	if name != "Ok" && name != "Err" {
		return false
	}
	if sym := b.calleeSym(call); sym != nil && sym.Kind != check.SymConstant {
		return false // a function of the program's own named Ok or Err
	}
	t := b.typeOf(call)
	return t != nil && t.Kind == check.TkContract && len(t.Cases) == 2 && t.Cases[0].Name == "Ok" && t.Cases[1].Name == "Err"
}

// candidateKind is the kind of an untyped call's result when every
// candidate the callee names agrees on it: a union variant or a type (a
// construction), or the overloads of a function whose results have one
// kind (ownership needs only the kind, never the overload).
func (b *fbuild) candidateKind(call *parse.CallExpr) (Kind, bool) {
	sym := b.calleeSym(call)
	if sym == nil {
		return Kind{}, false
	}
	if sym.Type != nil && (sym.Type.Kind == check.TkUnion || sym.Type.Kind == check.TkGroup || sym.Type.Kind == check.TkClass) && sym.Kind != check.SymFunction {
		return b.kind(sym.Type, "variant"), true
	}
	var k Kind
	n := 0
	for _, c := range append([]*check.Symbol{sym}, sym.Overloads...) {
		if c == nil || c.Type == nil || c.Type.Kind != check.TkFunc || len(c.Type.Returns) != 1 {
			return Kind{}, false
		}
		ck, ok := b.bl.rp.kind(c.Type.Returns[0], b.scope())
		if !ok || (n > 0 && ck != k) {
			return Kind{}, false
		}
		k = ck
		n++
	}
	return k, n > 0
}

// ---- calls ---------------------------------------------------------------

// call evaluates a call with results of the kinds ks (nil: none).
func (b *fbuild) call(call *parse.CallExpr, ks []Kind) []int {
	sym := b.calleeSym(call)
	if result, ok := b.measureIterable(call, sym, ks); ok {
		return []int{result}
	}
	if b.bl.FreeForm != nil {
		if nx := b.bl.FreeForm(call); nx != nil && nx != call {
			if b.rebind.call == call {
				b.rebind.call = nx // (the rebinding's own call, sole.go)
			}
			return b.call(nx, ks)
		}
	}
	// a type-name call: construction, conversion, a literal (a type
	// parameter's, `N(count(s))`, in an instance where N is concrete)
	if sym != nil && (sym.Kind == check.SymType || sym.Kind == check.SymTypeParam) || call.Synthetic {
		return b.typeCall(call, sym, ks)
	}
	// a data variant (`Rect(w = 1, h = 2)`, or named through its union
	// `Shape.Rect(...)`, §5.2): a construction
	if id, ok := call.Func.(*parse.IdentExpr); ok && sym != nil && sym.Kind == check.SymConstant && b.typeOf(call) != nil && b.typeOf(call).Kind == check.TkUnion {
		for _, c := range b.typeOf(call).Cases {
			if c.Name == id.Name.Name && len(c.Fields) > 0 && !c.Member {
				return b.typeCall(call, nil, ks)
			}
		}
	}
	if m, ok := call.Func.(*parse.MemberExpr); ok && sym == nil {
		// `Pkg.Union.Variant(...)`: a variant of another package's union
		// named through it (§5.2, §12): a construction
		if mo, ok := m.Object.(*parse.MemberExpr); ok {
			if pid, ok := mo.Object.(*parse.IdentExpr); ok {
				if ps := b.cr.Refs[pid]; ps != nil && ps.Kind == check.SymPackage {
					if ut := b.typeOf(call); ut != nil && ut.Kind == check.TkUnion {
						for _, c := range ut.Cases {
							if c.Name == m.Member.Name && len(c.Fields) > 0 && !c.Member {
								return b.typeCall(call, nil, ks)
							}
						}
					}
				}
			}
		}
		if id, ok := m.Object.(*parse.IdentExpr); ok {
			if ts := b.cr.Refs[id]; ts != nil && ts.Kind == check.SymType && ts.Type != nil && ts.Type.Kind == check.TkUnion {
				for _, c := range ts.Type.Cases {
					if c.Name == m.Member.Name && len(c.Fields) > 0 && !c.Member {
						return b.typeCall(call, nil, ks)
					}
				}
			}
		}
	}
	var args []Arg
	class := CCall
	recvArg := -1 // the index in args of a method-style receiver
	what := calleeName(call)
	var seqOps map[parse.Expr]bool
	if b.bl.SeqOf != nil {
		seqOps = b.bl.SeqOf(call)
	}
	// a call through a function value: the checker's callee is the local
	// (not the function a local of another type shares a name with,
	// findings #2253 / #2254)
	if id, ok := call.Func.(*parse.IdentExpr); ok && !namesFunction(b.cr.Refs[id]) {
		if v, local := b.vars[id.Name.Name]; local {
			class = CCallInd
			args = append(args, Arg{v, Val})
		}
	}
	// a call of a function-valued field `v.f(args)` (§7.5: the field's
	// value called, not a function f taking v): through the function value
	if m, ok := call.Func.(*parse.MemberExpr); ok && class == CCall && !b.qualifier(m.Object) && b.fnField(m) {
		class = CCallInd
		args = append(args, Arg{b.expr(call.Func), Val})
	} else if m, ok := call.Func.(*parse.MemberExpr); ok && !b.qualifier(m.Object) {
		// method-style receiver `v.f(args)` (parameter 1)
		rv := b.expr(m.Object)
		if seqOps[m.Object] {
			rv = b.op1(CPrim, "seq-of", m.Object, true, kCounted, Arg{rv, Val})
		} else if rangeQuerySteps[m.Member.Name] && check.IsRangeValue(b.typeOf(m.Object)) {
			// a query over a range value (§9.6, R-09-QUERY-1): the source
			// is the List of its members, materialised by an operation of
			// its own (it allocates: it raises), owned and dropped after
			// the step reads it (finding #293's materialisation)
			rv = b.op1(CPrim, "range-list", m.Object, true, kCounted, Arg{rv, Val})
		}
		recvArg = len(args)
		args = append(args, Arg{rv, Val})
	}
	if a := check.TryAttrCall(call); a != nil {
		if pc := check.PositionTypeCall(a.X); pc != nil && len(pc.Args) == 1 {
			// `Position(xs)'try(n)` (R-02-POS-3): the narrowing reads xs's
			// count, so xs is the call's first read (the emitter's tryAttr)
			args = append(args, Arg{b.expr(pc.Args[0].Value), Val})
		}
	}
	fd := b.calleeDecl(call)
	var pos []int
	// the parameters fd takes by move (finding #1277): the receiver of a
	// method-style call is its parameter 1, then the arguments in order
	var ownMask []bool
	ownOff, owned := 0, false
	paramArg, ownedArg := map[int]int{}, map[int]bool{} // (sole.go)
	if recvArg >= 0 {
		paramArg[0] = recvArg
	}
	if fd == nil && class == CCall && b.bl.ClassFunc != nil {
		// a consumed generic class's own function picked by its first
		// argument (`enqueue(q, e)` on a PriorityQueue): the emitter calls
		// its instance, whose owned parameters the call hands over too
		// (rule P over Core generics, #2274)
		fd = b.bl.ClassFunc(call)
	}
	if fd != nil && class == CCall {
		if m := b.bl.ownedMask(fd); m != nil && b.ownedArgsFit(call, fd, m, recvArg >= 0) {
			if recvArg >= 0 {
				ownOff = 1
			}
			if len(call.Args)+ownOff <= len(m) {
				ownMask = m
			}
			if ownMask != nil && ownOff == 1 && m[0] && b.bl.ownedBit(fd, b.f.Vars[args[recvArg].V].Kind) {
				if r := args[recvArg]; !b.f.Vars[r.V].Kind.Ref || b.bl.U.Linear(b.f.Vars[r.V].Kind) {
					b.refuse("owned-arg-kind")
				}
				args[recvArg].M = Consume // the receiver (parameter 1)
				ownedArg[recvArg] = true
				owned = true
			}
		}
	}
	// Argument expressions run in source order (R-11-ARGORDER-1, finding
	// #1308): when the checker put named arguments into parameter order
	// (call.ArgSource), evaluate them first in the order written; the
	// loop below then binds them by position.
	resultVariant := b.resultVariantCall(call)
	pre := map[int]int{}
	if len(call.ArgSource) == len(call.Args) {
		order := make([]int, len(call.Args))
		for i := range order {
			order[i] = i
		}
		sort.SliceStable(order, func(i, j int) bool { return call.ArgSource[order[i]] < call.ArgSource[order[j]] })
		for _, k := range order {
			a := call.Args[k]
			if a.KeyExpr != nil || a.Mutable || a.Value == nil || b.elementBound(a.Value, call) {
				continue
			}
			v := b.argValue(a.Value)
			if seqOps[a.Value] {
				v = b.op1(CPrim, "seq-of", a.Value, true, kCounted, Arg{v, Val})
			}
			pre[k] = v
		}
	}
	for i, a := range call.Args {
		if a.KeyExpr != nil {
			args = append(args, Arg{b.expr(a.KeyExpr), Val})
		}
		if a.Mutable {
			id, ok := a.Value.(*parse.IdentExpr)
			if !ok {
				b.refuse("loan-of-place")
			}
			v, ok := b.vars[id.Name.Name]
			if !ok {
				b.refuse("loan-of-nonlocal")
			}
			if b.borParams[id.Name.Name] {
				b.refuse("loan-of-borrowed")
			}
			args = append(args, Arg{v, Loan})
			pos = append(pos, v)
			continue
		}
		if a.Value == nil {
			pos = append(pos, -1)
			continue
		}
		if b.elementBound(a.Value, call) {
			// a query's element-bound expression (R-09-QUERY-10): code the
			// operation runs per element, reading the locals it names
			args = append(args, b.clauseReads(a.Value)...)
			pos = append(pos, -1)
			continue
		}
		v, done := pre[i]
		if !done {
			v = b.argValue(a.Value)
			if seqOps[a.Value] {
				v = b.op1(CPrim, "seq-of", a.Value, true, kCounted, Arg{v, Val})
			}
		}
		pos = append(pos, v)
		mode := Val
		if fd != nil && b.consumedParam(fd, call, i, a) {
			mode = Consume
		}
		if i+ownOff >= 0 && i+ownOff < len(ownMask) && ownMask[i+ownOff] && b.bl.ownedBit(fd, b.f.Vars[v].Kind) {
			if !b.f.Vars[v].Kind.Ref || b.bl.U.Linear(b.f.Vars[v].Kind) {
				b.refuse("owned-arg-kind") // the argument is no counted value the callee's parameter is
			}
			mode = Consume // a parameter the callee takes by move (finding #1277)
			owned = true
			ownedArg[len(args)] = true
		}
		if id, ok := a.Value.(*parse.IdentExpr); ok && b.cr.ReleasableMoves[id] && b.bl.U.Linear(b.f.Vars[v].Kind) {
			// (a counted value moved into a task, a channel end, is
			// dropped after its last use like any counted value)
			mode = Consume
		}
		if b.linearUpdate(call, fd, ks, v) {
			mode = Consume
		}
		if fd != nil && class == CCall {
			if recvArg >= 0 {
				paramArg[i+1] = len(args)
			} else {
				paramArg[i] = len(args)
			}
		}
		if resultVariant && b.bl.U.Linear(b.f.Vars[v].Kind) {
			// a Releasable payload of `Ok(...)` / `Err(...)`: the Result
			// owns it from the construction, like a field of any other
			// data variant (R-15-WITH-3: a value in transit inside an
			// owning Result), so the caller does not release it (finding
			// #2444)
			mode = Consume
		}
		args = append(args, Arg{v, mode})
		// a nested function passed as a value: the call reads its
		// captures for its whole duration (R-11-NEST-6)
		if id, ok := a.Value.(*parse.IdentExpr); ok {
			args = append(args, b.captureReads(id)...)
		}
	}
	// a call of a nested function reads its captures
	if id, ok := call.Func.(*parse.IdentExpr); ok {
		args = append(args, b.captureReads(id)...)
	}
	if op := check.UniversePositionOp(b.cr, call); op == "next" || op == "previous" {
		// a position's step reads the list it belongs to (its count,
		// R-02-POS-4), the checker's PositionList: the last operand
		if list := b.cr.PositionList[call]; list != nil {
			v, ok := b.vars[list.Name.Name]
			if !ok {
				b.refuse("position-list-nonlocal")
			}
			args = append(args, Arg{v, Val})
		}
	}
	b.pinAddressed(call, sym)
	sole := 0
	if fd != nil && class == CCall {
		if sole = b.soleOperand(call, fd, args, paramArg, ownedArg); sole > 0 {
			owned = true
		}
	}
	args = dedupVal(args)
	ts := b.op(class, what, call, true, ks, args...)
	in := b.f.Blocks[b.cur].Instrs
	in[len(in)-1].Pos = pos
	in[len(in)-1].Sole = sole
	if owned {
		// the callee takes the Consume operands from the call, on its panic
		// path too (finding #1277, finding #2285)
		in[len(in)-1].Takes = true
	}
	if a := check.TryAttrCall(call); a != nil {
		if pc := check.PositionTypeCall(a.X); pc != nil && len(pc.Args) == 1 {
			if id, ok := pc.Args[0].Value.(*parse.IdentExpr); ok && b.uniqueIn[b.vars[id.Name.Name]] > 0 {
				// `Position(xs)'try(n)` on a list a loop holds (hoistUnique):
				// its count is the loop's pinned length word
				in[len(in)-1].Pin = b.pinOf[b.vars[id.Name.Name]]
			}
		}
	}
	if calleeName(call) == "merge" && len(ks) == 1 && b.releasableMap(b.typeOf(call)) {
		// a merge of Releasable maps takes both from the call: if it
		// panics it releases what it still holds (R-15-WITH-29,
		// R-15-WITH-20)
		in[len(in)-1].Takes = true
	}
	if fd != nil && fd.Ctor != nil {
		// a constructor's Releasable parameters are its own from the
		// call (Param.Own): it releases on its panic path what it has
		// not moved into a field (R-15-WITH-20), so the caller's panic
		// edge has given them away too
		for _, a := range args {
			if a.M == Consume && b.bl.U.Linear(b.f.Vars[a.V].Kind) {
				in[len(in)-1].Takes = true
			}
		}
	}
	return ts
}

// pinAddressed keeps to the end of its block each counted value whose
// address an external binding returns (R-16-ADDR-1, finding #2157): a
// binding that takes a Brava value and returns a Hardware.Pointer (the
// standard library's `buffer_data`) yields the address of the value's
// storage, which the gateway then hands to native code after the call.
// A last-use drop would free the storage between the call that yields
// the address and the native read, so the binding holding the value is
// kept like a channel end (keepScopes): its liveness, and so its drop,
// reaches the end of the block that declares it, every exit included. The
// argument names a local or a parameter; any other expression is a
// temporary freed at once under the address, refused.
func (b *fbuild) pinAddressed(call *parse.CallExpr, sym *check.Symbol) {
	if sym == nil || len(call.Args) == 0 {
		return
	}
	external := false
	switch d := sym.Decl.(type) {
	case *parse.ExternalFunction:
		external = true
	case *parse.FunctionDecl:
		external = d.IsExternal
	}
	if rt := b.typeOf(call); !external || rt == nil || rt.HardwareName != "Pointer" {
		return
	}
	for _, a := range call.Args {
		if a.Value == nil {
			continue
		}
		id, ok := a.Value.(*parse.IdentExpr)
		if !ok {
			if at := check.AsList(b.typeOf(a.Value)); at != nil && at.HardwareName == "" &&
				(at.Kind == check.TkSequence || at.Kind == check.TkSet || at.Kind == check.TkCollection) {
				b.refuse("address-of-temporary")
			}
			continue
		}
		v, local := b.vars[id.Name.Name]
		if !local || !b.f.Vars[v].Kind.Ref || b.bl.U.Linear(b.f.Vars[v].Kind) || b.borParams[id.Name.Name] {
			// a word or a raw address, a package constant (live for the
			// whole run), or the caller's value (held across the call)
			continue
		}
		if b.endVars == nil {
			b.endVars = map[int]bool{}
		}
		b.endVars[v] = true
		if !b.inScopes(id.Name.Name) {
			// a parameter the function owns (finding #1277), or a binding
			// outside every block: held to every return (keepScopes(0))
			b.pinnedOuter = append(b.pinnedOuter, v)
		}
	}
}

// inScopes reports a name some enclosing block declared.
func (b *fbuild) inScopes(name string) bool {
	for _, s := range b.scopes {
		for _, n := range s {
			if n == name {
				return true
			}
		}
	}
	return false
}

// rangeQuerySteps are the query steps (package Query) a range value takes
// as a materialised List; `count` and `contains` of a range are its own.
var rangeQuerySteps = map[string]bool{
	"all": true, "any": true, "average": true, "chunk": true, "difference": true, "distinct": true,
	"distinct_by": true, "flat_map": true, "from": true, "group_by": true, "indexed": true, "intersect": true,
	"max": true, "max_by": true, "min": true, "min_by": true, "order_by": true, "order_by_descending": true,
	"reduce": true, "reverse": true, "select": true, "single": true, "single_or": true, "skip": true,
	"skip_while": true, "sum": true, "take": true, "take_while": true, "then_by": true, "to_collection": true,
	"to_list": true, "to_sequence": true, "to_set": true, "union": true, "where": true, "windows": true, "zip": true,
}

// releasableMap reports a Map whose values are Releasable (R-15-WITH-10).
func (b *fbuild) releasableMap(ti *check.TypeInfo) bool {
	if ti == nil || ti.Kind != check.TkCollection {
		return false
	}
	vt := ti.Value
	if vt == nil && len(ti.Params) >= 2 {
		vt = ti.Params[1]
	}
	return vt != nil && vt.Kind == check.TkClass && check.TypeImplementsReleasable(b.cr, vt)
}

// releasingUpdate builds `m = put(m, k, v)`, `m = remove(m, k)` and
// `m = clear(m)` on a Releasable map m (R-15-WITH-24, -27, -28) as one
// operation in place on m, lent to it: the value it replaces, removes or
// clears is released as part of it, after the map no longer holds it (a
// put stores the new value first), so a panic of that release leaves m
// holding what the operation made of it. A value moved in is the
// operation's from the call (Takes): if the store itself fails, the
// operation releases it (R-15-WITH-20).
func (b *fbuild) releasingUpdate(st *parse.NameBindStmt) bool {
	lhs, ok := st.LHS.(*parse.IdentExpr)
	call, ok2 := st.RHS.(*parse.CallExpr)
	if !ok || !ok2 || !b.releasableMap(b.typeOf(st.RHS)) {
		return false
	}
	name := calleeName(call)
	if name != "put" && name != "remove" && name != "clear" {
		return false
	}
	if _, isID := call.Func.(*parse.IdentExpr); !isID || len(call.Args) == 0 {
		return false
	}
	first, ok := call.Args[0].Value.(*parse.IdentExpr)
	if !ok || first.Name.Name != lhs.Name.Name || call.Args[0].Mutable || call.Args[0].KeyExpr != nil {
		b.refuse("releasing-%s-place", name) // the update rebinds the map it reads (R-15-WITH-10)
	}
	mv, ok := b.vars[lhs.Name.Name]
	if !ok || b.borParams[lhs.Name.Name] {
		b.refuse("releasing-%s-place", name)
	}
	args := []Arg{{mv, Loan}}
	takes := false
	for _, a := range call.Args[1:] {
		if a.Value == nil || a.Mutable || a.KeyExpr != nil || a.Name.Name != "" {
			b.refuse("releasing-%s-form", name)
		}
		v := b.expr(a.Value)
		m := Val
		if id, isID := a.Value.(*parse.IdentExpr); isID && b.cr.ReleasableMoves[id] {
			m = Consume
			takes = true
		}
		args = append(args, Arg{v, m})
	}
	b.op(CCall, name+"-releasing", st, true, nil, args...)
	b.lastInstr().Takes = takes
	return true
}

// lastInstr is the instruction just added.
func (b *fbuild) lastInstr() *Instr {
	in := b.f.Blocks[b.cur].Instrs
	return in[len(in)-1]
}

// linearUpdates: the collection operations whose result is the updated
// collection (R-17-LIST, R-17-MAP): applied to a Releasable collection
// they move it into their result (R-15-WITH-4, R-15-WITH-29), since its
// elements have one owner.
var linearUpdates = map[string]bool{
	"append": true, "prepend": true, "insert": true, "put": true, "remove": true,
	"clear": true, "merge": true, "concat": true,
}

// linearUpdate reports an operand v of a library collection update (the
// universe's operation or a body-less typing surface of it) that is a
// Releasable collection of the result's kind: the update consumes it.
func (b *fbuild) linearUpdate(call *parse.CallExpr, fd *parse.FunctionDecl, ks []Kind, v int) bool {
	if len(ks) != 1 || !b.bl.U.Linear(ks[0]) || !b.bl.U.Linear(b.f.Vars[v].Kind) || !linearUpdates[calleeName(call)] {
		return false
	}
	if fd != nil && fd.Body != nil {
		return false // a function with a Brava body borrows its arguments (D-RC-12)
	}
	ti := b.typeOf(call)
	return ti != nil && (ti.Kind == check.TkSequence || ti.Kind == check.TkCollection)
}

// elementBound reports whether an argument is an element-bound expression
// of a query: it names a binder of `.from(name)` or an element's field
// (`where(score >= 90)`), neither of which is a variable here.
func (b *fbuild) elementBound(e parse.Expr, step *parse.CallExpr) bool {
	found := false
	outer := fromBinder(step)
	var visit func(n parse.Node) bool
	visit = func(n parse.Node) bool {
		if found {
			return false
		}
		if c, ok := n.(*parse.CallExpr); ok {
			if m, ok := c.Func.(*parse.MemberExpr); ok && m.Member.Name == "from" && len(c.Args) > 0 {
				// `.from(x)`'s arguments are binding occurrences
				// (R-09-QUERY-3), not reads: only its source is read here
				walk(m.Object, visit)
				return false
			}
			if m, ok := c.Func.(*parse.MemberExpr); ok && elementSteps[m.Member.Name] && b.querySource(m.Object) {
				// a nested query step binds the element of its own source
				// in its arguments (`show(xs.where(p(it)))`: `it` is the
				// inner step's, not this expression's): only its source is
				// read here
				walk(m.Object, visit)
				// ... but its arguments may read the binder of the chain
				// this expression is an argument of
				// (`students.from(s).where(enrollments.any(student_id ==
				// s.id))`, R-09-QUERY-3): then it is element-bound too
				if outer != "" {
					for _, a := range c.Args {
						walkE(a.Value, func(x parse.Node) bool {
							if id, ok := x.(*parse.IdentExpr); ok && id.Name.Name == outer && b.cr.Refs[id] == nil {
								found = true
							}
							return !found
						})
					}
				}
				return false
			}
		}
		id, ok := n.(*parse.IdentExpr)
		if !ok {
			return true
		}
		if _, local := b.vars[id.Name.Name]; local {
			return true
		}
		sym := b.cr.Refs[id]
		if sym == nil {
			found = b.cr.TypeOf[id] != nil
			return true
		}
		switch sym.Kind {
		case check.SymField:
			found = true
		case check.SymVariable, check.SymParameter:
			found = sym.Scope != nil && (sym.Scope.Kind == check.ScopeFunction || sym.Scope.Kind == check.ScopeBlock)
		}
		return true
	}
	walk(e, visit)
	return found
}

// fromBinder is the single name a `.from(name)` of the chain `step` ends
// binds, "" when it has none.
func fromBinder(step *parse.CallExpr) string {
	for x := step; x != nil; {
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

// elementSteps are the query steps whose arguments are element-bound
// (§9.6): their `it` / binder names the step's own source element.
var elementSteps = map[string]bool{
	"where": true, "select": true, "any": true, "all": true, "order_by": true, "order_by_descending": true,
	"then_by": true, "then_by_descending": true, "min_by": true, "max_by": true, "sum": true, "average": true,
	"take_while": true, "skip_while": true, "distinct_by": true, "flat_map": true, "group_by": true,
}

// querySource reports an expression a query step reads as its source: a
// collection, a String, a range value, a stream or another step.
func (b *fbuild) querySource(x parse.Expr) bool {
	if c, ok := x.(*parse.CallExpr); ok {
		if m, ok := c.Func.(*parse.MemberExpr); ok && (elementSteps[m.Member.Name] || m.Member.Name == "from") {
			return true
		}
	}
	ti := b.typeOf(x)
	if ti == nil {
		return false
	}
	switch check.AsList(ti).Kind {
	case check.TkSequence, check.TkSet, check.TkCollection:
		return true
	case check.TkClass:
		// an object of a class implementing Iterable (its elements the
		// step's); a class's own method of a step's name taking an
		// outer element would be judged not element-bound here, and its
		// `it` then an unknown local: refused, never mis-read
		return true
	}
	return check.IsRangeValue(ti)
}

// consumedParam: a Releasable argument a constructor takes by move
// (R-15-WITH-22) is consumed by the call; every other argument is
// borrowed (D-RC-12).
func (b *fbuild) consumedParam(fd *parse.FunctionDecl, call *parse.CallExpr, i int, a parse.Argument) bool {
	if fd.Ctor == nil {
		return false
	}
	ti := b.typeOf(a.Value)
	if ti == nil {
		return false
	}
	k, ok := b.bl.rp.kind(ti, b.scope())
	return ok && b.bl.U.Linear(k)
}

// dedupVal removes repeated Val reads of one variable (one read suffices).
func dedupVal(args []Arg) []Arg {
	seen := map[int]bool{}
	out := args[:0:0]
	for _, a := range args {
		if a.M == Val {
			if seen[a.V] {
				continue
			}
			seen[a.V] = true
		}
		out = append(out, a)
	}
	// a variable read and also lent or consumed: the read is the loan's
	// or consumption's (plan 1.3: a borrow whose root is lent in the
	// same call is promoted to an owned temporary by the builder)
	return out
}

// captureReads lists the enclosing variables a nested function named by
// id captures, as reads.
func (b *fbuild) captureReads(id *parse.IdentExpr) []Arg {
	sym := b.cr.Refs[id]
	if sym == nil || sym.Kind != check.SymFunction {
		return nil
	}
	fd, ok := sym.Decl.(*parse.FunctionDecl)
	if !ok {
		return nil
	}
	var out []Arg
	for _, name := range b.bl.captures[fd] {
		if v, ok := b.vars[name]; ok {
			out = append(out, Arg{v, Val})
		} else {
			b.refuse("capture-unbound")
		}
	}
	return out
}

// namesFunction reports whether the checker resolved a callee name to a
// function (or a universe built-in), not to a value holding one.
func namesFunction(s *check.Symbol) bool {
	return s != nil && (s.Kind == check.SymFunction || s.Kind == check.SymBuiltin)
}

func calleeName(call *parse.CallExpr) string {
	switch fn := call.Func.(type) {
	case *parse.IdentExpr:
		return fn.Name.Name
	case *parse.MemberExpr:
		return fn.Member.Name
	}
	return nodeName(call.Func)
}

// typeCall: a call whose callee is a type (R-05: the kind of the type
// decides). A construction (group, data variant, collection or String
// literal, the synthetic construction ending a constructor) consumes its
// fields; a copy with changes consumes its template; a conversion or a
// static literal reads its operand.
func (b *fbuild) typeCall(call *parse.CallExpr, sym *check.Symbol, ks []Kind) []int {
	if len(ks) != 1 {
		b.refuse("type-call-results")
	}
	ti := b.typeOf(call)
	if ti == nil && sym != nil {
		ti = sym.Type
	}
	k := ks[0]
	if sym != nil && sym.Kind == check.SymTypeParam && b.bl.Subst != nil {
		// a conversion to the instance's type argument (`N(x)`): its kind
		ti = b.inst(sym.Type)
		k = b.kind(ti, "convert")
	}
	if !k.Ref {
		// a conversion (range, real, Boolean, Integral), a static glyph
		var args []Arg
		for _, a := range call.Args {
			if a.Value != nil {
				args = append(args, Arg{b.expr(a.Value), Val})
			}
		}
		return []int{b.op1(CPrim, "convert", call, true, Raw, args...)}
	}
	var args []Arg
	template := call.CtorTemplate || (call.Synthetic && b.fd.Ctor != nil && b.fd.Ctor.Template)
	for i, a := range call.Args {
		if a.KeyExpr != nil {
			args = append(args, Arg{b.expr(a.KeyExpr), Consume})
		}
		if a.Value == nil {
			continue
		}
		v := b.expr(a.Value)
		args = append(args, Arg{v, Consume})
		_ = i
	}
	if template || (len(call.Args) > 0 && call.Args[0].From) {
		return []int{b.op1(CUpdate, "copy-with-changes", call, true, k, args...)}
	}
	return []int{b.op1(CNew, "construct", call, true, k, args...)}
}

// ---- nested functions: captures --------------------------------------------

// ComputeCaptures records, for every nested function among fds, the names
// of the enclosing functions' variables it reads, directly or through the
// nested functions it calls or passes (R-11-NEST-5, R-11-NEST-6).
func (bl *Builder) ComputeCaptures(fds []*parse.FunctionDecl) {
	// names declared in each function, its nested functions excluded
	declared := map[*parse.FunctionDecl]map[string]bool{}
	decls := func(fd *parse.FunctionDecl) map[string]bool {
		if m, ok := declared[fd]; ok {
			return m
		}
		m := map[string]bool{}
		for _, p := range fd.Params {
			m[p.Name.Name] = true
		}
		walk(fd, func(n parse.Node) bool {
			switch d := n.(type) {
			case *parse.NestedFuncStmt:
				return false
			case *parse.TypedVarDecl:
				m[d.Name.Name] = true
			case *parse.MutableVarDecl:
				m[d.Name.Name] = true
			case *parse.ConstDecl:
				m[d.Name.Name] = true
			case *parse.ForStmt:
				for _, x := range d.Vars() {
					m[x.Name] = true
				}
			case *parse.WithStmt:
				for _, wb := range d.Bindings {
					m[wb.Name.Name] = true
					if wb.Pack != nil {
						for _, n := range wb.Pack.Names {
							m[n.Name] = true
						}
					}
				}
				if d.PanicVar.Name != "" {
					m[d.PanicVar.Name] = true
				}
			case *parse.TryStmt:
				m[d.PanicVar.Name] = true
				if d.InfoVar.Name != "" {
					m[d.InfoVar.Name] = true
				}
			case *parse.DestructureStmt:
				for _, x := range d.Names {
					m[x.Name] = true
				}
			case *parse.SelectStmt:
				for _, br := range d.Branches {
					if br.Var.Name != "" {
						m[br.Var.Name] = true
					}
				}
			}
			return true
		})
		declared[fd] = m
		return m
	}
	for _, fd := range fds {
		walk(fd, func(n parse.Node) bool {
			if ns, ok := n.(*parse.NestedFuncStmt); ok {
				if ns.Decl != nil {
					bl.nestedOf[ns.Decl] = fd
				}
				return false
			}
			return true
		})
	}
	if len(bl.nestedOf) == 0 {
		return
	}
	direct := map[*parse.FunctionDecl]map[string]bool{}
	calls := map[*parse.FunctionDecl][]*parse.FunctionDecl{}
	for n, enc := range bl.nestedOf {
		own := decls(n)
		set := map[string]bool{}
		walk(n, func(x parse.Node) bool {
			if _, ok := x.(*parse.NestedFuncStmt); ok {
				return false
			}
			id, ok := x.(*parse.IdentExpr)
			if !ok || own[id.Name.Name] {
				return true
			}
			if sym := bl.cr.Refs[id]; sym != nil {
				if g, ok := sym.Decl.(*parse.FunctionDecl); ok && sym.Kind == check.SymFunction {
					if _, nested := bl.nestedOf[g]; nested {
						calls[n] = append(calls[n], g)
					}
					return true
				}
				switch sym.Kind {
				case check.SymVariable, check.SymParameter, check.SymConstant:
				default:
					return true
				}
			}
			for e := enc; e != nil; e = bl.nestedOf[e] {
				if decls(e)[id.Name.Name] {
					set[id.Name.Name] = true
					return true
				}
			}
			return true
		})
		direct[n] = set
	}
	// through the nested functions a nested function calls or passes: a
	// capture of the callee the caller does not declare is the caller's
	for changed := true; changed; {
		changed = false
		for n, gs := range calls {
			own := decls(n)
			for _, g := range gs {
				for name := range direct[g] {
					if !own[name] && !direct[n][name] {
						direct[n][name] = true
						changed = true
					}
				}
			}
		}
	}
	for n, set := range direct {
		var names []string
		for name := range set {
			names = append(names, name)
		}
		sort.Strings(names)
		bl.captures[n] = names
	}
}

// Enclosing returns the function fd is nested in (nil for a top-level one).
func (bl *Builder) Enclosing(fd *parse.FunctionDecl) *parse.FunctionDecl { return bl.nestedOf[fd] }

// constantRead reads a package constant (of this unit or a used one) where
// it is read. Every package constant has a value the compile-time evaluator
// computed (R-12-CONST-11); a constant of a scalar type is an IConst of that
// value, a range value or an optional scalar a constant aggregate, and a
// List, Set, Map, group or class value is static data read where it lies
// (the emitter's opaque constant read). There is no evaluation at the read.
func (b *fbuild) constantRead(sym *check.Symbol, x parse.Expr) (int, bool) {
	if sym == nil || sym.Kind != check.SymConstant {
		return 0, false
	}
	cd, ok := sym.Decl.(*parse.ConstDecl)
	if !ok || cd.Init == nil {
		return 0, false
	}
	if _, ok := b.cr.DeltaFold[x]; ok {
		// a named number bound to a delta type, proven exact by the checker
		// (R-02-NAMEDNUM-4): its scaled value, a constant of the delta type
		return b.konst(Raw, "", x), true
	}
	sv := check.StaticConstOf(b.cr, cd)
	if sv == nil {
		if oirDebug != "" {
			fmt.Fprintf(os.Stderr, "oir: constant %s of type %v has no static value\n", cd.Name.Name, sym.Type)
		}
		b.refuse("constant-without-static-value")
	}
	if sv.IsRange || sv.IsReal || sv.IsWide || sv.Type.Kind == check.TkRef {
		// a range value (two bounds) or an optional scalar (`{i1, T}`):
		// a constant aggregate (#1475, #1476)
		if k, ok := b.bl.rp.kind(sv.Type, b.scope()); ok && !k.Ref {
			t := b.f.NewVar("", k)
			b.add(&Instr{Op: IConst, T: []int{t}, Src: cd.Init, Static: sv, WordType: sv.Type})
			return t, true
		}
	}
	switch sv.Type.Kind {
	case check.TkSequence, check.TkSet, check.TkCollection, check.TkGroup, check.TkClass, check.TkRef:
		return 0, false // static data, read where it lies (findings #1076, #1090, #1474)
	case check.TkRange, check.TkByte, check.TkCountable, check.TkBoolean, check.TkEnum, check.TkIntegral, check.TkChar:
		// a scalar: a constant word (#1090)
		if k, ok := b.bl.rp.kind(sv.Type, b.scope()); ok && !k.Ref && !check.IsRangeValue(sv.Type) {
			t := b.f.NewVar("", k)
			if sv.Big != nil {
				// a named number past the signed word (R-02-INT_RANGE-3)
				b.add(&Instr{Op: IConst, T: []int{t}, Src: cd.Init, Static: sv, WordType: sv.Type})
				return t, true
			}
			b.add(&Instr{Op: IConst, T: []int{t}, Src: cd.Init, Word: sv.Word, HasWord: true, WordType: sv.Type})
			return t, true
		}
	case check.TkFunc:
		return 0, false
	}
	b.refuse("constant-static-%v", sv.Type.Kind)
	return 0, false
}

// Captures returns the names of the enclosing functions' variables the
// nested function fd reads (ComputeCaptures), in the order its capture
// parameters follow its own; nil for a top-level function.
// OwnedMask is, per parameter of fd, whether fd takes the argument by move
// (finding #1277): the checker's fact (check.EffectTable.Owned, or its
// interface's `owns`), nil for a function with none and in the runtime unit,
// whose callers the compiler writes by hand against borrowed signatures.
// Both the function and each call of it read it, so they agree on the
// calling convention of the function's owned entry (`<symbol>$own`).
func (bl *Builder) OwnedMask(fd *parse.FunctionDecl) []bool { return bl.ownedMask(fd) }

func (bl *Builder) ownedMask(fd *parse.FunctionDecl) []bool {
	if bl.cr == nil || bl.cr.RuntimeUnit || fd == nil {
		return nil
	}
	return bl.cr.Effects.OwnedParams(fd)
}

// OwnedBit is ownedBit for the lowerer.
func (bl *Builder) OwnedBit(fd *parse.FunctionDecl, k Kind) bool { return bl.ownedBit(fd, k) }

// ownedBit is whether a parameter of fd the mask owns is owned in the
// function or instance being built or called, its kind there being k (rule
// P over generic functions): a generic function's parameter over a type
// parameter is owned where the instance's type is a counted, not Releasable
// one, and borrowed where it is Releasable (a List of a Releasable T). The
// callee's body and each call decide it from the same kind, so they agree.
// For a function that is not generic the kind is the declared one, which
// the checker's fact already requires counted and not Releasable
// (check.ownedParamType): the bit is the fact.
func (bl *Builder) ownedBit(fd *parse.FunctionDecl, k Kind) bool {
	return k.Ref && !bl.U.Linear(k)
}

func (bl *Builder) Captures(fd *parse.FunctionDecl) []string { return bl.captures[fd] }

// CR is the CheckResult the builder reads.
func (bl *Builder) CR() *check.CheckResult { return bl.cr }

// mentionsBad: an `@T` of an unresolved T.
func mentionsBad(ti *check.TypeInfo) bool {
	return ti.Kind == check.TkRef && (ti.Elem == nil || ti.Elem.Kind == check.TkBad)
}

// own: the value x the binding of the variable dst at st takes, made
// dst's own when dst is a `mutable` variable or a loan parameter: such a
// binding is its value's sole holder from its binding on (R-00-MUTABLE-18),
// so its later updates are in place. `prim:own` consumes x and is decided
// at run time by the count (D-RC-4): x itself when it is the value's only
// reference, else a copy of it, which allocates and so raises on an edge
// of its own. No static analysis takes part (docs/spec/design/rc_reliability.md 2.2).
func (b *fbuild) own(dst, x int, st parse.Node) int {
	if !b.mutVars[dst] || !b.f.Vars[x].Kind.Ref || x == dst || b.bounded[dst] || b.f.Vars[dst].Bounded {
		// (a bounded variable's value is copied into its storage where
		// it is bound, a frame block or a checked heap value: R-17-BOUNDED-2)
		return x
	}
	return b.op1(CPrim, "own", st, true, b.f.Vars[x].Kind, Arg{x, Consume})
}

// updatesOf reports e as an update of the variable name: a call whose
// first operand (`op(name, …)`) or receiver (`name.op(…)`) is name.
func updatesOf(e parse.Expr, name string) bool {
	c, ok := e.(*parse.CallExpr)
	if !ok {
		return false
	}
	isName := func(x parse.Expr) bool {
		id, ok := x.(*parse.IdentExpr)
		return ok && id.Name.Name == name
	}
	if len(c.Args) > 0 && isName(c.Args[0].Value) {
		return true
	}
	if m, ok := c.Func.(*parse.MemberExpr); ok && isName(m.Object) {
		return true
	}
	return false
}

// markMutable records v as a `mutable` variable or a loan parameter.
func (b *fbuild) markMutable(v int) {
	if b.mutVars == nil {
		b.mutVars = map[int]bool{}
	}
	b.mutVars[v] = true
}

// TypeNamed is the type symbol a type name in value position names: `T`,
// or `Pkg.T` of a used package's type (a witness argument such as
// `Layout.decode(Wire.Frame, bytes)`, or the qualifier of
// `Math.Rounding.HalfEven`); nil for anything else.
func TypeNamed(cr *check.CheckResult, e parse.Expr) *check.Symbol {
	switch x := e.(type) {
	case *parse.IdentExpr:
		if sym := cr.Refs[x]; sym != nil && sym.Kind == check.SymType && sym.Type != nil {
			return sym
		}
	case *parse.MemberExpr:
		id, ok := x.Object.(*parse.IdentExpr)
		if !ok {
			return nil
		}
		ps := cr.Refs[id]
		if ps == nil || ps.Kind != check.SymPackage || ps.Members == nil {
			return nil
		}
		ms := ps.Members.Symbols[x.Member.Name]
		if len(ms) == 1 && ms[0] != nil && ms[0].Kind == check.SymType && ms[0].Type != nil {
			return ms[0]
		}
	}
	return nil
}

// QualifiedFunction is the function `Pkg.f` / `Gw.f` names when x, a
// qualified name, is a used package's (or gateway's) function, nil
// otherwise: a function in value position (R-11-FNARG-2, finding #2250).
func QualifiedFunction(cr *check.CheckResult, x *parse.MemberExpr) *check.Symbol {
	id, ok := x.Object.(*parse.IdentExpr)
	if !ok {
		return nil
	}
	ps := cr.Refs[id]
	if ps == nil || (ps.Kind != check.SymPackage && ps.Kind != check.SymGateway) || ps.Members == nil {
		return nil
	}
	ms := ps.Members.Symbols[x.Member.Name]
	if len(ms) != 1 || ms[0] == nil || ms[0].Kind != check.SymFunction || ms[0].Type == nil || ms[0].Type.Kind != check.TkFunc {
		return nil
	}
	if _, isFn := ms[0].Decl.(*parse.FunctionDecl); !isFn {
		return nil
	}
	return ms[0]
}

// TypeInstantiation: e is a collection type's instantiation written as a
// call, `List(Score)` / `Map(K, V)` (the receiver of `.fill`), every
// argument a type name.
func TypeInstantiation(cr *check.CheckResult, e parse.Expr) bool {
	return TypeInstantiationIn(cr, e, false)
}

// TypeInstantiationIn is TypeInstantiation where, in an instance of a
// generic body (instance), a type parameter is a type name too: the
// instance's substitution gives it its type (`List(T).fill(n, v)` in Core's
// `repeat`).
func TypeInstantiationIn(cr *check.CheckResult, e parse.Expr, instance bool) bool {
	call, ok := e.(*parse.CallExpr)
	if !ok || len(call.Args) == 0 {
		return false
	}
	id, ok := call.Func.(*parse.IdentExpr)
	if !ok {
		return false
	}
	switch id.Name.Name {
	case "List", "Set", "Map":
	default:
		return false
	}
	if sym := cr.Refs[id]; sym == nil || sym.Kind != check.SymType {
		return false
	}
	for _, a := range call.Args {
		if a.Name.Name != "" || (TypeNamed(cr, a.Value) == nil && !(instance && typeParamNamed(cr, a.Value))) {
			return false
		}
	}
	return true
}

// typeParamNamed reports whether e names a type parameter.
func typeParamNamed(cr *check.CheckResult, e parse.Expr) bool {
	id, ok := e.(*parse.IdentExpr)
	if !ok {
		return false
	}
	sym := cr.Refs[id]
	return sym != nil && sym.Kind == check.SymTypeParam && sym.Type != nil
}

// armFieldTypes maps each payload field read `s.f` inside a one-variant
// `when V` arm of a case over the union variable s to V's field type:
// the read the checker left untyped where several variants have a field
// of that name (`found.value` of a JsonValue), as the lowering's
// narrowing reads it.
func (b *fbuild) armFieldTypes() map[*parse.MemberExpr]*check.TypeInfo {
	if b.armFields != nil {
		return b.armFields
	}
	b.armFields = map[*parse.MemberExpr]*check.TypeInfo{}
	Walk(b.fd, func(n parse.Node) bool {
		cs, ok := n.(*parse.CaseStmt)
		if !ok {
			return true
		}
		id, ok := cs.Subject.(*parse.IdentExpr)
		if !ok {
			return true
		}
		subj := b.cr.Refs[id]
		ut := b.cr.TypeOf[cs.Subject]
		if subj == nil || ut == nil || ut.Kind != check.TkUnion {
			return true
		}
		for _, w := range cs.Whens {
			if w.Pattern.Others || len(w.Pattern.Values) != 1 {
				continue
			}
			name := ""
			switch v := w.Pattern.Values[0].(type) {
			case *parse.IdentExpr:
				name = v.Name.Name
			case *parse.MemberExpr:
				name = v.Member.Name
			}
			var fields []check.Field
			for _, c := range ut.Cases {
				if c.Name == name && !c.Member {
					fields = c.Fields
				}
			}
			if len(fields) == 0 {
				continue
			}
			if len(fields) == 1 && fields[0].Type != nil && fields[0].Type.Kind != check.TkBad {
				b.notePayloadReads(w.Body, subj, fields[0])
			}
			Walk(w.Body, func(m parse.Node) bool {
				x, ok := m.(*parse.MemberExpr)
				if !ok {
					return true
				}
				if o, ok := x.Object.(*parse.IdentExpr); ok && b.cr.Refs[o] == subj {
					for _, f := range fields {
						if f.Name == x.Member.Name && f.Type != nil && f.Type.Kind != check.TkBad {
							b.armFields[x] = f.Type
						}
					}
				}
				return true
			})
		}
		return true
	})
	return b.armFields
}

// RangeQueryStep reports a query step whose range-value receiver the
// builder materialises as the List of its members (prim:range-list).
func RangeQueryStep(name string) bool { return rangeQuerySteps[name] }

// targetKind is the kind of the i-th target of a destructuring
// declaration or assignment: a variable's, else its written type's.
func (b *fbuild) targetKind(st *parse.DestructureStmt, i int) (Kind, bool) {
	if i >= len(st.Names) {
		return Kind{}, false
	}
	if v, ok := b.vars[st.Names[i].Name]; ok {
		return b.f.Vars[v].Kind, true
	}
	if i < len(st.Types) && st.Types[i] != nil {
		return b.writtenKind(st.Types[i])
	}
	return Kind{}, false
}

// notePayloadReads records, in the arm body of a single-field variant,
// the bare reads of the case subject subj that read its payload in place
// (lowerCase's narrowCaseArm rebinds the subject to the payload; finding
// #859, R-17-BOUNDED-2): a `for` source, a subscript's collection, and
// the first operand of a measure (count, is_empty, contains, first,
// last, length). Each stands for the field read `s.f`, a synthetic node
// shared with the emitter (ArmPayload) and typed by the field.
func (b *fbuild) notePayloadReads(body *parse.Block, subj *check.Symbol, f check.Field) {
	if b.bl.armPayload == nil {
		b.bl.armPayload = map[*parse.IdentExpr]*parse.MemberExpr{}
	}
	note := func(e parse.Expr) {
		id, ok := e.(*parse.IdentExpr)
		if !ok || b.cr.Refs[id] != subj || b.bl.armPayload[id] != nil {
			return
		}
		m := &parse.MemberExpr{Object: id, Member: parse.Ident{Name: f.Name, Span: id.Name.Span}, Span: id.Span}
		b.bl.armPayload[id] = m
		b.armFields[m] = f.Type
	}
	Walk(body, func(n parse.Node) bool {
		switch x := n.(type) {
		case *parse.ForStmt:
			note(x.Iter)
		case *parse.IndexExpr:
			note(x.Array)
		case *parse.CallExpr:
			if id, ok := x.Func.(*parse.IdentExpr); ok && len(x.Args) >= 1 && x.Args[0].Name.Name == "" {
				switch id.Name.Name {
				case "count", "is_empty", "contains", "first", "last", "length":
					note(x.Args[0].Value) // (a measure of a union is none: the payload's)
				}
			}
		}
		return true
	})
}

// ArmPayload is the field read a bare case-subject read in a
// single-field variant's arm stands for (notePayloadReads), or nil.
func (bl *Builder) ArmPayload(id *parse.IdentExpr) *parse.MemberExpr {
	return bl.armPayload[id]
}

// loopNodes is a loop's parts for hoistUnique's walk: its body, its
// condition (when it has one) and its invariants.
func loopNodes(body *parse.Block, cond parse.Expr, invs []parse.Expr) []parse.Node {
	nodes := []parse.Node{body}
	if cond != nil {
		nodes = append(nodes, cond)
	}
	for _, e := range invs {
		nodes = append(nodes, e)
	}
	return nodes
}

// hoistUnique makes, once before a loop, the holding of each List the loop
// stores elements into sole (finding #2178): a list variable whose every
// mention in the loop (body, condition, invariants) is an element read or
// an element store (or the universe's `count(xs)` / `is_empty(xs)`, which
// read its length) is held by its own slot alone after its `make-unique`
// (the sole holder's value itself, or a copy), and nothing in the loop can
// share it, so the loop's stores are in place (Instr.Unique) with no count
// test or copy path each. A list a loop never stores into gets none. The
// variable must be a local or a `mutable` parameter (its slot is reached
// only through its name: C1) holding a List of an unbounded type (a
// bounded list's frame block has the store's own rule, frameStore) whose
// element is a word scalar (the store drops nothing). A
// `Position(xs)'try(n)` reads the length too (R-02-POS-3). A function that
// declares a nested function is left alone: a capture reads the list at
// its use, and the call that reads it does not name it. A copy made for a
// loop that then stores nothing costs time, never a result: the value
// is the same.
//
// The returned function ends the loop's hold; at is where the
// make-unique stands.
func (b *fbuild) hoistUnique(at parse.Node, nodes ...parse.Node) func() {
	if b.fd == nil || b.hasNestedFunc() {
		return func() {}
	}
	total := map[string]int{}
	allowed := map[string]int{}
	stored := map[string]*parse.IdentExpr{}
	for _, n := range nodes {
		if n == nil {
			continue
		}
		parse.Walk(n, func(x parse.Node) {
			switch x := x.(type) {
			case *parse.IdentExpr:
				total[x.Name.Name]++
			case *parse.IndexExpr:
				if id, ok := x.Array.(*parse.IdentExpr); ok && x.Via == "" {
					allowed[id.Name.Name]++
				}
			case *parse.CallExpr:
				// `Position(xs)'try(n)` (R-02-POS-3) reads xs's count only:
				// the narrowing compares n with it and keeps nothing of xs
				if a := check.TryAttrCall(x); a != nil {
					if pc := check.PositionTypeCall(a.X); pc != nil && len(pc.Args) == 1 {
						if id, ok := pc.Args[0].Value.(*parse.IdentExpr); ok {
							allowed[id.Name.Name]++
						}
					}
				}
				// the universe's `count(xs)` / `is_empty(xs)` (no overload of
				// the program's own: collBuiltin's test) reads the length
				// only; any other call may keep the list it is given
				// (`append(ys, xs)` shares it, R-00-MUTABLE-17's copy)
				if fn, ok := x.Func.(*parse.IdentExpr); ok && (fn.Name.Name == "count" || fn.Name.Name == "is_empty") &&
					len(x.Args) == 1 && x.Args[0].Name.Name == "" && !x.Args[0].Mutable &&
					b.cr.Overload[x] == nil && b.cr.MethodOverload[x] == nil {
					if id, ok := x.Args[0].Value.(*parse.IdentExpr); ok {
						allowed[id.Name.Name]++
					}
				}
			case *parse.NameBindStmt:
				if ix, ok := x.LHS.(*parse.IndexExpr); ok && ix.Via == "" {
					if id, ok := ix.Array.(*parse.IdentExpr); ok {
						stored[id.Name.Name] = id
					}
				}
			case *parse.CompoundAssignStmt:
				if ix, ok := x.LHS.(*parse.IndexExpr); ok && ix.Via == "" {
					if id, ok := ix.Array.(*parse.IdentExpr); ok {
						stored[id.Name.Name] = id
					}
				}
			}
		})
	}
	var held []int
	names := make([]string, 0, len(stored))
	for name := range stored {
		names = append(names, name)
	}
	sort.Strings(names)
	for _, name := range names {
		id := stored[name]
		v, ok := b.vars[name]
		if !ok || b.borParams[name] || b.uniqueIn[v] > 0 {
			continue
		}
		if total[name] != allowed[name] {
			continue
		}
		ti := b.typeOf(id)
		if ti == nil || ti.Kind != check.TkSequence || check.IsBounded(ti) || !uniqueElem(elemOf(ti)) {
			continue
		}
		base := b.placeValue(id)
		k := b.f.Vars[base].Kind
		t := b.op1(CUpdate, "make-unique", at, true, k, Arg{base, Consume})
		b.pins++
		b.lastInstr().Pin = b.pins
		b.store(id, t, at)
		if b.uniqueIn == nil {
			b.uniqueIn, b.pinOf = map[int]int{}, map[int]int{}
		}
		b.uniqueIn[v]++
		b.pinOf[v] = b.pins
		held = append(held, v)
	}
	return func() {
		for _, v := range held {
			b.uniqueIn[v]--
		}
	}
}

// uniqueElem: a List element a store overwrites with nothing to drop, a
// word scalar (no reference, no box: a 128-bit or optional element's slot
// owns its box).
func uniqueElem(et *check.TypeInfo) bool {
	if et == nil || check.IsWide(et) || check.IsRangeValue(et) {
		return false
	}
	switch et.Kind {
	case check.TkBoolean, check.TkIntegral, check.TkCountable, check.TkReal, check.TkChar, check.TkByte, check.TkRange, check.TkEnum:
		return true
	}
	return false
}

// hasNestedFunc: the function being built declares a nested function.
func (b *fbuild) hasNestedFunc() bool {
	if b.nestedFn == 0 {
		b.nestedFn = 1
		parse.Walk(b.fd, func(x parse.Node) {
			if _, ok := x.(*parse.NestedFuncStmt); ok {
				b.nestedFn = 2
			}
		})
	}
	return b.nestedFn == 2
}

// doublingOperands recognises LR11, the doubling rewrite: a Real product
// `(2.0 * a) * b` or `(a * 2.0) * b` whose second factor b is a variable
// bound to a float type that keeps b + b finite. Scaling by two is exact, so
// `(2a) * b` and `a * (2b)` both round the real product 2ab once; the
// source's intermediate `2.0 * a` is finite (R-02-FLOAT-CEILING), and
// `b + b` is finite because b lies inside its declared range, which stays
// below half the format's largest value. `2.0 * (a * b)` is not covered:
// a * b may be subnormal, where 2 * round(ab) and round(2ab) differ. A
// halving is never rewritten. A binary32 operation is left as written.
func (b *fbuild) doublingOperands(x *parse.BinaryExpr) (a, bb parse.Expr, ok bool) {
	if x.Op != scan.STAR {
		return nil, nil, false
	}
	inner, isB := x.Left.(*parse.BinaryExpr)
	if !isB || inner.Op != scan.STAR {
		return nil, nil, false
	}
	switch {
	case IsTwoLiteral(inner.Left):
		a = inner.Right
	case IsTwoLiteral(inner.Right):
		a = inner.Left
	default:
		return nil, nil, false
	}
	id, isID := x.Right.(*parse.IdentExpr)
	if !isID {
		return nil, nil, false
	}
	for _, e := range []parse.Expr{x, inner, a, x.Right} {
		ti := b.typeOf(e)
		if ti == nil || ti.Kind != check.TkReal || check.IsSingle(ti) || ti.HardwareName != "" {
			return nil, nil, false
		}
	}
	ti := b.typeOf(id)
	if !check.IsApproximate(ti) {
		return nil, nil, false
	}
	const half = math.MaxFloat64 / 2
	if !ti.HasRealBounds || math.IsNaN(ti.RealLow) || math.IsNaN(ti.RealHigh) || ti.RealLow < -half || ti.RealHigh > half {
		return nil, nil, false
	}
	return a, x.Right, true
}

// IsTwoLiteral: the Real literal 2.0.
func IsTwoLiteral(e parse.Expr) bool {
	lit, ok := e.(*parse.RealLiteral)
	if !ok {
		return false
	}
	v, err := strconv.ParseFloat(strings.ReplaceAll(lit.Text, "_", ""), 64)
	return err == nil && v == 2
}
