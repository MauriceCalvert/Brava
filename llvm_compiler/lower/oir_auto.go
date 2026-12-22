package lower

import (
	"encoding/json"
	"fmt"
	"maps"
	"os"
	"strconv"
	"strings"

	"bravac/check"
	"bravac/lower/ir"
	"bravac/oir"
	"bravac/parse"
)

// OIR code generation (phases P5 to P11 of docs/implement/rc_migration_plan.md;
// docs/spec/design/rc_decisions.md D-RC-5 full ANF with a new emitter, D-RC-12 one calling
// convention). For each function of the unit, the OIR is built, completed
// by the insertion pass and checked by the validator (oir/), then the
// emitter (oir_emit.go) writes the function from the OIR alone: every
// variable, every operation, every copy and drop is the OIR's. Every
// function of every unit -- the program's, Core's, the runtime's, a
// consumed package's generic instance, a used package's constant getter
// -- goes this way: a function whose OIR uses an operation or a
// representation the emitter does not carry is refused, and a refusal is
// a compile error (the old lowering and its ownership code are deleted,
// P11). Panics propagate by return (D-RC-14, oir_p6*.go).
//
// The loud-fail nets: the validator on every function (an insertion/
// validator inconsistency panics), W3 on the emitted function
// (oir_w3.go) and the refusal.

type oirAutoState struct {
	// builders of the consumed packages whose generic instances this
	// unit lowers (lowerGenericInstance against the package's
	// CheckResult, foreignInstCR), by CheckResult
	foreign map[*check.CheckResult]*oir.Builder
	core    bool // the unit is Core's (Options.Core)
	pkg     *parse.Package
	bl      *oir.Builder
	unit    map[*parse.FunctionDecl]bool
	// deferred is the first refusal, a compile error, held while
	// -oir-stats records the unit's
	// other functions (the census counts every refusal, not the first
	// one per unit); oirAutoFinish raises it once the unit is lowered
	deferred string
	// p6Pending is the refusal of the function being lowered, raised by
	// lowerFunctionNamed
	p6Pending       string
	stats           *os.File
	name            string
	fusedYieldLoops map[*parse.ForStmt]*parse.FunctionDecl
}

// AutoRecord is one function's line in the -oir-stats file.
type AutoRecord struct {
	Unit     string   `json:"unit"`
	Func     string   `json:"func"`
	Mode     string   `json:"mode"`
	Accepted bool     `json:"accepted"`
	Refused  string   `json:"refused,omitempty"`
	Instrs   int      `json:"instrs,omitempty"`
	Copies   int      `json:"copies,omitempty"`
	Drops    int      `json:"drops,omitempty"`
	Lines    int      `json:"llvm_lines,omitempty"`
	W3       []string `json:"w3,omitempty"`
}

func (l *lowerer) initOIRAuto(pkg *parse.Package, opts Options) {
	name := pkg.DirPath
	if pkg.IsProgramUnit && len(pkg.Files) > 0 {
		name = pkg.Files[0].Name
	}
	if pkg.Name != "" && !pkg.IsProgramUnit {
		name = pkg.Name
	}
	st := &oirAutoState{core: opts.Core, name: name, unit: map[*parse.FunctionDecl]bool{}, pkg: pkg}
	l.loopReport, l.noLoops = opts.LoopReport, opts.NoLoops
	l.noIntervals = opts.NoIntervals
	st.bl = oir.NewBuilder(name, l.cr)
	st.bl.CheckOld, st.bl.CheckContracts = l.contractChecks, l.contractChecks
	st.bl.CheckRefinedReads = l.debugMode
	st.bl.SeqOf = l.oirSeqOf
	st.bl.FreeForm = l.oirFreeForm
	st.bl.Catalogue = isCataloguePanic
	st.bl.SoleOK = l.soleOK // finding #2285
	st.bl.TakeOK = l.takeOK // rule T (take.go)
	st.bl.ClassFunc = l.oirClassFunc
	fds := oir.Functions(pkg)
	st.bl.ComputeCaptures(fds)
	for _, fd := range fds {
		st.unit[fd] = true
	}
	if opts.OIRStats != "" {
		path := strings.ReplaceAll(opts.OIRStats, "{pid}", strconv.Itoa(os.Getpid()))
		if fh, err := os.OpenFile(path, os.O_CREATE|os.O_APPEND|os.O_WRONLY, 0o644); err == nil {
			st.stats = fh
		}
	}
	l.oirAuto = st
}

// Refusal is the panic value of a function the OIR refuses (a construct
// the compiler does not lower). LowerWithOptions turns it into the unit's
// diagnostic, a compile error the driver reports (E_LOWER), never a crash
// of the compiler (finding #1275).
type Refusal string

// fail is a refusal that is a compile error: at once, or, while
// -oir-stats records the unit, once the unit's every function is recorded
// (oirAutoFinish).
func (st *oirAutoState) fail(msg string) {
	if st.stats == nil {
		panic(Refusal(msg))
	}
	if st.deferred == "" {
		st.deferred = msg
	}
}

// oirAutoFinish raises the compile error a census held (fail).
func (l *lowerer) oirAutoFinish() {
	if st := l.oirAuto; st != nil && st.deferred != "" {
		panic(Refusal(st.deferred))
	}
}

func (l *lowerer) oirAutoRecord(r *AutoRecord) {
	st := l.oirAuto
	if st.stats == nil {
		return
	}
	r.Unit = st.name
	if l.foreignInstCR != nil {
		// a consumed package's instance lowered here: counted as that
		// package's function
		for _, ext := range l.externs {
			if ext.CR == l.foreignInstCR && ext.Pkg != nil {
				r.Unit = ext.Pkg.Name
			}
		}
	}
	r.Mode = "auto"
	if b, err := json.Marshal(r); err == nil {
		st.stats.Write(append(b, '\n'))
	}
}

// lowerOIRAuto builds, completes, validates and emits fd through the OIR.
// It reports false, emitting nothing, when the builder, the insertion
// pass or the emitter refuses fd, with the refusal in st.p6Pending: a
// compile error (lowerFunctionNamed).
func (l *lowerer) lowerOIRAuto(fd *parse.FunctionDecl, name string, sig ir.Signature) bool {
	st := l.oirAuto
	if l.vpDry != nil {
		return l.vpDryOIR(fd, name, sig) // (a variant emitted to be thrown away, sub-step 7.7)
	}
	rec := &AutoRecord{Func: fd.Name.Name}
	if l.instSubst != nil {
		rec.Func += " " + name // a generic instance: one record per instance
	}
	refuse := func(reason string, _ bool) bool {
		rec.Refused = reason
		l.oirAutoRecord(rec)
		st.p6Pending = fmt.Sprintf("oir: %s.%s is outside the OIR (%s): every function goes through the OIR", st.name, fd.Name.Name, reason)
		return false
	}
	if !st.unit[fd] && l.foreignInstCR == nil {
		return refuse("not-a-unit-function", false)
	}
	if l.foreignInstCR != nil && hasNestedFunc(fd) {
		return refuse("foreign-nested", false) // a consumed package's instance: its captures are that package's
	}
	if reason := l.oirPrecheck(fd); reason != "" {
		return refuse(reason, false)
	}
	if fd.Yields && l.lazyEligible(fd) {
		return l.lowerLazyGenerator(fd, name, sig, rec, refuse)
	}
	em, reason := l.oirEmitOne(fd, nil, name, sig, nil)
	if em == nil {
		return refuse(reason, false)
	}
	// its nested functions (§11.6), each through the OIR with the
	// environment this function builds for them; one refused, the
	// function is refused with them (the old path builds its own)
	kids, reason := l.oirEmitNested(fd, em)
	if kids == nil && reason != "" {
		return refuse("nested-"+reason, false)
	}
	l.oirCommit(fd, em, rec)
	for _, k := range kids {
		l.oirCommit(k.fd, k, &AutoRecord{Func: fd.Name.Name + "." + k.fd.Name.Name})
	}
	return true
}

// oirEmitted is a function the emitter wrote, not yet in the module.
type oirEmitted struct {
	fd   *parse.FunctionDecl
	fn   *oir.Func
	e    *oirEmitter
	ir   *ir.Function
	name string
	sig  ir.Signature
	// the function's borrowed entry (finding #1277): when fd takes
	// parameters by move, the body is emitted under name `<symbol>$own`
	// and the symbol itself is a wrapper that takes the same arguments
	// borrowed (it dups each owned parameter, then calls the body). The
	// calls the emitter writes itself (emitCall) go to the owned entry with
	// a reference to give up; every other path to the function (a function
	// value, a task's entry, the runtime, a foreign unit's old call) keeps
	// the borrowed calling convention of D-RC-12.
	wrapName string
	wrapSig  ir.Signature
	ownMask  []bool
}

// ownName is the symbol of the owned entry of the function symbol sym.
func ownName(sym string) string { return p6SymSuffix(sym, SuffixOwn) }

// ownedSplit is the mask of the parameters fd takes by move when its
// symbol is split into the owned entry and the borrowed wrapper, nil
// otherwise: a plain top-level function (not a generic instance, not a
// result-slot variant, not a nested function, which take the owned
// convention under their one symbol or none).
func (l *lowerer) ownedSplit(fd, enc *parse.FunctionDecl, nest *oirNest) []bool {
	if enc != nil || nest != nil || l.curSret != "" || l.curReuse || l.curSole != nil || l.curBor || l.curVP != nil || l.instSubst != nil || l.foreignInstCR != nil {
		return nil
	}
	return l.oirBuilder().OwnedMask(fd)
}

// oirEmitOne builds, completes, validates and emits fd (a nested
// function when nest is set, enclosed by enc) into a detached function;
// nil and the reason when it is refused. A function whose emission is
// refused is built once more without rule T's takes (take.go): a take is
// an optimisation, never a reason to refuse a function.
func (l *lowerer) oirEmitOne(fd, enc *parse.FunctionDecl, name string, sig ir.Signature, nest *oirNest) (*oirEmitted, string) {
	em, reason := l.oirEmitOne0(fd, enc, name, sig, nest)
	for round := 0; em == nil && l.vpForce(reason); round++ {
		// a by-value parameter the body cannot keep as a block (sub-step
		// 7.5) is boxed at the entry and owned from there: built again so
		// that the OIR owns it
		if round > 2 {
			panic("lower: the by-value parameter fallback of " + fd.Name.Name + " does not settle (value-representation step 7.5)")
		}
		em, reason = l.oirEmitOne0(fd, enc, name, sig, nest)
	}
	if em == nil && strings.HasPrefix(reason, "emit:") && !l.loopsOff && !l.noLoops {
		// a loop the pass versioned that the emitter cannot honour is kept
		// as specified: the loop pass is an optimisation, never a reason
		// to refuse a function
		if l.loopReport != "" {
			fmt.Fprintf(os.Stderr, "%s: versioned loops dropped, the emitter refused: %s\n", name, reason)
		}
		l.loopsOff = true
		em2, reason2 := l.oirEmitOne0(fd, enc, name, sig, nest)
		l.loopsOff = false
		if em2 != nil {
			return em2, ""
		}
		if !strings.HasPrefix(reason2, "emit:") {
			return nil, reason2
		}
	}
	if em == nil && strings.HasPrefix(reason, "emit:") {
		bl := l.oirBuilder()
		if !bl.NoTake {
			bl.NoTake = true
			em2, _ := l.oirEmitOne0(fd, enc, name, sig, nest)
			bl.NoTake = false
			if em2 != nil {
				return em2, ""
			}
		}
	}
	return em, reason
}

func (l *lowerer) oirEmitOne0(fd, enc *parse.FunctionDecl, name string, sig ir.Signature, nest *oirNest) (*oirEmitted, string) {
	st := l.oirAuto
	bl := l.oirBuilder()
	if l.instSubst != nil {
		subst := l.instSubst
		bl.Subst = func(ti *check.TypeInfo) *check.TypeInfo {
			if ti.Kind == check.TkTypeParam || hasTypeParam(ti) || ti.Kind == check.TkRef {
				ti = l.substInstance(ti, subst, 0)
			}
			return l.builtinCollection(ti)
		}
	} else {
		bl.Subst = l.builtinCollection
	}
	if enc == nil && nest == nil {
		bl.SoleMask = l.variantOwnedMask(fd)
	}
	fn, err := bl.Build(fd, enc)
	bl.Subst, bl.SoleMask = nil, nil
	if err != nil {
		return nil, "build:" + err.(*oir.Refusal).Reason
	}
	if l.curSole != nil && enc == nil && nest == nil {
		oir.HoistOwnedScalarReads(fn) // (sole.go, finding #2285)
	}
	if !l.loopsOff {
		l.versionLoops(bl, fn) // the counted loops, versioned (oir/loops.go)
	}
	if err := oir.Insert(bl.U, fn); err != nil {
		if d := os.Getenv("OIR_DUMP"); d != "" && d == fd.Name.Name {
			os.Stderr.WriteString(fn.Dump()) // (as Insert left it)
		}
		return nil, "insert:" + err.Error()
	}
	oir.RuleU(fn) // the sole holders' element stores (unique.go)
	if vs := oir.Validate(bl.U, fn); len(vs) > 0 {
		var msgs []string
		for _, v := range vs {
			msgs = append(msgs, v.String())
		}
		panic(fmt.Sprintf("oir: auto: the validator rejects %s.%s after insertion (an insertion/validator inconsistency): %s\n%s",
			st.name, fd.Name.Name, strings.Join(msgs, "; "), fn.Dump()))
	}
	if d := os.Getenv("OIR_DUMP"); d != "" && d == fd.Name.Name {
		os.Stderr.WriteString(fn.Dump())
	}
	fsig := sig.Clone()
	if raisesExplicitly(fd) && (!l.p6() || l.lazyBody) {
		// a frame of its own in the call chain (R-15-SINK-20) where the
		// status pass does not run (no status ABI) and in a generator's body
		fsig.AddAttr("noinline")
	}
	if l.oirNestName == nil {
		l.oirNestName = map[*parse.FunctionDecl]string{}
	}
	if enc == nil && l.cr != nil && l.cr.SteadyStateFunction != "" && fd.Name.Name == l.cr.SteadyStateFunction {
		// The steady-state function keeps a frame of its own: the link's
		// stack bound (R-14-NOALLOC-9) measures the call path that reaches
		// it from main, and an inlined copy has no call edge to measure.
		fsig.AddAttr("noinline")
	}
	l.oirNestName[fd] = name
	var wrapName string
	var wrapSig ir.Signature
	ownMask := l.ownedSplit(fd, enc, nest)
	if ownMask == nil {
		ownMask = l.instanceOwnedSplit(fd, enc, nest, fn, bl.OwnedMask(fd))
	}
	if ownMask != nil {
		wrap := fsig.Clone()
		wrap.RemoveAttr("noinline")
		wrapName, wrapSig = name, wrap
		name = ownName(wrapName)
		fsig.Name = name
	}
	e := newOIREmitter(l, fd, fn, bl.U, name, fsig)
	e.nest = nest
	e.coro = l.lazyBody
	irfn, reason := e.run()
	if irfn == nil {
		return nil, "emit:" + reason
	}
	if d := os.Getenv("OIR_DUMP_IR"); d != "" && d == fd.Name.Name {
		for _, b := range irfn.Blocks {
			os.Stderr.WriteString(b.Label + ":\n" + strings.Join(b.Lines, "\n") + "\n")
		}
	}
	if w := oirW3(irfn, e.w3Facts()); len(w) > 0 {
		if d := os.Getenv("OIR_DUMP"); d != "" && d == fd.Name.Name {
			for _, b := range irfn.Blocks {
				os.Stderr.WriteString(b.Label + ":\n" + strings.Join(b.Lines, "\n") + "\n")
			}
		}
		if os.Getenv("BRAVA_OIR_RECORD") == "" {
			panic(fmt.Sprintf("oir: W3 rejects the emitted %s.%s (the emitter does not do what the OIR says): %s\n%s",
				st.name, fd.Name.Name, strings.Join(w, "; "), fn.Dump()))
		}
		return nil, "w3"
	}
	if l.p6() {
		// one landing per scope (oir_p6_share.go), kept only when W3 still
		// reads the shared form as it read the emitted one: merging two
		// equal blocks entered with different ownership would break W3's
		// merge equality (the R-13-SELECT-4 select waits)
		shared := &ir.Function{Name: irfn.Name, Sig: irfn.Sig}
		for _, b := range irfn.Blocks {
			shared.Blocks = append(shared.Blocks, &ir.BasicBlock{Label: b.Label, Lines: append([]string(nil), b.Lines...), Locations: append([]string(nil), b.Locations...)})
		}
		p6ShareLandings(shared, l.debugMode)
		if len(shared.Blocks) < len(irfn.Blocks) && len(oirW3(shared, e.w3Facts())) == 0 {
			irfn.Blocks = shared.Blocks
		}
	}
	return &oirEmitted{fd: fd, fn: fn, e: e, ir: irfn, name: name, sig: fsig, wrapName: wrapName, wrapSig: wrapSig, ownMask: ownMask}, ""
}

// oirEmitNested emits the nested functions declared in the body of the
// emitted function par (and theirs), each named after its enclosing
// function's emitted name (`@brava_main.inner`, the old path's
// lowerNestedFuncStmt) and taking its environment first (withEnvParam).
// It returns nil and the first refusal when one is refused.
func (l *lowerer) oirEmitNested(fd *parse.FunctionDecl, par *oirEmitted) ([]*oirEmitted, string) {
	var kids []*oirEmitted
	var children []*parse.FunctionDecl
	oir.Walk(fd.Body, func(n parse.Node) bool {
		if ns, ok := n.(*parse.NestedFuncStmt); ok {
			if ns.Decl != nil && ns.Decl.Body != nil {
				children = append(children, ns.Decl)
			}
			return false
		}
		return true
	})
	for _, c := range children {
		if l.oirBuilder().Enclosing(c) != fd {
			return nil, "enclosing"
		}
		if reason := l.oirPrecheckBody(c); reason != "" {
			return nil, reason
		}
		caps := l.oirBuilder().Captures(c)
		nest := &oirNest{caps: caps, ti: map[string]*check.TypeInfo{}}
		for _, name := range caps {
			ti := par.e.capType(name)
			if ti == nil {
				return nil, "capture-type-" + name
			}
			nest.ti[name] = ti
		}
		name := par.name + "." + c.Name.Name
		sig := withEnvParam(l.functionSig(c, name))
		k, reason := l.oirEmitOne(c, fd, name, sig, nest)
		if k == nil {
			return nil, reason
		}
		kids = append(kids, k)
		gk, reason := l.oirEmitNested(c, k)
		if gk == nil && reason != "" {
			return nil, reason
		}
		kids = append(kids, gk...)
	}
	return kids, ""
}

// oirCommit adds an emitted function to the module as the old path's
// would be.
func (l *lowerer) oirCommit(fd *parse.FunctionDecl, em *oirEmitted, rec *AutoRecord) {
	irfn := em.ir
	if l.debugMode && len(em.fn.FusedYieldLoops) != 0 {
		if l.oirAuto.fusedYieldLoops == nil {
			l.oirAuto.fusedYieldLoops = map[*parse.ForStmt]*parse.FunctionDecl{}
		}
		maps.Copy(l.oirAuto.fusedYieldLoops, em.fn.FusedYieldLoops)
	}
	if l.p6() {
		if l.p6Frames == nil {
			l.p6Frames = map[*ir.Function]bool{}
		}
		l.p6Frames[irfn] = true
		{
			if l.p6W3 == nil {
				l.p6W3 = map[*ir.Function]w3Facts{}
			}
			l.p6W3[irfn] = em.e.w3Facts()
		}
	}
	if vn := strings.TrimSuffix(em.name, "\""); strings.HasSuffix(vn, SuffixSret) || strings.HasSuffix(vn, SuffixVP) {
		// a result-slot or by-value-parameter variant called before its
		// definition (a recursive call, a caller above its callee) was
		// declared where it was called
		l.b.Mod.RemoveExtern(em.name)
	}
	l.b.Mod.Funcs = append(l.b.Mod.Funcs, irfn)
	l.b.Enter(irfn)
	l.curSig = em.sig.String()
	l.noteFrameEntry(em.name, fd)
	if !em.e.coro {
		// (a coroutine body runs on its consumer's stack, each resume a
		// call the consumer's own check covers: lazy.go)
		l.markStackChecked()
	}
	l.b.Fn, l.b.Block = nil, nil
	if em.ownMask != nil {
		l.b.Mod.RemoveExtern(em.name)
		l.ownedWrapper(em)
	}
	stc := em.fn.Count()
	rec.Accepted, rec.Instrs, rec.Copies, rec.Drops = true, stc.Instrs, stc.Copies, stc.Drops
	for _, b := range irfn.Blocks {
		rec.Lines += len(b.Lines)
	}
	l.oirAutoRecord(rec)
	if d := os.Getenv("OIR_DUMP"); d != "" && d == fd.Name.Name {
		for _, b := range irfn.Blocks {
			os.Stderr.WriteString(b.Label + ":\n" + strings.Join(b.Lines, "\n") + "\n")
		}
	}
}

// oirPrecheck refuses a function before its OIR is built when its source
// carries a checker side table the emitter does not apply yet (the
// implicit conversions lowerExprV performs after an expression: a wide
// binding, a code-point text, a prebuilt parser, a bounded check, a real
// result check, a promotion or injection, a single-precision literal, a
// delta fold), or a form the emitter does not carry. The emitter itself
// refuses every operation it does not know; this is the coarse net for
// the conversions, which are not OIR instructions of their own.
func (l *lowerer) oirPrecheck(fd *parse.FunctionDecl) string {
	if l.oirBuilder().Enclosing(fd) != nil {
		return "nested" // emitted with its enclosing function (oirEmitNested)
	}
	return l.oirPrecheckBody(fd)
}

// oirPrecheckBody is oirPrecheck's net for every function, nested ones
// included.
func (l *lowerer) oirPrecheckBody(fd *parse.FunctionDecl) string {
	if functionYields(fd) && !fd.Yields {
		return "generator"
	}
	// (the tuple result-slot variant, finding #847, writes its results
	// into the caller's cells: oirEmitter.retTuple)
	if sym := l.cr.Symbols[fd]; sym == nil || sym.Type == nil || mentionsTypeParamFn(sym.Type) {
		return "generic"
	}
	reason := ""
	var visit func(n parse.Node) bool
	visit = func(n parse.Node) bool {
		if reason != "" {
			return false
		}
		// (a WideBind is the emitter's: fit brings a value across the
		// 128-bit boundary where it is bound, wideNodes keeps the exact
		// intermediates; an approximate result's range check is the
		// emitter's, after the call; a delta fold is a constant, konst)
		switch n.(type) {
		case *parse.NestedFuncStmt:
			// its body is the nested function's (oirEmitNested); it is
			// not walked as this function's
			return false
		case *parse.TryStmt, *parse.WithStmt:
			// a handler and a `with`'s unwind are reached by a panic
			// edge, which propagation by return emits (oir_p6.go)
		case *parse.RespondStmt:
			reason = "stmt-" + nodeName(n)
		}
		return reason == ""
	}
	oir.Walk(fd, visit)
	return reason
}

func mentionsTypeParamFn(ft *check.TypeInfo) bool {
	for _, p := range ft.Params {
		if mentionsTypeParam(p) {
			return true
		}
	}
	for _, r := range ft.Returns {
		if mentionsTypeParam(r) {
			return true
		}
	}
	return false
}

func nodeName(n parse.Node) string {
	s := fmt.Sprintf("%T", n)
	return strings.TrimPrefix(s, "*parse.")
}

var _ = ir.Mangle

// oirBuilder is the OIR builder of the unit whose CheckResult the lowerer
// reads now: the unit's own, or a consumed package's while one of its
// generic instances is lowered here (foreignInstCR).
func (l *lowerer) oirBuilder() *oir.Builder {
	st := l.oirAuto
	if st.bl.CR() == l.cr {
		return st.bl
	}
	if st.foreign == nil {
		st.foreign = map[*check.CheckResult]*oir.Builder{}
	}
	bl, ok := st.foreign[l.cr]
	if !ok {
		bl = oir.NewBuilder(st.name, l.cr)
		bl.CheckOld, bl.CheckContracts = l.contractChecks, l.contractChecks
		bl.CheckRefinedReads = l.debugMode
		bl.SeqOf = l.oirSeqOf
		bl.FreeForm = l.oirFreeForm
		bl.Catalogue = isCataloguePanic
		bl.SoleOK = l.soleOK
		bl.TakeOK = l.takeOK
		bl.ClassFunc = l.oirClassFunc
		st.foreign[l.cr] = bl
	}
	return bl
}

func hasNestedFunc(fd *parse.FunctionDecl) bool {
	found := false
	oir.Walk(fd, func(n parse.Node) bool {
		if _, ok := n.(*parse.NestedFuncStmt); ok {
			found = true
		}
		return !found
	})
	return found
}

// withEnvParam prepends the environment parameter to a nested
// function's signature `RET @name(params)`.
func withEnvParam(sig ir.Signature) ir.Signature {
	sig.Params = append([]ir.Param{{Type: "ptr", Name: "%__env"}}, sig.Params...)
	return sig
}
