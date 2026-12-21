package lower

import (
	"fmt"
	"os"
	"strconv"
	"strings"

	"bravac/check"
	"bravac/lower/facts"
	"bravac/lower/ir"
	"bravac/oir"
	"bravac/parse"
)

// Phase P6 (docs/implement/rc_migration_plan.md; docs/spec/design/rc_decisions.md D-RC-14): panics
// propagate by return, the only mode since the cut-over (docs/spec/design/decisions.md
// r7e's design, r7j-b).
//
// A raise (brava_rt_panic and its typed, user and resume forms) stores
// the panic state and returns the status of a panic in flight (the status
// ABI, oir_p6_status.go; since R11a there is no panic word: the runtime is
// Brava with the same ABI). Every frame reads the status of each call that
// may raise and leaves by that call's panic edge: in an OIR frame the edge of the OIR instruction the call belongs
// to (insertion's landing block, which drops what the frame holds there,
// then the innermost handler or the function's panic exit), so a panic
// releases exactly what a normal exit would (D-RC-12). A frame's panic
// exit returns a zero result, which no caller reads: its own test sends
// it to its own edge. The program's entry ends an unrecovered panic with
// the sink walk (brava_rt_panic_unwound); the task's fiber hands it to the
// scheduler's delivery; an exported function's C symbol ends it at the
// boundary, so no panic returns into foreign code (D-RC-16).
//
// The emitter marks each OIR instruction's first line (`; p6.i N`) and
// each terminator's (`; p6.t N`); p6Pass rewrites the function's text
// once it is emitted: a raise followed by `unreachable` (the old
// helpers' noreturn form) continues to the instruction's edge, and every
// other call that may raise is followed by the test of the word
// @brava_rt_pword, the emitter's marker, which the status pass turns into
// the test of the call's status (no module links a word: p6WordGone). A call the
// OIR places in an instruction without a panic edge that may raise is a
// refusal (strict: unknown means it may raise). Under the flag every
// function of the unit must go through the OIR (oir_auto.go); a refusal
// is a compile error, so no old-path frame continues past a raise. The
// lowerer's generated helpers (walks, formatters, adapters) keep their
// old code and get the same rewrite with their own exit as the edge
// (p6Helpers): they propagate by return, and what they hold on that path
// stays, as under longjmp (#793).

// p6Word names the emitter's marker of a raise status (a test after a call,
// a frame exit's store): input of the status pass only.
const p6Word = "@brava_rt_pword"

// mdCold is the branch weights of a test whose true edge is cold: the
// word's or the status's test, whose panic edge is cold. Without them
// LLVM's static heuristic for `x != 0` takes the edge as the likely way,
// every call site after a test looks cold, and the inliner keeps the
// frame's small callees out of line (finding #1072).
func (l *lowerer) mdCold() string {
	return l.b.Mod.Meta.Keyed("prof.cold", func(string) string {
		return `!{!"branch_weights", i32 1, i32 1048575}`
	})
}

// mdLikely is the branch weights of a test whose true edge is the likely
// way (a fast path).
func (l *lowerer) mdLikely() string {
	return l.b.Mod.Meta.Keyed("prof.likely", func(string) string {
		return `!{!"branch_weights", i32 1048575, i32 1}`
	})
}

// mdNoVectorLoop is the loop metadata of a back edge LLVM must not
// vectorise (slotLoopMD).
func (l *lowerer) mdNoVectorLoop() string {
	return l.b.Mod.Meta.Keyed("loop.novec", func(self string) string {
		enable := l.b.Mod.Meta.Keyed("loop.novec.enable", func(string) string {
			return `!{!"llvm.loop.vectorize.enable", i1 false}`
		})
		return "distinct !{" + self + ", " + enable + "}"
	})
}

// p6RaiseMark ends a call the emitter makes as a raise (emitRaise): a
// call of a runtime raise entry whose status is 1 (C5), after which the
// site continues to its panic edge (the old noreturn form follows it with
// `unreachable`, which p6Text turns into the edge). The mark is the
// emitter's statement; p6Infer checks it against the callee's C5 (the
// runtime's facts record, or the unit's own derivation in the runtime).
const p6RaiseMark = ir.RaiseMark

// p6ClaimMark ends a call of one of the runtime's own functions that
// stands where no panic edge is (a drop, a release): in the runtime unit
// its facts are the module's own, decided only once every function is
// emitted, so the call is left untested and p6Infer checks that its
// callee raises nothing.
const p6ClaimMark = "; p6.claim"

// p6PartMark ends the call of a collection descriptor's part function
// (the runtime's call_part intrinsic, store_kinds.brava): the callee is
// one of the lowerer's part functions (partFn: a holder's walk
// `@brava_held_retain.N` / `@brava_held_release.N`, a box's
// `@brava_part_*_box`, a channel end's `@brava_part_*_endN`), each on
// p6NoRaise's list and checked to raise nothing in the module that
// defines it (p6Infer). So the indirect call raises nothing.
const p6PartMark = "; brava.part"

// p6StatusMark ends the runtime's status call of a function value
// (brava.call_status, Runtime/intrinsics.brava): the runtime reads the
// call's status itself (a task's panic is delivered, a formatter's or a
// sink's recorded, never propagated), so the call carries no test.
const p6StatusMark = "; brava.status"

// p6SafeMark ends a call the emitter left without a test because it raises
// nothing where it stands (p6Text's noRaise: its operands are in range):
// the status pass does not read its status.
const p6SafeMark = "; p6.safe"

// p6Quiet reports a callee known, where the call is emitted, to raise
// no Brava panic: an LLVM intrinsic; a C8 foreign entry; a runtime function the
// runtime's facts record states C4; and a helper the lowerer defines in
// this module (a text definition that calls no status function, a held
// walk), which p6Infer checks
// (p6QuietUsed). Any other callee may raise: unknown means it may raise
// (a foreign or typed-collection callee too: its call is tested here and
// removed by p6Infer when its kind raises nothing).
func (l *lowerer) p6Quiet(callee string) bool {
	switch {
	case strings.HasPrefix(callee, "%"):
		return false
	case strings.HasPrefix(callee, "@llvm."), facts.ForeignNoReturn[callee]:
		// (a C8 entry ends the process: nothing follows its call to test)
		return true
	case strings.HasPrefix(callee, "@brava.gen_") && callee != "@brava.gen_collect" && callee != "@brava.gen_fill":
		// a lazy generator's text helpers (lazy.go): a start or a resume
		// reports the body's panic by the iterator's state, which the
		// caller raises with its own edge; the others read or write the
		// stream's and the iterator's words (a collection and a fill
		// append, which may raise)
		return true
	case strings.HasPrefix(callee, "@brava_"):
		// a runtime function, or another runtime unit's gateway function
		if s, ok := l.rtFacts.Lookup(callee); ok && s.NoRaise {
			return true
		}
	}
	if l.quietText(callee) || l.isHeldWalk(callee) {
		if l.p6QuietUsed == nil {
			l.p6QuietUsed = map[string]bool{}
		}
		l.p6QuietUsed[callee] = true
		return true
	}
	return false
}

// quietText reports a helper the module defines as text that calls no
// function with the status ABI (a runtime function that may raise, by the
// record, or a function value): one that does is lifted into the module's
// functions and gets the status ABI when it raises (p6TextToFuncs), so its
// calls are tested.
func (l *lowerer) quietText(callee string) bool {
	body, ok := l.b.Mod.TextBody(callee)
	if !ok {
		return false
	}
	for _, ln := range body {
		t := strings.TrimSpace(ir.Plain(ln))
		if c := p6Callee(t); c != "" && !strings.HasSuffix(t, p6PartMark) &&
			(strings.HasPrefix(c, "%") || l.p6ExternKind(c) == p6KStatus && strings.HasPrefix(c, "@brava_rt_")) {
			return false
		}
	}
	return true
}

// p6Claimable reports a callee whose call may stand untested where no edge
// is, its claim checked by p6Infer (p6ClaimMark): in the runtime unit, one
// of the runtime's own functions.
func (l *lowerer) p6Claimable(callee string) bool {
	return l.runtime && strings.HasPrefix(callee, "@brava_rt_")
}

// isHeldWalk reports a held walk the lowerer generated (held.go).
func (l *lowerer) isHeldWalk(sym string) bool {
	if l.heldWalkSyms == nil {
		return false
	}
	return l.heldWalkSyms[sym]
}

// p6Callee is the callee of a call line ("" when the line is no call),
// `@name` or the register of an indirect call.
func p6Callee(line string) string {
	t := strings.TrimSpace(line)
	if i := strings.Index(t, " = "); i > 0 && strings.HasPrefix(t, "%") {
		t = t[i+3:]
	}
	for _, p := range []string{"tail ", "musttail ", "notail "} {
		t = strings.TrimPrefix(t, p)
	}
	if !strings.HasPrefix(t, "call ") {
		return ""
	}
	// the callee is the first `@name(` or `%reg(` after the result type
	for i := 5; i < len(t); i++ {
		c := t[i]
		if c != '@' && c != '%' {
			continue
		}
		j := i + 1
		if j < len(t) && t[j] == '"' {
			k := strings.IndexByte(t[j+1:], '"')
			if k < 0 {
				return ""
			}
			j += k + 2
		} else {
			for j < len(t) && t[j] != '(' && t[j] != ' ' && t[j] != ',' && t[j] != ')' {
				j++
			}
		}
		if j < len(t) && t[j] == '(' {
			return t[i:j]
		}
	}
	return ""
}

// sigRetType is the LLVM result type of a function signature.
func sigRetType(sig string) string {
	at := strings.Index(sig, " @")
	if at < 0 {
		return ""
	}
	head := strings.Fields(sig[:at])
	for len(head) > 1 && linkageWord[head[0]] {
		head = head[1:]
	}
	if len(head) > 0 && head[0] == "define" {
		head = head[1:]
		for len(head) > 1 && linkageWord[head[0]] {
			head = head[1:]
		}
	}
	return strings.Join(head, " ")
}

// p6ZeroRet is the `ret` of a zero result of type ty.
func p6ZeroRet(ty string) string {
	if ty == "void" || ty == "" {
		return "ret void"
	}
	return "ret " + ty + " zeroinitializer"
}

// p6Site is what the marked lines belong to: an instruction (its panic
// edge's block when it raises), a terminator, or nothing yet.
type p6Site struct {
	in   *oir.Instr
	term *oir.Term
	blk  int    // the terminator's block
	land string // a landing of the instruction's own fresh references (p6Own), before its edge
}

// p6Land is the landing p6Own made: it drops the instruction's own fresh
// references, then continues to the edge of the site it was entered from.
type p6Land struct {
	label string
	drop  func()
	to    p6Site
}

// p6Text rewrites fn's blocks after emission. edge gives the label a
// raise at the current site continues to ("" when the site has no
// edge); refuse is called with the reason when a call that may raise
// sits where no edge is.
// quiet reports a callee known to raise nothing (p6Quiet); claim, a
// callee whose call may stand untested where no edge is (p6Claimable).
func p6Text(fn *ir.Function, sites []p6Site, edge func(p6Site) string, refuse func(string), noRaise func(string) bool, quiet, claim func(string) bool, debugLocation func(p6Site) string, cold string) {
	var out []*ir.BasicBlock
	cur := p6Site{}
	loc := ""
	renames := map[string]string{}
	var stubs []*ir.BasicBlock
	n := 0
	for _, b := range fn.Blocks {
		nb := &ir.BasicBlock{Label: b.Label}
		out = append(out, nb)
		lines := b.Lines
		for i := 0; i < len(lines); i++ {
			ln := lines[i]
			t := strings.TrimSpace(ln)
			if strings.HasPrefix(t, "; p6.") {
				if id, err := strconv.Atoi(strings.TrimSpace(t[len("; p6.i"):])); err == nil && id < len(sites) {
					cur = sites[id]
					if debugLocation != nil {
						loc = debugLocation(cur)
					}
				}
				continue
			}
			callee := p6Callee(t)
			if callee == "" {
				nb.Append(loc, ln)
				continue
			}
			next := ""
			if i+1 < len(lines) {
				next = strings.TrimSpace(lines[i+1])
			}
			raise := strings.HasSuffix(t, p6RaiseMark)
			switch {
			case raise && next == "unreachable":
				// the old noreturn form: the raise returns with the word
				// set and continues to the site's edge
				to := edge(cur)
				if to == "" {
					refuse("p6-raise-unedged" + p6SiteName(cur))
				}
				// (the word is cleared while the landing drops: a frame of
				// the runtime the drops call would read a set word as its
				// own callee's panic; the panic exit sets it again)
				nb.Append(loc, ln, fmt.Sprintf("  store i64 0, ptr %s, "+pAl8+"", p6Word), "  br label %"+to)
				i++
			case noRaise != nil && noRaise(t):
				// a call the emitter knows raises nothing here (its operands
				// are in range: a pack's or an iteration's read), whatever
				// its callee may do elsewhere: its status is not read
				// (p6SafeMark, oir_p6_status.go)
				nb.Append(loc, ln+" "+p6SafeMark)
			case raise || quiet(callee) || strings.HasSuffix(t, p6PartMark) || strings.HasSuffix(t, p6StatusMark):
				// a raise the emitter follows with its own edge (a panic
				// statement's record), or a call that never raises; a raise
				// entry Brava code calls as a function (the runtime's
				// `panic_index_out_of_range()`, a call instruction) carries
				// no mark, returns a panic and is tested like any call
				nb.Append(loc, ln)
			default:
				to := edge(cur)
				if to == "" && claim != nil && claim(callee) {
					// the runtime's own function where no edge is: claimed
					// to raise nothing, checked by p6Infer
					nb.Append(loc, ln+" "+p6ClaimMark)
					continue
				}
				if to == "" {
					if os.Getenv("OIR_WHY") != "" {
						fmt.Fprintf(os.Stderr, "oir-why: unedged %s at %s\n", callee, p6SiteName(cur))
					}
					refuse("p6-unedged-" + strings.TrimPrefix(callee, "@"))
				}
				n++
				w, z, c := fmt.Sprintf("%%p6w.%d", n), fmt.Sprintf("%%p6z.%d", n), fmt.Sprintf("p6.c%d", n)
				stub := fmt.Sprintf("p6.l%d", n)
				nb.Append(loc, ln,
					fmt.Sprintf("  %s = load i64, ptr %s, "+pAl8+"", w, p6Word),
					fmt.Sprintf("  %s = icmp ne i64 %s, 0", z, w),
					fmt.Sprintf("  br i1 %s, label %%%s, label %%%s, !prof %s", z, stub, c, cold))
				// the panic edge clears the word while the frame drops what
				// it holds (its exit sets it again)
				stubs = append(stubs, &ir.BasicBlock{Label: stub, Lines: []string{
					fmt.Sprintf("  store i64 0, ptr %s, "+pAl8+"", p6Word), "  br label %" + to}})
				renames[b.Label] = c
				nb = &ir.BasicBlock{Label: c}
				out = append(out, nb)
			}
		}
	}
	if len(renames) > 0 {
		// a phi naming a split block as its predecessor names the block's
		// last piece, which holds the terminator now
		for _, b := range out {
			for i, ln := range b.Lines {
				if !strings.Contains(ln, " phi ") {
					continue
				}
				for old, nw := range renames {
					ln = strings.ReplaceAll(ln, "%"+old+" ]", "%"+nw+" ]")
					ln = strings.ReplaceAll(ln, "%"+old+"]", "%"+nw+"]")
				}
				b.Lines[i] = ln
			}
		}
	}
	fn.Blocks = append(out, stubs...)
}

// p6Edge is the label a raise at site s continues to ("" when s has no
// edge).
func (e *oirEmitter) p6Edge(s p6Site) string {
	switch {
	case s.land != "":
		return s.land
	case s.in != nil && s.in.Raise:
		return blockLabel(s.in.PB)
	case s.term != nil && s.term.Tag == oir.TPanic:
		e.p6ExitUsed = true
		return "p6.exit"
	case s.term != nil && s.term.Tag == oir.TRet:
		// a raise while the results are made (a range check, the
		// pack of several results): the results' landing, then the
		// frame's exit; a return inside a `try` or `with` body would
		// owe the raise to that body's handler (not built: refused)
		if s.term.InTry {
			e.refuse("p6-ret-raise-in-try-body")
		}
		return fmt.Sprintf("p6.rl%d", s.blk)
	}
	return ""
}

// p6Own enters a part of the current instruction that holds fresh
// references of its own (a construction's partial result, an element's
// reference not yet stored): until p6OwnEnd, a raise first runs drop
// (which drops them, and raises nothing), then takes the instruction's
// edge. So an instruction whose edge consumed nothing (W3, the OIR's
// rule for a panic edge) leaves nothing behind either (D-RC-12).
func (e *oirEmitter) p6Own(drop func()) {
	outer := e.p6Sites[len(e.p6Sites)-1]
	lab := e.l.b.FreshLabel("p6.own")
	e.p6Lands = append(e.p6Lands, p6Land{label: lab, drop: drop, to: outer})
	e.p6Outer = append(e.p6Outer, outer)
	s := outer
	s.land = lab
	e.p6Mark(s)
}

// p6OwnEnd leaves the part p6Own entered: its references are stored (or
// given back) from here.
func (e *oirEmitter) p6OwnEnd() {
	outer := e.p6Outer[len(e.p6Outer)-1]
	e.p6Outer = e.p6Outer[:len(e.p6Outer)-1]
	e.p6Mark(outer)
}

// p6EmitLands emits p6Own's landings after the function's blocks. Their
// drops raise nothing: a call there that may raise has no edge (refused).
func (e *oirEmitter) p6EmitLands() {
	for _, ld := range e.p6Lands {
		to := e.p6Edge(ld.to)
		e.l.b.StartBlock(ld.label)
		e.p6Mark(p6Site{})
		ld.drop()
		e.emit("br label %%%s", to)
	}
}

// p6Pass rewrites the emitted function (see p6Text) and adds its panic
// exit.
func (e *oirEmitter) p6Pass() {
	// (a read in range, an iteration's step or a cell of a pack, is a
	// slot read with no check and no call: rt_accessors.go)
	noRaise := func(string) bool { return false }
	p6Text(e.fn, e.p6Sites, e.p6Edge, func(r string) { e.refuse("%s", r) }, noRaise, e.l.p6Quiet, e.l.p6Claimable, e.debugFunction(), e.l.mdCold())
	e.p6ExitBlock("p6.exit", e.p6ExitUsed)
}

func (e *oirEmitter) p6ExitBlock(label string, used bool) {
	if !used {
		return
	}
	var lines []string
	if e.isMain {
		lines = []string{"  call void @brava_rt_panic_unwound()", "  " + pUnreachNoRet}
		e.l.ensureExtern("@brava_rt_panic_unwound")
	} else {
		lines = []string{"  " + p6ZeroRet(e.fn.Sig.Ret)}
	}
	// the panic goes back to the caller with the word set
	lines = append([]string{fmt.Sprintf("  store i64 1, ptr %s, "+pAl8+"", p6Word)}, lines...)
	e.fn.Blocks = append(e.fn.Blocks, &ir.BasicBlock{Label: label, Lines: lines})
}

// p6RetLanding is the landing of a raise at a `return` (its results'
// checks, the pack of several results): the results are dropped, then
// the frame's panic exit. A raise there consumed nothing (W3's rule for a
// panic edge), so every counted result is still its slot's.
func (e *oirEmitter) p6RetLanding(bi int, t *oir.Term) {
	e.l.b.StartBlock(fmt.Sprintf("p6.rl%d", bi))
	for _, x := range t.Xs {
		if fg := e.fgroup[x]; fg != nil && fg.inl != nil {
			e.l.dropRef(fg.inl, fg.value) // a by-value result: its block's reference (nothing for k = 0)
			continue
		}
		if e.ll[x] == "ptr" && e.countedTI(e.ti[x]) && e.frame[x] == nil && !e.borrowed[x] {
			e.drop(e.load(x), e.ti[x])
		}
	}
	e.p6ExitUsed = true
	e.emit("br label %%p6.exit")
}

// p6RangeSite is the site of b's instruction ii: a scalar copy's range
// check (narrow) raises on the edge of the `range` check the builder put
// right before it. With a drop between them the copy keeps its own site
// (no edge: a raise there is refused).
func p6RangeSite(b *oir.Block, ii int, in *oir.Instr) *oir.Instr {
	if in.Op != oir.ICopy || len(in.Args) != 1 {
		return in
	}
	for j := ii - 1; j >= 0; j-- {
		p := b.Instrs[j]
		if p.Op == oir.IDrop {
			// a drop between the check and its copy would run before the
			// copy's raise, which the check's landing then drops again
			return in
		}
		if p.Op == oir.IOp && p.Class == oir.CCheck && p.What == "range" && len(p.Args) == 1 && p.Args[0].V == in.Args[0].V {
			return p
		}
		break
	}
	return in
}

// p6TryEnter is a `try` handler's entry (the builder's try-enter check):
// the panic's state is saved in a frame buffer for the handler's case
// dispatch and its re-raise (R-15-TRY-9); a panic no handler recovers (a
// logic-class one, R-15-TRY-1/-4, R-15-CAT-6) goes on, its word still
// set, on this check's edge; any other is taken: the word is cleared.
func (e *oirEmitter) p6TryEnter(in *oir.Instr) {
	if !in.Raise || len(in.Args) != 1 {
		e.refuse("try-enter")
	}
	l := e.l
	buf := e.p6StateBuf()
	l.emitRTCall("void @brava_rt_panic_save_state(ptr %s)", buf)
	c := e.reg()
	l.emitRTCallAssign(c, "i1 @brava_rt_panic_state_catchable(ptr %s)", buf)
	ok := l.b.FreshLabel("p6.take")
	e.emit("br i1 %s, label %%%s, label %%%s", c, ok, blockLabel(in.PB))
	l.b.StartBlock(ok)
	e.emit("store i64 0, ptr %s, "+pAl8+"", p6Word)
	e.p6Buf[in.Args[0].V] = buf
	e.p6Recovered[in.Args[0].V] = buf
}

// p6PanicMatch is a `when` of a handler's `case` over its payload: the
// saved panic's type against each type the arm names (lowerPanicCase's
// test); `when others` needs none (the handler took a recoverable panic
// only, p6TryEnter).
func (e *oirEmitter) p6PanicMatch(in *oir.Instr) {
	pin := e.p6Payload[in.Args[0].V]
	buf := e.p6Buf[pin.Args[0].V]
	w := e.whenOf(in.Src)
	if buf == "" || w == nil || len(in.Args) != 1 {
		e.refuse("p6-panic-case")
	}
	var names []string
	for _, v := range w.Pattern.Values {
		if n := panicPatternName(v); n != "" {
			names = append(names, n)
		}
	}
	if nt, ok := w.Pattern.TypeName.(*parse.NamedType); ok && len(nt.Name) > 0 {
		names = append(names, nt.Name[len(nt.Name)-1].Name)
	}
	if len(names) == 0 {
		e.refuse("p6-panic-case-pattern")
	}
	acc := ""
	for _, n := range names {
		name := e.l.bravaStringConst(n)
		r := e.reg()
		e.l.emitRTCallAssign(r, "i1 @brava_rt_panic_state_is(ptr %s, ptr %s)", buf, name)
		if acc != "" {
			o := e.reg()
			e.emit("%s = or i1 %s, %s", o, acc, r)
			r = o
		}
		acc = r
	}
	e.store(in.T[0], value{reg: acc, ty: "i1"})
}

// p6Reraise is a handler's re-raise of its panic unchanged (no arm of its
// case matched, R-15-TRY-9): the saved state back, the word set; the
// record then goes to the next handler out or the frame's exit.
func (e *oirEmitter) p6Reraise(in *oir.Instr) {
	buf := ""
	if len(in.Args) == 1 {
		buf = e.p6Buf[in.Args[0].V]
	}
	if buf == "" {
		e.refuse("p6-reraise")
	}
	e.l.emitRTCall("void @brava_rt_panic_restore_state(ptr %s)", buf)
	// (the word is set again by the frame's panic exit; a handler out
	// takes the restored state)
}

// p6Binders checks a handler's binders: under this stage the payload is
// read only by its handler's case dispatch, the info not at all (each
// binder is the record's, with no value of its own); any other read is a
// refusal.
func (e *oirEmitter) p6Binders() {
	for bi, b := range e.f.Blocks {
		if !e.reach[bi] {
			continue
		}
		for _, in := range b.Instrs {
			for ai, a := range in.Args {
				if !e.panicRec[a.V] || e.isRecordVar(a.V) {
					continue
				}
				switch {
				case in.Op == oir.IDrop:
				case in.Op == oir.IOp && in.Class == oir.CPrim && in.What == "case-match" && ai == 0 && e.p6Payload[a.V] != nil:
				default:
					e.refuse("p6-binder-use-%s", in.What)
				}
			}
		}
		switch b.Term.Tag {
		case oir.TCbr, oir.TSwitch:
			if e.panicRec[b.Term.X] && !e.isRecordVar(b.Term.X) {
				e.refuse("p6-binder-use-term")
			}
		case oir.TRet:
			for _, x := range b.Term.Xs {
				if e.panicRec[x] && !e.isRecordVar(x) {
					e.refuse("p6-binder-use-ret")
				}
			}
		}
	}
}

// isRecordVar: v is a panic record (of the panic kind), not a binder.
func (e *oirEmitter) isRecordVar(v int) bool {
	return e.f.Vars[v].Kind == e.f.PanicKind && e.p6Payload[v] == nil && !e.p6Info(v)
}

func (e *oirEmitter) p6Info(v int) bool {
	for _, b := range e.f.Blocks {
		for _, in := range b.Instrs {
			if in.Op == oir.IOp && in.Class == oir.CRecv && in.What == "info" && len(in.T) == 1 && in.T[0] == v {
				return true
			}
		}
	}
	return false
}

// p6WithEnter is a `with`'s unwind entry: the panic's state is kept
// aside (the handler and the releases run with no panic in flight; a
// release's own panic is recorded as suppressed, R-15-WITH-14) and the
// word cleared; the unwind ends with the re-raise of the kept state
// (R-15-WITH-15).
func (e *oirEmitter) p6WithEnter(in *oir.Instr) {
	if len(in.Args) != 1 {
		e.refuse("with-enter")
	}
	buf := e.p6StateBuf()
	e.l.emitRTCall("void @brava_rt_panic_save_state(ptr %s)", buf)
	e.emit("store i64 0, ptr %s, "+pAl8+"", p6Word)
	e.p6Buf[in.Args[0].V] = buf
}

// p6Suppress: a release during an unwind panicked; its panic is recorded
// in the kept panic's PanicInfo.suppressed and taken (R-15-WITH-14).
func (e *oirEmitter) p6Suppress(in *oir.Instr) {
	buf := ""
	if len(in.Args) == 2 {
		buf = e.p6Buf[in.Args[1].V]
	}
	if buf == "" {
		e.refuse("p6-suppress")
	}
	e.l.emitRTCall("void @brava_rt_panic_record_suppressed(ptr %s)", buf)
	e.emit("store i64 0, ptr %s, "+pAl8+"", p6Word)
}

// p6ReleaseVar releases the value of v (a `with` binding, or a Releasable
// dropped on a normal path): a Releasable class's release function, a
// task scope's release (R-13-SCOPE-3), a Releasable collection's elements
// (p6ReleaseColl), a taken `@T` when it holds a value (R-15-WITH-30); a
// `with` binding of a counted type that is not Releasable gives its
// reference back (its release is its drop, which raises nothing).
func (e *oirEmitter) p6ReleaseVar(v int) {
	e.p6Release(v, "")
}

// p6Release is p6ReleaseVar; with unwinding set (a panic in flight, its
// state kept in that buffer) a collection records each element's panic in
// it as suppressed (R-15-WITH-14).
func (e *oirEmitter) p6Release(v int, unwinding string) {
	ti := e.ti[v]
	if ti == nil || e.ll[v] != "ptr" {
		e.refuse("p6-release-%s", typeName(ti))
	}
	if !e.linear[v] {
		if e.countedTI(ti) {
			e.drop(e.load(v), ti)
			return
		}
		if os.Getenv("OIR_WHY") != "" {
			fmt.Fprintf(os.Stderr, "oir-why: %s p6-release var %d %q kind %+v\n", e.fd.Name.Name, v, e.f.Vars[v].Name, e.f.Vars[v].Kind)
		}
		e.refuse("p6-release-%s", typeName(ti))
	}
	x := e.load(v)
	switch ti.Kind {
	case check.TkClass:
		if e.l.taskScopeType(ti) {
			e.l.emitRTCall("void @brava_rt_scope_release(ptr %s)", x.reg)
			return
		}
		if entry, ok := e.l.findReleaseFuncTI(ti); ok {
			e.releaseObject(entry, x.reg)
			return
		}
		if init := e.p6WithInit(v); (init != nil && e.l.isTaskScopeInit(init)) || isTaskScopeTI(ti) {
			// a scope from Task.scope(), or one moved into a field (a
			// constructor's unwind releases the fields it has set)
			e.l.emitRTCall("void @brava_rt_scope_release(ptr %s)", x.reg)
			return
		}
		if init := e.p6WithInit(v); init != nil && e.l.isSinkRegisterInit(init) {
			// a registration's handle (§15.9.1): the registry's release
			e.l.emitRTCall("void @brava_rt_panic_release_handle(ptr %s)", x.reg)
			return
		}
	case check.TkSequence, check.TkCollection:
		if el := e.releasableElem(ti); el != nil {
			e.p6ReleaseColl(x.reg, ti, el, unwinding)
			return
		}
	case check.TkRef:
		if el := e.releasableElem(ti); el != nil {
			if entry, ok := e.l.findReleaseFuncTI(el); ok {
				present := e.reg()
				e.emit("%s = icmp ne ptr %s, null", present, x.reg)
				e.l.emitIf(present, func() {
					e.l.emitRTCall("void %s(ptr %s)", entry.mangled, x.reg)
					e.freeReleased(x.reg)
				})
				return
			}
		}
	}
	e.refuse("p6-release-fn-%s", check.DisplayName(e.l.cr, ti))
}

// isTaskScopeTI reports Task's TaskScope: the class reaches the lowerer
// without a symbol or a release function of its own (R-13-SCOPE-3), so a
// TaskScope value is known by its class name and its fieldless shape.
func isTaskScopeTI(ti *check.TypeInfo) bool {
	return ti != nil && ti.Kind == check.TkClass && ti.ClassName == "TaskScope" && ti.DeclaresNoField
}

// p6ReleaseColl releases a Releasable collection (R-15-WITH-10): each
// element of a List in element order, each value of a Map in ascending key
// order (its stored order, R-15-WITH-12), then its storage. Every element
// is released whatever the others do: a release that panics is kept
// aside, the next ones run, each later panic recorded in the first as
// suppressed (R-15-WITH-14), and once the storage is given back the first
// panic goes on, on the edge of the instruction the release belongs to
// (as a `with`'s exit, R-15-WITH-13). While a panic is unwinding
// (unwinding names its kept state) every element's panic is recorded in
// that panic instead.
func (e *oirEmitter) p6ReleaseColl(coll string, ti, el *check.TypeInfo, unwinding string) {
	l := e.l
	entry, ok := l.findReleaseFuncTI(el)
	if !ok {
		e.refuse("p6-release-fn-%s", typeName(el))
	}
	stride, first := 1, 0
	if ti.Kind == check.TkCollection {
		stride, first = 2, 1 // (key, value) pairs
	}
	site := e.p6Sites[len(e.p6Sites)-1]
	buf, flag := unwinding, ""
	if buf == "" {
		buf = e.p6StateBuf()
		flag = e.p6EntryAlloca("i1")
		e.emit("store i1 0, ptr %s", flag)
	}
	if first != 0 {
		l.emitCollSettleAny(coll) // a Map releases its values in ascending key order: its tail merged first
	}
	islot := e.p6EntryAlloca("i64")
	e.emit("store i64 0, ptr %s", islot)
	n := e.reg()
	e.l.b.EmitLoad(ir.Load{Dst: n, Ty: "i64", Addr: coll}) // the length (cells)
	dp := e.reg()
	e.emit("%s = getelementptr "+pInb+" i8, ptr %s, i64 16", dp, coll)
	data := e.reg()
	e.l.b.EmitLoad(ir.Load{Dst: data, Ty: "ptr", Addr: dp})
	head, body, panicked, next, end := l.b.FreshLabel("p6.rel.head"), l.b.FreshLabel("p6.rel.body"),
		l.b.FreshLabel("p6.rel.panic"), l.b.FreshLabel("p6.rel.next"), l.b.FreshLabel("p6.rel.end")
	e.emit("br label %%%s", head)
	l.b.StartBlock(head)
	i := e.reg()
	e.l.b.EmitLoad(ir.Load{Dst: i, Ty: "i64", Addr: islot})
	more := e.reg()
	e.emit("%s = icmp slt i64 %s, %s", more, i, n)
	e.emit("br i1 %s, label %%%s, label %%%s", more, body, end)
	l.b.StartBlock(body)
	at := i
	if first != 0 {
		at = e.reg()
		e.emit("%s = add i64 %s, %d", at, i, first)
	}
	cell := e.reg()
	e.emit("%s = getelementptr "+pInb+" i64, ptr %s, i64 %s", cell, data, at)
	x := e.reg()
	e.l.b.EmitLoad(ir.Load{Dst: x, Ty: "ptr", Addr: cell})
	e.p6Mark(p6Site{land: panicked})
	l.emitRTCall("void %s(ptr %s)", entry.mangled, x)
	e.p6Mark(p6Site{})
	e.emit("br label %%%s", next)
	// an element's release panicked (its word cleared by the test's stub)
	l.b.StartBlock(panicked)
	if flag == "" {
		l.emitRTCall("void @brava_rt_panic_record_suppressed(ptr %s)", buf)
		e.emit("br label %%%s", next)
	} else {
		f := e.reg()
		e.l.b.EmitLoad(ir.Load{Dst: f, Ty: "i1", Addr: flag})
		later, firstL := l.b.FreshLabel("p6.rel.sup"), l.b.FreshLabel("p6.rel.first")
		e.emit("br i1 %s, label %%%s, label %%%s", f, later, firstL)
		l.b.StartBlock(later)
		l.emitRTCall("void @brava_rt_panic_record_suppressed(ptr %s)", buf)
		e.emit("br label %%%s", next)
		l.b.StartBlock(firstL)
		l.emitRTCall("void @brava_rt_panic_save_state(ptr %s)", buf)
		e.emit("store i1 1, ptr %s", flag)
		e.emit("br label %%%s", next)
	}
	l.b.StartBlock(next)
	e.freeReleased(x) // (released, or ended by its release's panic)
	i1 := e.reg()
	e.emit("%s = add i64 %s, %d", i1, i, stride)
	e.emit("store i64 %s, ptr %s", i1, islot)
	e.emit("br label %%%s", head)
	l.b.StartBlock(end)
	l.emitRTCall("void @brava_rt_seq_free(ptr %s)", coll)
	e.p6Mark(site)
	if flag != "" {
		f := e.reg()
		e.l.b.EmitLoad(ir.Load{Dst: f, Ty: "i1", Addr: flag})
		raise, done := l.b.FreshLabel("p6.rel.raise"), l.b.FreshLabel("p6.rel.done")
		e.emit("br i1 %s, label %%%s, label %%%s", f, raise, done)
		l.b.StartBlock(raise)
		l.emitRTCall("void @brava_rt_panic_restore_state(ptr %s)", buf)
		to := e.p6Edge(site)
		if to == "" {
			e.refuse("p6-release-coll-unedged")
		}
		e.emit("br label %%%s", to)
		l.b.StartBlock(done)
	}
}

// releaseObject runs the release function rel of the Releasable object at
// x, then gives back its storage, also when the release panics (the value
// ended there: R-15-WITH-13); the panic then goes on, on the edge of the
// site the release belongs to.
func (e *oirEmitter) releaseObject(rel funcEntry, x string) {
	l := e.l
	if len(e.p6Sites) == 0 {
		l.emitRTCall("void %s(ptr %s)", rel.mangled, x)
		e.freeReleased(x)
		return
	}
	site := e.p6Sites[len(e.p6Sites)-1]
	to := e.p6Edge(site)
	if to == "" {
		l.emitRTCall("void %s(ptr %s)", rel.mangled, x) // (refused by p6Text: no edge)
		e.freeReleased(x)
		return
	}
	land, cont := l.b.FreshLabel("p6.relfree"), l.b.FreshLabel("p6.relok")
	e.p6Mark(p6Site{land: land})
	l.emitRTCall("void %s(ptr %s)", rel.mangled, x)
	e.p6Mark(site)
	e.freeReleased(x)
	e.emit("br label %%%s", cont)
	l.b.StartBlock(land)
	e.freeReleased(x)
	e.emit("br label %%%s", to)
	l.b.StartBlock(cont)
}

// freeReleased gives back the storage of the Releasable object at x once
// its release has run (#1135): a Releasable has one owner and is never
// retained, so the Store's release frees it with the references it holds.
func (e *oirEmitter) freeReleased(x string) {
	e.l.emitRTCall("void @brava_rt_store_release(ptr %s)", x)
}

// p6EntryAlloca is a frame slot of type ty allocated in the entry block (a
// release in a loop reuses it).
func (e *oirEmitter) p6EntryAlloca(ty string) string {
	r := e.reg()
	entry := e.fn.Blocks[0]
	entry.Lines = append([]string{fmt.Sprintf("  %s = alloca %s, align 8", r, ty)}, entry.Lines...)
	return r
}

// p6ReleaseUnwinding releases v in a landing, while a panic is in flight
// (its state is the task's, its word cleared): the panic's state is kept
// aside, and a panic of the release is recorded in it as suppressed and
// taken, as a `with`'s unwind does (R-15-WITH-14); then the kept panic
// goes on.
func (e *oirEmitter) p6ReleaseUnwinding(v int) {
	l := e.l
	buf := e.p6StateBuf()
	l.emitRTCall("void @brava_rt_panic_save_state(ptr %s)", buf)
	if ti := e.ti[v]; ti != nil && (ti.Kind == check.TkSequence || ti.Kind == check.TkCollection) && e.linear[v] {
		e.p6Release(v, buf) // each element's panic recorded in the kept one
		l.emitRTCall("void @brava_rt_panic_restore_state(ptr %s)", buf)
		return
	}
	sup, cont := l.b.FreshLabel("p6.sup"), l.b.FreshLabel("p6.released")
	site := e.p6Sites[len(e.p6Sites)-1]
	e.p6Mark(p6Site{land: sup})
	e.p6ReleaseVar(v)
	e.p6Mark(site)
	e.emit("br label %%%s", cont)
	l.b.StartBlock(sup)
	l.emitRTCall("void @brava_rt_panic_record_suppressed(ptr %s)", buf)
	e.emit("store i64 0, ptr %s, "+pAl8+"", p6Word)
	e.emit("br label %%%s", cont)
	l.b.StartBlock(cont)
	l.emitRTCall("void @brava_rt_panic_restore_state(ptr %s)", buf)
}

// p6WithInit is the initialiser of the `with` binding v names.
func (e *oirEmitter) p6WithInit(v int) parse.Expr {
	name := e.f.Vars[v].Name
	var init parse.Expr
	oir.Walk(e.fd, func(n parse.Node) bool {
		if ws, ok := n.(*parse.WithStmt); ok {
			for _, b := range ws.Bindings {
				if b.Name.Name == name && init == nil {
					init = b.Init
				}
				if b.Pack != nil {
					for _, n := range b.Pack.Names {
						if n.Name == name && init == nil {
							init = b.Init
						}
					}
				}
			}
		}
		return init == nil
	})
	return init
}

// p6InfoUsed: the handler's info binder v is read by more than its drop.
func (e *oirEmitter) p6InfoUsed(v int) bool {
	for _, b := range e.f.Blocks {
		for _, in := range b.Instrs {
			if in.Op == oir.IDrop {
				continue
			}
			for _, a := range in.Args {
				if a.V == v {
					return true
				}
			}
		}
		if (b.Term.Tag == oir.TCbr || b.Term.Tag == oir.TSwitch) && b.Term.X == v {
			return true
		}
		for _, x := range b.Term.Xs {
			if x == v && b.Term.Tag == oir.TRet {
				return true
			}
		}
	}
	return false
}

// p6InfoType is the type of a `try` handler's info binder: the checker's
// (PanicInfo, §15.2).
func (e *oirEmitter) p6InfoType(src parse.Node) *check.TypeInfo {
	st, ok := src.(*parse.TryStmt)
	if !ok || st.InfoVar.Name == "" {
		return nil
	}
	if sc := e.l.cr.Scopes[st]; sc != nil {
		if syms := sc.Symbols[st.InfoVar.Name]; len(syms) > 0 && syms[0].Type != nil {
			return syms[0].Type
		}
	}
	return nil
}

// p6CaseOnly: the payload binder v is read only as its handler's case
// subject (or dropped).
func (e *oirEmitter) p6CaseOnly(v int) bool {
	for _, b := range e.f.Blocks {
		for _, in := range b.Instrs {
			for ai, a := range in.Args {
				if a.V != v || in.Op == oir.IDrop {
					continue
				}
				if !(in.Op == oir.IOp && in.Class == oir.CPrim && in.What == "case-match" && ai == 0) {
					return false
				}
			}
		}
	}
	return true
}

// p6PayloadType is the type of a handler's payload binder: the type the
// checker gives each of its reads, when it is one (a binder read under
// arms that narrow it to different types is refused).
func (e *oirEmitter) p6PayloadType(src parse.Node) *check.TypeInfo {
	var name string
	var body []parse.Node
	switch st := src.(type) {
	case *parse.TryStmt:
		name = st.PanicVar.Name
		if st.Handler != nil {
			body = append(body, st.Handler)
		}
		if st.HandlerCase != nil {
			body = append(body, st.HandlerCase)
		}
	case *parse.WithStmt:
		name = st.PanicVar.Name
		if st.Handler != nil {
			body = append(body, st.Handler)
		}
	}
	var ti *check.TypeInfo
	ok := true
	for _, n := range body {
		oir.Walk(n, func(x parse.Node) bool {
			if id, isID := x.(*parse.IdentExpr); isID && id.Name.Name == name {
				t := e.l.cr.TypeOf[id]
				if os.Getenv("OIR_WHY") != "" {
					fmt.Fprintln(os.Stderr, "oir-why: payload read", name, typeName(t), check.DisplayName(e.l.cr, t))
				}
				if t == nil || (ti != nil && t != ti) {
					ok = false
				}
				if ti == nil {
					ti = t
				}
			}
			return ok
		})
	}
	if !ok {
		return nil
	}
	return ti
}

// p6FillSeq fills the fresh, empty sequence r with vals: room for every
// cell is made first, by the one call that may raise, while every value is
// still its slot's and r holds nothing (a raise there drops r by drop,
// p6Own); then the cells are written in place (each value moves into its
// cell), so a panic edge of the construction drops every value, nothing
// twice, and leaves no partial sequence.
func (e *oirEmitter) p6FillSeq(r string, vals []value, tag int, drop func()) {
	if len(vals) == 0 {
		return
	}
	e.p6Own(drop)
	e.l.emitRTCall("void @brava_rt_seq_reserve(ptr %s, i64 %d)", r, len(vals))
	e.p6OwnEnd()
	e.p6FillRoom(r, vals, tag)
}

// p6FillRoom writes vals into the cells of the fresh, empty sequence r,
// which has room for them already (seq_new_cap, or p6FillSeq's reserve):
// nothing here raises, each value moves into its cell.
func (e *oirEmitter) p6FillRoom(r string, vals []value, tag int) {
	if len(vals) == 0 {
		return
	}
	dp := e.reg()
	e.emit("%s = getelementptr "+pInb+" i8, ptr %s, i64 16", dp, r)
	data := e.reg()
	e.l.b.EmitLoad(ir.Load{Dst: data, Ty: "ptr", Addr: dp})
	// the cells have the width of the element type's tag (finding #1540)
	dyn := ""
	if tag != check.SlotTagWord {
		// (r's own tag: its descriptor may name another element type than
		// the literal's static one)
		e.l.ensureSlotHelpers()
		cp, cw := e.reg(), e.reg()
		e.emit("%s = getelementptr "+pInb+" i8, ptr %s, i64 8", cp, r)
		e.l.b.EmitLoad(ir.Load{Dst: cw, Ty: "i64", Addr: cp})
		dyn = e.reg()
		e.emit("%s = lshr i64 %s, %d", dyn, cw, check.SlotTagShift)
	}
	enc := make([]string, len(vals))
	for i, x := range vals {
		if x.ty != "ptr" {
			enc[i] = slotEncode(e.l.b, x)
		}
	}
	join := ""
	if dyn != "" {
		// the element type's width inline, any other tag through the helper
		same := e.reg()
		e.emit("%s = icmp eq i64 %s, %d", same, dyn, tag)
		fast, slow := e.l.b.FreshLabel("p6.fill_fast"), e.l.b.FreshLabel("p6.fill_dyn")
		join = e.l.b.FreshLabel("p6.fill_join")
		e.emit("br i1 %s, label %%%s, label %%%s, !prof %s", same, fast, slow, e.l.mdLikely())
		e.l.b.StartBlock(slow)
		for i := range vals {
			e.emit("call void @brava_slot_store(ptr %s, i64 %d, i64 %s, i64 %s)", data, i, dyn, enc[i])
		}
		e.emit("br label %%%s", join)
		e.l.b.StartBlock(fast)
	}
	for i, x := range vals {
		cell := slotAddr(e.emit, e.reg, data, fmt.Sprint(i), tag)
		if x.ty == "ptr" {
			e.emit("store ptr %s, ptr %s", x.reg, cell)
		} else {
			slotStore(e.emit, e.reg, cell, enc[i], tag)
		}
	}
	if join != "" {
		e.emit("br label %%%s", join)
		e.l.b.StartBlock(join)
	}
	e.emit("store i64 %d, ptr %s", len(vals), r) // the length
}

// p6Mark starts a site: the lines emitted from here belong to it.
func (e *oirEmitter) p6Mark(s p6Site) {
	e.p6Sites = append(e.p6Sites, s)
	e.emit("; p6.i %d", len(e.p6Sites)-1)
}

// p6Setup marks the panic records (they have no value of their own: the
// panic's state is the task's, in the runtime) and makes the panic edges'
// blocks reachable.
func (e *oirEmitter) p6Setup() {
	f := e.f
	e.p6Buf = map[int]string{}
	e.p6Recovered = map[int]string{}
	e.p6Payload = map[int]*oir.Instr{}
	for _, b := range f.Blocks {
		for _, in := range b.Instrs {
			if in.Raise {
				e.panicRec[in.PV] = true
			}
		}
		if b.Term.Tag == oir.TPanic {
			e.panicRec[b.Term.X] = true
		}
		for _, in := range b.Instrs {
			if in.Op == oir.IOp && in.Class == oir.CCheck && (in.What == "try-enter" || in.What == "with-enter") {
				e.p6HasTry = true
				if len(in.Args) == 1 {
					e.panicRec[in.Args[0].V] = true
				}
			}
		}
	}
	work := []int{}
	for bi := range f.Blocks {
		if e.reach[bi] {
			work = append(work, bi)
		}
	}
	for len(work) > 0 {
		bi := work[len(work)-1]
		work = work[:len(work)-1]
		b := f.Blocks[bi]
		next := append([]int{}, b.Succs()...)
		for _, in := range b.Instrs {
			if in.Raise {
				next = append(next, in.PB)
			}
		}
		for _, s := range next {
			if !e.reach[s] {
				e.reach[s] = true
				work = append(work, s)
			}
		}
	}
}

// p6Helpers gives every function of the module the OIR emitter did not
// write (the lowerer's generated helpers, and a runtime unit's functions
// on the old path) the same rewrite, with the function's own exit as
// the edge of every raise.
func (l *lowerer) p6Helpers() {
	for _, fn := range l.b.Mod.Funcs {
		if l.p6Frames[fn] {
			continue
		}
		for _, b := range fn.Blocks {
			for _, ln := range b.Lines {
				if strings.Contains(ln, "@brava_setjmp(") {
					// an old-path `try`, `with` or Releasable constructor: its
					// handler is reached by longjmp only, which the runtime no
					// longer has (the P6 cut-over)
					panic(fmt.Sprintf("oir: %s is outside the OIR and catches a panic by setjmp (a try, a with or a Releasable constructor); propagation by return (D-RC-14) needs it through the OIR", fn.Name))
				}
			}
		}
		used := false
		p6Text(fn, nil, func(p6Site) string { used = true; return "p6.exit" }, func(r string) {
			panic("oir: status ABI: " + fn.Name + ": " + r)
		}, nil, l.p6Quiet, nil, nil, l.mdCold())
		if used {
			fn.Blocks = append(fn.Blocks, &ir.BasicBlock{Label: "p6.exit", Lines: []string{
				fmt.Sprintf("  store i64 1, ptr %s, "+pAl8+"", p6Word), "  " + p6ZeroRet(fn.Sig.Ret)}})
		}
	}
}

// p6 reports whether this unit's frames propagate panics by return: every
// OIR unit since the P6 cut-over (D-RC-14). Without the OIR (Options.OIR
// off) only the Go unit tests of the old lowering run, which P11 deletes.
func (l *lowerer) p6() bool { return l.oirAuto != nil }

// p6SiteName names a site in a refusal: its instruction's class and
// operation, or its terminator.
func p6SiteName(s p6Site) string {
	switch {
	case s.in != nil:
		return fmt.Sprintf("-%d:%s:%s", s.in.Op, s.in.Class, s.in.What)
	case s.term != nil:
		return fmt.Sprintf("-term%d", s.term.Tag)
	}
	return "-none"
}

// p6StateBuf is a frame buffer for a panic's saved state, allocated in the
// entry block: a handler or an unwind inside a loop reuses its one buffer
// (an alloca where it runs would grow the stack at every iteration).
func (e *oirEmitter) p6StateBuf() string {
	buf := e.reg()
	entry := e.fn.Blocks[0]
	entry.Lines = append([]string{fmt.Sprintf("  %s = alloca [%d x i8], align 8", buf, panicStateSize)}, entry.Lines...)
	return buf
}
