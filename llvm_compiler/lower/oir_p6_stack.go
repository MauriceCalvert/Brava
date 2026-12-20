package lower

import (
	"fmt"
	"strconv"
	"strings"

	"bravac/lower/ir"
)

// p6Defs reads every function the module defines as p6Infer judges it:
// its raise sources and its callees.
func (l *lowerer) p6Defs() (map[string]*p6Def, []*p6Def) {
	defs := map[string]*p6Def{}
	var order []*p6Def
	add := func(d *p6Def) {
		if _, dup := defs[d.sym]; dup {
			panic(fmt.Sprintf("oir: status ABI: %s is defined twice", d.sym))
		}
		defs[d.sym] = d
		order = append(order, d)
	}
	for _, fn := range l.b.Mod.Funcs {
		d := &p6Def{sym: p6Sym(fn), fn: fn}
		for _, b := range fn.Blocks {
			d.scan(b.Label, b.Lines)
		}
		add(d)
	}
	// definitions the lowerer adds as text (the Store's count helpers)
	for _, g := range l.b.Mod.Globals {
		var d *p6Def
		var body []string
		for _, ln := range strings.Split(g, "\n") {
			if d == nil {
				if m := p6DefineRe.FindStringSubmatch(strings.TrimSpace(ln)); m != nil {
					d, body = &p6Def{sym: m[1]}, nil
				}
				continue
			}
			if strings.TrimSpace(ln) == "}" {
				d.scan("", body)
				add(d)
				d = nil
				continue
			}
			body = append(body, ln)
		}
	}
	return defs, order
}

// p6Sym is the symbol a function defines.
func p6Sym(fn *ir.Function) string {
	if fn.Sig.Name == "" {
		panic(fmt.Sprintf("oir: status ABI: no symbol in the signature of %s", fn.Name))
	}
	return fn.Sig.Name
}

// p6RaiseFixedPoint marks the functions that raise: the least fixed point
// over the module's calls from the raise sources (a cycle with no source
// raises nothing). A function's src names its first source.
func p6RaiseFixedPoint(order []*p6Def, raises map[string]bool, mayRaise func(string) bool) {
	for changed := true; changed; {
		changed = false
		for _, d := range order {
			if raises[d.sym] {
				continue
			}
			if d.src == "" {
				for _, c := range d.calls {
					if mayRaise(c) {
						d.src = "calls " + c
						break
					}
				}
			}
			if d.src != "" {
				raises[d.sym] = true
				changed = true
			}
		}
	}
}

// The stack check a call needs no longer (R-15-CAT-8, finding #1165).
//
// Every Brava function body checks the stack in its prologue
// (stack_check.go), and that check's StackExhausted is a raise: so every
// Brava function may raise, and under propagation by return every call of
// one is followed by a test of the panic word, even of a body that can
// raise nothing else. R-15-CAT-8 asks for the probe in the prologue of a
// function "whose frame could cross the stack limit". A callee's frame
// cannot cross it when the caller's own check has already made room for
// it: the caller's check then holds for the callee as the callee's own
// check would, and the callee's check can never fire.
//
// p6StackTwins makes that room for every leaf (finding #2335). A function
// f with the plain prologue check that calls no function checking its
// stack itself (only the runtime, foreign code, the lowerer's helpers and
// other such leaves) and whose stack use is bounded gets a twin: the same
// body, internal, without the prologue check. Every direct call of f in a
// function that checks its stack (or in another twin) calls the twin
// instead, and the caller's check reserves, beyond its own reserve, the
// twin's whole need: its frame (the allocas' bound, as emitStackChecks
// reads it, rounded to the page), a spill allowance of 32 bytes per
// instruction of its body (registers saved, values spilled, call areas;
// rounded to the page), and the largest need of the twins it calls
// itself. Below the twin's frame the stack then holds at least the reserve
// every checked frame is guaranteed: the twin's position is the one its
// own check would have accepted. No check is removed that could fail; the
// caller's check is stricter by the twin's need, so StackExhausted may be
// raised a call earlier, at the caller, where R-15-CAT-8 places it ("in
// the caller before the callee's frame is entered").
//
// The estimate is the lowering's; the whole-program optimisation may grow
// the twin's real frame (a runtime function inlined into it). The link
// holds the real frame to the estimate (FrameLimitPrefix, checkFrames):
// an assumption that fails is a build error, never a frame below what a
// check proved.
//
// A twin is reached only by direct calls from checked code: calls through
// a function value (a closure's thunk names f), from another unit, or from
// code with no stack check of its own (the lowerer's helpers, the runtime
// through a descriptor) keep the checked f. So between two checks there is
// at most one chain of twins, whose need the first check reserved, and
// every cycle of calls passes through a check. A cycle of candidates gets
// no twins (its need is unbounded), nor does a function whose need exceeds
// stackSelfFrame.
//
// A twin whose body raises nothing (its own check aside) is f's no-raise
// form `f.nr`: p6Infer drops the test after its calls (finding #1165). One
// that may raise is `f.leaf`, with the status ABI, listed in the function
// table under f's name (twinFrameEntry), so a call chain through it names
// f as it did.
func (l *lowerer) p6StackTwins(defs map[string]*p6Def, order []*p6Def, ext map[string]bool) bool {
	if len(l.stackFrame) == 0 {
		return false
	}
	// the module's raise status as it stands
	raises := map[string]bool{}
	mayRaise := func(c string) bool {
		if d := defs[c]; d != nil {
			return raises[c]
		}
		return !ext[c] && l.p6ExternKind(c) == p6KStatus
	}
	pre := make([]*p6Def, len(order))
	for i, d := range order {
		c := *d
		pre[i] = &c
	}
	p6RaiseFixedPoint(pre, raises, mayRaise)

	// the candidates: a function with the plain prologue check
	type cand struct {
		fn     *ir.Function
		calls  []string
		src    string // its body's own raise source, the check's apart ("" for none)
		own    int64  // frame + spill allowance
		need   int64  // own + the largest need of the twins it calls (-1: not yet known)
		raises bool   // its twin may raise (twinRaises)
	}
	cands := map[string]*cand{}
	for fn, frame := range l.stackFrame {
		if !p6PlainCheck(fn) {
			continue
		}
		d := &p6Def{sym: p6Sym(fn)}
		n := 0
		for _, b := range fn.Blocks {
			if b.Label == ".stk.ovf" || b.Label == ".stk.entry" {
				continue
			}
			d.scan(b.Label, b.Lines)
			n += len(b.Lines)
		}
		spill := (int64(n)*32 + 4095) / 4096 * 4096
		cands[d.sym] = &cand{fn: fn, calls: d.calls, src: d.src, own: frame + spill, need: -1}
	}
	// checks reports a callee that checks its stack itself: a Brava function
	// of the module with a prologue check (a guard's included), a Brava
	// function of another unit, or an unknown one (a call through a value).
	// A candidate calls none (finding #2335: a leaf), so its need is its
	// own frame and its twins' alone. (The runtime's functions, foreign
	// ones and the lowerer's helpers check nothing: they run in the
	// reserve, below the twin as below any checked frame.)
	checks := func(c string) bool {
		if strings.HasPrefix(c, "%") {
			return true
		}
		if d := defs[c]; d != nil {
			return d.fn != nil && p6CheckLine(d.fn) >= 0
		}
		return l.p6ExternKind(c) == p6KStatus && !strings.HasPrefix(c, "@brava_rt_")
	}
	// the greatest set of leaves (every callee a candidate or a function
	// that checks nothing) with a bounded need (no cycle, at most
	// stackSelfFrame)
	for changed := true; changed; {
		changed = false
		for sym, c := range cands {
			for _, callee := range c.calls {
				if _, in := cands[callee]; in {
					continue
				}
				if checks(callee) {
					delete(cands, sym)
					changed = true
					break
				}
			}
		}
		if changed {
			continue
		}
		for _, c := range cands {
			c.need = -1
		}
		// needs, callees first; what is left unresolved lies on a cycle
		// (or reaches one)
		for progress := true; progress; {
			progress = false
			for _, c := range cands {
				if c.need >= 0 {
					continue
				}
				most, ok := int64(0), true
				for _, callee := range c.calls {
					if t, in := cands[callee]; in {
						if t.need < 0 {
							ok = false
							break
						}
						if t.need > most {
							most = t.need
						}
					}
				}
				if ok {
					c.need = c.own + most
					progress = true
				}
			}
		}
		for sym, c := range cands {
			if c.need < 0 || c.need > stackSelfFrame {
				delete(cands, sym)
				changed = true
			}
		}
	}
	// which twins may raise, as p6Infer will judge them once they exist: a
	// raise source of the body's own, a callee outside the set that may
	// raise, or a twin callee that does (the least fixed point; the set is
	// acyclic). A twin that raises nothing is the function's no-raise form
	// `.nr`, whose callers test nothing; one that may raise keeps the
	// status ABI under `.leaf`.
	for changed := true; changed; {
		changed = false
		for _, c := range cands {
			if c.raises {
				continue
			}
			r := c.src != ""
			for _, callee := range c.calls {
				if t, in := cands[callee]; in {
					r = r || t.raises
				} else {
					r = r || mayRaise(callee)
				}
			}
			if r {
				c.raises, changed = true, true
			}
		}
	}
	if len(cands) == 0 {
		return false
	}
	// the direct calls of a candidate, in a function that checks its stack
	// or in a candidate (whose twin then calls the twin)
	used := map[string]bool{}
	for _, fn := range l.b.Mod.Funcs {
		if p6CheckLine(fn) < 0 {
			continue
		}
		extra := int64(0)
		for _, b := range fn.Blocks {
			for i, ln := range b.Lines {
				callee := p6Callee(ln)
				t, in := cands[callee]
				if !in {
					continue
				}
				k := strings.Index(ln, callee+"(")
				if k < 0 {
					continue
				}
				b.Lines[i] = ln[:k] + p6TwinSym(callee, t.raises) + ln[k+len(callee):]
				used[callee] = true
				if t.need > extra {
					extra = t.need
				}
			}
		}
		if extra > 0 {
			// (a candidate's own checked body keeps its check for the
			// callers that still reach it; its twin has none, and its need
			// already counts the twins it calls)
			p6RaiseReserve(fn, extra)
		}
	}
	// the twins, copied from the bodies just rewritten (a twin calls the
	// twins of its own callees; a candidate's checked body calls them as
	// well, so a twin reached only from another twin is marked used too)
	var twins []*ir.Function
	for _, fn := range l.b.Mod.Funcs { // (in the module's order: the output is deterministic)
		sym := p6Sym(fn)
		if c, in := cands[sym]; in && used[sym] && c.fn == fn {
			tw := l.p6Twin(fn, sym, c.raises)
			twins = append(twins, tw)
			// the link holds the twin's real frame to the room its
			// callers reserved for it (FrameLimitPrefix)
			l.frameBounds = append(l.frameBounds, frameBound{fn: tw, limit: c.own})
			if c.raises && l.twinFrameEntry(sym, tw) {
				p6RetargetRaiseHead(tw, sym)
			}
		}
	}
	l.b.Mod.Funcs = append(l.b.Mod.Funcs, twins...)
	return len(twins) > 0
}

// twinFrameEntry lists a twin that may raise in the function table under
// the entry of the function it copies, so a panic's call chain
// (R-15-INFO-1) names its frame as it named the checked body's, and
// reports whether it did. A twin that may raise can be on the stack at a
// raise: its own (an explicit `panic`, a check) or a callee's passing
// through it (another twin's, a runtime function's), a middle frame no raise
// site can name. Kept out of line (noinline, or by the optimiser's choice),
// its frame is then named; inlined, it is its caller's frame, as the checked
// body's would be. The entry keeps the twin's body in the image even where
// every call was inlined (a little code, the price of an exact chain). A
// twin that raises nothing is never on the stack at a raise and is not
// listed. A function the table does not list (an internal one on Windows)
// lists no twin; on Linux, where every function has an entry so that an
// address finds its own function, the twin copies the unnamed entry.
func (l *lowerer) twinFrameEntry(sym string, tw *ir.Function) bool {
	label, found := "", false
	for _, e := range l.ftEntries {
		if e.sym == sym {
			label, found = e.label, true
			break
		}
	}
	if !found {
		return false
	}
	name := "null"
	if label != "" {
		str, _ := l.internString(label)
		if l.staticStrs == nil {
			l.staticStrs = make(map[int]bool)
		}
		l.staticStrs[l.stringIdx[label]] = true
		name = staticStringRef(str[len("@.str."):])
	}
	g := fmt.Sprintf("@brava_ft.t%d", len(l.ftEntries))
	l.b.Mod.AddGlobal(fmt.Sprintf("%s = internal constant { ptr, ptr } { ptr %s, ptr %s }, section %q, align 8",
		g, tw.Sig.Name, name, l.frameTableSection()))
	l.usedGlobals = append(l.usedGlobals, "ptr "+g)
	l.ftEntries = append(l.ftEntries, ftEntry{sym: tw.Sig.Name, label: label})
	return true
}

// p6RetargetRaiseHead makes a listed twin's raise sites name the twin, not
// the function it copies, where a call into the runtime's panic machinery
// passes the function's own start as the raiser (the head of the call
// chain, finding #2330: the runtime puts the head in front of the first
// named frame when that frame's start is not the head's). The twin's frame
// is listed under the function's name (twinFrameEntry), so a head naming
// the twin is matched by its own frame and the name appears once; one
// naming the copied function would appear twice. Only the panic calls'
// operands change: any other use of the symbol (a function value) keeps the
// checked function. (Where no raise site passes a head, nothing changes.)
func p6RetargetRaiseHead(tw *ir.Function, sym string) {
	for _, b := range tw.Blocks {
		for i, ln := range b.Lines {
			if !strings.Contains(ln, "@brava_rt_panic_") {
				continue
			}
			for _, end := range []string{")", ","} {
				ln = strings.ReplaceAll(ln, "ptr "+sym+end, "ptr "+tw.Sig.Name+end)
			}
			b.Lines[i] = ln
		}
	}
}

// p6PlainCheck: the function opens with emitStackChecks' block and check
// (no guard) and ends with its overflow block.
func p6PlainCheck(fn *ir.Function) bool {
	n := len(fn.Blocks)
	return n >= 3 && fn.Blocks[0].Label == ".stk.entry" && fn.Blocks[n-1].Label == ".stk.ovf" && p6CheckLine(fn) >= 0
}

// p6CheckLine is the index of the check's reserve line in the function's
// first block, or -1.
func p6CheckLine(fn *ir.Function) int {
	if len(fn.Blocks) == 0 || fn.Blocks[0].Label != ".stk.entry" {
		return -1
	}
	for i, ln := range fn.Blocks[0].Lines {
		if strings.HasPrefix(strings.TrimSpace(ln), "%.stk.lim = add i64 %.stk.base, ") {
			return i
		}
	}
	return -1
}

// p6RaiseReserve adds extra bytes to the function's check reserve.
func p6RaiseReserve(fn *ir.Function, extra int64) {
	i := p6CheckLine(fn)
	t := strings.TrimSpace(fn.Blocks[0].Lines[i])
	n, err := strconv.ParseInt(strings.TrimPrefix(t, "%.stk.lim = add i64 %.stk.base, "), 10, 64)
	if err != nil {
		panic("lower: stack twins: unreadable reserve in " + fn.Name + ": " + t)
	}
	fn.Blocks[0].Lines[i] = "  %.stk.lim = add i64 %.stk.base, " + strconv.FormatInt(n+extra, 10)
}

// p6TwinSym is the twin's symbol: the function's no-raise form, `.nr`,
// when the twin raises nothing (docs/spec/design/p6_status_abi.md section
// 7: it keeps the plain signature), else `.leaf`, a body with the status
// ABI and no check of its own (finding #2335).
func p6TwinSym(sym string, raises bool) string {
	if raises {
		return p6SymSuffix(sym, ".leaf")
	}
	return p6SymSuffix(sym, ".nr")
}

// p6SymSuffix is sym with suffix appended to its name (inside the quotes
// of a quoted name).
func p6SymSuffix(sym, suffix string) string {
	if strings.HasPrefix(sym, `@"`) {
		return sym[:len(sym)-1] + suffix + `"`
	}
	return sym + suffix
}

// p6Twin copies a function without its prologue check: internal, its
// allocas kept in the first block, which branches to the body.
func (l *lowerer) p6Twin(fn *ir.Function, sym string, raises bool) *ir.Function {
	if fn.Sig.Name != sym {
		panic("lower: stack twins: no symbol " + sym + " in " + fn.Sig.String())
	}
	sig := fn.Sig.Clone()
	sig.Linkage = []string{"internal"}
	sig.Name = p6TwinSym(sym, raises)
	suffix := ".nr"
	if raises {
		suffix = ".leaf"
	}
	tw := &ir.Function{Name: fn.Name + suffix, Sig: sig}
	for _, b := range fn.Blocks {
		switch b.Label {
		case ".stk.ovf":
			continue
		case ".stk.entry":
			var keep []string
			for _, ln := range b.Lines {
				t := strings.TrimSpace(ln)
				if strings.HasPrefix(t, "%.stk.") || strings.HasPrefix(t, "br ") {
					continue
				}
				keep = append(keep, ln)
			}
			keep = append(keep, "  br label %entry")
			tw.Blocks = append(tw.Blocks, &ir.BasicBlock{Label: b.Label, Lines: keep})
		default:
			tw.Blocks = append(tw.Blocks, &ir.BasicBlock{Label: b.Label, Lines: append([]string(nil), b.Lines...), Locations: append([]string(nil), b.Locations...)})
		}
	}
	if l.debug != nil {
		l.debug.cloneFunction(fn, tw)
	}
	return tw
}
