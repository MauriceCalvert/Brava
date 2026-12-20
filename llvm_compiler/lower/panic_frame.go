package lower

import (
	"os"
	"sort"
	"strings"

	"bravac/parse"
)

// The call chain of a raise (R-15-INFO-1, R-15-SINK-20) is the stack walk's:
// the return addresses above the raise, each named by the function table
// (frame_table.go). A function that holds a `panic` statement (a raiser) is
// named in every chain that passes through it, as its own frame did when
// every raiser was kept out of line. Raisers are inlined like any other
// function now (finding #2330), and the chain stays the same:
//
//   - Each raise site of a raiser records the raiser (raiseSiteFunction): an
//     explicit `panic` with its site (emitPanicSite), an implicit one (a
//     check's raise, a catalogue raise) with brava_rt_panic_head
//     (emitRaiseHead). The runtime puts the raiser's name in front of the
//     first named frame when that frame is another function's, the caller
//     it was folded into (brava_rt_panic_symbolize); out of line, the first
//     named frame is its own and the walk is unchanged.
//   - A raise can also pass through a raiser: raised by a callee while the
//     raiser is on the stack. There the raiser is a middle frame, which no
//     site record can restore, so a raiser that calls anything that may
//     raise stays out of line (keepRaiserFrames, once p6Infer knows which
//     callees may raise). A raiser that only raises from its own sites is
//     inlined.
//
// A function that holds no `panic` statement records nothing: its chain is
// the walk's, as before. The one raise left out is the prologue's
// StackExhausted: an inlined body has no prologue of its own, and the
// caller's check raises it a call earlier (R-15-CAT-8).

// raiseSiteFunction is the symbol a raise site of fd, emitted as sym,
// records as the head of the call chain: sym when fd's own body holds a
// `panic` statement and the function table names sym, else "". The table
// names every function of a program unit but an internal one
// (noteFrameEntry), and none of the runtime's.
func (l *lowerer) raiseSiteFunction(fd *parse.FunctionDecl, sym string) string {
	if l.runtime || sym == "" || strings.HasPrefix(l.curSig, "internal") || !raisesExplicitly(fd) {
		return ""
	}
	return sym
}

// emitRaiseHead records the raiser as the head of the chain before the raise
// call (its text, without the call keyword), when the function being emitted
// is a raiser and the raise's site did not already record it (emitPanicSite).
// A resumed panic keeps the chain it has: nothing is recorded for it.
func (l *lowerer) emitRaiseHead(call string) {
	noted := l.siteNoted
	l.siteNoted = false
	if l.siteFn == "" || noted || strings.Contains(call, "@brava_rt_panic_resume(") {
		return
	}
	l.ensureExtern("@brava_rt_panic_head")
	l.emitRTCall("void @brava_rt_panic_head(ptr %s)", l.siteFn)
}

// keepRaiserFrames marks noinline the raisers a raise can pass through
// (see above): a call of a callee that may raise (mayRaise, p6Infer's), a
// call whose status the emitter handles itself (a part function, a
// formatter or a sink), a resumed panic, or a store of the panic word.
// A raiser whose body moved behind a frame guard (`.frame`, already
// noinline) is judged by that body and its guard marked.
func (l *lowerer) keepRaiserFrames(defs map[string]*p6Def, mayRaise func(string) bool) {
	syms := make([]string, 0, len(l.raiserSyms))
	for s := range l.raiserSyms {
		syms = append(syms, s)
	}
	sort.Strings(syms)
	for _, sym := range syms {
		d := defs[sym]
		if d == nil || d.fn == nil {
			continue
		}
		body := d
		if g := defs[sym+".frame"]; g != nil && g.fn != nil {
			body = g
		}
		why := ""
		for _, b := range body.fn.Blocks {
			if b.Label == ".stk.ovf" || why != "" {
				continue // (the prologue's StackExhausted)
			}
			for _, ln := range b.Lines {
				t := strings.TrimSpace(ln)
				if strings.HasPrefix(t, "store ") && strings.Contains(t, "ptr "+p6Word) &&
					!strings.HasPrefix(t, "store i64 0,") && b.Label != "p6.exit" {
					why = "sets the panic word"
					break
				}
				c := p6Callee(t)
				switch {
				case c == "":
				case strings.HasSuffix(t, p6RaiseMark):
					if c == "@brava_rt_panic_resume" {
						why = "resumes a panic"
					}
				case strings.HasSuffix(t, p6PartMark), strings.HasSuffix(t, p6StatusMark):
					why = "calls " + c + " (status handled by the caller)"
				case mayRaise(c):
					why = "calls " + c
				}
				if why != "" {
					break
				}
			}
		}
		if why != "" {
			d.fn.Sig.AddAttr("noinline") // a frame of its own in the chains through it
		}
		if os.Getenv("BRAVA_RAISER_DUMP") != "" {
			if why == "" {
				why = "inlinable"
			}
			os.Stderr.WriteString("raiser " + sym + ": " + why + "\n")
		}
	}
}

// raisesExplicitly reports whether fd's own body holds a `panic`
// statement (a nested function's body is its own).
func raisesExplicitly(fd *parse.FunctionDecl) bool {
	if fd == nil || fd.Body == nil {
		return false
	}
	nested := map[*parse.PanicStmt]bool{}
	var all []*parse.PanicStmt
	parse.Walk(fd.Body, func(n parse.Node) {
		switch x := n.(type) {
		case *parse.PanicStmt:
			all = append(all, x)
		case *parse.NestedFuncStmt:
			if x.Decl != nil && x.Decl.Body != nil {
				parse.Walk(x.Decl.Body, func(m parse.Node) {
					if ps, ok := m.(*parse.PanicStmt); ok {
						nested[ps] = true
					}
				})
			}
		}
	})
	for _, ps := range all {
		if !nested[ps] {
			return true
		}
	}
	return false
}
