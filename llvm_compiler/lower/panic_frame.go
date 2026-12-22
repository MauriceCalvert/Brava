package lower

import (
	"strings"

	"bravac/parse"
)

// The call chain of a raise (R-15-INFO-1, R-15-SINK-20) is the stack walk's:
// the return addresses above the raise, each named by the function table
// (frame_table.go). The spec fixes what it promises (§15, R-15-SINK-20):
// a call the optimizer folded into its caller is not a frame of its own,
// and the function that raised is always named. A function that holds a
// `panic` statement (a raiser) is therefore inlined like any other
// (finding #2330), and the chain still names it when it raises:
//
//   - Each raise site of a raiser records the raiser (raiseSiteFunction): an
//     explicit `panic` with its site (emitPanicSite), an implicit one (a
//     check's raise, a catalogue raise) with brava_rt_panic_head
//     (emitRaiseHead). The runtime puts the raiser's name in front of the
//     first named frame when that frame is another function's, the caller
//     it was folded into (brava_rt_panic_symbolize); out of line, the first
//     named frame is its own and the walk is unchanged.
//   - A raise that only passes through a raiser (raised by a callee while
//     the raiser is on the stack) names the callee that raised; the raiser
//     it passed through is a frame when it was not folded, and absent like
//     any other folded call when it was (operator ruling, 2026-12-22: only
//     the raiser is guaranteed). A resumed panic and a panic-word store
//     (brava.raise, a task's boxed result) carry a panic raised and
//     recorded elsewhere, so they too keep nothing out of line.
//
// A function that holds no `panic` statement records nothing: its chain is
// the walk's. The one raise left out is the prologue's StackExhausted: an
// inlined body has no prologue of its own, and the caller's check raises
// it a call earlier (R-15-CAT-8).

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
