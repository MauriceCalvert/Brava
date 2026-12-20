package lower

import (
	"fmt"
	"regexp"
	"sort"
	"strings"

	"bravac/lower/ir"
	"bravac/oir"
	"bravac/parse"
)

// Callees that raise nothing (finding #1072). p6Text follows every call
// that may raise with a test of the panic word; a call of a function whose
// body can raise nothing needs none. p6Infer decides it per module, once
// every function of the module is emitted and rewritten (the stack checks
// included, whose StackExhausted is a raise of every Brava function body
// outside the runtime), and removes the tests that follow calls of such
// functions.
//
// A function raises when its code contains a raise source: a call of a
// raise entry, a store that sets the panic word (other than its own
// panic exit, which only a source reaches: a test's landing, a raise, a
// handler entered from a landing), or a call of a callee that may raise.
// A callee the module defines may raise when it raises (the least fixed
// point over the module's calls: a cycle with no source raises nothing);
// any other callee may raise unless it is known not to: on p6NoRaise's
// list (the runtime's hand-written entries and the platform's functions,
// each family justified there) or stated `no_raise` by the interface of
// the unit that defines it. An indirect call, an unknown callee, or a
// call the emitter left untested because its operands are in range (the
// pack read) of a callee that may raise, counts as a source: unknown
// means it may raise.
//
// p6NoRaise's claims about functions with a Brava body are checked here:
// when the module defines a function the list names (the runtime's Store
// operations, the lowerer's walks), its body must raise nothing, else
// the compile fails. Since R11a the whole runtime is Brava: every claim
// about a runtime function is checked against its body.

var p6DefineRe = regexp.MustCompile(`^define\b[^@]*(@(?:"[^"]+"|[-\w.$]+))\(`)

// p6Def is one function the module defines, as p6Infer reads it.
type p6Def struct {
	sym   string
	fn    *ir.Function // nil: a definition the lowerer wrote as text
	src   string       // the first raise source found ("" while none)
	calls []string     // the callees of its calls (the emitter's raises apart)
}

// p6Scan reads the raise sources and callees of one function's lines.
func (d *p6Def) scan(label string, lines []string) {
	for _, ln := range lines {
		t := strings.TrimSpace(ln)
		if c := p6Callee(t); c != "" {
			switch {
			case strings.HasSuffix(t, p6PartMark), strings.HasSuffix(t, p6StatusMark):
			case strings.HasSuffix(t, p6RaiseMark):
				if d.src == "" {
					d.src = "raise " + c + " [" + t + "] in block " + label
				}
			default:
				d.calls = append(d.calls, c)
			}
			continue
		}
		if strings.HasPrefix(t, "store ") && strings.Contains(t, "ptr "+p6Word) &&
			!strings.HasPrefix(t, "store i64 0,") && label != "p6.exit" && d.src == "" {
			d.src = "sets the panic word"
		}
	}
}

// p6Infer decides which functions of the module raise nothing, removes the
// tests that follow their calls, checks p6NoRaise's claims, and records
// the fact for the unit's interface.
func (l *lowerer) p6Infer(pkg *parse.Package) {
	ext := l.p6ExternNoRaise()
	defs, order := l.p6Defs()
	// the calls whose callee needs no check of its own get its twin
	// (p6StackTwins); the module is then read again
	if l.p6StackTwins(defs, order, ext) {
		defs, order = l.p6Defs()
	}
	raises := map[string]bool{}
	mayRaise := func(c string) bool {
		if d := defs[c]; d != nil {
			return raises[c]
		}
		// another unit's function: its interface's fact; a runtime
		// function: the compiler's table; foreign code raises no Brava
		// panic (p6ExternKind)
		return !ext[c] && l.p6ExternKind(c) == p6KStatus
	}
	p6RaiseFixedPoint(order, raises, mayRaise)
	l.p6Raises = raises                // (the status pass's signatures, oir_p6_status.go)
	l.keepRaiserFrames(defs, mayRaise) // (panic_frame.go)
	l.p6Why = map[string]string{}
	for _, d := range order {
		if raises[d.sym] {
			l.p6Why[d.sym] = d.src
		}
	}
	// what the emitter took to raise nothing where it called it: a helper
	// it defines (p6Quiet), a part function (p6PartMark's indirect
	// call), and, in the runtime unit, a function of the runtime's own
	// where no edge is (p6ClaimMark)
	claimed := map[string]string{}
	for sym := range l.p6QuietUsed {
		claimed[sym] = "called without a test (a helper of the module)"
	}
	for sym := range l.heldWalkSyms {
		claimed[sym] = "a held walk (a part function)"
	}
	for sym := range l.partFns {
		claimed[sym] = "a part function"
	}
	for _, d := range order {
		if d.fn == nil {
			continue
		}
		for _, b := range d.fn.Blocks {
			for _, ln := range b.Lines {
				if strings.HasSuffix(strings.TrimSpace(ln), p6ClaimMark) {
					claimed[p6Callee(strings.TrimSpace(ln))] = "called by " + d.sym + " where no panic edge is"
				}
			}
		}
	}
	var bad []string
	for sym, why := range claimed {
		if mayRaise(sym) {
			chain := sym
			if _, own := defs[sym]; own {
				chain = l.p6WhyChain(defs, sym)
			}
			bad = append(bad, why+": "+chain)
		}
	}
	if len(bad) > 0 {
		sort.Strings(bad)
		panic("oir: status ABI: functions taken as raising nothing may raise: " + strings.Join(bad, ", "))
	}
	// the tests after calls of callees that raise nothing
	for _, fn := range l.b.Mod.Funcs {
		for _, b := range fn.Blocks {
			n := len(b.Lines)
			if n < 4 || !strings.HasPrefix(strings.TrimSpace(b.Lines[n-1]), "br i1 %p6z.") ||
				!strings.HasPrefix(strings.TrimSpace(b.Lines[n-3]), "%p6w.") {
				continue
			}
			c := p6Callee(strings.TrimSpace(b.Lines[n-4]))
			if c == "" || mayRaise(c) {
				continue
			}
			br := strings.TrimSpace(b.Lines[n-1])
			cont := br[strings.LastIndex(br, "label %")+len("label %"):]
			if k := strings.IndexByte(cont, ','); k >= 0 {
				cont = cont[:k] // (the branch weights)
			}
			b.Lines = append(b.Lines[:n-3], "  br label %"+cont)
			if b.Locations != nil {
				b.Locations = b.Locations[:n-2]
			}
		}
	}
	// the fact, for the unit's interface (a consumer's calls)
	if l.cr != nil && l.cr.Effects != nil {
		local := map[*parse.FunctionDecl]bool{}
		for _, f := range pkg.Files {
			for _, decl := range f.Decls {
				oir.Walk(decl, func(n parse.Node) bool {
					if fd, ok := n.(*parse.FunctionDecl); ok {
						local[fd] = true
					}
					return true
				})
			}
		}
		for fd, e := range l.funcByDecl {
			if d := defs[e.mangled]; d != nil && !raises[e.mangled] && local[fd] {
				if l.cr.Effects.NoRaise == nil {
					l.cr.Effects.NoRaise = map[*parse.FunctionDecl]bool{}
				}
				l.cr.Effects.NoRaise[fd] = true
			}
		}
	}
}

// p6WordGone removes the emitter's word markers the status pass left (the
// clears a landing or a raise's edge writes, p6Text) and fails the
// compile on any other reference to the word: every test was turned into a
// status test, every exit's store into the status 1 (oir_p6_status.go).
// No module links a panic word (R11a): the status of a call is in a
// register of the call that returned it, on whatever thread runs the frame
// then, so nothing thread-local is read after a suspension (finding #1259
// holds by construction).
func (l *lowerer) p6WordGone() {
	ref := "ptr " + p6Word
	strip := func(where string, block *ir.BasicBlock) {
		var out ir.BasicBlock
		for i, ln := range block.Lines {
			if !strings.Contains(ln, p6Word) {
				out.Append(block.Location(i), ln)
				continue
			}
			if strings.HasPrefix(strings.TrimSpace(ln), "store i64 0, "+ref) {
				continue
			}
			panic(fmt.Sprintf("oir: status ABI: %s still refers to the panic word after the status pass: %s", where, strings.TrimSpace(ln)))
		}
		block.Lines, block.Locations = out.Lines, out.Locations
	}
	for _, fn := range l.b.Mod.Funcs {
		for _, b := range fn.Blocks {
			strip(fn.Name, b)
		}
	}
	for i, g := range l.b.Mod.Globals {
		if strings.Contains(g, p6Word) {
			block := ir.BasicBlock{Lines: strings.Split(g, "\n")}
			strip("a text definition", &block)
			l.b.Mod.Globals[i] = strings.Join(block.Lines, "\n")
		}
	}
}

// p6ExternNoRaise is the set of symbols of other units' functions their
// interface states raise nothing.
func (l *lowerer) p6ExternNoRaise() map[string]bool {
	out := map[string]bool{}
	for _, ext := range l.externs {
		if ext.CR == nil || ext.CR.Effects == nil {
			continue
		}
		for fd, ok := range ext.CR.Effects.NoRaise {
			if !ok {
				continue
			}
			if e, has := l.funcByDecl[fd]; has && e.mangled != "" {
				out[e.mangled] = true
				if ownedAny(ext.CR.Effects.OwnedParams(fd)) {
					out[ownName(e.mangled)] = true // the owned entry (finding #1277)
				}
			} else if m := l.externMangledFor(ext, fd); m != "" {
				out[m] = true
				if ownedAny(ext.CR.Effects.OwnedParams(fd)) {
					out[ownName(m)] = true
				}
			}
		}
	}
	return out
}

// p6WhyChain is the chain of calls from sym down to the raise source
// (defs: the module's functions as p6Infer read them).
func (l *lowerer) p6WhyChain(defs map[string]*p6Def, sym string) string {
	why, at := sym, defs[sym]
	for k := 0; k < 16 && at != nil; k++ {
		why += " " + at.src
		c := strings.TrimPrefix(at.src, "calls ")
		if c == at.src {
			break
		}
		at = defs[c]
	}
	return why
}

// p6WhyRaises is the chain of calls from sym down to the raise source
// p6Infer found (a diagnostic of a refused fact).
func (l *lowerer) p6WhyRaises(sym string) string {
	why, at := sym, sym
	for k := 0; k < 24; k++ {
		src, ok := l.p6Why[at]
		if !ok {
			break
		}
		why += " " + src
		c := strings.TrimPrefix(src, "calls ")
		if c == src {
			break
		}
		at = c
	}
	return why
}
