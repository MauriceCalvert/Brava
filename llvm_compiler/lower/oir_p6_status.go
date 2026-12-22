package lower

import (
	"fmt"
	"regexp"
	"sort"
	"strings"

	"bravac/lower/facts"
	"bravac/lower/ir"
	"bravac/parse"
)

// The status ABI (docs/spec/design/p6_status_abi.md; docs/spec/design/rc_decisions.md D-RC-14): under
// propagation by return (D-RC-14) the raise status comes back
// from the call itself instead of the per-thread panic word.
//
//   - A Brava function that may raise and has no result returns `i1`, its
//     status (1: a panic is in flight). One with a result T returns T and
//     writes its status through a hidden first parameter, `ptr noalias
//     captures(none) %p6.st`, a one-byte slot in the caller's frame (one
//     per call site, allocated in the entry block): after inlining SROA
//     makes it an SSA value and the caller's test folds into the callee's
//     own raise branches (section 1).
//   - A function p6Infer proves raises nothing keeps its plain signature,
//     under the symbol `@f.nr`; its callers test nothing. A caller compiled
//     against an interface whose `no_raise` fact disagrees with the
//     definition names the other symbol and fails to link (section 3).
//   - A function value always points at a status entry: a function that
//     raises is its own; a no-raise function whose address is taken as a
//     value gets the adapter `@f` (status 0 around `@f.nr`). Indirect calls
//     read the status (section 4).
//   - The runtime is Brava with this ABI too (D-RC-19; R11a: runtime_panic.ll
//     ported, section 6's edges gone). Its functions are declared in every
//     unit by the types the lowerer calls them with (extern.go
//     runtimeExterns), and their ABI is the runtime's facts record
//     (docs/spec/design/llvm_facts_design.md 2.4), which the runtime's build writes from its
//     bodies: a runtime function the record states C4 raises nothing
//     (`@f.nr`), every other has the status ABI (p6ExternKind).
//   - The runtime calls the functions it is handed (a task's entry, a
//     payload's formatter, a sink's deliver, a closure) through status
//     calls (brava.call_status, a closure call), so a function handed to the
//     runtime is a function value like any other: its status entry. A
//     descriptor's part function (written as text, a walk the runtime calls
//     through brava.call_part) raises nothing and keeps its plain form.
//   - Foreign code has no status: a foreign function the unit binds raises
//     no Brava panic (D-RC-16) and is called plainly; a Brava function
//     handed to foreign code must raise nothing (its `.nr` body); a C
//     export's entry (concurrency.go) reads the status of the function it
//     calls and ends an unrecovered panic there; the platform's entries
//     into the runtime (brava.code_address: a fiber's or a thread's start,
//     a filter, a timer callback) must raise nothing; the program's entry
//     `brava_main` keeps its plain signature and ends a panic that comes
//     back to it with the walk (panic_unwound).
//
// There is no panic word (R11a). The emitter still marks a call that may
// raise with a test of the word `@brava_rt_pword` and a frame's panic exit
// with a store of 1 to it (p6Text, p6ExitBlock): those are the pass's
// input, a marker no module links. The pass turns every such test into a
// status test and every exit's store into the status 1; p6WordGone then
// removes the markers' clears and fails the compile on any word reference
// left (oir_p6_infer.go).

// p6Fwd marks a `ret` that forwards the status of the call before it.
const p6Fwd = "; p6.fwd"

// p6Kind is a function's ABI under the status pass.
type p6Kind int

const (
	p6KForeign p6Kind = iota // not a Brava function: the platform's convention, no status
	p6KStatus                // the status ABI: i1, or the status slot
	p6KNoRaise               // raises nothing: plain signature, `@f.nr`
	p6KEntry                 // the program's entry `brava_main`: plain, ends a panic itself
)

var p6SymTokRe = regexp.MustCompile(`@(?:"[^"]+"|[-\w.$]+)`)

// p6StatusPass gives the module's Brava functions the status ABI.
func (l *lowerer) p6StatusPass(pkg *parse.Package) {
	kinds, ext := l.p6StatusKinds()
	l.p6Kinds = kinds
	st := &p6Status{l: l, kind: kinds, ext: ext}
	st.run()
}

// p6Status is one run of the status pass.
type p6Status struct {
	l    *lowerer
	kind map[string]p6Kind // the module's own functions
	ext  map[string]p6Kind // other units' Brava functions (their interface)
	n    int
	// the adapters the references need
	nrValue map[string]*ir.Function // a no-raise function taken as a value: `@f`
	decls   map[string]ir.Signature // other units' functions: their declaration as written (plain form)
	defs    map[string]*ir.Function
	entry   bool // the function being rewritten is the program's entry
}

// kindOf is the ABI of callee c.
func (s *p6Status) kindOf(c string) p6Kind {
	if k, ok := s.kind[c]; ok {
		return k
	}
	if k, ok := s.ext[c]; ok {
		return k
	}
	return s.l.p6ExternKind(c)
}

// own reports a function the module defines.
func (s *p6Status) own(c string) bool {
	_, ok := s.kind[c]
	return ok
}

// brava reports a callee with a Brava ABI (status or no-raise), defined
// here or in another unit, the runtime included.
func (s *p6Status) brava(c string) bool {
	switch s.kindOf(c) {
	case p6KStatus, p6KNoRaise:
		return true
	}
	return false
}

// p6ExternKind is the ABI of a callee the module does not define as a
// function of its own (p6StatusKinds' ext table first):
//   - an indirect call: a function value, the status ABI (section 4);
//   - a runtime function (`@brava_rt_`): the runtime's facts record, C4
//     (raises nothing: `@f.nr`) or the status ABI; one the record does not
//     name may raise (the runtime unit's own are its kinds, decided from
//     their bodies);
//   - an LLVM intrinsic and a foreign function the unit binds: plain, no
//     status;
//   - a function the lowerer writes as text in this module (a C export's
//     entry, a callback's trampoline): plain;
//   - any other Brava symbol (`@brava_`: a derived `_eq` / `_lt` another
//     unit defines, which no interface names): the status ABI, as its
//     definition has (p6StatusKinds);
//   - anything else: foreign.
func (l *lowerer) p6ExternKind(c string) p6Kind {
	switch {
	case strings.HasPrefix(c, "%"):
		return p6KStatus
	case strings.HasPrefix(c, "@brava_rt_"):
		if s, ok := l.rtFacts.Lookup(c); ok && s.NoRaise {
			return p6KNoRaise
		}
		return p6KStatus
	case strings.HasPrefix(c, "@llvm."), l.p6Foreign[c], l.p6TextDefined()[c]:
		return p6KForeign
	case strings.HasPrefix(c, "@brava_"):
		if s, ok := l.rtFacts.Lookup(c); ok && s.NoRaise {
			return p6KNoRaise // another runtime unit's gateway function
		}
		return p6KStatus
	}
	return p6KForeign
}

// p6TextDefined: the functions the lowerer wrote as text definitions in the
// module's globals (a C export's entry, a part function, a Store helper).
func (l *lowerer) p6TextDefined() map[string]bool {
	if l.p6TextDefs != nil {
		return l.p6TextDefs
	}
	l.p6TextDefs = map[string]bool{}
	for _, g := range l.b.Mod.Globals {
		for _, ln := range strings.Split(g, "\n") {
			if m := p6DefineRe.FindStringSubmatch(strings.TrimSpace(ln)); m != nil {
				l.p6TextDefs[m[1]] = true
			}
		}
	}
	return l.p6TextDefs
}

// p6StatusKinds decides the ABI of each function the module defines and of
// each Brava function of another unit it may call.
func (l *lowerer) p6StatusKinds() (map[string]p6Kind, map[string]p6Kind) {
	ext := map[string]p6Kind{}
	for _, e := range l.externs {
		if e.Pkg == nil || e.CR == nil {
			continue
		}
		var noRaise map[*parse.FunctionDecl]bool
		if e.CR.Effects != nil {
			noRaise = e.CR.Effects.NoRaise
		}
		l.externMangledFor(e, &parse.FunctionDecl{}) // (fills the table)
		for fd, m := range l.externMangle[e.Pkg] {
			// the unit's interface names each function it defines under its
			// Brava symbol (a body, or the wrapper the unit makes around a
			// runtime binding, `is external`), and the producer gives each
			// such definition the status ABI (p6StatusKinds' `named`); a
			// foreign symbol, the runtime's and an intrinsic are not Brava
			// definitions
			if m == "" || fd == nil || fd.IntrinsicName != "" || !strings.HasPrefix(m, "@brava_") || strings.HasPrefix(m, "@brava_rt_") {
				continue
			}
			if r, ok := l.rtFacts.Lookup(m); ok {
				// another runtime unit's function (its gateway's): the
				// record states the ABI its definition has
				if r.NoRaise {
					ext[m] = p6KNoRaise
				} else {
					ext[m] = p6KStatus
				}
			} else if noRaise[fd] {
				ext[m] = p6KNoRaise
			} else {
				ext[m] = p6KStatus
			}
			if ownedAny(e.CR.Effects.OwnedParams(fd)) {
				ext[ownName(m)] = ext[m] // its owned entry (finding #1277): the wrapper's fact
			}
		}
	}
	// a function the unit declares `separate` (its body in a provider
	// unit, chosen by the build, R-12-PROVIDED-1): no interface can state
	// a fact about it, so it has the status ABI wherever it is called and
	// wherever it is defined (below)
	for fd, e := range l.funcByDecl {
		if fd != nil && fd.IsSeparate && strings.HasPrefix(e.mangled, "@brava_") {
			ext[e.mangled] = p6KStatus
		}
	}
	defined := map[string]*ir.Function{}
	for _, fn := range l.b.Mod.Funcs {
		defined[p6Sym(fn)] = fn
	}
	// the platform's entries into the runtime (brava.code_address: read
	// through `@brava_ca.f`)
	platform := map[string]bool{}
	for _, g := range l.b.Mod.Globals {
		if strings.HasPrefix(g, "@brava_ca.") {
			if m := p6SymTokRe.FindAllString(g, -1); len(m) == 2 {
				platform[m[1]] = true
			}
		}
	}
	// the symbols the unit's interface names (a consumer decides its
	// calls by the interface's `no_raise`)
	named := map[string]bool{}
	for fd, e := range l.funcByDecl {
		if e.mangled != "" {
			named[e.mangled] = true
			if l.cr != nil && !l.cr.RuntimeUnit && ownedAny(l.cr.Effects.OwnedParams(fd)) {
				named[ownName(e.mangled)] = true // the owned entry (finding #1277)
			}
		}
	}
	kinds := map[string]p6Kind{}
	for sym, fn := range defined {
		internal := fn.Sig.Internal()
		switch {
		case platform[sym]:
			// the platform calls it with its own convention: it must
			// raise nothing (its body, `@f.nr`)
			if l.p6Raises[sym] {
				panic(fmt.Sprintf("oir: status ABI: %s is a platform entry (brava.code_address) and may raise (%s): no status reaches the platform", sym, l.p6WhyRaises(sym)))
			}
			kinds[sym] = p6KNoRaise
		case sym == "@brava_main" && !l.runtime:
			kinds[sym] = p6KEntry // the program's entry: the platform calls it
		case l.runtime && !internal:
			// a runtime function: its kind is its body's (p6Infer), and
			// the runtime's facts record carries it to every unit that
			// calls it (C4: the no-raise body `@f.nr`; else the status
			// ABI)
			kinds[sym] = p6KStatus
			if !l.p6Raises[sym] {
				kinds[sym] = p6KNoRaise
			}
		case ext[sym] == p6KStatus:
			// a provider's body of another unit's `separate` function:
			// the declaring unit's callers call the status form
			kinds[sym] = p6KStatus
		case !internal && !named[sym]:
			// an external function no interface names (a derived
			// equality or order another unit declares by its name): its
			// callers cannot know a fact about it, so it has the status
			// ABI wherever it is called (p6ExternKind) and defined
			kinds[sym] = p6KStatus
		case !l.p6Raises[sym]:
			kinds[sym] = p6KNoRaise
		default:
			kinds[sym] = p6KStatus
		}
	}
	return kinds, ext
}

// p6ClosureConst: a closure record of a function with no environment
// (`{ ptr @f.thunk, ptr null }`), a function value of the program.
func p6ClosureConst(t string) bool {
	// (a Parse adapter record, finding #1367: `{ adapter code, f's record }`,
	// called as a closure like any other)
	if strings.HasPrefix(t, "@\"brava_parse_rec.") {
		return true
	}
	return strings.Contains(t, " constant { ptr, ptr } { ptr @") && strings.HasSuffix(t, ", ptr null }")
}

func (s *p6Status) run() {
	l := s.l
	s.nrValue, s.defs = map[string]*ir.Function{}, map[string]*ir.Function{}
	for _, fn := range l.b.Mod.Funcs {
		s.defs[p6Sym(fn)] = fn
	}
	s.decls = map[string]ir.Signature{}
	for _, d := range l.b.Mod.Externs {
		s.decls[d.Name] = d
	}
	// W3's reading of each OIR frame before the pass: the module's later
	// passes (the stack check, the channel holds a task start adds) are
	// not W3's emitted form, so the second reading below judges what this
	// pass changes: it must add no violation
	pre := map[*ir.Function]map[string]bool{}
	for fn, facts := range l.p6W3 {
		pre[fn] = map[string]bool{}
		for _, w := range oirW3(fn, facts) {
			pre[fn][w] = true
		}
	}
	changed := map[*ir.Function]bool{}
	// call sites and references, in every function of the module
	for _, fn := range l.b.Mod.Funcs {
		s.entry = s.kind[p6Sym(fn)] == p6KEntry
		if s.rewriteBody(fn.Name, &fn.Blocks, s.kind[p6Sym(fn)] == p6KStatus) {
			changed[fn] = true
		}
		s.entry = false
	}
	for gi, g := range l.b.Mod.Globals {
		l.b.Mod.Globals[gi] = s.rewriteGlobal(g)
	}
	// the definitions: signatures and returns
	for _, fn := range l.b.Mod.Funcs {
		sym := p6Sym(fn)
		switch s.kind[sym] {
		case p6KStatus:
			s.statusDef(fn, sym)
			changed[fn] = true
		case p6KNoRaise, p6KEntry:
			if nr := p6NRSym(sym); s.kind[sym] == p6KNoRaise && nr != sym {
				fn.Sig.Name = nr
			}
			// a no-raise function's panic exit is unreachable (nothing it
			// calls may raise, p6Infer), and the program's entry ends a
			// panic itself (p6ExitBlock: the walk, panic_unwound): the
			// exit's marker goes
			for _, b := range fn.Blocks {
				var keep ir.BasicBlock
				for i, ln := range b.Lines {
					if !strings.HasPrefix(strings.TrimSpace(ln), "store i64 1, ptr "+p6Word) {
						keep.Append(b.Location(i), ln)
					}
				}
				b.Lines, b.Locations = keep.Lines, keep.Locations
			}
		}
	}
	// declarations of other units' functions
	for i, d := range l.b.Mod.Externs {
		l.b.Mod.Externs[i] = s.rewriteDecl(d)
	}
	// the adapters
	var names []string
	for sym := range s.nrValue {
		names = append(names, sym)
	}
	sort.Strings(names)
	for _, sym := range names {
		l.b.Mod.Funcs = append(l.b.Mod.Funcs, s.nrValue[sym])
	}
	// W3 reads each OIR frame again, in its status form: its rules are
	// unchanged, its readers know the status return and the slot
	// (oir_w3.go)
	for fn := range changed {
		facts, ok := l.p6W3[fn]
		if !ok {
			continue
		}
		var w []string
		for _, x := range oirW3(fn, facts) {
			if !pre[fn][x] {
				w = append(w, x)
			}
		}
		if len(w) > 0 {
			var txt strings.Builder
			for _, b := range fn.Blocks {
				txt.WriteString(b.Label + ":\n" + strings.Join(b.Lines, "\n") + "\n")
			}
			panic(fmt.Sprintf("oir: W3 rejects %s in its status form: %s\n%s", fn.Name, strings.Join(w, "; "), txt.String()))
		}
	}
}

// p6IsWordLoad: the line loads the panic word (p6Text's test, or an
// edge's hand-written one), giving its register.
func p6IsWordLoad(t string) bool {
	return strings.HasPrefix(t, "%") && strings.Contains(t, " = load i64, ptr "+p6Word)
}

// p6WordTest reports whether lines[i+1..i+3] are the word's test after the
// call at i (load, compare, branch), and gives the branch's landing and
// continuation labels and its trailing weights.
func p6WordTest(lines []string, i int) (land, cont, tail string, ok bool) {
	if i+3 >= len(lines) {
		return
	}
	if !p6IsWordLoad(strings.TrimSpace(lines[i+1])) || !strings.Contains(lines[i+2], " = icmp ne i64 ") {
		return
	}
	br := strings.TrimSpace(lines[i+3])
	if !strings.HasPrefix(br, "br i1 ") {
		return
	}
	labs := w3Labels(br)
	if len(labs) != 2 {
		return
	}
	tail = ""
	if k := strings.Index(br, ", !prof"); k >= 0 {
		tail = br[k:]
	}
	return labs[0], labs[1], tail, true
}

// rewriteBody rewrites the call sites and references of one function's
// blocks.
func (s *p6Status) rewriteBody(name string, blocks *[]*ir.BasicBlock, selfStatus bool) bool {
	changed := false
	stubs := map[string]bool{} // landings of converted tests: their clear of the word goes
	var slots []string
	var extra []*ir.BasicBlock // blocks a rewrite adds (the entry's end of a panic)
	for _, b := range *blocks {
		var out ir.BasicBlock
		for i := 0; i < len(b.Lines); i++ {
			ln := b.Lines[i]
			loc := b.Location(i)
			t := strings.TrimSpace(ln)
			callee := p6Callee(t)
			ln2 := s.rewriteRefs(ln, callee)
			if ln2 != ln {
				changed = true
				ln = ln2
			}
			if callee == "" {
				out.Append(loc, ln)
				continue
			}
			land, cont, tail, tested := p6WordTest(b.Lines, i)
			indirect := strings.HasPrefix(callee, "%")
			k := s.kindOf(callee)
			switch {
			case !indirect && k == p6KStatus && !tested && strings.HasSuffix(t, p6RaiseMark):
				// a raise (its status is 1, C5: the emitter's edge follows
				// it): the status is not read
				s.n++
				call, slot := p6StatusCall(ln, callee, fmt.Sprintf("%%p6s.%d", s.n), s.n)
				out.Append(loc, call...)
				if slot != "" {
					slots = append(slots, slot)
				}
				changed = true
			case !indirect && k == p6KStatus && !tested && s.entry && i+1 < len(b.Lines) && strings.HasPrefix(strings.TrimSpace(b.Lines[i+1]), "ret "):
				// the program's entry returning a status call's result at
				// once (its stack guard's call of its body): a panic that
				// comes back ends here, as at the entry's own exit
				s.n++
				flag := fmt.Sprintf("%%p6s.%d", s.n)
				call, slot := p6StatusCall(ln, callee, flag, s.n)
				out.Append(loc, call...)
				if slot != "" {
					slots = append(slots, slot)
				}
				unw, ok := fmt.Sprintf("p6u.%d", s.n), fmt.Sprintf("p6k.%d", s.n)
				out.Append(loc, fmt.Sprintf("  br i1 %s, label %%%s, label %%%s, !prof %s", flag, unw, ok, s.l.mdCold()))
				end := &ir.BasicBlock{Label: ok}
				end.Append(b.Location(i+1), b.Lines[i+1])
				extra = append(extra, end,
					&ir.BasicBlock{Label: unw, Lines: s.unwound()})
				i++
				changed = true
			case !indirect && k == p6KStatus && !tested && selfStatus && i+1 < len(b.Lines) && strings.HasPrefix(strings.TrimSpace(b.Lines[i+1]), "ret "):
				// a call whose result is returned at once (a stack guard's
				// call of its body, stack_check.go frameGuard): the callee's
				// status is the caller's
				s.n++
				t2 := strings.TrimSpace(b.Lines[i+1])
				if strings.HasPrefix(t, "call void ") || strings.Contains(t, " call void ") {
					flag := fmt.Sprintf("%%p6s.%d", s.n)
					call, _ := p6StatusCall(ln, callee, flag, s.n)
					out.Append(loc, call[0], "  ret i1 "+flag+" "+p6Fwd)
				} else {
					open := strings.Index(t, " "+callee+"(") + 1 + len(callee) + 1
					arg := "ptr %p6.st"
					if !strings.HasPrefix(t[open:], ")") {
						arg += ", "
					}
					out.Append(loc, "  "+t[:open]+arg+t[open:], "  "+t2+" "+p6Fwd)
				}
				i++
				changed = true
			case !indirect && k == p6KStatus && !tested && (s.own(callee) && !s.l.p6Raises[callee] || strings.Contains(t, p6SafeMark)):
				// a function of the module with the status ABI whose body
				// raises nothing (a runtime function the compiler's table
				// gives the status form, p6ExternKind), or a call the
				// emitter proved raises nothing where it stands (in range,
				// p6SafeMark): its status is 0, no test reads it
				s.n++
				call, slot := p6StatusCall(ln, callee, fmt.Sprintf("%%p6s.%d", s.n), s.n)
				out.Append(loc, call...)
				if slot != "" {
					slots = append(slots, slot)
				}
				changed = true
			case indirect && tested, !indirect && k == p6KStatus:
				if !tested {
					panic(fmt.Sprintf("oir: status ABI: %s calls %s, whose status no test reads: %s", name, callee, t))
				}
				s.n++
				flag := fmt.Sprintf("%%p6s.%d", s.n)
				call, slot := p6StatusCall(ln, callee, flag, s.n)
				out.Append(loc, call...)
				if slot != "" {
					slots = append(slots, slot)
				}
				out.Append(loc, fmt.Sprintf("  br i1 %s, label %%%s, label %%%s%s", flag, land, cont, tail))
				stubs[land] = true
				i += 3
				changed = true
			case !indirect && k == p6KNoRaise:
				out.Append(loc, p6ReplaceCallee(ln, callee, p6NRSym(callee)))
				if tested {
					// (a test an edge wrote by hand: no panic comes back)
					out.Append(loc, "  br label %"+cont)
					i += 3
				}
				changed = true
			default:
				out.Append(loc, ln)
			}
		}
		b.Lines, b.Locations = out.Lines, out.Locations
	}
	if len(stubs) > 0 {
		// a landing another edge still enters (a word test's, after
		// p6ShareLandings made one landing of several) keeps its clear
		for _, b := range *blocks {
			for _, ln := range b.Lines {
				t := strings.TrimSpace(ln)
				if strings.HasPrefix(t, "br i1 %p6s.") {
					continue
				}
				for lab := range stubs {
					if strings.Contains(t, "label %"+lab+",") || strings.HasSuffix(t, "label %"+lab) || strings.Contains(t, "label %"+lab+" ") {
						delete(stubs, lab)
					}
				}
			}
		}
		for _, b := range *blocks {
			if !stubs[b.Label] || !strings.HasPrefix(b.Label, "p6.l") {
				continue
			}
			var keep ir.BasicBlock
			for i, ln := range b.Lines {
				t := strings.TrimSpace(ln)
				if strings.HasPrefix(t, "store i64 0, ptr "+p6Word) {
					continue // the word is clear: the status brought the panic
				}
				keep.Append(b.Location(i), ln)
			}
			b.Lines, b.Locations = keep.Lines, keep.Locations
		}
	}
	if len(slots) > 0 {
		e := (*blocks)[0]
		e.Lines = append(append([]string{}, slots...), e.Lines...)
		if e.Locations != nil {
			e.Locations = append(make([]string, len(slots)), e.Locations...)
		}
	}
	*blocks = append(*blocks, extra...)
	return changed
}

// unwound: the lines that end a panic which came back to the program's
// entry (the walk, the floor sink and the process's end: panic_unwound),
// in the runtime function's own ABI.
func (s *p6Status) unwound() []string {
	const sym = "@brava_rt_panic_unwound"
	s.l.ensureExtern(sym)
	switch s.kindOf(sym) {
	case p6KStatus:
		s.n++
		return []string{fmt.Sprintf("  %%p6s.%d = call i1 %s()", s.n, sym), "  " + pUnreachNoRet}
	case p6KNoRaise:
		return []string{"  call void " + p6NRSym(sym) + "()", "  " + pUnreachNoRet}
	}
	return []string{"  call void " + sym + "()", "  " + pUnreachNoRet}
}

// rewriteRefs rewrites the references of Brava functions in one line that
// are not its call's callee (callee: the line's call, "" for a function
// value of the program, "@brava_rt_?" for a table the runtime reads):
//   - the name table names the body a frame runs in (`@f.nr` for a no-raise
//     function), and so does a platform entry (`@brava_ca.f`, which must
//     raise nothing);
//   - a function value (a closure's code, an argument of a Brava call, the
//     runtime's included: a task's entry, a formatter, a sink's deliver) is
//     a status entry: a no-raise function's adapter `@f` (section 4);
//   - a function in a table the runtime reads (a descriptor's part) and a
//     function handed to foreign code are called plainly: they must raise
//     nothing (`@f.nr`).
func (s *p6Status) rewriteRefs(ln, callee string) string {
	toks := p6SymTokRe.FindAllStringIndex(ln, -1)
	if len(toks) == 0 {
		return ln
	}
	t := strings.TrimSpace(ln)
	if strings.HasPrefix(t, "declare ") || strings.HasPrefix(t, "@llvm.used") {
		return ln
	}
	var b strings.Builder
	last := 0
	for _, ix := range toks {
		sym := ln[ix[0]:ix[1]]
		if sym == callee && ix[1] < len(ln) && ln[ix[1]] == '(' {
			continue // (the call site's own rewrite)
		}
		k, own := s.kind[sym]
		if !own {
			if _, declared := s.decls[sym]; !declared {
				continue // (not a function: data, or a function of no Brava ABI)
			}
			k = s.kindOf(sym)
		}
		if k != p6KStatus && k != p6KNoRaise {
			continue
		}
		repl := sym
		switch {
		case strings.HasPrefix(t, "@brava_ft."):
			if k == p6KNoRaise {
				repl = p6NRSym(sym)
			}
		case strings.HasPrefix(t, "@brava_ca."):
			if k != p6KNoRaise {
				panic(fmt.Sprintf("oir: status ABI: %s is a platform entry (brava.code_address) and may raise", sym))
			}
			repl = p6NRSym(sym)
		case callee == "":
			if k == p6KNoRaise {
				repl = s.nrAdapter(sym)
			}
		case callee == "@brava_rt_?" || (!s.brava(callee) && !strings.HasPrefix(callee, "%")):
			if k != p6KNoRaise {
				panic(fmt.Sprintf("oir: status ABI: %s may raise (%s) and is handed where it is called plainly (a table the runtime reads, or foreign code): %s", sym, s.l.p6WhyRaises(sym), t))
			}
			repl = p6NRSym(sym)
		default:
			if k == p6KNoRaise {
				repl = s.nrAdapter(sym)
			}
		}
		if repl != sym {
			b.WriteString(ln[last:ix[0]])
			b.WriteString(repl)
			last = ix[1]
		}
	}
	if last == 0 {
		return ln
	}
	b.WriteString(ln[last:])
	return b.String()
}

// rewriteGlobal rewrites a global: a text definition's body as a function's
// (an export gateway, the Store's helpers), any other line's references.
func (s *p6Status) rewriteGlobal(g string) string {
	if !strings.Contains(g, "\ndefine ") && !strings.HasPrefix(g, "define ") {
		if !p6SymTokRe.MatchString(g) {
			return g
		}
		var out []string
		for _, ln := range strings.Split(g, "\n") {
			t := strings.TrimSpace(ln)
			if p6ClosureConst(t) || strings.HasPrefix(t, "@brava_ft.") || strings.HasPrefix(t, "@llvm.used") {
				out = append(out, s.rewriteRefs(ln, ""))
				continue
			}
			// (a descriptor or another table the runtime reads: an edge)
			out = append(out, s.rewriteRefs(ln, "@brava_rt_?"))
		}
		return strings.Join(out, "\n")
	}
	lines := strings.Split(g, "\n")
	var out []string
	for i := 0; i < len(lines); i++ {
		t := strings.TrimSpace(lines[i])
		if !strings.HasPrefix(t, "define ") {
			out = append(out, lines[i])
			continue
		}
		// a text definition: its blocks to the closing brace
		out = append(out, lines[i])
		var blocks []*ir.BasicBlock
		var pre []string
		j := i + 1
		for ; j < len(lines) && strings.TrimSpace(lines[j]) != "}"; j++ {
			ln := lines[j]
			if lab := p6Label(ln); lab != "" {
				blocks = append(blocks, &ir.BasicBlock{Label: lab})
				continue
			}
			if len(blocks) == 0 {
				pre = append(pre, ln)
				continue
			}
			blocks[len(blocks)-1].Lines = append(blocks[len(blocks)-1].Lines, ln)
		}
		if len(pre) > 0 {
			blocks = append([]*ir.BasicBlock{{Label: ""}}, blocks...)
			blocks[0].Lines = pre
		}
		s.rewriteBody(t, &blocks, false)
		for _, b := range blocks {
			if b.Label != "" {
				out = append(out, b.Label+":")
			}
			out = append(out, b.Lines...)
		}
		if j < len(lines) {
			out = append(out, lines[j])
		}
		i = j
	}
	return strings.Join(out, "\n")
}

// p6Label is the label a line opens ("" when none).
func p6Label(ln string) string {
	if strings.HasPrefix(ln, " ") || strings.HasPrefix(ln, "\t") || strings.HasPrefix(ln, ";") {
		return ""
	}
	t := strings.TrimSpace(ln)
	if k := strings.Index(t, ":"); k > 0 && !strings.ContainsAny(t[:k], " =") {
		return t[:k]
	}
	return ""
}

// rewriteDecl rewrites a declaration of another unit's Brava function (the
// runtime's included).
func (s *p6Status) rewriteDecl(d ir.Signature) ir.Signature {
	sym := d.Name
	if _, own := s.kind[sym]; own {
		return d
	}
	switch s.kindOf(sym) {
	case p6KNoRaise:
		d.Name = p6NRSym(sym)
	case p6KStatus:
		return p6StatusSigOf(d, false)
	}
	return d
}

// p6StatusSigOf is p6StatusSig on a structured signature: a parameter's
// attributes are its own, never spliced text (docs/spec/design/llvm_facts_design.md 5.1).
func p6StatusSigOf(sig ir.Signature, named bool) ir.Signature {
	sig = sig.Clone()
	if sig.Ret == "void" {
		sig.Ret = "i1"
		return sig
	}
	slot := ir.Param{Type: "ptr", Promises: facts.StatusSlot()}
	if named {
		slot.Name = "%p6.st"
	}
	sig.Params = append([]ir.Param{slot}, sig.Params...)
	return sig
}

// p6ParamsOf is p6Params on a structured signature.
func p6ParamsOf(sig ir.Signature) (types, names []string) {
	for i, p := range sig.Params {
		name := p.Name
		if name == "" {
			name = fmt.Sprintf("%%p6.a%d", i)
		}
		types = append(types, p.Type)
		names = append(names, name)
	}
	return types, names
}

// p6StatusCall is a call's status form: void returns the flag; a result
// passes the slot and loads the flag after the call. It gives the lines
// and the slot's alloca ("" for void).
func p6StatusCall(ln, callee, flag string, n int) ([]string, string) {
	t := strings.TrimSpace(ln)
	ci := strings.Index(t, "call ")
	cx := strings.Index(t, " "+callee+"(")
	if ci < 0 || cx < 0 {
		panic("oir: status ABI: unread call " + t)
	}
	rty := strings.TrimSpace(t[ci+len("call ") : cx])
	if rty == "void" {
		pre := t[:ci]
		if strings.HasPrefix(pre, "%") {
			panic("oir: status ABI: a void call with a result: " + t)
		}
		return []string{"  " + flag + " = " + pre + "call i1" + t[cx:]}, ""
	}
	slot := fmt.Sprintf("%%p6.sa%d", n)
	open := cx + 1 + len(callee) + 1
	arg := "ptr " + slot
	if !strings.HasPrefix(t[open:], ")") {
		arg += ", "
	}
	return []string{"  " + t[:open] + arg + t[open:], fmt.Sprintf("  %s = load i1, ptr %s", flag, slot)},
		fmt.Sprintf("  %s = alloca i1", slot)
}

// statusDef gives a definition the status form: its signature, and each
// `ret` its status (1 on the panic exit, on a raise that returns at once,
// 0 elsewhere); the word's set on the panic exit goes.
func (s *p6Status) statusDef(fn *ir.Function, sym string) {
	rty := fn.Sig.Ret
	fn.Sig = p6StatusSigOf(fn.Sig, true)
	for _, b := range fn.Blocks {
		var out ir.BasicBlock
		armed := 0 // 1: the word is set by a raise entry; 2: by this frame's exit
		if b.Label == "p6.exit" {
			armed = 2
		}
		for i, ln := range b.Lines {
			t := strings.TrimSpace(ln)
			switch {
			case strings.HasPrefix(t, "store i64 1, ptr "+p6Word):
				armed = 2
				continue // (the status carries it)
			case strings.HasPrefix(t, "store i64 0, ptr "+p6Word):
				armed = 0
			case strings.HasSuffix(t, p6RaiseMark):
				// (a raise Brava code calls as a function is tested like any
				// call: its status branch follows it)
				_, _, _, tested := p6WordTest(b.Lines, i)
				statusTested := i+1 < len(b.Lines) && strings.HasPrefix(strings.TrimSpace(b.Lines[i+1]), "br i1 %p6s.")
				if !tested && !statusTested {
					armed = 1
				}
			case strings.HasSuffix(t, p6Fwd):
				// (the status of the call just made, forwarded)
			case strings.HasPrefix(t, "ret "):
				status := 0
				if armed != 0 {
					status = 1
				}
				if armed == 1 {
					out.Append(b.Location(i), fmt.Sprintf("  store i64 0, ptr %s, "+pAl8+"", p6Word))
				}
				if rty == "void" {
					out.Append(b.Location(i), fmt.Sprintf("  ret i1 %d", status))
				} else {
					out.Append(b.Location(i), fmt.Sprintf("  store i1 %d, ptr %%p6.st", status), ln)
				}
				armed = 0
				continue
			case strings.HasPrefix(t, "br ") || strings.HasPrefix(t, "switch "):
				if armed == 1 {
					panic(fmt.Sprintf("oir: status ABI: %s leaves block %s with the word set by a raise and not cleared", fn.Name, b.Label))
				}
			}
			out.Append(b.Location(i), ln)
		}
		b.Lines, b.Locations = out.Lines, out.Locations
	}
}

// nrAdapter: the status entry of a no-raise function taken as a value,
// `@f`: status 0 around `@f.nr` (inlined wherever its target is known).
func (s *p6Status) nrAdapter(sym string) string {
	name := sym
	if s.defs[sym] == nil {
		// another unit's no-raise function: a local status entry of its own
		name = p6SymSuffix(sym, SuffixStatusEntry)
	}
	if s.nrValue[sym] != nil {
		return name
	}
	rty, types := s.sigOf(sym)
	var ps, args []string
	for i, ty := range types {
		ps = append(ps, fmt.Sprintf("%s %%a%d", ty, i))
		args = append(args, fmt.Sprintf("%s %%a%d", ty, i))
	}
	call := fmt.Sprintf("call %s %s(%s)", rty, p6NRSym(sym), strings.Join(args, ", "))
	ad := &ir.Function{Name: strings.TrimPrefix(name, "@")}
	var lines []string
	if rty == "void" {
		ad.Sig = ir.MustSignature(fmt.Sprintf("internal i1 %s(%s)", name, strings.Join(ps, ", ")))
		lines = []string{"  " + call, "  ret i1 0"}
	} else {
		ad.Sig = p6StatusSigOf(ir.MustSignature(fmt.Sprintf("internal %s %s(%s)", rty, name, strings.Join(ps, ", "))), true)
		lines = []string{"  %r = " + call, "  store i1 0, ptr %p6.st", "  ret " + rty + " %r"}
	}
	ad.Blocks = []*ir.BasicBlock{{Label: "entry", Lines: lines}}
	s.nrValue[sym] = ad
	return name
}

// sigOf is the plain (word-form) signature of sym: its definition's, or
// its declaration's for another unit's function (read before the pass
// rewrote the declarations).
func (s *p6Status) sigOf(sym string) (string, []string) {
	if fn := s.defs[sym]; fn != nil {
		types, _ := p6ParamsOf(fn.Sig)
		return fn.Sig.Ret, types
	}
	d, ok := s.decls[sym]
	if !ok {
		panic("oir: status ABI: no signature for " + sym)
	}
	types, _ := p6ParamsOf(d)
	return d.Ret, types
}

// p6NRSym is the no-raise symbol of sym (a stack-check twin is one
// already).
func p6NRSym(sym string) string {
	if strings.HasSuffix(strings.TrimSuffix(sym, `"`), SuffixNR) {
		return sym
	}
	return p6SymSuffix(sym, SuffixNR)
}

// p6ReplaceCallee replaces a call's callee.
func p6ReplaceCallee(ln, callee, nw string) string {
	k := strings.Index(ln, " "+callee+"(")
	if k < 0 {
		panic("oir: status ABI: no callee in " + ln)
	}
	return ln[:k+1] + nw + ln[k+1+len(callee):]
}

// RuntimeFunctionABI gives the symbol (without `@`) the runtime function
// sym links under and whether it has the status ABI, as every unit calls
// it (p6ExternKind, by the runtime's facts record rec): the driver's link
// fragment calls the floor sink's catalogue variant by it.
func RuntimeFunctionABI(rec *facts.RuntimeRecord, sym string) (string, bool) {
	at := "@" + sym
	if s, ok := rec.Lookup(at); ok && s.NoRaise {
		return strings.TrimPrefix(p6NRSym(at), "@"), false
	}
	return sym, true
}

// p6TextToFuncs moves into the module's functions every internal helper the
// lowerer wrote as text (a global holding one definition) that calls a
// function with the status ABI: a runtime function that may raise
// (p6ExternKind) or a function value. Under the panic word such a helper
// passed a raise up unread (its caller tested the word); with the status
// ABI its calls must read the status, so it is rewritten like every
// helper of the module (p6Helpers: the tests, its panic exit) and gets the
// status ABI itself when it raises (the status pass). A text definition
// that calls none keeps its plain form (a descriptor's part function, a
// walk); an external one (a C export's entry) reads the status itself.
func (l *lowerer) p6TextToFuncs() {
	var keep []string
	for _, g := range l.b.Mod.Globals {
		fn := l.p6TextFunc(g)
		if fn == nil {
			keep = append(keep, g)
			continue
		}
		l.b.Mod.Funcs = append(l.b.Mod.Funcs, fn)
	}
	l.b.Mod.Globals = keep
	l.p6TextDefs = nil // (p6TextDefined reads the globals again)
}

// p6TextFunc parses g as one internal definition that calls a status
// function, or gives nil.
func (l *lowerer) p6TextFunc(g string) *ir.Function {
	lines := strings.Split(strings.TrimRight(g, "\n"), "\n")
	if len(lines) < 3 || strings.TrimSpace(lines[len(lines)-1]) != "}" {
		return nil
	}
	head := strings.TrimSpace(lines[0])
	if !strings.HasPrefix(head, "define internal ") || !strings.HasSuffix(head, "{") {
		return nil
	}
	body := lines[1 : len(lines)-1]
	calls := false
	for _, ln := range body {
		t := strings.TrimSpace(ln)
		if t == "}" || strings.HasPrefix(t, "define ") {
			return nil // (more than one definition)
		}
		if c := p6Callee(t); c != "" && !strings.HasSuffix(t, p6PartMark) &&
			(strings.HasPrefix(c, "%") || l.p6ExternKind(c) == p6KStatus && strings.HasPrefix(c, "@brava_rt_")) {
			calls = true
		}
	}
	if !calls {
		return nil
	}
	sig := strings.TrimSpace(strings.TrimSuffix(strings.TrimPrefix(head, "define "), "{"))
	m := p6DefineRe.FindStringSubmatch("define " + sig)
	if m == nil {
		return nil
	}
	fn := &ir.Function{Name: strings.TrimPrefix(m[1], "@"), Sig: ir.MustSignature(sig)}
	cur := &ir.BasicBlock{Label: "entry"}
	for _, ln := range body {
		if lab := p6Label(ln); lab != "" {
			if len(cur.Lines) > 0 || cur.Label != "entry" {
				fn.Blocks = append(fn.Blocks, cur)
			}
			cur = &ir.BasicBlock{Label: lab}
			continue
		}
		if strings.TrimSpace(ln) == "" {
			continue
		}
		cur.Lines = append(cur.Lines, ln)
	}
	fn.Blocks = append(fn.Blocks, cur)
	return fn
}
