package lower

import (
	"fmt"
	"os"

	"bravac/check"
	"bravac/oir"
	"bravac/parse"
)

// Borrowed results (finding #3340's companion, the walk of List): a
// function that only returns a field of one of its borrowed parameters
//
//	function get_next(element: @Element) return @Element is
//	    if not element? panic "…" end if
//	    return element.next
//	end get_next
//
// is a PROJECTION of that parameter. Its result is a reference its
// argument's object already holds (objects are immutable, §7.4.1), so a
// caller that only reads the result while the argument stays alive needs
// no count on it. The projection's borrowing variant `<symbol>$bor` returns
// that field without the retain; the caller calls it only where it reads
// the result as a borrow (borrowCursors), and the ordinary symbol stays
// for every other caller, so no caller of the ordinary symbol changes.
//
// One variant per projection, emitted on demand with internal linkage in
// the calling module (as a sole variant, sole.go). It exists only for a
// function that has no other variant in play at the call: no owned
// parameter, no sole, by-value or result-slot form.
// borProjection is the index of the parameter whose field fd returns, -1
// when fd is no projection: a top-level function of a program package
// whose body is guards that panic, then `return p.field` of one of its
// plain parameters p.
func (l *lowerer) borProjection(fd *parse.FunctionDecl) int {
	if l.runtime || l.cr == nil || l.cr.RuntimeUnit || fd == nil || fd.Body == nil || fd.Interface ||
		fd.IntrinsicName != "" || fd.IsExternal || fd.IsSeparate || fd.Yields || functionYields(fd) ||
		fd.Ctor != nil || fd.InvariantOf != "" || fd.ExportSym != "" || len(fd.Returns) != 1 {
		return -1
	}
	if l.oirBuilder().Enclosing(fd) != nil || hasNestedFunc(fd) || l.tupEligible(fd) || l.sretEligible(fd) || l.genericDecl(fd) {
		return -1
	}
	if m := l.oirBuilder().OwnedMask(fd); ownedAny(m) {
		return -1
	}
	cr := l.cr
	if cr.Symbols[fd] == nil {
		cr = l.externCRFor(fd)
	}
	if cr == nil || !cr.MutableLoanRulesChecked {
		return -1
	}
	stmts := fd.Body.Stmts
	if len(stmts) == 0 {
		return -1
	}
	for _, st := range stmts[:len(stmts)-1] {
		is, ok := st.(*parse.IfStmt)
		if !ok || len(is.Elsifs) != 0 || is.Else != nil || is.Then == nil || len(is.Then.Stmts) != 1 {
			return -1
		}
		if _, ok := is.Then.Stmts[0].(*parse.PanicStmt); !ok {
			return -1
		}
	}
	rs, ok := stmts[len(stmts)-1].(*parse.ReturnStmt)
	if !ok || len(rs.Values) != 1 {
		return -1
	}
	me, ok := rs.Values[0].(*parse.MemberExpr)
	if !ok {
		return -1
	}
	id, ok := me.Object.(*parse.IdentExpr)
	if !ok {
		return -1
	}
	for i, p := range fd.Params {
		if p.Name.Name == id.Name.Name {
			if p.Mutable || p.TypeParam != nil || p.From || p.Default != nil {
				return -1
			}
			return i
		}
	}
	return -1
}

// borCallee is the declaration and the projected parameter of the call in,
// when the call is a plain call of a projection.
func (e *oirEmitter) borCallee(in *oir.Instr) (*parse.FunctionDecl, int) {
	call, ok := in.Src.(*parse.CallExpr)
	if !ok || in.Op != oir.IOp || in.Class != oir.CCall || len(in.T) != 1 || in.Sole != 0 || in.Takes {
		return nil, -1
	}
	l := e.l
	if sym := l.calleeSymOf(call); sym == nil {
		return nil, -1
	} else if fd, ok := sym.Decl.(*parse.FunctionDecl); ok {
		if e.collBuiltin(call) || len(in.Args) != len(fd.Params) || len(call.Args) != len(fd.Params) {
			return nil, -1
		}
		for _, a := range call.Args {
			if a.Name.Name != "" || a.KeyExpr != nil || a.From {
				return nil, -1
			}
		}
		if p := l.borProjection(fd); p >= 0 && !e.vpUse(in, fd) {
			return fd, p
		}
	}
	return nil, -1
}

// borCall is the `$bor` symbol the call in goes to (queueing the variant),
// "" for the ordinary symbol.
func (e *oirEmitter) borCallSym(in *oir.Instr, fd *parse.FunctionDecl, mangled string) string {
	l := e.l
	name := p6SymSuffix(mangled, SuffixBor)
	if l.borQueued == nil {
		l.borQueued = map[string]bool{}
	}
	if l.borQueued[name] {
		return name
	}
	var inst genericInstance
	switch {
	case l.cr.Symbols[fd] != nil && l.foreignInstCR == nil:
		inst = genericInstance{fd: fd, pkg: l.pkg}
	case l.cr.Symbols[fd] != nil:
		inst = genericInstance{fd: fd, pkg: l.pkg, cr: l.cr}
	default:
		cr := l.externCRFor(fd)
		if cr == nil {
			panic("lower: borrowing variant of " + fd.Name.Name + ": its unit is unknown")
		}
		inst = genericInstance{fd: fd, pkg: l.pkg, cr: cr}
	}
	inst.mangled, inst.bor = name, true
	l.borQueued[name] = true
	l.genericQueue = append(l.genericQueue, inst)
	return name
}

// lowerBorVariant emits inst, a borrowing variant: the projection's body
// with its result read from the parameter's object without a count,
// internal to this module.
func (l *lowerer) lowerBorVariant(inst genericInstance) {
	saved := l.curBor
	l.curBor = true
	savedNest, hadNest := "", false
	if l.oirNestName != nil {
		savedNest, hadNest = l.oirNestName[inst.fd]
	}
	defer func() {
		l.curBor = saved
		if hadNest {
			l.oirNestName[inst.fd] = savedNest
		}
	}()
	if inst.cr == nil {
		savedPkg := l.pkg
		l.pkg = inst.pkg
		l.lowerFunctionNamed(inst.fd, inst.pkg, inst.mangled)
		l.pkg = savedPkg
	} else {
		plain := inst
		plain.bor = false
		l.lowerGenericInstanceBody(plain, inst.mangled)
	}
	for _, f := range l.b.Mod.Funcs {
		if f.Name == inst.mangled && !f.Sig.Internal() {
			f.Sig.SetInternal(true)
		}
	}
}

// borResult marks, in a borrowing variant, the field reads whose result
// the function returns: the reference stays its object's.
func (e *oirEmitter) borResult() {
	ret := map[int]bool{}
	for bi, b := range e.f.Blocks {
		if e.reach[bi] && b.Term.Tag == oir.TRet {
			for _, x := range b.Term.Xs {
				ret[x] = true
			}
		}
	}
	n := 0
	for bi, b := range e.f.Blocks {
		if !e.reach[bi] {
			continue
		}
		for _, in := range b.Instrs {
			if in.Op == oir.IOp && in.Class == oir.CGet && len(in.T) == 1 && len(in.Args) == 1 && ret[in.T[0]] {
				if _, ok := e.params[in.Args[0].V]; !ok {
					panic("lower: borrowing variant of " + e.fd.Name.Name + " returns a field of a local")
				}
				e.borrowed[in.T[0]] = true
				n++
			}
		}
	}
	if n == 0 || n != len(ret) {
		panic(fmt.Sprintf("lower: borrowing variant of %s: %d of its %d returned values are field reads", e.fd.Name.Name, n, len(ret)))
	}
}

// borrowCursors finds the loop-carried cursors: named, non-`mutable`
// local variables of a Ref-to-group type that are only ever set from a
// borrowed parameter, from another cursor, or from a projection of one,
// and only ever read. Such a variable holds a reference its root's chain
// already holds, so it is itself a borrow: its copies and drops are
// elided, and the projection's call goes to the borrowing variant.
//
// A cursor never serves as the template of a copy-with-changes, the
// operand of an in-place update, a `mutable` operand, or a moved or
// returned value: each of those takes the reference, or may write
// through it.
func (e *oirEmitter) borrowCursors() {
	if e.l.curBor || hasNestedFunc(e.fd) {
		return
	}
	roots := map[int]bool{}
	for _, p := range e.f.Params {
		if !p.Loan && !p.Own && e.ll[p.V] == "ptr" && e.borrowableTI(e.ti[p.V]) {
			roots[p.V] = true
		}
	}
	defs := map[int][]*oir.Instr{}
	for bi, b := range e.f.Blocks {
		if !e.reach[bi] {
			continue
		}
		for _, in := range b.Instrs {
			for _, t := range in.T {
				defs[t] = append(defs[t], in)
			}
		}
	}
	for r := range roots {
		if len(defs[r]) != 0 {
			delete(roots, r) // the body reassigns it: a local of its own
		}
	}
	cand := map[int]bool{}
	for v := range e.f.Vars {
		if e.f.Vars[v].Name != "" && !roots[v] && e.ll[v] == "ptr" && !e.mutable[v] && !e.linear[v] && e.borrowableTI(e.ti[v]) && len(defs[v]) > 0 {
			if _, isParam := e.params[v]; !isParam {
				cand[v] = true
			}
		}
	}
	calls := map[*oir.Instr]bool{}
	for changed := true; changed; {
		changed = false
		for v := range cand {
			if !e.cursorOK(v, defs, roots, cand, calls) {
				delete(cand, v)
				changed = true
			}
		}
	}
	if len(cand) == 0 {
		return
	}
	for v := range cand {
		if os.Getenv("OIR_WHY") != "" {
			fmt.Fprintf(os.Stderr, "oir-why: %s borrows cursor %q\n", e.fd.Name.Name, e.f.Vars[v].Name)
		}
		e.borrowed[v] = true
		for _, d := range defs[v] {
			if d.Op == oir.IMove {
				e.borrowed[d.Args[0].V] = true
			}
		}
	}
	for c := range calls {
		if e.borrowed[c.T[0]] {
			e.borCall[c] = true
		}
	}
}

// borrowableTI: an optional reference to a group, the shape a list cursor has.
func (e *oirEmitter) borrowableTI(ti *check.TypeInfo) bool {
	// (never a collection: a Map or List read through a borrow is #3520's
	// hazard, and a record stored in a slot has no cell of its own)
	return ti != nil && ti.Kind == check.TkRef && ti.Elem != nil && ti.Elem.Kind == check.TkGroup
}

// cursorOK reports that every definition and every use of v keeps it a
// borrow, given the roots and the other candidates.
func (e *oirEmitter) cursorOK(v int, defs map[int][]*oir.Instr, roots, cand map[int]bool, calls map[*oir.Instr]bool) bool {
	ok := func(x int) bool { return roots[x] || cand[x] }
	for _, d := range defs[v] {
		if len(d.T) != 1 || len(d.Args) != 1 {
			return false
		}
		src := d.Args[0].V
		switch d.Op {
		case oir.ICopy:
			if !ok(src) {
				return false
			}
		case oir.IMove:
			// a projection's result: its one definition, one move
			cd := defs[src]
			if len(cd) != 1 || e.f.Vars[src].Name != "" {
				return false
			}
			fd, p := e.borCallee(cd[0])
			if fd == nil || !ok(cd[0].Args[p].V) || cd[0].Args[p].M != oir.Val {
				return false
			}
			if !e.onlyMovedInto(src, d, v) {
				return false
			}
			calls[cd[0]] = true
		default:
			return false
		}
	}
	for bi, b := range e.f.Blocks {
		if !e.reach[bi] {
			continue
		}
		for _, in := range b.Instrs {
			for _, a := range in.Args {
				if a.V != v {
					continue
				}
				switch {
				case in.Op == oir.IDrop:
				case in.Op == oir.ICopy:
					// an owned copy takes its own reference (a copy into a
					// cursor takes none: ok(target) below)
				case in.Op == oir.IMove:
					if len(in.T) != 1 || !cand[in.T[0]] {
						return false
					}
				case in.Op == oir.IOp && a.M == oir.Val && in.Takes == false && in.Sole == 0 &&
					(in.Class == oir.CPrim || in.Class == oir.CGet || in.Class == oir.CCall || in.Class == oir.CCheck):
				default:
					return false
				}
			}
		}
		for _, x := range b.Term.Xs {
			if x == v {
				return false
			}
		}
		if b.Term.X == v && (b.Term.Tag == oir.TCbr || b.Term.Tag == oir.TSwitch) {
			return false
		}
	}
	return true
}

// onlyMovedInto reports that the register t, a call's result, is used by
// the instruction mv alone (and dropped).
func (e *oirEmitter) onlyMovedInto(t int, mv *oir.Instr, dst int) bool {
	if mv.Op != oir.IMove || len(mv.T) != 1 || mv.T[0] != dst {
		return false
	}
	for bi, b := range e.f.Blocks {
		if !e.reach[bi] {
			continue
		}
		for _, in := range b.Instrs {
			if in == mv {
				continue
			}
			for _, a := range in.Args {
				if a.V == t && in.Op != oir.IDrop {
					return false
				}
			}
		}
		for _, x := range b.Term.Xs {
			if x == t {
				return false
			}
		}
	}
	return true
}

// dupCopy is the count of a copy into t: none for a cursor borrowed from
// its root.
func (e *oirEmitter) dupCopy(t int, x value) {
	if !e.borrowed[t] {
		e.dup(x, e.ti[t])
	}
}

// declareOwned is the owned entry of the callee mangled (ownedWrapper),
// declared; its name.
func (e *oirEmitter) declareOwned(mangled string, ownM []bool, rt string, args []string) string {
	mangled = ownName(mangled)
	e.ownCalls[mangled] = ownM
	e.l.declareOwnEntry(mangled, rt, args)
	return mangled
}

// declareBor is the borrowing variant of the projection fd, declared; its
// name. other: the call is in a form the variant does not serve.
func (e *oirEmitter) declareBor(in *oir.Instr, fd *parse.FunctionDecl, mangled, rt string, args []string, other bool) string {
	if len(in.T) != 1 || rt != "ptr" || other {
		panic("lower: borrowing call of " + fd.Name.Name + " in a form the variant does not serve")
	}
	mangled = e.borCallSym(in, fd, mangled)
	e.l.declareOwnEntry(mangled, rt, args)
	return mangled
}
