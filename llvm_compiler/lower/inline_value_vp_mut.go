package lower

// Inline values held by value, sub-step 7.7: `mutable` parameters
// (value-representation design section 15).
//
// In the by-value-parameter variant `<name>.vp` (inline_value_vp.go) a `mutable`
// parameter whose type is held by value is a payload pointer like the readonly
// ones, but writable and in/out: it points at the caller's frame block, the
// callee's variable for it is a by-value variable whose block is that one, and
// a call that lends a by-value variable passes the block's address where a
// plain loan passes the slot's.
//
// Whether the body can keep such a parameter as a block is the body's own
// affair, and a caller must agree with the callee on the convention before
// either is emitted. vpResolveMutable decides it once, ahead of every body: it
// emits each function with a candidate parameter into a detached function
// (vpDryEmit, which oirEmitOne already allows, as it runs a function more than
// once when it falls back), assuming every candidate keeps its writable
// parameters; a function whose emission refuses with `vp-mutable` loses them;
// the rounds repeat until none does. Losing a callee's writable parameters can
// only make the native uses of its callers fewer, so the greatest fixpoint is
// reached. The real emission replays the last dry one; a `vp-mutable` refusal
// there is a lowerer defect.

import (
	"strings"

	"bravac/check"
	"bravac/lower/ir"
	"bravac/parse"
)

// vpMutPrefix is the refusal of a variant whose writable parameter the body
// cannot keep as a block (the real emission of it is a lowerer defect).
const vpMutPrefix = "emit:vp-mutable:"

// vpDryRun is a variant emitted only to learn whether it is accepted: the
// reason of its emission's refusal, "" when it was emitted.
type vpDryRun struct {
	reason string
}

// vpMutType reports whether a `mutable` parameter of type ti may be a block in
// the variant: a type held by value that is no optional (an `@T`'s presence is
// the caller's own pointer slot, which a callee holding the block's address
// cannot change), and a union none of whose members holds a reference (a take
// of a reference out of a loan is not sound, design 15).
func (l *lowerer) vpMutType(ti *check.TypeInfo) bool {
	if optionalElem(ti) != nil {
		return false
	}
	info, ok := l.byValueVar(ti)
	if !ok {
		return false
	}
	if info.un != nil {
		for _, refs := range info.un.refs {
			if len(refs) > 0 {
				return false
			}
		}
	}
	return true
}

// byValueLoan reports whether the `mutable` parameter v is a by-value variable
// whose block is the caller's (sub-step 7.7): its slot is an ordinary one that
// holds the block's address, not the pointer to the caller's slot of a plain
// loan.
func (e *oirEmitter) byValueLoan(v int) bool {
	fg := e.fgroup[v]
	return fg != nil && fg.inl != nil && e.l.curVP != nil
}

// vpMutParam reports whether the parameter at index i of fd is a writable
// payload pointer of the variant.
func (l *lowerer) vpMutParam(fd *parse.FunctionDecl, i int) bool {
	m := l.vpParams(fd)
	return i < len(m) && m[i] && fd.Params[i].Mutable
}

// vpDryCand is a function with a candidate writable parameter, and the package
// name it is lowered under.
type vpDryCand struct {
	fd  *parse.FunctionDecl
	pkg string
}

// lowerBodies emits every declaration of the unit, after deciding which
// functions keep the writable parameters of their variants.
func (l *lowerer) lowerBodies(pkg *parse.Package, declFile map[parse.Node]string) {
	l.vpResolveMutable(pkg, declFile)
	l.walkPackage(pkg, func(l *lowerer, d parse.Node, p string) {
		l.curFile = declFile[d]
		l.lowerDecl(d, p)
	})
}

// vpResolveMutable decides, before any body is emitted, which functions keep
// the writable parameters of their variants (see the file comment).
func (l *lowerer) vpResolveMutable(pkg *parse.Package, declFile map[parse.Node]string) {
	if l.testInlineValues <= 0 || l.oirAuto == nil {
		return
	}
	var cands []vpDryCand
	files := map[*parse.FunctionDecl]string{}
	l.vpWalk(pkg, declFile, func(fd *parse.FunctionDecl, pk, file string) {
		if hasMutableParam(fd) && l.vpHasVariantEntry(fd) && anyTrue(l.vpInfoOf(fd).mut) {
			cands = append(cands, vpDryCand{fd, pk})
			files[fd] = file
		}
	})
	if len(cands) == 0 {
		return
	}
	l.vpMutOK = map[*parse.FunctionDecl]bool{}
	for _, c := range cands {
		l.vpMutOK[c.fd] = true
	}
	l.vpMutResolving = true
	savedPkg, savedFile := l.pkg, l.curFile
	for {
		changed := false
		for _, c := range cands {
			if !l.vpMutOK[c.fd] {
				continue
			}
			l.pkg, l.curFile = c.pkg, files[c.fd]
			if !l.vpDryEmit(c) {
				l.vpMutOK[c.fd] = false
				changed = true
			}
		}
		if !changed {
			break
		}
	}
	l.pkg, l.curFile = savedPkg, savedFile
	l.vpMutResolving = false
	l.vpCache = nil
}

// vpHasVariantEntry reports whether fd is registered, so that its variant has
// a symbol to be emitted under.
func (l *lowerer) vpHasVariantEntry(fd *parse.FunctionDecl) bool {
	_, ok := l.funcByDecl[fd]
	return ok
}

// hasMutableParam reports whether fd declares a `mutable` parameter (the only
// functions the resolution looks at, so that no other function's mask is
// computed ahead of the bodies that make the layouts it asks for).
func hasMutableParam(fd *parse.FunctionDecl) bool {
	for _, p := range fd.Params {
		if p.Mutable {
			return true
		}
	}
	return false
}

func anyTrue(m []bool) bool {
	for _, b := range m {
		if b {
			return true
		}
	}
	return false
}

// vpDryEmit emits the variants of c.fd (and the result-slot form when it has
// one) into detached functions and reports whether they are all accepted.
func (l *lowerer) vpDryEmit(c vpDryCand) bool {
	e := l.funcByDecl[c.fd]
	saved := l.vpDry
	defer func() { l.vpDry = saved }()
	l.vpDry = &vpDryRun{}
	l.lowerVPVariant(c.fd, c.pkg, e.mangled, false)
	if strings.HasPrefix(l.vpDry.reason, vpMutPrefix) {
		return false
	}
	if l.vretEligible(c.fd) {
		l.vpDry.reason = ""
		l.lowerVPVariant(c.fd, c.pkg, e.mangled, true)
		if strings.HasPrefix(l.vpDry.reason, vpMutPrefix) {
			return false
		}
	}
	return true
}

// removeDeclare removes the declaration of the function name before its
// definition is emitted; a dry emission defines nothing and leaves it.
func (l *lowerer) removeDeclare(name string) {
	if l.vpDry == nil {
		l.b.Mod.RemoveExtern(name)
	}
}

// vpDryOIR is lowerOIRAuto's share of a dry emission: build, complete, validate
// and emit fd into a detached function, record the refusal, keep nothing. A
// function the OIR does not take at all is left to its real emission to refuse.
func (l *lowerer) vpDryOIR(fd *parse.FunctionDecl, name string, sig ir.Signature) bool {
	st := l.oirAuto
	l.vpDry.reason = ""
	if !st.unit[fd] && l.foreignInstCR == nil || l.oirPrecheck(fd) != "" || fd.Yields {
		return true
	}
	if _, reason := l.oirEmitOne(fd, nil, name, sig, nil); reason != "" {
		l.vpDry.reason = reason
	}
	return true
}

// vpWalk calls f for every function the unit lowers as a plain declaration, in
// the order lowerDecl does, with the package name it is lowered under and the
// file it is in.
func (l *lowerer) vpWalk(pkg *parse.Package, declFile map[parse.Node]string, f func(fd *parse.FunctionDecl, pk, file string)) {
	var walk func(n parse.Node, pk, file string)
	walk = func(n parse.Node, pk, file string) {
		switch d := n.(type) {
		case *parse.PackageDecl:
			inner := manglePackageName(d)
			for _, m := range d.Decls {
				walk(m, inner, file)
			}
		case *parse.ClassDecl:
			for _, m := range d.Public {
				walk(m, pk, file)
			}
			for _, m := range d.Private {
				walk(m, pk, file)
			}
		case *parse.FunctionDecl:
			if !l.erasedBodyUnused(d) {
				f(d, pk, file)
			}
		}
	}
	l.walkPackage(pkg, func(l *lowerer, d parse.Node, p string) { walk(d, p, declFile[d]) })
}
