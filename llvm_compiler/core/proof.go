package core

// Proof mode: the translation the proof layer (package prove, finding #427)
// runs over. It is the core translation of translate.go, unchanged wherever
// that one covers a construct, so on a program --emit-core translates the
// proof layer sees exactly the term the Lean reference proves. A construct
// outside the core does not stop the translation: it becomes a proof-mode
// term the Lean core does not have —
//
//   - an `opaque` expression: its operands are analysed (their obligations
//     stay), its value is the declared range of its type when the spec lets
//     the analysis assume that (a callee's declared result, a field read, a
//     constant: R-00-VERIFY-5) and nothing otherwise; `ob` names the
//     construct's own obligation when the interval domain can never discharge
//     it; `conv` makes it an explicit conversion, a binding (R-02-CONV-2);
//   - an `opaque` statement: its expressions analysed, every variable it
//     assigns forgotten back to its declared range, and each nested block
//     analysed from there as a loop body is;
//   - `opaque` types, `float` and `decimal` types and literals, the
//     primitives `sliceCheck` and `stepCheck`, and `external` functions (the
//     signature and contract of another package's function, or of a library
//     operation's spec rule).
//
// llvm_compiler/specs/prover.md lists the treatment of every surface
// construct.

import (
	"fmt"
	"math"
	"math/big"
	"path/filepath"
	"reflect"
	"sort"
	"strconv"
	"strings"

	"bravac/check"
	"bravac/parse"
	"bravac/scan"
)

type proofState struct {
	others map[*parse.FunctionDecl]*check.CheckResult
	// units: the CheckResult of every other unit loaded, also one that
	// declares no function (a package of constants: declaringScope)
	units []*check.CheckResult
	crOf  func(*parse.FunctionDecl) *check.CheckResult
	ext   map[*parse.FunctionDecl]string
	// extBits: the per-width externs of a generic declaration (externAt)
	extBits map[*parse.FunctionDecl]map[string]string
	lib     map[string]bool
	// inst: the generic instances translated so far (instanceAt)
	inst      map[*parse.FunctionDecl]map[string]string
	instNames map[string]bool
	fns       []T
	n         int
	// callAt: the source offset of the call being translated (instanceAt);
	// instRoot: the call in non-generic code that creates the instance being
	// translated, "" outside an instance (R-00-VERIFY-6)
	callAt   string
	instRoot string
	// srcOf: the source file declaring each function, this unit's and the
	// other units' (an instance's obligation names its body's line)
	srcOf map[*parse.FunctionDecl]string
	// expect: per function, the type each call that is a declaration's
	// initialiser or a returned value is bound to (expectedType)
	expect map[*parse.FunctionDecl]map[parse.Expr]*check.TypeInfo
	// importing: another unit's body is being translated (importedBody)
	importing bool
	// libPkg: the standard-library package declaring each function of
	// another unit loaded (absent for a user unit): Query.sum's instance
	// contract (sumContract, R-17-QUERY-32)
	libPkg map[*parse.FunctionDecl]string
	// selfCR: this unit's CheckResult; declsOf: the units whose
	// declarations addDeclSyms has added
	selfCR  *check.CheckResult
	declsOf map[*check.CheckResult]bool
	// consts: the nullary function of each constant read (inlineConstant)
	consts     map[parse.Node]string
	constNames map[string]bool
}

// isGeneric: fd has a type parameter in its signature (R-11-TYPEPARAM-3), so
// it is proven per instance, never in its generic form (R-00-VERIFY-6,
// R-11-TYPEPARAM-4; rationale 27 section 3: the core proves monomorphic code
// only). cr is the unit declaring fd.
func isGeneric(cr *check.CheckResult, fd *parse.FunctionDecl) bool {
	if cr == nil || fd == nil {
		return false
	}
	s := cr.Symbols[fd]
	if s == nil || s.Type == nil || s.Type.Kind != check.TkFunc {
		return false
	}
	for _, p := range append(append([]*check.TypeInfo{}, s.Type.Params...), s.Type.Returns...) {
		if hasTypeParam(p, map[*check.TypeInfo]bool{}) {
			return true
		}
	}
	return deepGeneric(cr, s.Type)
}

// deepGeneric: a signature naming a group of no type parameters of its own
// whose fields name a type parameter of the enclosing class (`n: Node` in
// `class Tree(T)`, Node's `value: T`, finding #897): the function is generic
// in that parameter (a group nested in a generic class sees the class's
// parameters, #992).
func deepGeneric(cr *check.CheckResult, fty *check.TypeInfo) bool {
	seen := map[*check.TypeInfo]bool{}
	for _, p := range append(append([]*check.TypeInfo{}, fty.Params...), fty.Returns...) {
		if nestedNamesParam(cr, p, seen) {
			return true
		}
	}
	return false
}

func nestedNamesParam(cr *check.CheckResult, ti *check.TypeInfo, seen map[*check.TypeInfo]bool) bool {
	if ti == nil || seen[ti] {
		return false
	}
	seen[ti] = true
	for _, x := range append([]*check.TypeInfo{ti.Elem, ti.Key, ti.Value}, ti.Params...) {
		if nestedNamesParam(cr, x, seen) {
			return true
		}
	}
	if ti.Kind != check.TkGroup || ti.InstanceOf != nil {
		return false
	}
	sym := cr.SymbolForType(ti)
	if sym == nil {
		return false
	}
	gd, ok := sym.Decl.(*parse.GroupDecl)
	if !ok || len(gd.Params) > 0 {
		return false
	}
	for _, f := range ti.Fields {
		if hasTypeParam(f.Type, map[*check.TypeInfo]bool{}) {
			return true
		}
		if nestedNamesParam(cr, f.Type, seen) {
			return true
		}
	}
	return false
}

// sameClass: fd and g are functions of one class declaration.
func (t *translator) sameClass(fd, g *parse.FunctionDecl) bool {
	if fd == nil || g == nil {
		return false
	}
	for _, c := range t.loadedCRs() {
		for d := range c.Symbols {
			cd, ok := d.(*parse.ClassDecl)
			if !ok {
				continue
			}
			in := func(f *parse.FunctionDecl) bool {
				for _, n := range append(append([]parse.Node(nil), cd.Public...), cd.Private...) {
					if n == f {
						return true
					}
				}
				return false
			}
			if in(fd) {
				return in(g)
			}
		}
	}
	return false
}

// hasBody: fd carries a Brava body an instance can be translated from (not
// `is external`, `is separate` or `is intrinsic`, and not a signature only).
func hasBody(fd *parse.FunctionDecl) bool {
	return fd.Body != nil && !fd.IsExternal && !fd.IsSeparate && fd.IntrinsicName == ""
}

// addDeclSyms makes the declarations of another unit's scopes known to
// symFor, once per unit: its body translates in this translator (#835).
func (t *translator) addDeclSyms(cr *check.CheckResult) {
	if cr == nil || cr == t.px.selfCR {
		return
	}
	if t.px.declsOf == nil {
		t.px.declsOf = map[*check.CheckResult]bool{}
	}
	if t.px.declsOf[cr] {
		return
	}
	t.px.declsOf[cr] = true
	for _, sc := range cr.Scopes {
		for _, syms := range sc.Symbols {
			for _, s := range syms {
				if s != nil && s.Decl != nil {
					t.declSym[s.Decl] = append(t.declSym[s.Decl], s)
				}
			}
		}
	}
}

// UnitKey: a key of TranslateForProofUnit's others that names a unit and no
// function (a package declaring constants and types only).
func UnitKey() *parse.FunctionDecl { return &parse.FunctionDecl{} }

// TranslateForProof translates every function of a checked unit for the
// proof layer. others maps each function of the other units loaded (the
// packages used) to its unit's CheckResult, so that its contract translates
// in its own scope, its operator functions dispatch, and a generic of it is
// proven per instance at a call of this unit (R-00-VERIFY-6).
func TranslateForProof(file *parse.File, cr *check.CheckResult, others map[*parse.FunctionDecl]*check.CheckResult) T {
	return TranslateForProofFiles(file, cr, others, nil, nil, nil)
}

// TranslateForProofFiles is TranslateForProof given, for each function of
// this unit, the index of its source file in the package (fileOf): positions
// of the proof terms then read "<file>:<offset>" (finding #895). With a nil
// fileOf they are bare offsets. srcOf gives the source file of each function
// of every unit: an obligation of a generic instance is reported at the call
// that creates it, as "<call>|<body file>:<offset>" (R-00-VERIFY-6). libPkg
// gives, for each function of another unit declared by a standard-library
// package, that package's name.
func TranslateForProofFiles(file *parse.File, cr *check.CheckResult, others map[*parse.FunctionDecl]*check.CheckResult, libPkg map[*parse.FunctionDecl]string, fileOf map[*parse.FunctionDecl]int, srcOf map[*parse.FunctionDecl]string) T {
	term, _ := TranslateForProofUnit(file, cr, others, libPkg, fileOf, srcOf)
	return term
}

// TranslateForProofUnit is TranslateForProofFiles that also returns the
// name of each of the unit's functions in the term, so the driver can read
// the proof layer's verdicts about them (its pure set, for the interface's
// `proof_pure` record, R-12-MULTIFILE-9).
// ProofOpts are the options of TranslateForProofUnit.
type ProofOpts struct {
	// OwnLibPkg: the standard-library package the unit itself is ("" for a
	// user unit), so its functions of the trusted base are marked
	// (R-17-MATH-15, libKernelOf).
	OwnLibPkg string
}

func TranslateForProofUnit(file *parse.File, cr *check.CheckResult, others map[*parse.FunctionDecl]*check.CheckResult, libPkg map[*parse.FunctionDecl]string, fileOf map[*parse.FunctionDecl]int, srcOf map[*parse.FunctionDecl]string, opts ...ProofOpts) (T, map[*parse.FunctionDecl]string) {
	t := newTranslator(file, cr)
	t.proof = true
	for _, o := range opts {
		t.ownLibPkg = o.OwnLibPkg
	}
	t.fileOf = fileOf
	t.fileIdx = -1
	// a unit with no function is named by a key with no name (UnitKey)
	var units []*check.CheckResult
	if len(others) > 0 {
		fnOthers := make(map[*parse.FunctionDecl]*check.CheckResult, len(others))
		for fd, c := range others {
			if fd.Name.Name == "" {
				units = append(units, c)
				continue
			}
			fnOthers[fd] = c
		}
		others = fnOthers
	}
	t.px = &proofState{others: others, units: units, ext: map[*parse.FunctionDecl]string{}, lib: map[string]bool{}, selfCR: cr, srcOf: srcOf, libPkg: libPkg}
	t.px.crOf = func(fd *parse.FunctionDecl) *check.CheckResult { return others[fd] }
	main := ""
	var mainFd *parse.FunctionDecl
	var fds []*parse.FunctionDecl
	for _, fd := range t.allFunctions(file) {
		fds = append(fds, fd)
		if fd.Name.Name == "main" && main == "" {
			main = t.fnName[fd]
			mainFd = fd
		}
	}
	var fns []T
	for _, fd := range fds {
		t.done[fd] = true
		if isGeneric(cr, fd) {
			// proven per instance, at the calls that create one: here only its
			// signature and contract, for a call whose instance is not formed
			fns = append(fns, t.genericForm(fd))
			continue
		}
		fns = append(fns, t.proofFunction(fd))
	}
	if mainFd != nil && len(mainFd.Params) == 0 && len(mainFd.Returns) == 0 && hasContract(mainFd.Requires) {
		// the program's entry calls main: its require is proven from nothing
		// (R-11-REQUIRE-7)
		call := sLoanCall(main, nil).(map[string]T)
		call["loanCall"].(map[string]T)["@at"] = strconv.Itoa(parse.NodeSpan(mainFd).Start)
		fns = append(fns, fn("main'entry", nil, nil, nil, nil, []T{call}))
	}
	// An exported gateway function is called by foreign code, and a `release`
	// function by the `with` that ends its scope: neither has a call site in
	// the program, so its require must hold for every argument of its
	// parameter types, like a function value (R-11-REQUIRE-7).
	for _, fd := range fds {
		implicit := fd.ExportSym != "" || (fd.Name.Name == "release" && len(fd.Params) == 1)
		if !implicit || !hasContract(fd.Requires) || t.fnName[fd] == "" {
			continue
		}
		pt := t.paramTys(fd)
		generic := len(pt) != len(fd.Params)
		for _, p := range fd.Params {
			if p.Mutable || p.TypeParam != nil || p.Typ == nil {
				generic = true
			}
		}
		if generic {
			continue
		}
		t.fileIdx = t.fileIndex(fd)
		args := make([]T, len(pt))
		before, why := t.unsup, t.why
		for i := range pt {
			ty := t.ty(pt[i], fd)
			if ty == nil || t.unsup != before {
				// a type with no core form (a class with fields): opaque
				t.unsup, t.why = before, why
				ty = tyOpaque(opaqueName(t.cr, pt[i]), false)
			}
			args[i] = eOpaque(ty, nil, "any argument", "", true)
		}
		var stmt T
		if sym := t.cr.Symbols[fd]; sym != nil && sym.Type != nil && len(sym.Type.Returns) == 1 {
			// the result is discarded, as `_ = f(...)` does
			c := eCall(t.fnName[fd], args).(map[string]T)
			c["call"].(map[string]T)["@at"] = t.at(fd)
			stmt = sDecl("discard'export", t.ty(sym.Type.Returns[0], fd), c)
			stmt.(map[string]T)["decl"].(map[string]T)["@at"] = t.at(fd)
		} else if len(fd.Returns) == 0 {
			vals := make([]T, len(args))
			for i, a := range args {
				vals[i] = argValue(a)
			}
			call := sLoanCall(t.fnName[fd], vals).(map[string]T)
			call["loanCall"].(map[string]T)["@at"] = t.at(fd)
			stmt = call
		} else {
			continue
		}
		fns = append(fns, fn("export'"+t.fnName[fd], nil, nil, nil, nil, []T{stmt}))
	}
	fns = append(fns, t.gen...)
	fns = append(fns, t.px.fns...)
	t.markTrustedBase(fns)
	p := program(fns, main, t.gatewayDecls()...).(map[string]T)
	p["proofMode"] = true
	names := map[*parse.FunctionDecl]string{}
	for _, fd := range fds {
		if n := t.fnName[fd]; n != "" {
			names[fd] = n
		}
	}
	return p, names
}

// ---- terms of proof mode ------------------------------------------------------

// rangeProofTy models a range by a list whose length is the range's count.
// Glyph ranges retain the element type for checked calls that take a List(T).
func (t *translator) rangeProofTy(elem *check.TypeInfo, at parse.Node) T {
	if elem != nil && elem.Kind == check.TkChar {
		return tyList(t.ty(elem, at))
	}
	return tyList(tyIntegral)
}

// opaqueName names a type the core has no form for. A class of another
// package may have no symbol in this unit, where DisplayName gives only the
// kind word "class": its declared name instead, as its own package's view
// names it, so a caller's and a callee's opaque type of one class agree.
func opaqueName(cr *check.CheckResult, ti *check.TypeInfo) string {
	name := check.DisplayName(cr, ti)
	if name == "class" && ti != nil && ti.Kind == check.TkClass && ti.ClassName != "" && ti.InstanceOf == nil {
		return ti.ClassName
	}
	return name
}

func tyOpaque(name string, checked bool) T {
	return ctor("opaque", map[string]T{"name": name, "checked": checked, "generic": false})
}

func tyFloat(name string, digits int, lo, hi uint64) T {
	return ctor("float", map[string]T{"name": name, "digits": num64(int64(digits)),
		"lo": strconv.FormatUint(lo, 10), "hi": strconv.FormatUint(hi, 10), "sup": []T{}})
}

func tyDecimal(name string, places int, lo, hi *big.Int) T {
	return ctor("decimal", map[string]T{"name": name, "places": num64(int64(places)), "lo": num(lo), "hi": num(hi), "sup": []T{}})
}

func valFlt(single bool, bits uint64) T {
	f := "double"
	if single {
		f = "single"
	}
	return ctor("flt", map[string]T{"fmt": f, "bits": strconv.FormatUint(bits, 10)})
}

func valDec(units *big.Int, places int) T {
	return ctor("dec", map[string]T{"units": num(units), "places": num64(int64(places))})
}

// eOpaque is a construct the core does not model (Core.lean `Expr.opaque`,
// every field written: finding #910).
func eOpaque(ty T, args []T, why, ob string, typed bool) T {
	m := map[string]T{"ty": ty, "args": list(args), "why": why, "typed": typed, "ob": nil,
		"conv": false, "scale": num64(0), "inlined": false, "constval": false}
	if ob != "" {
		m["ob"] = ob
	}
	return ctor("opaque", m)
}

// ---- the trusted base (R-17-MATH-15) --------------------------------------------

// trustedKernels are the functions of the standard library's Math whose
// accuracy is the library's contract, held as named axioms (R-17-MATH-15,
// lean/featherweight MathAxioms.lean): each is marked in proof mode with the
// kernel it computes (Core.lean `Fn.libKernel`).
var trustedKernels = map[string]bool{
	"sin": true, "cos": true, "tan": true, "asin": true, "acos": true, "atan": true,
	"atan2": true, "exp": true, "ln": true, "log2": true, "log10": true, "cbrt": true,
}

// libKernelOf: the kernel fd computes when it is a function of the trusted
// base — declared in the standard library's package Math (this unit when it
// is that package, another unit by libPkg), not generic — else "".
func (t *translator) libKernelOf(fd *parse.FunctionDecl) string {
	if fd == nil || !trustedKernels[fd.Name.Name] {
		return ""
	}
	pkg := ""
	if t.px != nil && t.px.others[fd] != nil {
		pkg = t.px.libPkg[fd]
	} else if t.cr != nil && t.cr.Symbols[fd] != nil {
		pkg = t.ownLibPkg
	}
	if pkg != "Math" || isGeneric(t.cr, fd) {
		return ""
	}
	return fd.Name.Name
}

// markTrustedBase writes each function term's libKernel: the kernel of a
// function of the trusted base, else null (every field written, #910).
func (t *translator) markTrustedBase(fns []T) {
	kernel := map[string]string{}
	for fd, name := range t.fnName {
		if k := t.libKernelOf(fd); k != "" && name != "" {
			kernel[name] = k
		}
	}
	for _, f := range fns {
		m, ok := f.(map[string]T)
		if !ok {
			continue
		}
		name, _ := m["name"].(string)
		if k, ok := kernel[name]; ok {
			m["libKernel"] = k
		} else {
			m["libKernel"] = nil
		}
	}
}

// requiresTrustedLn: a require clause of fd calls the trusted base's ln (the
// clause of Math.power, R-17-MATH-11): its real power is the trusted-base
// term (libpow), which the proof layer bounds from that clause
// (Proof.lean libPowA, MathAxioms.pow_margin).
func (t *translator) requiresTrustedLn(fd *parse.FunctionDecl) bool {
	if fd == nil {
		return false
	}
	found := false
	for _, rq := range fd.Requires {
		if rq == nil {
			continue
		}
		parse.Walk(rq, func(n parse.Node) {
			if c, ok := n.(*parse.CallExpr); ok && !found {
				if sym, _ := t.calleeSym(c); sym != nil && t.libKernelOf(declFn(sym)) == "ln" {
					found = true
				}
			}
		})
	}
	return found
}

// paramOf: e names a parameter of fd.
func paramOf(fd *parse.FunctionDecl, e parse.Expr) bool {
	id, ok := e.(*parse.IdentExpr)
	if !ok || fd == nil {
		return false
	}
	for _, p := range fd.Params {
		if p.Name.Name == id.Name.Name {
			return true
		}
	}
	return false
}

// eInlined is a constant read: its initialiser, whose obligations belong
// where it is declared, known within the constant's type ty.
func eInlined(ty T, init T, why string) T {
	return ctor("opaque", map[string]T{"ty": ty, "args": []T{init}, "why": why, "typed": true, "ob": nil,
		"conv": false, "scale": num64(0), "inlined": true, "constval": false})
}

// eConv is the explicit conversion of e to ty: a binding (R-02-CONV-2).
// scale multiplies a decimal's units (a conversion to more places).
func eConv(ty T, e T, scale int) T {
	return ctor("opaque", map[string]T{"ty": ty, "args": []T{e}, "why": "a conversion", "typed": false,
		"ob": nil, "conv": true, "scale": num64(int64(scale)), "inlined": false, "constval": false})
}

// sOpaque is a statement the core does not model (Core.lean `Stmt.opaque`):
// its expressions, the variables it assigns, then each block it runs as an
// `opaqueBlock` statement after it (finding #910).
func sOpaque(exprs []T, assigns []string, blocks [][]T, why string) []T {
	as := make([]T, len(assigns))
	for i, a := range assigns {
		as[i] = a
	}
	out := []T{ctor("opaque", map[string]T{"exprs": list(exprs), "assigns": list(as), "why": why})}
	for _, b := range blocks {
		out = append(out, ctor("opaqueBlock", map[string]T{"body": list(b)}))
	}
	return out
}

// ---- wrappers: every construct outside the core becomes an opaque term ---------

func (t *translator) expr(e parse.Expr) T {
	if f, ok := t.cr.SingleFolds[e]; ok {
		return eVal(valFlt(true, math.Float64bits(f)))
	}
	if raw := t.cr.RecordFieldAddress[e]; raw != nil {
		// a runtime record's field given as an address (R-16-INTR-17):
		// the raw address, which the core does not model
		m := e.(*parse.MemberExpr)
		return eOpaque(t.ty(raw, e), []T{t.expr(m.Object)}, "a runtime record's field address", "", true)
	}
	if !t.proof {
		if r, ok := t.unionExpr(e); ok {
			return r
		}
		r := t.expr0(e)
		if c, ok := e.(*parse.CallExpr); ok {
			return t.libRealResult(c, r)
		}
		return r
	}
	if name, ok := t.hoisted[e]; ok {
		return eVar(name)
	}
	if c, ok := e.(*parse.CallExpr); ok {
		if r, ok := t.modularCall(c); ok {
			return r
		}
		if r, ok := t.quantGroupInvariant(c); ok {
			return r
		}
		if r, ok := t.quantAtom(c); ok {
			return r
		}
		if r, ok := t.atCount(c); ok {
			return r
		}
		if r, ok := t.atFirst(c); ok {
			return r
		}
		if r, ok := t.atLast(c); ok {
			return r
		}
		if r, ok := t.atContains(c); ok {
			return r
		}
		if r, ok := t.proofYieldTerminal(c); ok {
			return r
		}
		if r, ok := t.libFma(c); ok {
			return r
		}
		t.queryPre(c)
	}
	if r, ok := t.unionExpr(e); ok {
		return r
	}
	if ix, ok := e.(*parse.IndexExpr); ok {
		if r, ok := t.atQuery(t.typeOf(ix.Array), ix, t.typeOf(e)); ok {
			return r
		}
	}
	if x, ok := e.(*parse.BinaryExpr); ok && t.binaryUnsupported(x) {
		// the general translation (expr0, binary) would translate both
		// operands and then give the expression up, and the retry below
		// would translate them again: twice per level, 2^depth for a nested
		// polynomial. The retry's own first step, at once.
		if r, ok := t.numBinary(x); ok {
			return t.modularWrap(e, r)
		}
	}
	before, why := t.unsup, t.why
	t.why = ""
	r := t.expr0(e)
	if t.unsup == before {
		t.why = why
		return t.countableResult(e, t.modularWrap(e, r))
	}
	reason := t.why
	t.unsup, t.why = before, why
	return t.countableResult(e, t.hoistBoundedRead(e, t.modularWrapOpaque(e, t.proofExpr(e, reason))))
}

// countableResult (proof mode): the result of `+`, `-` or `*` typed
// `Countable`, the legacy `Count`, is checked non-negative where it is
// computed, as the lowerer checks it (emitOverflowArith): an obligation, the
// conversion of the result to 0 .. 2**63 - 1 (finding #2380 ruling 3).
func (t *translator) countableResult(e parse.Expr, r T) T {
	x, ok := e.(*parse.BinaryExpr)
	if !ok || (x.Op != scan.PLUS && x.Op != scan.MINUS && x.Op != scan.STAR) {
		return r
	}
	ti := t.typeOf(e)
	if !t.countableBounded() || ti == nil || ti.Kind != check.TkCountable || check.IsWord(ti) || check.IsWide(ti) {
		return r
	}
	if !t.intOperand(x.Left) || !t.intOperand(x.Right) {
		return r // a user operator: its result is the function's
	}
	return eConv(tyRange("", big.NewInt(0), countableMax), r, 0)
}

// binaryUnsupported: binary gives x up in proof mode whatever its operands
// translate to: `/` (no case of its own) and `+ - *` on an operand that is not
// an integer (its arith).
func (t *translator) binaryUnsupported(x *parse.BinaryExpr) bool {
	switch x.Op {
	case scan.SLASH:
		return true
	case scan.PLUS, scan.MINUS, scan.STAR:
		return !t.intOperand(x.Left) || !t.intOperand(x.Right)
	}
	return false
}

func (t *translator) atFirst(c *parse.CallExpr) (T, bool) {
	m, ok := c.Func.(*parse.MemberExpr)
	if !ok || m.Member.Name != "first" || len(c.Args) != 0 || t.cr.MethodOverload[c] != nil ||
		t.cr.CoreMethodOverload[c] != nil || t.cr.Overload[c] != nil || t.cr.ForeignMethods[c] != nil {
		return nil, false
	}
	at, ok := m.Object.(*parse.IndexExpr)
	if !ok || at.Via != "at" {
		return nil, false
	}
	view := check.AsList(t.typeOf(at.Array))
	if view == nil || view.Kind != check.TkSequence && view.Kind != check.TkCollection {
		return nil, false
	}
	op := "index"
	if view.Kind == check.TkCollection {
		op = "mapAt"
	}
	if selector := check.AsList(t.typeOf(at.Index)); selector != nil && !check.IsBounded(selector) &&
		(selector.Kind == check.TkSequence || selector.Kind == check.TkSet) {
		source, entries := t.expr(at.Array), t.expr(at.Index)
		if literal, set := t.atIndexLiteral(at.Index); literal != nil && !set && len(literal.Args) > 0 {
			// Keep every selector expression's evaluation. Only its first
			// value participates in a lookup into the selected collection.
			key := t.exprAs(literal.Args[0].Value, typeArg(selector, selector.Elem, 0))
			return eOpaque(t.tyOrNil(t.typeOf(c), c), []T{source, entries, ePrim(op, source, key)},
				"the first element of an at selection", "", true), true
		}
		return ePrim(op, source, ePrim("first", entries)), true
	}
	var ends [2]T
	switch bounds := at.Index.(type) {
	case *parse.RangeExpr:
		ends = [2]T{t.expr(bounds.Low), t.expr(bounds.High)}
	case *parse.IdentExpr:
		ends = t.rangeEnds[t.cr.Refs[bounds]]
	}
	if ends[0] == nil || ends[1] == nil {
		return nil, false
	}
	source := t.expr(at.Array)
	read := ePrim(op, source, ends[0])
	result := t.tyOrNil(t.typeOf(c), c)
	lo, low := closedInt(ends[0])
	hi, high := closedInt(ends[1])
	if low && high {
		if lo.Cmp(hi) > 0 {
			return eOpaque(result, []T{source, ends[0], ends[1]}, "first of an empty at range",
				"AssertError: require precondition violated in first", false), true
		}
		if term, ok := ends[1].(map[string]T); ok && term["val"] != nil {
			return read, true
		}
		return eOpaque(result, []T{source, ends[0], ends[1], read}, "the first element of an at range", "", true), true
	}
	// The first lookup only uses the lower bound. Prove that the upper
	// bound lets the selection reach that lookup before checking it.
	span := ePrim("sub", ends[1], ends[0])
	zero := eVal(valInt(big.NewInt(0)))
	nonempty := t.libFn("first of an at range", tyIntegral, tyIntegral, []T{ePrim("le", zero, eVar("x"))})
	return eOpaque(result, []T{source, eCall(nonempty, []T{span}), read},
		"the first element of an at range", "", true), true
}

func (t *translator) atLastSource(c *parse.CallExpr) *parse.IndexExpr {
	m, ok := c.Func.(*parse.MemberExpr)
	if !ok || m.Member.Name != "last" || len(c.Args) != 0 || t.cr.MethodOverload[c] != nil ||
		t.cr.CoreMethodOverload[c] != nil || t.cr.Overload[c] != nil || t.cr.ForeignMethods[c] != nil {
		return nil
	}
	at, ok := m.Object.(*parse.IndexExpr)
	if !ok || at.Via != "at" {
		return nil
	}
	return at
}

func (t *translator) atLastType(at *parse.IndexExpr) *check.TypeInfo {
	view := check.AsList(t.typeOf(at.Array))
	if view == nil {
		return nil
	}
	switch view.Kind {
	case check.TkSequence:
		return typeArg(view, view.Elem, 0)
	case check.TkCollection:
		return typeArg(view, view.Value, 1)
	}
	return nil
}

func (t *translator) atLast(c *parse.CallExpr) (T, bool) {
	at := t.atLastSource(c)
	if at == nil {
		return nil, false
	}
	count, ok := t.atSelectionCount(at)
	if !ok {
		return nil, false
	}
	// The terminal advances through the full selection before returning a
	// value, so every lookup remains an obligation even when the result is
	// used only for its type bounds.
	one := eVal(valInt(big.NewInt(1)))
	nonempty := t.libFn("last of an at selection", tyIntegral, tyIntegral, []T{ePrim("le", one, eVar("x"))})
	ti := t.atLastType(at)
	return eOpaque(t.tyOrNil(ti, c), []T{eCall(nonempty, []T{count})}, "the last element of an at selection", "", ti != nil), true
}

func (t *translator) atContains(c *parse.CallExpr) (T, bool) {
	m, ok := c.Func.(*parse.MemberExpr)
	if !ok || m.Member.Name != "contains" || len(c.Args) != 1 || !positionalArgs(c) || c.Args[0].From || t.cr.MethodOverload[c] != nil ||
		t.cr.CoreMethodOverload[c] != nil || t.cr.Overload[c] != nil || t.cr.ForeignMethods[c] != nil {
		return nil, false
	}
	at, ok := m.Object.(*parse.IndexExpr)
	if !ok || at.Via != "at" {
		return nil, false
	}
	selector, set := t.atIndexLiteral(at.Index)
	if selector == nil || len(selector.Args) == 0 || len(selector.Args) > 64 {
		return nil, false
	}
	keys := make([]*big.Int, 0, len(selector.Args))
	for _, arg := range selector.Args {
		key, ok := intLit(arg.Value)
		if !ok || !key.IsInt64() {
			return nil, false
		}
		keys = append(keys, key)
	}
	if set {
		// A Set visits keys in ascending order, regardless of the
		// constructor's argument order. Duplicate keys do not affect
		// any obligation or result in this literal, pure selector.
		sort.Slice(keys, func(i, j int) bool { return keys[i].Cmp(keys[j]) < 0 })
	}
	view, elem := check.AsList(t.typeOf(at.Array)), t.atLastType(at)
	if view == nil || elem == nil || check.IsBounded(view) ||
		elem.Kind != check.TkBoolean && elem.Kind != check.TkByte && (elem.Kind != check.TkRange || !elem.Named || !elem.BoundsExact) {
		return nil, false
	}
	op := "index"
	if view.Kind == check.TkCollection {
		op = "mapAt"
	}
	source, needle := t.expr(at.Array), t.exprAs(c.Args[0].Value, elem)
	// Subsequent reads only contribute an obligation on the path where
	// all earlier comparisons were false.
	match := func(key *big.Int) T { return ePrim("eq", needle, ePrim(op, source, eVal(valInt(key)))) }
	result := match(keys[len(keys)-1])
	for i := len(keys) - 2; i >= 0; i-- {
		result = ePrim("or", match(keys[i]), result)
	}
	return result, true
}

// Count an at selection with its access obligations even when the count
// occurs inside a contract with no statement binder.
func (t *translator) atCount(c *parse.CallExpr) (T, bool) {
	var source parse.Expr
	switch callee := c.Func.(type) {
	case *parse.IdentExpr:
		sym := t.cr.Refs[callee]
		if callee.Name.Name == "count" && len(c.Args) == 1 && sym != nil && sym.Decl == nil {
			source = c.Args[0].Value
		}
	case *parse.MemberExpr:
		if callee.Member.Name == "count" && len(c.Args) == 0 && t.cr.MethodOverload[c] == nil &&
			t.cr.CoreMethodOverload[c] == nil && t.cr.Overload[c] == nil && t.cr.ForeignMethods[c] == nil {
			source = callee.Object
		}
	}
	if source == nil {
		return nil, false
	}
	at, ok := source.(*parse.IndexExpr)
	if !ok || at.Via != "at" {
		return nil, false
	}
	return t.atSelectionCount(at)
}

func (t *translator) atSelectionCount(at *parse.IndexExpr) (T, bool) {
	src := check.AsList(t.typeOf(at.Array))
	if src == nil || src.Kind != check.TkSequence && src.Kind != check.TkCollection {
		return nil, false
	}
	if r, ok := at.Index.(*parse.RangeExpr); ok {
		if src.Kind == check.TkSequence {
			return ePrim("atRangeCount", t.expr(at.Array), t.expr(r.Low), t.expr(r.High)), true
		}
		lo, loKnown := intLit(r.Low)
		hi, hiKnown := intLit(r.High)
		if loKnown && hiKnown {
			source := t.expr(at.Array)
			reads, count, exact := mapAtRangeReads(source, lo, hi, t.expr(r.Low), t.expr(r.High))
			if exact {
				return eOpaque(tyRange("", count, count), reads, "the count of an at key range", "", true), true
			}
		}
	}
	if id, ok := at.Index.(*parse.IdentExpr); ok {
		if ends, known := t.rangeEnds[t.cr.Refs[id]]; known {
			if src.Kind == check.TkSequence {
				return ePrim("atRangeCount", t.expr(at.Array), ends[0], ends[1]), true
			}
			lo, loKnown := closedInt(ends[0])
			hi, hiKnown := closedInt(ends[1])
			if loKnown && hiKnown {
				reads, count, exact := mapAtRangeReads(t.expr(at.Array), lo, hi, t.expr(at.Index))
				if exact {
					return eOpaque(tyRange("", count, count), reads, "the count of a stored at key range", "", true), true
				}
			}
		}
	}
	index, set := t.atIndexLiteral(at.Index)
	if index == nil {
		// A stored List or Set is a stable selector. Every successful
		// lookup contributes one result for each of its elements.
		ti := check.AsList(t.typeOf(at.Index))
		if _, stored := at.Index.(*parse.IdentExpr); !stored ||
			ti == nil || ti.Kind != check.TkSequence && ti.Kind != check.TkSet || check.IsText(ti) {
			return nil, false
		}
		if selection, ok := t.atQuery(src, at, t.typeOf(at)); ok {
			return ePrim("checkedAtCount", selection, t.expr(at.Index)), true
		}
		return nil, false
	}
	n := len(index.Args)
	if set {
		// Repeated List positions each contribute a result. A Set
		// deduplicates exact literal keys before the lookups.
		values := make(map[string]bool, n)
		for _, arg := range index.Args {
			value, ok := t.atSetLiteralKey(arg.Value)
			if !ok {
				return nil, false
			}
			values[value] = true
		}
		n = len(values)
	}
	var selection T
	if len(index.Args) == 0 {
		selection = t.expr(at.Array)
	} else {
		var ok bool
		selection, ok = t.atQuery(src, at, t.typeOf(at))
		if !ok {
			return nil, false
		}
	}
	count := big.NewInt(int64(n))
	return eOpaque(tyRange("", count, count), []T{selection}, "the count of an at selection", "", true), true
}

// Short closed key ranges have one membership obligation per requested
// key. The evaluation operands remain in the resulting proof term.
func mapAtRangeReads(source T, lo, hi *big.Int, operands ...T) ([]T, *big.Int, bool) {
	count := new(big.Int).Sub(hi, lo)
	count.Add(count, big.NewInt(1))
	if count.Cmp(big.NewInt(64)) > 0 {
		return nil, nil, false
	}
	if count.Sign() < 0 {
		count.SetInt64(0)
	}
	reads := append([]T{source}, operands...)
	for key, one := new(big.Int).Set(lo), big.NewInt(1); key.Cmp(hi) <= 0; key.Add(key, one) {
		reads = append(reads, ePrim("mapAt", source, eVal(valInt(key))))
	}
	return reads, count, true
}

func (t *translator) atSetLiteralKey(expr parse.Expr) (string, bool) {
	if n, ok := intLit(expr); ok {
		return "int:" + n.String(), true
	}
	switch lit := expr.(type) {
	case *parse.BoolLit:
		return "bool:" + strconv.FormatBool(lit.Val), true
	case *parse.StringLiteral:
		if lit.IsFmt || !check.IsText(t.typeOf(lit)) || len(lit.Text) < 2 {
			break
		}
		if lit.IsTriple {
			return "text:" + parse.StringLiteralBody(lit.Text), true
		}
		return "text:" + strings.ReplaceAll(lit.Text[1:len(lit.Text)-1], `""`, `"`), true
	}
	return "", false
}

func (t *translator) atIndexLiteral(e parse.Expr) (*parse.CallExpr, bool) {
	call, ok := e.(*parse.CallExpr)
	if !ok || !positionalArgs(call) {
		return nil, false
	}
	id, ok := call.Func.(*parse.IdentExpr)
	if !ok || id.Name.Name != "List" && id.Name.Name != "Set" {
		return nil, false
	}
	if sym := t.cr.Refs[id]; sym == nil || sym.Kind != check.SymType {
		return nil, false
	}
	return call, id.Name.Name == "Set"
}

func (t *translator) ty(ti *check.TypeInfo, at parse.Node) T {
	if t.subst != nil {
		ti = check.SubstituteInstance(t.cr, ti, t.subst)
	}
	// (the run mode reads the library classes List, Set and Map of package Collections as the
	// built-in collections in the same way: an instance of a Collections function is typed so)
	ti = libraryView(ti)
	// A group that holds itself (PanicInfo.suppressed is a List(PanicInfo))
	// has no finite core type: reaching it again while it is being built is
	// unsupported, not a loop.
	if ti != nil && ti.Kind == check.TkGroup {
		if t.tyBusy[ti] {
			// a reference back to a group whose `named` type is being built
			// (groupTy): the open reference (#897, #992)
			for name, b := range t.recTI {
				if b == ti && t.recBusy[name] {
					t.recHit[name] = true
					return ctor("named", map[string]T{"name": name, "group": list(nil)})
				}
			}
			t.unsupported(at, "a recursive group type")
			return bad
		}
		if t.tyBusy == nil {
			t.tyBusy = map[*check.TypeInfo]bool{}
		}
		t.tyBusy[ti] = true
		defer delete(t.tyBusy, ti)
	}
	if ti != nil && ti.Kind == check.TkUnion {
		// a union whose variant holds the union itself (Json's
		// JsonObject(members: Map(String, JsonValue))): no finite core
		// type either. Its recursive use is not a loop: in proof mode an
		// opaque type of its name (as any type the core has no form
		// for, ty's fallback), else unsupported
		if t.tyBusy[ti] {
			// a reference back to a union whose `named` type is being built (unionTy):
			// the open reference, as a recursive group's (#897)
			for name, b := range t.recTI {
				if b == ti && t.recBusy[name] {
					t.recHit[name] = true
					return ctor("named", map[string]T{"name": name, "group": list(nil)})
				}
			}
			if t.proof {
				return tyOpaque(opaqueName(t.cr, ti), false)
			}
			t.unsupported(at, "a recursive union type")
			return bad
		}
		if t.tyBusy == nil {
			t.tyBusy = map[*check.TypeInfo]bool{}
		}
		t.tyBusy[ti] = true
		defer delete(t.tyBusy, ti)
	}
	if !t.proof {
		return t.ty0(ti, at)
	}
	switch d := at.(type) {
	case *parse.TypedVarDecl:
		if p := posTy(d.Typ); p != nil {
			return p
		}
	case *parse.MutableVarDecl:
		if p := posTy(d.Typ); p != nil {
			return p
		}
	}
	if r, ok := t.proofTy(ti, at); ok {
		return r
	}
	before, why := t.unsup, t.why
	r := t.ty0(ti, at)
	if t.unsup == before {
		return r
	}
	t.unsup, t.why = before, why
	name := "<unresolved>"
	if ti != nil {
		name = opaqueName(t.cr, ti)
		if ti.Kind == check.TkTypeParam && ti.ParamName != "" {
			// its own name: a symbol typed T (a local) would name it
			name = ti.ParamName
		}
	}
	op := tyOpaque(name, bounded(ti, map[*check.TypeInfo]bool{}))
	if hasTypeParam(ti, map[*check.TypeInfo]bool{}) {
		// a type naming a type parameter: the callee's instance, not this
		// type, bounds an argument at a call (prove calleeFrame, #831)
		op.(map[string]T)["opaque"].(map[string]T)["generic"] = true
	}
	return op
}

func (t *translator) stmt(s parse.Stmt) []T {
	if !t.proof {
		return t.stmt0(s)
	}
	var out []T
	// the `at` pre-filter encoding (atWhere) for a statement that evaluates
	// its expressions once, at its own point
	savedPre := t.atPre
	t.atPre = nil
	switch s.(type) {
	case *parse.NameBindStmt, *parse.TypedVarDecl, *parse.MutableVarDecl, *parse.ReturnStmt, *parse.ExprStmt, *parse.ForStmt,
		*parse.YieldStmt, *parse.YieldFromStmt:
		t.atPre = &[]T{}
	}
	pre := t.atPre
	savedUn := t.uncond
	t.uncond = nil
	if pre != nil {
		t.uncond = t.uncondCalls(stmtExprs(s))
	}
	defer func() { t.atPre, t.uncond = savedPre, savedUn }()
	t.modBefore(s)
	defer t.modAfter(s)
	if f, ok := s.(*parse.ForStmt); ok && f.Body != nil && hasOwnNext(f.Body.Stmts) {
		// a `next` skips the increment and the rest of the body: the trip-count
		// rule does not apply (R-10-INVARIANT-1), so the loop is not translated
		out = t.proofStmt(s, "`next` in a `for` loop")
	} else {
		before, why := t.unsup, t.why
		t.why = ""
		r := t.stmt0(s)
		if t.unsup == before {
			t.why = why
			out = r
		} else {
			reason := t.why
			t.unsup, t.why = before, why
			out = t.proofStmt(s, reason)
		}
	}
	out = t.selfCallTemp(s, out)
	out = t.callStepTemp(s, out)
	if name, ti := t.boundLocal(s); name != "" {
		// the capacity of each bounded collection the bound local holds (#2660)
		out = append(out, t.localBoundedGuards(out, name, ti)...)
	}
	if pre != nil && len(*pre) > 0 {
		out = append(append([]T{}, *pre...), out...)
	}
	at := t.at(s)
	for _, x := range out {
		if m, ok := x.(map[string]T); ok && len(m) == 1 {
			for _, v := range m {
				if a, ok := v.(map[string]T); ok {
					if _, has := a["@at"]; !has {
						a["@at"] = at
					}
				}
			}
		}
	}
	return out
}

// hasOwnNext: a `next` of this loop (not of a nested one).
func hasOwnNext(ss []parse.Stmt) bool {
	for _, s := range ss {
		found := false
		switch x := s.(type) {
		case *parse.NextWhenStmt:
			return true
		case *parse.IfStmt:
			found = hasOwnNext(blockStmts(x.Then)) || hasOwnNext(blockStmts(x.Else))
			for _, ei := range x.Elsifs {
				found = found || hasOwnNext(blockStmts(ei.Body))
			}
		case *parse.CaseStmt:
			for _, w := range x.Whens {
				found = found || hasOwnNext(blockStmts(w.Body))
			}
		case *parse.TryStmt:
			found = hasOwnNext(blockStmts(x.Body)) || hasOwnNext(blockStmts(x.Handler))
		case *parse.WithStmt:
			found = hasOwnNext(blockStmts(x.Body)) || hasOwnNext(blockStmts(x.FailBody())) ||
				hasOwnNext(blockStmts(x.Handler))
		}
		if found {
			return true
		}
	}
	return false
}

func blockStmts(b *parse.Block) []parse.Stmt {
	if b == nil {
		return nil
	}
	return b.Stmts
}

// scalarClass: a class with at least one field, every field a value proof
// mode models structurally (fieldValueTy): proof mode reads it as the record
// of its fields (fields are immutable after construction, R-07-IMMUT-1). A
// generic class qualifies (finding #814 (c)): a field typed by a type
// parameter is read in the instance's type (monomorphisation, #832), an
// opaque inside the generic body.
func scalarClass(ti *check.TypeInfo) bool {
	if ti == nil || ti.Kind != check.TkClass || len(ti.Fields) == 0 {
		return false
	}
	for _, f := range ti.Fields {
		if !fieldValueTy(f.Type) {
			return false
		}
	}
	return true
}

// fieldValueTy: a scalar (a range, an integer, a Boolean, a Byte or an
// enumeration), a type parameter, a group of such, or a List of such: values with no
// identity of their own, so a class of them is the record of its fields.
func fieldValueTy(ti *check.TypeInfo) bool {
	return fieldValueTy0(ti, map[*check.TypeInfo]bool{})
}

// fieldValueTy0: busy holds the groups on the path; a group that holds
// itself (through a List, a recursive group, #992) is no record of scalars.
func fieldValueTy0(ti *check.TypeInfo, busy map[*check.TypeInfo]bool) bool {
	if ti == nil {
		return false
	}
	// inside package Collections a List field is declared with the
	// library's `class List(T)`, which is the built-in List (libraryView)
	ti = libraryView(ti)
	switch ti.Kind {
	case check.TkRange, check.TkIntegral, check.TkBoolean, check.TkByte, check.TkEnum, check.TkTypeParam:
		return true
	case check.TkSequence:
		return fieldValueTy0(typeArg(ti, ti.Elem, 0), busy)
	case check.TkGroup:
		// a group of such values is a record of them (R-04-DECL-1)
		if len(ti.Fields) == 0 || busy[ti] {
			return false
		}
		busy[ti] = true
		defer delete(busy, ti)
		for _, f := range ti.Fields {
			if !fieldValueTy0(f.Type, busy) {
				return false
			}
		}
		return true
	}
	return false
}

// classRecordName: the class's declared name, from this unit or from the
// unit that declares it (an imported class is bound here only by a
// parameter or local), so that every unit names its record alike.
func (t *translator) classRecordName(ti *check.TypeInfo) string {
	if sym := t.cr.DeclaringSymbolForType(ti); sym != nil {
		return sym.Name
	}
	if t.px != nil {
		for _, cr := range t.px.others {
			if cr == nil {
				continue
			}
			if sym := cr.DeclaringSymbolForType(ti); sym != nil {
				return sym.Name
			}
		}
	}
	return t.nameOf(ti)
}

// ---- types ----------------------------------------------------------------------------

// groupTy: the core type of a group (both translations). A group that holds
// itself (`left: @Node`, a recursive group) is the nominal `named` type of
// the Lean core (finding #897): its definition, a record, lists each field
// in its declared type, and a reference back to the group is the open
// reference `named Node []`, which the core closes with the group
// (`Ty.unfold`); any other group is the record of its fields, as before.
//
// The checker types a group's reference to itself as the group (a cyclic
// TypeInfo, #992): `ty` meets it again while it is built and writes the
// open reference; a type parameter of the class a group is nested in is that
// parameter (#992 part 2), which an instance's substitution reaches.
func (t *translator) groupTy(ti *check.TypeInfo, at parse.Node) T {
	name := t.classRecordName(ti)
	if t.plainGroup(ti) {
		name = t.nameOf(ti)
	}
	return t.recBuild(name, ti, func() T { return t.proofTyGroup0(ti, name, at) })
}

// recBuild builds the core type of the group or union ti named name with build, as one member of
// the recursive type group it belongs to (#897, #992). A reference back to a type being built is
// the open reference `named n []`. A type that reaches a type built outside it (A reaches B reaches
// A) is a member of that outer type's group: its definition is registered there and the type is
// the open reference too, and the outermost type of the cycle writes the one group of every
// member, ordered by name, so every way into the cycle writes the same `named n group` for the
// same member (`fits` compares the groups as written, a nominal member of a recursive group).
func (t *translator) recBuild(name string, ti *check.TypeInfo, build func() T) T {
	if t.recBusy == nil {
		t.recBusy, t.recHit = map[string]bool{}, map[string]bool{}
	}
	if t.recTI == nil {
		t.recTI = map[string]*check.TypeInfo{}
	}
	if t.recMember == nil {
		t.recMember, t.recOwned = map[string]string{}, map[string][]T{}
	}
	if owner, ok := t.recMember[name]; ok && t.recBusy[owner] {
		t.recHit[owner] = true // a member already registered: the open reference, the cycle goes through the owner
		return ctor("named", map[string]T{"name": name, "group": list(nil)})
	}
	// a group of the same name inside (another instance of a generic group)
	// is its own type: the outer's state is restored after it
	busy, hit, bti := t.recBusy[name], t.recHit[name], t.recTI[name]
	// the hits on the types built outside this one are collected apart from earlier ones
	saved := map[string]bool{}
	for _, n := range t.recOrder {
		saved[n] = t.recHit[n]
		t.recHit[n] = false
	}
	t.recBusy[name], t.recHit[name], t.recTI[name] = true, false, ti
	t.recOrder = append(t.recOrder, name)
	r := build()
	t.recOrder = t.recOrder[:len(t.recOrder)-1]
	self := t.recHit[name]
	owner := ""
	for _, n := range t.recOrder {
		if t.recHit[n] && t.recTI[n] != nil && n != name && owner == "" {
			owner = n
		}
	}
	for _, n := range t.recOrder {
		t.recHit[n] = t.recHit[n] || saved[n]
	}
	members := t.recOwned[name]
	delete(t.recOwned, name)
	t.recBusy[name], t.recHit[name], t.recTI[name] = busy, hit, bti
	if owner != "" {
		// a member of the outer type's group
		t.recOwned[owner] = append(append(t.recOwned[owner], pair(name, r)), members...)
		t.recMember[name] = owner
		for _, m := range members {
			if pr, ok := m.([]T); ok && len(pr) == 2 {
				if mn, ok := pr[0].(string); ok {
					t.recMember[mn] = owner
				}
			}
		}
		return ctor("named", map[string]T{"name": name, "group": list(nil)})
	}
	if self || len(members) > 0 {
		all := append([]T{pair(name, r)}, members...)
		sort.SliceStable(all, func(i, j int) bool { return all[i].([]T)[0].(string) < all[j].([]T)[0].(string) })
		for _, m := range all {
			delete(t.recMember, m.([]T)[0].(string))
		}
		return ctor("named", map[string]T{"name": name, "group": list(all)})
	}
	return r
}

// instanceGroupField: the type of a field of the generic group instance ti
// (`KeyValue(Cost, Ticket)`). A field typed by a bare type parameter is the
// matching type argument, found by the parameter's position in the group's
// declaration (any loaded unit declares it): an instance made by a unit that
// cannot find the declaration keeps `K` in its fields while its arguments are
// concrete, and the proof must see the concrete field (#897).
func (t *translator) instanceGroupField(ti, ft *check.TypeInfo) *check.TypeInfo {
	if ft == nil || ft.Kind != check.TkTypeParam || ti == nil || ti.InstanceOf == nil {
		return ft
	}
	for _, cr := range t.loadedCRs() {
		gd, ok := cr.DeclForType(ti.InstanceOf).(*parse.GroupDecl)
		if !ok {
			continue
		}
		for i, p := range gd.Params {
			if p.Name.Name == ft.ParamName && i < len(ti.Params) && ti.Params[i] != nil && ti.Params[i].Kind != check.TkTypeParam {
				return ti.Params[i]
			}
		}
		break
	}
	// the generic group's own parameters, in declaration order
	// (a built-in generic group such as KeyValue has no declaration: its parameters are the type
	// parameters its fields name, in field order)
	idx := 0
	seen := map[string]bool{}
	for _, f := range ti.InstanceOf.Fields {
		if f.Type == nil || f.Type.Kind != check.TkTypeParam || seen[f.Type.ParamName] {
			continue
		}
		seen[f.Type.ParamName] = true
		if f.Type.ParamName == ft.ParamName {
			if idx < len(ti.Params) && ti.Params[idx] != nil && ti.Params[idx].Kind != check.TkTypeParam {
				return ti.Params[idx]
			}
			break
		}
		idx++
	}
	return ft
}

// proofTyGroup0: a group's record of its fields' checked types.
func (t *translator) proofTyGroup0(ti *check.TypeInfo, name string, at parse.Node) T {
	fs := t.layout(ti)
	names := make([]string, len(fs))
	tys := make([]T, len(fs))
	for i, f := range fs {
		names[i] = f.Name
		tys[i] = t.ty(t.instanceGroupField(ti, f.Type), at)
	}
	return tyRecord(name, names, tys)
}

// loadedCRs: this unit's CheckResult, then the other loaded units'.
func (t *translator) loadedCRs() []*check.CheckResult {
	crs := []*check.CheckResult{t.cr}
	seen := map[*check.CheckResult]bool{t.cr: true}
	if t.px != nil {
		for _, c := range t.px.units {
			if c != nil && !seen[c] {
				seen[c] = true
				crs = append(crs, c)
			}
		}
		for _, c := range t.px.others {
			if c != nil && !seen[c] {
				seen[c] = true
				crs = append(crs, c)
			}
		}
	}
	return crs
}

// bounded: does a value of ti hold a bounded scalar (a logic check at binding)?
func bounded(ti *check.TypeInfo, seen map[*check.TypeInfo]bool) bool {
	if ti == nil || seen[ti] {
		return false
	}
	seen[ti] = true
	switch ti.Kind {
	case check.TkRange, check.TkByte, check.TkReal, check.TkDecimal:
		return true
	case check.TkTypeParam:
		// a binding to a type parameter is range-checked in every
		// instance (lower/call_convert.go RangeOverflow), and the Lean core
		// proves only monomorphic code (rationale 27 §3): the binding
		// needs a value already of N (#831, R-02-CONV-2)
		return true
	case check.TkClass, check.TkChannel, check.TkFunc, check.TkContract:
		// a class value is a reference: binding one checks nothing (its
		// fields are bound where they are assigned)
		return false
	case check.TkEnum:
		return ti.EnumSubset
	case check.TkChar:
		return ti.CharSubset
	}
	for _, x := range []*check.TypeInfo{ti.Elem, ti.Key, ti.Value} {
		if bounded(x, seen) {
			return true
		}
	}
	if ti.Kind == check.TkSequence || ti.Kind == check.TkSet || ti.Kind == check.TkCollection || ti.Kind == check.TkRef {
		for _, p := range ti.Params {
			if bounded(p, seen) {
				return true
			}
		}
	}
	for _, f := range ti.Fields {
		if bounded(f.Type, seen) {
			return true
		}
	}
	for _, c := range ti.Cases {
		if bounded(c.Type, seen) {
			return true
		}
		for _, f := range c.Fields {
			if bounded(f.Type, seen) {
				return true
			}
		}
	}
	return false
}

var maxF32 = math.Float64bits(math.MaxFloat32)
var maxF64 = math.Float64bits(math.MaxFloat64)

func digitsOf(ti *check.TypeInfo) int {
	if ti != nil && ti.FloatDigits > 0 {
		return ti.FloatDigits
	}
	return 15
}

// inward rounds a declared bound to the format, toward the inside of the range.
func inward(x float64, single, up bool) uint64 {
	if !single {
		return math.Float64bits(x)
	}
	f := float32(x)
	switch {
	case up && float64(f) < x:
		f = math.Nextafter32(f, float32(math.Inf(1)))
	case !up && float64(f) > x:
		f = math.Nextafter32(f, float32(math.Inf(-1)))
	}
	return math.Float64bits(float64(f))
}

func floatBounds(ti *check.TypeInfo) (uint64, uint64) {
	single := digitsOf(ti) <= 6
	if ti != nil && ti.HasRealBounds {
		lo, hi := ti.RealLow, ti.RealHigh
		if lo == 0 {
			lo = 0 // never -0.0
		}
		return inward(lo, single, true), inward(hi, single, false)
	}
	if single {
		return maxF32 | 1<<63, maxF32
	}
	return maxF64 | 1<<63, maxF64
}

// proofTy: the types proof mode adds to the core's (floats, decimals,
// unions, generic groups, Sets and Maps whatever their key).
func (t *translator) proofTy(ti *check.TypeInfo, at parse.Node) (T, bool) {
	if ti == nil {
		return nil, false
	}
	switch ti.Kind {
	case check.TkEnum:
		if ti.EnumSubset && len(ti.EnumNames) > 0 && ti.Low >= 0 && ti.High < int64(len(ti.EnumNames)) && ti.Low <= ti.High {
			// an enumeration subset (R-02-SUBSET-2): the parent's literals and the
			// window of positions the subset admits, so a binding of a literal of
			// the window is proven (finding #2780)
			ls := make([]T, len(ti.EnumNames))
			for i, l := range ti.EnumNames {
				ls[i] = l
			}
			return ctor("enum", map[string]T{"name": t.nameOf(ti), "literals": list(ls),
				"window": list([]T{num64(ti.Low), num64(ti.High)})}), true
		}
	case check.TkRange:
		if ti.Elem != nil {
			// `Range(T)`, a range value (R-09-RANGE-1): no interval of its own;
			// its bounds are read through 'first / 'last, typed in T. It
			// is modelled as a list of its values, so count(r) is a length
			// a condition or a `require` narrows (the non-emptiness
			// obligation of an endpoint read, R-09-RANGE-9, finding #1305)
			return t.rangeProofTy(ti.Elem, at), true
		}
	case check.TkReal:
		lo, hi := floatBounds(ti)
		return tyFloat(t.nameOf(ti), digitsOf(ti), lo, hi), true
	case check.TkDecimal:
		return tyDecimalOf(t.nameOf(ti), ti), true
	case check.TkUnion:
		return t.unionTy(ti, at), true
	case check.TkGroup:
		// the record of its fields, or the `named` type of a recursive group
		return t.groupTy(ti, at), true
	case check.TkClass:
		// a class whose fields are scalars: its fields are immutable after
		// construction (R-07-IMMUT-1), so a value of it is the record of its
		// fields, each in its declared type (R-00-VERIFY-5)
		if !scalarClass(ti) {
			return nil, false
		}
		fs := t.layout(ti)
		names := make([]string, len(fs))
		tys := make([]T, len(fs))
		for i, f := range fs {
			names[i] = f.Name
			// a field of an instance (`Bag(Small)`) in its concrete type
			tys[i] = t.ty(t.instanceField(ti, f.Type), at)
		}
		return tyRecord(t.classRecordName(ti), names, tys), true
	case check.TkSet:
		return tySet(t.ty(typeArg(ti, ti.Elem, 0), at)), true
	case check.TkCollection:
		return tyMap(t.ty(typeArg(ti, ti.Key, 0), at), t.ty(typeArg(ti, ti.Value, 1), at)), true
	case check.TkFunc:
		var ps []T
		for _, p := range ti.Params {
			ps = append(ps, t.ty(p, at))
		}
		var r T = tyOpaque("Unit", false)
		if len(ti.Returns) == 1 {
			r = t.ty(ti.Returns[0], at)
		}
		return ctor("fn", map[string]T{"params": list(ps), "result": r,
			"impure": ti.FnImpure, "panics": t.fnPanics(ti)}), true
	}
	return nil, false
}

func (t *translator) tyOrNil(ti *check.TypeInfo, at parse.Node) T {
	if ti == nil || ti.Kind == check.TkBad || ti.Kind == check.TkUnit {
		return nil
	}
	return t.ty(ti, at)
}

// posTy: the core type of `Position(xs)` / `@Position(xs)` written in a
// declaration (R-02-POS-1, ruling R51); nil for any other type.
func posTy(te parse.TypeExpr) T {
	switch x := te.(type) {
	case *parse.RefType:
		if p := posTy(x.Elem); p != nil {
			return tyOpt(p)
		}
	case *parse.ParamType:
		if nt, ok := x.Base.(*parse.NamedType); ok && len(nt.Name) == 1 && nt.Name[0].Name == "Position" && len(x.Args) == 1 {
			if a, ok := x.Args[0].(*parse.NamedType); ok && len(a.Name) == 1 {
				return ctor("position", map[string]T{"list": local(a.Name[0].Name)})
			}
		}
	}
	return nil
}

// ---- functions ------------------------------------------------------------------------

// nameFunctions names every function with a body (overloads `__k`) and
// returns them in order; newTranslator's caller uses it for Translate too.
func (t *translator) nameFunctions(file *parse.File) []*parse.FunctionDecl {
	var out []*parse.FunctionDecl
	count := map[string]int{}
	for _, d := range file.Decls {
		if gd, ok := d.(*parse.GatewayDecl); ok && !t.proof {
			// a gateway's bodied functions are functions of the program named `Gateway.f`; its
			// `is external` bindings are the gateway steps of the same prefix (gateway_ext.go)
			gname := gd.Name[len(gd.Name)-1].Name
			if t.gwOf == nil {
				t.gwOf = map[*parse.ExternalFunction]string{}
			}
			for _, ef := range gd.Funcs {
				if ef != nil {
					t.gwOf[ef] = gname
				}
			}
			for _, m := range gd.Decls {
				if fd, ok := m.(*parse.FunctionDecl); ok && fd.Body != nil {
					key := gname + "." + fd.Name.Name
					count[key]++
					name := key
					if count[key] > 1 {
						name = fmt.Sprintf("%s__%d", key, count[key])
					}
					t.fnName[fd] = name
					out = append(out, fd)
				}
			}
			continue
		}
		fds := classFunctions(d)
		if fd, ok := d.(*parse.FunctionDecl); ok && fd.Body != nil {
			fds = []*parse.FunctionDecl{fd}
		}
		for _, fd := range fds {
			name := fd.Name.Name
			count[name]++
			if count[name] > 1 {
				name = fmt.Sprintf("%s__%d", name, count[name])
			}
			t.fnName[fd] = name
			out = append(out, fd)
		}
	}
	return out
}

// allFunctions names every function with a body anywhere in the unit —
// top-level, in a gateway, a class or a package block, or nested in another
// function's body — in source order (overloads `__k`).
func (t *translator) allFunctions(file *parse.File) []*parse.FunctionDecl {
	var out []*parse.FunctionDecl
	count := map[string]int{}
	parse.Walk(file, func(n parse.Node) {
		fd, ok := n.(*parse.FunctionDecl)
		if !ok || fd.Body == nil {
			return
		}
		name := fd.Name.Name
		count[name]++
		if count[name] > 1 {
			name = fmt.Sprintf("%s__%d", name, count[name])
		}
		t.fnName[fd] = name
		out = append(out, fd)
	})
	return out
}

func (t *translator) signature(fd *parse.FunctionDecl) (params []T, result T, multi bool, ok bool) {
	var fty *check.TypeInfo
	if sym := t.cr.Symbols[fd]; sym != nil {
		fty = sym.Type
	}
	if fty == nil || fty.Kind != check.TkFunc || len(fty.Params) != len(fd.Params) {
		return nil, nil, false, false
	}
	t.fixedParams = map[string]bool{}
	for i, p := range fd.Params {
		if !p.Mutable {
			t.fixedParams[p.Name.Name] = true
		}
		pt := t.ty(fty.Params[i], fd)
		if t.proof {
			if pp := posTy(p.Typ); pp != nil {
				pt = pp
			}
		}
		params = append(params, param(local(p.Name.Name), pt, p.Mutable))
	}
	switch len(fty.Returns) {
	case 0:
	case 1:
		if fty.Returns[0].Kind != check.TkUnit {
			result = t.ty(fty.Returns[0], fd)
		}
	default:
		multi = true
		if t.multiResults(fd, fty) {
			// several results are one record (finding #815): the fields are `r1`, `r2`, ...
			// (as the core translation), `f'result(i)` of an ensure reads field `ri`
			fnames := make([]string, len(fty.Returns))
			ftys := make([]T, len(fty.Returns))
			for i, r := range fty.Returns {
				fnames[i] = fmt.Sprintf("r%d", i+1)
				ftys[i] = t.ty(r, fd)
			}
			result = tyRecord("Ret'"+fd.Name.Name, fnames, ftys)
		}
	}
	return params, result, multi, true
}

// multiResults (finding #815): a function with several results is, in the proof
// translation, one that returns a record of them, when its call can be
// destructured as such: not a yield function.
func (t *translator) multiResults(fd *parse.FunctionDecl, fty *check.TypeInfo) bool {
	if !t.proof || fd.Yields || fty == nil || len(fty.Returns) < 2 {
		return false
	}
	for _, r := range fty.Returns {
		if r == nil || r.Kind == check.TkBad || r.Kind == check.TkUnit {
			return false
		}
	}
	return true
}

func (t *translator) contract(fd *parse.FunctionDecl, multi bool) (req, ens []T) {
	savedLoan, savedEnsure := t.projectionLoan, t.inEnsure
	t.projectionLoan, t.inEnsure = nil, false
	defer func() { t.projectionLoan, t.inEnsure = savedLoan, savedEnsure }()
	for _, r := range fd.Requires {
		if _, isNone := r.(*parse.NoneLit); !isNone {
			req = append(req, t.expr(r))
		}
	}
	if sym := t.cr.Symbols[fd]; sym != nil {
		req = append(req, boundedParamFacts(fd, sym.Type)...)
	}
	if multi {
		if sym := t.cr.Symbols[fd]; sym == nil || !t.multiResults(fd, sym.Type) {
			return req, nil // several results not modelled as a record: ensure is not modelled (prover.md)
		}
	}
	t.projectionLoan = t.returnedLoanProjection(fd)
	t.inEnsure = true
	for _, e := range fd.Ensures {
		if _, isNone := e.(*parse.NoneLit); !isNone {
			if t.subst != nil && !hasBody(fd) {
				e = t.typeDecided(fd, e)
			}
			ens = append(ens, t.expr(e))
		}
	}
	return req, ens
}

// A function consisting of one field read and a return makes no writes
// through the loan. Translate its old binding as the same value so that
// relational facts on nested fields remain available to the proof.
func (t *translator) returnedLoanProjection(fd *parse.FunctionDecl) *check.Symbol {
	if !t.proof || fd.Body == nil || len(fd.Body.Stmts) != 1 {
		return nil
	}
	ret, ok := fd.Body.Stmts[0].(*parse.ReturnStmt)
	if !ok || len(ret.Values) != 1 {
		return nil
	}
	field, ok := ret.Values[0].(*parse.MemberExpr)
	if !ok {
		return nil
	}
	root := field.Object
	for {
		member, ok := root.(*parse.MemberExpr)
		if !ok {
			break
		}
		root = member.Object
	}
	if id, ok := root.(*parse.IdentExpr); ok {
		if sym := t.cr.Refs[id]; sym != nil && sym.Kind == check.SymParameter && sym.Mutable && sym.Decl == fd {
			return sym
		}
	}
	return nil
}

// typeDecided (finding #991): an external instance's `ensure p < 0 or e`,
// p a parameter whose instance type has no negative value, is e: the
// instance's types decide the comparison (R-11-TYPEPARAM-4), as they give
// T'first and T'last their values. `Bits.bit_and(x, mask)` at Word64 then
// ensures its result at most mask, a fact the proof reads (R-17-BITS-4).
// `p < 0 or q < 0 or e` (left-associated) likewise when both are decided.
func (t *translator) typeDecided(fd *parse.FunctionDecl, e parse.Expr) parse.Expr {
	b, ok := e.(*parse.BinaryExpr)
	if !ok || b.Op != scan.KW_OR || !t.negFalse(fd, b.Left) {
		return e
	}
	return t.typeDecided(fd, b.Right)
}

// negFalse: e is `p < 0` of a parameter p of fd whose instance type's least
// value is at least 0, or a disjunction of such comparisons.
func (t *translator) negFalse(fd *parse.FunctionDecl, e parse.Expr) bool {
	b, ok := e.(*parse.BinaryExpr)
	if !ok {
		return false
	}
	if b.Op == scan.KW_OR {
		return t.negFalse(fd, b.Left) && t.negFalse(fd, b.Right)
	}
	if b.Op != scan.LT {
		return false
	}
	id, ok := b.Left.(*parse.IdentExpr)
	if !ok {
		return false
	}
	if iv, ok := check.IntIntervalOf(t.cr, b.Right); !ok || iv.Lo.Sign() != 0 || iv.Hi.Sign() != 0 {
		return false
	}
	isParam := false
	for _, p := range fd.Params {
		if p.Name.Name == id.Name.Name {
			isParam = true
		}
	}
	if !isParam {
		return false
	}
	ti := t.typeOf(id)
	if ti == nil {
		return false
	}
	lo, _, ok := check.ExactBounds(ti)
	return ok && lo.Sign() >= 0
}

func (t *translator) proofFunction(fd *parse.FunctionDecl) T {
	return t.proofFunctionNamed(fd, t.fnName[fd])
}

func (t *translator) proofFunctionNamed(fd *parse.FunctionDecl, name string) T {
	savedIdx := t.fileIdx
	t.fileIdx = t.fileIndex(fd)
	defer func() { t.fileIdx = savedIdx }()
	at := t.at(fd)
	t.curFn = fd
	t.splitLeft = splitBudget
	params, result, multi, ok := t.signature(fd)
	if !ok {
		f := fn(name, nil, nil, nil, nil, nil).(map[string]T)
		f["external"] = true // no resolved signature: nothing to prove against
		f["@at"] = at
		return f
	}
	savedMulti, savedMultiName := t.multi, t.multiName
	defer func() { t.multi, t.multiName = savedMulti, savedMultiName }()
	t.multi, t.multiName = nil, ""
	if sym := t.cr.Symbols[fd]; multi && sym != nil && t.multiResults(fd, sym.Type) {
		// the returns of a function with several results build its result record
		// (finding #815), `return e1, e2` as `return Ret'f(r1 = e1, r2 = e2)`
		t.multi, t.multiName = sym.Type.Returns, "Ret'"+fd.Name.Name
	}
	req, ens := t.contract(fd, multi)
	stmts := fd.Body.Stmts
	if n := len(stmts); n > 0 && result == nil {
		if r, ok := stmts[n-1].(*parse.ReturnStmt); ok && len(r.Values) == 0 {
			stmts = stmts[:n-1]
		}
	}
	defer t.withRetTy(fd, multi)()
	// the capacity of each bounded collection a parameter holds in a group field (#2660)
	body := append(t.paramBoundedGuards(fd, params), t.bodyStmts(fd, stmts)...)
	f := fn(name, params, result, req, ens, body).(map[string]T)
	f["@at"] = at
	return f
}

// withRetTy sets an optional result type as the one the body's returns are
// translated against (a `T` value returned for an `@T` result is promoted,
// R-08-PROMOTE-1, as the core translation does: Lean binds no plain number to
// an optional, finding #910) and returns the restore.
func (t *translator) withRetTy(fd *parse.FunctionDecl, multi bool) func() {
	saved := t.retTy
	t.retTy = nil
	if sym := t.cr.Symbols[fd]; !multi && sym != nil && sym.Type != nil && sym.Type.Kind == check.TkFunc &&
		len(sym.Type.Returns) == 1 && sym.Type.Returns[0] != nil && sym.Type.Returns[0].Kind == check.TkRef {
		t.retTy = sym.Type.Returns[0]
	}
	return func() { t.retTy = saved }
}

func (t *translator) bodyStmts(fd *parse.FunctionDecl, stmts []parse.Stmt) []T {
	// a nested function reads its captures at the call (§11.6): each is a
	// value of its declared type (R-00-VERIFY-5)
	savedLocalTy := t.localCoreTy
	t.localCoreTy = nil
	defer func() { t.localCoreTy = savedLocalTy }()
	body := t.captureDecls(fd)
	for _, l := range fd.Locals {
		if s, ok := l.(parse.Stmt); ok {
			body = append(body, t.stmt(s)...)
		}
	}
	return append(body, t.block(stmts)...)
}

// importedBody: the body of another unit's function fd, translated in its own
// unit's scope (finding #814 item 2). The function stays external (it is
// proven in its own package, proveProgram skips it); its body decides its
// purity (pureSet reads the bodies of the whole program, Lean `pureSet`), so a
// call of it can be a call atom. nil when fd has no body here.
func (t *translator) importedBody(fd *parse.FunctionDecl, result T) []T {
	if fd.Body == nil || fd.IsExternal || fd.IsSeparate {
		return nil
	}
	stmts := fd.Body.Stmts
	if n := len(stmts); n > 0 && result == nil {
		if r, ok := stmts[n-1].(*parse.ReturnStmt); ok && len(r.Values) == 0 {
			stmts = stmts[:n-1]
		}
	}
	saved := *t
	t.curFn = fd
	// the body's local declarations are the defining unit's (#814 step 19)
	t.addDeclSyms(t.cr)
	savedImp := t.px.importing
	t.px.importing = true
	body := t.bodyStmts(fd, stmts)
	t.px.importing = savedImp
	t.curFn, t.loops, t.unsup, t.why, t.inlining = saved.curFn, saved.loops, saved.unsup, saved.why, saved.inlining
	return body
}

// instanceAt: the instance of the generic function fd a call with the
// ordered arguments as creates (R-00-VERIFY-6, R-11-TYPEPARAM-4; rationale 27
// section 3: the core proves monomorphic code only). The type arguments are
// unified from the argument types; the instance is fd translated in its own
// unit's scope with each type parameter replaced by its argument, keyed by fd
// and the type arguments, so each is proven once per unit. The body is proven
// whichever unit declares fd; a callee with no Brava body here (a signature
// only, or `is intrinsic` / `is external`) is known by its instance's
// signature and contract. An instance's body may create further instances
// (its calls now fix concrete types); a call whose type arguments still name a
// type parameter creates none. Each obligation of an instance is reported at
// the call in non-generic code that created it, naming the operation in the
// body (instancePositions). The arguments bind to, and the result is a value
// of, the instance types by the ordinary rules. ok is false when fd is not
// generic or a type argument is not known.
func (t *translator) instanceAt(fd *parse.FunctionDecl, sym *check.Symbol, c *parse.CallExpr, args []parse.Expr, local bool) (string, bool) {
	over := t.argTyOver
	t.argTyOver = nil
	if t.px.importing {
		// another unit's body read for its purity: its instances are that
		// unit's to prove
		return "", false
	}
	fty := (*check.TypeInfo)(nil)
	if sym != nil && declFn(sym) == fd {
		fty = sym.Type
	}
	if fty == nil {
		cr := t.cr
		if c := t.px.crOf(fd); c != nil {
			cr = c
		}
		if s := cr.Symbols[fd]; s != nil {
			fty = s.Type
		}
	}
	if fty == nil || fty.Kind != check.TkFunc || len(fty.Params) != len(args) {
		return "", false
	}
	argTys := make([]*check.TypeInfo, len(args))
	for i, a := range args {
		argTys[i] = t.typeOf(a)
		if len(over) == len(args) {
			// the chain form `xs.sum(it)` (chainSum): the types of the
			// function form's arguments, the projection having none
			argTys[i] = over[i]
			continue
		}
		if ac, ok := a.(*parse.CallExpr); ok && (argTys[i] == nil || argTys[i].Kind == check.TkBad) {
			// a method call (`p.capture("w")`): the result of the function
			// the checker resolved
			if ft := t.typeOf(ac.Func); ft != nil && ft.Kind == check.TkFunc && len(ft.Returns) == 1 {
				argTys[i] = ft.Returns[0]
			}
		}
	}
	var res *check.TypeInfo
	if c != nil {
		res = t.typeOf(c)
		if res == nil || res.Kind == check.TkBad || hasTypeParam(res, map[*check.TypeInfo]bool{}) {
			// a type argument only the binding fixes (`h: Box(Score) = make()`)
			res = t.expectedType(c)
		}
	}
	subst, ok := check.CallTypeArgsResult(fty.Params, fty.Returns, argTys, res)
	declCR := t.cr
	if t.px.crOf != nil {
		if c := t.px.crOf(fd); c != nil {
			declCR = c
		}
	}
	if !ok && t.subst != nil && deepGeneric(declCR, fty) && t.sameClass(fd, t.curFn) {
		// a function of the class whose instance is being translated, generic
		// only through a nested group (deepGeneric): its type parameters are
		// the class's, those of this instance (#897)
		subst, ok = t.subst, true
	}
	if !ok {
		return "", false
	}
	var ks []string
	for k := range subst {
		if hasTypeParam(subst[k], map[*check.TypeInfo]bool{}) {
			return "", false // a call from a generic form: no instance
		}
		ks = append(ks, k)
	}
	sort.Strings(ks)
	var keyTs []T
	for _, k := range ks {
		keyTs = append(keyTs, k, t.ty(subst[k], fd))
	}
	var litExp map[string]*big.Int
	var litShown []string
	if !local && !hasBody(fd) {
		// an external's contract read at a compile-time exponent argument
		// (`shift_left(x, 4)`: `2 ** shift_amount` is `2 ** 4`)
		for _, n := range powExpParams(fd) {
			for i, p := range fd.Params {
				if p.Name.Name != n || i >= len(args) {
					continue
				}
				var v *big.Int
				if iv, ok := check.IntIntervalOf(t.cr, args[i]); ok && iv.Lo.Cmp(iv.Hi) == 0 {
					v = iv.Lo
				} else if _, isId := args[i].(*parse.IdentExpr); isId {
					// a constant: its initialiser (inlineConstant)
					if c, ok := litIntTerm(t.expr(args[i])); ok {
						v = c
					}
				}
				if v != nil && v.Sign() >= 0 && v.Cmp(big.NewInt(4096)) <= 0 {
					if litExp == nil {
						litExp = map[string]*big.Int{}
					}
					litExp[n] = v
					keyTs = append(keyTs, "@exp", n, num(v))
					litShown = append(litShown, n+"="+v.String())
				}
			}
		}
	}
	isSum := !local && t.px.libPkg[fd] == "Query" && fd.Name.Name == "sum" && len(args) > 0
	if isSum {
		// the instance's contract depends on the caller's length bound
		keyTs = append(keyTs, "@bound", num(callerCountBound(t.curFn, t.cr, args[0])))
	}
	enc, _ := Encode(keyTs)
	key := fmt.Sprintf("%x", hashOf(string(enc)))
	if t.px.inst == nil {
		t.px.inst = map[*parse.FunctionDecl]map[string]string{}
	}
	if t.px.inst[fd] == nil {
		t.px.inst[fd] = map[string]string{}
	}
	if name, ok := t.px.inst[fd][key]; ok {
		return name, true
	}
	base := fd.Name.Name
	if local {
		base = t.fnName[fd]
	}
	var shown []string
	for _, k := range ks {
		shown = append(shown, check.DisplayName(t.cr, subst[k]))
	}
	name := base + "'" + strings.Join(shown, ",")
	if len(litShown) > 0 {
		name += "'" + strings.Join(litShown, ",")
	}
	if t.px.instNames[name] {
		// two instances whose type arguments display alike; two overloads
		// instantiated at the same type arguments share the key, so a
		// counter keeps their names apart (finding #1160: the predicate
		// first_or'Byte took the default overload's instance)
		alt := name + "'inst" + key
		for n := 2; t.px.instNames[alt]; n++ {
			alt = fmt.Sprintf("%s'inst%s'%d", name, key, n)
		}
		name = alt
	}
	if t.px.instNames == nil {
		t.px.instNames = map[string]bool{}
	}
	t.px.instNames[name] = true
	t.px.inst[fd][key] = name
	var bits map[string]int64
	for _, n := range bitsParams(fd) {
		if w, ok := reprBits(subst[n]); ok {
			if bits == nil {
				bits = map[string]int64{}
			}
			bits[n] = w
		}
	}
	saved := *t
	savedRoot := t.px.instRoot
	if t.px.instRoot == "" {
		t.px.instRoot = t.px.callAt
	}
	root := t.px.instRoot
	t.subst, t.bitsOf, t.litExp = subst, bits, litExp
	if !local && t.px.crOf != nil {
		if c := t.px.crOf(fd); c != nil {
			t.cr = c
		}
	}
	var f map[string]T
	switch {
	case local:
		f = t.proofFunctionNamed(fd, name).(map[string]T)
		t.instancePositions(f, fd, root)
	case hasBody(fd):
		// another unit's body, translated in its own scope (#835)
		t.addDeclSyms(t.cr)
		f = t.proofFunctionNamed(fd, name).(map[string]T)
		if isSum {
			t.sumContract(f, fd, subst, saved.curFn, saved.cr, args)
		}
		t.instancePositions(f, fd, root)
	default:
		params, result, multi, ok := t.signature(fd)
		var req, ens []T
		if ok {
			req, ens = t.contract(fd, multi)
		}
		f = fn(name, params, result, req, ens, nil).(map[string]T)
		f["external"] = true
	}
	t.px.instRoot = savedRoot
	t.cr, t.subst, t.bitsOf, t.curFn = saved.cr, saved.subst, saved.bitsOf, saved.curFn
	t.litExp = saved.litExp
	t.fixedParams, t.inEnsure, t.loops = saved.fixedParams, saved.inEnsure, saved.loops
	t.unsup, t.why, t.inlining = saved.unsup, saved.why, saved.inlining
	t.px.fns = append(t.px.fns, f)
	return name, true
}

// instanceField: the type of a field of the instance ti in its concrete
// types (check.InstanceFieldType), substituted in this unit's scope or, when a
// nested generic is another unit's (`List(KeyValue(T, Ticket))` of
// Collections), in the scope of a unit that declares it.
func (t *translator) instanceField(ti, ft *check.TypeInfo) *check.TypeInfo {
	ft = libraryView(ft) // Collections' `class List(T)` is the built-in List
	r := check.InstanceFieldType(t.cr, ti, ft)

	if !hasTypeParam(r, map[*check.TypeInfo]bool{}) || t.px == nil || ti == nil || ti.InstanceOf == nil {
		return r
	}
	seen := map[*check.CheckResult]bool{t.cr: true}
	for _, cr := range t.px.others {
		if cr == nil || seen[cr] {
			continue
		}
		seen[cr] = true
		if x := check.InstanceFieldType(cr, ti, ft); !hasTypeParam(x, map[*check.TypeInfo]bool{}) {
			return x
		}
	}
	return r
}

// expectedType: the type the value of the call c is bound to, when c is the
// initialiser of a declaration or the value of a `return` in the function
// being translated, in the instance's types; nil otherwise or when that type
// still names a type parameter.
func (t *translator) expectedType(c *parse.CallExpr) *check.TypeInfo {
	fd := t.curFn
	if fd == nil {
		return nil
	}
	if t.px.expect == nil {
		t.px.expect = map[*parse.FunctionDecl]map[parse.Expr]*check.TypeInfo{}
	}
	m, ok := t.px.expect[fd]
	if !ok {
		m = map[parse.Expr]*check.TypeInfo{}
		var res *check.TypeInfo
		if s := t.cr.Symbols[fd]; s != nil && s.Type != nil && s.Type.Kind == check.TkFunc && len(s.Type.Returns) == 1 {
			res = s.Type.Returns[0]
		}
		parse.Walk(fd, func(n parse.Node) {
			switch x := n.(type) {
			case *parse.TypedVarDecl:
				if s := t.symFor(x, x.Name.Name); s != nil && x.Init != nil {
					m[x.Init] = s.Type
				}
			case *parse.MutableVarDecl:
				if s := t.symFor(x, x.Name.Name); s != nil && x.Init != nil {
					m[x.Init] = s.Type
				}
			case *parse.ReturnStmt:
				if len(x.Values) == 1 && res != nil {
					m[x.Values[0]] = res
				}
			}
		})
		t.px.expect[fd] = m
	}
	ti := m[c]
	if ti == nil {
		return nil
	}
	if t.subst != nil {
		ti = check.SubstituteInstance(t.cr, ti, t.subst)
	}
	if ti == nil || ti.Kind == check.TkBad || hasTypeParam(ti, map[*check.TypeInfo]bool{}) {
		return nil
	}
	return ti
}

// instancePositions: every position of the instance f of fd becomes the
// creating call root followed by the operation's place in fd's body,
// "<root>|<body file>:<offset>", so an obligation of the instance is reported
// at that call and names the line of the operation (R-00-VERIFY-6). Without a
// source file for fd the position is the call alone.
func (t *translator) instancePositions(f T, fd *parse.FunctionDecl, root string) {
	path := t.px.srcOf[fd]
	var walk func(x T)
	walk = func(x T) {
		switch v := x.(type) {
		case map[string]T:
			for k, e := range v {
				if k != "@at" {
					walk(e)
					continue
				}
				s, _ := e.(string)
				if strings.Contains(s, "|") {
					continue // already an instance position
				}
				if path == "" {
					v[k] = root
					continue
				}
				off := s
				if i := strings.LastIndex(s, ":"); i >= 0 {
					off = s[i+1:]
				}
				v[k] = root + "|" + path + ":" + off
			}
		case []T:
			for _, e := range v {
				walk(e)
			}
		}
	}
	walk(f)
}

// bodiedGeneric: fd is another unit's generic function with a Brava body: a
// call of it creates an instance (instanceAt).
func (t *translator) bodiedGeneric(fd *parse.FunctionDecl) bool {
	if fd == nil || !hasBody(fd) {
		return false
	}
	cr := t.cr
	if c := t.px.crOf(fd); c != nil {
		cr = c
	}
	return isGeneric(cr, fd)
}

// unformedInstance: the require of a generic's form that a call reaches only
// when its instance is not formed (instanceAt: a type argument the argument
// and result types do not fix). The instance's body is then not proven, so
// the call is not either (R-00-VERIFY-6, R-00-VERIFY-7).
func unformedInstance(fd *parse.FunctionDecl) T {
	return eOpaque(tyBoolean, nil, "the instance of "+fd.Name.Name,
		"AssertError: the instance of "+fd.Name.Name+" this call creates is not formed: its type arguments are not fixed by the argument and result types known to the analysis, so its body is not proven (R-00-VERIFY-6)", true)
}

// unformedExtern: another unit's Brava-bodied generic at a call whose
// instance is not formed: its signature and contract, and the obligation of
// unformedInstance.
func (t *translator) unformedExtern(fd *parse.FunctionDecl) string {
	name := t.extern(fd)
	for _, x := range t.px.fns {
		if f, ok := x.(map[string]T); ok && f["name"] == name {
			if _, done := f["unformed"]; !done {
				req, _ := f["require"].([]T)
				f["require"] = append(append([]T{}, req...), unformedInstance(fd))
				f["unformed"] = true
			}
		}
	}
	return name
}

// inGenericForm: the function being translated is a generic's form (its
// contract only, genericForm): a call there creates no instance.
func (t *translator) inGenericForm() bool {
	return t.subst == nil && t.curFn != nil && isGeneric(t.cr, t.curFn)
}

// genericForm: a generic function of this unit as its signature and contract
// only. It is never proven in this form (R-00-VERIFY-6): its instances are,
// at the calls that create them (instanceAt).
func (t *translator) genericForm(fd *parse.FunctionDecl) T {
	savedIdx := t.fileIdx
	t.fileIdx = t.fileIndex(fd)
	defer func() { t.fileIdx = savedIdx }()
	t.curFn = fd
	var f map[string]T
	if params, result, multi, ok := t.signature(fd); ok {
		req, ens := t.contract(fd, multi)
		req = append(req, unformedInstance(fd))
		f = fn(t.fnName[fd], params, result, req, ens, nil).(map[string]T)
	} else {
		f = fn(t.fnName[fd], nil, nil, nil, nil, nil).(map[string]T)
	}
	f["external"] = true
	f["@at"] = t.at(fd)
	return f
}

// instanceOf: in proof mode, the instance of a local generic fd at a call
// with the ordered arguments args (instanceAt); otherwise core.
func (t *translator) instanceOf(fd *parse.FunctionDecl, sym *check.Symbol, c *parse.CallExpr, args []parse.Argument, core string) string {
	if !t.proof {
		t.instSubst = nil
		if t.genericRun(fd) {
			vs := make([]parse.Expr, len(args))
			for i, a := range args {
				vs[i] = a.Value
			}
			if t.collectionKindMismatch(fd, vs) {
				t.unsupported(c, "a call of %s over a Set or Map where the declared parameter is a List (the instance would be typed on a List)", fd.Name.Name)
				return core
			}
			if inst, ok := t.runInstance(fd, sym, c, vs); ok {
				t.instSubst, _, _ = t.callTypeArgs(fd, c, vs)
				return inst
			}
			t.unsupported(c, "a call of the generic function %s whose type arguments are not fixed by its arguments", fd.Name.Name)
		}
		return core
	}
	vs := make([]parse.Expr, len(args))
	for i, a := range args {
		vs[i] = a.Value
	}
	if c != nil {
		savedAt := t.px.callAt
		t.px.callAt = t.at(c)
		defer func() { t.px.callAt = savedAt }()
	}
	if inst, ok := t.instanceAt(fd, sym, c, vs, true); ok {
		return inst
	}
	return core
}

// extern registers another package's function as an external core function:
// its signature and contract, translated in its own unit's scope.
func (t *translator) extern(fd *parse.FunctionDecl) string {
	return t.externBits(fd, nil)
}

// externAt: the extern of fd at the call c. A generic declaration whose
// require reads `T'bits` of a type parameter T has one extern per width
// (finding #816): the call's argument of type T fixes T, and `T'bits` is
// that type's representation width (R-02-ATTR-13), a literal in the
// instance's contract.
// paramTys: the checked parameter types of fd, from the unit that declares it.
func (t *translator) paramTys(fd *parse.FunctionDecl) []*check.TypeInfo {
	cr := t.cr
	if t.px != nil {
		if c := t.px.crOf(fd); c != nil {
			cr = c
		}
	}
	if s := cr.Symbols[fd]; s != nil && s.Type != nil && s.Type.Kind == check.TkFunc {
		return s.Type.Params
	}
	return nil
}

func (t *translator) externAt(fd *parse.FunctionDecl, c *parse.CallExpr, args []parse.Expr) string {
	names := bitsParams(fd)
	if len(names) == 0 {
		return t.extern(fd)
	}
	bits := map[string]int64{}
	for _, n := range names {
		for i, p := range fd.Params {
			if i >= len(args) || constrainedName(p.Typ) != n {
				continue
			}
			if w, ok := reprBits(t.typeOf(args[i])); ok {
				bits[n] = w
			}
			break
		}
		if _, ok := bits[n]; !ok {
			return t.extern(fd)
		}
	}
	return t.externBits(fd, bits)
}

// powExpParams: the parameters fd's contract reads as the exponent of
// `**` (`2 ** shift_amount`, R-17-BITS-5).
func powExpParams(fd *parse.FunctionDecl) []string {
	isParam := map[string]bool{}
	for _, p := range fd.Params {
		isParam[p.Name.Name] = true
	}
	seen := map[string]bool{}
	var out []string
	for _, cs := range [][]parse.Expr{fd.Requires, fd.Ensures} {
		for _, c := range cs {
			parse.Walk(c, func(n parse.Node) {
				if b, ok := n.(*parse.BinaryExpr); ok && b.Op == scan.STARSTAR {
					if id, ok := b.Right.(*parse.IdentExpr); ok && isParam[id.Name.Name] && !seen[id.Name.Name] {
						seen[id.Name.Name] = true
						out = append(out, id.Name.Name)
					}
				}
			})
		}
	}
	return out
}

// bitsParams: the type parameters whose `'bits` fd's require reads.
func bitsParams(fd *parse.FunctionDecl) []string {
	seen := map[string]bool{}
	var out []string
	for _, r := range fd.Requires {
		parse.Walk(r, func(n parse.Node) {
			if a, ok := n.(*parse.AttrExpr); ok && a.Attr.Name == "bits" {
				if id, ok := a.X.(*parse.IdentExpr); ok && !seen[id.Name.Name] {
					seen[id.Name.Name] = true
					out = append(out, id.Name.Name)
				}
			}
		})
	}
	return out
}

// constrainedName: the type parameter a parameter's type names (`a: T` or
// `a: T: Discrete`).
func constrainedName(te parse.TypeExpr) string {
	switch x := te.(type) {
	case *parse.ConstrainedType:
		return x.Name.Name
	case *parse.NamedType:
		if len(x.Name) == 1 {
			return x.Name[0].Name
		}
	}
	return ""
}

// reprBits: `T'bits` of a scalar type, as the lowerer computes it
// (lower/expr.go "bits", R-02-ATTR-13): a wide range the bits its bounds
// need, a Hardware word its width, Byte 8, a range the bits of its bounds.
func reprBits(ti *check.TypeInfo) (int64, bool) {
	if ti == nil {
		return 0, false
	}
	if check.IsWide(ti) {
		return int64(check.IntegerRangeBits(ti.WideLow, ti.WideHigh)), true
	}
	if ti.HwBits > 0 {
		return int64(ti.HwBits), true
	}
	switch ti.Kind {
	case check.TkByte:
		return 8, true
	case check.TkRange:
		if !ti.BoundsExact {
			return 0, false // a bound the checker did not fold (`0..Count'last`)
		}
		return int64(check.IntegerRangeBits(big.NewInt(ti.Low), big.NewInt(ti.High))), true
	}
	return 0, false
}

// isArgsCountCall identifies the process-wide stable argument count.
func (t *translator) isArgsCountCall(e parse.Expr) bool {
	c, ok := e.(*parse.CallExpr)
	if !ok {
		return false
	}
	sym, _ := t.calleeSym(c)
	return isArgsCountSymbol(sym)
}

func isArgsMember(sym *check.Symbol) bool {
	return check.IsUnitMember(sym, "Args")
}

func isArgsCountSymbol(sym *check.Symbol) bool {
	if sym == nil {
		return false
	}
	fd := declFn(sym)
	return fd != nil && fd.Name.Name == "arg_count" && isArgsMember(sym)
}

func (t *translator) externBits(fd *parse.FunctionDecl, bits map[string]int64) string {
	key := ""
	if bits != nil {
		var ks []string
		for k, v := range bits {
			ks = append(ks, fmt.Sprintf("%s%d", k, v))
		}
		sort.Strings(ks)
		key = strings.Join(ks, "_")
		if name, ok := t.px.extBits[fd][key]; ok {
			return name
		}
	} else if name, ok := t.px.ext[fd]; ok {
		return name
	}
	t.px.n++
	name := fmt.Sprintf("%s'ext%d", fd.Name.Name, t.px.n)
	if bits != nil {
		name += "'bits" + key
		if t.px.extBits == nil {
			t.px.extBits = map[*parse.FunctionDecl]map[string]string{}
		}
		if t.px.extBits[fd] == nil {
			t.px.extBits[fd] = map[string]string{}
		}
		t.px.extBits[fd][key] = name
	} else {
		t.px.ext[fd] = name
	}
	savedBits := t.bitsOf
	t.bitsOf = bits
	defer func() { t.bitsOf = savedBits }()
	savedCR, savedFixed, savedEnsure := t.cr, t.fixedParams, t.inEnsure
	if t.px.crOf != nil {
		if c := t.px.crOf(fd); c != nil {
			t.cr = c
		}
	}
	// The process argument count is fixed for the lifetime of the program.
	// The proof may correlate reads while effect checking still treats them as OS access.
	stableArgCount := isArgsCountSymbol(t.cr.Symbols[fd])
	params, result, multi, ok := t.signature(fd)
	var req, ens, body []T
	if ok {
		// `f'result(i)` of the imported function's ensure reads field `ri` of
		// its result record, as for a function of this unit (finding #815):
		// the contract is translated as the function's own
		savedMulti, savedMultiName, savedCur := t.multi, t.multiName, t.curFn
		t.multi, t.multiName, t.curFn = nil, "", fd
		if sym := t.cr.Symbols[fd]; multi && sym != nil && t.multiResults(fd, sym.Type) {
			t.multi, t.multiName = sym.Type.Returns, "Ret'"+fd.Name.Name
		}
		req, ens = t.contract(fd, multi)
		t.multi, t.multiName, t.curFn = savedMulti, savedMultiName, savedCur
		if !stableArgCount {
			body = t.importedBody(fd, result)
		}
	}
	recorded, fromIface := false, fd.Interface
	if fromIface && t.cr != nil && t.cr.ProofPure != nil {
		recorded = t.cr.ProofPure[fd]
	}
	t.cr, t.fixedParams, t.inEnsure = savedCR, savedFixed, savedEnsure
	f := fn(name, params, result, req, ens, body).(map[string]T)
	f["external"] = true
	if fromIface {
		// read from an interface file: the body that would decide its
		// purity (pureSet) is not here, its interface records the verdict
		// (`proof_pure`, R-12-MULTIFILE-9)
		f["isPure"] = recorded
	}
	if stableArgCount {
		f["isPure"] = true
	}
	t.px.fns = append(t.px.fns, f)
	return name
}

func hasContract(cs []parse.Expr) bool {
	for _, c := range cs {
		if _, isNone := c.(*parse.NoneLit); !isNone {
			return true
		}
	}
	return false
}

// sigFn registers a function known by its type only (a builtin, a method).
func (t *translator) sigFn(name string, fty *check.TypeInfo, at parse.Node) string {
	var ps []T
	for i, p := range fty.Params {
		ps = append(ps, param(fmt.Sprintf("p%d", i+1), t.ty(p, at), false))
	}
	var r T
	if len(fty.Returns) == 1 && fty.Returns[0].Kind != check.TkUnit {
		r = t.ty(fty.Returns[0], at)
	}
	key := fmt.Sprintf("sig'%s", name)
	enc, _ := Encode(ps)
	encR, _ := Encode(r)
	key = fmt.Sprintf("%s'%x", key, hashOf(string(enc)+string(encR)))
	if !t.px.lib[key] {
		t.px.lib[key] = true
		f := fn(key, ps, r, nil, nil, nil).(map[string]T)
		f["external"] = true
		t.px.fns = append(t.px.fns, f)
	}
	return key
}

func hashOf(s string) uint32 {
	h := uint32(2166136261)
	for i := 0; i < len(s); i++ {
		h ^= uint32(s[i])
		h *= 16777619
	}
	return h
}

func (t *translator) numOperands(es []parse.Expr, tys []*check.TypeInfo) []T {
	out := make([]T, len(es))
	for i, e := range es {
		var ctx *check.TypeInfo
		if i < len(tys) {
			ctx = tys[i]
		}
		out[i] = t.numOperand(e, ctx)
	}
	return out
}

// libFn registers a library operation's spec contract as an external
// function of one parameter.
func (t *translator) libFn(name string, pty, result T, require []T) string {
	return t.libFnEns(name, pty, result, require, nil)
}

// libFnEns: libFn with the operation's ensure. name must determine the
// whole signature and contract: the first registration under it is the one
// every later call reads.
func (t *translator) libFnEns(name string, pty, result T, require, ensure []T) string {
	key := "lib'" + name
	if !t.px.lib[key] {
		t.px.lib[key] = true
		f := fn(key, []T{param("x", pty, false)}, result, require, ensure, nil).(map[string]T)
		f["external"] = true
		t.px.fns = append(t.px.fns, f)
	}
	return key
}

// ---- expressions ---------------------------------------------------------------------

var (
	exprIface = reflect.TypeOf((*parse.Expr)(nil)).Elem()
	nodeIface = reflect.TypeOf((*parse.Node)(nil)).Elem()
	blockType = reflect.TypeOf((*parse.Block)(nil))
)

// children collects a node's direct child expressions (stopping at each)
// and its nested blocks, by reflection so no field is missed.
func children(n parse.Node) (es []parse.Expr, bs []*parse.Block) {
	var walk func(v reflect.Value, top bool)
	walk = func(v reflect.Value, top bool) {
		switch v.Kind() {
		case reflect.Interface:
			if !v.IsNil() {
				walk(v.Elem(), top)
			}
		case reflect.Ptr:
			if v.IsNil() {
				return
			}
			if !top {
				if v.Type() == blockType {
					bs = append(bs, v.Interface().(*parse.Block))
					return
				}
				if v.Type().Implements(exprIface) {
					es = append(es, v.Interface().(parse.Expr))
					return
				}
				if v.Type().Implements(nodeIface) {
					return
				}
			}
			walk(v.Elem(), false)
		case reflect.Struct:
			for i := 0; i < v.NumField(); i++ {
				if v.Type().Field(i).IsExported() {
					walk(v.Field(i), false)
				}
			}
		case reflect.Slice:
			for i := 0; i < v.Len(); i++ {
				walk(v.Index(i), false)
			}
		}
	}
	walk(reflect.ValueOf(n), true)
	return es, bs
}

func (t *translator) childTerms(n parse.Node) []T {
	es, _ := children(n)
	var out []T
	for _, e := range es {
		if c, ok := n.(*parse.CallExpr); ok {
			if pred, ok := t.proofListPredicate(c, e); ok {
				out = append(out, pred)
				continue
			}
		}
		if c, ok := n.(*parse.CallExpr); ok && e == c.Func {
			// the callee: only a receiver is evaluated
			if m, ok := e.(*parse.MemberExpr); ok {
				if id, ok := m.Object.(*parse.IdentExpr); ok {
					if s := t.cr.Refs[id]; s == nil || (s.Kind != check.SymVariable && s.Kind != check.SymParameter) {
						continue
					}
				}
				out = append(out, t.expr(m.Object))
			}
			continue
		}
		if m, ok := n.(*parse.MemberExpr); ok && e == m.Object {
			if id, ok := e.(*parse.IdentExpr); ok {
				if s := t.cr.Refs[id]; s == nil || (s.Kind != check.SymVariable && s.Kind != check.SymParameter) {
					continue // a package or type qualifier
				}
			}
		}
		out = append(out, t.expr(e))
	}
	return out
}

type numKind int

const (
	nkNone numKind = iota
	nkFloat
	nkDec
)

func kindOf(ti *check.TypeInfo) numKind {
	switch {
	case ti == nil:
		return nkNone
	case ti.Kind == check.TkReal:
		return nkFloat
	case ti.Kind == check.TkDecimal:
		return nkDec
	}
	return nkNone
}

func isNumLit(e parse.Expr) bool {
	if u, ok := e.(*parse.UnaryExpr); ok && u.Op == scan.MINUS {
		e = u.X
	}
	switch e.(type) {
	case *parse.IntLiteral, *parse.RealLiteral:
		return true
	}
	return false
}

// numLit translates a numeric literal in the context of a float or decimal type.
func numLit(e parse.Expr, ti *check.TypeInfo) (T, bool) {
	negate := false
	if u, ok := e.(*parse.UnaryExpr); ok && u.Op == scan.MINUS {
		negate, e = true, u.X
	}
	var text string
	switch x := e.(type) {
	case *parse.IntLiteral:
		text = x.Text
	case *parse.RealLiteral:
		text = x.Text
	default:
		return nil, false
	}
	text = strings.ReplaceAll(text, "_", "")
	r, ok := new(big.Rat).SetString(text)
	if !ok {
		return nil, false
	}
	if negate {
		r.Neg(r)
	}
	switch kindOf(ti) {
	case nkDec:
		r.Mul(r, new(big.Rat).SetInt(new(big.Int).Exp(big.NewInt(10), big.NewInt(int64(ti.DecScale)), nil)))
		if !r.IsInt() {
			return nil, false
		}
		return valDec(new(big.Int).Set(r.Num()), ti.DecScale), true
	default:
		single := digitsOf(ti) <= 6
		var f float64
		if single {
			f32, _ := r.Float32()
			f = float64(f32)
		} else {
			f, _ = r.Float64()
		}
		if f == 0 {
			f = 0 // a literal zero is +0.0
		}
		return valFlt(single, math.Float64bits(f)), true
	}
}

// numOperand: an operand of float or decimal arithmetic; a literal takes the
// type of its context.
// literalCtx: a List/Set literal of float or decimal literals takes the element
// type of the context it is bound in, as a numeric literal does (#1330).
func (t *translator) literalCtx(e parse.Expr, ctx *check.TypeInfo) {
	if c, ok := e.(*parse.CallExpr); ok && t.proof && ctx != nil && (ctx.Kind == check.TkSequence || ctx.Kind == check.TkSet) {
		// a List/Set literal of float or decimal literals takes its context's
		// element type, as a numeric literal does (#1330)
		if id, ok := c.Func.(*parse.IdentExpr); ok && (id.Name.Name == "List" || id.Name.Name == "Set") && len(c.Args) > 0 {
			if et := typeArg(ctx, ctx.Elem, 0); kindOf(et) != nkNone {
				if t.litCtx == nil {
					t.litCtx = map[parse.Expr]*check.TypeInfo{}
				}
				t.litCtx[e] = ctx
			}
		}
	}
}

func (t *translator) numOperand(e parse.Expr, ctx *check.TypeInfo) T {
	t.literalCtx(e, ctx)
	if isNumLit(e) {
		lt := t.typeOf(e)
		if kindOf(ctx) != nkNone {
			lt = ctx // the literal takes its context's type
		}
		if kindOf(lt) != nkNone {
			if v, ok := numLit(e, lt); ok {
				return eVal(v)
			}
		}
	}
	return t.expr(e)
}

// numBinary: arithmetic and comparison on floats and decimals.
func (t *translator) numBinary(x *parse.BinaryExpr) (T, bool) {
	lt, rt := t.typeOf(x.Left), t.typeOf(x.Right)
	lk, rk := kindOf(lt), kindOf(rt)
	if product, ok := t.deltaLiteralProduct(x, lk, rk); ok {
		return product, true
	}
	k := lk
	if k == nkNone {
		k = rk
	}
	if k == nkNone || (lk != nkNone && rk != nkNone && lk != rk) {
		return nil, false
	}
	ctx := lt
	if lk == nkNone {
		ctx = rt
	}
	if k == nkDec && lk == nkDec && rk == nkDec && lt.DecScale != rt.DecScale {
		return nil, false
	}
	if quotient, ok := t.deltaWholeQuotient(x, lt, rt); ok {
		return quotient, true
	}
	l, r := t.numOperand(x.Left, ctx), t.numOperand(x.Right, ctx)
	switch x.Op {
	case scan.PLUS:
		return ePrim("add", l, r), true
	case scan.MINUS:
		return ePrim("sub", l, r), true
	case scan.STAR:
		if k == nkFloat {
			return ePrim("mul", l, r), true
		}
		if (lk == nkDec && isIntLike(rt)) || (rk == nkDec && isIntLike(lt)) {
			// a decimal times an integer is exact at the decimal's places
			// (R-02-DELTA-3): the product of its units by the integer
			return ePrim("mul", l, r), true
		}
		return eOpaque(t.tyOrNil(t.typeOf(x), x), []T{l, r}, "decimal multiplication", "", false), true
	case scan.SLASH:
		if k == nkFloat {
			return ePrim("quot", l, r), true
		}
		// the divisor is proven non-zero; the quotient's scale is not modelled
		return eOpaque(t.tyOrNil(t.typeOf(x), x), []T{ePrim("quot", l, r)}, "decimal division", "", false), true
	case scan.EQEQ:
		return ePrim("eq", l, r), true
	case scan.SLASHEQ:
		return ePrim("ne", l, r), true
	case scan.LT:
		return ePrim("lt", l, r), true
	case scan.LTEQ:
		return ePrim("le", l, r), true
	case scan.GT:
		return ePrim("not", ePrim("le", l, r)), true
	case scan.GTEQ:
		return ePrim("not", ePrim("lt", l, r)), true
	}
	return nil, false
}

// realPow translates `**` on a `digits` or `delta` base (R-00-REALPOW-1). A
// non-negative integer-literal exponent n is the core's `pow n`: on a float
// `Math.power(base, n)` rounded once, on a decimal the exact power of n·K
// places. A decimal power with n = 0 is the value 1 of the base type, with
// n = 1 the base, so a directly bound power keeps the base's places; one with
// n >= 2 has more places and is only ever an operand of a rounding (the
// checker's R-02-DELTA-3). A float power with an `Integral` exponent known
// at run time is the core's `powI`, one with an exponent of the base's type
// the core's `powR` (`Math.power` with a real exponent); the core proves the
// domain of each (R-17-MATH-4) and bounds the result.
func (t *translator) realPow(x *parse.BinaryExpr, ti *check.TypeInfo) (T, bool) {
	bk := kindOf(t.typeOf(x.Left))
	if bk != nkFloat && bk != nkDec {
		return nil, false
	}
	n := int64(-1)
	if lit, ok := x.Right.(*parse.IntLiteral); ok {
		if v, ok := new(big.Int).SetString(strings.ReplaceAll(lit.Text, "_", ""), 0); ok && v.Sign() >= 0 && v.IsInt64() && v.Int64() <= 4096 {
			n = v.Int64()
		}
	}
	base := t.expr(x.Left)
	if bk == nkDec {
		bt := t.typeOf(x.Left)
		switch {
		case n == 0:
			return eVal(valDec(new(big.Int).Exp(big.NewInt(10), big.NewInt(int64(bt.DecScale)), nil), bt.DecScale)), true
		case n == 1:
			return base, true
		case n > 1:
			return ePrimN(n, base), true
		}
		return nil, false
	}
	if n >= 0 {
		return ePrimN(n, base), true
	}
	if t.intOperand(x.Right) {
		// an `Integral` exponent known at run time: the core's `powI`, which
		// proves the domain (R-17-MATH-4) and bounds the result itself
		return ePrim("powI", base, t.expr(x.Right)), true
	}
	// an exponent of the base's type (R-00-REALPOW-1): the core's `powR`;
	// in a function that requires the clause of Math.power over a trusted ln,
	// the trusted-base power (R-17-MATH-15, Proof.lean libPowA)
	if t.proof && t.curFn != nil && paramOf(t.curFn, x.Left) && paramOf(t.curFn, x.Right) && t.requiresTrustedLn(t.curFn) {
		return eOpaque(nil, []T{base, t.expr(x.Right)}, "libpow", "", false), true
	}
	if !t.proof {
		// the core evaluates `powR` with the platform's `pow`, which is not the
		// correctly rounded `Math.power` of R-17-MATH-12 (the midpoint cases): a
		// real exponent has no sound run-mode term
		t.unsupported(x, "a real power with an exponent of the base's type (R-17-MATH-12: not correctly rounded in the core)")
		return bad, true
	}
	return ePrim("powR", base, t.expr(x.Right)), true
}

// literalPow: the value of `a ** n` for integer literals a and n, n at
// most 1024 (finding #825): `2 ** 64` is the constant it denotes, so a path
// condition over it (`if total >= 2 ** 64`) narrows its variable as one over
// a literal does.
func literalPow(x *parse.BinaryExpr) (*big.Int, bool) {
	lit := func(e parse.Expr) (*big.Int, bool) {
		il, ok := e.(*parse.IntLiteral)
		if !ok {
			return nil, false
		}
		return new(big.Int).SetString(strings.ReplaceAll(il.Text, "_", ""), 0)
	}
	a, ok1 := lit(x.Left)
	n, ok2 := lit(x.Right)
	if !ok1 || !ok2 || n.Sign() < 0 || n.Cmp(big.NewInt(1024)) > 0 {
		return nil, false
	}
	return new(big.Int).Exp(a, n, nil), true
}

// closedInt evaluates a term of integer literals combined by `+ - *`, `neg`,
// `pow n`, a constant read or an explicit conversion of one (the compile-time
// value of a constant initialiser, R-12-CONST-1); ok is false for anything
// else (a quotient's divisor is not trusted here: it may be zero).
func closedInt(e T) (*big.Int, bool) {
	if n, ok := litIntTerm(e); ok {
		return n, true
	}
	m, ok := e.(map[string]T)
	if !ok {
		return nil, false
	}
	p, ok := m["prim"].(map[string]T)
	if !ok {
		return nil, false
	}
	args, _ := p["args"].([]T)
	vals := make([]*big.Int, len(args))
	for i, a := range args {
		n, ok := closedInt(a)
		if !ok {
			return nil, false
		}
		vals[i] = n
	}
	switch op := p["op"].(type) {
	case string:
		switch {
		case op == "add" && len(vals) == 2:
			return new(big.Int).Add(vals[0], vals[1]), true
		case op == "sub" && len(vals) == 2:
			return new(big.Int).Sub(vals[0], vals[1]), true
		case op == "mul" && len(vals) == 2:
			return new(big.Int).Mul(vals[0], vals[1]), true
		case op == "neg" && len(vals) == 1:
			return new(big.Int).Neg(vals[0]), true
		}
	case map[string]T:
		if pw, ok := op["pow"].(map[string]T); ok && len(vals) == 1 {
			k, ok := new(big.Int).SetString(fmt.Sprint(pw["n"]), 10)
			if ok && k.Sign() >= 0 && k.Cmp(big.NewInt(4096)) <= 0 {
				return new(big.Int).Exp(vals[0], k, nil), true
			}
		}
	}
	return nil, false
}

// litIntTerm: the integer a term denotes when it is an integer literal, or an
// explicit conversion or a constant read of one.
func litIntTerm(e T) (*big.Int, bool) {
	m, ok := e.(map[string]T)
	if !ok {
		return nil, false
	}
	if v, ok := m["val"].(map[string]T); ok {
		vv, _ := v["v"].(map[string]T)
		if iv, ok := vv["int"].(map[string]T); ok {
			n, ok := new(big.Int).SetString(fmt.Sprint(iv["n"]), 10)
			return n, ok
		}
		return nil, false
	}
	if o, ok := m["opaque"].(map[string]T); ok && (o["conv"] == true || o["inlined"] == true) && o["scale"] == num64(0) {
		if as, ok := o["args"].([]T); ok && len(as) == 1 {
			return litIntTerm(as[0])
		}
	}
	return nil, false
}

// negFloatVal (finding #2264): `-c` of a float value `c` (a literal, a named
// constant inlined at its read) is the value with the sign bit flipped, the
// core's own `neg` (Ieee.lean `fltNeg`, both formats) evaluated once: the same
// value, as a literal the interval analysis narrows a comparison with
// (`x <= -SMALL`), as it does `x >= SMALL`.
func negFloatVal(e T) (T, bool) {
	m, ok := e.(map[string]T)
	if !ok {
		return nil, false
	}
	v, ok := m["val"].(map[string]T)
	if !ok {
		return nil, false
	}
	vv, _ := v["v"].(map[string]T)
	f, ok := vv["flt"].(map[string]T)
	if !ok {
		return nil, false
	}
	bits, err := strconv.ParseUint(fmt.Sprint(f["bits"]), 10, 64)
	if err != nil {
		return nil, false
	}
	return eVal(valFlt(f["fmt"] == "single", bits^(1<<63))), true
}

// ePrimN is the core's `pow n` (Proof.lean `Prim.pow`).
func ePrimN(n int64, a T) T {
	return ctor("prim", map[string]T{"op": ctor("pow", map[string]T{"n": num64(n)}), "args": list([]T{a})})
}

func (t *translator) proofExpr(e parse.Expr, why string) T {
	ti := t.typeOf(e)
	switch x := e.(type) {
	case *parse.IntLiteral, *parse.RealLiteral:
		if kindOf(ti) != nkNone || isRealLit(e) {
			if v, ok := numLit(e, ti); ok {
				return eVal(v)
			}
		}
		if il, ok := e.(*parse.IntLiteral); ok {
			// 0x / 0b / 0o literals, digit separators
			if n, ok := new(big.Int).SetString(il.Text, 0); ok {
				return eVal(valInt(n))
			}
		}
	case *parse.UnaryExpr:
		if x.Op == scan.MINUS {
			if isNumLit(x.X) {
				if v, ok := numLit(e, ti); ok {
					return eVal(v)
				}
			}
			if kindOf(t.typeOf(x.X)) != nkNone {
				a := t.expr(x.X)
				if v, ok := negFloatVal(a); ok {
					return v // finding #2264
				}
				return ePrim("neg", a)
			}
		}
	case *parse.BinaryExpr:
		if r, ok := t.numBinary(x); ok {
			return r
		}
		if r, ok := t.operatorCall(x); ok {
			return r
		}
		if x.Op == scan.STARSTAR && t.intOperand(x.Left) && t.intOperand(x.Right) {
			if word := t.fixedHardwarePower(x); word != nil {
				return t.hardwareWordOp(word, "wrap_pow", []T{t.expr(x.Left), t.expr(x.Right)}, x)
			}
			if v, ok := literalPow(x); ok {
				return eVal(valInt(v)) // finding #825
			}
			// an exponent known at compile time (a literal, a constant, a
			// conversion of one) is the core's `pow n` (Core.lean `Prim.pow`);
			// any other is `ipow`, the exponent known at run time (finding #996)
			ex := t.expr(x.Right)
			if id, ok := x.Right.(*parse.IdentExpr); ok && t.litExp[id.Name.Name] != nil {
				// instanceAt: the exponent is the call's literal argument; with
				// a literal base the power is a constant, as `2 ** 4` is (#825)
				ex = eVal(valInt(t.litExp[id.Name.Name]))
				if bl, ok := litIntTerm(t.expr(x.Left)); ok {
					return eVal(valInt(new(big.Int).Exp(bl, t.litExp[id.Name.Name], nil)))
				}
			}
			if n, ok := litIntTerm(ex); ok && n.Sign() >= 0 && n.Cmp(big.NewInt(4096)) <= 0 {
				return ePrimN(n.Int64(), t.expr(x.Left))
			}
			return ePrim("ipow", t.expr(x.Left), ex)
		}
		if x.Op == scan.STARSTAR {
			if r, ok := t.realPow(x, ti); ok {
				return r
			}
		}
	case *parse.RangeExpr:
		// a range value `a..b` (R-09-RANGE-1): its ends are obligations of
		// their own; the value itself has no interval (checked type `TkRange`
		// without bounds)
		elem := check.SubstituteInstance(t.cr, check.RangeValueElem(t.cr, x), t.subst)
		return eOpaque(t.rangeProofTy(elem, e), t.childTerms(e), "a range value", "", true)
	case *parse.AttrExpr:
		if x.Attr.Name == "name" {
			if name := check.InlineVariantName(t.cr, x.X); name != "" {
				return t.textLit(name)
			}
		}
		if r, ok := t.typeAttr(x); ok {
			return r
		}
		if n, ok := t.scalarAttrNumber(x); ok {
			return eVal(valInt(n))
		}
		if x.Attr.Name == "range" {
			if id, ok := x.X.(*parse.IdentExpr); ok {
				if sym := t.cr.Refs[id]; sym != nil && sym.Kind == check.SymType {
					// `T'range`: the range value of a whole type
					return eOpaque(t.rangeProofTy(sym.Type, e), nil, "the range of a type", "", true)
				}
			}
		}
		if xt := t.typeOf(x.X); xt != nil && xt.Kind == check.TkRange && xt.Elem != nil && (x.Attr.Name == "first" || x.Attr.Name == "last") {
			// a bound of a `Range(T)` value is a T (R-09-RANGE-1) when the
			// range is non-empty: an empty range keeps bounds that are no T
			// values (R-09-RANGE-9, finding #1305), so the read carries the
			// obligation that the range is non-empty
			args := t.childTerms(e)
			if !t.loopEnds[x] {
				args = append(args, t.rangeNonEmpty(x.X))
			}
			return eOpaque(t.ty(xt.Elem, e), args, describe(e), "", true)
		}
		if xt := t.typeOf(x.X); xt != nil && xt.Kind == check.TkRange && xt.Elem != nil && x.Attr.Name == "count" {
			return ePrim("count", t.expr(x.X))
		}
		if ti == nil && x.Attr.Name == "name" {
			// `Monday'name`, `x'name`: the name of an enumeration literal, a String (R-02-ATTR-8)
			return eOpaque(tyString, t.childTerms(e), describe(e), "", true)
		}
		return eOpaque(t.tyOrNil(ti, e), t.childTerms(e), describe(e)+": "+why, "", ti != nil)
	case *parse.CallExpr:
		return t.proofCall(x, ti, why)
	case *parse.IndexExpr:
		at := t.typeOf(x.Array)
		if rg, ok := x.Index.(*parse.RangeExpr); ok && at != nil && at.Kind == check.TkSequence {
			return t.sliceTerm(at, x, rg)
		}
		if rg, ok := x.Index.(*parse.RangeExpr); ok && at != nil && (at.Kind == check.TkCollection || at.Kind == check.TkSet) {
			// a slice of a Map or a Set by a key range selects the entries whose key
			// lies in it and never panics (R-09-IDX-12): a value of the source's
			// type; the range's ends are evaluated, obligations of their own
			kids := []T{t.expr(x.Array)}
			for _, end := range []parse.Expr{rg.Low, rg.High} {
				if end != nil {
					kids = append(kids, t.expr(end))
				}
			}
			return eOpaque(t.tyOrNil(ti, x), kids, "a key-range slice", "", true)
		}
		if at != nil && at.Kind == check.TkCollection {
			// the subscript m[k]: the core primitive `mapAt`, IndexOutOfRange on a
			// key m does not hold (R-07-COLL-3, finding #878)
			return ePrim("mapAt", t.expr(x.Array), t.mapKey(x.Index, typeArg(at, at.Key, 0)))
		}
	case *parse.StringLiteral:
		var args []T
		for _, p := range x.Parts {
			if p.IsExpr && p.Expr != nil {
				if fn, ok := t.classToString(p.Expr); ok {
					// the call the f-string makes: its require is an obligation (R-11-REQUIRE-7)
					args = append(args, eCall(fn, []T{t.expr(p.Expr)}))
					continue
				}
				args = append(args, t.expr(p.Expr))
			}
		}
		return eOpaque(tyString, args, "an f-string", "", true)
	case *parse.IdentExpr:
		if r, ok := t.inlineConstant(x, ti); ok {
			return r
		}
		if r, ok := t.fnValue(e, t.cr.Refs[x], ti); ok {
			return r
		}
		return eOpaque(t.tyOrNil(ti, e), nil, describe(e)+": "+why, "", ti != nil)
	case *parse.MemberExpr, *parse.SafeNavExpr, *parse.ExistenceExpr:
		if m, ok := e.(*parse.MemberExpr); ok {
			if pkg, ok := m.Object.(*parse.IdentExpr); ok {
				if ps := t.cr.Refs[pkg]; ps != nil && ps.Kind == check.SymPackage && ps.Members != nil {
					if ms := ps.Members.Symbols[m.Member.Name]; len(ms) == 1 && ms[0] != nil {
						if r, ok := t.fnValue(e, ms[0], ti); ok {
							return r
						}
					}
				}
			}
		}
		// a field, a constant, a total attribute: in its declared type (R-00-VERIFY-5)
		return eOpaque(t.tyOrNil(ti, e), t.childTerms(e), describe(e)+": "+why, "", ti != nil)
	}
	r := eOpaque(t.tyOrNil(ti, e), t.childTerms(e), describe(e)+": "+why, "", false)
	if ti != nil && check.IsText(ti) {
		// an expression the analysis does not model that is a text (an attribute such as
		// `'name`): marked as text, so its elements are known CodePoints (finding #1520)
		return ePrim("cpList", r)
	}
	return r
}

// fnValue (finding #887, R-11-FNTYPE-5): a named function with a `require`
// used as a value is an opaque value of the function type whose one operand
// is a call of it with any argument of its parameter types, so its require is
// the obligation at the place it becomes a value.
func (t *translator) fnValue(e parse.Expr, sym *check.Symbol, ti *check.TypeInfo) (T, bool) {
	if !t.proof || sym == nil || sym.Kind != check.SymFunction {
		return nil, false
	}
	fd := declFn(sym)
	if fd == nil || !hasContract(fd.Requires) {
		return nil, false
	}
	generic := false
	for _, p := range fd.Params {
		if p.Mutable || p.TypeParam != nil || p.Typ == nil {
			generic = true
		}
	}
	if generic {
		return eOpaque(t.tyOrNil(ti, e), nil, "a function value",
			"AssertError: the require of "+fd.Name.Name+" where it becomes a function value (a generic function or one with a mutable parameter is not checked here yet)", ti != nil), true
	}
	var name string
	if n := t.fnName[fd]; n != "" {
		name = n
	} else {
		name = t.extern(fd)
	}
	pt := t.paramTys(fd)
	if len(pt) != len(fd.Params) {
		return nil, false
	}
	args := make([]T, len(pt))
	for i := range pt {
		args[i] = eOpaque(t.ty(pt[i], e), nil, "any argument", "", true)
	}
	return eOpaque(t.tyOrNil(ti, e), []T{eCall(name, args)}, "the function value "+fd.Name.Name, "", ti != nil), true
}

// inlineConstant: a read of a constant of this unit is its initialiser
// (package constants have no run-time representation and inline at their
// read sites), known to lie in the constant's declared type, which its
// compile-time evaluation checked.
func (t *translator) inlineConstant(x *parse.IdentExpr, ti *check.TypeInfo) (T, bool) {
	sym := t.cr.Refs[x]
	if sym == nil || sym.Kind != check.SymConstant || t.inlining > 8 {
		return nil, false
	}
	var init parse.Expr
	switch d := sym.Decl.(type) {
	case *parse.ConstDecl:
		init = d.Init
	case *parse.TypedVarDecl:
		init = d.Init
	}
	if init == nil {
		return nil, false
	}
	if ti == nil {
		ti = sym.Type
	}
	if t.px == nil {
		return nil, false
	}
	ty := t.tyOrNil(ti, x)
	if ty == nil {
		return nil, false
	}
	// the initialiser translates in its own unit's scope (a constant of
	// another package: its constructor and conversion calls resolve there)
	savedCR := t.cr
	if t.cr.TypeOf[init] == nil {
		if c, in := t.declaringScope(sym); c != nil {
			t.cr, init = c, in
		}
	}
	t.inlining++
	v := t.numOperand(init, ti)
	t.inlining--
	t.cr = savedCR
	if hasOpaqueValue(v) {
		// the compiler evaluates the initialiser at compile time
		// (R-12-CONST-1), so the constant is a value: Lean `.val v` (pure,
		// PureSet `pureE`), known here by its declared type only
		o := eOpaque(ty, nil, "the compile-time value of the constant "+x.Name.Name, "", true).(map[string]T)
		o["opaque"].(map[string]T)["constval"] = true
		return o, true
	}
	// a literal initialiser is the constant's value itself; so is one of
	// integer arithmetic on literals, which the compiler evaluates
	// (R-12-CONST-1): its value is the literal
	if m, ok := v.(map[string]T); ok {
		if _, lit := m["val"]; lit {
			return v, true
		}
		if closedText(m) {
			// a text literal marked as text (finding #1520) is the constant's value itself
			return v, true
		}
	}
	if n, ok := closedInt(v); ok {
		return eVal(valInt(n)), true
	}
	if closedRecord(v) {
		// a group of literals (conversions of literals included): the
		// compile-time value is the record the initialiser builds, read in
		// place (R-12-CONST-1, finding #975)
		return v, true
	}
	// any other constant is a nullary function returning its initialiser
	// (#814): pure iff its initialiser is (pureSet), so a read keeps its
	// purity and is a call atom's key. Its initialiser is evaluated where it
	// is declared (its obligations belong there), so the function is
	// external with its body: not proven here, read as any call (its
	// declared result, the facts of a linear body), on both sides (#910).
	if name, ok := t.px.consts[sym.Decl]; ok {
		return eCall(name, nil), true
	}
	name := "const'" + x.Name.Name
	for k := 2; t.px.constNames[name]; k++ {
		name = fmt.Sprintf("const'%s__%d", x.Name.Name, k)
	}
	if t.px.consts == nil {
		t.px.consts, t.px.constNames = map[parse.Node]string{}, map[string]bool{}
	}
	t.px.consts[sym.Decl], t.px.constNames[name] = name, true
	f := fn(name, nil, ty, nil, nil, []T{sRet(v)}).(map[string]T)
	f["external"] = true
	f["@at"] = strconv.Itoa(parse.NodeSpan(sym.Decl).Start)
	if t.fileOf != nil {
		f["@at"] = "-1:" + f["@at"].(string)
	}
	t.px.fns = append(t.px.fns, f)
	return eCall(name, nil), true
}

// hasOpaque: the term v contains an opaque expression.
func hasOpaque(v T) bool {
	switch x := v.(type) {
	case map[string]T:
		if _, ok := x["opaque"]; ok {
			return true
		}
		for _, y := range x {
			if hasOpaque(y) {
				return true
			}
		}
	case []T:
		for _, y := range x {
			if hasOpaque(y) {
				return true
			}
		}
	}
	return false
}

// hasOpaqueValue: v has an opaque term other than an explicit conversion
// (`Word32(1_116_352_408)`, an opaque `conv` term the prover reads as a
// binding of its operand).
// closedRecord: v is a record term whose fields are literals, conversions of
// literals or such records.
func closedRecord(v T) bool {
	m, ok := v.(map[string]T)
	if !ok {
		return false
	}
	r, ok := m["record"].(map[string]T)
	if !ok {
		return false
	}
	fs, ok := r["fields"].([]T)
	if !ok {
		return false
	}
	closed := func(e T) bool {
		x, ok := e.(map[string]T)
		if !ok {
			return false
		}
		if _, lit := x["val"]; lit {
			return true
		}
		if closedText(x) {
			return true
		}
		if o, ok := x["opaque"].(map[string]T); ok {
			if c, _ := o["conv"].(bool); c {
				if as, ok := o["args"].([]T); ok && len(as) == 1 {
					if y, ok := as[0].(map[string]T); ok {
						_, lit := y["val"]
						return lit
					}
				}
			}
			return false
		}
		return closedRecord(e)
	}
	for _, f := range fs {
		p, ok := f.([]T)
		if !ok || len(p) != 2 || !closed(p[1]) {
			return false
		}
	}
	return true
}

func hasOpaqueValue(v T) bool {
	switch x := v.(type) {
	case map[string]T:
		if o, ok := x["opaque"].(map[string]T); ok {
			if c, _ := o["conv"].(bool); !c {
				return true
			}
			return hasOpaqueValue(o["args"])
		}
		for _, y := range x {
			if hasOpaqueValue(y) {
				return true
			}
		}
	case []T:
		for _, y := range x {
			if hasOpaqueValue(y) {
				return true
			}
		}
	}
	return false
}

// declaringScope: the CheckResult of the unit that declares the constant
// sym, with its initialiser as that unit parsed it, when the current unit
// did not check it (a constant of another package: its constructor and
// conversion calls resolve in its own scope).
func (t *translator) declaringScope(sym *check.Symbol) (*check.CheckResult, parse.Expr) {
	seen := map[*check.CheckResult]bool{}
	crs := append([]*check.CheckResult{}, t.px.units...)
	for _, c := range t.px.others {
		crs = append(crs, c)
	}
	for _, c := range crs {
		if c == nil || seen[c] {
			continue
		}
		seen[c] = true
		for d, s := range c.Symbols {
			if s == nil || s.Kind != check.SymConstant || s.Name != sym.Name || s.File == nil || sym.File == nil || s.File.Name != sym.File.Name {
				continue
			}
			var init parse.Expr
			switch x := d.(type) {
			case *parse.ConstDecl:
				init = x.Init
			case *parse.TypedVarDecl:
				init = x.Init
			}
			if init != nil && c.TypeOf[init] != nil {
				return c, init
			}
		}
	}
	return nil, nil
}

// operatorCall: `a op b` on a group or class with a user operator function
// (R-01-OP_OVERLOAD-1) is a call of that function, its require proven at
// the site (the dispatch of lower/derived.go dispatchClassArith).
func (t *translator) operatorCall(x *parse.BinaryExpr) (T, bool) {
	opName := map[scan.TokenKind]string{scan.PLUS: "+", scan.MINUS: "-", scan.STAR: "*"}[x.Op]
	lt, rt := t.typeOf(x.Left), t.typeOf(x.Right)
	if opName == "" || lt == nil || (lt.Kind != check.TkGroup && lt.Kind != check.TkClass) {
		return nil, false
	}
	leftName := check.DisplayName(t.cr, lt)
	rightAgg := rt != nil && (rt.Kind == check.TkGroup || rt.Kind == check.TkClass)
	rightName := ""
	if rightAgg {
		rightName = check.DisplayName(t.cr, rt)
	}
	match := func(cr *check.CheckResult, fd *parse.FunctionDecl) bool {
		if fd == nil || fd.Name.Name != opName || len(fd.Params) != 2 {
			return false
		}
		sym := cr.Symbols[fd]
		if sym == nil || sym.Type == nil || len(sym.Type.Params) != 2 || len(sym.Type.Returns) != 1 {
			return false
		}
		if p0 := sym.Type.Params[0]; p0 != lt && check.DisplayName(cr, p0) != leftName {
			return false
		}
		p1 := sym.Type.Params[1]
		agg := p1 != nil && (p1.Kind == check.TkGroup || p1.Kind == check.TkClass)
		return agg == rightAgg && (!rightAgg || p1 == rt || check.DisplayName(cr, p1) == rightName)
	}
	for fd, name := range t.fnName {
		if match(t.cr, fd) {
			return eCall(name, []T{t.expr(x.Left), t.expr(x.Right)}), true
		}
	}
	for fd, cr := range t.px.others {
		if match(cr, fd) {
			return eCall(t.extern(fd), []T{t.expr(x.Left), t.expr(x.Right)}), true
		}
	}
	return nil, false
}

// MAX_LENGTH, the length bound of every collection (R-07-COLL-6).
var maxLength = new(big.Int).Lsh(big.NewInt(1), 32)

// intBounds: the bounds of an integer type.
func intBounds(ti *check.TypeInfo) (lo, hi *big.Int, ok bool) {
	if ti == nil {
		return nil, nil, false
	}
	switch ti.Kind {
	case check.TkRange:
		return big.NewInt(ti.Low), big.NewInt(ti.High), true
	case check.TkByte:
		return big.NewInt(0), big.NewInt(255), true
	case check.TkIntegral, check.TkCountable:
		return check.ExactBounds(ti)
	}
	return nil, nil, false
}

// callerCountBound: the least `n` of a `require count(p) <= n` (or `< n`)
// clause of the function caller, for the argument arg of a call when arg is a
// parameter p of caller the body cannot rebind; MAX_LENGTH otherwise
// (R-17-QUERY-32: BOUND is the length bound of the source).
func callerCountBound(caller *parse.FunctionDecl, cr *check.CheckResult, arg parse.Expr) *big.Int {
	best := new(big.Int).Set(maxLength)
	id, ok := arg.(*parse.IdentExpr)
	if !ok || caller == nil || cr == nil {
		return best
	}
	sym := cr.Refs[id]
	if sym == nil || sym.Kind != check.SymParameter {
		return best
	}
	isParam := false
	for _, p := range caller.Params {
		if p.Name.Name == id.Name.Name {
			if p.Mutable {
				return best
			}
			isParam = true
		}
	}
	if !isParam {
		return best
	}
	for _, r := range caller.Requires {
		b, ok := r.(*parse.BinaryExpr)
		if !ok || (b.Op != scan.LTEQ && b.Op != scan.LT) {
			continue
		}
		c, ok := b.Left.(*parse.CallExpr)
		if !ok || len(c.Args) != 1 || c.Args[0].Mutable {
			continue
		}
		if f, ok := c.Func.(*parse.IdentExpr); !ok || f.Name.Name != "count" {
			continue
		}
		if a, ok := c.Args[0].Value.(*parse.IdentExpr); !ok || a.Name.Name != id.Name.Name {
			continue
		}
		n, ok := intLit(b.Right)
		if !ok {
			continue
		}
		if b.Op == scan.LT {
			n = new(big.Int).Sub(n, big.NewInt(1))
		}
		if n.Sign() >= 0 && n.Cmp(best) < 0 {
			best = n
		}
	}
	return best
}

// sumContract (finding #837, R-17-QUERY-32): the instance of an integer
// `Query.sum` is proven with the length bound BOUND of its source, the
// caller's `require count(s) <= BOUND` (else MAX_LENGTH): the instance
// requires `count(s) <= BOUND`, an obligation of the call that the caller's
// own require discharges, and ensures its result within
// `BOUND * min(lo, 0) .. BOUND * max(hi, 0)`, which its body proves by the
// trip-count rule (R-10-INVARIANT-1). The caller reads the range from the
// ensure; it is no assumption.
func (t *translator) sumContract(f map[string]T, fd *parse.FunctionDecl, subst map[string]*check.TypeInfo, caller *parse.FunctionDecl, callerCR *check.CheckResult, args []parse.Expr) {
	n := subst["N"]
	lo, hi, ok := intBounds(n)
	if !ok || len(args) == 0 || len(fd.Params) == 0 {
		return // a real sum: no integer result range
	}
	bound := callerCountBound(caller, callerCR, args[0])
	s := eVar(local(fd.Params[0].Name.Name))
	if bound.Cmp(maxLength) < 0 {
		req, _ := f["require"].([]T)
		f["require"] = append(append([]T{}, req...), ePrim("le", ePrim("count", s), eVal(valInt(bound))))
	}
	zero := new(big.Int)
	minLo, maxHi := lo, hi
	if lo.Cmp(zero) > 0 {
		minLo = zero
	}
	if hi.Cmp(zero) < 0 {
		maxHi = zero
	}
	res := eVar("result")
	ens, _ := f["ensure"].([]T)
	f["ensure"] = append(append([]T{}, ens...),
		ePrim("le", eVal(valInt(new(big.Int).Mul(bound, minLo))), res),
		ePrim("le", res, eVal(valInt(new(big.Int).Mul(bound, maxHi)))))
}

// typeAttr: T'first, T'last, T'count of a scalar type: constants.
// rangeNonEmpty is the obligation of reading an endpoint of the `Range(T)`
// value r (R-09-RANGE-9): a conversion of a quantity that is non-negative
// exactly when r is non-empty, so the prover checks it where the read is.
// For a local declared once from `a..b` and never reassigned the quantity
// is the shadow `b - a` (withRangeSpan); for any other range value it is
// `count(r) - 1`, which a `require count(r) > 0`, a guarding condition or
// a fact about count(r) discharges.
func (t *translator) rangeNonEmpty(r parse.Expr) T {
	ty := tyRange("", big.NewInt(0), new(big.Int).Lsh(big.NewInt(1), 200))
	if id, ok := r.(*parse.IdentExpr); ok {
		if name, ok := t.rangeSpan[t.cr.Refs[id]]; ok {
			return eConv(ty, eVar(name), 0)
		}
	}
	return eConv(ty, ePrim("sub", ePrim("count", t.expr(r)), eVal(valInt(big.NewInt(1)))), 0)
}

// withRangeSpan appends to the declaration steps of a `Range(T)` local
// initialised from a range literal `a..b` the shadow `b - a`, when the local
// is never reassigned and T is an integer type (rangeNonEmpty reads it).
func (t *translator) withRangeSpan(steps []T, decl parse.Node, sym *check.Symbol, init parse.Expr) []T {
	if !t.proof || sym == nil || sym.Type == nil || sym.Type.Kind != check.TkRange || sym.Type.Elem == nil {
		return steps
	}
	if t.cr.ReassignedLocals[decl] {
		return steps
	}
	var span T
	switch r := init.(type) {
	case *parse.RangeExpr:
		if k := sym.Type.Elem.Kind; !isIntLike(sym.Type.Elem) && k != check.TkEnum && k != check.TkChar {
			return steps
		}
		unsup := t.unsup
		low, high := t.expr(r.Low), t.expr(r.High)
		span = ePrim("sub", high, low)
		if t.unsup != unsup {
			t.unsup = unsup
			return steps
		}
		if isIntLike(sym.Type.Elem) && t.immutableRangeEnd(r.Low) && t.immutableRangeEnd(r.High) {
			if t.rangeEnds == nil {
				t.rangeEnds = map[*check.Symbol][2]T{}
			}
			t.rangeEnds[sym] = [2]T{low, high}
		}
	case *parse.AttrExpr:
		// `T'range`: the whole of a range type, which holds a value
		id, ok := r.X.(*parse.IdentExpr)
		if !ok || r.Attr.Name != "range" || t.cr.Refs[id] == nil || t.cr.Refs[id].Kind != check.SymType {
			return steps
		}
		span = eVal(valInt(big.NewInt(0)))
	default:
		return steps
	}
	if t.rangeSpan == nil {
		t.rangeSpan = map[*check.Symbol]string{}
	}
	name := local(sym.Name) + "'span"
	t.rangeSpan[sym] = name
	return append(steps, sDecl(name, tyIntegral, span))
}

// An endpoint can be reused for a stored range only when its value
// cannot change between the binding and the later selection.
func (t *translator) immutableRangeEnd(e parse.Expr) bool {
	switch x := e.(type) {
	case *parse.IntLiteral:
		return true
	case *parse.IdentExpr:
		sym := t.cr.Refs[x]
		return sym != nil && !sym.Mutable && !t.cr.ReassignedLocals[sym.Decl] &&
			(sym.Kind == check.SymConstant || sym.Kind == check.SymVariable || sym.Kind == check.SymParameter)
	case *parse.UnaryExpr:
		return (x.Op == scan.PLUS || x.Op == scan.MINUS) && t.immutableRangeEnd(x.X)
	case *parse.BinaryExpr:
		return (x.Op == scan.PLUS || x.Op == scan.MINUS) && t.immutableRangeEnd(x.Left) && t.immutableRangeEnd(x.Right)
	}
	return false
}

func (t *translator) typeAttr(x *parse.AttrExpr) (T, bool) {
	id, ok := x.X.(*parse.IdentExpr)
	if !ok {
		if x.Attr.Name == "bits" {
			if sym := t.typeSymOf(x.X); sym != nil {
				if width, ok := reprBits(sym.Type); ok {
					return eVal(valInt(big.NewInt(width))), true
				}
			}
		}
		return nil, false
	}
	if w, ok := t.bitsOf[id.Name.Name]; ok && x.Attr.Name == "bits" {
		return eVal(valInt(big.NewInt(w))), true // an instance's T'bits (externAt)
	}
	sym := t.cr.Refs[id]
	if sym == nil || sym.Type == nil {
		return nil, false
	}
	ti := sym.Type
	switch {
	case sym.Kind == check.SymType:
	case sym.Kind == check.SymTypeParam && t.subst != nil && t.subst[id.Name.Name] != nil:
		// a type parameter of an instance is its type argument (#837)
		ti = t.subst[id.Name.Name]
	default:
		return nil, false
	}
	if x.Attr.Name == "bits" {
		if width, ok := reprBits(ti); ok {
			return eVal(valInt(big.NewInt(width))), true
		}
		return nil, false
	}
	var lo, hi int64
	switch ti.Kind {
	case check.TkRange:
		lo, hi = ti.Low, ti.High
	case check.TkByte:
		lo, hi = 0, 255
	case check.TkIntegral, check.TkCountable:
		// a word or wide range (#514; finding #825: Word64'last of
		// 0 .. 2 ** 64 - 1)
		blo, bhi, ok := check.ExactBounds(ti)
		if !ok {
			return nil, false
		}
		switch x.Attr.Name {
		case "first":
			return eVal(valInt(blo)), true
		case "last":
			return eVal(valInt(bhi)), true
		case "count":
			return eVal(valInt(new(big.Int).Add(new(big.Int).Sub(bhi, blo), big.NewInt(1)))), true
		}
		return nil, false
	case check.TkChar:
		// a glyph subset `"0".."9" except (...)` (R-02-SUBSET-1): its first and last code points and the
		// number of code points between them less the excluded ones
		if !ti.CharSubset || t.proof {
			return nil, false
		}
		switch x.Attr.Name {
		case "first":
			return eVal(valInt(big.NewInt(ti.Low))), true
		case "last":
			return eVal(valInt(big.NewInt(ti.High))), true
		case "count":
			return eVal(valInt(big.NewInt(ti.High - ti.Low + 1 - int64(len(ti.CharHoles))))), true
		}
		return nil, false
	case check.TkEnum:
		if x.Attr.Name == "count" && !ti.EnumSubset {
			return eVal(valInt(big.NewInt(int64(len(ti.EnumNames))))), true
		}
		return nil, false
	default:
		return nil, false
	}
	switch x.Attr.Name {
	case "first":
		return eVal(valInt(big.NewInt(lo))), true
	case "last":
		return eVal(valInt(big.NewInt(hi))), true
	case "count":
		return eVal(valInt(new(big.Int).Add(new(big.Int).Sub(big.NewInt(hi), big.NewInt(lo)), big.NewInt(1)))), true
	}
	return nil, false
}

// callArgs: a call's arguments, the receiver first for a method call
// `x.f(...)` on a value.
func (t *translator) callArgs(c *parse.CallExpr) ([]parse.Expr, bool) {
	var out []parse.Expr
	if m, ok := c.Func.(*parse.MemberExpr); ok {
		recv := true
		if id, ok := m.Object.(*parse.IdentExpr); ok {
			if s := t.cr.Refs[id]; s == nil || (s.Kind != check.SymVariable && s.Kind != check.SymParameter) {
				recv = false
			}
		}
		if recv {
			out = append(out, m.Object)
		}
	}
	for _, a := range c.Args {
		if a.Name.Name != "" || a.Mutable || a.KeyExpr != nil {
			return nil, false
		}
		out = append(out, a.Value)
	}
	return out, true
}

// subCollectionOps: library operations whose result holds only entries of
// their first argument, so it is in that argument's type.
var subCollectionOps = map[string]bool{
	"remove": true, "where": true, "take": true, "skip": true, "reverse": true,
	"sort": true, "sorted": true, "order_by": true, "order_by_descending": true,
	"distinct": true, "take_while": true, "skip_while": true,
}

// collectionTypeExpr: the List or Set type an expression `List(T)` / `Set(T)`
// names (the receiver of `List(T).fill(n, v)`), or nil.
func (t *translator) collectionTypeExpr(e parse.Expr) *check.TypeInfo {
	c, ok := e.(*parse.CallExpr)
	if !ok || len(c.Args) != 1 {
		return nil
	}
	f, ok := c.Func.(*parse.IdentExpr)
	if !ok || (f.Name.Name != "List" && f.Name.Name != "Set") {
		return nil
	}
	if fs := t.cr.Refs[f]; fs == nil || fs.Kind != check.SymType {
		return nil
	}
	a, ok := c.Args[0].Value.(*parse.IdentExpr)
	if !ok {
		return nil
	}
	as := t.cr.Refs[a]
	if as == nil || as.Type == nil {
		return nil
	}
	elem := as.Type
	switch {
	case as.Kind == check.SymType:
	case as.Kind == check.SymTypeParam && t.subst != nil && t.subst[a.Name.Name] != nil:
		elem = t.subst[a.Name.Name] // `List(T)` in an instance of a generic body
	default:
		return nil
	}
	kind := check.TkSequence
	if f.Name.Name == "Set" {
		kind = check.TkSet
	}
	return &check.TypeInfo{Kind: kind, Elem: elem}
}

// sameTypeResult: the type of a sub-collection operation's result, the
// checked type of its collection argument; nil for any other call.
func (t *translator) sameTypeResult(c *parse.CallExpr, sym *check.Symbol, sigTy *check.TypeInfo) *check.TypeInfo {
	_, name := t.calleeSym(c)
	if i := strings.LastIndex(name, "."); i >= 0 {
		name = name[i+1:]
	}
	m, isMember := c.Func.(*parse.MemberExpr)
	if name == "" && isMember {
		name = m.Member.Name
	}
	if name == "fill" && isMember {
		// `Map(K, V).fill(v)`, `List(T).fill(...)`: a value of the receiver type
		rt := t.collectionTypeExpr(m.Object)
		if rt == nil {
			rt = t.typeOf(m.Object)
		}
		if rt != nil && t.subst != nil && hasTypeParam(rt, map[*check.TypeInfo]bool{}) {
			rt = check.SubstituteInstance(t.cr, rt, t.subst) // `List(T)` of a generic body's instance
		}
		if rt != nil && !hasTypeParam(rt, map[*check.TypeInfo]bool{}) {
			switch rt.Kind {
			case check.TkSequence, check.TkSet:
				if typeArg(rt, rt.Elem, 0) != nil {
					return rt
				}
			case check.TkCollection:
				if typeArg(rt, rt.Key, 0) != nil && typeArg(rt, rt.Value, 1) != nil {
					return rt
				}
			}
		}
		return nil
	}
	if !subCollectionOps[name] {
		return nil
	}
	if sym != nil {
		if fd := declFn(sym); fd != nil && t.fnName[fd] != "" {
			return nil // a function of this unit: its own signature applies
		}
	}
	if isMember {
		// the chain form `xs.where(p)`, `xs.take(2)` (R-09-QUERY-*): the elements are
		// the receiver's, so the result is a value of the receiver's type
		if name == "remove" {
			return nil
		}
		ot := t.typeOf(m.Object)
		if ot == nil || (ot.Kind != check.TkSequence && ot.Kind != check.TkSet && ot.Kind != check.TkCollection) {
			// `xs.from(e).where(p)`, `xs.order_by(k).take(2)`: the receiver is a
			// chain step over a List (chainListType)
			if lt := t.chainListType(m.Object); lt != nil {
				ot = lt
			} else if ct := t.chainSeqType(m.Object, 0); ct != nil {
				// a chain step over a Map, a select of a binder, a
				// step over a step (finding #972)
				ot = ct
			} else if et := t.rangeChainElem(m.Object); et != nil {
				// `(lo..hi).from(i).order_by(k)`: the range's values, ordered or
				// filtered, materialised as a List (R-09-QUERY-3)
				ot = &check.TypeInfo{Kind: check.TkSequence, Elem: et}
			}
		}
		if ot == nil || hasTypeParam(ot, map[*check.TypeInfo]bool{}) {
			return nil
		}
		switch ot.Kind {
		case check.TkSequence, check.TkSet, check.TkCollection:
			return ot
		}
		return nil
	}
	if _, isIdent := c.Func.(*parse.IdentExpr); !isIdent || len(c.Args) == 0 {
		return nil
	}
	as := c.Args
	at := t.typeOf(as[0].Value)
	if at == nil || hasTypeParam(at, map[*check.TypeInfo]bool{}) {
		return nil
	}
	switch at.Kind {
	case check.TkSequence, check.TkSet, check.TkCollection:
		return at
	}
	return nil
}

// setOpResult: the type of `xs.union(ys)`, `xs.intersect(ys)` and
// `xs.difference(ys)` (R-17-QUERY-11) where the checker leaves the result
// untyped: each keeps only elements of its first operand (`intersect`,
// `difference`) or of either operand (`union`), so the result holds the
// elements of the operands' List type, which the call's operands already
// carry (R-00-VERIFY-5: a library result is known by its declared type).
// `union` needs both operands in one type (one `T`, no wider common type is
// computed); the operations have no `require`, so no obligation is dropped.
// Nil for any other call, for a function of this unit, for a generic operand
// type and for a second operand of another type.
func (t *translator) setOpResult(c *parse.CallExpr, sym *check.Symbol) *check.TypeInfo {
	var name string
	var operands []parse.Expr
	switch f := c.Func.(type) {
	case *parse.MemberExpr:
		name = f.Member.Name
		operands = append(operands, f.Object)
	case *parse.IdentExpr:
		name = f.Name.Name
	default:
		return nil
	}
	if name != "union" && name != "intersect" && name != "difference" {
		return nil
	}
	if !positionalArgs(c) {
		return nil
	}
	for _, a := range c.Args {
		operands = append(operands, a.Value)
	}
	if len(operands) != 2 {
		return nil
	}
	if sym != nil {
		if fd := declFn(sym); fd != nil && t.fnName[fd] != "" {
			return nil // a function of this unit: its own signature applies
		}
	}
	at, bt := t.typeOf(operands[0]), t.typeOf(operands[1])
	if at == nil || bt == nil || at.Kind != check.TkSequence || bt.Kind != check.TkSequence ||
		hasTypeParam(at, map[*check.TypeInfo]bool{}) || hasTypeParam(bt, map[*check.TypeInfo]bool{}) {
		return nil
	}
	ae, _ := Encode(t.ty(at, c))
	be, _ := Encode(t.ty(bt, c))
	if string(ae) != string(be) {
		return nil
	}
	return at
}

// chainExtremum: `xs.min()`, `xs.max()` of a List, or of a chain over one that
// keeps its length (`xs.from(e).min()`, `xs.order_by(k).max()`): an element of
// the List, in its element type, defined for a non-empty List only (R-17-QUERY-6,
// `require count(s) >= 1`). The call is the synthetic external function
// `ext'...` whose `require` is that count and whose result is the element type,
// so an empty source is an obligation (EmptyCollection) and the value is
// known by its type. A chain with a step that changes the length (`where`,
// `take`) has no known count: the call stays one the analysis does not
// model.
func (t *translator) chainExtremum(c *parse.CallExpr, local bool) (T, bool) {
	m, ok := c.Func.(*parse.MemberExpr)
	if !ok || local || len(c.Args) != 0 || (m.Member.Name != "min" && m.Member.Name != "max") {
		return nil, false
	}
	at := t.chainListType(m.Object)
	if at == nil || at.Kind != check.TkSequence || check.IsBounded(at) || hasTypeParam(at, map[*check.TypeInfo]bool{}) {
		return nil, false
	}
	elem := typeArg(at, at.Elem, 0)
	if elem == nil || elem.Kind == check.TkBad || hasTypeParam(elem, map[*check.TypeInfo]bool{}) {
		return nil, false
	}
	lt, et := t.ty(at, c), t.ty(elem, c)
	ps := []T{param("p1", lt, false)}
	enc, _ := Encode(ps)
	encR, _ := Encode(et)
	key := fmt.Sprintf("ext'%s'%x", m.Member.Name, hashOf(string(enc)+string(encR)))
	if !t.px.lib[key] {
		t.px.lib[key] = true
		req := []T{ePrim("le", eVal(valInt(big.NewInt(1))), ePrim("count", eVar("p1")))}
		f := fn(key, ps, et, req, nil, nil).(map[string]T)
		f["external"] = true
		t.px.fns = append(t.px.fns, f)
	}
	return eCall(key, []T{t.expr(t.peelFrom(m.Object))}), true
}

// rememberProofInteger records the actual literal emitted by a stable declaration.
// The declaration still checks its binding to the declared type.
func (t *translator) rememberProofInteger(decl parse.Node, sym *check.Symbol, value T) {
	delete(t.proofIntegerLocals, sym)
	d, ok := decl.(*parse.TypedVarDecl)
	if !ok || d.CtorField || sym.Mutable || t.cr.ReassignedLocals[decl] || !isIntLike(sym.Type) {
		return
	}
	n := t.initializedInteger(d.Init, value)
	if n == nil {
		return
	}
	if t.proofIntegerLocals == nil {
		t.proofIntegerLocals = make(map[*check.Symbol]*big.Int)
	}
	t.proofIntegerLocals[sym] = n
}

// initializedInteger evaluates only the literal and total integer arithmetic
// that the translator already emitted. AST references keep distinct bindings
// separate, and checked conversions retain their original proof obligations.
func (t *translator) initializedInteger(source parse.Expr, value T) *big.Int {
	term, _ := value.(map[string]T)
	if term["val"] != nil {
		n, _ := litIntTerm(term)
		return n
	}
	if term["var"] != nil {
		return t.proofLocalMapKey(source)
	}
	expr, ok := source.(*parse.BinaryExpr)
	if !ok {
		return nil
	}
	prim, _ := term["prim"].(map[string]T)
	args, _ := prim["args"].([]T)
	if len(args) != 2 {
		return nil
	}
	op, _ := prim["op"].(string)
	if op != "add" && op != "sub" && op != "mul" {
		return nil
	}
	left := t.initializedInteger(expr.Left, args[0])
	right := t.initializedInteger(expr.Right, args[1])
	if left == nil || right == nil {
		return nil
	}
	switch op {
	case "add":
		return new(big.Int).Add(left, right)
	case "sub":
		return new(big.Int).Sub(left, right)
	default:
		return new(big.Int).Mul(left, right)
	}
}

func (t *translator) mapKey(e parse.Expr, kt *check.TypeInfo) T {
	if n := t.proofIntegerMapKey(e, kt); n != nil {
		return eVal(valInt(n))
	}
	return t.expr(e)
}

// proofIntegerMapKey exposes an exact integer to the existing literal-key
// proof. A conversion is folded only when its exact value fits the target.
func (t *translator) proofIntegerMapKey(e parse.Expr, kt *check.TypeInfo) *big.Int {
	if !t.proof || !isIntLike(kt) {
		return nil
	}
	if n := t.proofLocalMapKey(e); n != nil {
		return n
	}
	at := t.typeOf(e)
	if at == nil {
		return nil
	}
	arg, ok := t.bindingConversion(e, at)
	if !ok {
		return nil
	}
	n := t.proofLocalMapKey(arg)
	if n == nil {
		n, _ = intLit(arg)
	}
	if n == nil {
		return nil
	}
	lo, hi, bounded := check.ExactBounds(at)
	if at.Kind == check.TkRange && at.BoundsExact {
		lo, hi, bounded = big.NewInt(at.Low), big.NewInt(at.High), true
	}
	if bounded && lo.Cmp(n) <= 0 && n.Cmp(hi) <= 0 {
		return n
	}
	return nil
}

func (t *translator) proofLocalMapKey(e parse.Expr) *big.Int {
	id, ok := e.(*parse.IdentExpr)
	if !ok || t.rename[id.Name.Name] != "" {
		return nil
	}
	return t.proofIntegerLocals[t.cr.Refs[id]]
}

// mapLiteralProof: `Map(k = v, ...)` with any keys, as insertions.
func (t *translator) mapLiteralProof(c *parse.CallExpr, mt *check.TypeInfo) (T, bool) {
	kt := typeArg(mt, mt.Key, 0)
	vt := typeArg(mt, mt.Value, 1)
	acc := eVal(valMap(nil))
	for _, a := range c.Args {
		var key T
		switch {
		case a.KeyExpr != nil:
			// A multi-entry literal can raise DuplicateKey before any later use.
			if len(c.Args) == 1 {
				if n := t.proofIntegerMapKey(a.KeyExpr, kt); n != nil {
					key = eVal(valInt(n))
				}
			}
			if key == nil {
				key = t.numOperand(a.KeyExpr, kt)
			}
		case a.KeyText && kt != nil && check.IsText(kt):
			key = t.textLit(a.Name.Name)
		case a.KeyText && (kindOf(kt) == nkDec || kindOf(kt) == nkFloat):
			// a numeric key of a decimal or float key type, `Map(0.10 = v)`
			v, ok := numLit(&parse.RealLiteral{Text: a.Name.Name}, kt)
			if !ok {
				return nil, false
			}
			key = eVal(v)
		case a.KeyText:
			n, ok := new(big.Int).SetString(a.Name.Name, 0)
			if !ok {
				return nil, false
			}
			key = eVal(valInt(n))
		case a.Name.Name != "" && kt != nil && kt.Kind == check.TkEnum && !kt.EnumSubset:
			// an enumeration literal key, `Map(Monday = v)`
			k := -1
			for i, n := range kt.EnumNames {
				if n == a.Name.Name {
					k = i
				}
			}
			if k < 0 {
				return nil, false
			}
			key = eVal(valLit(t.nameOf(kt), k))
		default:
			return nil, false
		}
		var value T
		if t.optPromotion(vt, a.Value) {
			elem := typeArg(vt, vt.Elem, 0)
			value = promoted(t.numOperand(a.Value, elem))
		} else {
			value = t.numOperand(a.Value, vt)
		}
		acc = ePrim("insert", acc, key, value)
	}
	return acc, true
}

func isRealLit(e parse.Expr) bool {
	_, ok := e.(*parse.RealLiteral)
	return ok
}

func describe(n parse.Node) string {
	if e, ok := n.(parse.Expr); ok {
		if s, ok := sourceText(e); ok {
			return s
		}
	}
	s := fmt.Sprintf("%T", n)
	return strings.TrimPrefix(s, "*parse.")
}

// sourceOps spells the binary and unary operators sourceText renders.
var sourceOps = map[scan.TokenKind]string{
	scan.PLUS: "+", scan.MINUS: "-", scan.STAR: "*", scan.SLASH: "/", scan.STARSTAR: "**",
	scan.AMP: "&", scan.EQEQ: "==", scan.SLASHEQ: "<>", scan.LT: "<", scan.GT: ">",
	scan.LTEQ: "<=", scan.GTEQ: ">=",
}

// sourceText renders an expression in Brava syntax for a diagnostic (finding
// #2257: a construct the analysis does not model was named by its AST node,
// `<BinaryExpr: ...>`); false for a form it does not render.
func sourceText(e parse.Expr) (string, bool) {
	op := func(k scan.TokenKind) (string, bool) {
		if s, ok := sourceOps[k]; ok {
			return s, true
		}
		if name := k.String(); strings.HasPrefix(name, "KW_") {
			return strings.ToLower(strings.TrimPrefix(name, "KW_")), true
		}
		return "", false
	}
	switch x := e.(type) {
	case *parse.IdentExpr:
		return x.Name.Name, x.Name.Name != ""
	case *parse.IntLiteral:
		return x.Text, x.Text != ""
	case *parse.BinaryExpr:
		o, ok := op(x.Op)
		l, lok := sourceText(x.Left)
		r, rok := sourceText(x.Right)
		if !ok || !lok || !rok {
			return "", false
		}
		s := l + " " + o + " " + r
		if x.Parenthesised {
			s = "(" + s + ")"
		}
		return s, true
	case *parse.UnaryExpr:
		o, ok := op(x.Op)
		v, vok := sourceText(x.X)
		if !ok || !vok {
			return "", false
		}
		if x.Op != scan.MINUS {
			o += " "
		}
		return o + v, true
	case *parse.MemberExpr:
		o, ok := sourceText(x.Object)
		return o + "." + x.Member.Name, ok
	case *parse.AttrExpr:
		o, ok := sourceText(x.X)
		return o + "'" + x.Attr.Name, ok
	case *parse.ExistenceExpr:
		o, ok := sourceText(x.X)
		return o + "?", ok
	case *parse.IndexExpr:
		if x.Via != "" {
			return "", false
		}
		a, aok := sourceText(x.Array)
		i, iok := sourceText(x.Index)
		return a + "[" + i + "]", aok && iok
	case *parse.RangeExpr:
		l, lok := sourceText(x.Low)
		h, hok := sourceText(x.High)
		return l + ".." + h, lok && hok
	case *parse.CallExpr:
		f, ok := sourceText(x.Func)
		if !ok || len(x.TypeArgs) > 0 {
			return "", false
		}
		args := make([]string, len(x.Args))
		for i, a := range x.Args {
			v, ok := sourceText(a.Value)
			if !ok {
				return "", false
			}
			switch {
			case a.From:
				v = "from " + v
			case a.Name.Name != "":
				v = a.Name.Name + " = " + v
			}
			if a.Mutable {
				v = "mutable " + v
			}
			args[i] = v
		}
		return f + "(" + strings.Join(args, ", ") + ")", true
	}
	return "", false
}

func (t *translator) orderArgsQuiet(c *parse.CallExpr, params []parse.Parameter) ([]parse.Argument, bool) {
	if len(c.Args) != len(params) {
		return nil, false
	}
	out := make([]parse.Argument, len(params))
	filled := make([]bool, len(params))
	for i, a := range c.Args {
		k := i
		if a.Name.Name != "" {
			k = -1
			for j, p := range params {
				if p.Name.Name == a.Name.Name {
					k = j
				}
			}
			if k < 0 || filled[k] {
				return nil, false
			}
		}
		out[k], filled[k] = a, true
	}
	return out, true
}

func positionalArgs(c *parse.CallExpr) bool {
	for _, a := range c.Args {
		if a.Name.Name != "" || a.Mutable || a.KeyExpr != nil {
			return false
		}
	}
	return true
}

func fltConst(single bool, x float64) T {
	if single {
		return eVal(valFlt(true, math.Float64bits(float64(float32(x)))))
	}
	return eVal(valFlt(false, math.Float64bits(x)))
}

func (t *translator) proofCall(c *parse.CallExpr, ti *check.TypeInfo, why string) T {
	r := t.proofCall0(c, ti, why)
	if a, ok := t.approxInstance(c, ti, r); ok {
		return a
	}
	if m, ok := r.(map[string]T); ok {
		if a, ok := m["call"].(map[string]T); ok {
			if n, _ := a["fn"].(string); t.px.instNames[n] || strings.HasPrefix(n, "len'") {
				// a generic callee's instance: its result is in the instance type
				return r
			}
		}
	}
	// a generic callee's result is in the instantiated type (the checker's
	// type of the call), not in its type parameter
	if m, ok := r.(map[string]T); ok && ti != nil && ti.Kind != check.TkUnit && ti.Kind != check.TkBad && !hasTypeParam(ti, map[*check.TypeInfo]bool{}) {
		if _, isCall := m["call"]; isCall {
			if sym, _ := t.calleeSym(c); sym != nil && sym.Type != nil && sym.Type.Kind == check.TkFunc &&
				len(sym.Type.Returns) == 1 && hasTypeParam(sym.Type.Returns[0], map[*check.TypeInfo]bool{}) {
				return eOpaque(t.ty(ti, c), []T{r}, "a generic result", "", true)
			}
		}
	}
	return r
}

// yieldCollected: a call of a yield function bound where a List or Set is
// expected is the iterable of what it yields, collected into that slot (the
// target type directs the collect, §9.6): a value of the slot's type; the call
// (its require, its arguments) is evaluated.
func (t *translator) yieldCollected(e parse.Expr, slot *check.TypeInfo) (T, bool) {
	c, ok := e.(*parse.CallExpr)
	if !ok || !t.proof || slot == nil || (slot.Kind != check.TkSequence && slot.Kind != check.TkSet) ||
		hasTypeParam(slot, map[*check.TypeInfo]bool{}) {
		return nil, false
	}
	sym, _ := t.calleeSym(c)
	if sym == nil {
		return nil, false
	}
	if fd := declFn(sym); fd == nil || !fd.Yields {
		return nil, false
	}
	return eOpaque(t.ty(slot, c), []T{t.expr(e)}, "the values a yield function yields", "", true), true
}

// approxInstance: a Math function written over the library's `Real` and
// called on a value of a digits type T (R-17-MATH-1: generic over the
// argument's type) is the instance at T. The core calls the Real64 body: each
// binary32 argument is widened to its parameter (exact, R-02-FLOAT-CONV-1),
// and the result is bound to T, whose range the lowerer checks after the call
// (check rule_math_approximate.go).
func (t *translator) approxInstance(c *parse.CallExpr, ti *check.TypeInfo, r T) (T, bool) {
	if ti == nil || !check.IsApproximate(ti) {
		return nil, false
	}
	m, ok := r.(map[string]T)
	if !ok {
		return nil, false
	}
	call, ok := m["call"].(map[string]T)
	if !ok {
		return nil, false
	}
	sym, _ := t.calleeSym(c)
	if sym == nil || sym.Type == nil || sym.Type.Kind != check.TkFunc || len(sym.Type.Returns) != 1 {
		return nil, false
	}
	isReal := func(p *check.TypeInfo) bool { return p != nil && p.Kind == check.TkReal && !check.IsApproximate(p) }
	if !isReal(sym.Type.Returns[0]) {
		return nil, false
	}
	args, ok := call["args"].([]T)
	if !ok || len(args) != len(c.Args) || len(args) != len(sym.Type.Params) {
		return nil, false
	}
	out := make([]T, len(args))
	widened := false
	for i, a := range args {
		out[i] = a
		if pt := sym.Type.Params[i]; isReal(pt) {
			if at := t.typeOf(c.Args[i].Value); at != nil && check.IsSingle(at) {
				out[i] = eConv(t.ty(pt, c), a, 0)
				widened = true
			}
		}
	}
	if !widened {
		return nil, false // a binary64 T: the Real64 call as it is
	}
	fnName, _ := call["fn"].(string)
	if strings.HasPrefix(fnName, "lib'") {
		return nil, false // the library model is already the instance at T
	}
	return eConv(t.ty(ti, c), eCall(fnName, out), 0), true
}

func hasTypeParam(ti *check.TypeInfo, seen map[*check.TypeInfo]bool) bool {
	if ti == nil || seen[ti] {
		return false
	}
	seen[ti] = true
	if ti.Kind == check.TkTypeParam {
		return true
	}
	for _, x := range append([]*check.TypeInfo{ti.Elem, ti.Key, ti.Value}, ti.Params...) {
		if hasTypeParam(x, seen) {
			return true
		}
	}
	return false
}

func (t *translator) proofCall0(c *parse.CallExpr, ti *check.TypeInfo, why string) T {
	sym, name := t.calleeSym(c)
	if r, ok := t.listLengthMeasure(c, sym, name); ok {
		return r
	}
	if name == "Format.to_string" && sym != nil && sym.Kind == check.SymFunction &&
		sym.Decl == nil && len(c.Args) == 1 && positionalArgs(c) {
		arg := c.Args[0].Value
		at := t.typeOf(arg)
		if at != nil && at.Kind == check.TkChar {
			return t.cpText(t.expr(arg))
		}
		if check.IsRangeValue(at) && isIntLike(at.Elem) {
			// The default range formatter prints the two stored numeric
			// bounds, including for an empty range.
			return eOpaque(tyString, []T{t.expr(arg)}, "default numeric range formatting", "", true)
		}
		if at != nil && !check.IsRangeValue(at) &&
			(isIntLike(at) || at.Kind == check.TkBoolean || at.Kind == check.TkDecimal ||
				at.Kind == check.TkReal || at.Kind == check.TkEnum && !at.EnumSubset) {
			// The compiler-provided scalar format is the same as interpolation.
			if v, ok := t.formatValue(arg, c); ok {
				return v
			}
		}
	}
	if result := t.tryReceiveType(c); result != nil {
		return eOpaque(t.ty(result, c), t.childTerms(c), "a nonblocking channel receive", "", true)
	}
	if sig := t.proofFunctionValueType(c); sig != nil && sig.Kind == check.TkFunc &&
		len(c.Args) == len(sig.Params) && positionalArgs(c) {
		args := make([]T, len(c.Args))
		for i, arg := range c.Args {
			args[i] = t.exprAs(arg.Value, sig.Params[i])
		}
		// Function values have already discharged the target's require
		// when formed. Each call still binds arguments to the signature.
		binding := eCall(t.sigFn("function_value", sig, c), args)
		return eOpaque(t.tyOrNil(ti, c), []T{t.expr(c.Func), binding}, "a call through a function value", "", ti != nil)
	}
	short := name
	if i := strings.LastIndex(short, "."); i >= 0 {
		short = short[i+1:]
	}
	// `keys(m)`, `values(m)` of a Map(K, V): a List of its keys or values
	// (§17.1, finding #972), whatever the checker recorded
	if kt := t.mapPartResult(c, name); kt != nil {
		return eOpaque(t.ty(kt, c), t.childTerms(c), "a call of "+name, "", true)
	}
	if sym == nil {
		if m, ok := c.Func.(*parse.MemberExpr); ok {
			// a method call `v.f(args)` (R-07-METHOD): the function the
			// checker resolved, called with the receiver first (callArgs), so
			// its arguments are bound to its parameters and its require is the
			// call's obligation (finding #2095: it was an opaque call)
			if ms := t.cr.MethodOverload[c]; ms != nil && ms.Kind == check.SymFunction && declFn(ms) != nil {
				if id, ok := m.Object.(*parse.IdentExpr); ok {
					if rs := t.cr.Refs[id]; rs != nil && (rs.Kind == check.SymVariable || rs.Kind == check.SymParameter) {
						sym = ms
					}
				}
			}
		}
	}
	var fd *parse.FunctionDecl
	if sym != nil {
		fd = declFn(sym)
	}
	if own := t.ownClassFunc(c, fd); own != nil {
		fd, sym = own, t.cr.Symbols[own]
	} else if fd != nil && t.firstParamClassDiffers(c, sym) {
		// `is_empty(q)` of a PriorityQueue resolved to List's `is_empty`: the
		// lowerer calls the function of the first argument's class (finding
		// #907 item 4), and so does the proof
		if alt := t.classFuncForArg(c, short); alt != nil {
			if cr := t.px.others[alt]; cr != nil {
				fd, sym = alt, cr.Symbols[alt]
			}
		}
	}
	local := fd != nil && t.fnName[fd] != "" && !t.isQueryCount(sym)
	if v, ok := t.discreteEnumTypeCount(c, sym, name); ok {
		return v
	}
	if !local && fd != nil && t.px.libPkg[fd] == "Discrete" {
		switch short {
		case "parse":
			if v, ok := t.discreteIntegerParse(c, short); ok {
				return v
			}
		case "succ", "pred":
			if fd.Body == nil && !fd.IsExternal && !fd.IsSeparate && fd.IntrinsicName == "" &&
				len(c.Args) == 1 && positionalArgs(c) {
				if at := t.typeOf(c.Args[0].Value); at != nil && at.Kind == check.TkEnum && ordinalRangeElem(at) {
					if v, ok := t.discreteStep(c, short); ok {
						return v
					}
				}
			}
		}
	}
	if ti == nil && sym != nil && sym.Kind == check.SymTypeParam && sym.Type != nil && sym.Type.Kind == check.TkTypeParam && t.subst != nil {
		// N(x) through a type parameter of an instance: the conversion to
		// its concrete argument (#835; lower/generic_inst.go, #289)
		if c := check.SubstituteInstance(t.cr, sym.Type, t.subst); c != nil && c.Kind != check.TkTypeParam {
			ti = libraryView(c)
		}
	}
	if id, ok := c.Func.(*parse.IdentExpr); ok && len(c.Args) == 0 && (id.Name.Name == "List" || id.Name.Name == "Set") {
		// the standard library's own `class List(T)` / `class Set(T)`
		// constructed empty (inside package Collections, libraryView): the
		// empty built-in value
		if raw := t.cr.TypeOf[c]; raw != nil && raw.Kind == check.TkClass && t.cr.Refs[id] != nil && t.cr.Refs[id].Kind == check.SymType {
			if id.Name.Name == "List" {
				return eVal(valList(nil))
			}
			return eVal(valSet(nil))
		}
	}
	if sym == nil && fd == nil {
		if r, ok := t.chainSum(c); ok {
			return r
		}
	}
	// an explicit conversion T(x) is a binding (R-02-CONV-2)
	if sym != nil && (sym.Kind == check.SymType || (sym.Kind == check.SymTypeParam && t.subst != nil)) && ti != nil && len(c.Args) == 1 && positionalArgs(c) {
		if r, ok := t.conversion(c, ti); ok {
			return r
		}
	}
	if sym != nil && sym.Kind == check.SymType && ti != nil && ti.Kind == check.TkGroup {
		return t.proofCtor(c, ti)
	}
	if sym != nil && sym.Kind == check.SymType && ti != nil && ti.Kind == check.TkCollection {
		if r, ok := t.mapLiteralProof(c, ti); ok {
			return r
		}
	}
	if !local {
		as, ok := t.callArgs(c)
		if !ok && short == "round" && len(c.Args) == 2 && c.Args[0].Name.Name == "" && c.Args[1].Name.Name == "mode" && !c.Args[0].Mutable && !c.Args[1].Mutable {
			// `round(x, mode = m)`: the mode is named, the value is the first argument
			as, ok = []parse.Expr{c.Args[0].Value, c.Args[1].Value}, true
		}
		if ok {
			switch {
			case short == "round" && len(as) == 2 && ti != nil && (ti.Kind == check.TkIntegral || ti.Kind == check.TkRange):
				// `round(x, mode)` of a decimal x (R-02-CONV-4): x bound to its
				// type (the parameter), then its units divided by 10^places,
				// the result between their floor and their ceiling whatever
				// the mode (Proof.lean `convertTo` to `.integral`)
				if xt := t.typeOf(as[0]); xt != nil && kindOf(xt) == nkDec && xt.DecScale > 0 {
					x := eConv(t.ty(xt, c), t.expr(as[0]), 0)
					return eConv(tyIntegral, x, -xt.DecScale)
				}
				if xt := t.typeOf(as[0]); xt != nil && kindOf(xt) == nkFloat {
					// of a float: between the floor and the ceiling of its value
					return eConv(tyIntegral, eConv(t.ty(xt, c), t.expr(as[0]), 0), 0)
				}
			case short == "count" && len(as) == 1:
				if at := t.typeOf(as[0]); at != nil && ((at.Kind == check.TkRange && at.Elem != nil) || at.Kind == check.TkSequence || at.Kind == check.TkSet || at.Kind == check.TkCollection) {
					return ePrim("count", t.expr(as[0]))
				}
			}
		}
	}
	if r, ok := t.cyclicEnumCall(c, short); ok {
		return r
	}
	if !local && short == "val" && fd != nil && t.px.libPkg[fd] == "Discrete" && len(c.Args) == 2 {
		if r, ok := t.discreteVal(c, short); ok {
			return r
		}
	}
	if !local && short == "round" && fd != nil && t.px.libPkg[fd] == "Math" {
		if r, ok := t.roundDigitsHalfEven(c); ok {
			return r
		}
	}
	if r, ok := t.libAbs(c, short, fd, local, ti); ok {
		return r
	}
	if r, ok := t.libLiteralFloatWhole(c, short, fd, local); ok {
		return r
	}
	if !local && !t.bodiedGeneric(fd) {
		// a Brava-bodied generic is proven by its instance, whose require is
		// the call's obligation (R-00-VERIFY-6); the table models the others
		if r, ok := t.libraryCall(c, short, ti); ok {
			return r
		}
	}
	if r, ok := t.listLengthCall(c, short, local); ok {
		return r
	}
	if r, ok := t.chainExtremum(c, local); ok {
		return r
	}
	if fd == nil && sym != nil && sym.Decl == nil && !local {
		// a universe stub bound to a used class's own function by its first
		// argument (`peek(q)` on a PriorityQueue, finding #694): the class
		// function's require is the call's obligation (R-11-ENSURE-5)
		fd = t.classFuncForArg(c, short)
		if fd == nil {
			// the same for a List argument: `prepend(xs, e)`, `insert`, `merge`
			// are universe stubs; the Collections declaration of the name for
			// a List carries their length contract (R-17-LIST-13, finding #881)
			fd = t.listFuncForArg(c, short)
		}
	}
	if !local && short == "index_of" && fd != nil && fd.Body == nil && t.px.libPkg[fd] == "Collections" && positionalArgs(c) {
		if args, ok := t.callArgs(c); ok && len(args) == 2 {
			if list := t.typeOf(args[0]); list != nil && list.Kind == check.TkSequence {
				elem := typeArg(list, list.Elem, 0)
				if t.primEqual(elem) {
					return eCall(t.listIndexOfFn(list, c), []T{t.expr(args[0]), t.exprAs(args[1], elem)})
				}
			}
		}
	}
	if fd != nil {
		callee := func(as []parse.Expr) string {
			savedAt := t.px.callAt
			t.px.callAt = t.at(c)
			defer func() { t.px.callAt = savedAt }()
			if inst, ok := t.instanceAt(fd, sym, c, as, local); ok {
				return inst
			}
			if local {
				return t.fnName[fd]
			}
			if t.bodiedGeneric(fd) && !t.px.importing && !t.inGenericForm() {
				return t.unformedExtern(fd)
			}
			return t.externAt(fd, c, as)
		}
		if args, ok := t.orderArgsQuiet(c, fd.Params); ok {
			var es []T
			var vs []parse.Expr
			pts := t.paramTys(fd)
			for i, a := range args {
				var x T
				var raw T
				rawOK := false
				if len(pts) == len(args) {
					raw, rawOK = t.runtimeRawAddress(a.Value, pts[i])
				}
				if rawOK {
					x = raw
				} else if len(pts) == len(args) && t.optPromotion(pts[i], a.Value) {
					// Use the optional element's type for a promoted value.
					x = promoted(t.promotedOperand(t.operandIn(a.Value, pts[i]), pts[i], a.Value))
				} else {
					x = t.expr(a.Value)
					if len(pts) == len(args) && textShaped(pts[i], 0) {
						// an untyped unmodelled argument bound to a text-shaped parameter
						x = t.typedByTarget(x, pts[i], a.Value)
					}
				}
				es = append(es, x)
				vs = append(vs, a.Value)
			}
			if len(args) == 1 {
				// `f(T(e))` with f's one parameter of type T: the binding to the
				// parameter is the conversion's range check (core argExpr)
				if ps := t.paramTys(fd); len(ps) == 1 {
					if arg, ok := t.bindingConversion(args[0].Value, ps[0]); ok {
						es[0] = t.expr(arg)
					}
				}
			}
			t.argHoist(c, fd, vs, es)
			return eCall(callee(vs), es)
		}
		if as, ok := t.callArgs(c); ok && len(as) == len(fd.Params) {
			var es []T
			for _, a := range as {
				es = append(es, t.expr(a))
			}
			return eCall(callee(as), es)
		}
		if hasContract(fd.Requires) {
			return eOpaque(t.tyOrNil(ti, c), t.childTerms(c), "a call of "+name,
				"AssertError: the require of "+name+" at this call: the arguments (defaults, named or `mutable` ones) are not mapped to its parameters yet", ti != nil)
		}
	}
	// a callee known by its signature only: its arguments are bound to its
	// parameter types (R-00-VERIFY-4 item 1), its result is in its type
	sigTy := (*check.TypeInfo)(nil)
	if sym != nil && sym.Type != nil && sym.Type.Kind == check.TkFunc && sym.Kind == check.SymFunction {
		sigTy = sym.Type
	} else if sym != nil && (sym.Kind == check.SymVariable || sym.Kind == check.SymParameter) {
		// a call through a function value: its arguments are bound to the
		// value's parameter types as to a function's (R-11-FNTYPE, R-00-VERIFY-4
		// item 1; finding #2095)
		if ft := t.typeOf(c.Func); ft != nil && ft.Kind == check.TkFunc {
			sigTy = ft
		} else if sym.Type != nil && sym.Type.Kind == check.TkFunc {
			sigTy = sym.Type
		}
	} else if sym == nil {
		if ft := t.cr.TypeOf[c.Func]; ft != nil && ft.Kind == check.TkFunc {
			sigTy = ft // a method or a type's function (`String.from_code_point`)
		}
	}
	if t.tyOrNil(ti, c) == nil {
		// a generic library operation whose result has its first argument's type
		// (`remove(m, k)`, `xs.where(p)`, `reverse(xs)`): the result is in the
		// argument's instantiated type (R-00-VERIFY-5)
		if at := t.sameTypeResult(c, sym, sigTy); at != nil {
			return eOpaque(t.ty(at, c), t.childTerms(c), "a call of "+name, "", true)
		}
		if at := t.setOpResult(c, sym); at != nil {
			return eOpaque(t.ty(at, c), t.childTerms(c), "a call of "+name, "", true)
		}
	}
	if sigTy != nil {
		if as, ok := t.callArgs(c); ok && len(as) == len(sigTy.Params) {
			return eCall(t.sigFn(name, sigTy, c), t.numOperands(as, sigTy.Params))
		}
	}
	// a call of a type (a conversion or a construction the core does not
	// model) is bound to that type by its own check (R-02-CONV-2): its
	// result is a value of it
	typed := ti != nil && sym != nil && (sym.Kind == check.SymFunction || sym.Kind == check.SymVariable || sym.Kind == check.SymParameter || sym.Kind == check.SymType)
	if sym == nil && ti != nil {
		typed = true // a universe builtin or method: its declared result (R-00-VERIFY-5)
	}
	if t.tyOrNil(ti, c) == nil {
		// a generic library operation whose result has its first argument's type
		// (`remove(m, k)`, `xs.where(p)`, `reverse(xs)`): the result is in the
		// argument's instantiated type (R-00-VERIFY-5)
		if at := t.sameTypeResult(c, sym, sigTy); at != nil {
			return eOpaque(t.ty(at, c), t.childTerms(c), "a call of "+name, "", true)
		}
	}
	if t.tyOrNil(ti, c) == nil {
		// `xs.where(p).first_or()`, `get(xs, i)`: an element of a List
		if et := t.elemResult(c); et != nil {
			return eOpaque(t.ty(et, c), t.childTerms(c), "a call of "+name, "", true)
		}
		// `m.from(k, v).where(p).select(v)`: the List of the binder's values
		// (R-09-QUERY-3, finding #972)
		if lt := t.chainSeqType(c, 0); lt != nil && lt.Kind == check.TkSequence {
			return eOpaque(t.ty(lt, c), t.childTerms(c), "a call of "+name, "", true)
		}
		// `xs.where(p).count()`: the length of the chain's values
		if m, ok := c.Func.(*parse.MemberExpr); ok && m.Member.Name == "count" && len(c.Args) == 0 {
			if lt := t.chainSeqType(m.Object, 0); lt != nil {
				return ePrim("count", eOpaque(t.ty(lt, c), t.childTerms(c), "the values of a query chain", "", true))
			}
		}
	}
	r := eOpaque(t.tyOrNil(ti, c), t.childTerms(c), "a call of "+name+": "+why, "", typed)
	if !typed && ti != nil && check.IsText(ti) {
		// a text result the analysis does not model (a library or gateway call): marked as text,
		// so its elements are known CodePoints (finding #1520)
		return ePrim("cpList", r)
	}
	return r
}

func (t *translator) proofFunctionValueType(c *parse.CallExpr) *check.TypeInfo {
	switch callee := c.Func.(type) {
	case *parse.IdentExpr:
		if sym := t.cr.Refs[callee]; sym != nil && (sym.Kind == check.SymVariable || sym.Kind == check.SymParameter) {
			if ti := t.typeOf(callee); ti != nil {
				return ti
			}
			return sym.Type
		}
	case *parse.MemberExpr:
		if ti := t.typeOf(callee.Object); ti != nil && (ti.Kind == check.TkGroup || ti.Kind == check.TkClass) {
			for _, field := range ti.Fields {
				if field.Name == callee.Member.Name {
					return field.Type
				}
			}
		}
	}
	return nil
}

// elemResult: the result type of a library call that yields an element of a
// List, which the checker leaves untyped: the chain's `first_or`, and
// `get(xs, i)` of a List, an `@T` (R-17-LIST-*, finding #907 item 3).
func (t *translator) elemResult(c *parse.CallExpr) *check.TypeInfo {
	if r := t.chainElemResult(c); r != nil {
		return r
	}
	if m, ok := c.Func.(*parse.MemberExpr); ok && m.Member.Name == "reduce" && len(c.Args) == 2 && positionalArgs(c) {
		// `xs.reduce(init, f)`: a value of the accumulator's type, init's
		// (Query.reduce returns its A)
		if at := t.typeOf(c.Args[0].Value); at != nil && at.Kind != check.TkBad && at.Kind != check.TkFunc &&
			!hasTypeParam(at, map[*check.TypeInfo]bool{}) {
			return at
		}
	}
	id, ok := c.Func.(*parse.IdentExpr)
	if ok && id.Name.Name == "flat_map" && len(c.Args) == 2 && positionalArgs(c) {
		// `flat_map(xs, f)` of a named function f: the List f returns
		// (Query.flat_map returns List(U), f: function(T) return List(U))
		if fid, isID := c.Args[1].Value.(*parse.IdentExpr); isID {
			if fs := t.cr.Refs[fid]; fs != nil && fs.Kind == check.SymFunction && fs.Type != nil &&
				fs.Type.Kind == check.TkFunc && len(fs.Type.Returns) == 1 {
				if rt := fs.Type.Returns[0]; rt != nil && rt.Kind == check.TkSequence && !hasTypeParam(rt, map[*check.TypeInfo]bool{}) {
					return rt
				}
			}
		}
		return nil
	}
	if !ok || id.Name.Name != "get" || len(c.Args) != 2 || !positionalArgs(c) {
		return nil
	}
	if sym := t.cr.Refs[id]; sym != nil {
		if fd := declFn(sym); fd != nil && t.fnName[fd] != "" {
			return nil // a function of this unit
		}
	}
	at := t.typeOf(c.Args[0].Value)
	if at == nil || at.Kind != check.TkSequence {
		return nil
	}
	elem := typeArg(at, at.Elem, 0)
	if elem == nil || elem.Kind == check.TkBad || hasTypeParam(elem, map[*check.TypeInfo]bool{}) {
		return nil
	}
	if it := t.typeOf(c.Args[1].Value); it == nil || !isIntLike(it) {
		return nil
	}
	return check.OptionalOf(elem)
}

// chainElemResult: the result type of the chain's terminal `first_or` (no
// require, R-17-QUERY-*): `@T` with no argument, `T` with a default, for T the
// element type of the chain's source; the steps between keep the elements
// (`where`, `take`, `from`, `order_by`, ...). Nil for any other call.
func (t *translator) chainElemResult(c *parse.CallExpr) *check.TypeInfo {
	m, ok := c.Func.(*parse.MemberExpr)
	if !ok || m.Member.Name != "first_or" || len(c.Args) > 1 {
		return nil
	}
	elem := t.chainElem(m.Object)
	if elem == nil || elem.Kind == check.TkBad || hasTypeParam(elem, map[*check.TypeInfo]bool{}) {
		return nil
	}
	if len(c.Args) == 0 {
		return check.OptionalOf(elem)
	}
	if at := t.typeOf(c.Args[0].Value); at == nil || at.Kind == check.TkFunc {
		return nil // first_or(predicate) is @T, a predicate is an element-bound expression
	}
	return elem
}

// chainElem: the element type of a query chain's source, through the steps
// that keep the elements.
func (t *translator) chainElem(e parse.Expr) *check.TypeInfo {
	if at := t.typeOf(e); at != nil && (at.Kind == check.TkSequence || at.Kind == check.TkSet) {
		return typeArg(at, at.Elem, 0)
	}
	c, ok := e.(*parse.CallExpr)
	if !ok {
		return nil
	}
	m, ok := c.Func.(*parse.MemberExpr)
	if !ok || !(subCollectionOps[m.Member.Name] || listLengthOps[m.Member.Name] || m.Member.Name == "from") {
		return nil
	}
	return t.chainElem(m.Object)
}

// ownClassFunc: inside a package declaring several classes, a call
// `get(b, k)` in class Map's body names the package's first `get` (class
// List's) by its symbol, while the lowerer calls the function of the first
// argument's class. The unit's function of that name whose first parameter
// has the argument's class is the callee (the instance the lowerer calls);
// nil when fd already takes that class, or when not exactly one function
// does.
func (t *translator) ownClassFunc(c *parse.CallExpr, fd *parse.FunctionDecl) *parse.FunctionDecl {
	if fd == nil || len(c.Args) == 0 || len(fd.Params) == 0 {
		return nil
	}
	base := func(ti *check.TypeInfo) *check.TypeInfo {
		if ti != nil && ti.InstanceOf != nil {
			return ti.InstanceOf
		}
		return ti
	}
	at := base(t.cr.TypeOf[c.Args[0].Value])
	if at == nil || at.Kind != check.TkClass {
		return nil
	}
	first := func(f *parse.FunctionDecl) *check.TypeInfo {
		s := t.cr.Symbols[f]
		if s == nil || s.Type == nil || s.Type.Kind != check.TkFunc || len(s.Type.Params) == 0 {
			return nil
		}
		return base(s.Type.Params[0])
	}
	if pt := first(fd); pt == nil || pt.Kind != check.TkClass || pt == at {
		return nil
	}
	var found *parse.FunctionDecl
	for n := range t.cr.Symbols {
		f, ok := n.(*parse.FunctionDecl)
		if !ok {
			continue
		}
		if f.Name.Name != fd.Name.Name || len(f.Params) != len(c.Args) || first(f) != at {
			continue
		}
		if found != nil {
			return nil
		}
		found = f
	}
	return found
}

// libraryCall: library operations whose spec rules state an obligation
// (finding #427's table).
func (t *translator) libraryCall(c *parse.CallExpr, short string, ti *check.TypeInfo) (T, bool) {
	as, ok := t.callArgs(c)
	if !ok || len(as) == 0 {
		return nil, false
	}
	a0 := as[0]
	at := t.typeOf(a0)
	switch short {
	case "sqrt", "ln", "log", "log2", "log10", "asin", "acos":
		if len(as) != 1 {
			return nil, false
		}
		pt := at
		if kindOf(pt) != nkFloat {
			pt = ti
		}
		if kindOf(pt) != nkFloat {
			return nil, false
		}
		single := digitsOf(pt) <= 6
		x := eVar("x")
		var req []T
		switch short {
		case "sqrt": // R-17-MATH-2
			req = []T{ePrim("le", fltConst(single, 0), x)}
		case "asin", "acos": // R-17-MATH-4
			req = []T{ePrim("le", fltConst(single, -1), x), ePrim("le", x, fltConst(single, 1))}
		default: // R-17-MATH-3
			req = []T{ePrim("lt", fltConst(single, 0), x)}
		}
		// The kernel computes in the format's whole range, and the binding of
		// its value to the call's type T is a range check the call makes
		// (`sqrt(x: T) return T`): sqrt(0.25) = 0.5 overflows a T of
		// 0.0..0.25, ln(0.5) < 0 a T of 0.0..1.0. The external's result is
		// therefore the widest float of the format, bounded by what the
		// correctly rounded kernel guarantees (R-17-MATH-12), and the call's
		// value is that result converted to T, an obligation of the call
		// (finding #2265: assuming T's range for the result proved programs
		// that panic RangeOverflow).
		maxBits := maxF64
		if single {
			maxBits = maxF32
		}
		wide := tyFloat("", digitsOf(pt), maxBits|1<<63, maxBits)
		r := eVar("result")
		var ens []T
		switch short {
		case "sqrt":
			// the rounding is monotone and 0, 1 and x are floats: 0 <= x < 1
			// gives x <= sqrt(x) <= 1, x >= 1 gives 1 <= sqrt(x) <= x
			one := fltConst(single, 1)
			ens = []T{
				ePrim("le", fltConst(single, 0), r),
				ePrim("or", ePrim("le", r, x), ePrim("le", r, one)),
				ePrim("or", ePrim("le", x, r), ePrim("le", one, r)),
			}
		case "asin": // |asin(x)| <= pi/2 < 1.571
			ens = []T{ePrim("le", fltConst(single, -1.571), r), ePrim("le", r, fltConst(single, 1.571))}
		case "acos": // 0 <= acos(x) <= pi < 3.1416
			ens = []T{ePrim("le", fltConst(single, 0), r), ePrim("le", r, fltConst(single, 3.1416))}
		default:
			// a logarithm of a positive float: log2 of the least subnormal is
			// -1074, of the greatest float below 1024; its sign is that of
			// x - 1 (the rounding is monotone, 0 a float)
			one := fltConst(single, 1)
			zero := fltConst(single, 0)
			ens = []T{
				ePrim("le", fltConst(single, -1075), r), ePrim("le", r, fltConst(single, 1025)),
				ePrim("or", ePrim("le", r, zero), ePrim("le", one, x)),
				ePrim("or", ePrim("le", zero, r), ePrim("le", x, one)),
			}
		}
		// one external per signature, ranges included (finding #2265): two
		// float types of the same digits differ in range, and an external
		// keyed on the digits alone checked one type's argument against the
		// other's parameter range
		pty := t.ty(pt, c)
		enc, _ := Encode(pty)
		key := fmt.Sprintf("%s'%d'%x", short, digitsOf(pt), hashOf(string(enc)))
		call := eCall(t.libFnEns(key, pty, wide, req, ens), []T{t.numOperand(a0, pt)})
		to := pt
		if kindOf(ti) == nkFloat {
			to = ti
		}
		return eConv(t.ty(to, c), call, 0), true
	case "parse":
		// R-17-DISC-2: parse requires a string that is the image of a value of
		// T: a literal that names one, or `image(v)` of a value of T; any other
		// string would be an AssertError (finding #870), use try_parse
		if len(as) == 2 {
			var pt *check.TypeInfo
			if id, ok := as[0].(*parse.IdentExpr); ok {
				if s := t.cr.Refs[id]; s != nil && s.Kind == check.SymType {
					pt = s.Type
				}
			}
			if pt != nil && (pt.Kind == check.TkEnum || pt.Kind == check.TkRange) {
				if t.isImageOf(as[1], pt) {
					return eOpaque(t.tyOrNil(ti, c), t.childTerms(c), "parse", "", ti != nil), true
				}
				return eOpaque(t.tyOrNil(ti, c), t.childTerms(c), "parse",
					"AssertError: parse needs a string proven to be the image of a value of "+t.nameOf(pt)+": a literal that names one, or image(v) of a value of it (R-17-DISC-2); use try_parse for input", ti != nil), true
			}
		}
	case "single", "average", "min_by", "max_by", "reduce", "first", "last":
		// R-17-QUERY-3..6, R-17-LIST-2: a non-empty operation
		if at == nil || (at.Kind != check.TkSequence && at.Kind != check.TkSet) {
			return nil, false
		}
		args := []T{ePrim("first", t.expr(a0))}
		for _, a := range as[1:] {
			args = append(args, t.expr(a))
		}
		return eOpaque(t.tyOrNil(ti, c), args, "the "+short+" of a collection", "", ti != nil), true
	case "remove":
		if len(as) == 2 && at != nil && at.Kind == check.TkSequence {
			return ePrim("remove", t.expr(a0), t.expr(as[1])), true // R-17-LIST-4
		}
	case "insert":
		if len(as) == 3 && at != nil && at.Kind == check.TkSequence && !check.IsBounded(at) && t.intOperand(as[1]) {
			return t.insertTerm(at, c, as), true
		}
		if len(as) == 3 && at != nil && at.Kind == check.TkSequence {
			// R-17-LIST-3 requires an existing position. Reuse the
			// subscript obligation, including dependent Position evidence.
			args := []T{ePrim("index", t.expr(a0), t.expr(as[1])), t.expr(as[2])}
			return eOpaque(t.ty(at, c), args, "a List insertion", "", true), true
		}
	case "succ", "pred":
		if at != nil && at.Kind == check.TkEnum {
			return eOpaque(t.tyOrNil(ti, c), t.childTerms(c), short,
				"RangeOverflow: "+short+" needs its argument proven not to be the "+map[string]string{"succ": "last", "pred": "first"}[short]+" literal; enumeration values are not intervals in the analysis (R-17-DISC-2)", true), true
		}
	}
	return nil, false
}

// conversion: T(x) for a range, float or decimal T is a binding of x to T.
func (t *translator) conversion(c *parse.CallExpr, target *check.TypeInfo) (T, bool) {
	arg := c.Args[0].Value
	at := t.typeOf(arg)
	if t.proof && hwUnsigned64(target) && at != nil && (at.HardwareName == "Pointer" || hwUnsigned64(at) || check.IsWord(at)) {
		// `Hardware.Uint64(p)` of a pointer or of another unsigned 64-bit
		// value: the same bits, total (finding #970), a value of
		// 0..2 ** 64 - 1 by its type (R-00-VERIFY-5)
		hi := new(big.Int).Sub(new(big.Int).Lsh(big.NewInt(1), 64), big.NewInt(1))
		return eOpaque(tyRange("Hardware.Uint64", big.NewInt(0), hi), []T{t.expr(arg)},
			"an unsigned 64-bit reading", "", true), true
	}
	// a wide range (#514) or an unsigned 64-bit word range (#506, `0..2 ** 63`,
	// Bits.Word64): an integer range too, so the same binding (finding #870: a
	// word range was left to the typed-opaque fallback, which assumed the result
	// in range and raised no obligation)
	wide := (target.Kind == check.TkIntegral || target.Kind == check.TkCountable) &&
		(target.WideLow != nil && target.WideHigh != nil || check.IsWord(target))
	// `Count(x)`, the legacy `Count` read as 0 .. 2**63 - 1 (finding #2380
	// ruling 3): the binding of x
	countable := target.Kind == check.TkCountable && t.countableBounded() && !check.IsWide(target)
	if wide || countable || target.Kind == check.TkRange || target.Kind == check.TkByte {
		if isRealLit(arg) {
			return nil, false
		}
		v := t.expr(arg)
		if at != nil && at.Kind == check.TkBoolean {
			v = t.boolToInt(v)
		}
		return eConv(t.ty(target, c), v, 0), true
	}
	switch target.Kind {
	case check.TkBoolean:
		if at != nil && at.Kind == check.TkBoolean {
			return t.expr(arg), true
		}
		if t.intOperand(arg) {
			// The integer must fit the Boolean ranks before testing its value.
			one := big.NewInt(1)
			rank := eConv(tyRange("", big.NewInt(0), one), t.expr(arg), 0)
			return ePrim("eq", rank, eVal(valInt(one))), true
		}
	case check.TkReal:
		return eConv(t.ty(target, c), t.numOperand(arg, target), 0), true
	case check.TkDecimal:
		switch {
		case isNumLit(arg):
			if v, ok := numLit(arg, target); ok {
				return eConv(t.ty(target, c), eVal(v), 0), true
			}
		case kindOf(at) == nkDec && at.DecScale <= target.DecScale:
			return eConv(t.ty(target, c), t.expr(arg), target.DecScale-at.DecScale), true
		case isIntLike(at):
			return eConv(t.ty(target, c), t.expr(arg), target.DecScale), true
		}
		return eOpaque(t.ty(target, c), []T{t.expr(arg)}, "a conversion to a decimal from "+check.DisplayName(t.cr, at), "", false), true
	case check.TkEnum:
		if target.EnumSubset {
			return eOpaque(t.ty(target, c), []T{t.expr(arg)}, "a narrowing to an enumeration subset",
				"RangeOverflow: narrowing to the enumeration subset "+t.nameOf(target)+" needs the value proven in the subset; enumeration values are not intervals in the analysis (R-02-SUBSET-2); use "+t.nameOf(target)+"'try", true), true
		}
	}
	return nil, false
}

// hwUnsigned64: Hardware.Uint64 (a bound-less integral of the checker).
func hwUnsigned64(ti *check.TypeInfo) bool {
	return ti != nil && ti.Kind == check.TkIntegral && ti.HwBits == 64 && !ti.HwSigned && ti.HardwareName == "Uint64"
}

// proofCtor: a group constructor the core translation does not cover; each
// field given is bound when the record is, a defaulted one is in its type.
func (t *translator) proofCtor(c *parse.CallExpr, gt *check.TypeInfo) T {
	vals := map[string]parse.Expr{}
	var extra []T
	var template parse.Expr
	for i, a := range c.Args {
		switch {
		case i == 0 && t.ctorTemplateArg(a, gt):
			// `G(from old, f = v)` (R-04-TEMPLATE-1): the template, not the
			// first field (finding #2258: it was bound to the first field)
			template = a.Value
		case a.Name.Name != "":
			vals[a.Name.Name] = a.Value
		case i < len(gt.Fields) && a.KeyExpr == nil:
			vals[gt.Fields[i].Name] = a.Value
		default:
			extra = append(extra, t.expr(a.Value))
		}
	}
	// a template that is a path (a variable, a field, an element) is read
	// again for each field it gives: reading a path has no effect, and its
	// obligations (an element's index) are the template's own; any other
	// template is evaluated once, each field it gives a value of the field's
	// declared type (R-00-VERIFY-5)
	var tmplPath bool
	if template != nil {
		if tmplPath = t.readPath(template); !tmplPath {
			extra = append(extra, t.expr(template))
		}
	}
	fs := t.layout(gt)
	names := make([]string, len(fs))
	es := make([]T, len(fs))
	for i, f := range fs {
		names[i] = f.Name
		if v, ok := vals[f.Name]; ok {
			if t.optPromotion(f.Type, v) {
				// a `T` value for an `@T` field is promoted (R-08-PROMOTE-1,
				// finding #910)
				es[i] = t.exprAs(v, f.Type)
			} else {
				es[i] = t.numOperand(v, f.Type)
			}
		} else if tmplPath {
			es[i] = eField(t.expr(template), f.Name)
		} else if template != nil {
			es[i] = eOpaque(t.tyOrNil(f.Type, c), nil, "a field copied from a constructor template", "", true)
		} else {
			es[i] = eOpaque(t.tyOrNil(f.Type, c), nil, "a defaulted field", "", true)
		}
	}
	rec := eRecord(t.nameOf(gt), names, es)
	if len(extra) > 0 {
		return eOpaque(t.ty(gt, c), append(extra, rec), "a constructor template", "", true)
	}
	return rec
}

// ctorTemplateArg: a is the template of a construction of gt: written
// `from` (R-04-TEMPLATE-1), or the unnamed first argument of gt's own type,
// as groupCtor recognises it.
func (t *translator) ctorTemplateArg(a parse.Argument, gt *check.TypeInfo) bool {
	if a.From {
		return true
	}
	if a.Name.Name != "" || a.Mutable || a.KeyExpr != nil {
		return false
	}
	tt := t.typeOf(a.Value)
	return tt != nil && tt.Kind == gt.Kind && check.DisplayName(t.cr, tt) == check.DisplayName(t.cr, gt)
}

// readPath: e is a variable, or a field or an element (by a variable or a
// literal index) of a read path: reading it evaluates nothing but reads.
func (t *translator) readPath(e parse.Expr) bool {
	switch x := e.(type) {
	case *parse.IdentExpr:
		s := t.cr.Refs[x]
		return s != nil && (s.Kind == check.SymVariable || s.Kind == check.SymParameter)
	case *parse.MemberExpr:
		return t.readPath(x.Object)
	case *parse.IndexExpr:
		if x.Via != "" {
			return false
		}
		if _, ok := x.Index.(*parse.IntLiteral); ok {
			return t.readPath(x.Array)
		}
		return t.readPath(x.Array) && t.readPath(x.Index)
	}
	return false
}

// fieldCtor: in proof mode, the call c of a constructor fd of a class read as
// a record (scalarClass) is that record of its arguments when fd only assigns
// each field a parameter of the field's exact type (no require, no locals, not
// a template) and each argument is a variable of that same type. The call
// binds each argument to its parameter and the body each parameter to its
// field, both bindings of a value to its own type, which change nothing and
// cannot fail; nothing is evaluated but the variables. The record then carries
// what the caller knows of each argument (finding #843: `mark`'s
// `ensure is_reading(result)` over `Instant(reading)`), where the call's
// result would be only its declared type.
func (t *translator) fieldCtor(c *parse.CallExpr, fd *parse.FunctionDecl) (T, bool) {
	if !t.proof || fd.Ctor == nil || fd.Ctor.Template || len(fd.Locals) > 0 || fd.Body == nil {
		return nil, false
	}
	for _, r := range fd.Requires {
		if _, isNone := r.(*parse.NoneLit); !isNone {
			return nil, false
		}
	}
	ct := t.typeOf(c)
	if !scalarClass(ct) {
		return nil, false
	}
	fs := t.cr.Symbols[fd]
	if fs == nil || fs.Type == nil || fs.Type.Kind != check.TkFunc || len(fs.Type.Params) != len(fd.Params) || len(c.Args) != len(fd.Params) {
		return nil, false
	}
	stmts := fd.Body.Stmts
	if len(stmts) == 0 {
		return nil, false
	}
	ret, ok := stmts[len(stmts)-1].(*parse.ReturnStmt)
	if !ok || len(ret.Values) != 1 {
		return nil, false
	}
	if _, rct, ok := t.classCtor(ret.Values[0]); !ok || rct != ct {
		return nil, false
	}
	pidx := map[string]int{}
	for i, p := range fd.Params {
		pidx[p.Name.Name] = i
	}
	vals := map[string]parse.Expr{}
	for _, s := range stmts[:len(stmts)-1] {
		d, ok := s.(*parse.TypedVarDecl)
		if !ok || !d.CtorField || d.Init == nil {
			return nil, false
		}
		id, ok := d.Init.(*parse.IdentExpr)
		if !ok {
			return nil, false
		}
		k, ok := pidx[id.Name.Name]
		if !ok || t.cr.Refs[id] == nil || t.cr.Refs[id].Kind != check.SymParameter {
			return nil, false
		}
		sym := t.symFor(d, d.Name.Name)
		pt := fs.Type.Params[k]
		if sym == nil || sym.Type == nil || sym.Type != pt || !fieldValueTy(pt) {
			return nil, false
		}
		a := c.Args[k]
		aid, ok := a.Value.(*parse.IdentExpr)
		if !ok || a.Mutable || a.Name.Name != "" || a.KeyExpr != nil || t.typeOf(aid) != pt {
			return nil, false
		}
		if as := t.cr.Refs[aid]; as == nil || (as.Kind != check.SymVariable && as.Kind != check.SymParameter) {
			return nil, false
		}
		if _, dup := vals[d.Name.Name]; dup {
			return nil, false
		}
		vals[d.Name.Name] = aid
	}
	lay := t.layout(ct)
	if len(lay) != len(vals) {
		return nil, false
	}
	names := make([]string, len(lay))
	es := make([]T, len(lay))
	for i, f := range lay {
		v, ok := vals[f.Name]
		if !ok {
			return nil, false
		}
		names[i] = f.Name
		es[i] = t.expr(v)
	}
	return eRecord(t.classRecordName(ct), names, es), true
}

// ---- statements ------------------------------------------------------------------------

func rootIdent(e parse.Expr) string {
	for {
		switch x := e.(type) {
		case *parse.IdentExpr:
			return x.Name.Name
		case *parse.IndexExpr:
			e = x.Array
		case *parse.MemberExpr:
			e = x.Object
		default:
			return ""
		}
	}
}

// assignedVars: every variable a statement may assign, at any depth.
func assignedVars(s parse.Node) []string {
	seen := map[string]bool{}
	var out []string
	addName := func(n string) {
		if n != "" && n != "_" && !seen[local(n)] {
			seen[local(n)] = true
			out = append(out, local(n))
		}
	}
	parse.Walk(s, func(n parse.Node) {
		switch x := n.(type) {
		case *parse.NameBindStmt:
			addName(rootIdent(x.LHS))
		case *parse.CompoundAssignStmt:
			addName(rootIdent(x.LHS))
		case *parse.DestructureStmt:
			for _, id := range x.Names {
				addName(id.Name)
			}
		case *parse.CallExpr:
			for _, a := range x.Args {
				if a.Mutable {
					addName(rootIdent(a.Value))
				}
			}
			// A method may change its receiver, including a field of a variable.
			if m, ok := x.Func.(*parse.MemberExpr); ok {
				addName(rootIdent(m.Object))
			}
		}
	})
	return out
}

func (t *translator) declTyped(name string, ti *check.TypeInfo, at parse.Node) T {
	return sDecl(local(name), t.ty(ti, at), eOpaque(t.tyOrNil(ti, at), nil, "a value of its declared type", "", true))
}

func (t *translator) proofStmt(s parse.Stmt, why string) []T {
	switch x := s.(type) {
	case *parse.YieldStmt:
		values := append([]parse.Expr{x.Value}, x.More...)
		types := t.curReturns()
		if len(values) == len(types) {
			bindings := make([]T, len(values))
			for i, v := range values {
				t.fresh++
				name := fmt.Sprintf("yield__value%d", t.fresh)
				bindings[i] = sDecl(name, t.ty(types[i], v), t.exprAs(v, types[i]))
			}
			return bindings
		}
	case *parse.YieldFromStmt:
		types := t.curReturns()
		src := t.typeOf(x.Iter)
		if len(types) == 2 && src != nil && src.Kind == check.TkCollection {
			binding := eConv(tyMap(t.ty(types[0], x), t.ty(types[1], x)), t.expr(x.Iter), 0)
			return sOpaque([]T{binding}, nil, nil, "key and value bindings of yield from a Map")
		}
		if len(types) == 1 {
			if src != nil && src.Kind == check.TkCollection && t.cr.MapEntries[x.Iter] != nil {
				return sOpaque([]T{t.expr(x.Iter)}, nil, nil, "Map entries with their declared key and value types")
			}
			if src != nil && src.Kind == check.TkClass {
				if iterator := check.IterableClassIterator(t.cr, src); iterator != nil && iterator.Type.Params[0] == src {
					fd := declFn(iterator)
					if name, ok := t.callee(fd); ok && !t.genericRun(fd) {
						item := eCall(name, []T{t.expr(x.Iter)})
						binding := eConv(t.ty(types[0], x), item, 0)
						return sOpaque([]T{binding}, nil, nil, "bindings of the class's iterator")
					}
				}
			}
			if call, ok := x.Iter.(*parse.CallExpr); ok {
				if sym, _ := t.calleeSym(call); sym != nil {
					if fd := declFn(sym); fd != nil && fd.Yields && len(fd.Returns) == 1 {
						// The call's proof result represents one yielded
						// value. It includes the callee's argument checks.
						binding := eConv(t.ty(types[0], x), t.expr(call), 0)
						return sOpaque([]T{binding}, nil, nil, "bindings of yield from a generator")
					}
				}
			}
			if rg, ok := x.Iter.(*parse.RangeExpr); ok && t.holeFree(types[0], x) {
				t.fresh++
				lo := fmt.Sprintf("yield__low%d", t.fresh)
				hi := fmt.Sprintf("yield__high%d", t.fresh)
				dst := t.ty(types[0], x)
				// An empty interval yields nothing. For a nonempty
				// integer interval both endpoints must fit the target.
				return []T{
					sDecl(lo, tyIntegral, t.expr(rg.Low)),
					sDecl(hi, tyIntegral, t.expr(rg.High)),
					sCond(ePrim("le", eVar(lo), eVar(hi)), sOpaque([]T{
						eConv(dst, eVar(lo), 0), eConv(dst, eVar(hi), 0),
					}, nil, nil, "bindings of yield from an integer range"), nil),
				}
			}
			if elem := check.RangeValueElem(t.cr, x.Iter); elem != nil && check.SameStaticType(elem, types[0]) {
				// The source expression itself still carries any checks.
				// Each member of a Range(T) already belongs to T.
				return sOpaque([]T{t.expr(x.Iter)}, nil, nil, "bindings of a range with the same element type")
			}
			if src != nil {
				var target T
				switch check.AsList(src).Kind {
				case check.TkSequence:
					target = tyList(t.ty(types[0], x))
				case check.TkSet:
					target = tySet(t.ty(types[0], x))
				case check.TkContract:
					if check.IsIterableContract(t.cr, src) {
						element := eOpaque(t.ty(src.Params[0], x), []T{t.expr(x.Iter)}, "a value yielded by Iterable", "", true)
						return sOpaque([]T{eConv(t.ty(types[0], x), element, 0)}, nil, nil, "bindings of yield from Iterable")
					}
				}
				if target != nil {
					// Check the element interval, including an empty
					// collection, which has no element binding.
					binding := eConv(target, t.expr(x.Iter), 0)
					return sOpaque([]T{binding}, nil, nil, "collection element bindings of yield from")
				}
			}
		}
	case *parse.TypedVarDecl:
		if sym := t.symFor(x, x.Name.Name); sym != nil && sym.Type != nil && x.Init == nil {
			return []T{t.declTyped(x.Name.Name, sym.Type, x)}
		}
	case *parse.MutableVarDecl:
		if sym := t.symFor(x, x.Name.Name); sym != nil && sym.Type != nil && x.Init == nil {
			return []T{t.declTyped(x.Name.Name, sym.Type, x)}
		}
	case *parse.NameBindStmt:
		switch l := x.LHS.(type) {
		case *parse.MemberExpr:
			// a field assignment binds the value to the field's type
			ft := t.typeOf(l)
			var e T
			if ft != nil {
				e = eConv(t.ty(ft, x), t.numOperand(x.RHS, ft), 0)
			} else {
				e = t.expr(x.RHS)
			}
			return sOpaque(append(t.childTerms(l), e), assignedVars(x), nil, "a field assignment: "+why)
		case *parse.IndexExpr:
			if id, ok := l.Array.(*parse.IdentExpr); ok {
				if at := t.typeOf(l.Array); at != nil && at.Kind == check.TkCollection {
					put := ePrim("insert", eVar(local(id.Name.Name)), t.mapKey(l.Index, typeArg(at, at.Key, 0)), t.expr(x.RHS))
					if check.IsBounded(at) {
						// `m[k] = v` on a BoundedMap is a put checked against the
						// capacity (R-17-BOUNDED-3, lower emitCollPut): a new key past
						// it is a RangeOverflow, stated as boundedGrowth states it
						t.fresh++
						tmp := fmt.Sprintf("bounded__%d", t.fresh)
						return []T{
							sDecl(tmp, t.ty(at, x), put),
							sDecl(fmt.Sprintf("capacity__%d", t.fresh), tyRange("", big.NewInt(0), big.NewInt(at.BoundedCap)), ePrim("count", eVar(tmp))),
							sAssign(local(id.Name.Name), eVar(tmp)),
						}
					}
					return []T{sAssign(local(id.Name.Name), put)}
				}
			}
		case *parse.IdentExpr:
			if sym := t.cr.Refs[l]; sym != nil && sym.Decl != parse.Node(x) {
				if lt := t.typeOf(l); kindOf(lt) != nkNone {
					return []T{sAssign(local(l.Name.Name), t.numOperand(x.RHS, lt))}
				}
			}
		}
	case *parse.CompoundAssignStmt:
		if id, ok := x.LHS.(*parse.IdentExpr); ok {
			lt := t.typeOf(x.LHS)
			ops := map[scan.TokenKind]scan.TokenKind{scan.PLUS_EQ: scan.PLUS, scan.MINUS_EQ: scan.MINUS, scan.STAR_EQ: scan.STAR}
			if op, ok := ops[x.Op]; ok && kindOf(lt) != nkNone {
				if r, ok := t.numBinary(&parse.BinaryExpr{Span: x.Span, Op: op, Left: x.LHS, Right: x.RHS}); ok {
					return []T{sAssign(local(id.Name.Name), r)}
				}
			}
			if x.Op == scan.AMP_EQ {
				return []T{sAssign(local(id.Name.Name), ePrim("concat", eVar(local(id.Name.Name)), t.expr(x.RHS)))}
			}
		}
	case *parse.DestructureStmt:
		out := sOpaque([]T{t.expr(x.RHS)}, assignedVars(x), nil, "a destructuring: "+why)
		for _, id := range x.Names {
			if sym := t.symFor(x, id.Name); sym != nil && sym.Type != nil && sym.Decl == parse.Node(x) {
				out = append(out, t.declTyped(id.Name, sym.Type, x))
			}
		}
		return out
	case *parse.PanicStmt:
		return []T{t.panicStmt(x)}
	case *parse.ReturnStmt:
		var es []T
		fty := t.curReturns()
		for i, v := range x.Values {
			if i < len(fty) && fty[i] != nil && fty[i].Kind == check.TkRef && fty[i].Elem != nil &&
				isScalarRefPayload(fty[i].Elem) && t.optPromotion(fty[i], v) {
				// a value promoted into an `@T` result binds to T, as a
				// single result's promotion does (R-08-PROMOTE-1)
				es = append(es, eConv(t.ty(fty[i].Elem, x), t.numOperand(v, fty[i].Elem), 0))
				continue
			}
			if i < len(fty) && fty[i] != nil {
				es = append(es, eConv(t.ty(fty[i], x), t.numOperand(v, fty[i]), 0))
			} else {
				es = append(es, t.expr(v))
			}
		}
		if len(x.Values) == 0 {
			return []T{sRet(eVal(valNone))}
		}
		return append(sOpaque(es, nil, nil, "a return of several values"), sRet(eVal(valNone)))
	case *parse.ForStmt:
		if r, ok := t.forPositions(x); ok {
			return r
		}
		es := []T{}
		if rg, ok := x.Iter.(*parse.RangeExpr); ok {
			es = append(es, t.expr(rg.Low), t.expr(rg.High))
		} else {
			es = append(es, t.expr(x.Iter))
		}
		if x.Step != nil {
			es = append(es, ePrim("stepCheck", t.expr(x.Step))) // R-00-VERIFY-4 item 3
		}
		if len(x.Invariants) > 0 {
			// the invariant of a loop the analysis does not model is not
			// discharged (R-10-INVARIANT-3)
			es = append(es, eOpaque(nil, t.exprs(x.Invariants), "a `for` loop invariant",
				"AssertError: invariant of a `for` loop the analysis does not model ("+why+")", false))
		}
		var pre []T
		for _, v := range []parse.Ident{x.Var, x.Var2} {
			if v.Name == "" {
				continue
			}
			if sym := t.symFor(x, v.Name); sym != nil && sym.Type != nil {
				pre = append(pre, t.declTyped(v.Name, sym.Type, x))
			} else if lt := t.loopVarType(x, v.Name); lt != nil {
				// the loop variable's type as the checker bound it (a query chain's element, a
				// text a List of CodePoints, finding #1520)
				pre = append(pre, t.declTyped(v.Name, lt, x))
			} else if ti := t.chainSeqType(x.Iter, 0); ti != nil && ti.Kind == check.TkSequence && v.Name == x.Var.Name && x.Var2.Name == "" {
				// a yield function's values, a declared `Iterable(T)`'s Ts
				pre = append(pre, t.declTyped(v.Name, typeArg(ti, ti.Elem, 0), x))
			} else if et := t.selectElem(x.Iter); et != nil && v.Name == x.Var.Name && x.Var2.Name == "" {
				// a query chain's projection (`select(field)`): the field's type
				pre = append(pre, t.declTyped(v.Name, et, x))
			} else if ti := t.typeOf(x.Iter); ti != nil && ti.Kind == check.TkSequence {
				pre = append(pre, t.declTyped(v.Name, typeArg(ti, ti.Elem, 0), x))
			} else if ti != nil && ti.Kind == check.TkContract && ti.GenericName == "Iterable" && len(ti.Params) == 1 &&
				ti.Params[0] != nil && v.Name == x.Var.Name && x.Var2.Name == "" {
				// the element of an `Iterable(T)` is a value of T (a text element a List of
				// CodePoints, finding #1520)
				pre = append(pre, t.declTyped(v.Name, ti.Params[0], x))
			} else if et := t.classIterElem(ti); et != nil && v.Name == x.Var.Name && x.Var2.Name == "" {
				// the element of a class implementing Iterable: a value of
				// its iterator's yield type, at the instance's type
				// arguments (R-06-ITER-1, R-00-VERIFY-6, finding #2261)
				pre = append(pre, t.declTyped(v.Name, et, x))
			}
		}
		body := append(pre, t.loopBody(x.Body, false)...)
		return sOpaque(es, assignedVars(x), [][]T{body}, "a `for` loop: "+why)
	case *parse.WithStmt:
		var pre []T
		var es []T
		for _, b := range x.Bindings {
			if sym := t.symFor(x, b.Name.Name); sym != nil && sym.Type != nil {
				if x.Fail != nil {
					// an owning Result / optional taken apart (R-15-WITH-33):
					// the call is evaluated; the binding is a value of its
					// declared type on the success path
					es = append(es, t.expr(b.Init))
					pre = append(pre, t.declTyped(b.Name.Name, sym.Type, x))
					continue
				}
				pre = append(pre, sDecl(local(b.Name.Name), t.ty(sym.Type, x), t.expr(b.Init)))
			}
		}
		blocks := [][]T{append(pre, t.body(x.Body)...)}
		if x.Fail != nil {
			// the failure arm: no binding; `when Err(name)` binds the error
			var fpre []T
			if !x.Fail.None && x.Fail.Var.Name != "" {
				if sym := t.symFor(x.Fail, x.Fail.Var.Name); sym != nil && sym.Type != nil {
					fpre = append(fpre, t.declTyped(x.Fail.Var.Name, sym.Type, x.Fail))
				}
			}
			blocks = append(blocks, append(fpre, t.body(x.Fail.Body)...))
		}
		if x.Handler != nil {
			blocks = append(blocks, t.body(x.Handler))
		}
		return sOpaque(es, assignedVars(x), blocks, "a `with` block: "+why)
	case *parse.SelectStmt:
		// each branch a block the select may run: a receive binding is a
		// value of its declared type (R-13-SELECT-6, R-00-VERIFY-5)
		var exprs []T
		var blocks [][]T
		for _, b := range x.Branches {
			for _, e := range []parse.Expr{b.Recv, b.Value, b.Timeout} {
				if e != nil {
					exprs = append(exprs, t.expr(e))
				}
			}
			var pre []T
			if b.Var.Name != "" && b.Var.Name != "_" && b.Body != nil {
				// the binder's symbol, through a read of it in the branch
				var bt *check.TypeInfo
				parse.Walk(b.Body, func(n parse.Node) {
					if id, ok := n.(*parse.IdentExpr); ok && bt == nil && id.Name.Name == b.Var.Name {
						if sym := t.cr.Refs[id]; sym != nil && sym.Decl == parse.Node(x) && sym.Type != nil {
							bt = sym.Type
						}
					}
				})
				if bt != nil {
					pre = append(pre, t.declTyped(b.Var.Name, bt, x))
				}
			}
			blocks = append(blocks, append(pre, t.loopBody(b.Body, false)...))
		}
		return sOpaque(exprs, assignedVars(x), blocks, "a `select`: "+why)
	}
	// any other statement: its expressions, its assignments, its blocks
	es, bs := children(s)
	var exprs []T
	for _, e := range es {
		exprs = append(exprs, t.expr(e))
	}
	var blocks [][]T
	for _, b := range bs {
		blocks = append(blocks, t.loopBody(b, false))
	}
	return sOpaque(exprs, assignedVars(s), blocks, describe(s)+": "+why)
}

// forPositions translates `for i in xs'range` (R-02-POS-3) as the counted
// loop over 1..count(xs) whose variable has the type Position(xs):
//
//	if 1 <= count(xs)
//	    i: Position(xs) = 1
//	    while TRUE
//	        body
//	        if count(xs) - 1 < i exit
//	        i = i + 1
//
// `for i in 1..count(xs)` of a variable xs the loop does not assign is the
// same loop (finding #802): i is an Integral (R-10-LOOP-5) whose subscripts
// xs[i] are proven (R-09-RANGE-5); xs keeps its length through the loop, so
// i takes exactly the positions 1..count(xs) of xs and the core's
// Position(xs) declaration states that bound. With `step -1` (R-10-LOOP-5:
// the variable is a Position(xs) whatever the step) the loop starts at
// count(xs), exits when i < 1 + 1 (forRange going down) and decrements.
func (t *translator) forPositions(x *parse.ForStmt) ([]T, bool) {
	down := false
	if x.Step != nil {
		n, ok := intLit(x.Step)
		if !ok || n.Cmp(big.NewInt(-1)) != 0 {
			return nil, false
		}
		down = true
	}
	if x.Var2.Name != "" || x.Label.Name != "" || x.Body == nil || hasOwnNext(x.Body.Stmts) {
		return nil, false
	}
	id := countRangeOf(x.Iter)
	if id == nil {
		a, ok := x.Iter.(*parse.AttrExpr)
		if !ok || a.Attr.Name != "range" {
			return nil, false
		}
		if id, ok = a.X.(*parse.IdentExpr); !ok {
			return nil, false
		}
	} else {
		for _, v := range assignedVars(x.Body) {
			if v == local(id.Name.Name) {
				return nil, false
			}
		}
	}
	if s := t.cr.Refs[id]; s == nil || (s.Kind != check.SymVariable && s.Kind != check.SymParameter) {
		return nil, false
	}
	if at := t.typeOf(id); at == nil || (at.Kind != check.TkSequence) {
		return nil, false
	}
	xs, i := local(id.Name.Name), local(x.Var.Name)
	one := eVal(valInt(big.NewInt(1)))
	count := ePrim("count", eVar(xs))
	body := t.loopBody(x.Body, true)
	pos := ctor("position", map[string]T{"list": xs})
	if down {
		// step -1 (R-10-STEP-2): the same positions from count(xs) down to 1
		body = append(body, sCond(ePrim("lt", eVar(i), ePrim("add", one, one)), []T{sExit}, nil), sAssign(i, ePrim("sub", eVar(i), one)))
		return []T{sCond(ePrim("le", one, count), []T{sDecl(i, pos, count), sWhile(eVal(valBool(true)), t.exprs(x.Invariants), body)}, nil)}, true
	}
	body = append(body, sCond(ePrim("lt", ePrim("sub", count, one), eVar(i)), []T{sExit}, nil), sAssign(i, ePrim("add", eVar(i), one)))
	return []T{sCond(ePrim("le", one, count), []T{sDecl(i, pos, one), sWhile(eVal(valBool(true)), t.exprs(x.Invariants), body)}, nil)}, true
}

// countRangeOf: xs of a range `1..count(xs)` of an identifier, or nil.
func countRangeOf(e parse.Expr) *parse.IdentExpr {
	rg, ok := e.(*parse.RangeExpr)
	if !ok {
		return nil
	}
	if lo, ok := intLit(rg.Low); !ok || lo.Cmp(big.NewInt(1)) != 0 {
		return nil
	}
	c, ok := rg.High.(*parse.CallExpr)
	if !ok || len(c.Args) != 1 || c.Args[0].Mutable {
		return nil
	}
	if f, ok := c.Func.(*parse.IdentExpr); !ok || f.Name.Name != "count" {
		return nil
	}
	id, _ := c.Args[0].Value.(*parse.IdentExpr)
	return id
}

// curReturns: the declared result types of the function being translated.
func (t *translator) curReturns() []*check.TypeInfo {
	if t.curFn == nil {
		return nil
	}
	if sym := t.cr.Symbols[t.curFn]; sym != nil && sym.Type != nil && sym.Type.Kind == check.TkFunc {
		return sym.Type.Returns
	}
	return nil
}

// coreResourceGroup maps a resource group a `panics` clause may name to
// the core's Catalogue constructor (docs/schema/featherweight_core.schema.json).
var coreResourceGroup = map[string]string{
	"AllocationFailure": "allocationFailure", "StackExhausted": "stackExhausted",
}

// fnPanics is the core FnPanics of a function type's `panics` clause
// (R-11-FNTYPE-1): `panics any`, or its catalogue groups and payload
// record names. A resource group the core has no form for widens the
// clause to `panics any`, which every set fits (R-11-FNTYPE-2).
func (t *translator) fnPanics(ti *check.TypeInfo) T {
	groups, names := []T{}, []T{}
	anyP := ti.FnPanicsAny
	for _, pt := range ti.FnPanicTypes {
		names = append(names, check.DisplayName(t.cr, pt))
	}
	for _, n := range ti.FnPanics {
		if g, ok := coreResourceGroup[n]; ok {
			groups = append(groups, g)
		}
	}
	if len(ti.FnPanics) > len(groups)+len(names) {
		anyP = true // a group outside the core catalogue, or an unresolved payload
	}
	return map[string]T{"any": anyP, "groups": groups, "names": names}
}

// classToString: e is a value of a class that declares `to_string`, which an
// f-string interpolation calls (R-11-REQUIRE-7). It returns the core name of
// that function: this unit's, or another unit's extern.
func (t *translator) classToString(e parse.Expr) (string, bool) {
	ti := t.typeOf(e)
	if ti == nil || ti.Kind != check.TkClass {
		return "", false
	}
	base := func(x *check.TypeInfo) *check.TypeInfo {
		if x != nil && x.InstanceOf != nil {
			return x.InstanceOf
		}
		return x
	}
	want := base(ti)
	match := func(cr *check.CheckResult, fd *parse.FunctionDecl) bool {
		if fd.Name.Name != "to_string" || len(fd.Params) != 1 || cr == nil {
			return false
		}
		sym := cr.Symbols[fd]
		return sym != nil && sym.Type != nil && sym.Type.Kind == check.TkFunc && len(sym.Type.Params) == 1 && base(sym.Type.Params[0]) == want
	}
	for fd := range t.fnName {
		if match(t.cr, fd) {
			return t.callee(fd)
		}
	}
	if t.px != nil {
		var found *parse.FunctionDecl
		for fd, cr := range t.px.others {
			if match(cr, fd) {
				if found != nil {
					return "", false
				}
				found = fd
			}
		}
		if found != nil {
			return t.extern(found), true
		}
	}
	return "", false
}

// classFuncForArg finds the function named short of a used package whose
// first parameter is the class of the call's first argument.
// firstParamClassDiffers: the call's first argument is a class value and the
// resolved callee's first parameter is a different class.
func (t *translator) firstParamClassDiffers(c *parse.CallExpr, sym *check.Symbol) bool {
	if sym == nil || sym.Type == nil || sym.Type.Kind != check.TkFunc || len(sym.Type.Params) == 0 || len(c.Args) == 0 {
		return false
	}
	base := func(ti *check.TypeInfo) *check.TypeInfo {
		if ti != nil && ti.InstanceOf != nil {
			return ti.InstanceOf
		}
		return ti
	}
	at, pt := base(t.typeOf(c.Args[0].Value)), base(sym.Type.Params[0])
	return at != nil && pt != nil && at.Kind == check.TkClass && at != pt
}

func (t *translator) classFuncForArg(c *parse.CallExpr, short string) *parse.FunctionDecl {
	if _, isIdent := c.Func.(*parse.IdentExpr); !isIdent || len(c.Args) == 0 {
		return nil
	}
	as := c.Args
	at := t.typeOf(as[0].Value)
	if at == nil || at.Kind != check.TkClass {
		return nil
	}
	base := at
	if at.InstanceOf != nil {
		base = at.InstanceOf
	}
	var found *parse.FunctionDecl
	for fd, cr := range t.px.others {
		if fd.Name.Name != short || len(fd.Params) != len(as) || cr == nil {
			continue
		}
		sym := cr.Symbols[fd]
		if sym == nil || sym.Type == nil || sym.Type.Kind != check.TkFunc || len(sym.Type.Params) == 0 || sym.Type.Params[0] == nil {
			continue
		}
		pt := sym.Type.Params[0]
		pb := pt
		if pt.InstanceOf != nil {
			pb = pt.InstanceOf
		}
		if pb == base {
			if found != nil {
				return nil // ambiguous
			}
			found = fd
		}
	}
	return found
}

// listLengthStubs: the universe-stub names of persistent List operations that
// state their result's length (R-17-LIST-13). `append` and `remove` are core
// primitives.
var listLengthStubs = map[string]bool{"prepend": true, "insert": true, "merge": true}

// listFuncForArg finds the function named short of a used package whose
// first parameter is a List and whose parameter count is the call's: the
// declaration a universe-stub call on a (non-bounded) List stands for. nil
// when none or several do.
func (t *translator) listFuncForArg(c *parse.CallExpr, short string) *parse.FunctionDecl {
	if _, isIdent := c.Func.(*parse.IdentExpr); !isIdent || len(c.Args) == 0 || !listLengthStubs[short] {
		return nil
	}
	for _, a := range c.Args {
		if a.Name.Name != "" || a.Mutable || a.KeyExpr != nil {
			return nil
		}
	}
	at := t.typeOf(c.Args[0].Value)
	if at == nil || at.Kind != check.TkSequence || check.IsBounded(at) {
		return nil
	}
	var found *parse.FunctionDecl
	for fd, cr := range t.px.others {
		if fd.Name.Name != short || len(fd.Params) != len(c.Args) || cr == nil {
			continue
		}
		sym := cr.Symbols[fd]
		if sym == nil || sym.Type == nil || sym.Type.Kind != check.TkFunc || len(sym.Type.Params) == 0 {
			continue
		}
		if pt := libraryView(sym.Type.Params[0]); pt == nil || pt.Kind != check.TkSequence || check.IsBounded(pt) {
			continue
		}
		if found != nil {
			return nil // ambiguous
		}
		found = fd
	}
	return found
}

// markQueryCounts: Query's own `count(s: List(T))` (standard_source/Query/
// query.brava), which returns the number of elements of s, the length
// `count` the core reads (R-17-QUERY-21). Inside package Query a bare
// `count(s)` resolves to it, so its requires (`count(s) >= 1`, finding
// #778) read the length like everywhere else.
func (t *translator) markQueryCounts(file *parse.File) {
	// the Query package proven as a unit (`--stdlib . Query`): its members
	// are the unit's top-level declarations
	if b := filepath.Base(file.Name); b == "Query" || b == "query.brava" {
		for _, d := range file.Decls {
			if fd, ok := d.(*parse.FunctionDecl); ok && fd.Name.Name == "count" && len(fd.Params) == 1 {
				t.queryCounts[fd] = true
			}
		}
	}
	parse.Walk(file, func(n parse.Node) {
		pd, ok := n.(*parse.PackageDecl)
		if !ok || len(pd.Name) != 1 || pd.Name[0].Name != "Query" {
			return
		}
		for _, d := range pd.Decls {
			if fd, ok := d.(*parse.FunctionDecl); ok && fd.Name.Name == "count" && len(fd.Params) == 1 {
				t.queryCounts[fd] = true
			}
		}
	})
}

// libQueryCount: in the run mode, `count(xs)` resolved to Query's own `count` (a loop over the
// elements of a collection) is the core's `count`, which reads the length of a List, a Set or a
// Map alike (R-17-QUERY-21); the generic body is typed on a List and cannot be instantiated at
// a Set.
// collectionKindMismatch: an argument of the call of fd is a Set or a Map where fd declares a
// List parameter (Query's functions read any collection through `List(T)`): the core instance
// takes the declared type, which the argument does not have.
func (t *translator) collectionKindMismatch(fd *parse.FunctionDecl, args []parse.Expr) bool {
	var fty *check.TypeInfo
	if s := t.crOf(fd).Symbols[fd]; s != nil {
		fty = s.Type
	}
	if fty == nil || fty.Kind != check.TkFunc || len(fty.Params) != len(args) {
		return false
	}
	for i, a := range args {
		at := t.typeOf(a)
		if at != nil && fty.Params[i] != nil && fty.Params[i].Kind == check.TkSequence &&
			((at.Kind == check.TkCollection && !t.keyOrdered(typeArg(at, at.Key, 0))) || (at.Kind == check.TkSet && !t.keyOrdered(typeArg(at, at.Elem, 0)))) {
			return true
		}
	}
	return false
}

func (t *translator) libQueryCount(sym *check.Symbol, c *parse.CallExpr) bool {
	if t.proof || sym == nil || len(c.Args) != 1 {
		return false
	}
	fd := declFn(sym)
	if fd == nil || fd.Name.Name != "count" || t.libPkg[fd] != "Query" {
		return false
	}
	at := t.typeOf(c.Args[0].Value)
	return at != nil && (at.Kind == check.TkSequence || at.Kind == check.TkSet || at.Kind == check.TkCollection)
}

func (t *translator) isQueryCount(sym *check.Symbol) bool {
	return sym != nil && t.queryCounts[declFn(sym)]
}

// listLengthOps: the Query operations on a List whose result has exactly the
// length of the collection (R-17-LIST-13): the ordering operations (stable
// sorts by a key) and `reverse`.
var listLengthOps = map[string]bool{"order_by": true, "order_by_descending": true, "then_by": true, "reverse": true}

// listLengthCall: `order_by(xs, key)`, `xs.order_by(key)` and the other
// operations of listLengthOps on a non-bounded List xs, as a call of a
// function that states `count(result) == count(xs)`. The call and chain forms
// are the one operation (R-09-QUERY-*); the key (a function value, or an
// element-bound expression the core does not model) is bound to an unchecked
// parameter, so nothing it holds is dropped. The result is in the type of xs
// (the elements are xs's). A library function of that name that this unit
// declares itself is its own (`local`).
func (t *translator) listLengthCall(c *parse.CallExpr, short string, local bool) (T, bool) {
	if m, ok := c.Func.(*parse.MemberExpr); ok && short == "" {
		short = m.Member.Name // a chain on a call: `xs.order_by(a).then_by(b)`
	}
	if local || !listLengthOps[short] {
		return nil, false
	}
	as, ok := t.callArgs(c)
	if !ok || len(as) == 0 {
		return nil, false
	}
	at := t.chainListType(as[0])
	if at == nil || at.Kind != check.TkSequence || check.IsBounded(at) || hasTypeParam(at, map[*check.TypeInfo]bool{}) {
		return nil, false
	}
	lt := t.ty(at, c)
	ps := []T{param("p1", lt, false)}
	args := []T{t.expr(t.peelFrom(as[0]))}
	for i, a := range as[1:] {
		ps = append(ps, param(fmt.Sprintf("p%d", i+2), tyOpaque("argument", false), false))
		args = append(args, t.expr(a))
	}
	enc, _ := Encode(ps)
	encR, _ := Encode(lt)
	key := fmt.Sprintf("len'%s'%x", short, hashOf(string(enc)+string(encR)))
	if !t.px.lib[key] {
		t.px.lib[key] = true
		ens := []T{ePrim("eq", ePrim("count", eVar("result")), ePrim("count", eVar("p1")))}
		f := fn(key, ps, lt, nil, ens, nil).(map[string]T)
		f["external"] = true
		t.px.fns = append(t.px.fns, f)
	}
	return eCall(key, args), true
}

// chainListType: the List type of the collection e of a listLengthCall: its own
// type when that is a List, or, when e is itself a listLengthOps call (a chain
// `xs.order_by(a).then_by(b)`, whose checked type is a lazy query), the type of
// its collection.
func (t *translator) chainListType(e parse.Expr) *check.TypeInfo {
	e = t.peelFrom(e)
	if at := t.typeOf(e); at != nil && at.Kind == check.TkSequence {
		return at
	}
	c, ok := e.(*parse.CallExpr)
	if !ok {
		return nil
	}
	_, name := t.calleeSym(c)
	if i := strings.LastIndex(name, "."); i >= 0 {
		name = name[i+1:]
	}
	if m, ok := c.Func.(*parse.MemberExpr); ok && name == "" {
		name = m.Member.Name
	}
	if !listLengthOps[name] {
		return nil
	}
	as, ok := t.callArgs(c)
	if !ok || len(as) == 0 {
		return nil
	}
	return t.chainListType(as[0])
}

// peelFrom: `xs.from(name)` over a List xs is xs: the combinator only binds the
// element name for the rest of the chain (R-09-QUERY-3, single-binder form).
func (t *translator) peelFrom(e parse.Expr) parse.Expr {
	c, ok := e.(*parse.CallExpr)
	if !ok || len(c.Args) != 1 {
		return e
	}
	m, ok := c.Func.(*parse.MemberExpr)
	if !ok || m.Member.Name != "from" {
		return e
	}
	if at := t.typeOf(m.Object); at == nil || at.Kind != check.TkSequence {
		return e
	}
	return m.Object
}

// isImageOf: e is a string the compiler can see to be the image of a value of
// ti (R-17-DISC-2): a plain literal naming a variant of an enumeration or an
// in-range integer in canonical form, or `image(v)` of a value of ti.
func (t *translator) isImageOf(e parse.Expr, ti *check.TypeInfo) bool {
	switch x := e.(type) {
	case *parse.StringLiteral:
		if x.IsFmt || x.IsTriple || len(x.Text) < 2 || strings.Contains(x.Text[1:len(x.Text)-1], `""`) {
			return false
		}
		text := x.Text[1 : len(x.Text)-1]
		switch ti.Kind {
		case check.TkEnum:
			for _, n := range ti.EnumNames {
				if n == text {
					return true
				}
			}
		case check.TkRange:
			if v, ok := new(big.Int).SetString(text, 10); ok && v.String() == text && v.Cmp(big.NewInt(ti.Low)) >= 0 && v.Cmp(big.NewInt(ti.High)) <= 0 {
				return true
			}
		}
	case *parse.CallExpr:
		if id, ok := x.Func.(*parse.IdentExpr); ok && id.Name.Name == "image" && len(x.Args) == 1 {
			return t.typeOf(x.Args[0].Value) == ti
		}
	}
	return false
}

// fileIndex: the index of the source file declaring fd, or -1 (another
// unit's function, or no file map).
func (t *translator) fileIndex(fd *parse.FunctionDecl) int {
	if i, ok := t.fileOf[fd]; ok {
		return i
	}
	return -1
}

// at: the position of n as the proof terms carry it: "<file>:<offset>" when
// the unit's file map is known (finding #895), else the bare offset.
func (t *translator) at(n parse.Node) string {
	off := strconv.Itoa(parse.NodeSpan(n).Start)
	if t.fileOf == nil {
		return off
	}
	return strconv.Itoa(t.fileIdx) + ":" + off
}

// sliceTerm: `slice(xs, a..b)` of a List or String. Its obligation is the
// primitive `sliceCheck(xs, a, b)`, which the analysis discharges by
// 1 <= a, b <= count(xs), a <= b + 1 (a range empty whatever the values has
// no obligation, finding #2293); its
// value, of the source's type (a slice is the same kind as its source, §7),
// is the result of a synthetic external function whose `ensure` states its
// length, `count(result) == b - a + 1`, passed as one argument so that the
// facts in scope bound it (`slice(xs, i..i + 63)` has 64 elements).
// atQuery: the lazy selection `xs.at(ix)` by an iterable of positions or
// keys (R-09-IDX-13; the subscript `xs[ix]` by a List, Set or yield call
// gathers alike). Each position or key it produces must be in the collection
// (R-09-IDX-9); the analysis knows an element of the index iterable by its
// declared element type only (R-00-VERIFY-5), so the obligation is the one
// subscript `xs[e]` (`mapAt(m, e)`) of an `e` known within that type. The
// result, an Iterable of the elements, is a value of its type; the index
// iterable is evaluated, obligations of its own.
func (t *translator) atQuery(at *check.TypeInfo, x *parse.IndexExpr, ti *check.TypeInfo) (T, bool) {
	if at == nil || (at.Kind != check.TkSequence && at.Kind != check.TkCollection) {
		return nil, false
	}
	if bounds, isRange := x.Index.(*parse.RangeExpr); isRange {
		if x.Via != "at" {
			return nil, false
		}
		lo, loKnown := intLit(bounds.Low)
		hi, hiKnown := intLit(bounds.High)
		kids := []T{t.expr(x.Array), t.expr(bounds.Low), t.expr(bounds.High)}
		if loKnown && hiKnown && lo.Cmp(hi) > 0 {
			return eOpaque(t.tyOrNil(ti, x), kids, "an empty range selection", "", ti != nil), true
		}
		if at.Kind == check.TkSequence {
			return t.sliceTerm(at, x, bounds), true
		}
		// An at view probes each requested key, whereas a key-range
		// slice only visits entries that the map already contains.
		if loKnown && hiKnown && new(big.Int).Sub(hi, lo).Cmp(big.NewInt(64)) < 0 {
			for key, one := new(big.Int).Set(lo), big.NewInt(1); key.Cmp(hi) <= 0; key.Add(key, one) {
				kids = append(kids, ePrim("mapAt", t.expr(x.Array), eVal(valInt(key))))
			}
		} else {
			kt := typeArg(at, at.Key, 0)
			key := eOpaque(t.tyOrNil(kt, bounds), nil, "a key from the requested range", "", kt != nil)
			kids = append(kids, ePrim("mapAt", t.expr(x.Array), key))
		}
		return eOpaque(t.tyOrNil(ti, x), kids, "an at selection by key range", "", ti != nil), true
	}
	it := t.typeOf(x.Index)
	gather := x.Via == "at" || it != nil && (it.Kind == check.TkSequence || it.Kind == check.TkSet)
	if gather && x.Via != "at" && at.Kind == check.TkCollection && it != nil && it.Kind == check.TkSequence {
		// a Map whose key type is a List (a String among them, R-03-STRING-1) is read by a
		// List: that List is the key, one lookup (R-07-COLL-3), not several positions or
		// keys; only `at` selects by an iterable of keys (R-09-IDX-13)
		if kt := typeArg(at, at.Key, 0); kt != nil && kt.Kind == check.TkSequence {
			gather = false
		}
	}
	if !gather {
		return nil, false
	}
	var elem *check.TypeInfo
	if it != nil {
		elem = it.Elem
		if elem == nil && len(it.Params) > 0 {
			elem = it.Params[0]
		}
	}
	op := "index"
	if at.Kind == check.TkCollection {
		op = "mapAt"
	}
	if lit, _ := t.atIndexLiteral(x.Index); lit != nil {
		// Each literal position or key supports one subscript. For a Set,
		// checking duplicated literals again preserves the same obligation.
		kids := []T{t.expr(x.Array)}
		for _, a := range lit.Args {
			kids = append(kids, ePrim(op, t.expr(x.Array), t.exprAs(a.Value, elem)))
		}
		return eOpaque(t.tyOrNil(ti, x), kids, "an `at` selection", "", ti != nil), true
	}
	if r, ok := t.atWhere(at, x, ti, op); ok {
		return r, true
	}
	one := eOpaque(t.tyOrNil(elem, x.Index), nil, "an element of the index iterable of `at`", "",
		elem != nil && elem.Kind != check.TkBad)
	return eOpaque(t.tyOrNil(ti, x), []T{t.expr(x.Index), ePrim(op, t.expr(x.Array), one)},
		"an `at` selection", "", ti != nil), true
}

// atWhere: `xs.at(src.from(b).where(p))`, the index iterable pre-filtered
// (R-09-IDX-9's remedy, finding #972). Every position or key it produces is
// an element of src (known by src's element type) for which p holds, so the
// selection's obligation is the subscript `xs[e]` for such an element: the
// statement is preceded by `decl e: E = <an element>` and `if p(e)` around
// `xs[e]` (t.atPre), the encoding of the filter, and the selection itself
// reads src. Only where the statement evaluates the selection once, at its
// own point (a declaration, an assignment, a return, an expression
// statement, a `for` iterable): t.atPre is nil elsewhere.
func (t *translator) atWhere(at *check.TypeInfo, x *parse.IndexExpr, ti *check.TypeInfo, op string) (T, bool) {
	if t.atPre == nil {
		return nil, false
	}
	wc, ok := x.Index.(*parse.CallExpr)
	if !ok || len(wc.Args) != 1 || wc.Args[0].Name.Name != "" {
		return nil, false
	}
	wm, ok := wc.Func.(*parse.MemberExpr)
	if !ok || wm.Member.Name != "where" {
		return nil, false
	}
	fc, ok := wm.Object.(*parse.CallExpr)
	if !ok || len(fc.Args) != 1 {
		return nil, false
	}
	fm, ok := fc.Func.(*parse.MemberExpr)
	if !ok || fm.Member.Name != "from" {
		return nil, false
	}
	bid, ok := fc.Args[0].Value.(*parse.IdentExpr)
	if !ok {
		return nil, false
	}
	src := fm.Object
	st := t.typeOf(src)
	if st == nil || (st.Kind != check.TkSequence && st.Kind != check.TkSet) {
		// an Iterable source: a chain's or a yield call's values (finding #972)
		st = t.chainSeqType(src, 0)
	}
	if st == nil || (st.Kind != check.TkSequence && st.Kind != check.TkSet) {
		return nil, false
	}
	se := typeArg(st, st.Elem, 0)
	var ve *check.TypeInfo
	switch at.Kind {
	case check.TkSequence:
		ve = typeArg(at, at.Elem, 0)
	case check.TkCollection:
		ve = typeArg(at, at.Elem, 1)
	}
	if se == nil || se.Kind == check.TkBad || ve == nil || ve.Kind == check.TkBad {
		return nil, false
	}
	pred := wc.Args[0].Value
	t.fresh++
	name := fmt.Sprintf("at__%d", t.fresh)
	if t.hoisted == nil {
		t.hoisted = map[parse.Expr]string{}
	}
	parse.Walk(pred, func(n parse.Node) {
		if id, ok := n.(*parse.IdentExpr); ok && id.Name.Name == bid.Name.Name {
			t.hoisted[id] = name
			if t.hoistTy == nil {
				t.hoistTy = map[parse.Expr]*check.TypeInfo{}
			}
			t.hoistTy[id] = se
		}
	})
	et := t.ty(se, x.Index)
	guard := t.expr(pred)
	chk := sDecl(name+"_", t.ty(ve, x), ePrim(op, t.expr(x.Array), eVar(name)))
	*t.atPre = append(*t.atPre,
		sDecl(name, et, eOpaque(et, nil, "an element of the index iterable of `at`", "", true)),
		sCond(guard, []T{chk}, nil))
	return eOpaque(t.tyOrNil(ti, x), []T{t.expr(src)}, "an `at` selection", "", ti != nil), true
}

// rangeChainElem: the element type of a chain over a range, `(lo..hi).from(i)`
// followed by steps that keep the elements (subCollectionOps, listLengthOps).
func (t *translator) rangeChainElem(e parse.Expr) *check.TypeInfo {
	for depth := 0; depth < 16; depth++ {
		c, ok := e.(*parse.CallExpr)
		if !ok {
			return nil
		}
		m, ok := c.Func.(*parse.MemberExpr)
		if !ok {
			return nil
		}
		if m.Member.Name == "from" {
			r, ok := m.Object.(*parse.RangeExpr)
			if !ok {
				return nil
			}
			if et := t.typeOf(r.Low); et != nil && isIntLike(et) && et.Kind != check.TkBad {
				return et
			}
			return nil
		}
		if !(subCollectionOps[m.Member.Name] || listLengthOps[m.Member.Name]) {
			return nil
		}
		e = m.Object
	}
	return nil
}

// queryBinder: the binder of a query chain step's receiver `src.from(b)...`
// (R-09-QUERY-3, single binder): the binder, its element type, and the
// conditions every element that reaches the step satisfies: a range source's
// bounds `lo <= b <= hi`, each `.where(p)` before the step. Steps between keep
// the elements (take, skip, order_by, ...).
func (t *translator) queryBinder(recv parse.Expr) (*parse.IdentExpr, *check.TypeInfo, []parse.Expr, parse.Expr, bool) {
	var wheres []parse.Expr
	cur := recv
	for depth := 0; depth < 16; depth++ {
		c, ok := cur.(*parse.CallExpr)
		if !ok {
			return nil, nil, nil, nil, false
		}
		m, ok := c.Func.(*parse.MemberExpr)
		if !ok {
			return nil, nil, nil, nil, false
		}
		if m.Member.Name == "from" {
			if len(c.Args) != 1 {
				return nil, nil, nil, nil, false
			}
			bid, ok := c.Args[0].Value.(*parse.IdentExpr)
			if !ok {
				return nil, nil, nil, nil, false
			}
			switch src := m.Object.(type) {
			case *parse.RangeExpr:
				et := t.typeOf(src.Low)
				if et == nil || !isIntLike(et) {
					return nil, nil, nil, nil, false
				}
				lo := &parse.BinaryExpr{Op: scan.LTEQ, Left: src.Low, Right: bid}
				hi := &parse.BinaryExpr{Op: scan.LTEQ, Left: bid, Right: src.High}
				return bid, et, append([]parse.Expr{lo, hi}, wheres...), src, true
			default:
				st := t.typeOf(src)
				if st == nil || (st.Kind != check.TkSequence && st.Kind != check.TkSet) {
					// an Iterable source: a chain or a yield call's values (finding #972)
					st = t.chainSeqType(src, 0)
				}
				if st == nil || (st.Kind != check.TkSequence && st.Kind != check.TkSet) {
					return nil, nil, nil, nil, false
				}
				et := typeArg(st, st.Elem, 0)
				if et == nil || et.Kind == check.TkBad {
					return nil, nil, nil, nil, false
				}
				return bid, et, wheres, src, true
			}
		}
		if m.Member.Name == "where" && len(c.Args) == 1 {
			wheres = append([]parse.Expr{c.Args[0].Value}, wheres...)
		}
		cur = m.Object
	}
	return nil, nil, nil, nil, false
}

// queryPre (proof mode): a step `recv.op(e)` of a query chain whose receiver
// binds `b` (`src.from(b)`, queryBinder) evaluates e once per element: e's
// obligations are those of e for an element of the source that satisfies the
// conditions before the step, the encoding `decl b': E = <an element>`,
// `if conds(b') then decl _: T = e(b')`, before the statement (t.atPre; R-09-
// QUERY-3, finding #972). The step then reads e as a value of its type.
func (t *translator) queryPre(c *parse.CallExpr) {
	if t.atPre == nil || len(c.Args) != 1 || c.Args[0].Name.Name != "" {
		return
	}
	m, ok := c.Func.(*parse.MemberExpr)
	if !ok || m.Member.Name == "from" {
		return
	}
	arg := c.Args[0].Value
	if _, done := t.hoisted[arg]; done {
		return
	}
	bid, et, conds, _, ok := t.queryBinder(m.Object)
	if !ok {
		return
	}
	mentions := false
	parse.Walk(arg, func(n parse.Node) {
		if id, ok := n.(*parse.IdentExpr); ok && id.Name.Name == bid.Name.Name && t.cr.Refs[id] == nil {
			mentions = true
		}
	})
	if !mentions {
		return
	}
	t.fresh++
	name := fmt.Sprintf("q__%d", t.fresh)
	if t.hoisted == nil {
		t.hoisted = map[parse.Expr]string{}
	}
	if t.hoistTy == nil {
		t.hoistTy = map[parse.Expr]*check.TypeInfo{}
	}
	bind := func(e parse.Expr) {
		parse.Walk(e, func(n parse.Node) {
			if id, ok := n.(*parse.IdentExpr); ok && id.Name.Name == bid.Name.Name && t.cr.Refs[id] == nil {
				t.hoisted[id] = name
				t.hoistTy[id] = et
			}
		})
	}
	bind(arg)
	for _, cd := range conds {
		bind(cd)
	}
	if id, ok := c.Args[0].Value.(*parse.IdentExpr); ok && id.Name.Name == bid.Name.Name {
		return // the element itself: nothing to check
	}
	at := t.typeOf(arg)
	if at == nil || at.Kind == check.TkBad || at.Kind == check.TkUnit {
		return
	}
	ety := t.ty(et, c)
	pre := []T{sDecl(name, ety, eOpaque(ety, nil, "an element of a query's source", "", true))}
	var guard T
	for _, cd := range conds {
		g := t.expr(cd)
		if guard == nil {
			guard = g
		} else {
			guard = ePrim("and", guard, g)
		}
	}
	aty := t.ty(at, c)
	chk := []T{sDecl(name+"_", aty, t.expr(arg))}
	if guard != nil {
		pre = append(pre, sCond(guard, chk, nil))
	} else {
		pre = append(pre, chk...)
	}
	kname := name + "k"
	pre = append(pre, sDecl(kname, aty, eOpaque(aty, nil, "a query step's value for an element", "", true)))
	*t.atPre = append(*t.atPre, pre...)
	t.hoisted[arg] = kname
}

// insertTerm: `insert(s, i, e)` of a List (R-17-LIST-3, finding #2095). Its
// obligation is that i is a position of s, 1 <= i <= count(s) (an
// IndexOutOfRange otherwise), the obligation of the subscript `s[i]`, so
// the term reads it (a Position of s needs no proof, R51). Its value, of the list's
// type, is the result of a synthetic external function whose `ensure`
// states its length, count(result) == count(s) + 1; the element is passed
// so that its own obligations (its binding to the element type) are made.
func (t *translator) insertTerm(at *check.TypeInfo, c *parse.CallExpr, as []parse.Expr) T {
	lt := t.tyOrNil(at, c)
	xs, i := t.expr(as[0]), t.expr(as[1])
	chk := eOpaque(tyOpaque("an insert check", false), []T{ePrim("index", xs, i)}, "an insert check", "", true)
	var el T
	if et := typeArg(at, at.Elem, 0); et != nil {
		el = t.bindValue(as[2], et, c)
	} else {
		el = t.expr(as[2])
	}
	if lt == nil {
		return eOpaque(nil, []T{chk, el}, "an insert", "", true)
	}
	ps := []T{param("p1", lt, false), param("p2", tyOpaque("an insert check", false), false), param("p3", tyOpaque("an inserted element", false), false)}
	enc, _ := Encode(ps)
	encR, _ := Encode(lt)
	key := fmt.Sprintf("insert'%x", hashOf(string(enc)+string(encR)))
	if !t.px.lib[key] {
		t.px.lib[key] = true
		ens := []T{ePrim("eq", ePrim("count", eVar("result")), ePrim("add", ePrim("count", eVar("p1")), eVal(valInt(big.NewInt(1)))))}
		f := fn(key, ps, lt, nil, ens, nil).(map[string]T)
		f["external"] = true
		t.px.fns = append(t.px.fns, f)
	}
	return eCall(key, []T{xs, chk, eOpaque(tyOpaque("an inserted element", false), []T{el}, "an inserted element", "", true)})
}

// bindValue: e bound to the type ti (R-00-VERIFY-4 item 1): for an integer
// range, a word range or Byte, the conversion `conv ti e`, whose range check
// is the binding's obligation; any other type, e where ti is expected.
func (t *translator) bindValue(e parse.Expr, ti *check.TypeInfo, at parse.Node) T {
	switch {
	case ti == nil:
		return t.expr(e)
	case ti.Kind == check.TkRange || ti.Kind == check.TkByte,
		(ti.Kind == check.TkIntegral || ti.Kind == check.TkCountable) && (ti.WideLow != nil && ti.WideHigh != nil || check.IsWord(ti)):
		if isRealLit(e) {
			return t.exprAs(e, ti)
		}
		return eConv(t.ty(ti, at), t.expr(e), 0)
	}
	return t.exprAs(e, ti)
}

func (t *translator) sliceTerm(at *check.TypeInfo, x *parse.IndexExpr, rg *parse.RangeExpr) T {
	lt := t.tyOrNil(at, x)
	xs, lo, hi := t.expr(x.Array), t.expr(rg.Low), t.expr(rg.High)
	if lmin, _, ok := t.staticItv(rg.Low); ok {
		if _, hmax, ok := t.staticItv(rg.High); ok && hmax.Cmp(lmin) < 0 {
			// a range empty whatever the values, `slice(word, 4..1)`: an empty
			// result that never panics (R-09-IDX-12; the run time's seq_slice
			// returns the empty run for every lo > hi, finding #2293). The ends
			// and the source are still evaluated, their obligations kept; the
			// length fact count = hi - lo + 1 would be false here, so none is
			// stated.
			return eOpaque(lt, []T{xs, lo, hi}, "an empty slice", "", lt != nil)
		}
	}
	chk := ePrim("sliceCheck", xs, lo, hi)
	if lt == nil {
		return eOpaque(nil, []T{chk}, "a slice", "", true)
	}
	ps := []T{param("p1", lt, false), param("p2", tyOpaque("a slice check", false), false), param("p3", tyIntegral, false)}
	enc, _ := Encode(ps)
	encR, _ := Encode(lt)
	key := fmt.Sprintf("slice'%x", hashOf(string(enc)+string(encR)))
	if !t.px.lib[key] {
		t.px.lib[key] = true
		ens := []T{ePrim("eq", ePrim("count", eVar("result")), eVar("p3"))}
		f := fn(key, ps, lt, nil, ens, nil).(map[string]T)
		f["external"] = true
		t.px.fns = append(t.px.fns, f)
	}
	n := ePrim("add", ePrim("sub", t.expr(rg.High), t.expr(rg.Low)), eVal(valInt(big.NewInt(1))))
	return eCall(key, []T{xs, chk, n})
}

// argHoist (proof mode, finding #996): an integer argument of a call the
// statement evaluates whatever the values (uncond), written as a linear form
// over variables, fields, lengths and literals (`offset + k`), is bound to the
// parameter's type in a declaration before the statement, and the call reads
// that variable. The binding is the one the call makes of its argument
// (R-11-PARAM), of the same value (the form reads no call); the callee's
// require and ensure then rename through the variable, which equals the form.
//
// Finding #997: so is a call of an intrinsic with an `ensure` (`bit_and(x,
// shift_right(ones, n))` as the first argument of `shift_left`), whose facts
// then reach the outer call through the variable as they do from a
// declaration; and a parameter of a generic callee's type parameter takes the
// instance's type (instParamTys), so a literal (or a conversion of one,
// `Word64(0xFFFF_FFFF_FFFF_FFFF)`) for `a: T` is bound like one for a concrete
// parameter. An intrinsic is total and has no effect (it returns, or fails its
// require), so evaluating it before the statement's other operands can only
// move a failure earlier: the term is as strict as the program, never less.
// A Brava-bodied callee is not bound (its call may not return; moving it
// before an operand that fails would hide that failure).
func (t *translator) argHoist(c *parse.CallExpr, fd *parse.FunctionDecl, vs []parse.Expr, es []T) {
	if t.atPre == nil || !t.uncond[c] {
		return
	}
	ps := t.instParamTys(fd, c, vs)
	if len(ps) != len(es) {
		return
	}
	// a literal where the callee's contract reads its parameters: the require
	// and the ensure rename through the variable, which keeps the literal's
	// exact value (finding #996: `read_flag(buf, 15)` against a length the
	// caller knows only by its facts)
	// A call of literal arguments alone keeps them: the analysis evaluates
	// it whole (`retKnown`, `microseconds(1)`).
	lits := make([]parse.Expr, len(vs))
	allLit := true
	for i, a := range vs {
		lits[i] = t.literalArg(a, ps[i], es[i])
		if lits[i] == nil {
			allLit = false
		}
	}
	// Args.arg's upper bound reads the process argument count, so even a
	// literal position needs a name for the caller's relational facts.
	sym, _ := t.calleeSym(c)
	argsPosition := fd.Name.Name == "arg" && isArgsMember(sym)
	contract := hasContract(fd.Ensures) || (hasContract(fd.Requires) && (!allLit || argsPosition))
	for i, a := range vs {
		pt := ps[i]
		if pt == nil || !isIntLike(pt) || hasTypeParam(pt, map[*check.TypeInfo]bool{}) {
			continue
		}
		if at := t.typeOf(a); at == nil || !isIntLike(at) {
			continue
		}
		x := es[i]
		switch {
		case linearArg(a):
			// a linear form
		case lits[i] != nil && contract:
			// a literal where the callee's contract reads its parameters
			// (the contract renames through the variable); a conversion of a
			// literal to the parameter's type is that literal bound to it
			// (R-02-CONV-2, as at a declaration)
			if lits[i] != a {
				x = t.expr(lits[i])
			}
		case t.intrinsicEnsureCall(a) && contract:
			// a call of an intrinsic with an ensure (#997)
		default:
			continue
		}
		t.fresh++
		name := fmt.Sprintf("arg__%d", t.fresh)
		*t.atPre = append(*t.atPre, sDecl(name, t.ty(pt, a), x))
		es[i] = eVar(name)
	}
}

// literalArg: a, when it is an integer literal or its term x is a literal
// integer value (`Word64'last`, a constant), or a conversion of a literal to
// the parameter's type pt (`Word64(0xFF)` for `a: T` at `T = Word64`): the
// literal expression a binding to pt reads (a itself, or the conversion's
// operand).
func (t *translator) literalArg(a parse.Expr, pt *check.TypeInfo, x T) parse.Expr {
	if _, lit := a.(*parse.IntLiteral); lit {
		return a
	}
	if m, ok := x.(map[string]T); ok && m["val"] != nil {
		if _, ok := litIntTerm(x); ok {
			return a
		}
	}
	if pt == nil {
		return nil
	}
	// `T(lit)` with T the parameter's type: the conversion's range check is
	// the binding's (R-02-CONV-2), as bindingConversion reads it at a
	// declaration (whose operand check needs the literal typed, which a
	// literal past the default integer type inside a conversion is not)
	c, ok := a.(*parse.CallExpr)
	if !ok || len(c.Args) != 1 || c.Args[0].Name.Name != "" || c.Args[0].Mutable || c.Args[0].KeyExpr != nil {
		return nil
	}
	if _, lit := c.Args[0].Value.(*parse.IntLiteral); !lit {
		return nil
	}
	if sym, _ := t.calleeSym(c); sym == nil || sym.Kind != check.SymType || t.typeOf(c) != pt {
		return nil
	}
	switch pt.Kind {
	case check.TkRange, check.TkByte:
	case check.TkIntegral, check.TkCountable:
		if _, _, ok := check.ExactBounds(pt); !ok {
			return nil // an unbounded integer type: no range to bind
		}
	default:
		return nil
	}
	return c.Args[0].Value
}

// intrinsicEnsureCall: a is a call, evaluated whatever the values, of an
// intrinsic (`is intrinsic`: total, no effect) whose declaration has an
// ensure (finding #997).
func (t *translator) intrinsicEnsureCall(a parse.Expr) bool {
	ac, ok := a.(*parse.CallExpr)
	if !ok || !t.uncond[ac] {
		return false
	}
	sym, _ := t.calleeSym(ac)
	if sym == nil || sym.Kind != check.SymFunction {
		return false
	}
	fd := declFn(sym)
	return fd != nil && fd.IntrinsicName != "" && fd.Body == nil && hasContract(fd.Ensures)
}

// instParamTys: fd's parameter types at the call c of arguments vs, a type
// parameter replaced by the call's type argument where the call fixes it (the
// substitution instanceAt names the instance by), else fd's declared types.
func (t *translator) instParamTys(fd *parse.FunctionDecl, c *parse.CallExpr, vs []parse.Expr) []*check.TypeInfo {
	ps := t.paramTys(fd)
	generic := false
	for _, p := range ps {
		if p != nil && hasTypeParam(p, map[*check.TypeInfo]bool{}) {
			generic = true
		}
	}
	if !generic || len(ps) != len(vs) {
		return ps
	}
	cr := t.cr
	if t.px != nil {
		if d := t.px.crOf(fd); d != nil {
			cr = d
		}
	}
	s := cr.Symbols[fd]
	if s == nil || s.Type == nil || s.Type.Kind != check.TkFunc {
		return ps
	}
	argTys := make([]*check.TypeInfo, len(vs))
	for i, a := range vs {
		argTys[i] = t.typeOf(a)
	}
	res := t.typeOf(c)
	if res == nil || res.Kind == check.TkBad || hasTypeParam(res, map[*check.TypeInfo]bool{}) {
		res = t.expectedType(c)
	}
	subst, ok := check.CallTypeArgsResult(s.Type.Params, s.Type.Returns, argTys, res)
	if !ok {
		return ps
	}
	for _, v := range subst {
		if v == nil || hasTypeParam(v, map[*check.TypeInfo]bool{}) {
			return ps
		}
	}
	out := make([]*check.TypeInfo, len(ps))
	for i, p := range ps {
		out[i] = check.SubstituteInstance(cr, p, subst)
	}
	return out
}

// linearArg: a sum or difference over identifiers, fields, `count(...)` and
// integer literals, with literal factors: not a variable or literal alone.
func linearArg(e parse.Expr) bool {
	var lin func(e parse.Expr) bool
	lin = func(e parse.Expr) bool {
		switch x := e.(type) {
		case *parse.IdentExpr, *parse.IntLiteral:
			return true
		case *parse.MemberExpr:
			return lin(x.Object)
		case *parse.UnaryExpr:
			return x.Op == scan.MINUS && lin(x.X)
		case *parse.BinaryExpr:
			switch x.Op {
			case scan.PLUS, scan.MINUS:
				return lin(x.Left) && lin(x.Right)
			case scan.STAR:
				_, l := x.Left.(*parse.IntLiteral)
				_, r := x.Right.(*parse.IntLiteral)
				return (l || r) && lin(x.Left) && lin(x.Right)
			}
		case *parse.CallExpr:
			if id, ok := x.Func.(*parse.IdentExpr); ok && id.Name.Name == "count" && len(x.Args) == 1 {
				return lin(x.Args[0].Value)
			}
		}
		return false
	}
	switch e.(type) {
	case *parse.BinaryExpr, *parse.UnaryExpr:
		return lin(e)
	}
	return false
}

// stmtExprs: the expressions a statement evaluates once, at its own point.
func stmtExprs(s parse.Stmt) []parse.Expr {
	switch x := s.(type) {
	case *parse.NameBindStmt:
		return []parse.Expr{x.RHS}
	case *parse.TypedVarDecl:
		return []parse.Expr{x.Init}
	case *parse.MutableVarDecl:
		return []parse.Expr{x.Init}
	case *parse.ReturnStmt:
		return x.Values
	case *parse.ExprStmt:
		return []parse.Expr{x.Expr}
	}
	return nil
}

// uncondCalls: the calls of es evaluated whatever the values: through
// arithmetic, comparisons, `not`, `xor` and the arguments of bare or
// package-qualified calls. Short-circuit operators and method calls
// can evaluate arguments conditionally.
func (t *translator) uncondCalls(es []parse.Expr) map[*parse.CallExpr]bool {
	out := map[*parse.CallExpr]bool{}
	var walk func(e parse.Expr)
	walk = func(e parse.Expr) {
		switch x := e.(type) {
		case *parse.CallExpr:
			switch callee := x.Func.(type) {
			case *parse.IdentExpr:
			case *parse.MemberExpr:
				name, ok := callee.Object.(*parse.IdentExpr)
				if !ok {
					return
				}
				sym := t.cr.Refs[name]
				if sym == nil || sym.Kind != check.SymPackage {
					return
				}
			default:
				return
			}
			out[x] = true
			for _, a := range x.Args {
				walk(a.Value)
			}
		case *parse.BinaryExpr:
			switch x.Op {
			case scan.KW_AND, scan.KW_OR:
				return
			}
			walk(x.Left)
			walk(x.Right)
		case *parse.UnaryExpr:
			walk(x.X)
		}
	}
	for _, e := range es {
		if e != nil {
			walk(e)
		}
	}
	return out
}

// chainSeqType (proof mode, finding #972): the collection type of the values a
// query chain yields, read through the steps that keep the elements
// (subCollectionOps, listLengthOps), a `from` (which only names them) and a
// `select` of a binder (a List of the binder's type: an element of a List or
// Set source, a key or value of a Map source with two binders). nil where
// any step is another.
func (t *translator) chainSeqType(e parse.Expr, depth int) *check.TypeInfo {
	if depth > 16 {
		return nil
	}
	if at := t.typeOf(e); at != nil && !hasTypeParam(at, map[*check.TypeInfo]bool{}) {
		switch at.Kind {
		case check.TkSequence, check.TkSet, check.TkCollection:
			return at
		case check.TkContract:
			// a variable declared `Iterable(T)`: the Ts it yields
			if t.declaredIterable(e) {
				if et := typeArg(at, at.Elem, 0); et != nil && et.Kind != check.TkBad {
					return &check.TypeInfo{Kind: check.TkSequence, Elem: et}
				}
			}
		}
	}
	c, ok := e.(*parse.CallExpr)
	if !ok {
		return nil
	}
	if sym, _ := t.calleeSym(c); sym != nil && sym.Type != nil && sym.Type.Kind == check.TkFunc && len(sym.Type.Returns) == 1 {
		// a call of a yield function: the values it yields, each of its yield
		// type (R-11-YIELD-1)
		if fd := declFn(sym); fd != nil && fd.Yields {
			if et := sym.Type.Returns[0]; et != nil && et.Kind != check.TkBad && !hasTypeParam(et, map[*check.TypeInfo]bool{}) {
				return &check.TypeInfo{Kind: check.TkSequence, Elem: et}
			}
		}
	}
	m, ok := c.Func.(*parse.MemberExpr)
	if !ok {
		return nil
	}
	switch name := m.Member.Name; {
	case name == "from" || subCollectionOps[name] || listLengthOps[name]:
		if name == "remove" {
			return nil
		}
		return t.chainSeqType(m.Object, depth+1)
	case name == "select" && len(c.Args) == 1 && c.Args[0].Name.Name == "":
		if bt := t.chainBinderType(m.Object, c.Args[0].Value, depth+1); bt != nil {
			return &check.TypeInfo{Kind: check.TkSequence, Elem: bt}
		}
	}
	return nil
}

// chainBinderType: the type of the binder `x` names in the chain recv (its
// `from`): the element type of a List or Set source with one binder, the key
// or value type of a Map source with two. nil otherwise.
func (t *translator) chainBinderType(recv parse.Expr, x parse.Expr, depth int) *check.TypeInfo {
	id, ok := x.(*parse.IdentExpr)
	if !ok {
		return nil
	}
	for cur := recv; depth < 16; depth++ {
		c, ok := cur.(*parse.CallExpr)
		if !ok {
			return nil
		}
		m, ok := c.Func.(*parse.MemberExpr)
		if !ok {
			return nil
		}
		if m.Member.Name != "from" {
			cur = m.Object
			continue
		}
		src := t.chainSeqType(m.Object, depth+1)
		if src == nil {
			return nil
		}
		var bt *check.TypeInfo
		for i, a := range c.Args {
			b, ok := a.Value.(*parse.IdentExpr)
			if !ok || b.Name.Name != id.Name.Name {
				continue
			}
			switch {
			case len(c.Args) == 1 && (src.Kind == check.TkSequence || src.Kind == check.TkSet):
				bt = typeArg(src, src.Elem, 0)
			case len(c.Args) == 2 && src.Kind == check.TkCollection && i == 0:
				bt = typeArg(src, src.Key, 0)
			case len(c.Args) == 2 && src.Kind == check.TkCollection && i == 1:
				bt = typeArg(src, src.Value, 1)
			}
		}
		if bt == nil || bt.Kind == check.TkBad || hasTypeParam(bt, map[*check.TypeInfo]bool{}) {
			return nil
		}
		return bt
	}
	return nil
}

// declaredIterable: e is a variable declared of the type `Iterable(T)`.
func (t *translator) declaredIterable(e parse.Expr) bool {
	id, ok := e.(*parse.IdentExpr)
	if !ok {
		return false
	}
	sym := t.cr.Refs[id]
	if sym == nil {
		return false
	}
	var te parse.TypeExpr
	switch d := sym.Decl.(type) {
	case *parse.TypedVarDecl:
		te = d.Typ
	case *parse.MutableVarDecl:
		te = d.Typ
	}
	pt, ok := te.(*parse.ParamType)
	if !ok || len(pt.Args) != 1 {
		return false
	}
	nt, ok := pt.Base.(*parse.NamedType)
	return ok && len(nt.Name) == 1 && nt.Name[0].Name == "Iterable"
}

// mapPartResult: the List type of `keys(m)` / `values(m)` (or the method
// form) of a Map(K, V) m: List(K) / List(V); nil for any other call.
func (t *translator) mapPartResult(c *parse.CallExpr, name string) *check.TypeInfo {
	if i := strings.LastIndex(name, "."); i >= 0 {
		name = name[i+1:]
	}
	var m parse.Expr
	switch f := c.Func.(type) {
	case *parse.IdentExpr:
		if len(c.Args) == 1 && c.Args[0].Name.Name == "" {
			m = c.Args[0].Value
		}
	case *parse.MemberExpr:
		name = f.Member.Name
		if len(c.Args) == 0 {
			m = f.Object
		}
	}
	if m == nil || (name != "keys" && name != "values") {
		return nil
	}
	if sym, _ := t.calleeSym(c); sym != nil {
		if fd := declFn(sym); fd != nil && t.fnName[fd] != "" {
			return nil // a function of this unit
		}
	}
	mt := t.typeOf(m)
	if mt == nil || mt.Kind != check.TkCollection || hasTypeParam(mt, map[*check.TypeInfo]bool{}) {
		return nil
	}
	et := typeArg(mt, mt.Key, 0)
	if name == "values" {
		et = typeArg(mt, mt.Value, 1)
	}
	if et == nil || et.Kind == check.TkBad {
		return nil
	}
	return &check.TypeInfo{Kind: check.TkSequence, Elem: et}
}

// callStepTemp (proof mode, finding #2252): an additive update whose
// increment is a call, `x = x + f(...)` or `x += f(...)` (also `-`), is the
// binding of a fresh name of f's declared range type to the call, then the
// update by that name. The increment of R-10-INVARIANT-1 lies in the
// callee's result type; the trip-count rule reads an increment's range from
// the declarations before the update (`declTops`), as it does for a local
// the program binds itself. The value and the order of effects are the
// same: reading the local x has none, and a call assigns x only through a
// `mutable` argument whose root is x, which keeps the update as written.
func (t *translator) callStepTemp(s parse.Stmt, out []T) []T {
	if len(out) != 1 {
		return out
	}
	var lhs, call parse.Expr
	switch x := s.(type) {
	case *parse.CompoundAssignStmt:
		if x.Op != scan.PLUS_EQ && x.Op != scan.MINUS_EQ {
			return out
		}
		lhs, call = x.LHS, x.RHS
	case *parse.NameBindStmt:
		be, ok := x.RHS.(*parse.BinaryExpr)
		if !ok || (be.Op != scan.PLUS && be.Op != scan.MINUS) {
			return out
		}
		l, ok1 := x.LHS.(*parse.IdentExpr)
		r, ok2 := be.Left.(*parse.IdentExpr)
		if !ok1 || !ok2 || l.Name.Name != r.Name.Name {
			return out
		}
		lhs, call = x.LHS, be.Right
	default:
		return out
	}
	if _, ok := lhs.(*parse.IdentExpr); !ok {
		return out
	}
	c, ok := call.(*parse.CallExpr)
	if !ok {
		return out
	}
	xn := lhs.(*parse.IdentExpr).Name.Name
	for _, a := range c.Args {
		// a `mutable` argument is a loan of its root (R-00-MUTABLE-15): the
		// call assigns x only when x is that root (finding #2284)
		if a.Mutable && local(rootIdent(a.Value)) == local(xn) {
			return out
		}
	}
	ct := t.typeOf(c)
	if ct == nil || ct.Kind != check.TkRange {
		return out
	}
	m, ok := out[0].(map[string]T)
	if !ok {
		return out
	}
	as, ok := m["assign"].(map[string]T)
	if !ok {
		return out
	}
	x, _ := as["x"].(string)
	em, ok := as["e"].(map[string]T)
	if !ok {
		return out
	}
	p, ok := em["prim"].(map[string]T)
	if !ok || (p["op"] != "add" && p["op"] != "sub") {
		return out
	}
	args, ok := p["args"].([]T)
	if !ok || len(args) != 2 {
		return out
	}
	if v, ok := args[0].(map[string]T); !ok || v["var"] == nil || v["var"].(map[string]T)["x"] != x {
		return out
	}
	if cm, ok := args[1].(map[string]T); !ok || cm["call"] == nil {
		return out
	}
	t.fresh++
	name := fmt.Sprintf("%s'step%d", x, t.fresh)
	return []T{sDecl(name, t.ty(ct, c), args[1]), sAssign(x, ePrim(p["op"].(string), args[0], eVar(name)))}
}

// selfCallTemp (proof mode, finding #996): `x = f(..., x, ...)` of a List or
// String x is the binding of a fresh name to the call followed by `x =` that
// name: the same value, and the callee's ensure over the result's length
// (lenCallFacts, which excludes a call that reads x) relates the fresh name
// to x before x is rebound.
func (t *translator) selfCallTemp(s parse.Stmt, out []T) []T {
	nb, ok := s.(*parse.NameBindStmt)
	if !ok || len(out) != 1 {
		return out
	}
	id, ok := nb.LHS.(*parse.IdentExpr)
	if !ok {
		return out
	}
	c, ok := nb.RHS.(*parse.CallExpr)
	if !ok {
		return out
	}
	reads := false
	for _, a := range c.Args {
		if ai, ok := a.Value.(*parse.IdentExpr); ok && ai.Name.Name == id.Name.Name {
			reads = true
		}
	}
	xt := t.typeOf(nb.LHS)
	if !reads || xt == nil || (xt.Kind != check.TkSequence) {
		return out
	}
	m, ok := out[0].(map[string]T)
	if !ok {
		return out
	}
	as, ok := m["assign"].(map[string]T)
	if !ok {
		return out
	}
	e := as["e"]
	if em, ok := e.(map[string]T); !ok || em["call"] == nil {
		return out
	}
	x, _ := as["x"].(string)
	t.fresh++
	name := fmt.Sprintf("%s'next%d", x, t.fresh)
	return []T{sDecl(name, t.ty(xt, nb.LHS), e), sAssign(x, eVar(name))}
}

// isScalarRefPayload: an `@T`'s payload a binding converts (an integer,
// enumeration, Boolean, code point or real), not a reference.
func isScalarRefPayload(ti *check.TypeInfo) bool {
	switch ti.Kind {
	case check.TkIntegral, check.TkCountable, check.TkRange, check.TkEnum, check.TkBoolean, check.TkChar, check.TkByte, check.TkReal, check.TkDecimal:
		return true
	}
	return false
}

// classIterElem (finding #2261): the element type of a class implementing
// Iterable, the yield type of its `iterator` (R-06-ITER-1); of a generic
// class's instance (`Bag(Small)`), the generic iterator's yield type with each
// type parameter replaced by its type argument. nil when ti is not such a
// class or the type stays open.
func (t *translator) classIterElem(ti *check.TypeInfo) *check.TypeInfo {
	if ti == nil || ti.Kind != check.TkClass {
		return nil
	}
	it := check.IterableClassIterator(t.cr, ti)
	if it == nil {
		if base := t.cr.GenericBase(ti); base != nil {
			it = check.IterableClassIterator(t.cr, base)
		}
	}
	if it == nil {
		return nil
	}
	et := check.InstanceFieldType(t.cr, ti, it.Type.Returns[0])
	if et == nil || et.Kind == check.TkBad || hasTypeParam(et, map[*check.TypeInfo]bool{}) {
		return nil
	}
	return et
}

// loopVarType: the type the checker bound to the loop variable name of x, nil when unset.
func (t *translator) loopVarType(x *parse.ForStmt, name string) *check.TypeInfo {
	bs := t.cr.Scopes[x]
	if bs == nil {
		return nil
	}
	if sym := bs.Lookup(name); sym != nil && sym.Type != nil && sym.Type.Kind != check.TkBad {
		return sym.Type
	}
	return nil
}

// selectElem: the element type of the query chain `recv.select(proj)` whose projection is a
// form projectionType reads (the binder, a field of it), over a chain of element-preserving
// combinators on a typed collection; nil otherwise.
func (t *translator) selectElem(e parse.Expr) *check.TypeInfo {
	c, ok := e.(*parse.CallExpr)
	if !ok || len(c.Args) != 1 || c.Args[0].Name.Name != "" {
		return nil
	}
	m, ok := c.Func.(*parse.MemberExpr)
	if !ok || m.Member.Name != "select" {
		return nil
	}
	elem := t.chainElemType(m.Object, 0)
	if elem == nil {
		return nil
	}
	pt := t.projectionType(m.Object, c.Args[0].Value, elem)
	if pt == nil || pt.Kind == check.TkBad || hasTypeParam(pt, map[*check.TypeInfo]bool{}) {
		return nil
	}
	return pt
}

// chainElemType: the element type of a query chain of element-preserving combinators over a
// List, Set or Iterable; nil when the source is not one.
func (t *translator) chainElemType(e parse.Expr, depth int) *check.TypeInfo {
	if depth > 16 {
		return nil
	}
	if ti := t.typeOf(e); ti != nil {
		switch ti.Kind {
		case check.TkSequence, check.TkSet:
			if et := typeArg(ti, ti.Elem, 0); et != nil && et.Kind != check.TkBad {
				return et
			}
		case check.TkContract:
			if len(ti.Params) == 1 && ti.Params[0] != nil && ti.Params[0].Kind != check.TkBad {
				return ti.Params[0]
			}
		}
	}
	if c, ok := e.(*parse.CallExpr); ok {
		if m, ok := c.Func.(*parse.MemberExpr); ok {
			switch m.Member.Name {
			case "from", "where", "order_by", "order_by_descending", "then_by", "then_by_descending",
				"take", "skip", "take_while", "drop_while", "skip_while", "distinct", "distinct_by", "reverse":
				return t.chainElemType(m.Object, depth+1)
			}
		}
	}
	return nil
}

// closedText: e is a text literal marked as text, `cpList` of a literal list (finding #1520).
func closedText(e map[string]T) bool {
	pr, ok := e["prim"].(map[string]T)
	if !ok || pr["op"] != "cpList" {
		return false
	}
	as, ok := pr["args"].([]T)
	if !ok || len(as) != 1 {
		return false
	}
	y, ok := as[0].(map[string]T)
	if !ok {
		return false
	}
	_, lit := y["val"]
	return lit
}

// unionTy: the core type of a union. A union that holds itself (JsonObject(members: Map(String,
// JsonValue))) is the nominal `named` type of the Lean core, as a recursive group is (groupTy,
// finding #897): its definition lists each member in its declared type, and a reference back to
// the union is the open reference `named U []`, which the core closes with the group; any other
// union is the union of its members. Texts are checked CodePoint lists (finding #1283), so a
// recursive union that holds one needs the reference to be its own type, not an unchecked name.
func (t *translator) unionTy(ti *check.TypeInfo, at parse.Node) T {
	name := t.nameOf(ti)
	return t.recBuild(name, ti, func() T { return t.unionTy0(ti, name, at) })
}

func (t *translator) unionTy0(ti *check.TypeInfo, name string, at parse.Node) T {
	var tags []string
	var ps []T
	for _, c := range ti.Cases {
		tags = append(tags, c.Name)
		ps = append(ps, t.unionPayloadTy(c, at))
	}
	return tyUnion(name, tags, ps)
}

func (t *translator) unionPayloadTy(c check.UnionCase, at parse.Node) T {
	if c.Type != nil {
		return t.ty(c.Type, at)
	}
	var names []string
	var types []T
	for _, f := range c.Fields {
		names = append(names, f.Name)
		types = append(types, t.ty(f.Type, at))
	}
	return tyRecord(c.Name, names, types)
}

// tyDecimalOf is the decimal type of ti with its exact declared bounds.
func tyDecimalOf(name string, ti *check.TypeInfo) T {
	lo, hi := ti.DecimalUnits()
	return tyDecimal(name, ti.DecScale, lo, hi)
}
