package lower

import (
	"fmt"
	"os"

	"bravac/check"
	"bravac/lower/ir"
	"bravac/parse"
)

// plainForeignCall reports a call of a Brava function another unit
// defines (a standard-library or used package's function with a body),
// by the overload the checker picked, whose lowering is the call itself:
// its arguments passed by value in parameter order, its result returned.
// It is the one predicate both paths route by (docs/implement/rc_migration_plan.md P7,
// docs/spec/design/decisions.md r7c): lowerCall lowers such a call through
// lowerCallOverload before any hardwired arm, and the OIR emitter calls
// the same function with the OIR's operands. A call the predicate does
// not accept keeps the old chain (a hardwired operation, an intrinsic,
// a runtime-served signature, a generic, a loan, a call an operand type
// routes to another kernel).
func (l *lowerer) plainForeignCall(x *parse.CallExpr) (*parse.FunctionDecl, funcEntry, bool) {
	return l.foreignCallOf(x, false)
}

// foreignCallOf is plainForeignCall; with loans, a `mutable` argument of a
// `mutable` parameter is admitted too (the OIR emitter lends its slot,
// emitCall: one convention for every Brava function, of any unit).
func (l *lowerer) foreignCallOf(x *parse.CallExpr, loans bool) (*parse.FunctionDecl, funcEntry, bool) {
	picked := l.cr.Overload[x]
	if picked == nil && loans {
		if sym := l.calleeSymOf(x); sym != nil {
			if fd, ok := sym.Decl.(*parse.FunctionDecl); ok &&
				(runtimeForwarded(fd) || fd.Gateway != "" && fd.Body != nil) {
				picked = sym
			}
		}
	}
	if picked == nil || picked.Kind != check.SymFunction || l.cr.MethodOverload[x] != nil {
		return nil, funcEntry{}, false
	}
	switch fn := x.Func.(type) {
	case *parse.IdentExpr:
	case *parse.MemberExpr:
		// `Pkg.f(…)`: a package-qualified call (no receiver)
		id, ok := fn.Object.(*parse.IdentExpr)
		if !ok {
			return nil, funcEntry{}, false
		}
		if ps := l.cr.Refs[id]; ps == nil || (ps.Kind != check.SymPackage && ps.Kind != check.SymGateway) {
			return nil, funcEntry{}, false
		}
	default:
		return nil, funcEntry{}, false
	}
	fd, ok := picked.Decl.(*parse.FunctionDecl)
	if !ok || fd == nil {
		return nil, funcEntry{}, false
	}
	// A runtime-forwarded package function has an ordinary Brava ABI
	// wrapper even though its declaration has no body.
	forwarded := loans && runtimeForwarded(fd)
	if (fd.Body == nil && !fd.Interface && !forwarded) || (fd.IsExternal && !forwarded) || fd.IsSeparate ||
		fd.IntrinsicName != "" || (fd.Gateway != "" && fd.Body == nil) || universeStub(fd) || (functionYields(fd) && !(loans && fd.Yields && len(fd.Returns) <= 1)) {
		return nil, funcEntry{}, false
	}
	if _, own := l.cr.Symbols[fd]; own {
		return nil, funcEntry{}, false // a function of this unit
	}
	e, ok := l.funcByDecl[fd]
	if !ok || e.intrinsicName != "" || e.gatewayIntrinsic {
		return nil, funcEntry{}, false
	}
	sym := l.symOf(fd)
	if sym == nil || sym.Type == nil || sym.Type.Kind != check.TkFunc || mentionsTypeParamFn(sym.Type) || deepOpen(sym.Type, 0) ||
		len(sym.Type.Params) != len(fd.Params) || len(x.Args) != len(fd.Params) {
		return nil, funcEntry{}, false
	}
	for i, a := range x.Args {
		// (a named argument in its parameter's own position, `capture(p,
		// name = "first")`, is that positional argument)
		if (a.Name.Name != "" && a.Name.Name != fd.Params[i].Name.Name) || a.From || a.KeyExpr != nil {
			return nil, funcEntry{}, false
		}
		if (a.Mutable || fd.Params[i].Mutable) && (!loans || a.Mutable != fd.Params[i].Mutable) {
			return nil, funcEntry{}, false
		}
	}
	// an imported class's own function wins over a same-named function
	// the checker picked (lowerCallOverload, finding #425)
	if id, isIdent := x.Func.(*parse.IdentExpr); isIdent && len(x.Args) > 0 {
		if key := l.externClassFuncForArg(id.Name.Name, x.Args[0].Value, len(x.Args)); key != "" {
			if own, ok := l.knownFuncs[key]; ok && l.classFuncWins(own.overloadDecl, fd) {
				return nil, funcEntry{}, false
			}
		}
	}
	if l.sretEligible(fd) || l.tupEligible(fd) {
		return nil, funcEntry{}, false
	}
	// a call another operation computes by its operands' type: Math on
	// binary32 operands is its binary32 kernel's (#617)
	if _, single := l.mathSingleKernel(x); single {
		return nil, funcEntry{}, false
	}
	return fd, e, true
}

// separateCall reports a call of an `is separate` slot (§12.14, of this
// unit or another): a Brava function the bound provider defines under the
// slot's consumer-mangled name (decl.go, extern.go), called like any
// Brava function — its arguments borrowed, its result owned (D-RC-12) —
// with positional by-value arguments and scalar, String or object
// parameters. Several results use the ordinary aggregate return ABI.
func (l *lowerer) separateCall(x *parse.CallExpr) (*parse.FunctionDecl, funcEntry, bool) {
	picked := l.cr.Overload[x]
	if picked == nil {
		if id, ok := x.Func.(*parse.IdentExpr); ok {
			picked = l.cr.Refs[id]
		}
	}
	if picked == nil || picked.Kind != check.SymFunction || l.cr.MethodOverload[x] != nil {
		return nil, funcEntry{}, false
	}
	switch fn := x.Func.(type) {
	case *parse.IdentExpr:
	case *parse.MemberExpr:
		id, ok := fn.Object.(*parse.IdentExpr)
		if !ok {
			return nil, funcEntry{}, false
		}
		if ps := l.cr.Refs[id]; ps == nil || ps.Kind != check.SymPackage {
			return nil, funcEntry{}, false
		}
	default:
		return nil, funcEntry{}, false
	}
	fd, ok := picked.Decl.(*parse.FunctionDecl)
	if !ok || fd == nil || !fd.IsSeparate || fd.Body != nil || fd.IsExternal || fd.IntrinsicName != "" || fd.Gateway != "" {
		return nil, funcEntry{}, false
	}
	e, ok := l.funcByDecl[fd]
	if !ok || e.mangled == "" || e.intrinsicName != "" || e.gatewayIntrinsic {
		return nil, funcEntry{}, false
	}
	sym := l.symOf(fd)
	if sym == nil || sym.Type == nil || sym.Type.Kind != check.TkFunc || mentionsTypeParamFn(sym.Type) ||
		len(sym.Type.Params) != len(fd.Params) || len(x.Args) != len(fd.Params) {
		return nil, funcEntry{}, false
	}
	for i, a := range x.Args {
		if a.Name.Name != "" || a.From || a.KeyExpr != nil || a.Mutable || fd.Params[i].Mutable {
			return nil, funcEntry{}, false
		}
	}
	if l.sretEligible(fd) || l.tupEligible(fd) {
		return nil, funcEntry{}, false
	}
	return fd, e, true
}

// intrinsicCall reports a call of a function bound to an intrinsic
// (`is intrinsic "brava.math_sqrt"`, §16.9; not a gateway binding), by
// the overload the checker picked, positional by-value arguments: its
// lowering is the intrinsic's single-instruction emitter
// (lowerIntrinsicCallTI) on the arguments as they are. Like
// plainForeignCall it is the one predicate both paths route by: lowerCall
// takes such a call to lowerCallOverload's intrinsic branch before any
// hardwired arm, the OIR emitter calls the same emitter.
func (l *lowerer) intrinsicCall(x *parse.CallExpr) (*parse.FunctionDecl, funcEntry, bool) {
	picked := l.cr.Overload[x]
	if picked == nil || picked.Kind != check.SymFunction || l.cr.MethodOverload[x] != nil {
		return nil, funcEntry{}, false
	}
	switch fn := x.Func.(type) {
	case *parse.IdentExpr:
	case *parse.MemberExpr:
		id, ok := fn.Object.(*parse.IdentExpr)
		if !ok {
			return nil, funcEntry{}, false
		}
		if ps := l.cr.Refs[id]; ps == nil || ps.Kind != check.SymPackage {
			return nil, funcEntry{}, false
		}
	default:
		return nil, funcEntry{}, false
	}
	fd, ok := picked.Decl.(*parse.FunctionDecl)
	if !ok || fd == nil || fd.IntrinsicName == "" || fd.Gateway != "" || universeStub(fd) || len(x.Args) != len(fd.Params) {
		return nil, funcEntry{}, false
	}
	e, ok := l.funcByDecl[fd]
	if !ok || e.intrinsicName == "" || e.gatewayIntrinsic {
		return nil, funcEntry{}, false
	}
	for i, a := range x.Args {
		if a.Name.Name != "" || a.From || a.KeyExpr != nil || a.Mutable || fd.Params[i].Mutable || fd.Params[i].Default != nil {
			return nil, funcEntry{}, false
		}
	}
	if id, isIdent := x.Func.(*parse.IdentExpr); isIdent && len(x.Args) > 0 {
		if key := l.externClassFuncForArg(id.Name.Name, x.Args[0].Value, len(x.Args)); key != "" {
			if own, ok := l.knownFuncs[key]; ok && l.classFuncWins(own.overloadDecl, fd) {
				return nil, funcEntry{}, false
			}
		}
	}
	if _, single := l.mathSingleKernel(x); single {
		return nil, funcEntry{}, false
	}
	return fd, e, true
}

// intrinsicRetType is the LLVM result type of the intrinsic call x on
// args: the call's type, else (a generic `T: Discrete` result) its first
// argument's (lowerCallOverload).
func (l *lowerer) intrinsicRetType(x *parse.CallExpr, args []value) string {
	retTy := ""
	if ti, ok := l.cr.TypeOf[x]; ok && ti != nil {
		retTy = ir.LLVMType(ti)
	}
	if retTy == "" || retTy == "ptr" {
		if len(args) > 0 {
			retTy = args[0].ty
		}
	}
	return retTy
}

// externalCall reports a call of a runtime-served external function
// (`is external "" "brava_rt_utf8_byte_length"`, of this unit or another),
// by the overload the checker picked, positional by-value arguments, whose
// parameters and result are scalars or Strings: nothing it takes or gives
// is counted, so its lowering is the call itself. Io's calls keep their
// own lowering (lowerIoCall). Like plainForeignCall it is the one
// predicate both paths route by.
func (l *lowerer) externalCall(x *parse.CallExpr) (*parse.FunctionDecl, funcEntry, bool) {
	return l.externalCallOf(x, false)
}

// externalListCall: a runtime-served external whose arguments or result
// include a List of Strings or scalars (`StringOps.split`,
// `Utf8.validate`): the runtime's function borrows its arguments and
// returns its result owned (D-RC-12), as the old path's call takes them.
func (l *lowerer) externalListCall(x *parse.CallExpr) (*parse.FunctionDecl, funcEntry, bool) {
	return l.externalCallOf(x, true)
}

func (l *lowerer) externalCallOf(x *parse.CallExpr, listResult bool) (*parse.FunctionDecl, funcEntry, bool) {
	picked := l.cr.Overload[x]
	if picked == nil || picked.Kind != check.SymFunction || l.cr.MethodOverload[x] != nil {
		return nil, funcEntry{}, false
	}
	switch fn := x.Func.(type) {
	case *parse.IdentExpr:
	case *parse.MemberExpr:
		id, ok := fn.Object.(*parse.IdentExpr)
		if !ok {
			return nil, funcEntry{}, false
		}
		if ps := l.cr.Refs[id]; ps == nil || ps.Kind != check.SymPackage {
			return nil, funcEntry{}, false
		}
	default:
		return nil, funcEntry{}, false
	}
	if _, io := check.IoCallee(x, l.cr); io {
		return nil, funcEntry{}, false
	}
	fd, ok := picked.Decl.(*parse.FunctionDecl)
	if !ok || fd == nil || !fd.IsExternal || fd.IntrinsicName != "" || fd.Gateway != "" || universeStub(fd) ||
		len(x.Args) != len(fd.Params) {
		return nil, funcEntry{}, false
	}
	e, ok := l.funcByDecl[fd]
	if !ok || e.intrinsicName != "" || e.gatewayIntrinsic {
		return nil, funcEntry{}, false
	}
	sym := l.symOf(fd)
	if sym == nil || sym.Type == nil || sym.Type.Kind != check.TkFunc || mentionsTypeParamFn(sym.Type) ||
		len(sym.Type.Params) != len(fd.Params) || len(sym.Type.Returns) > 1 {
		return nil, funcEntry{}, false
	}
	plainTy := func(ti *check.TypeInfo) bool {
		if ti == nil {
			return false
		}
		if check.IsCodePointList(check.AsList(ti)) {
			// a String: the address of its seq, borrowed (D-RC-12)
			return ti.BoundedCap == 0
		}
		switch ir.LLVMType(ti) {
		case "i1", "i8", "i64", "double":
			return !check.IsIntegralCourier(ti)
		}
		return false
	}
	plainList := func(ti *check.TypeInfo) bool {
		return ti != nil && ti.Kind == check.TkSequence && ti.BoundedCap == 0 && plainTy(setElemType(ti))
	}
	hasList := false
	for i, a := range x.Args {
		if a.Name.Name != "" || a.From || a.KeyExpr != nil || a.Mutable || fd.Params[i].Mutable {
			return nil, funcEntry{}, false
		}
		if listResult && plainList(sym.Type.Params[i]) {
			hasList = true
			continue
		}
		if !plainTy(sym.Type.Params[i]) {
			return nil, funcEntry{}, false
		}
	}
	for _, r := range sym.Type.Returns {
		if listResult && plainList(r) {
			hasList = true
			continue
		}
		if !plainTy(r) {
			return nil, funcEntry{}, false
		}
	}
	if listResult && !hasList {
		return nil, funcEntry{}, false
	}
	if id, isIdent := x.Func.(*parse.IdentExpr); isIdent && len(x.Args) > 0 {
		if key := l.externClassFuncForArg(id.Name.Name, x.Args[0].Value, len(x.Args)); key != "" {
			if own, ok := l.knownFuncs[key]; ok && l.classFuncWins(own.overloadDecl, fd) {
				return nil, funcEntry{}, false
			}
		}
	}
	if _, single := l.mathSingleKernel(x); single {
		return nil, funcEntry{}, false
	}
	return fd, e, true
}

// foreignGenericCallee: a call of a consumed package's generic function
// with a body (not a class's), positional arguments, by the
// overload the checker picked; the OIR emitter calls its instance
// (instantiateCall).
func (l *lowerer) foreignGenericCallee(x *parse.CallExpr) (*parse.FunctionDecl, *check.Symbol, bool) {
	picked := l.cr.Overload[x]
	if picked == nil {
		// a single candidate the resolver bound directly (no overload set
		// to pick from): List's sublist operations of Collections
		if sym := l.calleeSymOf(x); sym != nil && sym.Kind == check.SymFunction && sym.Decl != nil {
			picked = sym
		}
	}
	if picked == nil || picked.Kind != check.SymFunction || l.cr.MethodOverload[x] != nil {
		return nil, nil, false
	}
	switch fn := x.Func.(type) {
	case *parse.IdentExpr:
	case *parse.MemberExpr:
		id, ok := fn.Object.(*parse.IdentExpr)
		if !ok {
			return nil, nil, false
		}
		if ps := l.cr.Refs[id]; ps == nil || ps.Kind != check.SymPackage {
			return nil, nil, false
		}
	default:
		return nil, nil, false
	}
	fd, ok := picked.Decl.(*parse.FunctionDecl)
	if !ok || fd == nil || fd.Body == nil || fd.IsExternal || fd.IsSeparate || fd.Ctor != nil ||
		fd.IntrinsicName != "" || fd.Gateway != "" || universeStub(fd) || functionYields(fd) {
		return nil, nil, false
	}
	if _, own := l.cr.Symbols[fd]; own {
		return nil, nil, false
	}
	if _, ok := l.funcByDecl[fd]; !ok {
		return nil, nil, false
	}
	sym := l.symOf(fd)
	if sym == nil || sym.Type == nil || sym.Type.Kind != check.TkFunc || !(mentionsTypeParamFn(sym.Type) || deepOpen(sym.Type, 0)) ||
		len(sym.Type.Params) != len(fd.Params) || len(x.Args) != len(fd.Params) {
		return nil, nil, false
	}
	for i, a := range x.Args {
		// (a named argument in its parameter's place is that positional one,
		// as emitCall reads it: `assert_equal(expected = e, actual = a, ...)`)
		if (a.Name.Name != "" && a.Name.Name != fd.Params[i].Name.Name) || a.From || a.KeyExpr != nil || a.Mutable != fd.Params[i].Mutable {
			return nil, nil, false
		}
	}
	if l.sretEligible(fd) || l.tupEligible(fd) {
		return nil, nil, false
	}
	if _, single := l.mathSingleKernel(x); single {
		return nil, nil, false
	}
	return fd, sym, true
}

// classFuncByArg is the consumed generic class's own bodied function a
// bare call names when the checker bound it to the universe's stub
// (`enqueue(q, v)` on a PriorityQueue, finding #580): the class's
// registration picked by the first argument (externClassFuncForArg), as
// the old path calls it; no argument named or lent `mutable`.
func (l *lowerer) classFuncByArg(x *parse.CallExpr) (*parse.FunctionDecl, *check.Symbol, bool) {
	id, ok := x.Func.(*parse.IdentExpr)
	if !ok || len(x.Args) == 0 || l.cr.MethodOverload[x] != nil {
		return nil, nil, false
	}
	key := l.externClassFuncForArg(id.Name.Name, x.Args[0].Value, len(x.Args))
	if key == "" {
		return nil, nil, false
	}
	ent := l.knownFuncs[key]
	fd := ent.overloadDecl
	if fd == nil || fd.Body == nil || fd.IsExternal || fd.IntrinsicName != "" || fd.Ctor != nil || functionYields(fd) ||
		len(fd.Params) != len(x.Args) {
		return nil, nil, false
	}
	if _, own := l.cr.Symbols[fd]; own {
		return nil, nil, false
	}
	if _, ok := l.funcByDecl[fd]; !ok {
		l.funcByDecl[fd] = ent
	}
	sym := l.symOf(fd)
	if sym == nil || sym.Type == nil {
		if ecr := l.externCRFor(fd); ecr != nil {
			sym = ecr.Symbols[fd]
		}
	}
	if sym == nil || sym.Type == nil || sym.Type.Kind != check.TkFunc || !mentionsTypeParamFn(sym.Type) || len(sym.Type.Params) != len(fd.Params) {
		return nil, nil, false
	}
	for i, a := range x.Args {
		// (a `mutable` parameter takes the caller's slot: `dequeue(mutable q)`)
		if a.Name.Name != "" || a.From || a.KeyExpr != nil || a.Mutable != fd.Params[i].Mutable {
			return nil, nil, false
		}
	}
	if l.sretEligible(fd) || l.tupEligible(fd) {
		return nil, nil, false
	}
	return fd, sym, true
}

// gatewayForeignCall reports `Gw.f(…)` of a bodied Brava function of a
// gateway compiled as its own unit (§16.1, R-16-HWTYPE-2's
// fixture/TicksGw): a Brava function like a package's, called by the name
// it links under with its arguments borrowed and its result owned
// (D-RC-12), as lowerCallGateway calls it. The OIR emitter's; the
// gateway's external bindings and intrinsics keep their own arms.
func (l *lowerer) gatewayForeignCall(x *parse.CallExpr) (*parse.FunctionDecl, funcEntry, bool) {
	var name string
	switch fn := x.Func.(type) {
	case *parse.IdentExpr:
		name = fn.Name.Name // used unqualified (`use GroupGw`)
	case *parse.MemberExpr:
		id, ok := fn.Object.(*parse.IdentExpr)
		if !ok {
			return nil, funcEntry{}, false
		}
		// the gateway's own name, or the package a gateway unit is used as
		if gs := l.cr.Refs[id]; gs == nil || (gs.Kind != check.SymGateway && gs.Kind != check.SymPackage) {
			return nil, funcEntry{}, false
		}
		name = fn.Member.Name
	default:
		return nil, funcEntry{}, false
	}
	picked := l.calleeSymOf(x)
	if picked == nil || picked.Kind != check.SymFunction || l.cr.MethodOverload[x] != nil {
		return nil, funcEntry{}, false
	}
	fd, ok := picked.Decl.(*parse.FunctionDecl)
	if !ok || fd == nil || fd.Gateway == "" || fd.Body == nil || fd.IsExternal || fd.IsSeparate || fd.IntrinsicName != "" || functionYields(fd) {
		return nil, funcEntry{}, false
	}
	if _, own := l.cr.Symbols[fd]; own {
		return nil, funcEntry{}, false // a function of this unit
	}
	e, ok := l.funcByDecl[fd]
	if !ok {
		e, ok = l.knownFuncs[name]
	}
	if !ok || e.mangled == "" || e.intrinsicName != "" || e.gatewayIntrinsic {
		return nil, funcEntry{}, false
	}
	sym := picked
	if sym.Type == nil || sym.Type.Kind != check.TkFunc || mentionsTypeParamFn(sym.Type) ||
		len(sym.Type.Params) != len(fd.Params) || len(x.Args) != len(fd.Params) {
		return nil, funcEntry{}, false
	}
	for i, a := range x.Args {
		if a.Name.Name != "" || a.From || a.KeyExpr != nil || a.Mutable || fd.Params[i].Mutable {
			return nil, funcEntry{}, false
		}
	}
	if l.sretEligible(fd) || l.tupEligible(fd) {
		return nil, funcEntry{}, false
	}
	return fd, e, true
}

// oirForeignCall is the OIR emitter's call of another unit's Brava
// function: plainForeignCall's, or a gateway unit's (gatewayForeignCall).
func (l *lowerer) oirForeignCall(x *parse.CallExpr) (*parse.FunctionDecl, funcEntry, bool) {
	if fd, e, ok := l.foreignCallOf(x, true); ok {
		return fd, e, ok
	}
	return l.gatewayForeignCall(x)
}

// deepOpen reports a type that names a type parameter anywhere: in its
// arguments, its element, key or value, or a function type's parameters
// and results (`from_row: function(Row) return R`, a result `@R`), which
// mentionsTypeParamFn's shallow reading misses.
func deepOpen(ti *check.TypeInfo, depth int) bool {
	if ti == nil || depth > 8 {
		return false
	}
	if ti.Kind == check.TkTypeParam {
		return true
	}
	for _, xs := range [][]*check.TypeInfo{ti.Params, ti.Returns} {
		for _, x := range xs {
			if deepOpen(x, depth+1) {
				return true
			}
		}
	}
	return deepOpen(ti.Elem, depth+1) || deepOpen(ti.Key, depth+1) || deepOpen(ti.Value, depth+1)
}

// contractImpl is the implementation, for a value of type argTI, of the
// body-less contract function fd: the function of fd's name and arity,
// with a body (or read from an interface file), whose first parameter's
// type is argTI's (by identity, else by base name), not generic, of this
// unit or a consumed package (funcByDecl).
func (l *lowerer) contractImpl(fd *parse.FunctionDecl, argTI *check.TypeInfo) (*parse.FunctionDecl, funcEntry, *check.Symbol, bool) {
	if argTI == nil || (argTI.Kind != check.TkClass && argTI.Kind != check.TkGroup) {
		return nil, funcEntry{}, nil, false
	}
	name := l.baseTypeName(argTI)
	if n, ok := l.instTypeNames[argTI]; ok {
		name = n // a type argument of the instance being lowered
	} else if n, ok := l.instCopyNames[argTI]; ok {
		name = n
	}
	var found *parse.FunctionDecl
	var fent funcEntry
	var fsym *check.Symbol
	n := 0
	for d, ent := range l.funcByDecl {
		if d == fd || d.Name.Name != fd.Name.Name || len(d.Params) != len(fd.Params) || (d.Body == nil && !d.Interface) ||
			d.IsExternal || d.IntrinsicName != "" || ent.mangled == "" {
			continue
		}
		sym := l.symOf(d)
		if sym == nil && l.homeCR != nil {
			sym = l.homeCR.Symbols[d]
		}
		if sym == nil || sym.Type == nil {
			if ecr := l.externCRFor(d); ecr != nil {
				sym = ecr.Symbols[d]
			}
		}
		if sym == nil || sym.Type == nil || sym.Type.Kind != check.TkFunc || len(sym.Type.Params) != len(d.Params) || deepOpen(sym.Type, 0) || len(sym.Type.Returns) > 1 {
			continue
		}
		p0 := sym.Type.Params[0]
		if os.Getenv("OIR_WHY") != "" {
			fmt.Fprintf(os.Stderr, "oir-why:   contract impl candidate %s p0 %q want %q same %v\n", ent.mangled, l.baseTypeName(p0), name, p0 == argTI)
		}
		if p0 != argTI && (p0 == nil || l.baseTypeName(p0) != name) {
			continue
		}
		found, fent, fsym = d, ent, sym
		n++
	}
	if n != 1 || l.sretEligible(found) || l.tupEligible(found) {
		return nil, funcEntry{}, nil, false // (none, or two candidates: not chosen by name)
	}
	return found, fent, fsym, true
}
