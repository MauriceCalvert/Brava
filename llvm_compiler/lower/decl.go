package lower

import (
	"fmt"
	"strings"

	"bravac/check"
	"bravac/lower/facts"
	"bravac/lower/ir"
	"bravac/parse"
)

// lowerFunction emits one LLVM function definition for a Brava
// FunctionDecl. Functions without a body (signature-only and
// `is external` declarations) are emitted as `declare` externs.
func (l *lowerer) lowerFunction(fd *parse.FunctionDecl, pkg string) {
	l.checkRuntimeBoundary(fd)
	l.lowerFunctionNamed(fd, pkg, "")
	if e, ok := l.funcByDecl[fd]; ok && (l.sretEligible(fd) || l.vretEligible(fd) || l.tupEligible(fd)) {
		l.lowerSretVariant(fd, pkg, e.mangled) // finding #839
	}
	if e, ok := l.funcByDecl[fd]; ok && l.curVP == nil && l.vpEligible(fd) {
		// by-value parameters (sub-step 7.5): the payload-pointer variant,
		// and its result-slot form when the result is held by value too
		l.lowerVPVariant(fd, pkg, e.mangled, false)
		if l.vretEligible(fd) {
			l.lowerVPVariant(fd, pkg, e.mangled, true)
		}
	}
	if e, ok := l.funcByDecl[fd]; ok && fd.Body != nil && l.reuseEligibleDecl(fd) {
		l.lowerReuseVariant(fd, pkg, e.mangled) // finding #2256
	}
}

// lowerFunctionNamed is lowerFunction with an optional mangled-name
// override: a generic instance (finding #400) emits fd's body under its
// own instance name.
func (l *lowerer) lowerFunctionNamed(fd *parse.FunctionDecl, pkg string, instanceName string) {
	// Intrinsic functions are inlined at call sites; they do not
	// emit any declare or define.
	if fd.IntrinsicName != "" {
		return
	}
	// `is external` functions use the raw external symbol (the
	// second string after `is external "lib" "sym"`) as the LLVM
	// mangled name so the linker finds the right target.
	name := ir.Mangle(l.manglePkg(pkg), fd.Name.Name)
	if sym := externSymName(fd); sym != "" {
		name = "@" + sym
	}
	// Use the pre-registered mangled name (which includes overload suffixes).
	if e, ok := l.funcByDecl[fd]; ok {
		name = e.mangled
	}
	if instanceName != "" {
		name = instanceName
	}
	sig := l.functionSig(fd, name)
	if l.curReuse {
		// a template constructor's in-place variant: the count of the
		// template's known holders (rebind.go, finding #2273)
		sig.Params = append(sig.Params, ir.Param{Type: "i64", Name: reuseCountParam})
	}
	if l.curSret != "" {
		// finding #839: the result block
		sig.Params = append([]ir.Param{{Type: "ptr", Name: "%__sret"}}, sig.Params...)
		if rt := returnType(l.cr, fd); rt.Kind == check.TkResults {
			// the tuple variant (finding #847) returns its result block
			sig.Ret = "ptr"
		}
	}

	if fd.Body == nil {
		if fd.IsSeparate {
			// `is separate` slot: emit a `declare` extern under the
			// consumer's mangled name and leave the symbol unresolved.
			// The build's bound provider (§12.14) defines it — its
			// public function mangles under this same consumer name — and
			// the linker resolves the binding. An unresolved slot in the
			// final build is E_SEPARATE_UNBOUND (brief 80). Unlike the
			// no-body stub below, no panicking body is emitted.
			l.b.Mod.AddExternSig(sig)
			entry := funcEntry{
				mangled: name, retType: ir.LLVMType(returnType(l.cr, fd)),
				overloadDecl: fd,
			}
			l.knownFuncs[fd.Name.Name] = entry
			l.funcByDecl[fd] = entry
			return
		}
		if externSymName(fd) != "" {
			// Truly external: emit declare and register.
			l.b.Mod.AddExternSig(sig)
			l.noteForeign(name)
			entry := funcEntry{
				mangled: name, retType: ir.LLVMType(returnType(l.cr, fd)),
				overloadDecl: fd,
			}
			l.knownFuncs[fd.Name.Name] = entry
			l.funcByDecl[fd] = entry
			return
		}
		if fd.IsExternal {
			// A short-form `is external` package function binds the
			// runtime function `brava_rt_<name>` (R-16-CIF-3): when the
			// runtime defines it, the function forwards to it (finding
			// #707, #720: Environment's and File's OsName primitives). It is
			// checked before the class synthesis, which would read an
			// external `f(x: T) return C` as C's constructor (#720).
			rtSym := "@brava_rt_" + fd.Name.Name
			if _, ok := runtimeExterns[rtSym]; ok {
				l.b.Mod.RemoveExtern(name)
				l.b.NewFunctionSig(sig, name)
				l.b.StartBlock("entry")
				retTy := ir.LLVMType(returnType(l.cr, fd))
				var args []string
				var vals []value
				for i, p := range fd.Params {
					pt := check.BadType
					if sym := l.cr.Symbols[fd]; sym != nil && sym.Type != nil && i < len(sym.Type.Params) {
						pt = sym.Type.Params[i]
					}
					args = append(args, ir.LLVMType(pt)+" "+paramReg(p.Name.Name))
					vals = append(vals, value{reg: paramReg(p.Name.Name), ty: ir.LLVMType(pt)})
				}
				if r, ok := l.inlineAccessorCall(rtSym, vals); ok {
					// the runtime function only reads (or writes) a layout
					// the compiler builds: the forwarder is that read,
					// inline (rt_accessors.go)
					if retTy == "void" {
						l.b.Emit("ret void")
					} else {
						l.b.Emit("ret %s %s", retTy, r)
					}
				} else if l.ensureExtern(rtSym); retTy == "void" {
					l.b.Emit("call void %s(%s)", rtSym, strings.Join(args, ", "))
					l.b.Emit("ret void")
				} else if rtRet := ir.MustSignature(runtimeExterns[rtSym]).Ret; rtRet != retTy {
					// The runtime returns a sentinel where the Brava result is
					// an inline option (read_char: -1 at end of input is NONE,
					// lowerReadChar's convention); the forwarder converts it,
					// so the call keeps the runtime's own type (the link's
					// agreement check, docs/spec/design/llvm_facts_design.md 6.5). Any other
					// difference is a lowerer defect.
					if rtRet != "i64" || !strings.HasPrefix(retTy, "{i1, ") {
						panic(fmt.Sprintf("lower: %s forwards %s, which returns %s, as %s", name, rtSym, rtRet, retTy))
					}
					raw := l.b.FreshReg()
					l.b.Emit("%s = call i64 %s(%s)", raw, rtSym, strings.Join(args, ", "))
					l.b.Emit("ret %s %s", retTy, l.sentinelOption(raw, retTy))
				} else {
					r := l.b.FreshReg()
					l.b.Emit("%s = call %s %s(%s)", r, retTy, rtSym, strings.Join(args, ", "))
					l.b.Emit("ret %s %s", retTy, r)
				}
				entry := funcEntry{
					mangled: name, retType: retTy,
					overloadDecl: fd,
				}
				l.knownFuncs[fd.Name.Name] = entry
				l.funcByDecl[fd] = entry
				return
			}
		}
		// Try to synthesize a class constructor or field accessor.
		if l.synthesizeClassFunction(fd, sig, name) {
			entry := funcEntry{
				mangled: name, retType: ir.LLVMType(returnType(l.cr, fd)),
				overloadDecl: fd,
			}
			l.knownFuncs[fd.Name.Name] = entry
			l.funcByDecl[fd] = entry
			return
		}
		// A body-less stub whose name the universe binds (`append`,
		// `count`, … declared in package Collections as a typing
		// surface, R-17-COLL-3) has no symbol: every call to that name
		// keeps the universe collection dispatch (#759).
		if universeStub(fd) {
			return
		}
		// Body-less non-external: emit a stub define so the linker
		// can resolve the symbol. The stub panics at runtime.
		l.b.Mod.RemoveExtern(name)
		l.b.NewFunctionSig(sig, name)
		l.b.StartBlock("entry")
		msg := "function '" + fd.Name.Name + "' has no body"
		r := l.staticString(msg).reg
		l.emitRaise("void @brava_rt_panic(ptr %s, i64 0)", r)
		l.b.Emit("unreachable")
		// Register in knownFuncs for call-site resolution.
		entry := funcEntry{
			mangled: name, retType: ir.LLVMType(returnType(l.cr, fd)),
			overloadDecl: fd,
		}
		l.knownFuncs[fd.Name.Name] = entry
		l.funcByDecl[fd] = entry
		return
	}

	// If this function was previously added as a declare (forward reference
	// or interface stub), remove the declare before emitting the define.
	l.removeDeclare(name)

	// an open generic call that is an argument of another generic call
	// takes its destination from the outer call's instance (finding #977)
	savedArgDests := l.argDests
	l.argDests = nil
	defer func() { l.argDests = savedArgDests }()
	l.noteGenericArgDests(fd)

	// Every function goes through the OIR (docs/implement/rc_migration_plan.md P11: the
	// old statement lowering is deleted): its OIR is built, completed,
	// validated and emitted by the new emitter (oir_auto.go), a generic
	// instance, a result-slot variant and a used package's constant
	// getter included. A nested function is emitted with its enclosing
	// one (oirEmitNested). A refusal is a compile error.
	if l.lowerOIRAuto(fd, name, sig) {
		return
	}
	st := l.oirAuto
	msg := st.p6Pending
	st.p6Pending = ""
	if msg == "" {
		msg = "oir: " + st.name + "." + fd.Name.Name + " is outside the OIR"
	}
	st.fail(msg)
}

// checkableEnsures returns fd's `ensure` clauses that are checked at run
// time: `ensure none` carries no condition, and a clause reading `p'old`
// is skipped (the pre-state snapshot is not implemented; its proof is
// #427's).
func checkableEnsures(fd *parse.FunctionDecl) []parse.Expr {
	if functionYields(fd) {
		return nil // yield functions take `ensure none` only
	}
	var out []parse.Expr
	for _, e := range fd.Ensures {
		if _, isNone := e.(*parse.NoneLit); isNone {
			continue
		}
		usesOld := false
		parse.Walk(e, func(n parse.Node) {
			if a, ok := n.(*parse.AttrExpr); ok && a.Attr.Name == "old" {
				usesOld = true
			}
		})
		if !usesOld {
			out = append(out, e)
		}
	}
	return out
}

// emitEnsureChecks checks the current function's postconditions with
// `f'result` bound to result (nil for a function without a result). A
// violation panics AssertError naming the ensure (R-11-ENSURE: kind
// Postcondition), not the precondition.
func (l *lowerer) emitEnsureChecks(result *value) {
	if len(l.curEnsures) == 0 {
		return
	}
	saved := l.curResult
	l.curResult = result
	for _, ens := range l.curEnsures {
		cond := asI1(l.b, l.lowerExprV(ens))
		okL := l.b.FreshLabel("ensure_ok")
		failL := l.b.FreshLabel("ensure_fail")
		if l.ensureFatal {
			l.checkBranch(facts.CheckExternalEnsure, cond, true, okL, failL,
				fatalWith("ForeignFault: ensure of external "+l.curFnName+" violated"))
		} else {
			l.checkBranch(facts.CheckEnsure, cond, true, okL, failL,
				panicWith("AssertError: ensure postcondition violated in "+l.curFnName))
		}
		l.b.StartBlock(okL)
	}
	l.curResult = saved
}

// synthesizeClassFunction attempts to generate IR for a body-less
// class function. It handles two patterns:
//
//   - Constructor: function name matches a class name (case-insensitive
//     first char), parameters match the class fields, returns the class
//     type → emit alloc + store per field.
//
//   - Field accessor: single parameter of the class type, function name
//     matches a field name → emit GEP + load.
//
// Returns true if a body was synthesized, false otherwise.
func (l *lowerer) synthesizeClassFunction(fd *parse.FunctionDecl, sig ir.Signature, name string) bool {
	// Find the enclosing class by checking if any groupLayout's fields match.
	// A constructor's return type is the class; an accessor's first param is.
	retTi := returnType(l.cr, fd)

	// --- Constructor: returns the class type, params match fields ---
	if retTi != nil && retTi.Kind == check.TkClass {
		gl, ok := l.groupLayouts[check.DisplayName(l.cr, retTi)]
		if ok && gl.generic {
			gl, ok = l.layoutForTypeInfo(retTi) // an instance's own cell (inst_layout.go)
		}
		if ok && len(fd.Params) == len(gl.fieldNames) {
			l.b.Mod.RemoveExtern(name)
			l.b.NewFunctionSig(sig, name)
			l.b.StartBlock("entry")
			obj := l.allocObject(gl)
			for i, fn := range gl.fieldNames {
				_ = fn
				paramReg := paramReg(fd.Params[i].Name.Name)
				fp := l.fieldGEP(gl, obj, i)
				arg := coerce(l.b, value{reg: paramReg, ty: gl.fieldTypes[i]}, gl.fieldTypes[i])
				l.storeField(gl, fp, i, arg)
			}
			l.b.Emit("ret ptr %s", obj)
			return true
		}
	}

	// --- Field accessor: single param of class type, name matches a field ---
	if len(fd.Params) == 1 && retTi != nil {
		// Resolve the parameter's type.
		var paramTi *check.TypeInfo
		if sym := l.cr.Symbols[fd]; sym != nil && sym.Type != nil && len(sym.Type.Params) > 0 {
			paramTi = sym.Type.Params[0]
		}
		if paramTi != nil && paramTi.Kind == check.TkClass {
			gl, ok := l.groupLayouts[check.DisplayName(l.cr, paramTi)]
			if ok && gl.generic {
				gl, ok = l.layoutForTypeInfo(paramTi) // an instance's own cell (inst_layout.go)
			}
			if ok {
				if idx, found := gl.fieldIndex(fd.Name.Name); found {
					l.b.Mod.RemoveExtern(name)
					l.b.NewFunctionSig(sig, name)
					l.b.StartBlock("entry")
					paramReg := paramReg(fd.Params[0].Name.Name)
					fp := l.fieldGEP(gl, paramReg, idx)
					fieldTy := gl.fieldTypes[idx]
					r := l.loadField(gl, fp, idx, nil)
					l.b.Emit("ret %s %s", fieldTy, r)
					return true
				}
			}
		}
	}

	return false
}

// functionSig builds the LLVM signature of a Brava function as structured
// values (docs/spec/design/llvm_facts_design.md 5.1): a parameter's attributes are its own.
func (l *lowerer) functionSig(fd *parse.FunctionDecl, llvmName string) ir.Signature {
	cr := l.cr
	retType := returnType(cr, fd)
	// the promises of a Brava function's own signature (3.1, 3.2): never
	// on a foreign binding's or a C export's, whose callers are foreign
	brava := externSymName(fd) == "" && fd.ExportSym == "" && !fd.IsExternal
	var params []ir.Param
	for i, p := range fd.Params {
		pt := check.BadType
		if sym := cr.Symbols[fd]; sym != nil && sym.Type != nil && i < len(sym.Type.Params) {
			pt = sym.Type.Params[i]
		} else if p.Typ != nil {
			// Fallback: resolve on demand against a nil scope —
			// the type checker already filled in most cases, so
			// this path is rare.
			pt = check.BadType
		}
		reg := paramReg(p.Name.Name)
		// A `mutable` parameter is the §0.3.1 in/out loan: it is passed
		// as a pointer to the caller's variable slot, so reads load and
		// writes (including a rebind) store straight through to the
		// caller (finding #241 item B). The LLVM parameter type is
		// therefore `ptr`, not the value type.
		//
		// The loan's cell is reached through this pointer alone while the
		// call lasts: the caller's binding is suspended (R-00-MUTABLE-5),
		// one binding is never lent twice to one call (R-00-MUTABLE-11),
		// and no nested function captures it (R-00-MUTABLE-4). So the
		// pointer is `noalias` (R12): LLVM may keep the cell's value in a
		// register across the callee's other memory accesses. The promise
		// requires those rules checked for the unit (the checker records
		// it: MutableLoanRulesChecked; never for the runtime's units,
		// finding #2094) and a Brava definition: a body-less declaration
		// and a C-facing definition have unchecked callers, so their
		// `mutable` parameters are a plain `ptr` (fact C1).
		prm := ir.Param{Type: ir.LLVMType(pt), Name: reg}
		if p.Mutable {
			prm.Type = "ptr"
			size, align := scalarLayout(ir.LLVMType(pt))
			prm.Promises = facts.MutableLoan(!cr.RuntimeUnit && cr.MutableLoanRulesChecked && fd.Body != nil && fd.ExportSym == "", i, pt, size, align)
		} else if brava && prm.Type != "" && prm.Type != "void" {
			// a Box is non-null and 8-aligned (L1) outside the runtime,
			// whose raw words may be null
			prm.Promises = facts.Param(i, pt, !cr.RuntimeUnit && prm.Type == "ptr" && l.repOf(pt) == facts.Box)
		}
		params = append(params, prm)
	}
	sig := ir.Signature{Ret: ir.LLVMType(retType), Name: llvmName, Params: params}
	if brava && sig.Ret != "void" && sig.Ret != "" {
		sig.RetPromises = facts.Result(retType)
		if !cr.RuntimeUnit && sig.Ret == "ptr" && l.repOf(retType) == facts.Box {
			if l.boxResults == nil {
				l.boxResults = map[string]bool{}
			}
			l.boxResults[llvmName] = true
		}
	}
	return sig
}

// boxResultPromises gives the Box result of each function that raises no
// panic (C4, after the status pass) `nonnull align 8` (3.2, L1): a raising
// one's panic exit returns zeroinitializer (L5), a null pointer.
func (l *lowerer) boxResultPromises() {
	for _, fn := range l.b.Mod.Funcs {
		if fn.Sig.Ret != "ptr" || !l.boxResults[strings.TrimSuffix(fn.Sig.Name, SuffixNR)] {
			continue
		}
		if len(fn.Sig.Params) > 0 && fn.Sig.Params[0].Name == "%p6.st" {
			continue // the status ABI: it may raise
		}
		fn.Sig.RetPromises = append(fn.Sig.RetPromises, facts.BoxResult()...)
	}
}

// returnType derives the single LLVM return type for a Brava function.
// If the function has no return clause it is Unit (void); if it has
// exactly one return, the declared type is used; several results are
// one aggregate (resultsType; the caller destructures by extractvalue).
func returnType(cr *check.CheckResult, fd *parse.FunctionDecl) *check.TypeInfo {
	// Yield functions always return a sequence (ptr).
	if functionYields(fd) {
		return &check.TypeInfo{Kind: check.TkSequence}
	}
	if sym := cr.Symbols[fd]; sym != nil && sym.Type != nil {
		switch len(sym.Type.Returns) {
		case 0:
			// Fall through to Unit.
		case 1:
			return sym.Type.Returns[0]
		default:
			return resultsType(sym.Type.Returns)
		}
	}
	return &check.TypeInfo{Kind: check.TkUnit}
}

// resultsType is the return type of a function of several results: one
// aggregate of the results, each in its own representation, returned in
// registers or the caller's frame as the target's ABI places it (finding
// #1092; it was a heap pack of word cells, one allocation per call, which
// also cut a 128-bit result to its low word). Each counted result is
// owned by the caller (D-RC-12), as a single result is.
func resultsType(rets []*check.TypeInfo) *check.TypeInfo {
	return &check.TypeInfo{Kind: check.TkResults, Params: rets}
}

// functionYields reports whether a function is a yield function —
// either because its signature uses `yield T` (parser sets fd.Yields)
// or because its body syntactically contains a `yield` / `yield from`
// statement. The signature flag covers external yield-fn decls whose
// body is nil; the body walk catches bodied yield-fns that the parser
// flagged AND any historical paths that flagged via body alone.
// Used by the lowering pass to decide whether to seed a per-function
// yield sequence and to treat the call-site return as TkSequence.
// Finding #120 added the fd.Yields branch.
func functionYields(fd *parse.FunctionDecl) bool {
	if fd.Yields {
		return true
	}
	return blockYields(fd.Body)
}

func blockYields(b *parse.Block) bool {
	if b == nil {
		return false
	}
	for _, s := range b.Stmts {
		if stmtYields(s) {
			return true
		}
	}
	return false
}

func stmtYields(s parse.Stmt) bool {
	switch st := s.(type) {
	case *parse.YieldStmt, *parse.YieldFromStmt:
		return true
	case *parse.IfStmt:
		if blockYields(st.Then) || blockYields(st.Else) {
			return true
		}
		for _, e := range st.Elsifs {
			if blockYields(e.Body) {
				return true
			}
		}
	case *parse.CaseStmt:
		for _, w := range st.Whens {
			if blockYields(w.Body) {
				return true
			}
		}
	case *parse.LoopStmt:
		return blockYields(st.Body)
	case *parse.WhileStmt:
		return blockYields(st.Body)
	case *parse.ForStmt:
		return blockYields(st.Body)
	case *parse.TryStmt:
		return blockYields(st.Body) || blockYields(st.Handler)
	case *parse.WithStmt:
		if st.Fail != nil && blockYields(st.Fail.Body) {
			return true
		}
		if st.Handler != nil {
			return blockYields(st.Body) || blockYields(st.Handler)
		}
		return blockYields(st.Body)
	case *parse.SpawnStmt:
		return blockYields(st.Body)
	}
	return false
}

// externSymName extracts the external symbol name from a function's
// `is external "lib" "sym"` clause, stashed in fd.Locals by the
// parser as StringLiteralDecl entries. The symbol is the second
// string; if only one is present we treat it as the sym name. Empty
// return means the function is not an external stub.
func externSymName(fd *parse.FunctionDecl) string {
	if fd.Body != nil || len(fd.Locals) == 0 {
		return ""
	}
	var strs []string
	for _, l := range fd.Locals {
		if sl, ok := l.(*parse.StringLiteralDecl); ok {
			text := sl.Text
			if len(text) >= 2 && text[0] == '"' && text[len(text)-1] == '"' {
				text = text[1 : len(text)-1]
			}
			strs = append(strs, text)
		}
	}
	switch len(strs) {
	case 0:
		return ""
	case 1:
		return strs[0]
	default:
		return strs[1]
	}
}

// blockEndsWithTerminator reports whether the builder's current block
// already emits an `ret`, `br`, or similar terminator as its last line.
func blockEndsWithTerminator(b *ir.Builder) bool {
	if b.Block == nil || len(b.Block.Lines) == 0 {
		return false
	}
	last := strings.TrimSpace(b.Block.Lines[len(b.Block.Lines)-1])
	for _, kw := range []string{"ret ", "br ", "unreachable", "switch "} {
		if strings.HasPrefix(last, kw) {
			return true
		}
	}
	return false
}

// lowerGateway emits a `declare` for every external function inside
// a gateway block. The functions are registered in knownFuncs so
// call sites can resolve them by name.
func (l *lowerer) lowerGateway(gw *parse.GatewayDecl) {
	for _, fn := range gw.Funcs {
		if gatewayIntrinsicDecl(gw, fn.Name.Name) != nil {
			continue // lowered inline at each call (§16.9, finding #709)
		}
		l.emitGatewayExtern(fn)
	}
	// Callback bridges (§16.4) and C-export symbols (§16.8), finding #438.
	defer func() {
		for _, m := range gw.Decls {
			switch d := m.(type) {
			case *parse.CallbackDecl:
				l.emitCallbackBridge(d)
			case *parse.FunctionDecl:
				if d.ExportSym != "" && d.Body != nil {
					l.emitExportThunk(d)
				}
			}
		}
	}()
	// Provider gateway (`gateway X provides P`, finding #210): emit each
	// bodied function as a real Brava function mangled under the consumer
	// name P, so its definition supplies the symbol P's `is separate` slot
	// declared and the linker binds it — exactly like a package provider
	// (lower.go walkPackage mangleName), but with the bodies carried in
	// GatewayDecl.Decls. The body may call `is external` (the §16.3.2
	// platform externals the gateway wraps).
	if len(gw.Provides) > 0 {
		consumer := gw.Provides[len(gw.Provides)-1].Name
		savedPkg := l.pkg
		l.pkg = consumer
		for _, m := range gw.Decls {
			if fd, ok := m.(*parse.FunctionDecl); ok && fd.Body != nil {
				l.lowerFunction(fd, consumer)
			}
		}
		l.pkg = savedPkg
	} else if len(gw.Name) > 0 {
		// Ordinary gateway (§16.2): lower its bodied functions under the
		// gateway name (finding #497; they were never emitted).
		name := gw.Name[len(gw.Name)-1].Name
		savedPkg := l.pkg
		l.pkg = name
		for _, m := range gw.Decls {
			if fd, ok := m.(*parse.FunctionDecl); ok && fd.Body != nil {
				l.lowerFunction(fd, name)
			}
		}
		l.pkg = savedPkg
	}
}

// markImport records a foreign binding `is external "lib" "sym"` in the
// module as a `; brava-import lib sym` line, from which the driver builds
// the import library the link needs (finding #438).
// noteForeign records sym (with its `@`) as a foreign function the unit
// binds: the platform's calling convention, no raise status (D-RC-16:
// foreign code raises no Brava panic; oir_p6_status.go p6ExternKind).
func (l *lowerer) noteForeign(sym string) {
	if l.p6Foreign == nil {
		l.p6Foreign = map[string]bool{}
	}
	l.p6Foreign[sym] = true
}

func (l *lowerer) markImport(lib, sym string) {
	if lib == "" || sym == "" || strings.ContainsAny(lib+sym, " \t\r\n") {
		return
	}
	key := "import:" + lib + ":" + sym
	if l.declaredExterns[key] {
		return
	}
	l.declaredExterns[key] = true
	l.b.Mod.AddGlobal("; brava-import " + lib + " " + sym)
}

// extSym is the symbol a gateway's `is external` binding links: the
// named C symbol of the full form, or for the short form (no library,
// no symbol) the Brava runtime's `brava_rt_<name>` (R-16-CIF-3: the
// short form binds to the runtime library under its mangled runtime
// name; finding #685). A name already spelled `brava_rt_...` is the
// runtime symbol itself.
func extSym(fn *parse.ExternalFunction) string {
	if fn.Sym != "" || fn.Lib != "" {
		return fn.Sym
	}
	if strings.HasPrefix(fn.Name.Name, "brava_rt_") {
		return fn.Name.Name
	}
	return "brava_rt_" + fn.Name.Name
}

// gatewayCallee is the symbol Brava call sites use for an external
// gateway function: the C symbol itself, or — when a parameter or the
// result is a Hardware integer narrower than 64 bits — an internal shim
// that adapts Brava's i64 computation width to the C width (finding
// #421). Preregistration and emission must agree, so both call this.
func (l *lowerer) gatewayCallee(fn *parse.ExternalFunction) string {
	cr := l.gatewayCR(fn)
	if gatewayEnsured(fn) {
		return "@brava_ens_" + fn.Name.Name
	}
	if rt, differs := l.runtimeBinding(fn); differs {
		return "@brava_ext_" + extSym(fn)
	} else if rt.Name != "" {
		// a runtime function at its own (Brava) types: called directly,
		// never through the C-width shim (the runtime is Brava code)
		return "@" + extSym(fn)
	}
	if gatewayNeedsShim(cr, fn) {
		return "@brava_ext_" + extSym(fn)
	}
	return "@" + extSym(fn)
}

// runtimeBinding reports whether fn binds a function of the runtime (a
// short form, or a `brava_rt_` symbol named in full) and returns the
// runtime's own signature (its runtime.facts record, or runtimeExterns
// where the unit is lowered without one); differs reports that the binding's Brava types are not the
// runtime's: a Hardware.Pointer word where the runtime takes `ptr`, an
// inline option where it returns a sentinel. Such a binding is called
// through the adapter emitRuntimeAdapter defines, so the runtime function
// is declared and called with its own types only (the link's agreement
// check, docs/spec/design/llvm_facts_design.md 6.5).
func (l *lowerer) runtimeBinding(fn *parse.ExternalFunction) (rt ir.Signature, differs bool) {
	cr := l.cr
	if fn.Bodied || (fn.Lib != "" && !strings.HasPrefix(fn.Sym, "brava_rt_")) {
		return ir.Signature{}, false
	}
	var text string
	if r, ok := l.rtFacts.Lookup("@" + extSym(fn)); ok {
		text = r.Sig
	} else if t, ok := runtimeExterns["@"+extSym(fn)]; ok {
		text = t
	} else {
		return ir.Signature{}, false
	}
	rt = ir.MustSignature(text)
	if ir.LLVMType(gatewayReturnType(cr, fn)) != rt.Ret || len(fn.Params) != len(rt.Params) {
		return rt, true
	}
	for i, p := range fn.Params {
		if ir.LLVMType(gatewayParamType(cr, fn, p)) != rt.Params[i].Type {
			return rt, true
		}
	}
	return rt, false
}

// emitRuntimeAdapter defines `@brava_ext_<sym>`, the binding's function at
// its Brava types, which converts each argument to the runtime's type and
// the result back, and calls the runtime function declared with its own
// signature. It is an ordinary body (the status pass gives it the status
// ABI the runtime function has). A difference it cannot convert, or a
// parameter count that differs, is a defect of the binding, refused at
// compile time.
func (l *lowerer) emitRuntimeAdapter(fn *parse.ExternalFunction, rt ir.Signature) {
	sym := extSym(fn)
	if len(fn.Params) != len(rt.Params) {
		panic(fmt.Sprintf("lower: the binding %s takes %d parameters, the runtime's %s takes %d",
			fn.Name.Name, len(fn.Params), sym, len(rt.Params)))
	}
	l.declareRuntimeSig(rt)
	bRet := ir.LLVMType(gatewayReturnType(l.cr, fn))
	var bParams, args []string
	savedFn, savedBlock := l.b.Fn, l.b.Block
	defer func() { l.b.Fn, l.b.Block = savedFn, savedBlock }()
	for i, p := range fn.Params {
		bw := ir.LLVMType(gatewayParamType(l.cr, fn, p))
		bParams = append(bParams, fmt.Sprintf("%s %%a%d", bw, i))
	}
	l.b.NewFunctionSig(ir.MustSignature(fmt.Sprintf("internal %s @brava_ext_%s(%s)", bRet, sym, strings.Join(bParams, ", "))), "@brava_ext_"+sym)
	l.b.StartBlock("entry")
	for i, p := range fn.Params {
		bw := ir.LLVMType(gatewayParamType(l.cr, fn, p))
		args = append(args, rt.Params[i].Type+" "+l.convertRuntimeWord(fmt.Sprintf("%%a%d", i), bw, rt.Params[i].Type, fn))
	}
	call := fmt.Sprintf("call %s @%s(%s)", rt.Ret, sym, strings.Join(args, ", "))
	vals := make([]value, len(args))
	for i, a := range args {
		k := strings.LastIndexByte(a, ' ')
		vals[i] = value{reg: a[k+1:], ty: a[:k]}
	}
	if r, ok := l.inlineAccessorCall("@"+sym, vals); ok {
		// a binding to a runtime accessor (net_bytes_data): the read
		// inline (rt_accessors.go)
		if rt.Ret == "void" {
			l.b.Emit("ret void")
		} else {
			l.b.Emit("ret %s %s", bRet, l.convertRuntimeWord(r, rt.Ret, bRet, fn))
		}
		return
	}
	switch {
	case rt.Ret == "void":
		l.b.Emit("%s", call)
		l.b.Emit("ret void")
	case strings.HasPrefix(bRet, "{i1, ") && rt.Ret == "i64":
		raw := l.b.FreshReg()
		l.b.Emit("%s = %s", raw, call)
		l.b.Emit("ret %s %s", bRet, l.sentinelOption(raw, bRet))
	default:
		raw := l.b.FreshReg()
		l.b.Emit("%s = %s", raw, call)
		l.b.Emit("ret %s %s", bRet, l.convertRuntimeWord(raw, rt.Ret, bRet, fn))
	}
}

// declareRuntimeSig declares the runtime function rt names with its own
// signature: the lowerer's runtime table's, or for a function the lowerer
// itself never calls, the runtime's facts record's.
func (l *lowerer) declareRuntimeSig(rt ir.Signature) {
	if l.declaredExterns["rtsig:"+rt.Name] {
		return
	}
	l.declaredExterns["rtsig:"+rt.Name] = true
	l.declaredExterns[rt.Name] = true
	text, ok := runtimeExterns[rt.Name]
	if !ok {
		text = rt.String()
	}
	// (ensureExtern declares nothing for a name a knownFuncs entry holds,
	// which the binding's own entry is; any declaration made before at
	// other types gives way)
	l.b.Mod.RemoveExtern(rt.Name)
	l.addExtern(text)
}

// convertRuntimeWord converts reg from one word type to another across a
// runtime binding: an address held as a Hardware.Pointer word and the
// runtime's `ptr`.
func (l *lowerer) convertRuntimeWord(reg, from, to string, fn *parse.ExternalFunction) string {
	op := ""
	switch {
	case from == to:
		return reg
	case from == "i64" && to == "ptr":
		op = "inttoptr"
	case from == "ptr" && to == "i64":
		op = "ptrtoint"
	default:
		panic(fmt.Sprintf("lower: the binding %s passes %s where the runtime's %s has %s", fn.Name.Name, from, extSym(fn), to))
	}
	r := l.b.FreshReg()
	l.b.Emit("%s = %s %s %s to %s", r, op, from, reg, to)
	return r
}

// sentinelOption makes the inline option ty ({i1, T}) of a runtime result
// raw that is negative for NONE (read_char: -1 at end of input).
func (l *lowerer) sentinelOption(raw, ty string) string {
	payloadTy := ty[len("{i1, ") : len(ty)-1]
	present := l.b.FreshReg()
	l.b.Emit("%s = icmp sge i64 %s, 0", present, raw)
	payload := coerce(l.b, value{reg: raw, ty: "i64"}, payloadTy)
	b0 := l.b.FreshReg()
	l.b.Emit("%s = insertvalue %s zeroinitializer, i1 %s, 0", b0, ty, present)
	b1 := l.b.FreshReg()
	l.b.Emit("%s = insertvalue %s %s, %s %s, 1", b1, ty, b0, payloadTy, payload)
	return b1
}

// gatewayCWidth is the LLVM type of a value at the C boundary: the
// exact width of a Hardware integer, `float` for Hardware.Float32
// (C `float`, §16.11 table; finding #598), else the Brava LLVM type.
func gatewayCWidth(ti *check.TypeInfo) string {
	if ti != nil && ti.HwBits > 0 && ti.HwBits < 64 {
		return fmt.Sprintf("i%d", ti.HwBits)
	}
	if ti != nil && ti.Kind == check.TkReal && ti.HardwareName == "Float32" {
		return "float"
	}
	return ir.LLVMType(ti)
}

// foreignCWidth is gatewayCWidth for a parameter or the result of the
// binding fn. A Boolean of a binding to foreign code (a library named),
// which only a runtime unit may declare (R-16-EXT-3, finding #2097: user
// and Core bindings are rejected), is the C `BOOL`, a 32-bit integer whose
// every nonzero value is true: `i32`, `zext` from i1 going out
// (gatewayNarrowOp) and `icmp ne 0` coming back (gatewayWiden), so no value
// but 0 or 1 reaches an i1. A short-form runtime binding keeps i1, the
// runtime's own Boolean.
func foreignCWidth(fn *parse.ExternalFunction, ti *check.TypeInfo) string {
	if fn != nil && fn.Lib != "" && ti != nil && ti.Kind == check.TkBoolean {
		return "i32"
	}
	return gatewayCWidth(ti)
}

// gatewayNarrowOp is the instruction taking a Brava-width value (LLVM
// type bw) to its C width cw: fptrunc for a float, trunc for an integer,
// zext for a Boolean (i1 to the C BOOL's i32).
func gatewayNarrowOp(cw, bw string) string {
	switch {
	case cw == "float":
		return "fptrunc"
	case bw == "i1":
		return "zext"
	}
	return "trunc"
}

// gatewayWiden is the instruction defining out, the C-width value in (of
// LLVM type cw) at its Brava width bw: a Boolean is the C BOOL's truth,
// `icmp ne cw in, 0`; any other type is gatewayWidenOp's cast.
func gatewayWiden(out, cw, in, bw string, ti *check.TypeInfo) string {
	if bw == "i1" {
		return fmt.Sprintf("%s = icmp ne %s %s, 0", out, cw, in)
	}
	return fmt.Sprintf("%s = %s %s %s to %s", out, gatewayWidenOp(cw, ti), cw, in, bw)
}

// gatewayWidenOp is the instruction taking a C-width value of type ti
// back to its Brava width: fpext for a float, else sext / zext by the
// Hardware integer's signedness.
func gatewayWidenOp(cw string, ti *check.TypeInfo) string {
	switch {
	case cw == "float":
		return "fpext"
	case ti != nil && ti.HwSigned:
		return "sext"
	}
	return "zext"
}

func gatewayNeedsShim(cr *check.CheckResult, fn *parse.ExternalFunction) bool {
	if foreignCWidth(fn, gatewayReturnType(cr, fn)) != ir.LLVMType(gatewayReturnType(cr, fn)) {
		return true
	}
	for _, p := range fn.Params {
		pt := gatewayParamType(cr, fn, p)
		if foreignCWidth(fn, pt) != ir.LLVMType(pt) {
			return true
		}
	}
	return false
}

// emitGatewayExtern declares an external gateway function at its C
// signature and, when widths differ, defines the adapting shim:
// parameters truncate i64 → iN, the result sign- or zero-extends by the
// Hardware type's signedness.
func (l *lowerer) emitGatewayExtern(fn *parse.ExternalFunction) {
	if fn.Bodied {
		// a function with a Brava body binds no symbol: declaring it as
		// the short form's `brava_rt_<name>` left a declaration that
		// disagrees with the runtime function of that name (the link's
		// agreement check, docs/spec/design/llvm_facts_design.md 6.5)
		return
	}
	if rt, differs := l.runtimeBinding(fn); differs {
		if !l.declaredExterns["adapter:"+extSym(fn)] {
			l.declaredExterns["adapter:"+extSym(fn)] = true
			l.emitRuntimeAdapter(fn, rt)
		}
		l.noteForeign("@" + extSym(fn))
		return
	} else if rt.Name != "" {
		// the binding's Brava types are the runtime function's: declared
		// with the runtime's own signature, never at C widths
		l.declareRuntimeSig(rt)
		l.noteForeign("@" + extSym(fn))
		return
	}
	retTI := gatewayReturnType(l.cr, fn)
	var cParams, bParams, args, conv []string
	for i, p := range fn.Params {
		pt := gatewayParamType(l.cr, fn, p)
		cw, bw := foreignCWidth(fn, pt), ir.LLVMType(pt)
		cParams = append(cParams, cw)
		bParams = append(bParams, fmt.Sprintf("%s %%a%d", bw, i))
		if cw != bw {
			conv = append(conv, fmt.Sprintf("  %%c%d = %s %s %%a%d to %s", i, gatewayNarrowOp(cw, bw), bw, i, cw))
			args = append(args, fmt.Sprintf("%s %%c%d", cw, i))
		} else {
			args = append(args, fmt.Sprintf("%s %%a%d", cw, i))
		}
	}
	cRet, bRet := foreignCWidth(fn, retTI), ir.LLVMType(retTI)
	sym := extSym(fn)
	// One declare per symbol: another binding of it, or the runtime
	// table (a short form named for a runtime function), may have
	// declared it already.
	if !l.declaredExterns["@"+sym] {
		l.declaredExterns["@"+sym] = true
		text := fmt.Sprintf("%s @%s(%s)", cRet, sym, strings.Join(cParams, ", "))
		if strings.HasPrefix(sym, "brava_rt_") {
			// a gateway's binding of a runtime function at its C widths (a
			// Hardware.Pointer is a word), which need not be the runtime's
			// own types: declared without the record, whose facts are
			// optional (the status pass still gives it the status ABI)
			l.b.Mod.AddExternSig(declSig(nil, text))
		} else {
			l.addExtern(text)
		}
	}
	l.noteForeign("@" + sym)
	l.markImport(fn.Lib, sym)
	if gatewayEnsured(fn) {
		l.emitEnsuredGatewayExtern(fn, cParams, bParams, args, conv, cRet, bRet)
		return
	}
	if !gatewayNeedsShim(l.cr, fn) {
		return
	}
	// One shim per C symbol: several bindings of one symbol (FlsAlloc
	// taking two callback types) call the same C function.
	key := "shim:" + sym
	if l.declaredExterns[key] {
		return
	}
	l.declaredExterns[key] = true
	var body strings.Builder
	fmt.Fprintf(&body, "define internal %s @brava_ext_%s(%s) {\nentry:\n", bRet, sym, strings.Join(bParams, ", "))
	for _, c := range conv {
		body.WriteString(c + "\n")
	}
	call := fmt.Sprintf("call %s @%s(%s)", cRet, sym, strings.Join(args, ", "))
	switch {
	case cRet == "void":
		fmt.Fprintf(&body, "  %s\n  ret void\n}", call)
	case cRet != bRet:
		fmt.Fprintf(&body, "  %%r = %s\n  %s\n  ret %s %%w\n}", call, gatewayWiden("%w", cRet, "%r", bRet, retTI), bRet)
	default:
		fmt.Fprintf(&body, "  %%r = %s\n  ret %s %%r\n}", call, bRet)
	}
	l.b.Mod.AddGlobal(body.String())
}

// gatewayReturnType derives the return type for an external gateway
// function. If the checker has resolved it, use that; otherwise
// inspect the Returns list via the AST.
func gatewayReturnType(cr *check.CheckResult, fn *parse.ExternalFunction) *check.TypeInfo {
	if sym := cr.Symbols[fn]; sym != nil && sym.Type != nil && len(sym.Type.Returns) > 0 {
		return sym.Type.Returns[0]
	}
	if len(fn.Returns) == 0 {
		return &check.TypeInfo{Kind: check.TkUnit}
	}
	return typeExprToTypeInfo(fn.Returns[0])
}

// gatewayParamType derives the LLVM type for a single parameter of
// an external gateway function.
func gatewayParamType(cr *check.CheckResult, fn *parse.ExternalFunction, p parse.Parameter) *check.TypeInfo {
	if sym := cr.Symbols[fn]; sym != nil && sym.Type != nil {
		for i, fp := range fn.Params {
			if fp.Name.Name == p.Name.Name && i < len(sym.Type.Params) {
				return sym.Type.Params[i]
			}
		}
	}
	if p.Typ != nil {
		return typeExprToTypeInfo(p.Typ)
	}
	return check.BadType
}

// typeExprToTypeInfo does a best-effort mapping from an AST TypeExpr
// to a check.TypeInfo for gateway parameter/return types. This is
// used when the checker hasn't resolved the type. The mapping is
// delegated to the universe's own type table so there is a single
// source of truth for built-in type names.
func typeExprToTypeInfo(te parse.TypeExpr) *check.TypeInfo {
	switch t := te.(type) {
	case *parse.NamedType:
		if len(t.Name) == 1 {
			if ti, ok := check.BuiltinTypes()[t.Name[0].Name]; ok {
				return ti
			}
		}
	case *parse.RefType:
		return &check.TypeInfo{Kind: check.TkRef}
	}
	return check.BadType
}

// paramReg is the LLVM register of the source parameter name. A Brava
// identifier cannot spell `.`, so the `a.` prefix keeps every parameter
// apart from the labels (`entry`, `bb3`) and the lowerer's own registers
// of the same function, which share one LLVM namespace (finding #1762).
func paramReg(name string) string { return "%a." + name }

// scalarLayout is the store size and ABI alignment of a first-class LLVM
// type on Brava's x86-64 targets (an option pair `{i1, T}` among them);
// 0, 0 for one it does not size.
func scalarLayout(ty string) (size, align int) {
	switch ty {
	case "i1", "i8":
		return 1, 1
	case "i16":
		return 2, 2
	case "i32", "float":
		return 4, 4
	case "i64", "ptr", "double":
		return 8, 8
	case "i128":
		return 16, 16
	case "{i1, i64}", "{ i1, i64 }", "{i1, ptr}", "{ i1, ptr }", "{i1, double}", "{ i1, double }":
		return 16, 8
	}
	return 0, 0
}

// gatewayCR is the check result that types the gateway binding fn: a used
// package's for its bindings (registerExternGateway), else the unit's.
func (l *lowerer) gatewayCR(fn *parse.ExternalFunction) *check.CheckResult {
	if cr, ok := l.externGatewayCR[fn]; ok && cr != nil {
		return cr
	}
	return l.cr
}
