package lower

import (
	"fmt"
	"regexp"
	"strings"

	"bravac/lower/ir"
	"bravac/parse"
)

// gatewayEnsuredExprs are the `ensure` clauses of an external gateway
// binding that the call site checks: every clause but `ensure none` and
// those naming `'old` (R-16-EXT-2).
func gatewayEnsuredExprs(fn *parse.ExternalFunction) []parse.Expr {
	return checkableEnsures(&parse.FunctionDecl{Ensures: fn.Ensures})
}

// gatewayEnsured reports whether calls of fn go through a checking
// wrapper: it has a checkable `ensure` and at most one result.
func gatewayEnsured(fn *parse.ExternalFunction) bool {
	return fn != nil && len(fn.Returns) <= 1 && len(gatewayEnsuredExprs(fn)) > 0
}

// emitEnsuredGatewayExtern defines the wrapper `@brava_ens_<name>` that
// Brava call sites use for an external with an `ensure` (R-16-EXT-2): it
// narrows the arguments to the C width, calls the foreign symbol, widens
// the result, checks each `ensure` with the parameters and `f'result`
// bound, and ends the process as a ForeignFault through brava_rt_fatal
// (R-15-CAT-7) when one is false. The arguments of the wrapper are the
// shim's, in Brava widths (bParams); conv and args are the narrowing the
// caller of this function has already built for the C call.
func (l *lowerer) emitEnsuredGatewayExtern(fn *parse.ExternalFunction, cParams, bParams, args, conv []string, cRet, bRet string) {
	name := "@brava_ens_" + fn.Name.Name
	key := "ens:" + name
	if l.declaredExterns[key] {
		return
	}
	l.declaredExterns[key] = true
	retTI := gatewayReturnType(l.cr, fn)
	sig := fmt.Sprintf("internal %s %s(%s)", bRet, name, strings.Join(bParams, ", "))
	l.b.NewFunction(sig, name)
	l.b.StartBlock("entry")
	for _, c := range conv {
		l.b.Emit("%s", strings.TrimSpace(c))
	}
	sym := "@" + extSym(fn)
	var result *value
	if cRet == "void" {
		l.b.Emit("call void %s(%s)", sym, strings.Join(args, ", "))
	} else {
		r := l.b.FreshReg()
		l.b.Emit("%s = call %s %s(%s)", r, cRet, sym, strings.Join(args, ", "))
		out := r
		if cRet != bRet {
			out = l.b.FreshReg()
			l.b.Emit("%s", gatewayWiden(out, cRet, r, bRet, retTI))
		}
		result = &value{reg: out, ty: bRet}
	}
	// The parameters read by name inside the clauses.
	savedB, savedE, savedN, savedF, savedR := l.localBindings, l.curEnsures, l.curFnName, l.ensureFatal, l.curResult
	l.localBindings = make(map[string]value)
	for i, p := range fn.Params {
		pt := gatewayParamType(l.cr, fn, p)
		l.localBindings[p.Name.Name] = value{reg: fmt.Sprintf("%%a%d", i), ty: ir.LLVMType(pt)}
	}
	l.curEnsures, l.curFnName, l.ensureFatal = gatewayEnsuredExprs(fn), fn.Name.Name, true
	l.emitEnsureChecks(result)
	l.localBindings, l.curEnsures, l.curFnName, l.ensureFatal, l.curResult = savedB, savedE, savedN, savedF, savedR
	if result == nil {
		l.b.Emit("ret void")
	} else {
		l.b.Emit("ret %s %s", bRet, result.reg)
	}
}

// emitFatal ends the process through brava_rt_fatal: kind 0 is a
// ForeignFault, 1 a KillTimeout. The message is a static string.
func (l *lowerer) emitFatal(kind int, msg string) {
	r := l.staticString(msg).reg
	l.ensureExtern("@brava_rt_fatal")
	l.b.Emit("call void @brava_rt_fatal(i64 %d, ptr %s)", kind, r)
	l.b.Emit(pUnreachNoRet)
}

// ensureWrapperRef matches a reference to a checking wrapper
// (`@brava_ens_<name>`) in a line of IR.
var ensureWrapperRef = regexp.MustCompile(`@brava_ens_[A-Za-z0-9_.$]+`)

// dropUnusedEnsureWrappers removes the checking wrappers of externals that
// nothing in the module calls (finding #3310). A gateway's bindings are
// declared, and their wrappers defined, whether or not a call uses them;
// a wrapper is internal, so no other unit can, and one the lowerer never
// calls (Task.join_all, whose calls oir_task.go lowers itself) would keep
// its call of a symbol no runtime defines in an unoptimised build.
func (l *lowerer) dropUnusedEnsureWrappers() {
	m := l.b.Mod
	used := map[string]bool{}
	note := func(line, self string) {
		for _, ref := range ensureWrapperRef.FindAllString(line, -1) {
			if ref != self {
				used[ref] = true
			}
		}
	}
	for _, g := range m.Globals {
		note(g, "")
	}
	for _, fn := range m.Funcs {
		for _, b := range fn.Blocks {
			for _, ln := range b.Lines {
				note(ln, fn.Sig.Name)
			}
		}
	}
	kept := m.Funcs[:0]
	for _, fn := range m.Funcs {
		if strings.HasPrefix(fn.Sig.Name, "@brava_ens_") && !used[fn.Sig.Name] {
			continue
		}
		kept = append(kept, fn)
	}
	m.Funcs = kept
}
