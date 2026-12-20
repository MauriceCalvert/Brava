package check

import (
	"bravac/parse"
)

// cteKernelPrimitive evaluates Kernel's `compiled_kernel(f)` at compile
// time (§17.48): the CompiledKernel object of the kernel f, from the
// registry checkKernels filled — its name, its WGSL module, its constant
// tables' words and its CPU runner, a function value the lowerer emits as
// the runner of f (lower.kernelRunnerRecord).
func cteKernelPrimitive(env *cteEnv, fd *parse.FunctionDecl, args []cteValue, given []bool) (cteValue, bool, *cteError) {
	if fd.Body != nil || fd.Name.Name != "compiled_kernel" || len(args) != 1 || !given[0] {
		return cteValue{}, false, nil
	}
	if sym := ownerCR(env.cr, fd).Symbols[fd]; sym != nil && !inKernelPackage(sym) {
		return cteValue{}, false, nil
	}
	f := args[0]
	if f.kind != cvFunc || f.fn == nil {
		return cteValue{}, true, cteErr(cteUnsupported, "cte: Kernel.shader's argument is not a function")
	}
	k := KernelOf(f.fn)
	if k == nil {
		// checkKernels reported E_KERNEL_NOT_STATIC: a placeholder, so the
		// constant adds no second diagnostic
		return kernelPlaceholder(f), true, nil
	}
	k.ensure(func(cd *parse.ConstDecl, cr *CheckResult) (cteValue, bool) {
		cenv := &cteEnv{binds: map[string]cteValue{}, cr: cr, state: env.state}
		v, err := cteConstValue(cenv, cd)
		return v, err == nil
	})
	if k.Failed {
		return kernelPlaceholder(f), true, nil // its E_KERNEL_* diagnostic is reported
	}
	if err := env.allocate(int64(len(k.Tables)) + int64(len(k.WGSL)) + 4); err != nil {
		return cteValue{}, true, err
	}
	words := make([]cteValue, len(k.Tables))
	for i, w := range k.Tables {
		words[i] = cteInt(int64(w))
	}
	runner := f
	runner.kernel = true
	runner.adapt = false
	return cteGroup("CompiledKernel", map[string]cteValue{
		"title":  cteString(k.Name),
		"module": cteString(k.WGSL),
		"tables": cteList(words),
		"runner": runner,
	}), true, nil
}

// kernelPlaceholder is the value of a rejected kernel's constant: the
// unit has an E_KERNEL_* error, so it is never lowered.
func kernelPlaceholder(f cteValue) cteValue {
	return cteGroup("CompiledKernel", map[string]cteValue{
		"title": cteString(""), "module": cteString(""), "tables": cteList(nil), "runner": f,
	})
}
