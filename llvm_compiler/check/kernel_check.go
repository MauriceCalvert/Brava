package check

import (
	"bravac/parse"
)

// compileKernel registers the kernel fsym names, compiled when the
// compile-time evaluator first evaluates Kernel's `compiled_kernel(f)` (the
// constant's fold), where the constants the kernel reads have their values.
func (c *checker) compileKernel(cd *parse.ConstDecl, fsym *Symbol, site parse.Node) {
	fd := fsym.Decl.(*parse.FunctionDecl)
	if prev := KernelOf(fd); prev != nil && prev.compiled {
		return
	}
	k := &KernelCompiled{Fn: fd, Sym: fsym, Name: fd.Name.Name}
	k.compile = func(constOf func(*parse.ConstDecl, *CheckResult) (cteValue, bool)) {
		kc := &kernelCompiler{
			c: c, k: k, site: site, constOf: constOf,
			funcs: map[*parse.FunctionDecl]*kFunc{}, visiting: map[*parse.FunctionDecl]bool{},
			structs: map[string]bool{}, decoders: map[string]bool{}, helpers: map[string]string{},
			tableAt: map[*parse.ConstDecl]int64{},
		}
		if !kc.compile() {
			k.Failed = true
		}
	}
	kernelRegistry.Store(fd, k)
}
