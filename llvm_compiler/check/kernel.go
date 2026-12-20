package check

import (
	"sync"

	"bravac/parse"
)

// Kernels (§17.48 Kernel, §11.9, §16.13; docs/graphics/07_kernels.md).
//
// `Kernel.shader(f)` is legal only as the initialiser of a package constant
// whose argument names a top-level function (R-11-KERNEL-1). checkKernels
// finds every such call before the unit's constants are folded, checks f
// against the eligibility rules (kernel_check.go, R-11-KERNEL-2..7),
// translates it to WGSL (kernel_wgsl.go, R-16-KERNEL-10) and records the
// result in the kernel registry, which the compile-time evaluator reads
// when it evaluates Kernel's `compiled_kernel(f)` (cteKernelPrimitive).

// kernelPrimitives are Kernel's bodyless compiler primitives
// (standard_source/Kernel/kernel.brava).
var kernelPrimitives = map[string]bool{
	"compiled_kernel": true, "encoded_words": true, "encoded_textures": true, "decoded_input": true,
}

// KernelPrimitive reports whether name is one of Kernel's compiler
// primitives.
func KernelPrimitive(name string) bool { return kernelPrimitives[name] }

// KernelCompiled is what the compiler made of one kernel function.
type KernelCompiled struct {
	Fn     *parse.FunctionDecl
	Sym    *Symbol
	Input  *TypeInfo // K
	Name   string
	WGSL   string
	Tables []uint32 // the words of the constant tables, after the input's
	Failed bool     // the kernel was rejected (its diagnostics are reported)

	compile  func(constOf func(*parse.ConstDecl, *CheckResult) (cteValue, bool))
	compiled bool
}

// ensure compiles the kernel once.
func (k *KernelCompiled) ensure(constOf func(*parse.ConstDecl, *CheckResult) (cteValue, bool)) {
	if k.compiled || k.compile == nil {
		return
	}
	k.compiled = true
	k.compile(constOf)
}

// kernelRegistry maps a kernel function to its KernelCompiled.
var kernelRegistry sync.Map

// KernelOf returns the compiled kernel of fd, nil when none was made.
func KernelOf(fd *parse.FunctionDecl) *KernelCompiled {
	if v, ok := kernelRegistry.Load(fd); ok {
		return v.(*KernelCompiled)
	}
	return nil
}

// inKernelPackage reports whether sym is declared in package Kernel.
func inKernelPackage(sym *Symbol) bool {
	if sym == nil {
		return false
	}
	if sym.File != nil {
		return filePackage(sym.File) == "Kernel"
	}
	for sc := sym.Scope; sc != nil; sc = sc.Parent {
		switch o := sc.Owner.(type) {
		case *parse.PackageDecl:
			return declName(o) == "Kernel"
		case *parse.File:
			return filePackage(o) == "Kernel"
		}
	}
	return false
}

// filePackage is the name of the package a file declares ("" for none).
func filePackage(f *parse.File) string {
	for _, d := range f.Decls {
		if pd, ok := d.(*parse.PackageDecl); ok {
			return declName(pd)
		}
	}
	return ""
}

// kernelShaderSym returns the symbol of Kernel.shader when sym is it.
func isKernelShader(sym *Symbol) bool {
	if sym == nil || sym.Kind != SymFunction || sym.Name != "shader" {
		return false
	}
	fd, ok := sym.Decl.(*parse.FunctionDecl)
	return ok && len(fd.Params) == 1 && inKernelPackage(sym)
}

// shaderCallSym is the symbol a call's callee names, when it is
// Kernel.shader.
func (c *checker) shaderCallSym(x *parse.CallExpr) *Symbol {
	if sym := c.cr.Overload[x]; sym != nil && isKernelShader(sym) {
		return sym
	}
	switch f := x.Func.(type) {
	case *parse.IdentExpr:
		if sym := c.cr.Refs[f]; isKernelShader(sym) {
			return sym
		}
	case *parse.MemberExpr:
		if obj, ok := f.Object.(*parse.IdentExpr); ok {
			if ps := c.cr.Refs[obj]; ps != nil && ps.Kind == SymPackage && ps.Members != nil {
				for _, s := range ps.Members.Symbols[f.Member.Name] {
					if isKernelShader(s) {
						return s
					}
				}
			}
		}
	}
	return nil
}

// kernelFunctionArg resolves the argument of `Kernel.shader(f)`: the
// symbol of a top-level function named directly (`f` or `Pkg.f`), nil
// otherwise.
func (c *checker) kernelFunctionArg(e parse.Expr) *Symbol {
	var sym *Symbol
	switch a := e.(type) {
	case *parse.IdentExpr:
		sym = c.cr.Refs[a]
	case *parse.MemberExpr:
		if obj, ok := a.Object.(*parse.IdentExpr); ok {
			if ps := c.cr.Refs[obj]; ps != nil && ps.Kind == SymPackage && ps.Members != nil {
				if syms := ps.Members.Symbols[a.Member.Name]; len(syms) == 1 {
					sym = syms[0]
				}
			}
		}
	}
	if sym == nil || sym.Kind != SymFunction {
		return nil
	}
	fd, ok := sym.Decl.(*parse.FunctionDecl)
	if !ok || fd.Body == nil || c.isNestedDecl(fd) {
		return nil
	}
	return sym
}

// checkKernels is R-11-KERNEL-1: every call of Kernel.shader is the
// initialiser of a package constant naming a top-level function; each
// such kernel is checked and translated.
func (c *checker) checkKernels() {
	static := map[*parse.CallExpr]bool{}
	var consts []*parse.ConstDecl
	collect := func(n parse.Node) {
		if cd, ok := n.(*parse.ConstDecl); ok {
			consts = append(consts, cd)
		}
	}
	for _, d := range c.file.Decls {
		switch n := d.(type) {
		case *parse.PackageDecl:
			for _, m := range n.Decls {
				collect(m)
			}
		case *parse.GatewayDecl:
			for _, m := range n.Decls {
				collect(m)
			}
		default:
			collect(n)
		}
	}
	for _, cd := range consts {
		x, ok := cd.Init.(*parse.CallExpr)
		if !ok || c.shaderCallSym(x) == nil {
			continue
		}
		static[x] = true
		if len(x.Args) != 1 || x.Args[0].Name.Name != "" {
			continue // the call's own typing reports it
		}
		fsym := c.kernelFunctionArg(x.Args[0].Value)
		if fsym == nil {
			c.errorf(parse.NodeSpan(x.Args[0].Value), "E_KERNEL_NOT_STATIC",
				"the argument of Kernel.shader must name a top-level function, not a parameter, a local, a field or another expression (R-11-KERNEL-1)")
			continue
		}
		c.compileKernel(cd, fsym, x.Args[0].Value)
	}
	// every other mention of Kernel.shader: a call elsewhere, or the
	// function used as a value
	parse.Walk(c.file, func(n parse.Node) {
		switch x := n.(type) {
		case *parse.CallExpr:
			if !static[x] && c.shaderCallSym(x) != nil {
				c.errorf(parse.NodeSpan(x), "E_KERNEL_NOT_STATIC",
					"Kernel.shader is legal only as the initialiser of a package constant (R-11-KERNEL-1)")
				static[x] = true
			}
		}
	})
}

// KernelPrimitiveCall names the Kernel primitive the call x calls ("" for
// any other call): the lowerer lowers each per input type.
func KernelPrimitiveCall(cr *CheckResult, x *parse.CallExpr) string {
	sym := cr.Overload[x]
	if sym == nil {
		if id, ok := x.Func.(*parse.IdentExpr); ok {
			sym = cr.Refs[id]
		}
	}
	if sym == nil || sym.Kind != SymFunction {
		return ""
	}
	fd, ok := sym.Decl.(*parse.FunctionDecl)
	if !ok || fd.Body != nil || !kernelPrimitives[fd.Name.Name] || !inKernelPackage(sym) {
		return ""
	}
	return fd.Name.Name
}
