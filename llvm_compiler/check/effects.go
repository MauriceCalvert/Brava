package check

import "bravac/parse"

// Effects of function values (§11.7.1, finding #462).
//
// A function type states its effects (R-11-FNTYPE-1): `impure` and a
// `panics` clause; omitted, it is pure and `panics none`. The purity and
// panic-set analyses (purity.go, panic.go) share the call-graph shape of
// R-00-PURITY-5:
//
//  1. a call through a function-typed parameter of the enclosing
//     function is a parametric edge: the function's effects depend on
//     the parameter, and each call site substitutes the effects of the
//     function it passes (effDeps records the parameters per function);
//  2. a call through any other function value has exactly the effects
//     its function type declares (R-11-FNTYPE-3).
//
// Naming a function where a function type is expected creates a value of
// that type, and its effects must fit the type (R-11-FNTYPE-2,
// E_FUNCTION_EFFECTS, checkFunctionEffects in rule_function_effects.go).

// fileFunctions returns every function declared in the file — top-level,
// class and package members (walkDecls) and the nested functions of
// their bodies (§11.6), in declaration order.
func fileFunctions(f *parse.File) []*parse.FunctionDecl {
	var out []*parse.FunctionDecl
	var nested func(fd *parse.FunctionDecl)
	nested = func(fd *parse.FunctionDecl) {
		out = append(out, fd)
		if fd.Body == nil {
			return
		}
		w := astWalker{stmtPred: func(s parse.Stmt) bool {
			if ns, ok := s.(*parse.NestedFuncStmt); ok && ns.Decl != nil {
				nested(ns.Decl)
			}
			return false
		}}
		w.walkBlock(fd.Body)
	}
	walkDecls(f, nested)
	return out
}

// paramIndex returns the index of the parameter named name in fd, or -1.
func paramIndex(fd *parse.FunctionDecl, name string) int {
	for i := range fd.Params {
		if fd.Params[i].Name.Name == name {
			return i
		}
	}
	return -1
}

// ownParamCalled reports the index of fd's own parameter a call goes
// through (`f(x)` where f is a parameter of fd), or -1. A nested
// function calling a parameter of its enclosing function reads a
// captured value: that is a call through an ordinary function value.
func (c *checker) ownParamCalled(fd *parse.FunctionDecl, call *parse.CallExpr) int {
	id, ok := call.Func.(*parse.IdentExpr)
	if !ok {
		return -1
	}
	sym := c.cr.Refs[id]
	if sym == nil || sym.Kind != SymParameter || sym.Decl != parse.Node(fd) {
		return -1
	}
	return paramIndex(fd, id.Name.Name)
}

// valueCallType returns the declared function type of a call through a
// function value, or nil when call is not one.
func (c *checker) valueCallType(call *parse.CallExpr) *TypeInfo {
	if !c.isFunctionValueCall(call) {
		return nil
	}
	if m, ok := call.Func.(*parse.MemberExpr); ok {
		if ft := c.funcFieldType(m); ft != nil {
			return ft
		}
	}
	if ti := c.cr.TypeOf[call.Func]; ti != nil && ti.Kind == TkFunc {
		return ti
	}
	if id, ok := call.Func.(*parse.IdentExpr); ok {
		if sym := c.cr.Refs[id]; sym != nil && sym.Type != nil && sym.Type.Kind == TkFunc {
			return sym.Type
		}
	}
	// A function value of unknown type: the strictest reading would be
	// unsound, so take the widest (impure, panics any).
	return &TypeInfo{Kind: TkFunc, FnImpure: true, FnPanicsAny: true}
}

// siteCallee returns the FunctionDecl a call statically targets, or nil
// (a function value, a type, an unresolved name).
func (c *checker) siteCallee(call *parse.CallExpr) *parse.FunctionDecl {
	if c.isFunctionValueCall(call) {
		return nil
	}
	if fd := c.calleeDecl(call); fd != nil {
		return fd
	}
	if sym := c.callTargetSym(call); sym != nil && sym.Kind == SymFunction {
		fd, _ := sym.Decl.(*parse.FunctionDecl)
		return fd
	}
	return nil
}

// argForParam returns the argument a call binds to parameter i of g
// (named arguments by name, positional by index; a `x.f(a)` method-form
// call passes its receiver first), or nil when none is visible.
func (c *checker) argForParam(call *parse.CallExpr, g *parse.FunctionDecl, i int) parse.Expr {
	if i < 0 || i >= len(g.Params) {
		return nil
	}
	name := g.Params[i].Name.Name
	for _, a := range call.Args {
		if a.Name.Name == name {
			return a.Value
		}
	}
	off := 0
	if m, ok := call.Func.(*parse.MemberExpr); ok && !c.isPackageObject(m.Object) {
		if i == 0 {
			return m.Object
		}
		off = 1
	}
	j := i - off
	if j >= 0 && j < len(call.Args) && call.Args[j].Name.Name == "" {
		return call.Args[j].Value
	}
	return nil
}

// isPackageObject reports whether e names a package (`Pkg.f(...)`).
func (c *checker) isPackageObject(e parse.Expr) bool {
	id, ok := e.(*parse.IdentExpr)
	if !ok {
		return false
	}
	sym := c.cr.Refs[id]
	return sym != nil && sym.Kind == SymPackage
}

// paramFuncType returns the declared function type of parameter i of g,
// or nil when it is not function-typed.
func (c *checker) paramFuncType(g *parse.FunctionDecl, i int) *TypeInfo {
	if sym := c.cr.Symbols[g]; sym != nil && sym.Type != nil && i < len(sym.Type.Params) {
		if pt := sym.Type.Params[i]; pt != nil && pt.Kind == TkFunc {
			return pt
		}
	}
	return nil
}

// namedFunction returns the function a value expression names — a bare
// function name or `Pkg.f` — or nil when e is not a function reference.
func (c *checker) namedFunction(e parse.Expr) *Symbol {
	switch x := e.(type) {
	case *parse.IdentExpr:
		if sym := c.cr.Refs[x]; sym != nil && sym.Kind == SymFunction {
			return sym
		}
	case *parse.MemberExpr:
		id, ok := x.Object.(*parse.IdentExpr)
		if !ok {
			return nil
		}
		pkg := c.cr.Refs[id]
		if pkg == nil || pkg.Kind != SymPackage || pkg.Members == nil {
			return nil
		}
		if sym := pkg.Members.Lookup(x.Member.Name); sym != nil && sym.Kind == SymFunction {
			return sym
		}
	}
	return nil
}

// impurePackages are the stdlib packages whose `is external` functions
// reach the outside world (the console, files, the network, the
// environment, the command line, channels and tasks). bravac binds them
// to runtime helpers rather than gateways, so they are impure leaves here
// as gateway functions are (R-00-PURITY-1).
var impurePackages = map[string]bool{
	"Io": true, "File": true, "Net": true,
	"Channel": true, "Concurrent": true, "Task": true, "Locale": true,
}

// impureExternals are the remaining impure `is external` functions of
// otherwise pure packages, as "Package.function".
var impureExternals = map[string]bool{
	"Random.entropy_generator": true, // seeds from the platform
	"Uuid.uuid":                true, // a fresh random identifier
}

// pureExternals are the pure `is external` functions of otherwise
// impure packages, as "Package.function": File's OsName primitives
// compute on their arguments and touch no OS state (R-17-FILE-5), so the
// path operations over them are pure and a package constant may call
// them (File.PATH_SEPARATOR, R-12-CONST-2, finding #732).
var pureExternals = map[string]bool{
	"File.os_name_from_string":    true,
	"File.os_name_decode":         true,
	"File.os_name_file_name":      true,
	"File.os_name_directory_name": true,
	"File.os_name_extension":      true,
	"File.os_utf8_length":         true,
	"File.os_list_length":         true,
	"File.os_text_of_bytes":       true,
	"File.os_lines_of_bytes":      true,
	"File.os_name_join":           true,
}

// File's public operations now have Brava bodies over the OS runtime.
var pureFileFunctions = map[string]bool{
	"join_path":      true,
	"file_name":      true,
	"directory_name": true,
	"extension":      true,
	"text_name":      true,
}

// symbolImpureLeaf reports whether a function symbol is an impure leaf
// (R-00-PURITY-1): an `is separate` slot, a gateway function, or an
// impure runtime-backed stdlib function.
func symbolImpureLeaf(sym *Symbol) bool {
	if sym == nil {
		return false
	}
	switch d := sym.Decl.(type) {
	case *parse.ExternalFunction:
		return true // a gateway function
	case *parse.FunctionDecl:
		if d.IsSeparate || d.IntrinsicName == "brava.runtime.task_slot_get" || d.IntrinsicName == "brava.runtime.task_slot_set" {
			return true
		}
		if !d.IsExternal {
			return IsPackageMember(sym, "File") && !pureFileFunctions[d.Name.Name]
		}
		for pkg := range impurePackages {
			if IsPackageMember(sym, pkg) {
				return !pureExternals[pkg+"."+d.Name.Name]
			}
		}
		for _, pkg := range []string{"Random", "Uuid"} {
			if IsPackageMember(sym, pkg) && impureExternals[pkg+"."+d.Name.Name] {
				return true
			}
		}
	}
	return false
}

// callImpureLeaf reports whether a call reaches an impure leaf directly:
// an impure built-in (send, receive, …), an Io call, or a callee that is
// an impure leaf.
func (c *checker) callImpureLeaf(call *parse.CallExpr) bool {
	if _, io := IoCallee(call, c.cr); io {
		return true
	}
	if id, ok := call.Func.(*parse.IdentExpr); ok && impureNames[id.Name.Name] {
		if sym := c.cr.Refs[id]; sym == nil || sym.Kind == SymFunction {
			return true
		}
	}
	if c.isFunctionValueCall(call) {
		return false
	}
	if ov := c.cr.Overload[call]; ov != nil && symbolImpureLeaf(ov) {
		return true
	}
	return symbolImpureLeaf(c.callTargetSym(call))
}

// funcTypeFits reports whether a value with effects (impure, payloads,
// open, resources) fits the function type to (R-11-FNTYPE-2): pure fits
// `impure`; every catchable panic the value may raise is listed or
// covered by `panics any`. It returns a description of the first misfit,
// or "".
func (c *checker) funcTypeMisfit(v valueEffects, to *TypeInfo) string {
	if v.impure && !to.FnImpure {
		return "it is impure and the type is pure (say `impure` in the type)"
	}
	if to.FnPanicsAny {
		return ""
	}
	if v.open {
		return "it may raise any catchable panic and the type does not say `panics any`"
	}
	listed := map[string]bool{}
	for _, n := range to.FnPanics {
		listed[n] = true
	}
	for _, n := range v.payloads {
		if !listed[n] {
			return "it may raise " + n + ", which the type's `panics` clause does not list"
		}
	}
	for _, n := range v.resources {
		if !listed[n] {
			return "it may raise " + n + ", which the type's `panics` clause does not list"
		}
	}
	return ""
}

// valueEffects are the effects of a function value: its purity, the
// payload types and non-ambient resource groups it may raise, and
// whether its set is open (`panics any`, or a payload no `when` names).
type valueEffects struct {
	impure    bool
	open      bool
	payloads  []string
	resources []string
}

// ambientResource marks the resource panics every call may raise
// (R-15-CAT-4, R-15-CAT-8): StackExhausted at a call, AllocationFailure
// wherever the callee may allocate, and TaskCancelled at any safe point
// (R-13-KILL-3, R-15-TRY-11). A call through a function value
// raises them whatever its type states, and the try union already holds
// them at that call (panic_resource.go), so a function type need not
// list them and a value's effects never misfit on them.
var ambientResource = map[string]bool{
	resStackExhausted: true, resAllocationFailure: true, resTaskCancelled: true,
}

// effectsOfType returns the effects a function type declares.
func effectsOfType(cr *CheckResult, ti *TypeInfo) valueEffects {
	v := valueEffects{impure: ti.FnImpure, open: ti.FnPanicsAny}
	for _, n := range ti.FnPanics {
		if isResourceGroup(n) {
			v.resources = append(v.resources, n)
		} else {
			v.payloads = append(v.payloads, n)
		}
	}
	return v
}

// effectsOfFunction returns the inferred effects of a named function as
// a value: its purity (PurityOf) and panic set (PanicOf, resOf). A
// function the file does not summarise — a stdlib or other-package
// member — contributes its leaf purity and, for an `is separate` slot,
// its declared clause; its payloads are otherwise unknown here.
func (c *checker) effectsOfFunction(sym *Symbol) valueEffects {
	var v valueEffects
	fd, ok := sym.Decl.(*parse.FunctionDecl)
	if !ok || fd == nil {
		v.impure = symbolImpureLeaf(sym)
		return v
	}
	if pure, known := c.cr.PurityOf[fd]; known {
		v.impure = !pure
	} else {
		v.impure = symbolImpureLeaf(sym)
	}
	seen := map[string]bool{}
	for _, ti := range c.cr.PanicOf[fd] {
		if ti == nil || ti.Kind == TkBad || (ti.Kind != TkGroup && ti.Kind != TkClass) {
			v.open = true
			continue
		}
		name := DisplayName(c.cr, ti)
		if name == "" || name == "<bad>" {
			v.open = true
			continue
		}
		if !seen[name] {
			seen[name] = true
			v.payloads = append(v.payloads, name)
		}
	}
	if rs, ok := c.resOf[fd]; ok {
		for _, n := range rs.ordered() {
			if !ambientResource[n] {
				v.resources = append(v.resources, n)
			}
		}
	}
	if fd.IsSeparate && fd.Panics != nil && !c.isSummarised(fd) {
		for _, n := range SlotPanicTypes(fd) {
			if isResourceGroup(n) {
				if !ambientResource[n] {
					v.resources = append(v.resources, n)
				}
			} else if !seen[n] {
				seen[n] = true
				v.payloads = append(v.payloads, n)
			}
		}
	}
	return v
}

// isSummarised reports whether fd is one of the file's functions, whose
// panic set computePanic inferred.
func (c *checker) isSummarised(fd *parse.FunctionDecl) bool {
	_, ok := c.resOf[fd]
	return ok
}

// isTaskQual reports a package qualifier whose start and detach launch a
// task: Core's `Task` and the gateway's `Concurrent` (the form that takes
// panic_to, R-13-DET-6).
func isTaskQual(q string) bool { return q == "Task" || q == "Concurrent" }
