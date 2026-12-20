package check

import (
	"fmt"
	"strings"

	"bravac/parse"
)

// Gateway discipline (§16, finding #438).
//
//   - R-16-DISC-1 / R-16-EXT-1 (E_V21_GATEWAY): `is external`, `callback`
//     and `is exported` are permitted only inside a gateway. The standard
//     library's own packages and the runtime are compiler-built: their
//     short-form `is external` bindings name runtime entry points
//     (R-16-CIF-3) and keep their place.
//   - R-13-TCS-5 / R-16-INTR-PURE-2 (E_TYPE): the compiler-private entry
//     points `brava.runtime.*` and `brava.panic.*` are bound only by the
//     standard library; user code cannot create task-current state.
//   - R-16-INTR-3 (E_TYPE): an `is intrinsic` binding's Hardware
//     parameter and result types correspond to the LLVM types the
//     intrinsic's name gives.
//   - R-16-CEXP-1 (E_TYPE): an `is exported` function's signature is
//     Hardware types only.
//   - R-16-CEXP-5 (E_TYPE), R-17-HW-12 (E_UNPROVEN): code reachable from
//     an exported function calls only functions of its own gateway and
//     `is external` bindings, and divides a Hardware integer only by a
//     divisor proven non-zero (the code is `panics none`, R-16-CEXP-2).
//   - R-16-HWTYPE-2 (E_HARDWARE_IN_SIGNATURE): a Brava-facing gateway
//     function uses Brava types.
//   - R-16-CB-11 (E_TYPE): a callback value is used by one task: it is
//     not sendable, and it is passed to one external function.
func (c *checker) checkGatewayDiscipline() {
	exempt := c.isStdlib || c.inRuntimeUnit()
	var visit func(n parse.Node)
	visit = func(n parse.Node) {
		switch d := n.(type) {
		case *parse.PackageDecl:
			for _, m := range d.Decls {
				visit(m)
			}
		case *parse.ClassDecl:
			for _, m := range d.Public {
				visit(m)
			}
			for _, m := range d.Private {
				visit(m)
			}
		case *parse.FunctionDecl:
			if d.IsExternal && !exempt {
				c.errorf(d.Name.Span, "E_V21_GATEWAY",
					"`is external` function %q outside a gateway: only a gateway may bind foreign or runtime code (R-16-EXT-1, R-16-DISC-1); declare it in a `gateway ... is ... end` unit",
					d.Name.Name)
			}
			if d.ExportSym != "" {
				c.errorf(d.ExportSpan, "E_V21_GATEWAY",
					"`is exported %q` on %q outside a gateway: only a gateway function becomes a C symbol (R-16-CEXP-1)",
					d.ExportSym, d.Name.Name)
			}
			c.rulePrivateRuntimeIntrinsic(d, exempt)
		case *parse.CallbackDecl:
			c.errorf(d.Name.Span, "E_V21_GATEWAY",
				"callback %q outside a gateway: a callback bridges C into Brava and is declared only in a gateway (R-16-DISC-1)",
				d.Name.Name)
		case *parse.GatewayDecl:
			c.checkGateway(d, exempt)
		}
	}
	for _, d := range c.file.Decls {
		visit(d)
	}
	c.checkCallbackOwnership()
	c.checkCallbackDelivery()
	c.checkHardwareInSignature()
}

// checkHardwareInSignature enforces R-16-HWTYPE-2 (E_HARDWARE_IN_SIGNATURE):
// a gateway function called from Brava code outside the gateway is
// Brava-facing, and its signature uses Brava types only. Hardware types
// stay in the gateway's private helpers, its `is external` / `is
// intrinsic` bindings and callbacks, and `is exported` functions. The
// check is made at each outside call (`Gw.f(...)`), which also covers a
// gateway compiled as another package.
func (c *checker) checkHardwareInSignature() {
	visitFn := func(fd *parse.FunctionDecl) {
		if fd == nil || fd.Body == nil {
			return
		}
		w := astWalker{exprPred: func(e parse.Expr) bool {
			call, ok := e.(*parse.CallExpr)
			if !ok {
				return false
			}
			m, ok := call.Func.(*parse.MemberExpr)
			if !ok {
				return false
			}
			obj, ok := m.Object.(*parse.IdentExpr)
			if !ok {
				return false
			}
			// The callee: a gateway's function (`Gw.f`, the gateway in
			// this unit or loaded as its own unit).
			gw := c.cr.Refs[obj]
			if gw == nil || (gw.Kind != SymGateway && gw.Kind != SymPackage) {
				return false
			}
			callee := c.cr.Overload[call]
			if callee == nil && gw.Members != nil {
				callee = gw.Members.Lookup(m.Member.Name)
			}
			if callee == nil {
				return false
			}
			switch d := callee.Decl.(type) {
			case *parse.FunctionDecl:
				if d.Gateway == "" {
					return false
				}
			case *parse.ExternalFunction:
			default:
				return false
			}
			sig := callee.Type
			if sig == nil || sig.Kind != TkFunc {
				return false
			}
			what, hw := "", ""
			for i, p := range sig.Params {
				if n := hardwareNameIn(p, map[*TypeInfo]bool{}); n != "" {
					what, hw = fmt.Sprintf("parameter %d", i+1), n
					break
				}
			}
			if hw == "" {
				for _, r := range sig.Returns {
					if n := hardwareNameIn(r, map[*TypeInfo]bool{}); n != "" {
						what, hw = "result", n
						break
					}
				}
			}
			if hw != "" {
				c.errorf(call.Span, "E_HARDWARE_IN_SIGNATURE",
					"%s.%s is called from outside gateway %s, so it is Brava-facing, but its %s is Hardware.%s: a Brava-facing gateway function takes and returns Brava types (Byte, named ranges); keep Hardware types in the gateway's private helpers and bindings (R-16-HWTYPE-2)",
					obj.Name.Name, m.Member.Name, obj.Name.Name, what, hw)
			}
			return false
		}}
		w.walkBlock(fd.Body)
	}
	var visit func(n parse.Node)
	visit = func(n parse.Node) {
		switch d := n.(type) {
		case *parse.PackageDecl:
			for _, m := range d.Decls {
				visit(m)
			}
		case *parse.ClassDecl:
			for _, m := range d.Public {
				visit(m)
			}
			for _, m := range d.Private {
				visit(m)
			}
		case *parse.FunctionDecl:
			visitFn(d)
		}
	}
	for _, d := range c.file.Decls {
		visit(d)
	}
}

// hardwareNameIn returns the Hardware type ti is or contains, or "".
func hardwareNameIn(ti *TypeInfo, seen map[*TypeInfo]bool) string {
	if ti == nil || seen[ti] {
		return ""
	}
	seen[ti] = true
	if ti.HardwareName != "" {
		return ti.HardwareName
	}
	if ti.Callback != nil {
		// A callback's C parameters are Hardware types by design;
		// R-16-HWTYPE-2 permits them in `callback` declarations, and a
		// Brava-facing function takes the callback value itself (§16.4).
		return ""
	}
	for _, x := range []*TypeInfo{ti.Elem, ti.Key, ti.Value} {
		if n := hardwareNameIn(x, seen); n != "" {
			return n
		}
	}
	for _, x := range ti.Params {
		if n := hardwareNameIn(x, seen); n != "" {
			return n
		}
	}
	return ""
}

// rulePrivateRuntimeIntrinsic rejects a user binding of a compiler-private
// runtime intrinsic (R-13-TCS-5, R-16-INTR-PURE-2).
func (c *checker) rulePrivateRuntimeIntrinsic(fd *parse.FunctionDecl, exempt bool) {
	if exempt || fd.IntrinsicName == "" {
		return
	}
	if strings.HasPrefix(fd.IntrinsicName, "brava.runtime.") || strings.HasPrefix(fd.IntrinsicName, "brava.panic.") {
		c.errorf(fd.Name.Span, "E_TYPE",
			"%q binds the compiler-private intrinsic %q: runtime entry points are bound only by the standard library, and user code cannot create task-current state (R-13-TCS-5, R-16-INTR-PURE-2)",
			fd.Name.Name, fd.IntrinsicName)
	}
}

// checkGateway applies the per-gateway checks.
func (c *checker) checkGateway(gw *parse.GatewayDecl, exempt bool) {
	scope := c.cr.Scopes[gw]
	if scope == nil {
		scope = c.scope
	}
	for _, m := range gw.Decls {
		fd, ok := m.(*parse.FunctionDecl)
		if !ok {
			continue
		}
		c.rulePrivateRuntimeIntrinsic(fd, exempt)
		if c.ruleRuntimeOnlyIntrinsic(fd) {
			continue
		}
		if fd.IntrinsicName != "" {
			c.ruleIntrinsicTypes(fd, scope)
			c.ruleExportAddress(fd, gw, scope)
		}
		if fd.ExportSym != "" {
			c.ruleExportedSignature(fd, scope)
		}
	}
	c.ruleExportedReach(gw)
}

// hardwareTypeName returns the Hardware member a type expression names
// (`Hardware.Int32`, or `Int32` after the gateway's `use Hardware`), or
// "" when it names another type.
func (c *checker) hardwareTypeName(te parse.TypeExpr, scope *Scope) string {
	nt, ok := te.(*parse.NamedType)
	if !ok || len(nt.Name) == 0 || scope == nil {
		return ""
	}
	hw := hardwareMembers(scope)
	if hw == nil {
		return ""
	}
	if len(nt.Name) == 2 && nt.Name[0].Name == "Hardware" {
		if syms := hw.Symbols[nt.Name[1].Name]; len(syms) > 0 && syms[0].Kind == SymType {
			return nt.Name[1].Name
		}
		return ""
	}
	if len(nt.Name) != 1 {
		return ""
	}
	name := nt.Name[0].Name
	syms := hw.Symbols[name]
	if len(syms) == 0 || syms[0].Kind != SymType {
		return ""
	}
	if sym := scope.Lookup(name); sym != nil && sym.Type == syms[0].Type {
		return name
	}
	return ""
}

// hardwareMembers returns the Hardware package's members from the
// universe at the root of scope.
func hardwareMembers(scope *Scope) *Scope {
	s := scope
	for s.Parent != nil {
		s = s.Parent
	}
	if s.Packages == nil {
		return nil
	}
	if p := s.Packages["Hardware"]; p != nil {
		return p.Members
	}
	return nil
}

// hardwareTypeIn reports the first Hardware type a type expression names
// or contains (`List(Hardware.Uint8)`, `@Hardware.Pointer`).
func (c *checker) hardwareTypeIn(te parse.TypeExpr, scope *Scope) string {
	if te == nil {
		return ""
	}
	if n := c.hardwareTypeName(te, scope); n != "" {
		return n
	}
	switch t := te.(type) {
	case *parse.ParamType:
		for _, a := range t.Args {
			if n := c.hardwareTypeIn(a, scope); n != "" {
				return n
			}
		}
	case *parse.RefType:
		return c.hardwareTypeIn(t.Elem, scope)
	case *parse.FuncType:
		for _, p := range t.Params {
			if n := c.hardwareTypeIn(p, scope); n != "" {
				return n
			}
		}
		for _, r := range t.Returns {
			if n := c.hardwareTypeIn(r, scope); n != "" {
				return n
			}
		}
	}
	return ""
}

// hardwareLLVMType is the LLVM type of a Hardware type at an intrinsic
// boundary (§16.9.2, R-16-INTR-3).
var hardwareLLVMType = map[string]string{
	"Int8": "i8", "Int16": "i16", "Int32": "i32", "Int64": "i64",
	"Uint8": "i8", "Uint16": "i16", "Uint32": "i32", "Uint64": "i64",
	"Float32": "float", "Float64": "double", "Pointer": "ptr",
}

// sameTypeIntrinsics are the overloaded LLVM intrinsic families whose
// Brava-visible operands and result all have the type the name's suffix
// gives (`llvm.ctpop.i64`: i64 -> i64). The checked-overflow families
// have that type for their operands only.
var sameTypeIntrinsics = map[string]bool{
	"ctpop": true, "bswap": true, "bitreverse": true, "ctlz": true, "cttz": true,
	"fshl": true, "fshr": true, "abs": true, "smax": true, "smin": true,
	"umax": true, "umin": true, "sqrt": true, "fabs": true, "fma": true,
	"fmuladd": true, "floor": true, "ceil": true, "trunc": true, "round": true,
	"roundeven": true, "rint": true, "nearbyint": true, "sin": true, "cos": true,
	"exp": true, "exp2": true, "log": true, "log2": true, "log10": true,
	"pow": true, "copysign": true, "minnum": true, "maxnum": true,
	"minimum": true, "maximum": true,
}

var overflowIntrinsics = map[string]bool{
	"sadd": true, "uadd": true, "ssub": true, "usub": true, "smul": true, "umul": true,
}

// intrinsicSuffixType maps an overloaded intrinsic's type suffix to its
// LLVM type: i8..i128, f32 (float), f64 (double). Vector and other
// suffixes return "".
func intrinsicSuffixType(suffix string) string {
	switch suffix {
	case "i8", "i16", "i32", "i64", "i128":
		return suffix
	case "f32":
		return "float"
	case "f64":
		return "double"
	}
	return ""
}

// ruleIntrinsicTypes checks an `is intrinsic "llvm.<family>.<type>"`
// binding's Hardware parameter and result types against the LLVM type
// the name gives (R-16-INTR-3). Non-Hardware types, unknown families and
// vector suffixes are left to the backend.
func (c *checker) ruleIntrinsicTypes(fd *parse.FunctionDecl, scope *Scope) {
	rest, ok := strings.CutPrefix(fd.IntrinsicName, "llvm.")
	if !ok {
		return
	}
	segs := strings.Split(rest, ".")
	if len(segs) < 2 {
		return
	}
	family := segs[0]
	want := intrinsicSuffixType(segs[len(segs)-1])
	if want == "" {
		return
	}
	checkResult := false
	switch {
	case sameTypeIntrinsics[family] && len(segs) == 2:
		checkResult = true
	case overflowIntrinsics[family] && len(segs) == 4 && segs[1] == "with" && segs[2] == "overflow":
	default:
		return
	}
	mismatch := func(te parse.TypeExpr, what string) {
		hw := c.hardwareTypeName(te, scope)
		if hw == "" {
			return
		}
		if got := hardwareLLVMType[hw]; got != want {
			c.errorf(parse.NodeSpan(te), "E_TYPE",
				"%s of %q is Hardware.%s (LLVM %s), but %q takes %s (R-16-INTR-3)",
				what, fd.Name.Name, hw, got, fd.IntrinsicName, want)
		}
	}
	for _, p := range fd.Params {
		mismatch(p.Typ, "parameter "+p.Name.Name)
	}
	if checkResult {
		for _, r := range fd.Returns {
			mismatch(r, "the result")
		}
	}
}

// ruleExportAddress: a binding of `brava.export_address` names, as its one
// metadata string, the symbol of an `is exported` function of the same
// gateway, takes no parameter and returns Hardware.Pointer (R-16-CEXP-7):
// the code address a platform calls back (a window procedure).
func (c *checker) ruleExportAddress(fd *parse.FunctionDecl, gw *parse.GatewayDecl, scope *Scope) {
	if fd.IntrinsicName != "brava.export_address" {
		return
	}
	found := false
	if len(fd.IntrinsicArgs) == 1 {
		for _, m := range gw.Decls {
			if other, ok := m.(*parse.FunctionDecl); ok && other.ExportSym != "" && other.ExportSym == fd.IntrinsicArgs[0] {
				found = true
			}
		}
	}
	if !found {
		c.errorf(fd.Name.Span, "E_TYPE",
			"%q binds `brava.export_address`, which names the symbol of an `is exported` function of the same gateway as its one operand string (R-16-CEXP-7)",
			fd.Name.Name)
		return
	}
	pointer := len(fd.Returns) == 1 && c.hardwareTypeName(fd.Returns[0], scope) == "Pointer"
	if len(fd.Params) != 0 || !pointer {
		c.errorf(fd.Name.Span, "E_TYPE",
			"%q binds `brava.export_address`: it takes no parameter and returns Hardware.Pointer (R-16-CEXP-7)",
			fd.Name.Name)
	}
}

// ruleExportedSignature: an exported function takes and returns Hardware
// types only, or returns nothing (R-16-CEXP-1).
func (c *checker) ruleExportedSignature(fd *parse.FunctionDecl, scope *Scope) {
	for _, p := range fd.Params {
		if c.hardwareTypeName(p.Typ, scope) == "" {
			c.errorf(parse.NodeSpan(p.Typ), "E_TYPE",
				"parameter %q of exported function %q is not a Hardware type: a C-export signature uses Hardware types only (R-16-CEXP-1)",
				p.Name.Name, fd.Name.Name)
		}
	}
	for _, r := range fd.Returns {
		if c.hardwareTypeName(r, scope) == "" {
			c.errorf(parse.NodeSpan(r), "E_TYPE",
				"the result of exported function %q is not a Hardware type: a C-export signature uses Hardware types only (R-16-CEXP-1)",
				fd.Name.Name)
		}
	}
}

// hardwareOpNames are the Hardware package's operations (§17.21): compiler
// built-ins with no Brava prologue, callable from exported code.
var hardwareOpNames = map[string]bool{
	"bit_and": true, "bit_or": true, "bit_xor": true, "bit_not": true,
	"shift_left": true, "shift_right": true, "rotate_left": true, "rotate_right": true,
	"wrap_add": true, "wrap_sub": true, "wrap_mul": true,
	"bit": true, "set_bit": true, "clear_bit": true, "toggle_bit": true,
	"count_ones": true, "count_zeros": true,
	"count_leading_zeros": true, "count_trailing_zeros": true,
}

// ruleExportedReach walks the call graph from each `is exported` function
// of gw (R-16-CEXP-4/5/6, R-17-HW-12).
func (c *checker) ruleExportedReach(gw *parse.GatewayDecl) {
	own := map[*parse.FunctionDecl]bool{}
	var roots []*parse.FunctionDecl
	for _, m := range gw.Decls {
		if fd, ok := m.(*parse.FunctionDecl); ok {
			own[fd] = true
			if fd.ExportSym != "" && fd.Body != nil {
				roots = append(roots, fd)
			}
		}
	}
	if len(roots) == 0 {
		return
	}
	externs := map[parse.Node]bool{}
	for _, fn := range gw.Funcs {
		externs[fn] = true
	}
	seen := map[*parse.FunctionDecl]bool{}
	work := append([]*parse.FunctionDecl(nil), roots...)
	for len(work) > 0 {
		fd := work[0]
		work = work[1:]
		if seen[fd] {
			continue
		}
		seen[fd] = true
		w := astWalker{exprPred: func(e parse.Expr) bool {
			call, ok := e.(*parse.CallExpr)
			if !ok {
				return false
			}
			if next := c.exportedCallTarget(call, fd, own, externs); next != nil {
				work = append(work, next)
			}
			return false
		}}
		w.walkBlock(fd.Body)
	}
}

// exportedCallTarget classifies one call in code reachable from an
// exported function. It reports a forbidden call and returns the bodied
// same-gateway function the call reaches, if any.
func (c *checker) exportedCallTarget(call *parse.CallExpr, in *parse.FunctionDecl,
	own map[*parse.FunctionDecl]bool, externs map[parse.Node]bool) *parse.FunctionDecl {
	sym := c.cr.Overload[call]
	if sym == nil {
		sym = c.callTargetSym(call)
	}
	name := calleeName(call.Func)
	if sym != nil && sym.Kind == SymType {
		return nil // a conversion, `Hardware.Int32(x)`
	}
	if (name == "quotient" || name == "remainder") && c.isMathFunction(call) {
		c.ruleExportedDivisor(call, in, name)
		return nil
	}
	if sym == nil {
		// A Hardware operation is a compiler built-in; anything else
		// unresolved is not reachable code we can vouch for.
		if hardwareOpNames[name] {
			return nil
		}
		c.forbidExportedCall(call, in, name)
		return nil
	}
	switch d := sym.Decl.(type) {
	case *parse.ExternalFunction:
		if externs[d] || d.Lib != "" {
			return nil // an `is external` binding: this gateway's, or a foreign one
		}
		// another gateway's runtime-bound `is external` (Io.print_line,
		// no library): the runtime's Brava function, with its prologue,
		// is an ordinary Brava function to its caller
	case *parse.FunctionDecl:
		// A function of this gateway: a binding (external / intrinsic)
		// or a helper compiled under the discipline (R-16-CEXP-6). A
		// package's runtime-bound `is external` (Io.print_line) is an
		// ordinary Brava function to its caller.
		if own[d] {
			if d.Body != nil {
				return d
			}
			return nil
		}
	case nil:
		if hardwareOpNames[name] {
			return nil
		}
	default:
		if externs[sym.Decl] {
			return nil
		}
	}
	c.forbidExportedCall(call, in, name)
	return nil
}

func (c *checker) forbidExportedCall(call *parse.CallExpr, in *parse.FunctionDecl, name string) {
	c.errorf(call.Span, "E_TYPE",
		"%q, reachable from an `is exported` function, calls the ordinary Brava function %q: exported code may call only functions of its own gateway and `is external` bindings (R-16-CEXP-5)",
		in.Name.Name, name)
}

// isMathFunction reports a call to Math.quotient / Math.remainder,
// qualified or after `use Math`.
func (c *checker) isMathFunction(call *parse.CallExpr) bool {
	if m, ok := call.Func.(*parse.MemberExpr); ok {
		if id, ok := m.Object.(*parse.IdentExpr); ok && id.Name.Name == "Math" {
			return true
		}
	}
	sym := c.cr.Overload[call]
	if sym == nil {
		sym = c.callTargetSym(call)
	}
	return sym != nil && sym.Scope != nil && sym.Scope.Owner != nil &&
		declName(sym.Scope.Owner) == "Math"
}

func declName(n parse.Node) string {
	if p, ok := n.(*parse.PackageDecl); ok && len(p.Name) > 0 {
		return p.Name[len(p.Name)-1].Name
	}
	return ""
}

// ruleExportedDivisor: in `panics none` code a Hardware division needs a
// divisor proven non-zero (R-17-HW-12). The proof accepted here is a
// non-zero literal, or a conversion of one.
func (c *checker) ruleExportedDivisor(call *parse.CallExpr, in *parse.FunctionDecl, name string) {
	if len(call.Args) < 2 {
		return
	}
	if nonZeroLiteral(call.Args[1].Value) {
		return
	}
	c.errorf(parse.NodeSpan(call.Args[1].Value), "E_UNPROVEN",
		"Math.%s in %q, reachable from an `is exported` function, divides by a divisor not proven non-zero: exported code is `panics none`, so a zero divisor cannot panic there (R-17-HW-12, R-16-CEXP-2)",
		name, in.Name.Name)
}

func nonZeroLiteral(e parse.Expr) bool {
	switch x := e.(type) {
	case *parse.IntLiteral:
		return parseIntLit(x.Text) != 0
	case *parse.CallExpr:
		if len(x.Args) == 1 {
			return nonZeroLiteral(x.Args[0].Value)
		}
	}
	return false
}

// checkCallbackOwnership enforces single ownership of callback values
// (R-16-CB-11): a callback value is not sendable (it is not a channel's
// element nor the value of a send), it is handed to at most one task
// (one Task.start / Task.detach argument, as in the §16.4.1-16.4.3
// examples), and it is passed to at most one external function.
func (c *checker) checkCallbackOwnership() {
	var visitFn func(fd *parse.FunctionDecl)
	visitFn = func(fd *parse.FunctionDecl) {
		if fd == nil || fd.Body == nil {
			return
		}
		passed := map[*Symbol]bool{}
		handed := map[string]bool{}
		w := astWalker{exprPred: func(e parse.Expr) bool {
			call, ok := e.(*parse.CallExpr)
			if !ok {
				return false
			}
			name := calleeName(call.Func)
			if name == "channel" {
				// A channel of callback values: the element is not
				// sendable (R-16-CB-11, R-13-SEND-2).
				if elem := channelElem(c, c.cr.TypeOf[call]); elem != nil && elem.Callback != nil {
					c.errorf(call.Span, "E_TYPE",
						"a channel of callback values: a callback value is not sendable (R-16-CB-11, R-13-SEND-2)")
				}
			}
			taskCall := (name == "start" || name == "detach") && c.isTaskPackageCall(call)
			for i, a := range call.Args {
				ti := c.cr.TypeOf[a.Value]
				if ti == nil || ti.Callback == nil {
					continue
				}
				if taskCall {
					// Handing the callback to the one task that uses it is
					// the §16.4 pattern; a second hand-off shares it.
					// Keyed by the binding's name: one function body, and a
					// callback local is not redeclared within it.
					if id, ok := a.Value.(*parse.IdentExpr); ok {
						if handed[id.Name.Name] {
							c.errorf(parse.NodeSpan(a.Value), "E_TYPE",
								"callback value %q passed to a second Task.%s: a callback value is used by one Brava task and cannot be shared between tasks (R-16-CB-11)", id.Name.Name, name)
						}
						handed[id.Name.Name] = true
					}
					continue
				}
				if (name == "send" || name == "try_send") && i == 0 {
					// The callback is the channel being sent on (a pull
					// callback, §16.4.2), not the value sent.
					continue
				}
				if name == "send" || name == "try_send" {
					c.errorf(parse.NodeSpan(a.Value), "E_TYPE",
						"callback value sent on a channel: a callback value is not sendable and stays with one task (R-16-CB-11)")
					continue
				}
				if !c.isExternalCall(call) {
					continue
				}
				id, ok := a.Value.(*parse.IdentExpr)
				if !ok {
					continue
				}
				sym := c.cr.Refs[id]
				if sym == nil {
					continue
				}
				if passed[sym] {
					c.errorf(parse.NodeSpan(a.Value), "E_TYPE",
						"callback value %q passed to a second external function: a callback value is created, passed to one external function and used by one task (R-16-CB-11)",
						id.Name.Name)
				}
				passed[sym] = true
			}
			return false
		}}
		w.walkBlock(fd.Body)
	}
	var visit func(n parse.Node)
	visit = func(n parse.Node) {
		switch d := n.(type) {
		case *parse.PackageDecl:
			for _, m := range d.Decls {
				visit(m)
			}
		case *parse.ClassDecl:
			for _, m := range d.Public {
				visit(m)
			}
			for _, m := range d.Private {
				visit(m)
			}
		case *parse.GatewayDecl:
			for _, m := range d.Decls {
				visit(m)
			}
		case *parse.FunctionDecl:
			visitFn(d)
		}
	}
	for _, d := range c.file.Decls {
		visit(d)
	}
}

// channelElem returns the element type of a channel type — a callback's
// or `Channel(T)`'s — or nil.
func channelElem(c *checker, ti *TypeInfo) *TypeInfo {
	if ti == nil {
		return nil
	}
	if ti.Kind == TkChannel {
		return ti.Elem
	}
	if c.isChannelType(ti) && len(ti.Params) == 1 {
		return ti.Params[0]
	}
	return nil
}

// isTaskPackageCall reports a call to the Task package (`Task.start`).
func (c *checker) isTaskPackageCall(call *parse.CallExpr) bool {
	if m, ok := call.Func.(*parse.MemberExpr); ok {
		if id, ok := m.Object.(*parse.IdentExpr); ok && isTaskQual(id.Name.Name) {
			return true
		}
	}
	return false
}

// isExternalCall reports a call to a gateway's `is external` binding
// (a package's runtime-bound externals, such as Concurrent.receive, are
// ordinary Brava functions to their callers).
func (c *checker) isExternalCall(call *parse.CallExpr) bool {
	sym := c.cr.Overload[call]
	if sym == nil {
		sym = c.callTargetSym(call)
	}
	if sym == nil {
		return false
	}
	_, ok := sym.Decl.(*parse.ExternalFunction)
	return ok
}
