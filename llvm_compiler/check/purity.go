package check

import "bravac/parse"

// computePurity runs the call-graph purity analysis over the checked
// file (R-00-PURITY-1, R-00-PURITY-5). A function is impure when it
// reaches an impure leaf transitively: an `is separate` slot, a gateway
// function, an impure built-in (send, receive, run, …), an Io call or an
// impure runtime-backed stdlib function (callImpureLeaf), or a call
// through a function value whose type says `impure` (R-11-FNTYPE-3).
//
// A call through a function-typed parameter of the function itself is a
// parametric edge (R-00-PURITY-5 item 1): effDeps records the parameter,
// and each call site substitutes the purity of the function it passes.
// As a value — and so in PurityOf — a function's parametric edges take
// the purity its parameter types declare, which bounds every function
// that may be passed (R-11-FNTYPE-2).
//
// An `is separate` slot is impure by its form (R-00-PURITY-3). Calls to
// functions the file does not declare count only through their leaf
// class; nested functions (§11.6) are summarised like any other.
func (c *checker) computePurity() {
	fds := fileFunctions(c.file)
	type pfact struct {
		leaf  bool
		sites []*parse.CallExpr
	}
	facts := make(map[*parse.FunctionDecl]*pfact, len(fds))
	imp := make(map[*parse.FunctionDecl]bool, len(fds))
	deps := make(map[*parse.FunctionDecl]map[int]bool, len(fds))
	rels := make(map[*parse.FunctionDecl][]*parse.FunctionDecl, len(fds))
	for _, fd := range fds {
		pf := &pfact{leaf: fd.IsSeparate}
		deps[fd] = map[int]bool{}
		if fd.Body != nil {
			w := astWalker{stmtPred: func(st parse.Stmt) bool {
				rels[fd] = append(rels[fd], c.iterAdvanceDecls(st)...)
				for _, it := range c.advancedIterTypes(st) {
					if it.FnImpure {
						pf.leaf = true
					}
				}
				return false
			}, exprPred: func(e parse.Expr) bool {
				if me, ok := e.(*parse.MemberExpr); ok {
					// R-15-INFO-3: `utc_microseconds` (the platform clock)
					// and `stack` (the dynamic call chain) of a PanicInfo
					// are impure reads (finding #1293).
					if n := me.Member.Name; n == "utc_microseconds" || n == "stack" {
						if ot := c.cr.TypeOf[me.Object]; ot != nil && ot == typePanicInfo {
							pf.leaf = true
						}
					}
					return false
				}
				call, ok := e.(*parse.CallExpr)
				if !ok {
					return false
				}
				if c.callImpureLeaf(call) {
					pf.leaf = true
				}
				// advancing an iterable whose type states `impure`
				// (R-06-ITER-EFFECT-1)
				for _, it := range c.advancedIterTypes(call) {
					if it.FnImpure {
						pf.leaf = true
					}
				}
				if i := c.ownParamCalled(fd, call); i >= 0 {
					deps[fd][i] = true
				} else if vt := c.valueCallType(call); vt != nil {
					if vt.FnImpure {
						pf.leaf = true
					}
				} else {
					pf.sites = append(pf.sites, call)
				}
				return false
			}}
			w.walkBlock(fd.Body)
		}
		facts[fd] = pf
		imp[fd] = pf.leaf
		if fd.Body != nil {
			// The end of a `with` calls the binding's `release` (R-15-WITH-13):
			// an edge of the effect graph like any call (finding #1314).
			rels[fd] = append(rels[fd], c.withReleasesInBlock(fd.Body)...)
		}
	}
	summarised := func(fd *parse.FunctionDecl) bool { _, ok := facts[fd]; return ok }
	// valueImpure: fd as a value, its parametric edges bounded by its
	// parameter types.
	valueImpure := func(fd *parse.FunctionDecl) bool {
		if imp[fd] {
			return true
		}
		for i := range deps[fd] {
			if pt := c.paramFuncType(fd, i); pt == nil || pt.FnImpure {
				return true
			}
		}
		return false
	}
	for iter := 0; iter <= len(fds)+1; iter++ {
		changed := false
		for _, fd := range fds {
			for _, g := range rels[fd] {
				if valueImpure(g) && !imp[fd] {
					imp[fd], changed = true, true
				}
			}
			for _, call := range facts[fd].sites {
				g := c.siteCallee(call)
				if g == nil {
					continue
				}
				if _, ok := facts[g]; !ok {
					continue
				}
				if imp[g] && !imp[fd] {
					imp[fd], changed = true, true
				}
				for i := range deps[g] {
					arg := c.argForParam(call, g, i)
					switch {
					case arg == nil:
						if pt := c.paramFuncType(g, i); (pt == nil || pt.FnImpure) && !imp[fd] {
							imp[fd], changed = true, true
						}
					case c.argOwnParam(fd, arg) >= 0:
						if j := c.argOwnParam(fd, arg); !deps[fd][j] {
							deps[fd][j], changed = true, true
						}
					default:
						if c.argImpure(arg, summarised, valueImpure) && !imp[fd] {
							imp[fd], changed = true, true
						}
					}
				}
			}
		}
		if !changed {
			break
		}
	}
	for _, fd := range fds {
		c.cr.PurityOf[fd] = !valueImpure(fd)
	}
}

// argOwnParam returns the index of fd's parameter an argument expression
// names, or -1.
func (c *checker) argOwnParam(fd *parse.FunctionDecl, arg parse.Expr) int {
	id, ok := arg.(*parse.IdentExpr)
	if !ok {
		return -1
	}
	sym := c.cr.Refs[id]
	if sym == nil || sym.Kind != SymParameter || sym.Decl != parse.Node(fd) {
		return -1
	}
	return paramIndex(fd, id.Name.Name)
}

// argImpure reports whether a function-valued argument is impure: a
// named function by its summary (or leaf class), any other value by its
// declared type.
func (c *checker) argImpure(arg parse.Expr, summarised func(*parse.FunctionDecl) bool, valueImpure func(*parse.FunctionDecl) bool) bool {
	if sym := c.namedFunction(arg); sym != nil {
		if fd, ok := sym.Decl.(*parse.FunctionDecl); ok {
			if summarised(fd) {
				return valueImpure(fd)
			}
		}
		return symbolImpureLeaf(sym)
	}
	if ti := c.cr.TypeOf[arg]; ti != nil && ti.Kind == TkFunc {
		return ti.FnImpure
	}
	return false
}

// impureNames lists the built-in functions that perform side effects.
// A function transitively calling one of these is classified impure.
var impureNames = map[string]bool{
	"send":    true,
	"receive": true,
	"respond": true,
}

// IoCallee reports the Io console function a call targets: the qualified
// `Io.f(...)` form (the object resolves to the Io package) or the bare
// `f(...)` form made visible by `use Io` (the callee resolves to a
// function declared in the Io package file). Io's functions are
// `is external` — console I/O backed by the runtime — so every Io call is
// impure, and the lowerer routes it straight to its runtime helper.
func IoCallee(call *parse.CallExpr, cr *CheckResult) (string, bool) {
	switch fn := call.Func.(type) {
	case *parse.MemberExpr:
		obj, ok := fn.Object.(*parse.IdentExpr)
		if !ok {
			return "", false
		}
		sym := cr.Refs[obj]
		if sym == nil || (sym.Kind != SymPackage && sym.Kind != SymGateway) {
			return "", false
		}
		name := sym.Name
		if name == "" {
			name = obj.Name.Name
		}
		if name != "Io" {
			return "", false
		}
		return fn.Member.Name, true
	case *parse.IdentExpr:
		sym := cr.Refs[fn]
		if sym == nil || sym.Kind != SymFunction || !isIoMember(sym) {
			return "", false
		}
		return fn.Name.Name, true
	}
	return "", false
}

// isIoMember reports whether sym comes from the imported Io namespace or
// from a same-unit Io declaration. Gateway externals have no File pointer.
func isIoMember(sym *Symbol) bool {
	return IsUnitMember(sym, "Io")
}

// IsUnitMember reports whether sym belongs directly to a named package or gateway.
func IsUnitMember(sym *Symbol, name string) bool {
	if IsPackageMember(sym, name) {
		return true
	}
	if sym == nil || sym.Scope == nil {
		return false
	}
	if gw, ok := sym.Scope.Owner.(*parse.GatewayDecl); ok {
		return len(gw.Name) == 1 && gw.Name[0].Name == name
	}
	if parent := sym.Scope.Parent; parent != nil {
		gateway := parent.Lookup(name)
		return gateway != nil && gateway.Imported && gateway.Members == sym.Scope
	}
	return false
}

// StringOpsLineEndings is the text of StringOps' line endings (R-03-CONTROL-2;
// NEWLINE as the lowering folds it, LF): static Strings the lowering folds a
// reference to, and the proof layer's translation reads as a literal
// (finding #2292).
var StringOpsLineEndings = map[string]string{"CRLF": "\r\n", "NEWLINE": "\n"}

// IsPackageMember reports whether sym is declared directly inside the
// single-segment package `pkg` (a stdlib package, or a same-named package
// in the user's file).
func IsPackageMember(sym *Symbol, pkg string) bool {
	if sym == nil || sym.File == nil || sym.Decl == nil {
		return false
	}
	for _, d := range sym.File.Decls {
		pd, ok := d.(*parse.PackageDecl)
		if !ok || len(pd.Name) != 1 || pd.Name[0].Name != pkg {
			continue
		}
		for _, m := range pd.Decls {
			if m == sym.Decl {
				return true
			}
		}
	}
	return false
}

// ioConsoleNames are the Io package's console functions. A bare call to
// one of them without `use Io` is unresolved; the resolver names the
// package in its diagnostic.
var ioConsoleNames = map[string]bool{
	"print":            true,
	"print_line":       true,
	"print_error":      true,
	"print_error_line": true,
	"read_line":        true,
	"read_char":        true,
	"has_input":        true,
}
