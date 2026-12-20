package check

import "bravac/parse"

// privilegedIntrinsicPackages lists the v1 closed family of packages
// whose code may invoke the per-task-slot intrinsics. The list
// mirrors `lower/intrinsic_privileged.go` (which gates the
// `method_address` and `Panic.register*` family on the same allow-
// list) and the spec table in
// `docs/notes/compiler_notes_20_runtime_slots.md` §3.
var privilegedIntrinsicPackages = map[string]bool{
	"Panic":   true,
	"Locale":  true,
	"Random":  true,
	"Logging": true,
	"Tracing": true,
}

// privilegedIntrinsicNames lists the intrinsic identifiers whose
// callers must be inside `privilegedIntrinsicPackages`. The check
// fires on bare-name calls (e.g. `task_slot_get(SLOT_PANIC)`),
// the form a privileged-package implementation would use after
// `use Panic` (or being itself the Panic package).
//
// `method_address` is included per R-06-INTRINSIC-2: it "cannot
// appear in user code" — the only legitimate user surface is the
// transitive exercise through `Panic.register` (R-15-REG-1), which
// captures a sink method pointer *inside* the privileged Panic
// package. A bare `method_address(f)` from a non-privileged unit
// must be rejected at check time (E_PRIVILEGED_INTRINSIC) rather
// than folding to a null/zero pointer at lowering: the lowerer's
// `lowerMethodAddress` already guards on the same allowlist, so
// without this checker gate the call type-checks and then silently
// folds (the #289 lowering-fold class).
var privilegedIntrinsicNames = map[string]bool{
	"task_slot_get":  true,
	"task_slot_set":  true,
	"method_address": true,
}

// checkPrivilegedIntrinsics enforces the privileged-package gate
// on `task_slot_get` / `task_slot_set` calls: each call site's
// enclosing package must be a member of
// `privilegedIntrinsicPackages`. Outside the allow-list the call
// is rejected with E_PRIVILEGED_INTRINSIC.
//
// The slot-literal sub-check (slot argument must be a literal
// SlotId constant equal to the calling package's owned slot per
// notes §3) lands in child finding #136 alongside the
// BuildManifest slot-id table; this pass establishes the
// privileged-package allowlist gate that #136's check builds on.
//
// Closes finding #135 (finding #73 child A).
func (c *checker) checkPrivilegedIntrinsics() {
	var visit func(n parse.Node, pkgName string)
	visit = func(n parse.Node, pkgName string) {
		switch d := n.(type) {
		case *parse.PackageDecl:
			inner := pkgName
			if len(d.Name) > 0 {
				inner = d.Name[len(d.Name)-1].Name
			}
			for _, m := range d.Decls {
				visit(m, inner)
			}
		case *parse.FunctionDecl:
			c.scanFunctionForPrivilegedCalls(d, pkgName)
		case *parse.ClassDecl:
			for _, m := range d.Public {
				visit(m, pkgName)
			}
			for _, m := range d.Private {
				visit(m, pkgName)
			}
		}
	}
	for _, d := range c.file.Decls {
		visit(d, "")
	}
}

// scanFunctionForPrivilegedCalls walks fn's body, emitting
// E_PRIVILEGED_INTRINSIC on every call to task_slot_get /
// task_slot_set whose enclosing package is not in the
// privileged-package allowlist.
func (c *checker) scanFunctionForPrivilegedCalls(fn *parse.FunctionDecl, pkgName string) {
	if fn == nil || fn.Body == nil {
		return
	}
	w := astWalker{
		exprPred: func(e parse.Expr) bool {
			call, ok := e.(*parse.CallExpr)
			if !ok {
				return false
			}
			name := c.privilegedIntrinsicCalleeName(call)
			if name == "" {
				return false
			}
			if !privilegedIntrinsicPackages[pkgName] {
				c.errorf(call.Span, "E_PRIVILEGED_INTRINSIC",
					"%q is a privileged intrinsic; only the v1 family (Panic / Locale / Random / Logging / Tracing) may call it (task slots: compiler_notes_20_runtime_slots.md §3; method_address: §15.9 / R-06-INTRINSIC-2); package %q is not in the allowlist",
					name, displayPackageName(pkgName))
			}
			return false
		},
	}
	w.walkBlock(fn.Body)
}

// privilegedIntrinsicCalleeName returns the bare callee name when
// call's callee is one of the privileged intrinsics, or "" otherwise.
// A user-defined function shadowing the intrinsic name (`function
// task_slot_get(...) is ...`) is exempted — the resolver binds it
// to a SymFunction with a non-nil Decl; the intrinsic family has
// no resolver binding (it falls through via
// isIntrinsicallyResolvedIdent).
func (c *checker) privilegedIntrinsicCalleeName(call *parse.CallExpr) string {
	id, ok := call.Func.(*parse.IdentExpr)
	if !ok {
		return ""
	}
	if !privilegedIntrinsicNames[id.Name.Name] {
		return ""
	}
	if sym, ok := c.cr.Refs[id]; ok && sym != nil && sym.Decl != nil {
		return ""
	}
	return id.Name.Name
}

// displayPackageName renders an empty package name (program-unit
// file with no `package X is ...` wrapper) as `<program-unit>` for
// the diagnostic message. A non-empty name passes through.
func displayPackageName(p string) string {
	if p == "" {
		return "<program-unit>"
	}
	return p
}
