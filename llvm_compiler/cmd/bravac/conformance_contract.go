package main

import (
	"fmt"
	"strings"

	"bravac/check"
	"bravac/diag"
	"bravac/parse"
)

// findCompiledFile returns the compiled unit whose package is pkg.
func findCompiledFile(ctx *compileContext, pkg *parse.Package) *compiledFile {
	for _, cf := range ctx.compiledFiles {
		if cf != nil && cf.pkg == pkg {
			return cf
		}
	}
	return nil
}

// funcSig returns the resolved parameter and result types of fd.
func funcSig(cr *check.CheckResult, fd *parse.FunctionDecl) (params, returns []*check.TypeInfo, ok bool) {
	if cr == nil {
		return nil, nil, false
	}
	sym := cr.Symbols[fd]
	if sym == nil || sym.Type == nil || sym.Type.Kind != check.TkFunc {
		return nil, nil, false
	}
	return sym.Type.Params, sym.Type.Returns, true
}

// sameResolvedType reports whether a and b are the same type: the same
// declaration for a nominal type (a provider's private `Level` is a
// different type from the slot's `Level`, R-12-IMPL-2, finding #1324),
// the same structure for an unnamed one.
func sameResolvedType(a, b *check.TypeInfo) bool {
	if a == b {
		return true
	}
	if a == nil || b == nil || a.Kind != b.Kind {
		return false
	}
	if check.IsText(a) || check.IsText(b) {
		return check.IsText(a) && check.IsText(b) && a.BoundedCap == b.BoundedCap
	}
	switch a.Kind {
	case check.TkRange:
		if a.Named || b.Named {
			return false
		}
		return a.Low == b.Low && a.High == b.High && a.BoundsExact == b.BoundsExact &&
			sameResolvedType(a.Parent, b.Parent)
	case check.TkRef, check.TkSequence, check.TkSet, check.TkChannel:
		return a.BoundedCap == b.BoundedCap && sameResolvedType(a.Elem, b.Elem)
	case check.TkCollection:
		return a.BoundedCap == b.BoundedCap && sameResolvedType(a.Key, b.Key) &&
			sameResolvedType(a.Value, b.Value)
	case check.TkFunc:
		if len(a.Params) != len(b.Params) || len(a.Returns) != len(b.Returns) ||
			a.FnImpure != b.FnImpure || a.FnPanicsAny != b.FnPanicsAny ||
			!sameNameSet(a.FnPanics, b.FnPanics) {
			return false
		}
		for i := range a.Params {
			if !sameResolvedType(a.Params[i], b.Params[i]) {
				return false
			}
		}
		for i := range a.Returns {
			if !sameResolvedType(a.Returns[i], b.Returns[i]) {
				return false
			}
		}
		return true
	case check.TkGroup, check.TkClass, check.TkUnion, check.TkContract:
		// A generic instance (`Result(Zone, String)`) is a clone each
		// package's checker makes of the library's generic: the same
		// type when it is an instance of the same-named generic and
		// every component type is the same (the bases are per-checker
		// copies, so pointer equality of InstanceOf is not the test).
		if a.InstanceOf != nil && b.InstanceOf != nil &&
			a.GenericName != "" && a.GenericName == b.GenericName {
			if a.Kind == check.TkContract {
				// Result(T, E) and kin: the instance's type arguments.
				if len(a.Params) != len(b.Params) {
					return false
				}
				for i := range a.Params {
					if !sameResolvedType(a.Params[i], b.Params[i]) {
						return false
					}
				}
				return true
			}
			return sameInstanceShape(a, b)
		}
		return false // nominal: distinct declarations (pointer inequality)
	case check.TkEnum, check.TkTypeParam:
		return false // nominal: distinct declarations (pointer inequality)
	}
	// Scalars without a declaration of their own (Boolean, Byte, ...).
	n1, ok1 := check.BuiltinTypeName(a)
	n2, ok2 := check.BuiltinTypeName(b)
	return ok1 && ok2 && n1 == n2
}

func sameNameSet(a, b []string) bool {
	m := map[string]bool{}
	for _, s := range a {
		m[s] = true
	}
	n := map[string]bool{}
	for _, s := range b {
		n[s] = true
	}
	if len(m) != len(n) {
		return false
	}
	for s := range m {
		if !n[s] {
			return false
		}
	}
	return true
}

func clausesKey(fd *parse.FunctionDecl, es []parse.Expr) string {
	parts := make([]string, len(es))
	for i, e := range es {
		parts[i] = check.ClauseKey(fd, e)
	}
	return strings.Join(parts, " && ")
}

// slotContractDiags compares an implementing function with its slot on
// everything R-12-IMPL-2 matches beyond the name: resolved parameter and
// result type identity, parameter modes (R-00-MUTABLE-15), and the
// `require` and `ensure` clauses (findings #1322-#1324). Callback
// effects are part of the rendered function-type shape.
func slotContractDiags(slot, impl *parse.FunctionDecl, slotCR, implCR *check.CheckResult, consumerName string) []diag.Diagnostic {
	mk := func(format string, args ...any) diag.Diagnostic {
		return diag.Diagnostic{
			Span: impl.Span, Severity: diag.Error, Code: "E_SEPARATE_MISMATCH",
			Message: fmt.Sprintf(format, args...),
		}
	}
	var out []diag.Diagnostic
	if len(slot.Params) == len(impl.Params) {
		for i := range slot.Params {
			if slot.Params[i].Mutable != impl.Params[i].Mutable {
				out = append(out, mk(
					"provider function %s takes parameter %q with a different mode than the `is separate` slot in %s "+
						"(`mutable` must match; R-12-IMPL-2, R-00-MUTABLE-15)",
					funcDisplay(impl), impl.Params[i].Name.Name, consumerName))
			}
		}
	}
	sp, sr, ok1 := funcSig(slotCR, slot)
	ip, ir, ok2 := funcSig(implCR, impl)
	if ok1 && ok2 {
		same := len(sp) == len(ip) && len(sr) == len(ir)
		for i := 0; same && i < len(sp); i++ {
			same = sameResolvedType(sp[i], ip[i])
		}
		for i := 0; same && i < len(sr); i++ {
			same = sameResolvedType(sr[i], ir[i])
		}
		if !same {
			out = append(out, mk(
				"provider function %s uses types that are not the very types of the `is separate` slot in %s "+
					"(a type of the same name declared in the provider is a different type; R-12-IMPL-2)",
				funcDisplay(impl), consumerName))
		}
	}
	if clausesKey(slot, slot.Requires) != clausesKey(impl, impl.Requires) {
		out = append(out, mk(
			"provider function %s does not restate the `require` clauses of its `is separate` slot in %s "+
				"exactly (R-12-IMPL-2)", funcDisplay(impl), consumerName))
	}
	if clausesKey(slot, slot.Ensures) != clausesKey(impl, impl.Ensures) {
		out = append(out, mk(
			"provider function %s does not restate the `ensure` clauses of its `is separate` slot in %s "+
				"exactly (R-12-IMPL-2, R-11-ENSURE-6)", funcDisplay(impl), consumerName))
	}
	return out
}

// sameInstanceShape compares the cases and fields of two instances of one
// generic base component by component.
func sameInstanceShape(a, b *check.TypeInfo) bool {
	if len(a.Cases) != len(b.Cases) || len(a.Fields) != len(b.Fields) {
		return false
	}
	for i := range a.Cases {
		ca, cb := a.Cases[i], b.Cases[i]
		if ca.Name != cb.Name || ca.Member != cb.Member || len(ca.Fields) != len(cb.Fields) ||
			(ca.Type == nil) != (cb.Type == nil) ||
			(ca.Type != nil && !sameResolvedType(ca.Type, cb.Type)) {
			return false
		}
		for j := range ca.Fields {
			if ca.Fields[j].Name != cb.Fields[j].Name ||
				!sameResolvedType(ca.Fields[j].Type, cb.Fields[j].Type) {
				return false
			}
		}
	}
	for i := range a.Fields {
		if a.Fields[i].Name != b.Fields[i].Name ||
			!sameResolvedType(a.Fields[i].Type, b.Fields[i].Type) {
			return false
		}
	}
	return true
}
