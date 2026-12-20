package check

import (
	"strings"

	"bravac/parse"
)

// RuntimeProvides reports whether the Brava runtime defines the symbol
// sym (`brava_rt_<name>`). The lowerer, which owns the runtime's symbol
// table, installs it; nil leaves R-16-CIF-10 unchecked.
var RuntimeProvides func(sym string) bool

// ruleShortExternalProvided enforces R-16-CIF-10 / E_EXTERNAL_UNPROVIDED:
// the short form `is external` binds the runtime symbol
// `brava_rt_<name>` (R-16-CIF-3), so outside the standard library it must
// name a function the runtime defines. A device the runtime does not
// drive is reached with the full form (`is external "lib" "sym"`) or
// through an `is separate` slot whose provider the build binds (§12.14).
func (c *checker) ruleShortExternalProvided(gw *parse.GatewayDecl) {
	if c.isStdlib || RuntimeProvides == nil {
		return
	}
	external := map[string]bool{} // the short-form `is external` names
	for _, d := range gw.Decls {
		if fd, ok := d.(*parse.FunctionDecl); ok && fd.IsExternal && fd.IntrinsicName == "" {
			external[fd.Name.Name] = true
		}
	}
	for _, fn := range gw.Funcs {
		if fn == nil || fn.Lib != "" || fn.Sym != "" || !external[fn.Name.Name] {
			continue
		}
		sym := fn.Name.Name
		if !strings.HasPrefix(sym, "brava_rt_") {
			sym = "brava_rt_" + sym
		}
		if !RuntimeProvides(sym) {
			c.errorf(fn.Name.Span, "E_EXTERNAL_UNPROVIDED",
				"short-form external %q binds the runtime symbol %s, which the Brava runtime does not define (R-16-CIF-10); bind a library with `is external \"lib\" \"symbol\"`, or declare the operation `is separate` in a package and bind a provider in the build manifest (§12.14)",
				fn.Name.Name, sym)
		}
	}
}

// Foreign `is external "lib" "sym"` signatures in a gateway (finding #421).
//
//   - R-16-CIF-7 (E_TYPE): String, List, Set and Map are runtime-managed
//     and have no C equivalent; use Hardware.Pointer plus a Hardware
//     integer and convert in the wrapping package.
//   - R-16-CIF-8 (E_TYPE): Integral has no fixed representation; use a
//     Hardware integer type at the boundary.
//   - R-16-EXT-4 (E_FOREIGN_MEMORY_API): the symbol is no platform memory
//     API and no dynamic resolver (foreign_memory.go), whatever the library
//     and whatever the binding is called.
//   - R-16-EXT-3 (E_EXTERNAL_NOT_TOTAL): every parameter and result type
//     is total — every bit pattern of its representation is a legal
//     value. A narrower range, an enumeration or a union is rejected.
//
// The full empty-provider runtime binding keeps its Brava-typed
// signature. Runtime source also names a few compiler-internal symbols.
func (c *checker) ruleExternalSignatures(gw *parse.GatewayDecl) {
	for _, fn := range gw.Funcs {
		if fn == nil {
			continue
		}
		if fn.Lib == "" {
			if fn.Sym != "" && !c.inRuntimeUnit() && !strings.HasPrefix(fn.Sym, "brava_rt_") {
				c.errorf(fn.Name.Span, "E_HOST_BINDING",
					"external %q names %q without a host provider; an empty provider names an entry in the Brava runtime (R-16-CIF-1, R-16-CIF-3)",
					fn.Name.Name, fn.Sym)
			}
			continue
		}
		target := c.cr.TargetTriple
		if c.inRuntimeUnit() {
			// The private runtime declares Windows and Linux bindings in
			// one source package; target selection happens during lowering.
			target = ""
		}
		if api, bad := ForeignMemoryAPI(fn.Sym); bad && !c.inRuntimeUnit() {
			c.errorf(fn.Name.Span, "E_FOREIGN_MEMORY_API",
				"external %q binds %q (%s), a platform memory API; the Store is the only way memory comes from the platform (R-16-EXT-4)",
				fn.Name.Name, fn.Sym, api)
		} else if !AllowedHostBinding(target, fn.Lib, fn.Sym) {
			c.errorf(fn.Name.Span, "E_HOST_BINDING",
				"external %q binds %q from %q, which is not a permitted host interface for target %q (R-16-CIF-1)",
				fn.Name.Name, fn.Sym, fn.Lib, target)
		}
		var sig *TypeInfo
		if sym := c.cr.Symbols[fn]; sym != nil {
			sig = sym.Type
		}
		for i, p := range fn.Params {
			var ti *TypeInfo
			if sig != nil && i < len(sig.Params) {
				ti = sig.Params[i]
			}
			c.checkExternalSigType(fn, p.Typ, ti, "parameter "+p.Name.Name)
		}
		for i, r := range fn.Returns {
			var ti *TypeInfo
			if sig != nil && i < len(sig.Returns) {
				ti = sig.Returns[i]
			}
			c.checkExternalSigType(fn, r, ti, "result")
		}
	}
}

func (c *checker) checkExternalSigType(fn *parse.ExternalFunction, te parse.TypeExpr, ti *TypeInfo, what string) {
	if rt, isRef := te.(*parse.RefType); isRef && !c.inRuntimeUnit() {
		// An optional `@T` is the inline option `{i1, T}` or a counted
		// reference, neither a C type (finding #1005: a foreign address
		// is a Hardware.Pointer, R-16-EXT-3's list). A compiler-private
		// unit's `@Byte` is the raw address (TypeInfo.RawAddress).
		c.errorf(parse.NodeSpan(rt), "E_EXTERNAL_NOT_TOTAL",
			"%s of external %q is the optional @%s, which is not a C type (R-16-EXT-3); pass a foreign address as Hardware.Pointer and test it in the gateway",
			what, fn.Name.Name, typeExprText(rt.Elem))
		return
	}
	nt, ok := te.(*parse.NamedType)
	if !ok || len(nt.Name) == 0 {
		return
	}
	last := nt.Name[len(nt.Name)-1].Name
	if len(nt.Name) == 1 && (last == "Integral" || last == "UniversalInteger") {
		c.errorf(nt.Name[0].Span, "E_TYPE",
			"%s of external %q is Integral, which has no fixed C representation (R-16-CIF-8); use a Hardware integer type such as Hardware.Int64",
			what, fn.Name.Name)
		return
	}
	if ti == nil || ti.Kind == TkBad {
		ti = c.lookupTypeExprName(te)
	}
	if ti == nil || ti.Kind == TkBad {
		return
	}
	if path, found := externalBooleanPath(ti, map[*TypeInfo]bool{}); found {
		if path != "" {
			what += " member " + path
		}
		c.errorf(nt.Name[0].Span, "E_EXTERNAL_NOT_TOTAL",
			"%s of external %q is Boolean, which has no foreign ABI representation (R-16-EXT-3); use the Hardware type required by the ABI and convert inside the gateway",
			what, fn.Name.Name)
		return
	}
	switch ti.Kind {
	case TkSequence, TkSet, TkCollection:
		c.errorf(nt.Name[0].Span, "E_TYPE",
			"%s of external %q is the runtime-managed type %s, which has no C equivalent (R-16-CIF-7); pass Hardware.Pointer and a Hardware integer length",
			what, fn.Name.Name, last)
	case TkEnum, TkUnion:
		c.errorf(nt.Name[0].Span, "E_EXTERNAL_NOT_TOTAL",
			"%s of external %q has type %s, which not every bit pattern inhabits (R-16-EXT-3); use a Hardware type and narrow with %s'try in the wrapping package",
			what, fn.Name.Name, last, last)
	case TkRange:
		if ti.HwBits == 0 {
			c.errorf(nt.Name[0].Span, "E_EXTERNAL_NOT_TOTAL",
				"%s of external %q has the range type %s, which not every bit pattern inhabits (R-16-EXT-3); use a Hardware integer type and narrow with %s'try in the wrapping package",
				what, fn.Name.Name, last, last)
		}
	}
}

// externalBooleanPath returns the first Boolean in a signature type, including
// nested group members. Pointers do not pass the pointed-to value by value.
func externalBooleanPath(ti *TypeInfo, visited map[*TypeInfo]bool) (string, bool) {
	if ti == nil || visited[ti] {
		return "", false
	}
	if ti.Kind == TkBoolean {
		return "", true
	}
	if ti.Kind != TkGroup {
		return "", false
	}
	visited[ti] = true
	for _, field := range ti.Fields {
		if suffix, found := externalBooleanPath(field.Type, visited); found {
			if suffix == "" {
				return field.Name, true
			}
			return field.Name + "." + suffix, true
		}
	}
	return "", false
}
