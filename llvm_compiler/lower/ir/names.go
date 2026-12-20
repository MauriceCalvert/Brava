package ir

import (
	"fmt"
	"strings"
)

// Mangle produces the LLVM symbol name for a Brava function. The
// canonical form is `@brava_<package>_<name>` where package is empty
// for top-level functions. Operator-name overloads use a fixed map.
//
// The language runtime's own functions link as `@brava_rt_<name>`: the
// lowerer passes `rt` as their package (lowerer.manglePkg, set by the
// --runtime-unit build), never by recognising a package name here, so a
// program package named `Runtime` mangles as `@brava_Runtime_<name>` like
// any other (finding #904).
func Mangle(pkg, name string) string {
	safe := mangleOpName(name)
	if pkg == "" {
		return "@brava_" + safe
	}
	return "@brava_" + pkg + "_" + safe
}

// MangleType mangles a Brava type name into an LLVM `%Name` form. The
// `%` prefix is the LLVM syntax for a local type name.
func MangleType(pkg, name string) string {
	if pkg == "" {
		return "%" + name
	}
	return "%" + pkg + "_" + name
}

// mangleOpName rewrites operator-like function names (`+`, `==`, `<>`,
// `&`, etc.) into LLVM-safe identifiers.
func mangleOpName(name string) string {
	if !hasOperatorChar(name) {
		return name
	}
	repl := map[string]string{
		"+": "op_plus", "-": "op_minus",
		"*": "op_mul", "/": "op_div",
		"**": "op_pow", "&": "op_amp",
		"==": "op_eq", "<>": "op_ne",
		"<": "op_lt", ">": "op_gt",
		"<=": "op_le", ">=": "op_ge",
	}
	if out, ok := repl[name]; ok {
		return out
	}
	var b strings.Builder
	b.WriteString("op_")
	for _, r := range name {
		fmt.Fprintf(&b, "%x", r)
	}
	return b.String()
}

func hasOperatorChar(name string) bool {
	for _, r := range name {
		if (r >= 'a' && r <= 'z') || (r >= 'A' && r <= 'Z') ||
			(r >= '0' && r <= '9') || r == '_' {
			continue
		}
		return true
	}
	return false
}
