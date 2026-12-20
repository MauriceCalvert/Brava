package check

import (
	"strings"

	"bravac/parse"
)

// ruleIdentCase enforces R-01-IDENT_CASE-7 at any name-defining site
// that is NOT a type name (variables, parameters, fields, functions,
// constants). Every name of two or more letters belongs to one of three
// categories, read from its letters alone (Brava §1.1, decision
// "mixed-case type names and name skeletons", 2026-10-28):
//
//   - no uppercase letter             — variable, function, parameter
//   - no lowercase letter             — constant
//   - MixedCase: uppercase initial, a lowercase letter, no underscore
//     — type-category name (HalfWayPoint, HTTPServer, D435Camera)
//
// A name that fits none (`myVector`, `Half_way_point`) is rejected with
// E_LEX_CASE. Digits never affect classification.
func (c *checker) ruleIdentCase(name parse.Ident) {
	switch classifyIdent(name.Name) {
	case classInvalid:
		c.errorf(name.Span, "E_LEX_CASE",
			"identifier %q fits no Brava name category (%s; R-01-IDENT_CASE-7)",
			name.Name, caseCategoriesHint)
		return
	}
	c.ruleUnderscoreHygiene(name)
}

// caseCategoriesHint names the three categories for E_LEX_CASE messages.
const caseCategoriesHint = "use lowercase for variables and functions, UPPER_CASE for constants, " +
	"or MixedCase with no underscore for types (`HalfWayPoint`)"

// ruleUnderscoreHygiene enforces R-01-UNDERSCORE-1 (finding #430): in
// variable, function and constant names an underscore appears only
// singly, between two letters or digits — `_x`, `x_` and `half__way` are
// rejected. `_` alone is the discard sink. The compiler-private runtime
// package is exempt (its helpers mirror C/LLVM symbol names).
func (c *checker) ruleUnderscoreHygiene(name parse.Ident) {
	n := name.Name
	if n == "_" || n == "" || !badUnderscores(n) || c.inRuntimeUnit() {
		return
	}
	c.errorf(name.Span, "E_LEX_CASE",
		"name %q: an underscore may appear only singly, between two letters or digits (R-01-UNDERSCORE-1)",
		n)
}

// badUnderscores reports a leading, trailing or doubled underscore.
func badUnderscores(n string) bool {
	if !isIdentLike(n) {
		return false // operator names such as "+" or "[]="
	}
	return n[0] == '_' || n[len(n)-1] == '_' || strings.Contains(n, "__")
}

func isIdentLike(n string) bool {
	for i := 0; i < len(n); i++ {
		ch := n[i]
		if !(ch == '_' || ch >= '0' && ch <= '9' || ch >= 'a' && ch <= 'z' || ch >= 'A' && ch <= 'Z') {
			return false
		}
	}
	return true
}

// ruleIdentTypeCase enforces R-01-IDENT_CASE-7/-8 at a type-category
// name site (type, class, group, contract, package, gateway, union
// variant, enumeration literal). A name that fits no category is
// rejected (R-01-IDENT_CASE-7), as is a name with no lowercase letter
// (`D435`, `UI`): it is a constant (R-01-IDENT_CASE-8).
func (c *checker) ruleIdentTypeCase(name parse.Ident) {
	switch classifyIdent(name.Name) {
	case classInvalid:
		c.errorf(name.Span, "E_LEX_CASE",
			"type name %q must be MixedCase: an uppercase initial, a lowercase letter and no underscore (`HalfWayPoint`, `HTTPServer`; R-01-IDENT_CASE-7)",
			name.Name)
	case classUpper:
		c.errorf(name.Span, "E_LEX_CASE",
			"type name %q has no lowercase letter, so it is a constant; type names are MixedCase (R-01-IDENT_CASE-8)",
			name.Name)
	}
}

const (
	classLower   = iota // no uppercase letter: variable, function, parameter
	classMixed          // MixedCase: type-category name
	classUpper          // no lowercase letter: constant (or a type parameter)
	classInvalid        // none of the above — reject
)

// classifyIdent returns the Brava name category of name (R-01-IDENT_CASE-
// 1/-2/-10/-11), decided by its letters only. Names with no letters at all
// (digits + underscores) classify as classLower so they don't trip the
// rule. Operator names ("+", "[]=") have no letters either.
func classifyIdent(name string) int {
	upper, lower := 0, 0
	firstLetterUpper := false
	sawFirst := false
	for i := 0; i < len(name); i++ {
		c := name[i]
		isUp := c >= 'A' && c <= 'Z'
		isLo := c >= 'a' && c <= 'z'
		if isUp {
			upper++
		}
		if isLo {
			lower++
		}
		if (isUp || isLo) && !sawFirst {
			sawFirst = true
			firstLetterUpper = isUp
		}
	}
	switch {
	case upper == 0:
		return classLower
	case lower == 0:
		return classUpper
	case firstLetterUpper && name[0] >= 'A' && name[0] <= 'Z' && !strings.Contains(name, "_"):
		return classMixed
	default:
		return classInvalid
	}
}

// ruleTypeParamNames enforces R-01-IDENT_CASE-13 (finding #430): a type
// parameter is a single capital letter (`group Box(T)`), and never `I`
// or `O`, which read as 1 and 0 (R-01-SHORT_NAME-2).
func (c *checker) ruleTypeParamNames(params []parse.TypeParam) {
	for _, tp := range params {
		n := tp.Name.Name
		switch {
		case len(n) != 1 || n[0] < 'A' || n[0] > 'Z':
			c.errorf(tp.Name.Span, "E_LEX_CASE",
				"type parameter %q must be a single capital letter (`T`, `K`, `V`, `E`; R-01-IDENT_CASE-13)", n)
		case n == "I" || n == "O":
			c.errorf(tp.Name.Span, "E_NAME_SINGLE_CHARACTER",
				"%q is never a legal name: it reads as 1 or 0 (R-01-SHORT_NAME-2)", n)
		}
	}
}

// ruleSingleCharName enforces R-01-SHORT_NAME-1 (finding #457): a
// single-character name is a `for` variable or a function parameter (a
// lowercase letter) or a type parameter (a capital). A local, field,
// constant or function of one character is E_NAME_SINGLE_CHARACTER, and
// `l`, `I` and `O` are never a name (R-01-SHORT_NAME-2). The
// compiler-private runtime package is exempt, like its other naming
// rules. kind names the declaration for the message.
func (c *checker) ruleSingleCharName(name parse.Ident, kind string) {
	n := name.Name
	if len(n) != 1 || !((n[0] >= 'a' && n[0] <= 'z') || (n[0] >= 'A' && n[0] <= 'Z')) || c.inRuntimeUnit() {
		return // an operator function name (`+`, `<`) is not a letter name
	}
	switch n {
	case "l", "I", "O":
		c.errorf(name.Span, "E_NAME_SINGLE_CHARACTER",
			"%q is never a legal name: it reads as 1, l or 0 (R-01-SHORT_NAME-2)", n)
		return
	}
	c.errorf(name.Span, "E_NAME_SINGLE_CHARACTER",
		"%s %q has one character: a single lowercase letter names only a `for` variable or a function parameter (R-01-SHORT_NAME-1)",
		kind, n)
}

// ruleLoopVarNames applies R-01-SHORT_NAME-2 to the variables of a `for`
// header: they may be one character, but never `l`, `I` or `O`.
func (c *checker) ruleLoopVarNames(st *parse.ForStmt) {
	for _, id := range append([]parse.Ident{st.Var, st.Var2}, st.More...) {
		if n := id.Name; n == "l" || n == "I" || n == "O" {
			c.ruleSingleCharName(id, "loop variable")
		}
	}
}
