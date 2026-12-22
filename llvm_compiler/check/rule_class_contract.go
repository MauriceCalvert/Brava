package check

import (
	"fmt"
	"strings"

	"bravac/parse"
)

// ruleClassContract enforces R-07-STRUCT-3 and R-07-CONTRACT-2 /
// §7.1, §7.2: every contract function listed by a class's `is C1,
// C2` clause must be implemented by the class, and every
// implementation must match the contract's return type. Built-in
// contracts (Equatable, Comparable) are matched against the
// synthesised method list from the contract table.
func (c *checker) ruleClassContract(d *parse.ClassDecl) {
	if d == nil {
		return
	}
	c.ruleHandwrittenOperator(d)
	if len(d.Impls) == 0 {
		return
	}
	ti := c.classTypeInfo(d)
	if ti == nil {
		return
	}
	for _, contract := range classContracts(d, c.cr) {
		res := ConformanceOf(c.cr, ti, contract)
		at := classImplSpan(d, c.typeName(contract)) // the `is` entry (#620)
		for _, name := range res.Missing {
			if name == "to_string" && c.isStdlib && compilerFormattedClass[d.Name.Name] {
				continue
			}
			if key, isKey := keyProjectionFor[name]; isKey {
				c.errorf(at, "E_CONTRACT_MISSING",
					"class %q lists %s but provides no `%s`; the compiler derives %q from it (R-06-HASH-3/4)",
					d.Name.Name, keyContract[name], key, name)
				continue
			}
			c.errorf(at, "E_CONTRACT_MISSING",
				"class %q does not implement %q required by %q",
				d.Name.Name, name, c.typeName(contract))
		}
		c.ruleWitnessSubstitutable(d, contract)
		for _, sm := range res.SigMismatch {
			fn := classMethod(d, sm.Method)
			span := d.Span
			if fn != nil {
				span = fn.Span
				if len(fn.Returns) > 0 {
					span = parse.NodeSpan(fn.Returns[0]) // the return type (#620)
				}
			}
			c.errorf(span, "E_TYPE",
				"class %q implements %q with wrong signature (expected %s)",
				d.Name.Name, sm.Method, formatReturnList(c.cr, sm.Expected))
		}
	}
}

// ruleWitnessSubstitutable enforces that a class's implementation of a
// user contract function is substitutable for the contract's declaration
// (R-06-DEF-1, R-07-CONTRACT-2, finding #1325): a caller reasons from the
// contract's `require` and relies on its `ensure`, so the implementation
// may demand no `require` clause the contract does not state, and must
// promise every `ensure` clause the contract states. Clauses are compared
// structurally, parameters by position.
func (c *checker) ruleWitnessSubstitutable(d *parse.ClassDecl, contract *TypeInfo) {
	if c.cr.Contracts == nil {
		return
	}
	for _, m := range c.cr.Contracts.Required[contract] {
		if m.Decl == nil {
			continue
		}
		fn := classMethod(d, m.Name)
		if fn == nil || fn.Body == nil {
			continue
		}
		have := map[string]bool{}
		for _, r := range m.Decl.Requires {
			have[ClauseKey(m.Decl, r)] = true
		}
		for _, r := range fn.Requires {
			if !have[ClauseKey(fn, r)] {
				c.errorf(parse.NodeSpan(r), "E_TYPE",
					"class %q implements %q with a `require` clause that %q does not state; an implementation may not strengthen the contract's precondition (R-07-CONTRACT-2)",
					d.Name.Name, m.Name, c.typeName(contract))
			}
		}
		promised := map[string]bool{}
		for _, e := range fn.Ensures {
			promised[ClauseKey(fn, e)] = true
		}
		for _, e := range m.Decl.Ensures {
			// `ensure none` states no clause: there is nothing to restate.
			if _, empty := e.(*parse.NoneLit); empty {
				continue
			}
			if !promised[ClauseKey(m.Decl, e)] {
				c.errorf(fn.Span, "E_TYPE",
					"class %q implements %q without restating the `ensure` clause that %q promises; an implementation may not weaken the contract's postcondition (R-07-CONTRACT-2)",
					d.Name.Name, m.Name, c.typeName(contract))
			}
		}
	}
}

// keyProjectionFor maps a derived comparison operator to the key
// projection a class provides for it (§6.4.2).
var keyProjectionFor = map[string]string{"==": "equality_key", "<": "order_key"}

// keyContract names the built-in contract requiring each derived
// operator.
var keyContract = map[string]string{"==": "Equatable", "<": "Comparable"}

// handwrittenComparison lists the operators a class never defines
// itself (R-06-HASH-5): equality and ordering are derived from its
// key projections, and the rest from those two.
var handwrittenComparison = map[string]bool{
	"==": true, "<>": true, "<": true, ">": true, "<=": true, ">=": true,
	"hash_fields": true,
}

// ruleHandwrittenOperator enforces R-06-HASH-5: a class defines no
// comparison operator and no `hash_fields`; `equality_key` /
// `order_key` (R-06-HASH-3/4) give its `==` and `<`. External classes
// and the compiler-provided collection classes (List, Set, Map, whose
// content comparisons are element-wise) carry built-in comparisons.
func (c *checker) ruleHandwrittenOperator(d *parse.ClassDecl) {
	if d.External || (c.isStdlib && compilerFormattedClass[d.Name.Name]) {
		return
	}
	for _, zone := range [][]parse.Node{d.Public, d.Private} {
		for _, m := range zone {
			fd, ok := m.(*parse.FunctionDecl)
			if !ok || fd.KeyDerived || !handwrittenComparison[fd.Name.Name] || c.handwrittenSeen[fd] {
				continue
			}
			c.markHandwrittenSeen(fd)
			what := fmt.Sprintf("operator %q", fd.Name.Name)
			if fd.Name.Name == "hash_fields" {
				what = "`hash_fields`"
			}
			c.errorf(fd.Name.Span, "E_HANDWRITTEN_OPERATOR",
				"class %q defines %s; a class's equality and ordering are derived from `equality_key` / `order_key` (list Equatable / Comparable and write the key projection) (R-06-HASH-5)",
				d.Name.Name, what)
		}
	}
}

// markHandwrittenSeen records that fd's hand-written comparison was
// reported, so the class-member and free-function arms of R-06-HASH-5
// report it once.
func (c *checker) markHandwrittenSeen(fd *parse.FunctionDecl) {
	if c.handwrittenSeen == nil {
		c.handwrittenSeen = map[*parse.FunctionDecl]bool{}
	}
	c.handwrittenSeen[fd] = true
}

// ruleHandwrittenFreeComparison enforces R-06-HASH-5 on a function
// declared outside a class: a comparison operator whose parameter is a
// group or a class is rejected, because a group's `==` / `<` are
// derived field-wise (`Equatable`, `Comparable(field list)`) and a
// class's from its key projections (finding #627).
func (c *checker) ruleHandwrittenFreeComparison(fd *parse.FunctionDecl) {
	if fd == nil || fd.KeyDerived || c.handwrittenSeen[fd] { // (Core too, #3471)
		return
	}
	name := fd.Name.Name
	if name == "hash_fields" || !handwrittenComparison[name] {
		return
	}
	sym := c.cr.Symbols[fd]
	if sym == nil || sym.Type == nil {
		return
	}
	for _, pt := range sym.Type.Params {
		if pt == nil || (pt.Kind != TkGroup && pt.Kind != TkClass) {
			continue
		}
		c.markHandwrittenSeen(fd)
		kind, how := "group", "list `Equatable` / `Comparable(field list)` after `is` (R-06-HASH-2)"
		if pt.Kind == TkClass {
			kind, how = "class", "list Equatable / Comparable and write `equality_key` / `order_key` (R-06-HASH-3/4)"
		}
		c.errorf(fd.Name.Span, "E_HANDWRITTEN_OPERATOR",
			"operator %q is written by hand for %s %q; equality and ordering on a %s are derived: %s (R-06-HASH-5)",
			name, kind, DisplayName(c.cr, pt), kind, how)
		return
	}
}

// compilerFormattedClass names the compiler-provided collection classes
// whose formatting is built in (R-17-LIST, R-17-SET, R-17-MAP): their
// stdlib declarations list Formattable without a Brava `to_string`.
var compilerFormattedClass = map[string]bool{"List": true, "Set": true, "Map": true}

// classTypeInfo returns the *TypeInfo the resolver attached to a
// class decl, or nil.
func (c *checker) classTypeInfo(d *parse.ClassDecl) *TypeInfo {
	sym := c.cr.Symbols[d]
	if sym == nil {
		return nil
	}
	return sym.Type
}

// formatReturnList renders a list of return TypeInfo for a
// diagnostic message.
func formatReturnList(cr *CheckResult, rs []*TypeInfo) string {
	if len(rs) == 0 {
		return "<none>"
	}
	out := ""
	for i, r := range rs {
		if i > 0 {
			out += ", "
		}
		out += DisplayName(cr, r)
	}
	return out
}

// classImplSpan is the span of the `is` list entry naming contract (by
// its base name, type arguments ignored), or the class declaration when
// none matches.
func classImplSpan(d *parse.ClassDecl, contract string) parse.Span {
	for _, ie := range d.Impls {
		name := simpleTypeName(ie)
		if pt, ok := ie.(*parse.ParamType); ok {
			name = simpleTypeName(pt.Base)
		}
		if name != "" && (name == contract || strings.HasPrefix(contract, name+"(")) {
			return parse.NodeSpan(ie)
		}
	}
	return d.Span
}
