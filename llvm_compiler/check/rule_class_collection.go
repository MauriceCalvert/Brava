package check

import "bravac/parse"

// ruleMapFill enforces R-07-FILL-3 / §7.8.3: calling `fill` on a
// `Map` whose key type is not range-discrete (e.g. String or a
// general Equatable class) is a compile error — the key space is
// unbounded so the fill cardinality is undefined.
func (c *checker) ruleMapFill(call *parse.CallExpr) {
	if call == nil {
		return
	}
	m, ok := call.Func.(*parse.MemberExpr)
	if !ok || m.Member.Name != "fill" {
		return
	}
	if c.ruleFillReceiver(call, m) {
		return
	}
	pt, ok := m.Object.(*parse.CallExpr)
	if !ok {
		return
	}
	base, ok := pt.Func.(*parse.IdentExpr)
	if !ok || base.Name.Name != "Map" {
		return
	}
	if len(pt.Args) < 1 {
		return
	}
	keyArg := pt.Args[0].Value
	keyTI := c.keyArgType(keyArg)
	if keyIsRangeDiscrete(keyTI) {
		return
	}
	c.errorf(call.Span, "E_TYPE",
		"Map.fill requires a range-discrete key type; %q is unbounded",
		exprDisplayName(keyArg))
}

// keyArgType resolves a `Map(K, V)` key argument expression to the
// TypeInfo of K via the current scope.
func (c *checker) keyArgType(e parse.Expr) *TypeInfo {
	id, ok := e.(*parse.IdentExpr)
	if !ok {
		return nil
	}
	sym := c.scope.Lookup(id.Name.Name)
	if sym == nil {
		return nil
	}
	return sym.Type
}

// keyIsRangeDiscrete reports whether the resolved key TypeInfo is
// a range-discrete type — integer-range subtype or enum.
func keyIsRangeDiscrete(t *TypeInfo) bool {
	if t == nil {
		return true
	}
	switch t.Kind {
	case TkRange, TkEnum, TkByte:
		return true
	}
	return false
}

// exprDisplayName returns a short human-readable string for an
// expression in a diagnostic message.
func exprDisplayName(e parse.Expr) string {
	switch x := e.(type) {
	case *parse.IdentExpr:
		return x.Name.Name
	}
	return "<expr>"
}

// ruleMapLiteralKeyRange enforces R-07-LIT-5 / §7.8.1: a literal
// key in a Map literal must satisfy the declared key type's range
// constraint. Out-of-range literal keys are rejected at compile
// time so the constructed Map is well-typed.
func (c *checker) ruleMapLiteralKeyRange(typ parse.TypeExpr, init parse.Expr) {
	if typ == nil || init == nil {
		return
	}
	keyTI := mapKeyType(typ, c)
	if keyTI == nil || keyTI.Kind != TkRange {
		return
	}
	call := mapLiteralCall(init)
	if call == nil {
		return
	}
	for _, a := range call.Args {
		text := mapEntryKeyText(a)
		if text == "" {
			continue
		}
		v := parseIntLit(text)
		if v < keyTI.Low || v > keyTI.High {
			c.errorf(call.Span, "E_RANGE",
				"map key %d outside %s range %d..%d",
				v, c.typeName(keyTI), keyTI.Low, keyTI.High)
			return
		}
	}
}

// mapLiteralCall unwraps the various spellings of a Map literal call
// expression: `Map(1 = ...)` parses as CallExpr with Func=Ident{Map}.
// Returns nil for any non-Map shape.
func mapLiteralCall(e parse.Expr) *parse.CallExpr {
	call, ok := e.(*parse.CallExpr)
	if !ok {
		return nil
	}
	if id, ok := call.Func.(*parse.IdentExpr); ok && id.Name.Name == "Map" {
		return call
	}
	return nil
}

// mapEntryKeyText returns the numeric key text for a `Map(N = value)`
// argument. The parser stores a bare INT/REAL key in Argument.Name
// (raw token text); composite keys appear in Argument.KeyExpr as an
// IntLiteral. Both shapes are handled.
func mapEntryKeyText(a parse.Argument) string {
	if a.KeyExpr != nil {
		if lit, ok := a.KeyExpr.(*parse.IntLiteral); ok {
			return lit.Text
		}
	}
	if a.Name.Name != "" && isNumericText(a.Name.Name) {
		return a.Name.Name
	}
	return ""
}

// isNumericText reports whether s is a literal integer (digit or
// underscore-grouped digit run). Negative or hex/binary forms in a
// map key are uncommon enough that we ignore them here.
func isNumericText(s string) bool {
	if s == "" {
		return false
	}
	for i := 0; i < len(s); i++ {
		ch := s[i]
		if ch == '_' || (ch >= '0' && ch <= '9') {
			continue
		}
		return false
	}
	return true
}

// mapKeyType extracts the resolved key TypeInfo from a `Map(K, V)`
// type expression. Other type shapes return nil.
func mapKeyType(te parse.TypeExpr, c *checker) *TypeInfo {
	pt, ok := te.(*parse.ParamType)
	if !ok || len(pt.Args) < 1 {
		return nil
	}
	if simpleTypeName(pt.Base) != "Map" {
		return nil
	}
	return c.resolveTypeName(pt.Args[0])
}

// ruleFillReceiver enforces that `fill` is the collection type's
// operation (R-07-FILL-1: `List(T).fill(count, value)`, R-07-FILL-2:
// `Map(K, V).fill(value)`): its receiver names the type. A receiver that
// is a collection value (`List(box(0)).fill(3, v)`, `xs.fill(3, v)`) is
// an argument no form of the compiler-provided `fill` takes: E_TYPE
// (R-12-PROVIDED-2). A declared function named fill that the call
// resolves to is the program's own and is left alone. Returns true when
// the diagnostic fired.
func (c *checker) ruleFillReceiver(call *parse.CallExpr, m *parse.MemberExpr) bool {
	if c.cr.Overload[call] != nil || c.cr.MethodOverload[call] != nil || c.cr.ForeignMethods[call] != nil || c.cr.CoreMethodOverload[call] != nil {
		return false
	}
	if c.fillTypeName(m.Object) {
		return false
	}
	if pt, ok := m.Object.(*parse.CallExpr); ok {
		if id, ok := pt.Func.(*parse.IdentExpr); ok {
			if s := c.cr.Refs[id]; s != nil && s.Kind == SymType {
				all := len(pt.Args) > 0
				for _, a := range pt.Args {
					all = all && a.Name.Name == "" && c.fillTypeName(a.Value)
				}
				if all {
					return false // `List(Score).fill(...)`: the type's instantiation
				}
			}
		}
	}
	recv := c.cr.TypeOf[m.Object]
	if recv == nil || recv.Kind == TkBad {
		recv = c.cr.ExprTypes[m.Object]
	}
	if recv == nil || (recv.Kind != TkSequence && recv.Kind != TkSet && recv.Kind != TkCollection) {
		return false
	}
	c.errorf(parse.NodeSpan(call), "E_TYPE",
		"no form of `fill` takes a %s value: `fill` is the collection type's operation, `List(T).fill(count, value)` / `Map(K, V).fill(value)` (R-07-FILL-1, R-12-PROVIDED-2)",
		c.typeName(recv))
	return true
}

// fillTypeName reports whether e names a type: a type identifier, a
// package-qualified type, or a collection type's instantiation.
func (c *checker) fillTypeName(e parse.Expr) bool {
	switch x := e.(type) {
	case *parse.IdentExpr:
		s := c.cr.Refs[x]
		return s != nil && (s.Kind == SymType || s.Kind == SymTypeParam)
	case *parse.MemberExpr:
		id, ok := x.Object.(*parse.IdentExpr)
		if !ok {
			return false
		}
		ps := c.cr.Refs[id]
		if ps == nil || ps.Kind != SymPackage || ps.Members == nil {
			return false
		}
		ms := ps.Members.Symbols[x.Member.Name]
		return len(ms) == 1 && ms[0] != nil && ms[0].Kind == SymType
	case *parse.CallExpr:
		id, ok := x.Func.(*parse.IdentExpr)
		if !ok {
			return false
		}
		s := c.cr.Refs[id]
		if s == nil || s.Kind != SymType || len(x.Args) == 0 {
			return false
		}
		for _, a := range x.Args {
			if a.Name.Name != "" || !c.fillTypeName(a.Value) {
				return false
			}
		}
		return true
	}
	return false
}
