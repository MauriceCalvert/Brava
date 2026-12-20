package check

import "bravac/parse"

// ruleConcatType enforces R-03-CLASS-5: the `&` concatenation operator
// is defined only on ordered sequences (String, List(T), parser
// productions). Mixing a String with a non-String — for example
// `"score is " & some_count` — is a compile error. Callers must
// convert numerics via `to_string` or an f-string first.
//
// The predicate is structural: when one operand's resolved type is
// String, the other must also be String. Non-String / non-String
// pairs are left to other rules (List-of-T concat type compat is
// covered by the type-checker's `&` typing path).
func (c *checker) ruleConcatType(cc *parse.ConcatExpr) {
	if cc == nil {
		return
	}
	// An `@String` reference narrowed by `?` is a String here
	// (R-08-CHECK-1); an unnarrowed one stays TkRef and is rejected.
	lt := c.narrowedExprType(cc.Left)
	rt := c.narrowedExprType(cc.Right)
	if lt == nil || rt == nil {
		return
	}
	// Conservative: only fire when BOTH sides have a known type and
	// at least one is String. Unresolved operands (TkBad) often come
	// from package members the resolver does not type yet (e.g.
	// StringOps.LF) — flagging them would surface false positives.
	if lt.Kind == TkBad || rt.Kind == TkBad {
		return
	}
	// Class-typed operands (Parser combinators, user value classes
	// that overload `&`) are sequence-like per the rule's docstring;
	// the type checker's binary-op typing path enforces the per-class
	// operator surface, so the structural concat rule stays out.
	if lt.Kind == TkClass || rt.Kind == TkClass {
		return
	}
	// R-03-CLASS-4: a String joins one CodePoint on either side.
	if (IsText(lt) && rt.Kind == TkChar) || (lt.Kind == TkChar && IsText(rt)) {
		return
	}
	if IsText(lt) && !IsText(rt) {
		c.errorf(cc.Span, "E_CONCAT_TYPE",
			"`&` requires both operands to be String; convert numeric values via to_string or f-string")
		return
	}
	if IsText(rt) && !IsText(lt) {
		c.errorf(cc.Span, "E_CONCAT_TYPE",
			"`&` requires both operands to be String; convert numeric values via to_string or f-string")
	}
}

// ruleConcatCallOperand is the finding #409 companion to
// ruleConcatType: `"c " & count(xs)` slipped the structural rule
// because a Count-returning call carries no per-expression TypeInfo
// (Count is unstorable), so the conservative nil/TkBad guards skipped
// it — and the lowering then passed an integer where
// brava_rt_string_concat expects a String pointer (runtime segfault).
// When one side is a KNOWN String and the other side's type is
// unrecorded, recover the kind from the resolved callee's declared
// return type and fire on a non-String result.
func (c *checker) ruleConcatCallOperand(cc *parse.ConcatExpr) {
	if cc == nil {
		return
	}
	lt := c.cr.TypeOf[cc.Left]
	rt := c.cr.TypeOf[cc.Right]
	fire := func(other parse.Expr) {
		k, known := c.callReturnKind(other)
		if known && k != TkSequence && k != TkChar && k != TkTypeParam {
			c.errorf(cc.Span, "E_CONCAT_TYPE",
				"`&` requires both operands to be String; convert numeric values via to_string or f-string")
		}
	}
	if lt != nil && IsText(lt) && (rt == nil || rt.Kind == TkBad) {
		fire(cc.Right)
		return
	}
	if rt != nil && IsText(rt) && (lt == nil || lt.Kind == TkBad) {
		fire(cc.Left)
	}
}

// callReturnKind resolves e's kind through its callee's declared
// first return type when e is a call with a resolved target. Returns
// known=false for non-calls, unresolved callees, and TkBad returns.
func (c *checker) callReturnKind(e parse.Expr) (TypeKind, bool) {
	call, ok := e.(*parse.CallExpr)
	if !ok {
		return TkBad, false
	}
	var sym *Symbol
	if ov, ok := c.cr.Overload[call]; ok && ov != nil {
		sym = ov
	} else if id, ok := call.Func.(*parse.IdentExpr); ok {
		if s, ok := c.cr.Refs[id]; ok {
			sym = s
		}
	}
	if sym == nil {
		return TkBad, false
	}
	// Universe builtins (count/length/byte_length) carry no TkFunc
	// TypeInfo on their stub Symbols but are Count-returning by
	// definition — exactly the operands finding #409 is about.
	switch sym.Name {
	case "count", "length", "byte_length":
		return TkCountable, true
	}
	if sym.Type == nil || sym.Type.Kind != TkFunc || len(sym.Type.Returns) == 0 {
		return TkBad, false
	}
	r := sym.Type.Returns[0]
	if r == nil || r.Kind == TkBad {
		return TkBad, false
	}
	return r.Kind, true
}
