package check

import (
	"bravac/parse"
	"bravac/scan"
)

// ruleExpr applies rules to an r-value expression and recurses.
func (c *checker) ruleExpr(e parse.Expr) {
	if e == nil {
		return
	}
	c.ruleDiscardRead(e)
	c.ruleNumLit(e)
	c.ruleUnitExpr(e) // R-02-UNIT-5..8, R-02-CONV-1
	if id, ok := e.(*parse.IdentExpr); ok {
		c.ruleEnumLiteralAmbiguous(id)   // R-02-ENUM-6 (#431)
		c.ruleCodePointNameAmbiguous(id) // R-05-BARE-1 vs CodePoint
		c.ruleCoreVariantAmbiguous(id)   // R-05-BARE-2 vs Core's Result (#1263)
	}
	if att, ok := e.(*parse.AttrExpr); ok {
		c.ruleAttrExpr(att)
		c.ruleBitsAttr(att) // R-02-ATTR-13 (#431)
		c.ruleCodeAttr(att) // R-02-CODE-3 (#431)
	}
	if call, ok := e.(*parse.CallExpr); ok {
		c.expandInlineVariantTemplate(call)
		c.recordDeltaConvArg(call)
		c.ruleQueryUse(call)        // R-12-PRELUDE-3: Query's functions need `use Query` (#1265)
		c.ruleMultiYieldPlace(call) // R-11-YIELD-2: a multi-value stream is a `for`'s iterable (#1265)
		c.ruleEnumConversion(call)
		c.ruleConversionFamily(call)    // R-02-CONV-3, R-02-CONV-9 (FX14)
		c.ruleQuotientPlaceholder(call) // R-07-PARAM-5, §17.4 (FX14)
		c.ruleUnionConversion(call)     // R-02-CONV-9 (#518)
		c.ruleConversionExact(call)     // R-02-CONV-7, R-02-FLOAT-CONV-2, R-02-FLOAT-DELTA-CONV-2 (#431)
		c.ruleStringConversion(call)
		c.ruleHeteroListLiteral(call)
		c.ruleClassInternalCtor(call)
		c.ruleMapFill(call)
		c.ruleGroupCtor(call)
		c.ruleGroupTemplate(call)
		c.ruleStringReplaceEmpty(call)
		c.ruleStringSplitEmpty(call)
		c.ruleStringFromBytesUTF8(call)
		c.ruleIntLitInCallArgs(call)
		c.ruleGenericCallContract(call)   // finding #439
		c.ruleScalarBuiltinContract(call) // §17.4 (FX14)
		c.ruleImageDiscrete(call)         // §17.6 (FX14)
		c.ruleSortComparable(call)        // finding #560
		c.ruleCollEquatable(call)         // FX8
		c.ruleIsEmptyReceiver(call)       // FX8
		c.ruleChannelNotIterable(call)    // FX9 (#1026)
		c.ruleLiteralDuplicates(call)     // finding #423
		c.ruleParserBuildArg(call)        // R-17-PARSE-24 (#490)
		c.ruleGlyphClassArg(call)         // R-17-PARSE-7 (#490)
		c.ruleGrammarRuleArg(call)        // R-17-GRAMMAR-2 (#2089)
		c.ruleRefCallArgs(call)           // R-08-CHECK-2 (#536)
	}
	if m, ok := e.(*parse.MemberExpr); ok {
		c.ruleClassPrivateRead(m)
	}
	if u, ok := e.(*parse.UnaryExpr); ok {
		c.ruleIntegerCeilingUnary(u) // R-02-INT_RANGE-5 (FX14)
		// the `not` an `implies` desugars to spans exactly its operand;
		// ruleBoolOperands checks that operand as the implication's.
		if u.Op == scan.KW_NOT && parse.NodeSpan(u) != parse.NodeSpan(u.X) {
			c.ruleBoolOperands(u.Op, false, u.X)
		}
	}
	if bin, ok := e.(*parse.BinaryExpr); ok {
		c.ruleIntegerCeiling(bin)
		c.ruleRealLiteralContext(bin)
		c.ruleBoolMix(bin)
		c.ruleBoolOperands(bin.Op, bin.Implies, bin.Left, bin.Right)
		c.ruleApproxEquality(bin)
		c.ruleRefNoneCompare(bin)
		c.ruleIntegerDivision(bin)
		c.ruleStringArithmetic(bin) // finding #328
		c.ruleDeltaBinaryPrecision(bin)
		c.ruleGenericBodyOp(bin) // finding #439
		c.ruleRealExponent(bin)
		c.ruleRefBinaryOperands(bin) // R-08-CHECK-2 (#536)
		c.ruleCompareChain(bin)
		c.ruleUnionOp(bin)
		c.ruleIntLitInBinaryOp(bin)
		c.ruleCollectionOperators(bin) // R-17-LIST-5, R-17-LIST-9 (#3632)
		c.ruleEnumArithmetic(bin)    // R-02-CODE-4 (#431)
		c.ruleEnumOrder(bin)         // R-02-ENUM-5 (#431)
		c.ruleGroupEquality(bin)     // R-04-CONTRACT-10 (#579)
		c.ruleRangeValueOperand(bin) // R-09-RANGE-2 (#1075)
	}
	if sn, ok := e.(*parse.SafeNavExpr); ok {
		c.ruleSafeNavOnPlain(sn)
	}
	if rng, ok := e.(*parse.RangeExpr); ok {
		c.ruleRangeDiscrete(rng)
	}
	switch x := e.(type) {
	case *parse.CallExpr:
		c.ruleQuantifierNested(x) // R-09-QUANT-5
		if m, ok := x.Func.(*parse.MemberExpr); ok {
			if c.calleeMembers == nil {
				c.calleeMembers = map[*parse.MemberExpr]bool{}
			}
			c.calleeMembers[m] = true
		}
		c.ruleExpr(x.Func)
		for _, a := range x.Args {
			c.ruleExpr(a.Value)
		}
		// A write-back through a loan rebinds the argument: presence and
		// variant facts about it end (R-08-CHECK-7, R-05-NARROW-3).
		for _, a := range x.Args {
			if a.Mutable {
				c.invalidateNarrowing(a.Value)
			}
		}
		c.rulePreludeToString(x) // R-03-FSTR-2, R-06-BUILTIN-1 (#568)
	case *parse.BinaryExpr:
		c.ruleExpr(x.Left)
		// R-08-CHECK-6: in `a and b` the guards of a narrow b; in
		// `a or b`, b runs only when a is false.
		switch x.Op {
		case scan.KW_AND:
			c.pushNarrowLayer()
			c.applyGuards(positiveGuards(x.Left))
			c.ruleExpr(x.Right)
			c.popNarrowLayer()
		case scan.KW_OR:
			c.pushNarrowLayer()
			c.applyGuards(negativeGuards(x.Left))
			c.ruleExpr(x.Right)
			c.popNarrowLayer()
		default:
			c.ruleExpr(x.Right)
		}
	case *parse.UnaryExpr:
		c.ruleRefOperand(x.X, refOpSpelling(x.Op)) // R-08-CHECK-2 (#536)
		c.ruleExpr(x.X)
	case *parse.ConcatExpr:
		c.ruleRefOperand(x.Left, "`&`") // R-08-CHECK-2 (#536)
		c.ruleRefOperand(x.Right, "`&`")
		c.ruleConcatType(x)
		c.ruleConcatCallOperand(x)
		c.ruleExpr(x.Left)
		c.ruleExpr(x.Right)
	case *parse.RangeExpr:
		c.ruleExpr(x.Low)
		c.ruleExpr(x.High)
	case *parse.MemberExpr:
		if !c.calleeMembers[x] {
			c.ruleMemberField(x)
		}
		c.ruleExpr(x.Object)
	case *parse.IndexExpr:
		c.ruleRangeSubscript(x)                  // finding #443
		c.ruleRefOperand(x.Array, "a subscript") // R-08-CHECK-2 (#536)
		c.ruleRefOperand(x.Index, "a subscript")
		c.ruleExpr(x.Array)
		c.ruleExpr(x.Index)
	case *parse.SafeNavExpr:
		c.ruleExpr(x.Object)
	case *parse.ExistenceExpr:
		c.ruleExpr(x.X)
	case *parse.AttrExpr:
		c.ruleExpr(x.X)
	case *parse.StringLiteral:
		for _, p := range x.Parts {
			if p.IsExpr {
				c.ruleRefOperand(p.Expr, "an interpolation")         // R-08-CHECK-2 (#536)
				c.ruleFormattableOperand(p.Expr, "an interpolation") // #568
				c.ruleExpr(p.Expr)
			}
		}
	}
}

// ruleExprLHS walks an assignment target. The discard sink `_` is
// legitimate as an LHS, so the discard-read check is suppressed.
func (c *checker) ruleExprLHS(e parse.Expr) {
	if e == nil {
		return
	}
	switch x := e.(type) {
	case *parse.IdentExpr:
		// `_` as LHS is fine; any other ident has no rule to fire.
	case *parse.MemberExpr:
		c.ruleExpr(x.Object)
	case *parse.IndexExpr:
		c.ruleExpr(x.Array)
		c.ruleExpr(x.Index)
	default:
		c.ruleExpr(e)
	}
}
