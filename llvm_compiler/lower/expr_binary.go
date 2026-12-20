package lower

// This file lowers binary expressions: arithmetic, comparison, bitwise,
// shift, and short-circuit logical operators, with their associated
// arithmetic-overflow, division-by-zero, and shift-bounds checks.
// Type dispatch promotes operands to the widest LLVM type, with a
// dedicated path for i128 wide arithmetic and `double` IEEE operations.

import (
	"bravac/lower/facts"
	"bravac/lower/ir"
	"fmt"
	"math"
	"math/big"
	"strconv"
	"strings"

	"bravac/check"
	"bravac/parse"
	"bravac/scan"
)

// lowerBinary lowers a binary expression into the appropriate typed
// arithmetic or comparison instruction. Integer and real operands are
// handled separately; mixed types are not yet supported.
// isArithOp reports whether op is one of the arithmetic operators.
func isArithOp(op scan.TokenKind) bool {
	switch op {
	case scan.PLUS, scan.MINUS, scan.STAR, scan.SLASH, scan.STARSTAR:
		return true
	}
	return false
}

func (l *lowerer) lowerBinary(x *parse.BinaryExpr) value {
	// R-02-ARITH-5: an operand of an operator is an intermediate — a
	// finite value outside the declared range is legal there — so its
	// approximate result check has no range (finding #672: `(r - 0.5) *
	// (r - 0.5)` on a 0.0..1.0 type panicked; finding #2292: a comparison
	// operand).
	l.markIntermediates(x)
	// Short-circuit: evaluate RHS only if needed.
	if x.Op == scan.KW_AND {
		return l.lowerShortCircuitAnd(x)
	}
	if x.Op == scan.KW_OR {
		return l.lowerShortCircuitOr(x)
	}
	// Boolean xor (finding #221). Unlike and/or it does not short-circuit
	// (R-00-SEM_BOOL spec §0.5.2: xor is full-eval), so both operands are
	// lowered unconditionally and combined with a single `xor i1`. Without
	// this arm KW_XOR fell through to the i64 arithmetic default and emitted
	// `add i64 lhs, 0 ; unhandled KW_XOR`, silently discarding the RHS and
	// returning the left operand for every input.
	if x.Op == scan.KW_XOR {
		lhs := l.lowerExprV(x.Left)
		rhs := l.lowerExprV(x.Right)
		a := asI1(l.b, lhs)
		b := asI1(l.b, rhs)
		r := l.b.FreshReg()
		l.b.Emit("%s = xor i1 %s, %s", r, a, b)
		return value{reg: r, ty: "i1"}
	}
	// `lhs in r` on a range value (R-09-RANGE-2): a literal `a..b`
	// tests its operands directly (finding #47 M1); any other range value
	// — a `T'range`, a Range(T) binding, parameter, field or call result
	// — tests the bounds the value carries (finding #1075; the bounds
	// used to be folded from a binding's initialiser, finding #242).
	if x.Op == scan.KW_IN {
		if rng, ok := x.Right.(*parse.RangeExpr); ok && !l.isWideRangeExpr(rng) {
			return l.lowerInLiteralRange(x.Left, rng)
		}
		if l.isRangeValueExpr(x.Right) {
			return l.lowerInRangeValue(x.Left, x.Right)
		}
	}
	// Two range values are equal when their bounds are (R-06-BUILTIN-1,
	// finding #1075).
	if (x.Op == scan.EQEQ || x.Op == scan.SLASHEQ) && l.isRangeValueExpr(x.Left) && l.isRangeValueExpr(x.Right) {
		a, b := l.lowerRangeValue(x.Left), l.lowerRangeValue(x.Right)
		if a.ty != b.ty {
			panic("lower: == between range values of two representations (finding #1075)")
		}
		eq := l.emitRangeEq(a.ty, a.reg, b.reg)
		if x.Op == scan.EQEQ {
			return value{reg: eq, ty: "i1"}
		}
		r := l.b.FreshReg()
		l.b.Emit("%s = xor i1 %s, true", r, eq)
		return value{reg: r, ty: "i1"}
	}
	// Finding #453 / R-02-INT_RANGE-3: integer arithmetic is exact. A
	// sub-expression whose worst case does not fit 64 bits is evaluated
	// at 128 bits; a comparison with such an operand compares at 128
	// bits; any other use narrows the result back to 64 bits with a
	// RangeOverflow check.
	if l.hasWideOperand(x) {
		// Arithmetic on a wide range (finding #514): exact at 128 bits,
		// the result checked where it is bound.
		return value{reg: l.lowerWide(x), ty: "i128"}
	}
	if dst, ok := l.cr.WideBinds[x]; ok && (check.IsWide(dst) || check.IsWord(l.cr.TypeOf[x])) && l.isWideInt(x) {
		// Bound to a wide range (findings #722, #821): the exact 128-bit
		// value, checked where it is bound, as the conversion `T(x)`
		// computes it. A reading past the signed 128-bit word is marked
		// unsigned. Arithmetic on a word type keeps its exact value until
		// it is bound too (R-02-ARITH-5, finding #953): toBindStorage
		// checks it against the slot, not against the word.
		r := l.lowerWide(x)
		if l.exprReadsUnsigned(x) {
			l.markUnsigned(r)
		}
		return value{reg: r, ty: "i128"}
	}
	if l.isWideInt(x) {
		return l.narrowWideTo(l.lowerWide(x), l.cr.TypeOf[x])
	}
	// A comparison with a wide operand, or with an unsigned 64-bit word
	// operand (finding #506: ordering reads the word unsigned, and a
	// word against a signed integer compares their exact values), is
	// evaluated at 128 bits.
	if isIntCompare(x.Op) && (l.exprReadsUnsigned(x.Left) || l.exprReadsUnsigned(x.Right)) {
		return l.lowerMixedWideCompare(x) // finding #722
	}
	if isIntCompare(x.Op) && (l.isWideInt(x.Left) || l.isWideInt(x.Right) ||
		l.isWordExpr(x.Left) || l.isWordExpr(x.Right)) {
		return l.lowerWordCompare(x)
	}
	// Post-2026-05 decimal/i128 M1: when either side of an arithmetic
	// or comparison expression resolves to a TkDecimal (delta) type, lower
	// literal operands directly to their i128-scaled immediate so the
	// generic coerce path doesn't try `zext double to i128`.
	deltaCtx := l.deltaContextFor(x.Left, x.Right)
	lhs := l.lowerExprMaybeDelta(x.Left, deltaCtx)
	rhs := l.lowerExprMaybeDelta(x.Right, deltaCtx)
	// Brief 46 (finding #41): TkGroup operands with derived Equatable /
	// Comparable dispatch through the synthesised `_eq` / `_lt`
	// functions before the default ptr→i64 coercion would otherwise
	// reduce the compare to pointer identity. Falls back to the
	// existing path when no derivation is registered.
	leftTI := l.cr.TypeOf[x.Left]
	if leftTI == nil || leftTI.Kind == check.TkBad {
		// Finding #334: inside a DSL combinator argument the bound
		// element (`it` / the .from alias) types TkBad (dslPermissive),
		// so a GROUP element predicate (`items.any(it > Pair(…))`) fell
		// through to the pointer icmp and answered FALSE — the #308
		// String fallback applied to the group/class dispatch.
		if dt := l.dslIdentTypeOf(x.Left); dt != nil {
			leftTI = dt
		} else {
			// Finding #431: constructor-INFERRED locals carry no
			// TypeOf — recover via the shared Symbol/bind-RHS helper
			// so `lo < hi` dispatches to the derived compare.
			leftTI = l.exprTypeInfo(x.Left)
		}
	}
	if leftTI != nil &&
		(leftTI.Kind == check.TkGroup || leftTI.Kind == check.TkClass) {
		switch x.Op {
		case scan.EQEQ:
			if v, ok := l.dispatchGroupEq(lhs, rhs, leftTI); ok {
				return v
			}
		case scan.SLASHEQ:
			if v, ok := l.dispatchGroupNe(lhs, rhs, leftTI); ok {
				return v
			}
		case scan.LT:
			if v, ok := l.dispatchGroupLt(lhs, rhs, leftTI); ok {
				return v
			}
		case scan.GT:
			if v, ok := l.dispatchGroupGt(lhs, rhs, leftTI); ok {
				return v
			}
		case scan.LTEQ:
			if v, ok := l.dispatchGroupLe(lhs, rhs, leftTI); ok {
				return v
			}
		case scan.GTEQ:
			if v, ok := l.dispatchGroupGe(lhs, rhs, leftTI); ok {
				return v
			}
		case scan.PLUS, scan.MINUS, scan.STAR:
			opName := map[scan.TokenKind]string{scan.PLUS: "+", scan.MINUS: "-", scan.STAR: "*"}[x.Op]
			rightTI := l.cr.TypeOf[x.Right]
			if rightTI == nil || rightTI.Kind == check.TkBad {
				rightTI = l.exprTypeInfo(x.Right)
			}
			if v, ok := l.dispatchClassArith(lhs, rhs, leftTI, rightTI, opName); ok {
				return v
			}
		}
	}
	// Finding #154: String comparison operators (`==` `<>` `<` `>` `<=`
	// `>=`) compare content, not identity: a String is a List(CodePoint),
	// compared as every List is (collCompareV: seq_eq / seq_lt). Without
	// this dispatch both operands coerce to i64 pointers and the
	// comparisons below emit `icmp` on the pointers — a silent
	// miscompile.
	switch x.Op {
	case scan.EQEQ, scan.SLASHEQ, scan.LT, scan.GT, scan.LTEQ, scan.GTEQ:
		st := l.cr.TypeOf[x.Left]
		if st == nil || st.Kind == check.TkBad {
			// Finding #308: inside a DSL combinator argument the bound
			// element (`it` / the .from alias) is un-Ref'd by design
			// (dslPermissive), so the checker records TkBad for it;
			// recover its type from the DSL context so a String element
			// dispatches to the content comparator below instead of
			// falling through to the pointer icmp.
			if dt := l.dslIdentTypeOf(x.Left); dt != nil {
				st = dt
			}
		}
		if st == nil || st.Kind == check.TkBad {
			// Finding #316: a String-producing call expression on the
			// LEFT (e.g. String.from_code_point) may carry no checker
			// type; when the RIGHT operand is a String, the comparison
			// is a String comparison — without this the operands fell
			// through to the pointer icmp and `f(..) == "a"` was FALSE.
			if rt := l.cr.TypeOf[x.Right]; check.IsList(rt) {
				st = rt
			}
		}
		if st != nil && st.Kind == check.TkRef && check.IsList(st.Elem) {
			// A `?`-narrowed `@String` (`if g? ... g == "x"`) is a String
			// pointer: compare content (finding #425).
			st = st.Elem
		}
		if st == nil || st.Kind == check.TkBad {
			// A `require` clause is not typed by the checker: recover a
			// String parameter's type from its symbol so `require low <=
			// high` compares content, not pointers (finding #425).
			if et := l.exprTypeInfo(x.Left); check.IsList(et) {
				st = et
			}
		}
		if check.IsList(st) {
			// List equality and order (R-17-LIST-5/9), a String's among
			// them (a List(CodePoint))
			if v, ok := l.collCompareV(x.Op, st, st, lhs, rhs); ok {
				return v
			}
		}
	}
	// Finding #277: equality on a union value compares the member tag and
	// payload, not the box pointers (a union value is a heap box
	// `{tag, <payload>}`, the tag at its narrow width). Each payload compares with its own type's
	// equality through a per-union function (union_eq.go,
	// R-05-CONTRACT-3); the checker (ruleUnionOp) admits only unions
	// whose members all have such an equality. `<>` negates. (Ordering /
	// arithmetic on a union are compile errors — narrow first.)
	switch x.Op {
	case scan.EQEQ, scan.SLASHEQ:
		// Skip when an operand is a `case … when` narrowed subject: there
		// its TypeOf is still the union, but the value has been narrowed to
		// the variant payload (e.g. a delta i128), so the variant's own
		// equality applies — not the union compare.
		if ut, ok := l.cr.TypeOf[x.Left]; ok && ut != nil && ut.Kind == check.TkUnion &&
			!l.identNarrowed(x.Left) && !l.identNarrowed(x.Right) {
			pa := coerce(l.b, lhs, "ptr")
			pb := coerce(l.b, rhs, "ptr")
			eq, ok := l.lowerUnionEq(ut, pa, pb)
			if !ok {
				// No member layouts: the payload's place and the tag's
				// width are unknown (value-representation steps 4, 7)
				panic(fmt.Sprintf("lower: the equality of the union %s, which has no member layouts", check.DisplayName(l.cr, ut)))
			}
			if x.Op == scan.SLASHEQ {
				ne := l.b.FreshReg()
				l.b.Emit("%s = xor i1 %s, true", ne, eq)
				return value{reg: ne, ty: "i1"}
			}
			return value{reg: eq, ty: "i1"}
		}
	}
	// Finding #234 / #233: List (TkSequence) comparison operators compare
	// element-wise, not by handle identity. `==` / `<>` are element-wise
	// equality (R-17-LIST-5, #234); `<` / `>` / `<=` / `>=` are
	// lexicographic ordering over the natural element order (R-17-LIST-9,
	// #233). Without this arm both operands coerced to i64 pointers and
	// the `icmp` below reduced the compare to buffer identity — a silent
	// wrong-boolean (the same class as #154 for String and #41 for
	// groups). Mirrors the String arm above: a runtime primitive does the
	// count + element walk, and the four order ops derive from the single
	// `_lt` primitive by operand swap + negation (a>b ≡ lt(b,a);
	// a<=b ≡ not lt(b,a); a>=b ≡ not lt(a,b)). The comparator suffix is
	// chosen by element kind: scalar/Count/Byte/enum/range elements live
	// one-per-i64-slot (`seq_eq` / `seq_lt`); String elements are stored
	// as pointers and need byte-content comparison (the #154 element case,
	// `_str`); nested-List elements compare via inner lexicographic order
	// (`_nested`, ordering only).
	switch x.Op {
	case scan.EQEQ, scan.SLASHEQ, scan.LT, scan.GT, scan.LTEQ, scan.GTEQ:
		st := l.cr.TypeOf[x.Left]
		if st == nil || st.Kind == check.TkBad {
			// Finding #408: a SUBSCRIPTED operand (`xs[1] == List(…)`)
			// carries no TypeOf of its own — recover the element type
			// from the array, so a nested-list element compares by
			// content instead of falling to the pointer icmp.
			if ix, ok := x.Left.(*parse.IndexExpr); ok {
				if at := l.cr.TypeOf[ix.Array]; at != nil && at.Kind == check.TkSequence {
					st = setElemType(at)
				}
			}
		}
		stc := l.cr.TypeOf[x.Left]
		if v, ok := l.collCompareV(x.Op, st, stc, lhs, rhs); ok {
			return v
		}
	}
	// Decide the LLVM type. If either side is double, promote; else
	// use the LHS type (typically i64). If either side is ptr, use
	// the other side's type (ptr cannot be used in arithmetic); if
	// both are ptr, fall back to i64.
	ty := lhs.ty
	if lhs.ty == "double" || rhs.ty == "double" {
		ty = "double"
	} else if lhs.ty == "ptr" && rhs.ty != "ptr" {
		ty = rhs.ty
	} else if lhs.ty == "ptr" && rhs.ty == "ptr" {
		ty = "i64"
	} else if isIntType(lhs.ty) && isIntType(rhs.ty) &&
		intWidth(rhs.ty) > intWidth(lhs.ty) {
		// Mixed integer widths compute at the WIDER width (word-width
		// arithmetic, §2.8). Narrowing the wider operand through the
		// narrower type corrupted word-width intermediates: in
		// `a + (-b)` on Byte operands the i64 `-b` (-2) was trunc'd to
		// i8 and zext'd back as 254 (the regenerated NEG-Byte-CTOR
		// matrix cell, R-02-ARITH-5).
		ty = rhs.ty
	}
	// Promote i1 to i64 for arithmetic (booleans used in integer context).
	if ty == "i1" {
		ty = "i64"
	}
	// Brief 55 (finding #44 gap H1): when arithmetic involves a
	// narrowed `@T` parameter that still types as the `{i1, T}`
	// struct in the lowerer, fold to the payload type T so coerce
	// will unwrap the struct via extractvalue. The early-exit
	// narrowing form (`if not ref? return end if; ... ref + 1`)
	// reads `ref` from a parameter slot that the lowerer has no
	// narrow state for — the checker's NarrowedTypeOf machinery is
	// not exposed cross-pass — so we fall back to operand-shape
	// inspection. Picks the other operand's payload-equivalent
	// type when only one side is a struct, otherwise extracts the
	// payload type of either struct operand.
	if strings.HasPrefix(ty, "{i1, ") && strings.HasSuffix(ty, "}") {
		ty = ty[len("{i1, ") : len(ty)-1]
	}
	// Coerce both operands to the chosen type.
	if lhs.ty != ty {
		lhs = value{reg: coerce(l.b, lhs, ty), ty: ty}
	}
	if rhs.ty != ty {
		rhs = value{reg: coerce(l.b, rhs, ty), ty: ty}
	}
	// Comparison operators always produce i1.
	switch x.Op {
	case scan.EQEQ, scan.SLASHEQ, scan.LT, scan.GT, scan.LTEQ, scan.GTEQ:
		r := l.b.FreshReg()
		op := compareOp(x.Op, ty)
		l.b.Emit("%s = %s %s %s, %s", r, op, ty, lhs.reg, rhs.reg)
		return value{reg: r, ty: "i1"}
	case scan.KW_IN:
		// Finding #242 / #222: membership reaching here is neither a
		// literal range nor a constant-bounded stored Range (both are
		// intercepted above). The only remaining shapes are a stored
		// Range with non-constant bounds (no runtime representation yet)
		// and the collection-membership operator (`x in some_list`),
		// which the lowerer does not model — `contains(...)` is the
		// supported surface. The old `return vFalse` here fabricated a
		// constant-false no-op (a silent miscompile). Never fabricate a
		// no-op: abort loudly, matching the unhandled-op guards below.
		panic(fmt.Sprintf("lowerBinary: `in` membership not modelled for "+
			"right-hand operand %T — only literal ranges and constant-bounded "+
			"stored Range values lower (finding #242); use contains(...) for "+
			"collection membership", x.Right))
	}
	// (band/bor/bxor/shl/shr operator arms removed 2026-06-10: those are
	// removed keywords — E_LEX_REMOVED_KEYWORD at scan; Bits.* intrinsic
	// functions are the surface — so no such token survives to lowering.)
	// Integer arithmetic happens at the target's word width (§2.6):
	// widen a narrow stored operand — e.g. an i8 Byte read from a
	// constructor-init (`Byte(1)`) or a loaded slot — to i64 before the
	// add/sub/mul; the store then narrows the result back with its own
	// range check. Only this arithmetic switch assumes i64; the
	// comparison, bitwise, and shift cases above run at the storage
	// width and have already returned. Without the widening,
	// `Byte(1) + Byte(2)` emitted `add i64` over i8 operands — invalid
	// IR that opt rejects (#304). Byte is unsigned, so coerce's zext
	// widening is correct; signed narrow ranges take the overflow-
	// checked path (emitOverflowArith) and never reach this switch.
	if isIntType(ty) && intWidth(ty) < 64 {
		lhs = value{reg: coerce(l.b, lhs, "i64"), ty: "i64"}
		rhs = value{reg: coerce(l.b, rhs, "i64"), ty: "i64"}
		ty = "i64"
	}
	// Arithmetic.
	switch ty {
	case "i128":
		if x.Op == scan.SLASH {
			l.emitDivZeroCheck(rhs.reg, "i128")
		}
		// Decimal/i128 M3 (finding #52): when the operands are
		// delta-typed, `*` and `/` are scale-aware. Add and subtract
		// remain as raw i128 — both operands share the same K so the
		// scaled representation is invariant under addition.
		if x.Op == scan.STAR || x.Op == scan.SLASH {
			if deltaTy := l.deltaContextFor(x.Left, x.Right); deltaTy != nil {
				// R-02-ARITH-5 (operator decision 2026-06-09): the
				// arithmetic RESULT is an unchecked intermediate; only
				// the value bound to the type is range-checked
				// (emitNarrowCheck's delta arm / the T(x) conversion
				// site). The old per-operation M5 check here panicked
				// legitimate intermediates like `a - b` inside
				// `a - b == a + (-b)` (the regenerated NEG matrix cells).
				k := deltaTy.DecScale
				if l.unscaledIntOperand(x.Left) || l.unscaledIntOperand(x.Right) {
					// A delta times / over an integer value (`step * n`,
					// R-02-ARITH-*): the integer is a plain count, not a
					// scaled delta, so the product is not rescaled.
					k = 0
				}
				return l.emitDeltaMulDiv(x.Op, lhs.reg, rhs.reg, k)
			}
		}
		// Findings #224, #693: exact-decimal exponentiation bound directly,
		// n = 0 or n = 1 (R-00-REALPOW-1; n >= 2 is lowered by lowerRoundTo).
		if x.Op == scan.STARSTAR {
			if n, ok := deltaPowExponent(x.Right); ok && n >= 2 {
				if v, exact := check.DeltaLiteralPow(x.Left, l.cr.TypeOf[x.Left], n); exact {
					c := l.b.FreshReg() // a static power (R-00-REALPOW-1)
					l.b.Emit("%s = add i128 0, %s", c, v.String())
					return value{reg: c, ty: "i128"}
				}
			}
			return l.lowerDeltaPow(lhs.reg, l.cr.TypeOf[x.Left], x.Right)
		}
		r := l.b.FreshReg()
		switch x.Op {
		case scan.PLUS:
			l.b.Emit("%s = add i128 %s, %s", r, lhs.reg, rhs.reg)
		case scan.MINUS:
			l.b.Emit("%s = sub i128 %s, %s", r, lhs.reg, rhs.reg)
		case scan.STAR:
			l.b.Emit("%s = mul i128 %s, %s", r, lhs.reg, rhs.reg)
		case scan.SLASH:
			l.emitSdivOverflowCheck(lhs.reg, rhs.reg, "i128", nil, nil)
			l.b.Emit("%s = sdiv i128 %s, %s", r, lhs.reg, rhs.reg)
		default:
			// Finding #222: never fabricate a no-op. STARSTAR is handled
			// above (lowerDeltaPow); any other operator reaching here is one
			// the checker admitted but the lowerer does not model. Abort
			// loudly instead of silently returning the base.
			panic(fmt.Sprintf("lowerBinary: unhandled exact-decimal op %v", x.Op))
		}
		// R-02-ARITH-5: the +/- result is an unchecked intermediate;
		// the binding site checks (see the */ arm above).
		return value{reg: r, ty: "i128"}
	case "double":
		return l.realArithV(x, lhs, rhs, l.cr.TypeOf[x])
	default:
		// Emit div-by-zero guard before allocating the result register.
		if x.Op == scan.SLASH {
			l.emitDivZeroCheck(rhs.reg, "i64")
		}
		// If the expression's resolved type is Countable or Integral,
		// use overflow-checked intrinsics for add/sub/mul.
		exprTy := l.cr.TypeOf[x]
		if exprTy != nil && (exprTy.Kind == check.TkIntegral || exprTy.Kind == check.TkCountable) {
			switch x.Op {
			case scan.PLUS, scan.MINUS, scan.STAR:
				if !l.provenNoOverflow(x, exprTy.Kind == check.TkCountable) {
					return l.emitOverflowArith(x.Op, lhs.reg, rhs.reg, exprTy.Kind == check.TkCountable)
				}
			}
		}
		// Finding #453: arithmetic whose worst case is unknown (an operand
		// of unbounded type) is overflow-checked, so a result outside 64
		// bits panics RangeOverflow instead of wrapping silently.
		if exprTy == nil || exprTy.HwBits == 0 {
			switch x.Op {
			case scan.PLUS, scan.MINUS, scan.STAR:
				if _, known := check.IntIntervalOf(l.cr, x); !known && !l.provenNoOverflow(x, false) {
					return l.emitOverflowArith(x.Op, lhs.reg, rhs.reg, false)
				}
			}
		}
		r := l.b.FreshReg()
		switch x.Op {
		case scan.PLUS:
			l.b.Emit("%s = add i64 %s, %s", r, lhs.reg, rhs.reg)
		case scan.MINUS:
			l.b.Emit("%s = sub i64 %s, %s", r, lhs.reg, rhs.reg)
		case scan.STAR:
			l.b.Emit("%s = mul i64 %s, %s", r, lhs.reg, rhs.reg)
		case scan.SLASH:
			l.emitSdivOverflowCheck(lhs.reg, rhs.reg, "i64", x.Left, x.Right)
			l.b.Emit("%s = sdiv i64 %s, %s", r, lhs.reg, rhs.reg)
		case scan.STARSTAR:
			// Exact integer power of a signed base (FX14: the runtime's
			// int_power works on non-negative counts and panicked on a
			// negative base). The worst case fits 64 bits here.
			b128, e128 := l.b.FreshReg(), l.b.FreshReg()
			l.b.Emit("%s = sext i64 %s to i128", b128, lhs.reg)
			l.b.Emit("%s = sext i64 %s to i128", e128, rhs.reg)
			p := l.emitIntPow(b128, e128)
			if word := l.cr.TypeOf[x.Left]; check.IsFixedHardwareInteger(word) {
				return l.readHardwarePower(p, word, "i64")
			}
			l.b.Emit("%s = trunc i128 %s to i64", r, p)
		default:
			// Finding #222: never fabricate a no-op. Every integer arithmetic
			// operator that can reach this switch is handled above, so this
			// default is unreachable — a hit means the checker admitted an op
			// the lowerer does not model. Abort loudly with the token rather
			// than silently returning the left operand.
			panic(fmt.Sprintf("lowerBinary: unhandled integer op %v", x.Op))
		}
		return value{reg: r, ty: "i64"}
	}
}

// lowerInLiteralRange implements `lhs in (lo..hi)` where the RHS
// is a syntactic RangeExpr. Emits an inclusive bounds check: the
// result is i1 true iff lo <= lhs <= hi. For an empty range
// (lo > hi) the AND short-circuits to false on every input, which
// is the spec-required behaviour per R-09-RANGE-5.
func (l *lowerer) lowerInLiteralRange(lhsExpr parse.Expr, rng *parse.RangeExpr) value {
	subject, low, high := l.cr.TypeOf[lhsExpr], l.cr.TypeOf[rng.Low], l.cr.TypeOf[rng.High]
	if check.IsExact(subject) {
		if lo, hi, ok := check.DecimalLiteralMembershipUnits(rng, subject); ok {
			return l.emitInI128(l.lowerExprV(lhsExpr).reg, lo.String(), hi.String())
		}
		if check.IsExact(low) && check.IsExact(high) && low.DecScale == subject.DecScale && high.DecScale == subject.DecScale {
			lhs, lo, hi := l.lowerExprV(lhsExpr), l.lowerExprV(rng.Low), l.lowerExprV(rng.High)
			return l.emitInI128(lhs.reg, lo.reg, hi.reg)
		}
	}
	if subject != nil && subject.Kind == check.TkReal &&
		low != nil && low.Kind == check.TkReal && high != nil && high.Kind == check.TkReal {
		lhs, lo, hi := l.lowerExprV(lhsExpr), l.lowerExprV(rng.Low), l.lowerExprV(rng.High)
		lowOK, highOK := l.b.FreshReg(), l.b.FreshReg()
		l.b.Emit("%s = fcmp ole double %s, %s", lowOK, lo.reg, lhs.reg)
		l.b.Emit("%s = fcmp ole double %s, %s", highOK, lhs.reg, hi.reg)
		within := l.b.FreshReg()
		l.b.Emit("%s = and i1 %s, %s", within, lowOK, highOK)
		return value{reg: within, ty: "i1"}
	}
	if l.inTestsExactly(lhsExpr) {
		return l.emitInI128(l.lowerWide(lhsExpr), l.lowerWide(rng.Low), l.lowerWide(rng.High))
	}
	lhsV := l.lowerExprV(lhsExpr)
	loV := l.lowerExprV(rng.Low)
	hiV := l.lowerExprV(rng.High)
	lhsR := coerce(l.b, lhsV, "i64")
	loR := coerce(l.b, loV, "i64")
	hiR := coerce(l.b, hiV, "i64")
	geReg := l.b.FreshReg()
	l.b.Emit("%s = icmp sge i64 %s, %s", geReg, lhsR, loR)
	leReg := l.b.FreshReg()
	l.b.Emit("%s = icmp sle i64 %s, %s", leReg, lhsR, hiR)
	andReg := l.b.FreshReg()
	l.b.Emit("%s = and i1 %s, %s", andReg, geReg, leReg)
	return value{reg: andReg, ty: "i1"}
}

// inTestsExactly reports whether the subject of an `in` test is an
// unsigned 64-bit word, a wide range, or arithmetic past 64 bits: it is
// compared with the bounds at 128 bits by its exact value (R-02-ARITH-5,
// finding #953), not as a signed 64-bit word. A reading past the signed
// 128-bit word (finding #722) is not covered here.
func (l *lowerer) inTestsExactly(e parse.Expr) bool {
	return (l.isWordExpr(e) || l.isWideInt(e) || l.isWideTyped(e) || l.hasWideOperand(e)) && !l.exprReadsUnsigned(e)
}

// emitInI128 is lo <= v <= hi on i128 registers.
func (l *lowerer) emitInI128(v, lo, hi string) value {
	ge := l.b.FreshReg()
	l.b.Emit("%s = icmp sge i128 %s, %s", ge, v, lo)
	le := l.b.FreshReg()
	l.b.Emit("%s = icmp sle i128 %s, %s", le, v, hi)
	r := l.b.FreshReg()
	l.b.Emit("%s = and i1 %s, %s", r, ge, le)
	return value{reg: r, ty: "i1"}
}

// emitApproxResultChecks emits the checks after an approximate (IEEE
// `digits`) operation's result r of type approxTy.
//
//   - The range check. When approxTy carries resolved bounds (the result
//     is bound, R-02-ARITH-5, or a Math result keeps its argument's type,
//     R-17-MATH-1), r outside `T'first..T'last` panics `RangeOverflow`.
//     The compare is unordered (`fcmp ult` / `fcmp ugt`), so a NaN fails
//     it as ±∞ does: a non-finite value is outside every declared range
//     (R-02-FLOAT-RANGE). This is the binding range check of a float type,
//     kept at every binding (operator ruling, until the proof's float
//     model is shown to agree with IEEE rounding).
//   - Otherwise (an intermediate — an operand, a conversion's argument,
//     markIntermediates — or bounds the checker could not fold) a
//     non-finite r panics `RangeOverflow` only in a unit the proof did not
//     cover (floatOpChecks). An intermediate is never checked against a
//     range (R-02-FLOAT-INF, finding #2292): its value is checked where
//     it is bound. In a proven unit no check is emitted: no
//     operation produces NaN (R-02-FLOAT-NAN) and no intermediate reaches
//     ±∞ (R-02-FLOAT-CEILING); both are compile-time obligations with no
//     run-time backstop (R-02-FLOAT-REPRO-1, R-02-FLOAT-REPRO-2 item 6).
//
// Finding #62 introduced the IEEE-only form; finding #67 M2 broadened it to
// the declared range.
func (l *lowerer) emitApproxResultChecks(resultReg string, approxTy *check.TypeInfo) {
	if approxTy != nil && approxTy.HasRealBounds {
		lowBits := math.Float64bits(approxTy.RealLow)
		highBits := math.Float64bits(approxTy.RealHigh)
		under := l.b.FreshReg()
		over := l.b.FreshReg()
		oor := l.b.FreshReg()
		fail := l.b.FreshLabel("range_panic")
		ok := l.b.FreshLabel("range_ok")
		l.b.Emit("%s = fcmp ult double %s, %s", under, resultReg,
			fmt.Sprintf("0x%016X", lowBits))
		l.b.Emit("%s = fcmp ugt double %s, %s", over, resultReg,
			fmt.Sprintf("0x%016X", highBits))
		l.b.Emit("%s = or i1 %s, %s", oor, under, over)
		l.checkBranch(facts.CheckFloat, oor, false, ok, fail, panicWith("RangeOverflow"))
		l.b.StartBlock(ok)
		return
	}
	if !l.floatOpChecks() {
		return
	}
	// |r| is not below +∞: r is ±∞ or NaN (fcmp uge is true for NaN).
	l.ensureExtern("@llvm.fabs.f64")
	mag := l.b.FreshReg()
	bad := l.b.FreshReg()
	fail := l.b.FreshLabel("inf_panic")
	ok := l.b.FreshLabel("inf_ok")
	l.b.Emit("%s = call double @llvm.fabs.f64(double %s)", mag, resultReg)
	l.b.Emit("%s = fcmp uge double %s, 0x7FF0000000000000", bad, mag)
	l.checkBranch(facts.CheckFloat, bad, false, ok, fail, panicWith("RangeOverflow"))
	l.b.StartBlock(ok)
}

// floatOpChecks: an intermediate float result is checked at run time for
// NaN and ±∞ — in --debug-mode, and in a unit the proof did not cover
// (--prove=false, Core, a pending unit, --keep-checks), as bindChecks keeps
// the bindings a proof would have covered (R-00-VERIFY-2, finding #2109).
func (l *lowerer) floatOpChecks() bool {
	return l.debugMode || !l.proven
}

// emitFloatDivZeroCheck guards a `/` on exact-decimal operands. The
// IR uses double arithmetic, where IEEE-754 division by zero would
// return ±Inf — but R-02-EXACT_DEC-4 mandates a DivisionByZero
// panic. Compare the divisor bit pattern against the +0.0 and -0.0
// literals to cover both signed zeros.
func (l *lowerer) emitFloatDivZeroCheck(divisor string) {
	isZero := l.b.FreshReg()
	okL := l.b.FreshLabel("div_ok")
	failL := l.b.FreshLabel("div_zero")
	l.b.Emit("%s = fcmp oeq double %s, 0.0", isZero, divisor)
	l.checkBranch(facts.CheckDivZero, isZero, false, okL, failL, panicWith("DivisionByZero"))
	l.b.StartBlock(okL)
}

// lowerDeltaPow lowers a directly bound `base ** n` on an exact-decimal
// (`delta`) base (R-00-REALPOW-1): n == 0 is the value 1 (10^K units) and
// n == 1 the base, both exact at the base's scale. A power with n >= 2 is
// lowered by lowerRoundTo (emitDeltaPowRounded), its only admitted context.
func (l *lowerer) lowerDeltaPow(baseReg string, baseTy *check.TypeInfo, exp parse.Expr) value {
	k := 0
	if baseTy != nil {
		k = baseTy.DecScale
	}
	n, ok := deltaPowExponent(exp)
	switch {
	case ok && n == 0:
		one := l.b.FreshReg()
		l.b.Emit("%s = add i128 0, %s", one, pow10Decimal(k))
		return value{reg: one, ty: "i128"}
	case ok && n == 1:
		return value{reg: baseReg, ty: "i128"}
	}
	// R-00-REALPOW-1 / R-02-DELTA-3: a power with n >= 2 has n·K places and
	// is only ever the first argument of `round(..., to = T, mode = m)`
	// (lowerRoundTo); the checker rejects it anywhere else.
	panic("lowerDeltaPow: delta `**` with an exponent >= 2 outside round(..., to, mode) (the checker rejects it)")
}

// deltaPowExponent: the non-negative integer-literal exponent of a delta
// `**` (R-00-REALPOW-2 admits no other).
func deltaPowExponent(exp parse.Expr) (int64, bool) {
	lit, ok := exp.(*parse.IntLiteral)
	if !ok {
		return 0, false
	}
	v, err := strconv.ParseInt(strings.ReplaceAll(lit.Text, "_", ""), 0, 64)
	if err != nil || v < 0 {
		return 0, false
	}
	return v, true
}

// isExactDecimalLHS reports whether the resolved type of e is an
// exact-decimal real (declared with `delta D a..b`). IEEE-float
// reals (`digits N a..b`) follow IEEE rules and do not trigger the
// delta-specific paths.
func isExactDecimalLHS(cr *check.CheckResult, e parse.Expr) bool {
	return check.IsExact(cr.TypeOf[e])
}

// emitDeltaRangeCheck panics RangeOverflow when an i128 delta-typed
// value falls outside its declared `a..b` bounds (scaled by 10^K to
// match the storage). Compile-time constant operands fold away to a
// trivial check elided by `opt`. M5 of finding #52.
func (l *lowerer) emitDeltaRangeCheck(reg string, ti *check.TypeInfo) {
	l.emitDeltaRangeCheckNamed(reg, ti, "RangeOverflow")
}

// emitDeltaRangeCheckNamed is emitDeltaRangeCheck with a caller-chosen
// catalogue panic kind: an explicit `T(x)` conversion site uses
// "ConversionOverflow" per §15.6 (findings #166 / #313), arithmetic
// binding uses "RangeOverflow".
func (l *lowerer) emitDeltaRangeCheckNamed(reg string, ti *check.TypeInfo, panicKind string) {
	if ti == nil || ti.Kind != check.TkDecimal || !ti.HasRealBounds {
		return
	}
	loScaled := decimalBoundI128(ti, false)
	hiScaled := decimalBoundI128(ti, true)
	under := l.b.FreshReg()
	over := l.b.FreshReg()
	oor := l.b.FreshReg()
	fail := l.b.FreshLabel("range_panic")
	ok := l.b.FreshLabel("range_ok")
	l.b.Emit("%s = icmp slt i128 %s, %s", under, reg, loScaled)
	l.b.Emit("%s = icmp sgt i128 %s, %s", over, reg, hiScaled)
	l.b.Emit("%s = or i1 %s, %s", oor, under, over)
	l.checkBranch(facts.CheckRange, oor, false, ok, fail, panicWith(panicKind))
	l.b.StartBlock(ok)
}

// emitFloatBoundCheckNamed panics panicKind when a double value falls
// outside the declared `T'first..T'last` of an IEEE-float (`digits`)
// type. The bounds-compare shape mirrors emitApproxResultChecks (which
// owns the arithmetic-result RangeOverflow path); this named variant
// guards the explicit-conversion site, where §15.6 assigns
// ConversionOverflow (finding #313). No-op when ti carries no
// resolved bounds.
func (l *lowerer) emitFloatBoundCheckNamed(reg string, ti *check.TypeInfo, panicKind string) {
	if ti == nil || ti.Kind != check.TkReal || !ti.HasRealBounds {
		return
	}
	lowBits := math.Float64bits(ti.RealLow)
	highBits := math.Float64bits(ti.RealHigh)
	under := l.b.FreshReg()
	over := l.b.FreshReg()
	oor := l.b.FreshReg()
	fail := l.b.FreshLabel("conv_panic")
	ok := l.b.FreshLabel("conv_ok")
	// unordered, as the binding check of emitApproxResultChecks: a NaN
	// fails it as ±∞ does (R-02-FLOAT-RANGE)
	l.b.Emit("%s = fcmp ult double %s, %s", under, reg,
		fmt.Sprintf("0x%016X", lowBits))
	l.b.Emit("%s = fcmp ugt double %s, %s", over, reg,
		fmt.Sprintf("0x%016X", highBits))
	l.b.Emit("%s = or i1 %s, %s", oor, under, over)
	l.checkBranch(facts.CheckFloat, oor, false, ok, fail, panicWith(panicKind))
	l.b.StartBlock(ok)
}

// scaleBoundToI128Decimal converts a declared real bound to its
// decimal-string i128-scaled form. Used by emitDeltaRangeCheck to
// emit the i128 immediate against which the arithmetic result is
// compared. Half-to-even rounding is applied to any sub-K precision
// in the bound literal.
func decimalBoundI128(ti *check.TypeInfo, high bool) string {
	if high && ti.ExactHigh != nil || !high && ti.ExactLow != nil {
		lo, hi := ti.DecimalUnits()
		v := lo
		if high {
			v = hi
		}
		maxI := new(big.Int).Sub(new(big.Int).Lsh(big.NewInt(1), 127), big.NewInt(1))
		minI := new(big.Int).Neg(new(big.Int).Lsh(big.NewInt(1), 127))
		if v.Cmp(maxI) > 0 {
			v = maxI
		} else if v.Cmp(minI) < 0 {
			v = minI
		}
		return v.String()
	}
	if high {
		return scaleBoundToI128Decimal(ti.RealHigh, ti.DecScale)
	}
	return scaleBoundToI128Decimal(ti.RealLow, ti.DecScale)
}

func scaleBoundToI128Decimal(bound float64, k int) string {
	// Convert via the same big.Int / big.Float path the M1 literal
	// converter uses; this gives a uniform answer for both literal
	// and runtime sites. The bound is a float64 from RealLow/RealHigh,
	// so format it as a decimal literal text and reuse
	// scaleRealLiteralToI128.
	if math.IsInf(bound, 1) {
		// +∞: pin to i128 max (signed two's-complement upper bound).
		return "170141183460469231731687303715884105727"
	}
	if math.IsInf(bound, -1) {
		return "-170141183460469231731687303715884105728"
	}
	text := strconv.FormatFloat(bound, 'f', -1, 64)
	s, ok := scaleRealLiteralToI128(text, k)
	if !ok {
		return "0"
	}
	return s
}

// emitDeltaMulDiv lowers a delta-typed multiplication or division.
// Both operands carry the same scale K (= decScale); the result must
// also be scaled by 10^K, so the natural unit-result is rescaled
// before the i128 narrow. Half-to-even rounding is applied to any
// residual. Uses i256 intermediates to avoid overflow on multiply.
//
// `*`: result_unscaled = (lhs × rhs) / 10^K            half-to-even
// `/`: result_unscaled = (lhs × 10^K) / rhs            half-to-even
//
// (B-strict per plan §M3: the binary expression is only reachable
// from a `Currency(...)` conversion site that names the destination
// precision; M0 ruleDeltaBinaryPrecision rejects bare `a × b` /
// `a / b` between two delta values.) M3 of finding #52.
func (l *lowerer) emitDeltaMulDiv(op scan.TokenKind, lhs, rhs string, k int) value {
	// Build scale = 10^K as an i256 constant.
	pow10 := pow10Decimal(k)
	scaleI256 := l.b.FreshReg()
	l.b.Emit("%s = add i256 0, %s", scaleI256, pow10)

	lhs256 := l.b.FreshReg()
	rhs256 := l.b.FreshReg()
	l.b.Emit("%s = sext i128 %s to i256", lhs256, lhs)
	l.b.Emit("%s = sext i128 %s to i256", rhs256, rhs)

	var numerator, divisor string
	switch op {
	case scan.STAR:
		// numerator = lhs × rhs (i256); divisor = 10^K.
		mul := l.b.FreshReg()
		l.b.Emit("%s = mul i256 %s, %s", mul, lhs256, rhs256)
		numerator = mul
		divisor = scaleI256
	case scan.SLASH:
		// numerator = lhs × 10^K (i256); divisor = rhs (i256).
		mul := l.b.FreshReg()
		l.b.Emit("%s = mul i256 %s, %s", mul, lhs256, scaleI256)
		numerator = mul
		divisor = rhs256
	}

	// Quotient and remainder.
	quot := l.b.FreshReg()
	l.b.Emit("%s = sdiv i256 %s, %s", quot, numerator, divisor)
	rem := l.b.FreshReg()
	l.b.Emit("%s = srem i256 %s, %s", rem, numerator, divisor)

	// Half-to-even: round when 2|rem| > |divisor|, or to-even when ==.
	neg := l.b.FreshReg()
	l.b.Emit("%s = sub i256 0, %s", neg, rem)
	cmpRem := l.b.FreshReg()
	l.b.Emit("%s = icmp sge i256 %s, 0", cmpRem, rem)
	absRem := l.b.FreshReg()
	l.b.Emit("%s = select i1 %s, i256 %s, i256 %s", absRem, cmpRem, rem, neg)

	twiceRem := l.b.FreshReg()
	l.b.Emit("%s = shl i256 %s, 1", twiceRem, absRem)

	negD := l.b.FreshReg()
	l.b.Emit("%s = sub i256 0, %s", negD, divisor)
	cmpDiv := l.b.FreshReg()
	l.b.Emit("%s = icmp sge i256 %s, 0", cmpDiv, divisor)
	absDiv := l.b.FreshReg()
	l.b.Emit("%s = select i1 %s, i256 %s, i256 %s", absDiv, cmpDiv, divisor, negD)

	gt := l.b.FreshReg()
	l.b.Emit("%s = icmp sgt i256 %s, %s", gt, twiceRem, absDiv)
	eq := l.b.FreshReg()
	l.b.Emit("%s = icmp eq i256 %s, %s", eq, twiceRem, absDiv)

	andLow := l.b.FreshReg()
	l.b.Emit("%s = and i256 %s, 1", andLow, quot)
	qOdd := l.b.FreshReg()
	l.b.Emit("%s = icmp ne i256 %s, 0", qOdd, andLow)

	tieRoundUp := l.b.FreshReg()
	l.b.Emit("%s = and i1 %s, %s", tieRoundUp, eq, qOdd)
	roundUp := l.b.FreshReg()
	l.b.Emit("%s = or i1 %s, %s", roundUp, gt, tieRoundUp)

	// The operand signs give the direction even when truncation gives zero.
	cmpNum := l.b.FreshReg()
	l.b.Emit("%s = icmp sge i256 %s, 0", cmpNum, numerator)
	negative := l.b.FreshReg()
	l.b.Emit("%s = xor i1 %s, %s", negative, cmpNum, cmpDiv)
	dirSign := l.b.FreshReg()
	l.b.Emit("%s = select i1 %s, i256 -1, i256 1", dirSign, negative)

	adj := l.b.FreshReg()
	l.b.Emit("%s = select i1 %s, i256 %s, i256 0", adj, roundUp, dirSign)
	rounded := l.b.FreshReg()
	l.b.Emit("%s = add i256 %s, %s", rounded, quot, adj)

	// Narrow to i128.
	r := l.b.FreshReg()
	l.b.Emit("%s = trunc i256 %s to i128", r, rounded)
	return value{reg: r, ty: "i128"}
}

// pow10Decimal returns the decimal string of 10^k, used as an i256
// immediate in delta arithmetic IR. Computed via repeated multiply
// for compile-time constants (k stays small — single-digit K covers
// every fixture in the corpus). Returns "0" for negative k (caller's
// bug).
func pow10Decimal(k int) string {
	if k < 0 {
		return "0"
	}
	if k == 0 {
		return "1"
	}
	s := "1"
	zeros := make([]byte, k)
	for i := range zeros {
		zeros[i] = '0'
	}
	return s + string(zeros)
}

// emitSeqEqInline emits an element-wise equality walk over two seq
// handles whose elements are object POINTERS compared by the resolved
// equality function eqFn (derived `_eq` / user `"=="` — see
// groupEqMangled). Equal lengths plus per-index eqFn calls decide it;
// any mismatch short-circuits FALSE. Used by the List `==` group/class
// element arm (finding #331). Returns the i1 result register.
func (l *lowerer) emitSeqEqInline(la, lb, eqFn string) string {
	naReg := l.seqCount(la)
	nbReg := l.seqCount(lb)
	resSlot := l.b.FreshReg()
	l.b.Emit("%s = alloca i1", resSlot)
	l.b.Emit("store i1 false, ptr %s", resSlot)
	iSlot := l.b.FreshReg()
	l.b.Emit("%s = alloca i64", iSlot)
	l.b.Emit("store i64 0, ptr %s", iSlot)
	lenEq := l.b.FreshReg()
	headL := l.b.FreshLabel("seqeq_head")
	bodyL := l.b.FreshLabel("seqeq_body")
	nextL := l.b.FreshLabel("seqeq_next")
	allL := l.b.FreshLabel("seqeq_all")
	doneL := l.b.FreshLabel("seqeq_done")
	l.b.Emit("%s = icmp eq i64 %s, %s", lenEq, naReg, nbReg)
	l.b.Emit("br i1 %s, label %%%s, label %%%s", lenEq, headL, doneL)
	l.b.StartBlock(headL)
	iV := l.b.FreshReg()
	l.b.EmitLoad(ir.Load{Dst: iV, Ty: "i64", Addr: iSlot})
	cmp := l.b.FreshReg()
	l.b.Emit("%s = icmp slt i64 %s, %s", cmp, iV, naReg)
	l.b.Emit("br i1 %s, label %%%s, label %%%s", cmp, bodyL, allL)
	l.b.StartBlock(bodyL)
	rawA := l.seqAt(la, iV)
	rawB := l.seqAt(lb, iV)
	ea := l.b.FreshReg()
	l.b.Emit("%s = inttoptr i64 %s to ptr", ea, rawA)
	eb := l.b.FreshReg()
	l.b.Emit("%s = inttoptr i64 %s to ptr", eb, rawB)
	eq := l.b.FreshReg()
	l.b.Emit("%s = call i1 %s(ptr %s, ptr %s)", eq, eqFn, ea, eb)
	l.b.Emit("br i1 %s, label %%%s, label %%%s", eq, nextL, doneL)
	l.b.StartBlock(nextL)
	nextI := l.b.FreshReg()
	l.b.Emit("%s = add i64 %s, 1", nextI, iV)
	l.b.Emit("store i64 %s, ptr %s", nextI, iSlot)
	l.b.Emit("br label %%%s", headL)
	l.b.StartBlock(allL)
	l.b.Emit("store i1 true, ptr %s", resSlot)
	l.b.Emit("br label %%%s", doneL)
	l.b.StartBlock(doneL)
	r := l.b.FreshReg()
	l.b.EmitLoad(ir.Load{Dst: r, Ty: "i1", Addr: resSlot})
	return r
}

// emitSetEqInline emits an order-insensitive structural equality walk
// over two set seq handles whose elements are object POINTERS compared
// by eqFn: equal counts, then every element of a must content-match
// some element of b (sets carry no duplicates). The COLLEQ group/class
// element arm — the runtime set_eq compares i64 slot identity, which
// only matches shared objects. Returns the i1 result register.
func (l *lowerer) emitSetEqInline(la, lb, eqFn string) string {
	naReg := l.seqCount(la)
	nbReg := l.seqCount(lb)
	resSlot := l.b.FreshReg()
	l.b.Emit("%s = alloca i1", resSlot)
	l.b.Emit("store i1 false, ptr %s", resSlot)
	iSlot := l.b.FreshReg()
	l.b.Emit("%s = alloca i64", iSlot)
	l.b.Emit("store i64 0, ptr %s", iSlot)
	jSlot := l.b.FreshReg()
	l.b.Emit("%s = alloca i64", jSlot)
	foundSlot := l.b.FreshReg()
	l.b.Emit("%s = alloca i1", foundSlot)
	lenEq := l.b.FreshReg()
	headL := l.b.FreshLabel("seteq_head")
	bodyL := l.b.FreshLabel("seteq_body")
	innerHeadL := l.b.FreshLabel("seteq_ihead")
	innerBodyL := l.b.FreshLabel("seteq_ibody")
	innerNextL := l.b.FreshLabel("seteq_inext")
	innerDoneL := l.b.FreshLabel("seteq_idone")
	nextL := l.b.FreshLabel("seteq_next")
	allL := l.b.FreshLabel("seteq_all")
	doneL := l.b.FreshLabel("seteq_done")
	l.b.Emit("%s = icmp eq i64 %s, %s", lenEq, naReg, nbReg)
	l.b.Emit("br i1 %s, label %%%s, label %%%s", lenEq, headL, doneL)
	l.b.StartBlock(headL)
	iV := l.b.FreshReg()
	l.b.EmitLoad(ir.Load{Dst: iV, Ty: "i64", Addr: iSlot})
	cmp := l.b.FreshReg()
	l.b.Emit("%s = icmp slt i64 %s, %s", cmp, iV, naReg)
	l.b.Emit("br i1 %s, label %%%s, label %%%s", cmp, bodyL, allL)
	l.b.StartBlock(bodyL)
	rawA := l.seqAt(la, iV)
	ea := l.b.FreshReg()
	l.b.Emit("%s = inttoptr i64 %s to ptr", ea, rawA)
	l.b.Emit("store i1 false, ptr %s", foundSlot)
	l.b.Emit("store i64 0, ptr %s", jSlot)
	l.b.Emit("br label %%%s", innerHeadL)
	l.b.StartBlock(innerHeadL)
	jV := l.b.FreshReg()
	l.b.EmitLoad(ir.Load{Dst: jV, Ty: "i64", Addr: jSlot})
	jc := l.b.FreshReg()
	l.b.Emit("%s = icmp slt i64 %s, %s", jc, jV, nbReg)
	l.b.Emit("br i1 %s, label %%%s, label %%%s", jc, innerBodyL, innerDoneL)
	l.b.StartBlock(innerBodyL)
	rawB := l.seqAt(lb, jV)
	eb := l.b.FreshReg()
	l.b.Emit("%s = inttoptr i64 %s to ptr", eb, rawB)
	eq := l.b.FreshReg()
	l.b.Emit("%s = call i1 %s(ptr %s, ptr %s)", eq, eqFn, ea, eb)
	hitL := l.b.FreshLabel("seteq_hit")
	l.b.Emit("br i1 %s, label %%%s, label %%%s", eq, hitL, innerNextL)
	l.b.StartBlock(hitL)
	l.b.Emit("store i1 true, ptr %s", foundSlot)
	l.b.Emit("br label %%%s", innerDoneL)
	l.b.StartBlock(innerNextL)
	jn := l.b.FreshReg()
	l.b.Emit("%s = add i64 %s, 1", jn, jV)
	l.b.Emit("store i64 %s, ptr %s", jn, jSlot)
	l.b.Emit("br label %%%s", innerHeadL)
	l.b.StartBlock(innerDoneL)
	fv := l.b.FreshReg()
	l.b.EmitLoad(ir.Load{Dst: fv, Ty: "i1", Addr: foundSlot})
	l.b.Emit("br i1 %s, label %%%s, label %%%s", fv, nextL, doneL)
	l.b.StartBlock(nextL)
	in := l.b.FreshReg()
	l.b.Emit("%s = add i64 %s, 1", in, iV)
	l.b.Emit("store i64 %s, ptr %s", in, iSlot)
	l.b.Emit("br label %%%s", headL)
	l.b.StartBlock(allL)
	l.b.Emit("store i1 true, ptr %s", resSlot)
	l.b.Emit("br label %%%s", doneL)
	l.b.StartBlock(doneL)
	r := l.b.FreshReg()
	l.b.EmitLoad(ir.Load{Dst: r, Ty: "i1", Addr: resSlot})
	return r
}

// emitCollEqInlineV is emitCollEqInline with the values compared by valEq
// (`i1 (ptr, ptr)` on the value slots, a boxed 128-bit value — finding
// #514) instead of by i64 slot when valEq is non-empty.
func (l *lowerer) emitCollEqInlineV(la, lb, eqFn, valEq string) string {
	naReg := l.seqCount(la)
	nbReg := l.seqCount(lb)
	resSlot := l.b.FreshReg()
	l.b.Emit("%s = alloca i1", resSlot)
	l.b.Emit("store i1 false, ptr %s", resSlot)
	iSlot := l.b.FreshReg()
	l.b.Emit("%s = alloca i64", iSlot)
	l.b.Emit("store i64 0, ptr %s", iSlot)
	jSlot := l.b.FreshReg()
	l.b.Emit("%s = alloca i64", jSlot)
	foundSlot := l.b.FreshReg()
	l.b.Emit("%s = alloca i1", foundSlot)
	lenEq := l.b.FreshReg()
	headL := l.b.FreshLabel("colleq_head")
	bodyL := l.b.FreshLabel("colleq_body")
	innerHeadL := l.b.FreshLabel("colleq_ihead")
	innerBodyL := l.b.FreshLabel("colleq_ibody")
	innerNextL := l.b.FreshLabel("colleq_inext")
	innerDoneL := l.b.FreshLabel("colleq_idone")
	valEqL := l.b.FreshLabel("colleq_valeq")
	nextL := l.b.FreshLabel("colleq_next")
	allL := l.b.FreshLabel("colleq_all")
	doneL := l.b.FreshLabel("colleq_done")
	l.b.Emit("%s = icmp eq i64 %s, %s", lenEq, naReg, nbReg)
	l.b.Emit("br i1 %s, label %%%s, label %%%s", lenEq, headL, doneL)
	l.b.StartBlock(headL)
	iV := l.b.FreshReg()
	l.b.EmitLoad(ir.Load{Dst: iV, Ty: "i64", Addr: iSlot})
	cmp := l.b.FreshReg()
	l.b.Emit("%s = icmp slt i64 %s, %s", cmp, iV, naReg)
	l.b.Emit("br i1 %s, label %%%s, label %%%s", cmp, bodyL, allL)
	l.b.StartBlock(bodyL)
	rawKA := l.seqAt(la, iV)
	iv1 := l.b.FreshReg()
	l.b.Emit("%s = add i64 %s, 1", iv1, iV)
	rawVA := l.seqAt(la, iv1)
	ka := l.b.FreshReg()
	l.b.Emit("%s = inttoptr i64 %s to ptr", ka, rawKA)
	l.b.Emit("store i1 false, ptr %s", foundSlot)
	l.b.Emit("store i64 0, ptr %s", jSlot)
	l.b.Emit("br label %%%s", innerHeadL)
	l.b.StartBlock(innerHeadL)
	jV := l.b.FreshReg()
	l.b.EmitLoad(ir.Load{Dst: jV, Ty: "i64", Addr: jSlot})
	jc := l.b.FreshReg()
	l.b.Emit("%s = icmp slt i64 %s, %s", jc, jV, nbReg)
	l.b.Emit("br i1 %s, label %%%s, label %%%s", jc, innerBodyL, innerDoneL)
	l.b.StartBlock(innerBodyL)
	rawKB := l.seqAt(lb, jV)
	kb := l.b.FreshReg()
	l.b.Emit("%s = inttoptr i64 %s to ptr", kb, rawKB)
	eq := l.b.FreshReg()
	l.b.Emit("%s = call i1 %s(ptr %s, ptr %s)", eq, eqFn, ka, kb)
	l.b.Emit("br i1 %s, label %%%s, label %%%s", eq, valEqL, innerNextL)
	l.b.StartBlock(valEqL)
	jv1 := l.b.FreshReg()
	l.b.Emit("%s = add i64 %s, 1", jv1, jV)
	rawVB := l.seqAt(lb, jv1)
	vEq := ""
	if valEq != "" {
		pva := l.b.FreshReg()
		l.b.Emit("%s = inttoptr i64 %s to ptr", pva, rawVA)
		pvb := l.b.FreshReg()
		l.b.Emit("%s = inttoptr i64 %s to ptr", pvb, rawVB)
		vEq = l.b.FreshReg()
		l.b.Emit("%s = call i1 %s(ptr %s, ptr %s)", vEq, valEq, pva, pvb)
	} else {
		vEq = l.b.FreshReg()
		l.b.Emit("%s = icmp eq i64 %s, %s", vEq, rawVA, rawVB)
	}
	// Key matched: the entry matches iff the values agree (keys are
	// unique, so a value mismatch is terminal FALSE).
	hitL := l.b.FreshLabel("colleq_hit")
	l.b.Emit("br i1 %s, label %%%s, label %%%s", vEq, hitL, doneL)
	l.b.StartBlock(hitL)
	l.b.Emit("store i1 true, ptr %s", foundSlot)
	l.b.Emit("br label %%%s", innerDoneL)
	l.b.StartBlock(innerNextL)
	jn := l.b.FreshReg()
	l.b.Emit("%s = add i64 %s, 2", jn, jV)
	l.b.Emit("store i64 %s, ptr %s", jn, jSlot)
	l.b.Emit("br label %%%s", innerHeadL)
	l.b.StartBlock(innerDoneL)
	fv := l.b.FreshReg()
	l.b.EmitLoad(ir.Load{Dst: fv, Ty: "i1", Addr: foundSlot})
	l.b.Emit("br i1 %s, label %%%s, label %%%s", fv, nextL, doneL)
	l.b.StartBlock(nextL)
	in := l.b.FreshReg()
	l.b.Emit("%s = add i64 %s, 2", in, iV)
	l.b.Emit("store i64 %s, ptr %s", in, iSlot)
	l.b.Emit("br label %%%s", headL)
	l.b.StartBlock(allL)
	l.b.Emit("store i1 true, ptr %s", resSlot)
	l.b.Emit("br label %%%s", doneL)
	l.b.StartBlock(doneL)
	r := l.b.FreshReg()
	l.b.EmitLoad(ir.Load{Dst: r, Ty: "i1", Addr: resSlot})
	return r
}

// deltaContextFor returns the delta TypeInfo the lowerer should use
// when scaling literal operands of a binary expression, or nil if
// neither operand is delta-typed. Used by lowerBinary to ensure a
// literal like `4.00` on the RHS of `Currency × 4.00` lowers to the
// i128 scaled immediate at the Currency type's K, rather than to a
// double (which would then hit the generic coerce path and emit an
// invalid `zext double to i128`). M1 of finding #52.
// unscaledIntOperand reports whether e is an integer-typed operand of a
// delta product that lowers unscaled: a non-literal value of an integer
// range type (a literal takes the delta's scale, tryDeltaLiteralConvert).
func (l *lowerer) unscaledIntOperand(e parse.Expr) bool {
	for {
		u, ok := e.(*parse.UnaryExpr)
		if !ok {
			break
		}
		e = u.X
	}
	switch e.(type) {
	case *parse.IntLiteral, *parse.RealLiteral:
		return false
	}
	ti := l.cr.TypeOf[e]
	return ti != nil && !check.IsExact(ti) && (ti.Kind == check.TkIntegral || ti.Kind == check.TkRange)
}

func (l *lowerer) deltaContextFor(lhs, rhs parse.Expr) *check.TypeInfo {
	if ti := l.cr.TypeOf[lhs]; check.IsExact(ti) {
		return ti
	}
	if ti := l.cr.TypeOf[rhs]; check.IsExact(ti) {
		return ti
	}
	// Finding #320: a `?`-narrowed optional delta (`if r? … r == 0.10`)
	// still types as @Money (TkRef); its payload is the delta, so the
	// literal operand must scale to i128 like any delta comparison.
	if ti := l.cr.TypeOf[lhs]; ti != nil && ti.Kind == check.TkRef && check.IsExact(ti.Elem) {
		return ti.Elem
	}
	if ti := l.cr.TypeOf[rhs]; ti != nil && ti.Kind == check.TkRef && check.IsExact(ti.Elem) {
		return ti.Elem
	}
	// DSL-bound elements (`it` / the .from alias / a bare field) type
	// TkBad; recover the delta element type from the DSL context so
	// `items.where(it > 0.10)` over List(Money) scales the literal
	// (the regenerated QUERYOPS-Delta matrix cell — the #308/#334
	// dispatch fallback applied to the delta context).
	if ti := l.dslIdentTypeOf(lhs); check.IsExact(ti) {
		return ti
	}
	if ti := l.dslIdentTypeOf(rhs); check.IsExact(ti) {
		return ti
	}
	return nil
}

// lowerExprMaybeDelta lowers e, scaling a literal operand to i128 at
// `ctx.DecScale` when ctx is non-nil and e is a literal. Otherwise
// delegates to the generic lowerExprV. This is the M1 hook for delta
// arithmetic: a Brava expression like `price /= 4.00` where price is
// a delta-typed slot must lower the `4.00` literal to its i128
// scaled immediate rather than to a double.
func (l *lowerer) lowerExprMaybeDelta(e parse.Expr, ctx *check.TypeInfo) value {
	if ctx == nil {
		return l.lowerExprV(e)
	}
	if v, ok := l.tryDeltaLiteralConvert(e, ctx); ok {
		return v
	}
	return l.lowerExprV(e)
}

// emitDivZeroCheck emits a guard that panics if the divisor is zero.
// Panic name "DivisionByZero" matches the closed catalogue entry in
// docs/spec/15_panic.md §15.6.
func (l *lowerer) emitDivZeroCheck(divisor, ty string) {
	isZero := l.b.FreshReg()
	okL := l.b.FreshLabel("div_ok")
	failL := l.b.FreshLabel("div_zero")
	l.b.Emit("%s = icmp eq %s %s, 0", isZero, ty, divisor)
	l.checkBranch(facts.CheckDivZero, isZero, false, okL, failL, panicWith("DivisionByZero"))
	l.b.StartBlock(okL)
}

// emitSdivOverflowCheck panics RangeOverflow when the dividend a is the
// smallest value of ty and the divisor b is -1 (finding #2092): the
// quotient, 2 ** (w - 1), does not fit ty, `sdiv` of those operands is
// undefined in LLVM and x86 `idiv` faults. It is the storage width's
// implementation limit, as emitOverflowArith's (R-00-VERIFY-11: no
// obligation stands behind it, so it is always evaluated). left and right,
// when known, are the operand expressions: the check is left out when the
// checker's interval of either excludes the failing operand (the dividend
// above the minimum, or the divisor never -1).
func (l *lowerer) emitSdivOverflowCheck(a, b, ty string, left, right parse.Expr) {
	bits := uint(64)
	if ty == "i128" {
		bits = 128
	}
	minV := new(big.Int).Neg(new(big.Int).Lsh(big.NewInt(1), bits-1))
	if left != nil {
		if iv, ok := check.IntIntervalOf(l.cr, left); ok && !iv.Runtime && iv.Lo != nil && iv.Lo.Cmp(minV) > 0 {
			return
		}
	}
	if right != nil {
		if iv, ok := check.IntIntervalOf(l.cr, right); ok && !iv.Runtime && iv.Lo != nil && iv.Hi != nil &&
			(iv.Lo.Cmp(big.NewInt(-1)) > 0 || iv.Hi.Cmp(big.NewInt(-1)) < 0) {
			return
		}
	}
	isMin, isNeg1, both := l.b.FreshReg(), l.b.FreshReg(), l.b.FreshReg()
	okL, failL := l.b.FreshLabel("sdiv_ok"), l.b.FreshLabel("sdiv_ov")
	l.b.Emit("%s = icmp eq %s %s, %s", isMin, ty, a, minV.String())
	l.b.Emit("%s = icmp eq %s %s, -1", isNeg1, ty, b)
	l.b.Emit("%s = and i1 %s, %s", both, isMin, isNeg1)
	l.checkBranch(facts.CheckLimit, both, false, okL, failL, panicWith("RangeOverflow"))
	l.b.StartBlock(okL)
}

// maskShiftCount is a Hardware shift count, rotation count or bit position
// taken modulo the type's bit width (R-17-HW-5; the widths are 8, 16, 32
// and 64): the count and (width - 1), so a count past the width wraps and
// the operation never panics.
func (l *lowerer) maskShiftCount(amtReg string, bitWidth int) string {
	r := l.b.FreshReg()
	l.b.Emit("%s = and i64 %s, %d", r, amtReg, bitWidth-1)
	return r
}

// emitShiftBoundsCheck checks the full shift amount before coercing it
// to the operand width. Unsigned comparison also rejects negative amounts.
func (l *lowerer) emitShiftBoundsCheck(amount value, bitWidth int) {
	tooWide := l.b.FreshReg()
	okL := l.b.FreshLabel("shift_ok")
	panicL := l.b.FreshLabel("shift_wide")
	l.b.Emit("%s = icmp uge %s %s, %d", tooWide, amount.ty, amount.reg, bitWidth)
	l.checkBranch(facts.CheckShift, tooWide, false, okL, panicL, panicWith("RangeOverflow"))
	l.b.StartBlock(okL)
}

// emitOverflowArith emits overflow-checked integer arithmetic using
// LLVM's llvm.s{add,sub,mul}.with.overflow.i64 intrinsics. If the
// overflow flag is set the program panics. When countable is true an
// additional non-negativity check is emitted on the result.
func (l *lowerer) emitOverflowArith(op scan.TokenKind, a, b string, countable bool) value {
	var intrinsic string
	switch op {
	case scan.PLUS:
		intrinsic = "llvm.sadd.with.overflow.i64"
	case scan.MINUS:
		intrinsic = "llvm.ssub.with.overflow.i64"
	case scan.STAR:
		intrinsic = "llvm.smul.with.overflow.i64"
	}
	l.ensureExtern("@" + intrinsic)
	pair := l.b.FreshReg()
	l.b.Emit("%s = call {i64, i1} @%s(i64 %s, i64 %s)", pair, intrinsic, a, b)
	res := l.b.FreshReg()
	l.b.Emit("%s = extractvalue {i64, i1} %s, 0", res, pair)
	ov := l.b.FreshReg()
	l.b.Emit("%s = extractvalue {i64, i1} %s, 1", ov, pair)
	panicL := l.b.FreshLabel("panic_ov")
	okL := l.b.FreshLabel("ov_ok")
	l.checkBranch(facts.CheckLimit, ov, false, okL, panicL, panicWith("RangeOverflow"))
	l.b.StartBlock(okL)
	if countable {
		neg := l.b.FreshReg()
		negL := l.b.FreshLabel("panic_neg")
		posL := l.b.FreshLabel("cnt_ok")
		l.b.Emit("%s = icmp slt i64 %s, 0", neg, res)
		// a Countable is not negative: the proof's obligation at the
		// operation (core countableResult, finding #2380 ruling 3)
		l.checkBranch(facts.CheckRange, neg, false, posL, negL, panicWith("RangeOverflow"))
		l.b.StartBlock(posL)
	}
	return value{reg: res, ty: "i64"}
}

// lowerShortCircuitAnd emits a short-circuit `and`: if LHS is false,
// skip RHS entirely and produce false.
// identNarrowed reports whether e is an identifier currently narrowed to
// a variant inside a `case … when` arm (finding #277). Such a subject's
// TypeOf is still the union, but it lowers to the variant payload, so the
// union tag+payload equality arm must not fire on it.
func (l *lowerer) identNarrowed(e parse.Expr) bool {
	id, ok := e.(*parse.IdentExpr)
	if !ok {
		return false
	}
	_, narrowed := l.narrowedVariants[id.Name.Name]
	return narrowed
}

func (l *lowerer) lowerShortCircuitAnd(x *parse.BinaryExpr) value {
	lhs := l.lowerExprV(x.Left)
	lhsCond := asI1(l.b, lhs)
	evalRhs := l.b.FreshLabel("and_rhs")
	short := l.b.FreshLabel("and_short")
	merge := l.b.FreshLabel("and_merge")
	l.b.Emit("br i1 %s, label %%%s, label %%%s", lhsCond, evalRhs, short)
	l.b.StartBlock(evalRhs)
	rhs := l.lowerExprV(x.Right)
	rhsCond := asI1(l.b, rhs)
	rhsBlock := l.b.Block.Label
	l.b.Emit("br label %%%s", merge)
	l.b.StartBlock(short)
	l.b.Emit("br label %%%s", merge)
	l.b.StartBlock(merge)
	r := l.b.FreshReg()
	l.b.Emit("%s = phi i1 [false, %%%s], [%s, %%%s]", r, short, rhsCond, rhsBlock)
	return value{reg: r, ty: "i1"}
}

// lowerShortCircuitOr emits a short-circuit `or`: if LHS is true,
// skip RHS entirely and produce true.
func (l *lowerer) lowerShortCircuitOr(x *parse.BinaryExpr) value {
	lhs := l.lowerExprV(x.Left)
	lhsCond := asI1(l.b, lhs)
	short := l.b.FreshLabel("or_short")
	evalRhs := l.b.FreshLabel("or_rhs")
	merge := l.b.FreshLabel("or_merge")
	l.b.Emit("br i1 %s, label %%%s, label %%%s", lhsCond, short, evalRhs)
	l.b.StartBlock(evalRhs)
	rhs := l.lowerExprV(x.Right)
	rhsCond := asI1(l.b, rhs)
	rhsBlock := l.b.Block.Label
	l.b.Emit("br label %%%s", merge)
	l.b.StartBlock(short)
	l.b.Emit("br label %%%s", merge)
	l.b.StartBlock(merge)
	r := l.b.FreshReg()
	l.b.Emit("%s = phi i1 [true, %%%s], [%s, %%%s]", r, short, rhsCond, rhsBlock)
	return value{reg: r, ty: "i1"}
}

var intCompareOps = map[scan.TokenKind]string{
	scan.EQEQ:    "icmp eq",
	scan.SLASHEQ: "icmp ne",
	scan.LT:      "icmp slt",
	scan.GT:      "icmp sgt",
	scan.LTEQ:    "icmp sle",
	scan.GTEQ:    "icmp sge",
}

var floatCompareOps = map[scan.TokenKind]string{
	scan.EQEQ:    "fcmp oeq",
	scan.SLASHEQ: "fcmp one",
	scan.LT:      "fcmp olt",
	scan.GT:      "fcmp ogt",
	scan.LTEQ:    "fcmp ole",
	scan.GTEQ:    "fcmp oge",
}

// compareOp returns the LLVM compare mnemonic for a Brava comparison
// token, given the operand LLVM type.
func compareOp(op scan.TokenKind, ty string) string {
	if ty == "double" {
		return floatCompareOps[op]
	}
	switch ty {
	case "i1", "i8", "i16", "i32":
		// A sub-word value is a Byte, an enumeration ordinal or a
		// Boolean, never negative: it orders unsigned. Signed, a Byte of
		// 200 was less than Byte(6) (`icmp sgt i8`), in a `where`, a
		// `for` element and a plain local alike.
		return unsignedCompareOps[op]
	}
	return intCompareOps[op]
}

var unsignedCompareOps = map[scan.TokenKind]string{
	scan.EQEQ:    "icmp eq",
	scan.SLASHEQ: "icmp ne",
	scan.LT:      "icmp ult",
	scan.GT:      "icmp ugt",
	scan.LTEQ:    "icmp ule",
	scan.GTEQ:    "icmp uge",
}

// isWideInt reports whether e is integer `+ - *` whose worst-case range,
// from its operands' declared ranges, needs more than 64 bits (finding
// #453). Such a sub-expression is evaluated at 128 bits; the checker has
// already rejected one past the 128-bit ceiling (E_INTEGER_CEILING).
func (l *lowerer) isWideInt(e parse.Expr) bool {
	if _, ok := check.IsIntArith(e); !ok {
		return false
	}
	iv, ok := check.IntIntervalOf(l.cr, e)
	return ok && !iv.FitsI64()
}

// lowerWide evaluates an integer expression as an i128 register: integer
// `+ - *` recursively at 128 bits, a static value as its exact immediate
// (`2 ** 64`), any other operand at its own width, extended by its
// reading — zero-extended for an unsigned 64-bit word (finding #506),
// sign-extended otherwise.
func (l *lowerer) lowerWide(e parse.Expr) string {
	if power, ok := e.(*parse.BinaryExpr); ok && power.Op == scan.STARSTAR {
		if word := l.cr.TypeOf[power.Left]; check.IsFixedHardwareInteger(word) {
			base, exponent := l.lowerWide(power.Left), l.lowerWide(power.Right)
			return l.readHardwarePower(l.emitIntPow(base, exponent), word, "i128").reg
		}
	}
	if c, ok := l.staticI128(e); ok {
		return c
	}
	if u, ok := e.(*parse.UnaryExpr); ok && u.Op == scan.MINUS {
		if ti := l.cr.TypeOf[u.X]; ti == nil || (ti.Kind != check.TkDecimal && ti.Kind != check.TkReal) {
			a := l.lowerWide(u.X)
			r := l.b.FreshReg()
			l.b.Emit("%s = sub i128 0, %s", r, a)
			return r
		}
	}
	if b, ok := check.IsIntArith(e); ok {
		if _, known := check.IntIntervalOf(l.cr, e); known || l.hasWideOperand(e) {
			a := l.lowerWide(b.Left)
			c := l.lowerWide(b.Right)
			ua := l.regUnsigned(a) || l.exprReadsUnsigned(b.Left)
			uc := l.regUnsigned(c) || l.exprReadsUnsigned(b.Right)
			if ures := l.exprReadsUnsigned(e); ua || uc || ures {
				// A reading past the signed 128-bit word (finding #722).
				return l.emitWideArithMixed(b.Op, a, ua, c, uc, ures)
			}
			return l.emitWideArith(b.Op, a, c)
		}
	}
	// A narrowed `@T` read after its `?` guard arrives here already as
	// its T payload, a wide one at 128 bits (lowerIdent's
	// narrowedPayload, findings #538/#548), so it keeps its width.
	v := l.lowerExprV(e)
	if v.ty != "i128" {
		v = value{reg: coerce(l.b, v, "i64"), ty: "i64"}
	}
	return l.liftI128(v, l.isWordExpr(e) || isHwUint64(l.cr.TypeOf[e]))
}

// emitWideArith emits a + b, a - b or a * b on i128 registers. It never
// wraps silently: an overflow is only reachable for a worst case at the
// very edge of 128 bits (unsigned 128-bit magnitudes), and panics.
func (l *lowerer) emitWideArith(op scan.TokenKind, a, c string) string {
	if op == scan.STARSTAR {
		return l.emitIntPow(a, c) // the worst case fits 128 bits (the ceiling)
	}
	var intr string
	switch op {
	case scan.PLUS:
		intr = "llvm.sadd.with.overflow.i128"
	case scan.MINUS:
		intr = "llvm.ssub.with.overflow.i128"
	default:
		intr = "llvm.smul.with.overflow.i128"
	}
	l.ensureExtern("@" + intr)
	pair := l.b.FreshReg()
	l.b.Emit("%s = call {i128, i1} @%s(i128 %s, i128 %s)", pair, intr, a, c)
	res := l.b.FreshReg()
	l.b.Emit("%s = extractvalue {i128, i1} %s, 0", res, pair)
	ov := l.b.FreshReg()
	l.b.Emit("%s = extractvalue {i128, i1} %s, 1", ov, pair)
	bad := l.b.FreshLabel("wide_ov")
	ok := l.b.FreshLabel("wide_ok")
	l.checkBranch(facts.CheckLimit, ov, false, ok, bad, panicWith("RangeOverflow"))
	l.b.StartBlock(ok)
	return res
}

// narrowWide brings a 128-bit intermediate back to the 64-bit word the
// rest of the lowering uses, panicking RangeOverflow when the exact
// value does not fit (it would not fit any 64-bit binding either).
func (l *lowerer) narrowWide(reg string) value {
	if l.regUnsigned(reg) {
		l.emitI136BoundCheck(reg, true, minI64, big.NewInt(1<<63-1), "RangeOverflow")
		r := l.b.FreshReg()
		l.b.Emit("%s = trunc i128 %s to i64", r, reg)
		return value{reg: r, ty: "i64"}
	}
	lo := l.b.FreshReg()
	hi := l.b.FreshReg()
	out := l.b.FreshReg()
	l.b.Emit("%s = icmp slt i128 %s, -9223372036854775808", lo, reg)
	l.b.Emit("%s = icmp sgt i128 %s, 9223372036854775807", hi, reg)
	l.b.Emit("%s = or i1 %s, %s", out, lo, hi)
	bad := l.b.FreshLabel("wide_narrow_fail")
	ok := l.b.FreshLabel("wide_narrow_ok")
	l.checkBranch(facts.CheckLimit, out, false, ok, bad, panicWith("RangeOverflow"))
	l.b.StartBlock(ok)
	r := l.b.FreshReg()
	l.b.Emit("%s = trunc i128 %s to i64", r, reg)
	return value{reg: r, ty: "i64"}
}

func isIntCompare(op scan.TokenKind) bool {
	switch op {
	case scan.EQEQ, scan.SLASHEQ, scan.LT, scan.GT, scan.LTEQ, scan.GTEQ:
		return true
	}
	return false
}

func intComparePred(op scan.TokenKind) string {
	switch op {
	case scan.EQEQ:
		return "eq"
	case scan.SLASHEQ:
		return "ne"
	case scan.LT:
		return "slt"
	case scan.GT:
		return "sgt"
	case scan.LTEQ:
		return "sle"
	}
	return "sge"
}

// realArithV is real (double) arithmetic `lhs op rhs` of x on its operands'
// values: the zero-divisor guards, binary32 rounding of a digits 1..6
// result, and the approximate result checks (emitApproxResultChecks: the
// declared range unless x is an intermediate, R-02-ARITH-5,
// markIntermediates). One definition for the old
// lowering and the OIR emitter (docs/spec/design/decisions.md R7).
func (l *lowerer) realArithV(x *parse.BinaryExpr, lhs, rhs value, bound *check.TypeInfo) value {
	if x.Op == scan.SLASH && (isExactDecimalLHS(l.cr, x.Left) || check.IsApproximate(l.cr.TypeOf[x])) {
		// A zero divisor panics DivisionByZero (R-09-DIV-7 on approximate
		// operands, finding #191; R-02-EXACT_DEC-4), `0.0 / 0.0` among
		// them: it is a zero divisor, never a NaN (R-02-FLOAT-NAN).
		l.emitFloatDivZeroCheck(rhs.reg)
	}
	if check.IsSingle(l.cr.TypeOf[x]) {
		// A literal operand takes the binary32 type (finding #606).
		if literalOperand(l, x.Left) {
			lhs = value{reg: l.roundSingle(lhs.reg), ty: "double"}
		}
		if literalOperand(l, x.Right) {
			rhs = value{reg: l.roundSingle(rhs.reg), ty: "double"}
		}
	}
	r := l.b.FreshReg()
	switch x.Op {
	case scan.PLUS:
		l.b.Emit("%s = fadd double %s, %s", r, lhs.reg, rhs.reg)
	case scan.MINUS:
		l.b.Emit("%s = fsub double %s, %s", r, lhs.reg, rhs.reg)
	case scan.STAR:
		l.b.Emit("%s = fmul double %s, %s", r, lhs.reg, rhs.reg)
	case scan.SLASH:
		l.b.Emit("%s = fdiv double %s, %s", r, lhs.reg, rhs.reg)
	case scan.STARSTAR:
		// Finding #224: approximate (`digits`) exponentiation. Its domain
		// (R-17-MATH-4) and its fit (R-02-FLOAT-CEILING) are proof
		// obligations; the result checks below hold it to the range.
		// Finding #442: llvm.pow.f64 expands to a C `pow` libcall that
		// nothing on the link line provides (no libm, R-00-NOC-1), so
		// call the runtime's own Brava implementation instead
		// (runtime/realpow.brava). An integral exponent is exact
		// square-and-multiply there, so a negative base works.
		fn := "@brava_rt_real_pow"
		if check.IsSingle(l.cr.TypeOf[x]) {
			fn = "@brava_rt_real_pow32" // rounded once to binary32 (finding #617)
		}
		l.ensureExtern(fn)
		l.b.Emit("%s = call double %s(double %s, double %s)", r, fn, lhs.reg, rhs.reg)
	default:
		// Finding #222: never fabricate a no-op. Every real operator the
		// checker admits is handled above; a hit here means the checker
		// let through an op the lowerer does not model. Abort loudly.
		panic(fmt.Sprintf("lowerBinary: unhandled real op %v", x.Op))
	}
	// The result checks of an approximate operation (emitApproxResultChecks):
	// the declared range where the result is bound, nothing more in a
	// proven unit (R-02-FLOAT-NAN, R-02-FLOAT-CEILING). Exact-decimal
	// `digits N` types lower to double today but are handled separately
	// (finding #52, rationale-closed); no check is emitted for them.
	if check.IsSingle(l.cr.TypeOf[x]) {
		r = l.roundSingle(r) // binary32 result (finding #606)
	}
	if check.IsApproximate(l.cr.TypeOf[x]) {
		if l.intermediates[x] {
			bound = nil // an intermediate: no range (R-02-FLOAT-INF)
		}
		l.emitApproxResultChecks(r, bound)
	}
	return value{reg: r, ty: "double"}
}

// collCompareV is a comparison of two Lists (element-wise `==`, `<>`, and
// the lexicographic order, R-17-LIST-5/9) of type st, or of two Sets or
// Maps (structural `==` / `<>`, R-17-SET-5, R-17-MAP-6) of type stc, on
// the lowered operands; false for another type. Shared by both paths.
func (l *lowerer) collCompareV(op scan.TokenKind, st, stc *check.TypeInfo, lhs, rhs value) (value, bool) {
	st, stc = check.AsList(st), check.AsList(stc) // a String is a List(CodePoint)
	x := struct{ Op scan.TokenKind }{op}
	// A collection holding Sets, Maps, unions or Lists that are not Lists of
	// words compares each element by its own equality, to any depth
	// (finding #1580): a generated function composed from the elements'.
	if x.Op == scan.EQEQ || x.Op == scan.SLASHEQ {
		for _, ct := range []*check.TypeInfo{st, stc} {
			if !needsDeepEq(ct) {
				continue
			}
			la := coerce(l.b, lhs, "ptr")
			lb := coerce(l.b, rhs, "ptr")
			if r, ok := l.deepEqCall(ct, la, lb); ok {
				if x.Op == scan.SLASHEQ {
					ne := l.b.FreshReg()
					l.b.Emit("%s = xor i1 %s, true", ne, r)
					return value{reg: ne, ty: "i1"}, true
				}
				return value{reg: r, ty: "i1"}, true
			}
		}
	}
	if st != nil && needsDeepLt(st) {
		switch x.Op {
		case scan.LT, scan.GT, scan.LTEQ, scan.GTEQ:
			if ltFn, ok := l.slotLtFn(st); ok {
				la := coerce(l.b, lhs, "ptr")
				lb := coerce(l.b, rhs, "ptr")
				a, b := la, lb
				if x.Op == scan.GT || x.Op == scan.LTEQ { // a > b is b < a; a <= b is not (b < a)
					a, b = lb, la
				}
				r := l.b.FreshReg()
				l.b.Emit("%s = call i1 %s(ptr %s, ptr %s)", r, ltFn, a, b)
				if x.Op == scan.LTEQ || x.Op == scan.GTEQ {
					ne := l.b.FreshReg()
					l.b.Emit("%s = xor i1 %s, true", ne, r)
					return value{reg: ne, ty: "i1"}, true
				}
				return value{reg: r, ty: "i1"}, true
			}
		}
	}
	switch x.Op {
	case scan.EQEQ, scan.SLASHEQ, scan.LT, scan.GT, scan.LTEQ, scan.GTEQ:
		if st != nil && st.Kind == check.TkSequence {
			la := coerce(l.b, lhs, "ptr")
			lb := coerce(l.b, rhs, "ptr")
			// Element-kind suffix shared by the eq and lt primitives.
			suffix := seqLtSuffix(setElemType(st))
			switch x.Op {
			case scan.EQEQ, scan.SLASHEQ:
				// Finding #331: group / class elements compare by the
				// type's own equality (derived _eq / user "==") via an
				// inline element walk — the i64 slot compare inside
				// seq_eq reduced them to pointer identity, so two
				// independently-built equal List(Pair) values compared
				// unequal. Mirrors the #312 inline membership probe.
				if et := setElemType(st); byContent(et) {
					if eqFn, ok := l.groupEqMangled(et); ok {
						r := l.emitSeqEqInline(la, lb, eqFn)
						if x.Op == scan.SLASHEQ {
							ne := l.b.FreshReg()
							l.b.Emit("%s = xor i1 %s, true", ne, r)
							return value{reg: ne, ty: "i1"}, true
						}
						return value{reg: r, ty: "i1"}, true
					}
				}
				// a List of Lists (a List(String) among them) compares
				// each pair by seq_eq (seq_eq_nested)
				eqFn := "@brava_rt_seq_eq"
				if suffix == "_nested" {
					eqFn = "@brava_rt_seq_eq_nested"
				}
				l.ensureExtern(eqFn)
				r := l.b.FreshReg()
				l.b.Emit("%s = call i1 %s(ptr %s, ptr %s)", r, eqFn, la, lb)
				if x.Op == scan.SLASHEQ {
					ne := l.b.FreshReg()
					l.b.Emit("%s = xor i1 %s, true", ne, r)
					return value{reg: ne, ty: "i1"}, true
				}
				return value{reg: r, ty: "i1"}, true
			case scan.LT, scan.GT, scan.LTEQ, scan.GTEQ:
				ltFn := "@brava_rt_seq_lt" + suffix
				l.ensureExtern(ltFn)
				r := l.b.FreshReg()
				switch x.Op {
				case scan.LT: // a < b
					l.b.Emit("%s = call i1 %s(ptr %s, ptr %s)", r, ltFn, la, lb)
					return value{reg: r, ty: "i1"}, true
				case scan.GT: // a > b ≡ lt(b, a)
					l.b.Emit("%s = call i1 %s(ptr %s, ptr %s)", r, ltFn, lb, la)
					return value{reg: r, ty: "i1"}, true
				case scan.LTEQ: // a <= b ≡ not lt(b, a)
					l.b.Emit("%s = call i1 %s(ptr %s, ptr %s)", r, ltFn, lb, la)
					le := l.b.FreshReg()
					l.b.Emit("%s = xor i1 %s, true", le, r)
					return value{reg: le, ty: "i1"}, true
				case scan.GTEQ: // a >= b ≡ not lt(a, b)
					l.b.Emit("%s = call i1 %s(ptr %s, ptr %s)", r, ltFn, la, lb)
					ge := l.b.FreshReg()
					l.b.Emit("%s = xor i1 %s, true", ge, r)
					return value{reg: ge, ty: "i1"}, true
				}
			}
		}
	}
	// Finding #319: Set and Map `==` / `<>` compare structurally —
	// same elements regardless of insertion order (R-17-SET-5), same
	// keys with the same value per key (R-17-MAP-6). Without this arm
	// both operands coerced to i64 pointers and the icmp below reduced
	// the compare to handle identity (only `u == u` was TRUE). Elements /
	// keys that are Lists of words (Strings among them) route to the
	// content-comparing _seq variants (seqByContent); group /
	// class elements / keys compare by CONTENT via an inline walk
	// calling the type's `_eq` (the COLLEQ matrix cells — the runtime
	// kernels cannot name a user type's equality).
	switch x.Op {
	case scan.EQEQ, scan.SLASHEQ:
		if st := stc; st != nil &&
			(st.Kind == check.TkSet || st.Kind == check.TkCollection) {
			la := coerce(l.b, lhs, "ptr")
			lb := coerce(l.b, rhs, "ptr")
			negate := func(r string) value {
				if x.Op == scan.SLASHEQ {
					ne := l.b.FreshReg()
					l.b.Emit("%s = xor i1 %s, true", ne, r)
					return value{reg: ne, ty: "i1"}
				}
				return value{reg: r, ty: "i1"}
			}
			if st.Kind == check.TkSet {
				if et := setElemType(st); byContent(et) {
					if groupEq, ok2 := l.groupEqMangled(et); ok2 {
						return negate(l.emitSetEqInline(la, lb, groupEq)), true
					}
				}
			}
			if st.Kind == check.TkCollection {
				keyTy := st.Key
				if keyTy == nil && len(st.Params) > 0 {
					keyTy = st.Params[0]
				}
				valEq := ""
				if vt := collValueType(st); isBoxedElem(vt) || isOptElem(vt) {
					valEq, _ = l.groupEqMangled(vt) // boxed values (finding #514)
				}
				if byContent(keyTy) {
					if groupEq, ok2 := l.groupEqMangled(keyTy); ok2 {
						return negate(l.emitCollEqInlineV(la, lb, groupEq, valEq)), true
					}
				}
				if valEq != "" {
					// A List key (a String among them) matches by content
					// (finding #543: the String-keyed form compared boxed
					// values by slot).
					keyEq := l.box128Fn("raw")
					if seqByContent(keyTy) {
						l.ensureExtern("@brava_rt_seq_eq")
						keyEq = "@brava_rt_seq_eq"
					}
					return negate(l.emitCollEqInlineV(la, lb, keyEq, valEq)), true
				}
			}
			eqFn := ""
			if st.Kind == check.TkSet {
				eqFn = "@brava_rt_set_eq"
				if seqByContent(setElemType(st)) {
					eqFn = "@brava_rt_set_eq_seq"
				}
			} else {
				eqFn = "@brava_rt_coll_eq"
				keyTy := st.Key
				if keyTy == nil && len(st.Params) > 0 {
					keyTy = st.Params[0]
				}
				if seqByContent(keyTy) {
					eqFn = "@brava_rt_coll_eq_seq"
				}
				// Finding #407: List VALUES (Strings among them) compare
				// by content via the kind-aware runtime walk — the legacy
				// pair compared value slots raw (pointer identity).
				valTy := st.Value
				if valTy == nil && len(st.Params) > 1 {
					valTy = st.Params[1]
				}
				if seqByContent(valTy) {
					keyFlag := "0"
					if seqByContent(keyTy) {
						keyFlag = "1"
					}
					l.ensureExtern("@brava_rt_coll_eq_kinds")
					r := l.b.FreshReg()
					l.b.Emit("%s = call i1 @brava_rt_coll_eq_kinds(ptr %s, ptr %s, i64 %s, i64 1)",
						r, la, lb, keyFlag)
					return negate(r), true
				}
			}
			l.ensureExtern(eqFn)
			r := l.b.FreshReg()
			l.b.Emit("%s = call i1 %s(ptr %s, ptr %s)", r, eqFn, la, lb)
			return negate(r), true
		}
	}
	return value{}, false
}

// ipowHelper raises an i128 base to a non-negative i128 exponent by
// repeated squaring, modulo 2 ** 128: the integer ceiling (R-02-INT_RANGE-5,
// -6) makes the exact power fit the register under its reading (signed,
// or unsigned for a range past the signed word), so the low 128 bits are
// the value. The squaring after the last bit may wrap; it is discarded.
const ipowHelper = `define internal i128 @brava_ipow_i128(i128 %b, i128 %e) {
entry:
  br label %loop
loop:
  %r = phi i128 [1, %entry], [%r2, %body]
  %base = phi i128 [%b, %entry], [%base2, %body]
  %n = phi i128 [%e, %entry], [%n2, %body]
  %done = icmp eq i128 %n, 0
  br i1 %done, label %exit, label %body
body:
  %bit = and i128 %n, 1
  %odd = icmp ne i128 %bit, 0
  %rm = mul i128 %r, %base
  %r2 = select i1 %odd, i128 %rm, i128 %r
  %n2 = lshr i128 %n, 1
  %base2 = mul i128 %base, %base
  br label %loop
exit:
  ret i128 %r
}`

// readHardwarePower computes the fixed-width reading of an i128 power.
func (l *lowerer) readHardwarePower(power string, word *check.TypeInfo, target string) value {
	narrow := l.b.FreshReg()
	l.b.Emit("%s = trunc i128 %s to i%d", narrow, power, word.HwBits)
	if word.HwBits == 64 && target == "i64" {
		return value{reg: narrow, ty: target}
	}
	result := l.b.FreshReg()
	extend := "zext"
	if word.HwSigned {
		extend = "sext"
	}
	l.b.Emit("%s = %s i%d %s to %s", result, extend, word.HwBits, narrow, target)
	return value{reg: result, ty: target}
}

// emitIntPow emits base ** exp on i128 registers (R-00-REALPOW-1): a
// negative exponent has no integer power and panics RangeOverflow (a run-time
// exponent is proven non-negative in an accepted program); `0 ** 0` is 1.
func (l *lowerer) emitIntPow(base, exp string) string {
	found := false
	for _, g := range l.b.Mod.Globals {
		if g == ipowHelper {
			found = true
		}
	}
	if !found {
		l.b.Mod.AddGlobal(ipowHelper)
	}
	neg := l.b.FreshReg()
	l.b.Emit("%s = icmp slt i128 %s, 0", neg, exp)
	bad := l.b.FreshLabel("pow_neg")
	ok := l.b.FreshLabel("pow_ok")
	l.checkBranch(facts.CheckRequire, neg, false, ok, bad, panicWith("RangeOverflow"))
	l.b.StartBlock(ok)
	r := l.b.FreshReg()
	l.b.Emit("%s = call i128 @brava_ipow_i128(i128 %s, i128 %s)", r, base, exp)
	return r
}
