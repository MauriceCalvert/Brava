package lower

import (
	"fmt"
	"math"
	"math/big"
	"strconv"
	"strings"

	"bravac/check"
	"bravac/lower/ir"
	"bravac/parse"
)

// exprTypeInfo returns cr.TypeOf[e], recovering the type through the
// ident's Symbol — or its declaring NameBindStmt's RHS — when the map
// has no entry. Constructor-INFERRED locals (`t = Pt(...)`, the §4.6
// annotation exception) carry no per-expression TypeOf, which broke
// the group-compare dispatch (#431) and template-form detection
// (#411); every operand-type lookup that must work for inferred
// locals routes through here.
func (l *lowerer) exprTypeInfo(e parse.Expr) *check.TypeInfo {
	if ti := l.cr.TypeOf[e]; ti != nil && ti.Kind != check.TkBad {
		return ti
	}
	// `f'result` (single result) is f's declared result type, so an
	// ensure comparing it (`timer_granularity'result > ZERO_DURATION`)
	// dispatches to the class's own operator (finding #521).
	if ax, ok := e.(*parse.AttrExpr); ok && ax.Attr.Name == "result" {
		if id, ok := ax.X.(*parse.IdentExpr); ok {
			if sym := l.cr.Refs[id]; sym != nil && sym.Type != nil && sym.Type.Kind == check.TkFunc && len(sym.Type.Returns) == 1 {
				return sym.Type.Returns[0]
			}
		}
	}
	if id, ok := e.(*parse.IdentExpr); ok {
		if sym, ok := l.cr.Refs[id]; ok && sym != nil {
			// The handler's panic variable inside `when <scalar type>`.
			if nt := l.panicArmTypes[id.Name.Name]; nt != nil && sym.Type == nil {
				switch d := sym.Decl.(type) {
				case *parse.TryStmt:
					if d.PanicVar.Name == sym.Name {
						return nt
					}
				case *parse.WithStmt:
					if d.PanicVar.Name == sym.Name {
						return nt
					}
				}
			}
			if sym.Type != nil {
				return sym.Type
			}
			if nb, ok := sym.Decl.(*parse.NameBindStmt); ok && nb != nil {
				if ti := l.cr.TypeOf[nb.RHS]; ti != nil && ti.Kind != check.TkBad {
					return ti
				}
				// A PARAMETERISED ctor call types TkBad (#429) — fall
				// back to the constructor's own SymType TypeInfo.
				if call, ok := nb.RHS.(*parse.CallExpr); ok {
					if cid, ok := call.Func.(*parse.IdentExpr); ok {
						if cs, ok := l.cr.Refs[cid]; ok && cs != nil &&
							cs.Kind == check.SymType && cs.Type != nil {
							return cs.Type
						}
					}
				}
			}
		}
	}
	// Member access on a recovered group/class: the field's declared
	// type (finding #429 — `pr.b` where pr is constructor-inferred).
	// A TypeParam field resolves through the declaring ctor call's
	// matching ARGUMENT type (the only instantiation record there is).
	if me, ok := e.(*parse.MemberExpr); ok {
		if obj := l.exprTypeInfo(me.Object); obj != nil &&
			(obj.Kind == check.TkGroup || obj.Kind == check.TkClass) {
			for i, f := range obj.Fields {
				if f.Name != me.Member.Name {
					continue
				}
				if f.Type != nil && f.Type.Kind != check.TkTypeParam {
					return f.Type
				}
				if t := l.ctorArgTypeFor(me.Object, f.Name, i); t != nil {
					return t
				}
				return f.Type
			}
		}
	}
	// A scalar subscript of a List (or Map) of groups or classes (`ps[1]`)
	// is the element type; the checker leaves these subscripts untyped, so an
	// f-string would otherwise pass the element handle on as if it were
	// a String (finding #545, R-03-FSTR-2).
	if ix, ok := e.(*parse.IndexExpr); ok && ix.Via != "slice" {
		if _, isRange := ix.Index.(*parse.RangeExpr); !isRange {
			if arr := l.exprTypeInfo(ix.Array); arr != nil && (arr.Kind == check.TkSequence || arr.Kind == check.TkCollection) {
				elem := arr.Elem
				if arr.Kind == check.TkCollection {
					// `m[k]` of a Map of groups (finding #706,
					// `g.nodes[id].edges`).
					elem = mapValueType(arr)
				} else if elem == nil && len(arr.Params) >= 1 {
					elem = arr.Params[0]
				}
				it := l.cr.TypeOf[ix.Index]
				scalar := it == nil || (it.Kind != check.TkSequence && it.Kind != check.TkSet)
				if scalar && elem != nil && (elem.Kind == check.TkGroup || elem.Kind == check.TkClass) {
					return elem
				}
			}
		}
	}
	return l.cr.TypeOf[e]
}

// ctorArgTypeFor resolves the type of the constructor argument that
// initialised field `name` (position `idx`) when obj is an ident bound
// by a NameBindStmt whose RHS is the constructor call (finding #429 —
// erased TypeParam fields have no other instantiation record).
func (l *lowerer) ctorArgTypeFor(obj parse.Expr, name string, idx int) *check.TypeInfo {
	id, ok := obj.(*parse.IdentExpr)
	if !ok {
		return nil
	}
	sym, ok := l.cr.Refs[id]
	if !ok || sym == nil {
		return nil
	}
	nb, ok := sym.Decl.(*parse.NameBindStmt)
	if !ok || nb == nil {
		return nil
	}
	call, ok := nb.RHS.(*parse.CallExpr)
	if !ok {
		return nil
	}
	for _, a := range call.Args {
		if a.Name.Name == name {
			return l.cr.TypeOf[a.Value]
		}
	}
	if idx >= 0 && idx < len(call.Args) && call.Args[idx].Name.Name == "" {
		return l.cr.TypeOf[call.Args[idx].Value]
	}
	return nil
}

// value pairs an LLVM SSA value name with the IR type of the value it
// holds. The lowerer threads values through expression recursion so
// every `call`, `store`, or `icmp` can emit the correct type prefix.
type value struct {
	reg string // SSA name (e.g. "%3", "1", "null")
	ty  string // LLVM type (e.g. "i64", "ptr", "double")
}

var vZero = value{reg: "0", ty: "i64"}
var vNull = value{reg: "null", ty: "ptr"}
var vFalse = value{reg: "0", ty: "i1"}
var vTrue = value{reg: "1", ty: "i1"}

// lowerExprV emits IR for an expression and returns the SSA value + IR
// type holding its result. Callers that only want the register name
// can use the legacy lowerExpr wrapper below.
func (l *lowerer) lowerExprV(e parse.Expr) value {
	// A subexpression a subscript-store chain has already evaluated
	// (lowerIndexStore) is not evaluated twice.
	if v, ok := l.exprOverride[e]; ok {
		return v
	}
	l.markIntermediates(e) // its operands, before they are lowered (#2292)
	if dst := l.cr.CollectBinds[e]; dst != nil && !l.collecting[e] {
		// A range, Iterable object, Map or String a storing binding
		// collects: the new List its holder owns (finding #1232).
		if v, ok := l.bindIterable(e, dst); ok {
			return v
		}
	}
	v := l.lowerExprValue(e)
	if v.ty == "i128" && isLocalReg(v.reg) && l.exprReadsUnsigned(e) {
		l.markUnsigned(v.reg) // its i128 reads unsigned (finding #722)
	}
	// A digits 1..6 value produced here is rounded to binary32
	// (finding #606); a variable read already holds one.
	if v.ty == "double" && l.cr.SingleLits[e] {
		v = value{reg: l.roundSingle(v.reg), ty: "double"}
	} else if v.ty == "double" && producesSingle(l, e) {
		v = l.singleResult(v, l.cr.TypeOf[e])
	}
	if dst, ok := l.cr.WideBinds[e]; ok {
		v = l.toBindStorage(v, e, dst) // finding #514
	}
	// A range value bound to a Range(T) from a wider element type: its
	// bounds are T values (R-02-ARITH-4, finding #1075).
	if dst := l.cr.RangeBindChecks[e]; dst != nil && ir.IsRangeRep(v.ty) {
		v = l.emitRangeBindCheck(v, e, dst)
	}
	if l.cr.CodePointText[e] {
		list := v
		v = l.codePointListText(v) // R-02-SUBSET-3, finding #568
		if _, isCall := e.(*parse.CallExpr); isCall {
			// A call's List of code points is owned (D-RC-12: every
			// result is): no one's once its String is built (#1212).
			l.dropSeq(list)
		}
	}
	if dst := l.cr.SubsetWidens[e]; dst != nil && v.ty == "ptr" {
		list := v
		v = l.widenListSlots(v, dst) // R-02-SUBSET-3, R-17-LIST-15
		if _, isCall := e.(*parse.CallExpr); isCall {
			l.dropSeq(list) // a call's List is owned: no one's once the copy is made
		}
	}
	if l.cr.TextCodePoints[e] && v.ty == "ptr" && !l.collecting[e] {
		v = value{reg: l.stringCodePointSeq(v.reg), ty: "ptr"} // finding #1175
		// The new List is owned (one reference, its own). An argument:
		// the call borrows it and the caller drops it after (a call's
		// result argument that lowerCallDroppingTemps drops as a new
		// collection is dropped there). Anywhere else — a binding, a
		// return, a field — its holder takes that reference (ownedHeld):
		// it was retained again and leaked (FX7 known limit, FX8).
		if l.callDepth > 0 {
			l.iterTemps = append(l.iterTemps, v.reg)
		}
	}
	// A compile-time Parser bound to a BuiltParser parameter is
	// converted there (R-17-PARSE-24, finding #490).
	if l.cr.ParserBuilds[e] {
		p := v
		v = l.prebuildParser(v, e)
		if bt := l.cr.ParserBuildTypes[e]; l.callDepth > 0 && bt != nil {
			// the new BuiltParser is the call's temporary (D-RC-12: the
			// callee borrows it), dropped after the call as a
			// BuiltParser; a binding holds the one it is given. The
			// Parser a call or a `&` made is owned too (a call's result,
			// D-RC-12) and the BuiltParser took its own reference: it is
			// the call's temporary as well; a named parser is borrowed
			// (#1222)
			l.typedTemps = append(l.typedTemps, typedTemp{v: v, ti: bt})
			_, call := e.(*parse.CallExpr)
			_, cat := e.(*parse.ConcatExpr)
			if pt := l.parserTypeOf(e); (call || cat) && pt != nil {
				l.typedTemps = append(l.typedTemps, typedTemp{v: p, ti: pt})
			}
		}
	}
	// A counterpart operation on a bounded collection checks its result
	// against the capacity (R-17-BOUNDED-3, finding #530).
	if bt := l.cr.BoundedChecks[e]; bt != nil {
		l.emitBoundedCheck(v, bt)
	}
	// A Math call typed by its argument's digits type T keeps T's range
	// (R-17-MATH-1, finding #597).
	if call, ok := e.(*parse.CallExpr); ok {
		if at := l.cr.ApproxResults[call]; at != nil && v.ty == "double" {
			l.emitApproxResultChecks(v.reg, at)
		}
	}
	// A value promoted to `@T`, or injected into a union through member T,
	// is bound to T: it is range-checked against T and carried in T's
	// storage before it is wrapped (R-02-ARITH-4, finding #771).
	if t := l.cr.PromoteChecks[e]; t != nil && isIntType(v.ty) {
		l.emitNarrowCheckFrom(t, v, e)
		if want := ir.LLVMType(t); v.ty == "i128" && want != "i128" && isIntType(want) {
			v = value{reg: coerce(l.b, v, want), ty: want}
		}
	}
	// A value bound to a slot typed by a union of existing types enters
	// it through the member the checker chose (R-05-INJECT-1). Every
	// binding site lowers its value here, so the tag is applied once.
	if path, ok := l.cr.UnionInjections[e]; ok && len(path) > 0 {
		return l.injectAlong(e, v, path)
	}
	return v
}

// lowerExprValue lowers e without a union injection (lowerExprV).
func (l *lowerer) lowerExprValue(e parse.Expr) value {
	if e == nil {
		panic("lower: lowerExprValue of an absent expression")
	}
	if f, ok := l.cr.SingleFolds[e]; ok {
		return value{reg: staticDouble(f), ty: "double"}
	}
	// Finding #418: an exact named-number value bound to a delta type.
	if scaled, ok := l.cr.DeltaFold[e]; ok {
		return value{reg: scaled, ty: "i128"}
	}
	if c, ok := l.staticWide(e); ok {
		return value{reg: c, ty: "i128"} // `2 ** 100` (finding #514)
	}
	switch x := e.(type) {
	case *parse.IntLiteral:
		if x.UnitConv {
			panic("lower: the factor of a unit conversion reached as a value (check.ExactConversionOf is read first, R-02-UNIT-10)")
		}
		if ti := l.cr.TypeOf[x]; x.UnitOne && ti != nil && ti.Kind == check.TkReal {
			return realImmediate("1.0", false) // the quantity one in a digits context (R-02-UNIT-5)
		}
		// Post-2026-05 decimal/i128 M1: when the contextual type is a
		// delta-fixed-point, lower the literal directly to its i128
		// scaled representation rather than i64 + a later coerce.
		if ti := l.cr.TypeOf[x]; ti != nil && ti.Kind == check.TkDecimal {
			if s, ok := scaleIntLiteralToI128(x.Text, ti.DecScale); ok {
				return value{reg: s, ty: "i128"}
			}
		}
		return value{reg: normaliseIntLiteral(x.Text), ty: "i64"}
	case *parse.RealLiteral:
		// Post-2026-05 decimal/i128 M1: see IntLiteral comment above.
		if ti := l.cr.TypeOf[x]; ti != nil && ti.Kind == check.TkDecimal {
			if s, ok := scaleRealLiteralToI128(x.Text, ti.DecScale); ok {
				return value{reg: s, ty: "i128"}
			}
		}
		return realImmediate(x.Text, l.cr.IsSingleRealLiteral(x))
	case *parse.CharLiteral:
		return value{reg: charLiteralValue(x.Text), ty: "i64"}
	case *parse.StringLiteral:
		// A one-glyph literal the checker typed as a CodePoint
		// (R-02-GLYPH-4) is that member: its scalar value.
		if ti := l.cr.TypeOf[x]; ti != nil && ti.Kind == check.TkChar {
			if cp := check.GlyphLiteralCode(x); cp >= 0 {
				return value{reg: fmt.Sprintf("%d", cp), ty: "i64"}
			}
		}
		// A literal typed as a List of a glyph enumeration: the list of
		// the members with those glyphs (R-02-GLYPH-4, #431).
		if ti := l.cr.TypeOf[x]; ti != nil && ti.Kind == check.TkSequence {
			if v, ok := l.lowerGlyphListLiteral(x, ti); ok {
				return v
			}
		}
		// A one-glyph literal typed as a glyph enumeration (#431).
		if ti := l.cr.TypeOf[x]; ti != nil && ti.Kind == check.TkEnum {
			if i := glyphMemberOrdinal(ti, x); i >= 0 {
				return value{reg: fmt.Sprintf("%d", i), ty: ir.LLVMType(ti)}
			}
		}
		return l.lowerString(x)
	case *parse.BoolLit:
		if x.Val {
			return vTrue
		}
		return vFalse
	case *parse.NoneLit:
		return vNull
	case *parse.IdentExpr:
		return l.lowerIdent(x)
	case *parse.BinaryExpr:
		if n, ok := check.ErasedQuantity(x); ok {
			return l.lowerExprV(n) // `n * U`: n (R-02-UNIT-11)
		}
		if cv := check.ExactConversionOf(l.cr, x); cv != nil {
			return l.exactConversionValue(l.lowerExprV(cv.X), cv) // `x to U` (R-02-UNIT-10)
		}
		return l.lowerBinary(x)
	case *parse.UnaryExpr:
		return l.lowerUnary(x)
	case *parse.ConcatExpr:
		return l.lowerConcat(x)
	case *parse.RangeExpr:
		// A range value (R-09-RANGE-1, finding #1075): its two bounds.
		if !l.isRangeValueExpr(x) {
			panic("lower: a range of non-discrete bounds in value position (R-09-RANGE-4, finding #1075)")
		}
		return l.lowerRangeValue(x)
	case *parse.CallExpr:
		return l.lowerCall(x)
	case *parse.MemberExpr:
		v := l.lowerMember(x)
		if t, ok := l.cr.NarrowedMembers[x]; ok {
			// A guarded `@T` field path bound as a T (finding #585).
			return l.checkedNarrowedPayload(v, t)
		}
		return v
	case *parse.IndexExpr:
		arr := l.lowerExprV(x.Array)
		arrReg := coerce(l.b, arr, "ptr")
		arrTy, _ := l.cr.TypeOf[x.Array]
		arrTy = check.AsList(arrTy) // a String is a List(CodePoint)
		rng, isRangeLit := x.Index.(*parse.RangeExpr)
		if isRangeLit || l.isRangeValueExpr(x.Index) {
			// A slice by a range (R-09-IDX-12/-13): a literal `a..b` —
			// over String keys too — or any range value (finding #1075).
			var lo, hi value
			if isRangeLit && !l.isRangeValueExpr(rng) {
				lo, hi = l.lowerExprV(rng.Low), l.lowerExprV(rng.High)
			} else {
				p := l.rangeBoundsOf(x.Index)
				if p.bty != "i64" {
					panic("lower: a slice by a range of 128-bit bounds (finding #1075)")
				}
				lo, hi = l.rangeElemValue(p, p.lo), l.rangeElemValue(p, p.hi)
			}
			return l.rangeSliceV(arrTy, arrReg, lo, hi)
		}
		// Finding #47 M5: when the index expression is itself a
		// Sequence (List(Index)), Iterable-index semantics apply —
		// the result is a freshly-allocated List with the elements
		// of arr at the positions listed in the index. The Range
		// shape was handled above; this branch covers the
		// List-of-positions case from R-09-IDX-2/-3/-7. Detection
		// reads the checker's type for x.Index — falling back to the
		// resolved symbol's type for bare identifiers, since
		// TypeOf isn't populated for every IdentExpr.
		idxTy := l.cr.TypeOf[x.Index]
		if idxTy == nil || idxTy.Kind == check.TkBad {
			if id, ok := x.Index.(*parse.IdentExpr); ok {
				if sym, ok := l.cr.Refs[id]; ok && sym != nil && sym.Type != nil {
					idxTy = sym.Type
				}
			}
		}
		// A yield-function call types as its element (finding #410) but
		// its value is the accumulated sequence; a List, Set or Iterable
		// (contract-typed) index selects several entries (finding #706).
		// `xs.at(ix)` always selects by an iterable (R-09-IDX-13), whatever
		// type the checker gives a query chain index (`ix.from(s).where(p)`).
		gatherIdx := x.Via == "at" || idxTy != nil && (idxTy.Kind == check.TkSequence || idxTy.Kind == check.TkSet ||
			idxTy.Kind == check.TkContract) || isYieldCall(l.cr, x.Index)
		// Finding #47 M6/M7: Map subscript. The collection branch
		// runs before the seq_gather fallthrough so Map[Iterable(K)]
		// dispatches to coll_gather (Map subscript, gather form)
		// rather than seq_gather (List-of-positions form). Map[K]
		// eager (M6) and Map[Iterable(K)] (M7) share the same key-
		// type split: List keys (Strings among them) go through the _seq
		// variants that compare by content; all other key types go
		// through the ptr-to-int equality path.
		if arrTy != nil && arrTy.Kind == check.TkCollection {
			keyTy := arrTy.Key
			if keyTy == nil && len(arrTy.Params) >= 1 {
				// instantiate() stores type args on Params, not Key/Value.
				keyTy = arrTy.Params[0]
			}
			// Map[Iterable(K)] — gather form (M7). Result is a fresh
			// List(V); the value type matches the Map's V.
			if gatherIdx {
				return l.gatherV(arrTy, arrReg, l.lowerExprV(x.Index))
			}
			// Map[K] — eager form (M6).
			idx := l.lowerExprV(x.Index)
			return l.mapSubscriptV(arrTy, arrReg, idx, x.Index, l.cr.TypeOf[x])
		}
		if gatherIdx {
			return l.gatherV(arrTy, arrReg, l.lowerExprV(x.Index))
		}
		idx := l.lowerExprV(x.Index)
		idxReg := coerce(l.b, idx, "i64")
		// Finding #106: Brava subscript is 1-based per spec (§7.8 /
		// §9.4.1); the runtime's seq_at is 0-based. Convert at the
		// call site rather than changing the runtime convention so
		// seq_at stays usable by internal runtime callers (seq_slice
		// in master, finding #100's fix uses the same adapter
		// pattern internally). Out-of-range checks are unchanged:
		// user idx <= 0 round-trips to a negative seq_at index and
		// panics, idx > length round-trips to length+ and panics.
		idxMinus := l.b.FreshReg()
		l.b.Emit("%s = sub i64 %s, 1", idxMinus, idxReg)
		r, typed := "", false
		if ref, ok := l.emitInlineSeqSlot(arrReg, idxMinus, setElemType(arrTy)); ok {
			// a Word or Real element, read in the frame (finding #1165),
			// at the width its type gives the slot (finding #1540)
			r, typed = ref.load(), true
		}
		if !typed {
			r = l.seqAt(arrReg, idxMinus)
		}
		// Determine the result type from the checker. slotDecode
		// bit-preserves a real element (bitcast, not sitofp — #284).
		resultTy := "i64"
		if ti, ok := l.cr.TypeOf[x]; ok && ti != nil && ti.Kind != check.TkBad {
			resultTy = ir.LLVMType(ti)
		} else if et := setElemType(arrTy); et != nil && et.Kind != check.TkBad && et.Kind != check.TkTypeParam {
			// The checker leaves `xs[i]` untyped on a `List(T)` parameter;
			// in a generic instance (finding #400) the element type is the
			// concrete type argument.
			resultTy = ir.LLVMType(et)
		}
		if et := setElemType(arrTy); isOptElem(et) {
			resultTy = ir.LLVMType(et) // the slot holds the option's box (finding #1005)
		}
		return slotDecode(l.b, r, resultTy)
	case *parse.SafeNavExpr:
		return l.lowerSafeNav(x)
	case *parse.ExistenceExpr:
		v := l.lowerExprV(x.X)
		// Inline @T (scalar ref) uses {i1, T} — extract the i1 flag.
		if strings.HasPrefix(v.ty, "{i1, ") {
			r := l.b.FreshReg()
			l.b.Emit("%s = extractvalue %s %s, 0", r, v.ty, v.reg)
			return value{reg: r, ty: "i1"}
		}
		// Return (v != null/0) as an i1.
		r := l.b.FreshReg()
		switch v.ty {
		case "ptr":
			l.b.Emit("%s = icmp ne ptr %s, null", r, v.reg)
		default:
			l.b.Emit("%s = icmp ne %s %s, 0", r, v.ty, v.reg)
		}
		return value{reg: r, ty: "i1"}
	case *parse.AttrExpr:
		return l.lowerAttrExpr(x)
	}
	return vZero
}

// lowerAttrExpr emits the compile-time constant for a type-attribute
// reference per §2.9 (finding #51). The attribute and operand
// determine the constant:
//
//   - `T'first` / `T'last` on a TkRange operand → Low / High as i64.
//   - `T'count` on TkEnum → number of variants as i64.
//   - `T'count` on TkRange → High - Low + 1 as i64.
//   - `T'count` on TkByte → 256 (Byte = 0..255).
//   - `T'count` on TkBoolean → 2 (Boolean = {false, true}).
//   - `V'ordinal` on an enum variant literal → 1-based position as i64.
//   - `V'name` on an enum variant literal → variant name as String.
//   - `T'digits` on approximate / digits-N types → declared N as i64.
//
// `T'range` is handled by the for-loop lowering (it appears as the
// iterable expression in `for d in Day'range`) and is intentionally
// not handled here; if it reaches lowerAttrExpr in a non-iteration
// position the result is vZero.
//
// Unrecognised attribute / operand combinations return vZero (the
// check pass should have rejected them earlier per rule_attr.go).
func (l *lowerer) lowerAttrExpr(x *parse.AttrExpr) value {
	if v, ok := l.staticTextAttr(x); ok {
		return v
	}
	// Finding #426: `f'result` inside an ensure being checked at a return.
	if x.Attr.Name == "result" && l.curResult != nil {
		return *l.curResult
	}
	// A range value (`(10..20)'first`, a Range(T) binding, field, call
	// result; R-09-RANGE-2, finding #1075): its attributes read the
	// value's own bounds, never the bounds of a type.
	if x.Attr.Name == "range" {
		if l.isRangeValueExpr(x) {
			return l.lowerRangeValue(x)
		}
		panic(fmt.Sprintf("lower: '%s on %T is not a range value (finding #1075)", x.Attr.Name, x.X))
	}
	if !l.isTypeOperand(x.X) && l.isRangeValueExpr(x.X) {
		if v, ok := l.lowerRangeAttr(x.X, x.Attr.Name); ok {
			return v
		}
	}
	sym := l.attrOperandSym(x.X)
	if sym == nil {
		panic(fmt.Sprintf("lower: '%s on a %T names no type or binding (finding #1075: it read as 0)", x.Attr.Name, x.X))
	}
	ti := sym.Type
	// Finding #515 (R-02-EXCEPT-2): a subset with holes — and CodePoint —
	// counts and bounds its members only.
	if sym.Kind == check.SymType {
		if runs, ok := memberRuns(ti); ok && len(runs) > 0 {
			switch x.Attr.Name {
			case "first":
				return memberConst(runs[0].lo, ti)
			case "last":
				return memberConst(runs[len(runs)-1].hi, ti)
			case "count":
				return value{reg: fmt.Sprintf("%d", memberCount(runs)), ty: "i64"}
			}
		}
	}
	switch x.Attr.Name {
	case "first":
		if ti != nil && ti.Kind == check.TkRange {
			return value{reg: fmt.Sprintf("%d", ti.Low), ty: "i64"}
		}
		if check.IsWord(ti) { // the word's bit pattern (finding #506)
			lo, _ := check.WordBounds(ti)
			return value{reg: fmt.Sprintf("%d", int64(lo)), ty: "i64"}
		}
		if check.IsWide(ti) { // finding #514
			return value{reg: ti.WideLow.String(), ty: "i128"}
		}
		// Finding #327: the fold handled only declared integer ranges —
		// Byte / enum / delta 'first folded to vZero (and the wrong zero
		// then bypassed the binding range check).
		if ti != nil {
			switch ti.Kind {
			case check.TkByte:
				return value{reg: "0", ty: "i64"}
			case check.TkChar:
				if ti.CharSubset { // a glyph subset (#431)
					return value{reg: fmt.Sprintf("%d", ti.Low), ty: "i64"}
				}
			case check.TkEnum:
				if ti.EnumSubset { // finding #417: subset ordinal window
					return value{reg: fmt.Sprintf("%d", ti.Low), ty: ir.LLVMType(ti)}
				}
				return value{reg: "0", ty: ir.LLVMType(ti)}
			case check.TkDecimal:
				if ti.HasRealBounds {
					return value{reg: decimalBoundI128(ti, false), ty: "i128"}
				}
			case check.TkReal:
				// Finding #423: 'first on a digits type folded to vZero
				// (0.0) — emit the declared low bound as a double
				// immediate (bit-pattern form, matching the bound-check
				// emitters).
				if ti.HasRealBounds {
					return value{reg: fmt.Sprintf("0x%016X", math.Float64bits(ti.RealLow)), ty: "double"}
				}
			}
		}
	case "last":
		if ti != nil && ti.Kind == check.TkRange {
			return value{reg: fmt.Sprintf("%d", ti.High), ty: "i64"}
		}
		if check.IsWord(ti) { // the word's bit pattern (finding #506)
			_, hi := check.WordBounds(ti)
			return value{reg: fmt.Sprintf("%d", int64(hi)), ty: "i64"}
		}
		if check.IsWide(ti) { // finding #514
			return value{reg: ti.WideHigh.String(), ty: "i128"}
		}
		// Finding #327: see the 'first arm.
		if ti != nil {
			switch ti.Kind {
			case check.TkByte:
				return value{reg: "255", ty: "i64"}
			case check.TkChar:
				if ti.CharSubset { // a glyph subset (#431)
					return value{reg: fmt.Sprintf("%d", ti.High), ty: "i64"}
				}
			case check.TkEnum:
				if ti.EnumSubset { // finding #417: subset ordinal window
					return value{reg: fmt.Sprintf("%d", ti.High), ty: ir.LLVMType(ti)}
				}
				if n := len(ti.EnumNames); n > 0 {
					return value{reg: fmt.Sprintf("%d", n-1), ty: ir.LLVMType(ti)}
				}
			case check.TkDecimal:
				if ti.HasRealBounds {
					return value{reg: decimalBoundI128(ti, true), ty: "i128"}
				}
			case check.TkReal:
				// Finding #423: see the 'first arm.
				if ti.HasRealBounds {
					return value{reg: fmt.Sprintf("0x%016X", math.Float64bits(ti.RealHigh)), ty: "double"}
				}
			}
		}
	case "count":
		if ti == nil {
			panic(fmt.Sprintf("lower: attribute 'count of %s has no recorded type", sym.Name))
		}
		if lo, hi, ok := check.ExactBounds(ti); ok {
			// A word or wide range (findings #506, #514): exactly, at
			// 128 bits when the count passes int64.
			n := hi.Sub(hi, lo)
			n.Add(n, big.NewInt(1))
			if n.IsInt64() {
				return value{reg: n.String(), ty: "i64"}
			}
			return value{reg: n.String(), ty: "i128"}
		}
		switch ti.Kind {
		case check.TkEnum:
			if ti.EnumSubset { // finding #417
				return value{reg: fmt.Sprintf("%d", ti.High-ti.Low+1), ty: "i64"}
			}
			if td, ok := sym.Decl.(*parse.TypeDecl); ok {
				if et, ok := td.Body.(*parse.EnumType); ok {
					return value{reg: fmt.Sprintf("%d", len(et.Variants)), ty: "i64"}
				}
			}
		case check.TkRange:
			return value{reg: fmt.Sprintf("%d", ti.High-ti.Low+1), ty: "i64"}
		case check.TkByte:
			return value{reg: "256", ty: "i64"}
		case check.TkBoolean:
			return value{reg: "2", ty: "i64"}
		case check.TkChar:
			if ti.CharSubset { // a glyph subset (#431): members, holes skipped
				return value{reg: fmt.Sprintf("%d", ti.High-ti.Low+1-int64(len(ti.CharHoles))), ty: "i64"}
			}
		}
	case "ordinal":
		if sym.Kind == check.SymConstant && ti != nil && ti.Kind == check.TkEnum {
			if td, ok := sym.Decl.(*parse.TypeDecl); ok {
				if et, ok := td.Body.(*parse.EnumType); ok {
					for i, v := range et.Variants {
						if v.Name == sym.Name {
							return value{reg: fmt.Sprintf("%d", i+1), ty: "i64"}
						}
					}
				}
			}
		}
	case "name":
		if sym.Kind == check.SymConstant {
			out := l.staticString(sym.Name).reg
			return value{reg: out, ty: "ptr"}
		}
	case "code":
		if v, ok := l.lowerCodeAttrValue(sym); ok { // m'code, #431
			return v
		}
	case "bits":
		// R-02-ATTR-13 (finding #431): the bits of the representation,
		// from the declared bounds alone; Hardware words their width.
		if ti != nil {
			if check.IsWide(ti) { // finding #514: the bits its bounds need
				return value{reg: fmt.Sprintf("%d", check.IntegerRangeBits(ti.WideLow, ti.WideHigh)), ty: "i64"}
			}
			if ti.HwBits > 0 {
				return value{reg: fmt.Sprintf("%d", ti.HwBits), ty: "i64"}
			}
			switch ti.Kind {
			case check.TkByte:
				return value{reg: "8", ty: "i64"}
			case check.TkRange:
				return value{reg: fmt.Sprintf("%d", check.IntegerRangeBits(big.NewInt(ti.Low), big.NewInt(ti.High))), ty: "i64"}
			}
		}
	case "digits":
		if v, ok := l.lowerDigitsAttr(sym, ti); ok {
			return v
		}
	}
	// An attribute no arm above lowers read as 0 (finding #1075's
	// survey). On an unsubstituted type parameter (the body of a generic
	// that only its instances run) it panics if ever run; anything else
	// the checker admitted is a lowering gap.
	if ti != nil && ti.Kind == check.TkTypeParam {
		l.emitPanicStub("AssertError: attribute '" + x.Attr.Name + " of an unsubstituted type parameter")
		l.b.StartBlock(l.b.FreshLabel("after_panic"))
		return vZero
	}
	panic(fmt.Sprintf("lower: attribute '%s of %s is not lowered (finding #1075)", x.Attr.Name, sym.Name))
}

// lowerDigitsAttr is `T'digits`: the declared digit count of a `digits` or
// `Exact` type, and in an instance (`U'digits`, U a type parameter) the
// digits of the type argument (R-17-NUMBER-9 reads a single at its own
// width). ok is false for any other operand.
func (l *lowerer) lowerDigitsAttr(sym *check.Symbol, ti *check.TypeInfo) (value, bool) {
	if sym.Kind == check.SymTypeParam && ti != nil && ti.Kind == check.TkReal && ti.FloatDigits > 0 {
		return value{reg: fmt.Sprintf("%d", ti.FloatDigits), ty: "i64"}, true
	}
	td, ok := sym.Decl.(*parse.TypeDecl)
	if !ok {
		return value{}, false
	}
	switch b := td.Body.(type) {
	case *parse.ExactType:
		if lit, ok := b.Digits.(*parse.IntLiteral); ok {
			return value{reg: normaliseIntLiteral(lit.Text), ty: "i64"}, true
		}
	case *parse.ApproxType:
		if lit, ok := b.Digits.(*parse.IntLiteral); ok {
			return value{reg: normaliseIntLiteral(lit.Text), ty: "i64"}, true
		}
	}
	return value{}, false
}

// slotEncode reinterprets a Brava value as the i64 cell used by the
// collection runtime (seq / map store i64 slots). A real (`double`)
// element is bit-preserved via `bitcast` — NOT `fptosi`, which `coerce`
// would emit and which truncates the value to its integer part (#284,
// the element-path sibling of the #239 sort-key fix). Every other element
// type uses the normal integer coercion.
func slotEncode(b *ir.Builder, v value) string {
	if v.ty == "double" {
		r := b.FreshReg()
		b.Emit("%s = bitcast double %s to i64", r, v.reg)
		return r
	}
	if v.ty == "i128" || isInlineOpt(v.ty) || ir.IsRangeRep(v.ty) {
		// A 128-bit value (a wide range, a delta), a range value (finding
		// #1075) or an optional scalar
		// (`{i1, T}`) does not fit the slot: the slot holds a pointer to
		// its box (isBoxedElem, isOptElem).
		p := coerce(b, v, "ptr")
		r := b.FreshReg()
		b.Emit("%s = ptrtoint ptr %s to i64", r, p)
		return r
	}
	return coerce(b, v, "i64")
}

// slotDecode reinterprets an i64 collection cell (e.g. a `brava_rt_seq_at`
// result) as a value of the given LLVM element type. A real (`double`)
// element is bit-preserved via `bitcast` — NOT `sitofp` (#284); every
// other type uses the normal integer coercion. `raw` must name an i64.
func slotDecode(b *ir.Builder, raw string, elemTy string) value {
	if elemTy == "double" {
		r := b.FreshReg()
		b.Emit("%s = bitcast i64 %s to double", r, raw)
		return value{reg: r, ty: "double"}
	}
	if elemTy == "" || elemTy == "i64" {
		return value{reg: raw, ty: "i64"}
	}
	if elemTy == "i128" {
		return unbox128(b, raw) // the slot holds the box (slotEncode)
	}
	if isInlineOpt(elemTy) {
		return unboxOpt(b, raw, elemTy) // the slot holds the box (slotEncode)
	}
	if ir.IsRangeRep(elemTy) {
		// A range value: the slot holds its box (slotEncode, finding #1075).
		p := b.FreshReg()
		b.Emit("%s = inttoptr i64 %s to ptr", p, raw)
		r := b.FreshReg()
		b.EmitLoad(ir.Load{Dst: r, Ty: elemTy, Addr: p})
		return value{reg: r, ty: elemTy}
	}
	out := coerce(b, value{reg: raw, ty: "i64"}, elemTy)
	return value{reg: out, ty: elemTy}
}

// slotKey is the i64 slot form of a Set element or Map key: a 128-bit
// value (a wide range, a delta) is boxed (isBoxedElem), anything else is
// coerced to the 64-bit word.
func slotKey(b *ir.Builder, v value) string {
	if v.ty == "i128" {
		return slotEncode(b, v)
	}
	return coerce(b, v, "i64")
}

// unboxOpt reads the optional scalar of LLVM type ty ({i1, T}) boxed
// behind the i64 slot raw (isOptElem); a null slot is NONE.
func unboxOpt(b *ir.Builder, raw, ty string) value {
	p := b.FreshReg()
	b.Emit("%s = inttoptr i64 %s to ptr", p, raw)
	isNull := b.FreshReg()
	b.Emit("%s = icmp eq ptr %s, null", isNull, p)
	loadL, joinL := b.FreshLabel("optbox_load"), b.FreshLabel("optbox_join")
	from := b.Block.Label
	b.Emit("br i1 %s, label %%%s, label %%%s", isNull, joinL, loadL)
	b.StartBlock(loadL)
	r := b.FreshReg()
	b.EmitLoad(ir.Load{Dst: r, Ty: ty, Addr: p})
	b.Emit("br label %%%s", joinL)
	b.StartBlock(joinL)
	out := b.FreshReg()
	b.Emit("%s = phi %s [zeroinitializer, %%%s], [%s, %%%s]", out, ty, from, r, loadL)
	return value{reg: out, ty: ty}
}

// unbox128 reads the 128-bit value boxed behind the i64 slot raw.
func unbox128(b *ir.Builder, raw string) value {
	p := b.FreshReg()
	b.Emit("%s = inttoptr i64 %s to ptr", p, raw)
	r := b.FreshReg()
	b.EmitLoad(ir.Load{Dst: r, Ty: "i128", Addr: p})
	return value{reg: r, ty: "i128"}
}

// coerce converts a value to the target LLVM type, returning the
// register holding the result. If the value already has the target
// type, no instruction is emitted and the original register is
// returned.
func coerce(b *ir.Builder, v value, target string) string {
	if v.ty == target {
		return v.reg
	}
	// Void values cannot be coerced; return a zero/null placeholder.
	if v.ty == "void" || v.reg == "void" {
		if target == "ptr" {
			return "null"
		}
		return "0"
	}
	// Special case: integer zero → ptr should produce null directly,
	// not inttoptr i64 0 (which LLVM rejects in some contexts as "ptr 0").
	// A boxed value (an i128 zero, finding #1005's List(Money) of 0.0)
	// takes its box below: a null slot would read back through a null
	// pointer.
	if target == "ptr" && (v.reg == "0" || v.reg == "false") && !isBoxedWide(v.ty) {
		return "null"
	}
	// Inline-optional box: ? → {i1, T} wraps a scalar value in a
	// present-flag struct (brief 55, finding #44 gap H1). The
	// implicit T→@T promotion at a call site passes the raw scalar
	// to an `@T` parameter; without this arm the callee reads
	// garbage from the i1 flag. NONE lowers to (ptr null) and a
	// matching payload-typed v build the absent / present form
	// respectively. Checked before the generic `v.ty == "ptr"` arm
	// so a ptr null targeting a struct doesn't get identity-passed.
	if strings.HasPrefix(target, "{i1, ") && strings.HasSuffix(target, "}") {
		payload := target[len("{i1, ") : len(target)-1]
		if v.ty == "ptr" && v.reg == "null" {
			r := b.FreshReg()
			b.Emit("%s = insertvalue %s zeroinitializer, i1 false, 0", r, target)
			return r
		}
		if payload != v.ty && isIntType(v.ty) && isIntType(payload) {
			// A scalar computed at another width (an i64 Byte, Boolean
			// or enumeration value) boxes at the payload's width: the
			// default arm's `zext i64 to {i1, i8}` is invalid IR.
			v = value{reg: coerce(b, v, payload), ty: payload}
		}
		if payload == v.ty {
			tmp := b.FreshReg()
			b.Emit("%s = insertvalue %s zeroinitializer, i1 true, 0", tmp, target)
			r := b.FreshReg()
			b.Emit("%s = insertvalue %s %s, %s %s, 1", r, target, tmp, v.ty, v.reg)
			return r
		}
	}
	// A value wider than a pointer word — a delta's i128, an inline
	// optional `{i1, T}` — crosses a ptr-erased slot (a generic class or
	// group field of type T, an erased generic parameter or result) boxed
	// in a heap cell, and is read back from it (finding #526: the uniform
	// parametric representation; inttoptr truncated an i128 and an
	// optional had no ptr form at all).
	if target == "ptr" && isBoxedWide(v.ty) {
		szp := b.FreshReg()
		b.Emit("%s = getelementptr %s, ptr null, i32 1", szp, v.ty)
		sz := b.FreshReg()
		b.Emit("%s = ptrtoint ptr %s to i64", sz, szp)
		// a Store kind of its own (STORE_WIDE), for the debug heap's
		// exit report
		b.Mod.AddExternSig(declSig(nil, `noalias ptr @brava_rt_acquire(i64, i64)`)) // (coerce has no lowerer: the record adds acquire no promise, and its declarations through addExtern are checked against it)
		r := b.FreshReg()
		b.Emit("%s = call ptr @brava_rt_acquire(i64 %d, i64 %s)", r, storeKindWide, sz)
		b.Emit("store %s %s, ptr %s", v.ty, v.reg, r)
		b.Boxes = append(b.Boxes, ir.Box{Reg: r, Block: b.Block})
		return r
	}
	if v.ty == "ptr" && isBoxedWide(target) {
		if v.reg == "null" {
			return "zeroinitializer"
		}
		if strings.HasPrefix(target, "{i1, ") {
			// The box of an inline option (a `List(@T)` slot): a null
			// pointer is NONE, read as the absent option (#1210).
			raw := b.FreshReg()
			b.Emit("%s = ptrtoint ptr %s to i64", raw, v.reg)
			return unboxOpt(b, raw, target).reg
		}
		r := b.FreshReg()
		b.EmitLoad(ir.Load{Dst: r, Ty: target, Addr: v.reg})
		return r
	}
	// Inline-optional unwrap: {i1, T} → T extracts the payload slot
	// (field 1). Mirrors the boxing arm above for the read direction.
	// Default `zext` fails — LLVM rejects struct-to-scalar casts.
	// Finding #321: when the target is some OTHER scalar type (a
	// narrowed `@Boolean` as the right operand of `==` against a
	// promoted-i64 comparison), extract the payload first and convert
	// it — the old payload==target-only arm let `{i1, i1}` fall
	// through to an invalid `zext {i1, i1} to i64`.
	if strings.HasPrefix(v.ty, "{i1, ") && strings.HasSuffix(v.ty, "}") {
		payload := v.ty[len("{i1, ") : len(v.ty)-1]
		r := b.FreshReg()
		b.Emit("%s = extractvalue %s %s, 1", r, v.ty, v.reg)
		if payload == target {
			return r
		}
		return coerce(b, value{reg: r, ty: payload}, target)
	}
	// Multi-step conversions: allocate intermediary registers first,
	// then the result register, to maintain LLVM's sequential numbering.
	switch {
	case target == "ptr" && v.ty == "i1":
		// i1 → i64 → ptr
		tmp := b.FreshReg()
		b.Emit("%s = zext i1 %s to i64", tmp, v.reg)
		r := b.FreshReg()
		b.Emit("%s = inttoptr i64 %s to ptr", r, tmp)
		return r
	case target == "ptr" && v.ty == "double":
		// Finding #307: a real boxed into a ptr-erased slot must
		// bit-preserve the double (the #239/#284 collection-slot
		// convention) — fptosi truncated it to an integer. The
		// intermediary register is allocated before the result to keep
		// LLVM's sequential numbering.
		tmp := b.FreshReg()
		b.Emit("%s = bitcast double %s to i64", tmp, v.reg)
		r := b.FreshReg()
		b.Emit("%s = inttoptr i64 %s to ptr", r, tmp)
		return r
	case target == "ptr":
		r := b.FreshReg()
		if isIntType(v.ty) {
			b.Emit("%s = inttoptr %s %s to ptr", r, v.ty, v.reg)
		} else {
			b.Emit("%s = inttoptr i64 0 to ptr ; coerce %s→ptr", r, v.ty)
		}
		return r
	case v.ty == "ptr" && target == "i1":
		// ptr → i64 → compare != 0 → i1
		tmp := b.FreshReg()
		b.Emit("%s = ptrtoint ptr %s to i64", tmp, v.reg)
		r := b.FreshReg()
		b.Emit("%s = icmp ne i64 %s, 0", r, tmp)
		return r
	case v.ty == "ptr" && target == "double":
		// ptr → i64 → double. The unbox direction of the #307 boxing
		// arm above: the i64 carries the double's bit pattern, so the
		// read must bitcast (not sitofp) to recover the value.
		tmp := b.FreshReg()
		b.Emit("%s = ptrtoint ptr %s to i64", tmp, v.reg)
		r := b.FreshReg()
		b.Emit("%s = bitcast i64 %s to double", r, tmp)
		return r
	case v.ty == "ptr" && isIntType(target):
		r := b.FreshReg()
		b.Emit("%s = ptrtoint ptr %s to %s", r, v.reg, target)
		return r
	case v.ty == "ptr":
		// ptr → non-integer, non-double target (e.g. struct {i1, i64}).
		// Treat as identity — the pointer IS the value at runtime.
		return v.reg
	case v.ty == "double" && target == "i64":
		r := b.FreshReg()
		b.Emit("%s = fptosi double %s to i64", r, v.reg)
		return r
	case target == "double" && isIntType(v.ty):
		r := b.FreshReg()
		b.Emit("%s = sitofp %s %s to double", r, v.ty, v.reg)
		return r
	case isIntType(v.ty) && isIntType(target) && intWidth(v.ty) > intWidth(target):
		// Finding #426: the old `target == "i8" ||` special case made a
		// WIDENING Boolean→Byte coerce emit `trunc i1 to i8` — invalid
		// IR. Genuine narrowing keeps the trunc; widening (i1→i8) falls
		// through to the zext default below.
		r := b.FreshReg()
		b.Emit("%s = trunc %s %s to %s", r, v.ty, v.reg, target)
		return r
	case v.ty == "i64" && target == "i128":
		// i64 compute values are signed word-width quantities; widening
		// to delta's i128 storage must sign-extend (finding #309 — zext
		// corrupted negative values). Matches unpackElem / the f-string
		// delta path, which already sext i64→i128.
		r := b.FreshReg()
		b.Emit("%s = sext i64 %s to i128", r, v.reg)
		return r
	}
	r := b.FreshReg()
	b.Emit("%s = zext %s %s to %s", r, v.ty, v.reg, target)
	return r
}

// isBoxedWide reports whether a value of LLVM type ty is wider than a
// pointer word and so is boxed to cross a ptr-erased slot: i128 (delta)
// and the inline optional `{i1, T}`.
func isBoxedWide(ty string) bool {
	return ty == "i128" || ir.IsRangeRep(ty) || (strings.HasPrefix(ty, "{i1, ") && strings.HasSuffix(ty, "}"))
}

// isIntType reports whether ty is an LLVM integer type (i1, i8, i32, i64, i128).
func isIntType(ty string) bool {
	return len(ty) >= 2 && ty[0] == 'i' && ty[1] >= '0' && ty[1] <= '9'
}

// intWidth returns the bit width of an LLVM integer type.
func intWidth(ty string) int {
	n := 0
	for i := 1; i < len(ty); i++ {
		n = n*10 + int(ty[i]-'0')
	}
	return n
}

// normaliseIntLiteral strips underscores and 0x/0b prefixes, returning
// a decimal representation that LLVM IR accepts as an i64 immediate.
// normaliseRealLiteral spells a Brava real literal as an LLVM double
// constant. LLVM's lexer reads a decimal float only with a '.' in the
// mantissa, so `8e-323` (Python's repr of 2^-1070) lexed as an integer
// and `opt` rejected the IR (finding #666): give such a spelling ".0".
func normaliseRealLiteral(text string) string {
	t := strings.ReplaceAll(text, "_", "")
	if strings.Contains(t, ".") {
		return t
	}
	if i := strings.IndexAny(t, "eE"); i >= 0 {
		return t[:i] + ".0" + t[i:]
	}
	return t + ".0"
}

func normaliseIntLiteral(text string) string {
	clean := strings.ReplaceAll(text, "_", "")
	base := 10
	switch {
	case strings.HasPrefix(clean, "0x") || strings.HasPrefix(clean, "0X"):
		base = 16
		clean = clean[2:]
	case strings.HasPrefix(clean, "0b") || strings.HasPrefix(clean, "0B"):
		base = 2
		clean = clean[2:]
	case strings.HasPrefix(clean, "0o") || strings.HasPrefix(clean, "0O"):
		base = 8
		clean = clean[2:]
	}
	// For hex and binary literals, parse as unsigned first so that
	// values with the MSB set (e.g. 0xBFC5555555555549) don't overflow
	// signed int64. The cast to int64 reinterprets the bits as two's
	// complement, which is what LLVM expects for i64 constants.
	if base != 10 {
		u, err := strconv.ParseUint(clean, base, 64)
		if err != nil {
			return "0"
		}
		return fmt.Sprintf("%d", int64(u))
	}
	n, err := strconv.ParseInt(clean, base, 64)
	if err != nil {
		// A decimal literal past int64 but inside the unsigned 64-bit
		// word (`18_446_744_073_709_551_615`, a Bits.Word64 value —
		// finding #506) is that word's bit pattern, like a hex literal;
		// it used to fold to 0.
		if u, uerr := strconv.ParseUint(clean, base, 64); uerr == nil {
			return fmt.Sprintf("%d", int64(u))
		}
		return "0"
	}
	return fmt.Sprintf("%d", n)
}

// charLiteralValue returns the Unicode code point of a character literal
// as a decimal string suitable for an i64 immediate. Brava's doubled
// single quote (`””`) escapes the quote character itself.
func charLiteralValue(text string) string {
	if len(text) < 2 || text[0] != '\'' {
		return "0"
	}
	inner := text[1 : len(text)-1]
	if inner == "''" {
		return "39" // ASCII apostrophe
	}
	if len(inner) == 0 {
		return "0"
	}
	// Take the first rune.
	for _, r := range inner {
		return fmt.Sprintf("%d", r)
	}
	return "0" // unreachable: empty inner returns at line 788
}

// mapSubscriptV is `m[k]` of a Map (eager form, M6) on the lowered map
// arrReg and key idx (idxExpr its source, for a 128-bit key's reading;
// ti the read's type): the value stored under k, by the key type's
// comparison. Shared by both paths (the OIR emitter's `index` on a Map).
func (l *lowerer) mapSubscriptV(arrTy *check.TypeInfo, arrReg string, idx value, idxExpr parse.Expr, ti *check.TypeInfo) value {
	keyTy := arrTy.Key
	if keyTy == nil && len(arrTy.Params) >= 1 {
		keyTy = arrTy.Params[0]
	}
	// Map[K] — eager form (M6). Result is i64; coercion to
	// the declared value type follows.
	if seqByContent(keyTy) {
		keyReg := coerce(l.b, idx, "ptr")
		r := l.b.FreshReg()
		l.emitRTCallAssign(r, "i64 @brava_rt_coll_get_seq(ptr %s, ptr %s)", arrReg, keyReg)
		resultTy := "i64"
		if ti != nil && ti.Kind != check.TkBad {
			resultTy = ir.LLVMType(ti)
		}
		if isBoxedElem(collValueType(arrTy)) {
			resultTy = "i128" // the slot holds the box (finding #595)
		}
		if vt := collValueType(arrTy); isOptElem(vt) {
			resultTy = ir.LLVMType(vt) // the slot holds the option's box (finding #1005)
		}
		// slotDecode bit-preserves a real value (bitcast, not
		// sitofp — #284) and unboxes a 128-bit value.
		return slotDecode(l.b, r, resultTy)
	}
	// A 128-bit key is compared by content through its box: an
	// integer probe narrower than the key is widened and boxed
	// first (finding #903: it was passed as the integer itself,
	// which the box comparator dereferenced).
	if kt := collOrderKeyType(arrTy); check.IsWide(kt) && idx.ty != "i128" && isIntType(idx.ty) {
		idx = l.wideValue(idx, idxExpr)
	}
	// Non-String key: pass i64 → inttoptr → coll_get. The key's
	// 128-bit box, if its encoding made one, is only a probe.
	r := l.b.FreshReg()
	_, _ = l.probing(func() (value, bool) {
		keyAsInt := slotKey(l.b, l.keyFor(idx, arrTy))
		keyAsPtr := l.b.FreshReg()
		l.b.Emit("%s = inttoptr i64 %s to ptr", keyAsPtr, keyAsInt)
		if eqFn, ok := l.collKeyEq(arrTy); ok {
			// #401: a group / class key looks up by content.
			l.emitRTCallAssign(r, "i64 @brava_rt_coll_get_eq(ptr %s, ptr %s, ptr %s)", arrReg, keyAsPtr, eqFn)
		} else {
			l.emitRTCallAssign(r, "i64 @brava_rt_coll_get(ptr %s, ptr %s)", arrReg, keyAsPtr)
		}
		return value{reg: r, ty: "i64"}, true
	})
	resultTy := "i64"
	if ti != nil && ti.Kind != check.TkBad {
		resultTy = ir.LLVMType(ti)
	}
	if isBoxedElem(collValueType(arrTy)) {
		resultTy = "i128" // the slot holds the box (findings #514, #595)
	}
	if vt := collValueType(arrTy); isOptElem(vt) {
		resultTy = ir.LLVMType(vt) // the slot holds the option's box (finding #1005)
	}
	if resultTy == "i128" {
		return l.unboxWide(r, collValueType(arrTy)) // a boxed 128-bit value (finding #514)
	}
	if resultTy != "i64" {
		// slotDecode bit-preserves a real value (#284).
		return slotDecode(l.b, r, resultTy)
	}
	return value{reg: r, ty: "i64"}
}

// rangeSliceV is `xs[lo..hi]` on the lowered collection arrReg of type
// arrTy (R-09-IDX-12, #48, #111, #464): a Set's or Map's entries in range,
// a List's positions (a String's substring among them). Shared by both
// paths; the result is a new value.
func (l *lowerer) rangeSliceV(arrTy *check.TypeInfo, arrReg string, lo, hi value) value {
	arrTy = check.AsList(arrTy) // a String's substring is a List's slice
	loReg := coerce(l.b, lo, "i64")
	hiReg := coerce(l.b, hi, "i64")
	r := l.b.FreshReg()
	switch {
	case arrTy != nil && arrTy.Kind == check.TkSet:
		// Finding #111: Comparable-key range membership on Set.
		// Distinct from List position slice — result holds every
		// element e with lo <= e <= hi, in storage order.
		if kt := collKeyType(arrTy); kt != nil && l.keyOrderedByFn(kt) {
			// a group / class element: ordered by its derived `<` (finding #1312);
			// a List of Lists of Lists, of groups: by the nested `<` (#1620)
			if lt, ok := l.keyLtFn(kt); ok {
				l.ensureExtern("@brava_rt_set_range_slice_cmp")
				l.emitRTCallAssign(r, "ptr @brava_rt_set_range_slice_cmp(ptr %s, i64 %s, i64 %s, ptr %s)",
					arrReg, coerce(l.b, lo, "i64"), coerce(l.b, hi, "i64"), l.cmpClosure(lt))
				break
			}
		}
		if seqByContent(collKeyType(arrTy)) {
			l.emitRTCallAssign(r, "ptr @brava_rt_set_range_slice_seq(ptr %s, ptr %s, ptr %s)",
				arrReg, coerce(l.b, lo, "ptr"), coerce(l.b, hi, "ptr"))
		} else {
			l.emitRTCallAssign(r, "ptr @brava_rt_set_range_slice(ptr %s, i64 %s, i64 %s)",
				arrReg, loReg, hiReg)
		}
	case arrTy != nil && arrTy.Kind == check.TkCollection:
		// Finding #111 / #464 (R-09-IDX-12): a range slice on a Map
		// is the Map of the (k, v) entries with lo <= k <= hi.
		if kt := collKeyType(arrTy); kt != nil && l.keyOrderedByFn(kt) {
			// a group / class key: ordered by its derived `<` (finding #1312);
			// a List of Lists of Lists, of groups: by the nested `<` (#1620)
			if lt, ok := l.keyLtFn(kt); ok {
				l.ensureExtern("@brava_rt_coll_range_slice_cmp")
				l.emitRTCallAssign(r, "ptr @brava_rt_coll_range_slice_cmp(ptr %s, i64 %s, i64 %s, ptr %s)",
					arrReg, coerce(l.b, lo, "i64"), coerce(l.b, hi, "i64"), l.cmpClosure(lt))
				break
			}
		}
		if seqByContent(collKeyType(arrTy)) {
			l.emitRTCallAssign(r, "ptr @brava_rt_coll_range_slice_seq(ptr %s, ptr %s, ptr %s)",
				arrReg, coerce(l.b, lo, "ptr"), coerce(l.b, hi, "ptr"))
		} else {
			l.emitRTCallAssign(r, "ptr @brava_rt_coll_range_slice(ptr %s, i64 %s, i64 %s)",
				arrReg, loReg, hiReg)
		}
	default:
		if tr, ok := l.emitTypedSeqPtr("seq_slice", listElem(arrTy), "ptr "+arrReg, "i64 "+loReg, "i64 "+hiReg); ok {
			r = tr
		} else {
			l.emitRTCallAssign(r, "ptr @brava_rt_seq_slice(ptr %s, i64 %s, i64 %s)",
				arrReg, loReg, hiReg)
		}
	}
	return value{reg: r, ty: "ptr"}
}

// gatherV is `xs[ks]` / `xs.at(ks)` with an Iterable of indexes ks (R-09-IDX,
// #47 M5/M7, #706): a Map's values under the keys (coll_gather, by content
// for a String key), a List's elements at the 1-based positions
// (seq_gather). Shared by both paths; the result is a new List.
func (l *lowerer) gatherV(arrTy *check.TypeInfo, arrReg string, idx value) value {
	idxReg := coerce(l.b, idx, "ptr")
	if arrTy != nil && arrTy.Kind == check.TkCollection {
		keyTy := arrTy.Key
		if keyTy == nil && len(arrTy.Params) >= 1 {
			keyTy = arrTy.Params[0]
		}
		r := l.b.FreshReg()
		if seqByContent(keyTy) {
			l.emitRTCallAssign(r, "ptr @brava_rt_coll_gather_seq(ptr %s, ptr %s)", arrReg, idxReg)
		} else if eqFn, ok := l.collKeyEq(arrTy); ok {
			// a key compared by an equality function (a group, a class, a
			// nested List, a union): found by content (finding #1692)
			l.ensureExtern("@brava_rt_coll_gather_eq")
			l.emitRTCallAssign(r, "ptr @brava_rt_coll_gather_eq(ptr %s, ptr %s, ptr %s)", arrReg, idxReg, eqFn)
		} else {
			l.emitRTCallAssign(r, "ptr @brava_rt_coll_gather(ptr %s, ptr %s)", arrReg, idxReg)
		}
		return value{reg: r, ty: "ptr"}
	}
	if tr, ok := l.emitTypedSeqPtr("seq_gather", listElem(arrTy), "ptr "+arrReg, "ptr "+idxReg); ok {
		return value{reg: tr, ty: "ptr"}
	}
	r := l.b.FreshReg()
	l.emitRTCallAssign(r, "ptr @brava_rt_seq_gather(ptr %s, ptr %s)", arrReg, idxReg)
	return value{reg: r, ty: "ptr"}
}

// staticTextAttr is the static String of `V'name` on an enumeration variant
// literal and of `U'symbol` (see lowerSymbolAttr); ok is false for any other
// attribute.
func (l *lowerer) staticTextAttr(x *parse.AttrExpr) (value, bool) {
	switch x.Attr.Name {
	case "symbol":
		return l.lowerSymbolAttr(x), true
	case "name":
		if name := check.InlineVariantName(l.cr, x.X); name != "" {
			return l.staticString(name), true
		}
	}
	return value{}, false
}

// lowerSymbolAttr is `U'symbol` (R-17-NUMBER-9): the text a formatted
// quantity of the type argument of U ends with (R-17-FORMAT-6), a static
// String of the instance. It exists only in an instance, where U is bound.
func (l *lowerer) lowerSymbolAttr(x *parse.AttrExpr) value {
	id, ok := x.X.(*parse.IdentExpr)
	if !ok {
		panic("lower: 'symbol on a name that is no type parameter")
	}
	sym := l.cr.Refs[id]
	if sym == nil || sym.Kind != check.SymTypeParam || l.instSubst == nil || l.instSubst[sym.Name] == nil {
		panic(fmt.Sprintf("lower: %s'symbol outside an instance that binds %s", id.Name.Name, id.Name.Name))
	}
	return l.staticString(check.TypeFormatSuffix(l.instSubst[sym.Name]))
}
