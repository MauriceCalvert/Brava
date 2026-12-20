package check

import (
	"math"
	"math/big"
	"unicode/utf8"
)

// A constant the compile-time evaluator folded, as static data (finding
// #1090, piece 2): cteStaticValue converts the evaluator's exact value
// (cteValue, bound by the constant's declared type, R-12-CONST-6) to the
// StaticValue the backend emits, under the type's own shape. It accepts
// exactly the types StaticConst builds from literals (staticElemType,
// staticKeyType): a scalar of a word, a String, an unbounded List, Set or
// Map of such, a non-generic group of such fields. Any other value, or one
// that does not match its type, is nil, and the constant keeps its
// evaluation at the read.

func cteStaticValue(v cteValue, ti *TypeInfo, depth int) *StaticValue {
	if ti == nil || depth > 64 {
		return nil
	}
	if IsRangeValue(ti) {
		// a range value: its two bounds, the element kind of the value
		// matching the type's (the evaluator tags an enumeration's and a
		// code point's range, cteInterpretRange)
		if v.kind != cvRange || !staticRangeElem(ti.Elem) {
			return nil
		}
		switch ti.Elem.Kind {
		case TkEnum:
			if v.s != "enum" {
				return nil
			}
			if v.lo <= v.hi && (v.lo < 0 || v.hi >= int64(len(ti.Elem.EnumNames))) {
				return nil
			}
		case TkChar:
			if v.s != "char" {
				return nil
			}
		default:
			if v.s != "" {
				return nil
			}
		}
		return &StaticValue{Type: ti, IsRange: true, RangeLo: v.lo, RangeHi: v.hi}
	}
	if ti.Kind == TkRef {
		if !staticOptType(ti) {
			return nil
		}
		if v.kind == cvNone {
			return &StaticValue{Type: ti, None: true}
		}
		inner := cteStaticValue(v, ti.Elem, depth+1)
		if inner == nil {
			return nil
		}
		return &StaticValue{Type: ti, Present: inner}
	}
	if IsText(ti) {
		if v.kind != cvString || !staticFitsCap(ti, utf8.RuneCountInString(v.s)) {
			return nil
		}
		return &StaticValue{Type: ti, Text: v.s, IsText: true}
	}
	switch ti.Kind {
	case TkBoolean:
		if v.kind != cvBool {
			return nil
		}
		if v.b {
			return &StaticValue{Type: ti, Word: 1}
		}
		return &StaticValue{Type: ti, Word: 0}
	case TkReal:
		// an approximate real: a double (a binary32 type's value is
		// exactly a binary32 one, as cteBindCheck rounds it)
		if (!IsApproximate(ti) && ti != typeReal) || v.kind != cvReal || math.IsNaN(v.f) || math.IsInf(v.f, 0) || (v.f == 0 && math.Signbit(v.f)) {
			return nil
		}
		if IsSingle(ti) && float64(float32(v.f)) != v.f {
			return nil
		}
		return &StaticValue{Type: ti, Real: v.f, IsReal: true}
	case TkDecimal:
		// a delta: the scaled integer of its own scale, inside the type's
		// span and the signed 128-bit word the run-time value is
		if v.kind != cvDec || v.dscale != ti.DecScale || v.dec == nil {
			return nil
		}
		if v.dec.BitLen() > 127 {
			return nil
		}
		if ti.HasRealBounds {
			lo, hi := ti.DecimalUnits()
			if v.dec.Cmp(lo) < 0 || v.dec.Cmp(hi) > 0 {
				return nil
			}
		}
		return &StaticValue{Type: ti, Wide: new(big.Int).Set(v.dec), IsWide: true}
	case TkEnum:
		if v.kind != cvEnum || v.i < 0 || v.i >= int64(len(ti.EnumNames)) || ti.EnumNames[v.i] != v.s {
			return nil
		}
		return &StaticValue{Type: ti, Word: v.i}
	case TkSequence:
		elem := staticListElem(ti)
		if v.kind != cvList || elem == nil || (!staticElemType(elem) && len(v.items) > 0) {
			return nil
		}
		out := &StaticValue{Type: ti}
		for _, it := range v.items {
			sv := cteStaticValue(it, elem, depth+1)
			if sv == nil {
				return nil
			}
			out.Items = append(out.Items, sv)
		}
		if !staticFitsCap(ti, len(out.Items)) {
			return nil
		}
		return out
	case TkSet:
		elem := staticListElem(ti)
		if v.kind != cvSet || elem == nil || (!staticKeyType(elem) && len(v.items) > 0) {
			return nil
		}
		out := &StaticValue{Type: ti}
		for _, it := range v.items {
			sv := cteStaticValue(it, elem, depth+1)
			if sv == nil || !staticKeyed(sv) {
				return nil
			}
			out.Items = append(out.Items, sv)
		}
		if !staticFitsCap(ti, len(out.Items)) {
			return nil
		}
		return out
	case TkCollection:
		kt, vt := ti.Key, ti.Value
		if kt == nil && len(ti.Params) >= 2 {
			kt, vt = ti.Params[0], ti.Params[1]
		}
		if v.kind != cvMap || kt == nil || vt == nil || len(v.items) != len(v.vals) || (len(v.items) > 0 && (!staticKeyType(kt) || !staticElemType(vt))) {
			return nil
		}
		out := &StaticValue{Type: ti}
		for i := range v.items {
			k := cteStaticValue(v.items[i], kt, depth+1)
			val := cteStaticValue(v.vals[i], vt, depth+1)
			if k == nil || val == nil || !staticKeyed(k) {
				return nil
			}
			out.Items = append(out.Items, k, val)
		}
		if !staticFitsCap(ti, len(out.Items)/2) {
			return nil
		}
		return out
	case TkClass:
		// a class instance: an immutable object, one immortal global
		// (finding #1474); fields in layout order like a group's
		// a BuiltParser constant holds the parser and its linked node
		// table, both folded by cteBuildParser (R-17-PARSE-24, #2089)
		if v.kind != cvGroup || mentionsTypeParam(ti) || ti.BoundedCap != 0 || len(v.fields) != len(ti.Fields) || len(ti.Fields) == 0 {
			return nil
		}
		out := &StaticValue{Type: ti}
		for _, f := range ti.Fields {
			fv, ok := v.fields[f.Name]
			if !ok || f.Type == nil {
				return nil
			}
			sv := cteStaticValue(fv, f.Type, depth+1)
			if sv == nil {
				return nil
			}
			out.Fields = append(out.Fields, sv)
		}
		return out
	case TkFunc:
		// a function value of a top-level function (a nested function's
		// closure lives on a frame)
		if v.kind != cvFunc || v.fsym == nil || v.fn == nil || v.fsym.Type == nil || v.fsym.Type.Kind != TkFunc {
			return nil
		}
		// an adapted function is map's (one parameter) or combine's (two)
		if v.adapt && (len(v.fsym.Type.Params) < 1 || len(v.fsym.Type.Params) > 2 || len(v.fsym.Type.Returns) != 1) {
			return nil
		}
		return &StaticValue{Type: ti, IsFunc: true, Func: v.fsym, Adapt: v.adapt, Kernel: v.kernel}
	case TkGroup:
		if v.kind != cvGroup || len(ti.Params) > 0 || ti.BoundedCap != 0 || len(v.fields) != len(ti.Fields) {
			return nil
		}
		out := &StaticValue{Type: ti}
		for _, f := range ti.Fields {
			fv, ok := v.fields[f.Name]
			if !ok || f.Type == nil {
				return nil
			}
			sv := cteStaticValue(fv, f.Type, depth+1)
			if sv == nil {
				return nil
			}
			out.Fields = append(out.Fields, sv)
		}
		return out
	}
	if ti.Kind == TkChar && v.kind == cvChar {
		// a code point: its scalar (cteBindCheck held a glyph subset to its members)
		return &StaticValue{Type: ti, Word: int64(v.c)}
	}
	if ti.Kind == TkIntegral && v.kind == cvInt && v.n != nil {
		// a named number past the signed word: its exact value
		return &StaticValue{Type: ti, Big: new(big.Int).Set(v.n)}
	}
	if (ti.Kind == TkIntegral || ti.Kind == TkCountable) && v.kind == cvInt && v.n == nil {
		// an Integral, or a hardware integer: the exact value fits the signed
		// word (cteBindCheck held it to the type's bounds)
		return &StaticValue{Type: ti, Word: v.i}
	}
	lo, hi, ok := staticIntBounds(ti)
	if !ok || v.kind != cvInt || v.n != nil || v.i < 0 && lo.Sign() >= 0 {
		return nil
	}
	if n := v.bigVal(); n.Cmp(lo) < 0 || n.Cmp(hi) > 0 {
		return nil
	}
	return &StaticValue{Type: ti, Word: v.i}
}
