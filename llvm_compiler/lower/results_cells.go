package lower

import (
	"fmt"
	"math/big"
	"strings"

	"bravac/check"
	"bravac/lower/ir"
	"bravac/parse"
)

// The several results of a function (§11.2.2, R-11-RET-3) are one LLVM
// aggregate, each result in its own representation (resultsType, finding
// #1092). Two places still lay them out in 64-bit cells: the caller's
// frame buffer of the tuple result-slot variant (finding #847) and the
// message of a callback of several parameters (callbackParts). In the
// tuple variant's buffer a result whose LLVM type is one machine word (an
// integer of at most 64 bits, a Boolean, an enumeration, a real, a
// pointer) takes one cell in the cell convention of a collection slot
// (coerce; a real bit-preserved, slotEncode); every other result — a
// 128-bit integer, a delta, an inline optional `{i1, T}`, a range value
// `{lo, hi}` — its memory image, ceil(size/8) cells (finding #1120: a
// 128-bit result kept only its low word). The layout is a function of
// the results' types alone (tupCellOffsets), which the variant and its
// caller both know.

// resultWord reports whether a result of LLVM type ty takes one cell in
// the cell convention.
func resultWord(ty string) bool {
	switch ty {
	case "i1", "i8", "i16", "i32", "i64", "float", "double", "ptr":
		return true
	}
	return false
}

// resultCells is the number of cells a result of LLVM type ty takes.
func resultCells(ty string) int {
	if resultWord(ty) {
		return 1
	}
	size, _ := llvmSizeAlign(ty)
	return (size + 7) / 8
}

// llvmSizeAlign is the store size and ABI alignment of the LLVM type ty
// on the x86-64 data layout (i128 aligned to 16).
func llvmSizeAlign(ty string) (int, int) {
	ty = strings.TrimSpace(ty)
	switch ty {
	case "i1", "i8":
		return 1, 1
	case "i16":
		return 2, 2
	case "i32", "float":
		return 4, 4
	case "i64", "double", "ptr":
		return 8, 8
	case "i128":
		return 16, 16
	}
	if parts := splitAggregate(ty); parts != nil {
		off, maxAlign := 0, 1
		for _, p := range parts {
			s, a := llvmSizeAlign(p)
			off = (off + a - 1) / a * a
			off += s
			if a > maxAlign {
				maxAlign = a
			}
		}
		return (off + maxAlign - 1) / maxAlign * maxAlign, maxAlign
	}
	if strings.HasPrefix(ty, "[") {
		var n int
		var el string
		if _, err := fmt.Sscanf(ty, "[%d x", &n); err == nil {
			if i := strings.Index(ty, " x "); i >= 0 {
				el = strings.TrimSuffix(strings.TrimSpace(ty[i+3:]), "]")
			}
		}
		if el != "" {
			s, a := llvmSizeAlign(el)
			return n * s, a
		}
	}
	panic(fmt.Sprintf("lower: no layout for the result type %s", ty))
}

// noteResultSubst records the type arguments of the call x of a generic
// function of several results (resultTypesOf).
func (l *lowerer) noteResultSubst(x *parse.CallExpr, rets []*check.TypeInfo, subst map[string]*check.TypeInfo) {
	if x == nil || len(rets) < 2 || subst == nil {
		return
	}
	if l.resultSubst == nil {
		l.resultSubst = map[*parse.CallExpr]map[string]*check.TypeInfo{}
	}
	l.resultSubst[x] = subst
}

// resultLLVM is the LLVM type of the result type ti.
func resultLLVM(ti *check.TypeInfo) string {
	ty := ir.LLVMType(ti)
	if ty == "" || ty == "void" {
		return "i64"
	}
	return ty
}

// bindResultCell binds the result v, of result type from (nil when
// unknown), to a destructuring target (or a forwarding function's result)
// of type ti stored as want: range-checked by the result's exact value
// (R-02-ARITH-4) and brought to the target's storage. A 128-bit result,
// or an unsigned word's, is judged at 128 bits by its own reading before
// it is cut to a narrower target (finding #1123: an i128 result was
// truncated unchecked, and a word past 2**63 sign-extended into a wide
// target).
func (l *lowerer) bindResultCell(from, ti *check.TypeInfo, v value, want string) value {
	wordFrom := from != nil && check.IsWord(from) && v.ty == "i64"
	if isIntType(want) && (v.ty == "i128" || (wordFrom && (want == "i128" || !check.IsWord(ti)))) {
		wide := v.reg
		if v.ty != "i128" {
			wide = l.liftI128(v, true)
		}
		lo, hi, ok := boundsI128(ti)
		if !ok && ti != nil && (ti.Kind == check.TkIntegral || ti.Kind == check.TkCountable) && want != "i128" {
			lo, hi, ok = big.NewInt(-1<<63), new(big.Int).SetUint64(1<<63-1), true
		}
		if ok {
			l.emitI128BoundCheck(wide, lo, hi, "RangeOverflow")
		}
		if want == "i128" {
			return value{reg: wide, ty: "i128"}
		}
		r := l.b.FreshReg()
		l.b.Emit("%s = trunc i128 %s to %s", r, wide, want)
		return value{reg: r, ty: want}
	}
	l.emitNarrowCheck(ti, v)
	return value{reg: coerce(l.b, v, want), ty: want}
}
