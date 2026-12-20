package lower

import (
	"fmt"
	"math/big"
	"strings"

	"bravac/check"
	"bravac/lower/ir"
	"bravac/parse"
	"bravac/scan"
)

// Finding #431: lowering of the §2.5 glyph and code forms.
//
//   - a one-glyph literal the checker typed as a glyph enumeration is
//     that member's ordinal (R-02-GLYPH-4);
//   - `m'code` is the member's number, `T'code(n)` the member numbered n:
//     an ordinal for a code enumeration, the scalar for CodePoint; a
//     run-time n on CodePoint is an @CodePoint, NONE for a surrogate or a
//     number above 0x10_FFFF (R-02-CODE-3).

// glyphMemberOrdinal returns the ordinal of the member of t whose glyph
// is the literal e, or -1.
func glyphMemberOrdinal(t *check.TypeInfo, e parse.Expr) int {
	g, ok := parse.GlyphText(e)
	if !ok || t == nil {
		return -1
	}
	for i, mg := range t.EnumGlyphs {
		if mg == g {
			return i
		}
	}
	return -1
}

// enumDisplayNames is the text each member formats as: its glyph when it
// has one, else its name (R-02-GLYPH-7).
func enumDisplayNames(ti *check.TypeInfo, names []string) []string {
	if ti == nil || ti.EnumGlyphs == nil {
		return names
	}
	out := make([]string, len(names))
	for i, n := range names {
		out[i] = n
		if i < len(ti.EnumGlyphs) && ti.EnumGlyphs[i] != "" {
			out[i] = ti.EnumGlyphs[i]
		} else if strings.HasPrefix(n, `"`) {
			out[i] = strings.Trim(n, `"`)
		}
	}
	return out
}

// lowerCodeAttrValue lowers `m'code` on a code-enumeration member.
func (l *lowerer) lowerCodeAttrValue(sym *check.Symbol) (value, bool) {
	if sym == nil || sym.Type == nil || sym.Type.EnumCodes == nil {
		return value{}, false
	}
	for i, n := range sym.Type.EnumNames {
		if n == sym.Name && i < len(sym.Type.EnumCodes) {
			return value{reg: fmt.Sprintf("%d", sym.Type.EnumCodes[i]), ty: "i64"}, true
		}
	}
	return value{}, false
}

// lowerCodeCall lowers `T'code(n)`.
func (l *lowerer) lowerCodeCall(x *parse.CallExpr) (value, bool) {
	a := check.CodeAttrCall(x)
	if a == nil || len(x.Args) != 1 {
		return value{}, false
	}
	res := l.cr.TypeOf[x]
	if res == nil {
		panic("lowerCodeCall: T'code(n) without a type from the checker")
	}
	if res.Kind != check.TkRef {
		n, ok := staticIntExpr(x.Args[0].Value)
		if !ok {
			panic("lowerCodeCall: a non-optional T'code(n) needs a static n (the checker types it)")
		}
		if res.Kind == check.TkEnum {
			return value{reg: fmt.Sprintf("%d", check.CodeOrdinal(res, n)), ty: ir.LLVMType(res)}, true
		}
		return value{reg: fmt.Sprintf("%d", n), ty: "i64"}, true
	}
	v := l.lowerExprV(x.Args[0].Value)
	return l.codePointOfV(res, l.widenIntTypedI64(v, l.exprTypeInfo(x.Args[0].Value))), true
}

// codePointOfV is `CodePoint'code(n)` at run time (res its `@CodePoint`
// type, reg the integer n on the word): n when it is a Unicode scalar
// value, else NONE. Shared by both paths.
func (l *lowerer) codePointOfV(res *check.TypeInfo, reg string) value {
	optTy := ir.LLVMType(res)
	elemTy := ir.LLVMType(res.Elem)
	ge := l.b.FreshReg()
	l.b.Emit("%s = icmp sge i64 %s, 0", ge, reg)
	le := l.b.FreshReg()
	l.b.Emit("%s = icmp sle i64 %s, 1114111", le, reg)
	lo := l.b.FreshReg()
	l.b.Emit("%s = icmp slt i64 %s, 55296", lo, reg)
	hi := l.b.FreshReg()
	l.b.Emit("%s = icmp sgt i64 %s, 57343", hi, reg)
	notSur := l.b.FreshReg()
	l.b.Emit("%s = or i1 %s, %s", notSur, lo, hi)
	in := l.b.FreshReg()
	l.b.Emit("%s = and i1 %s, %s", in, ge, le)
	fits := l.b.FreshReg()
	l.b.Emit("%s = and i1 %s, %s", fits, in, notSur)
	payload := reg
	if elemTy != "i64" {
		payload = l.b.FreshReg()
		l.b.Emit("%s = trunc i64 %s to %s", payload, reg, elemTy)
	}
	o1 := l.b.FreshReg()
	l.b.Emit("%s = insertvalue %s zeroinitializer, i1 %s, 0", o1, optTy, fits)
	o2 := l.b.FreshReg()
	l.b.Emit("%s = insertvalue %s %s, %s %s, 1", o2, optTy, o1, elemTy, payload)
	return value{reg: o2, ty: optTy}
}

// staticIntExpr folds an integer literal expression (literals, unary
// minus, + - *).
func staticIntExpr(e parse.Expr) (int64, bool) {
	switch x := e.(type) {
	case *parse.IntLiteral:
		n, ok := new(big.Int).SetString(strings.ReplaceAll(x.Text, "_", ""), 0)
		if !ok || !n.IsInt64() {
			return 0, false
		}
		return n.Int64(), true
	case *parse.UnaryExpr:
		v, ok := staticIntExpr(x.X)
		if ok && x.Op == scan.MINUS {
			return -v, true
		}
		return v, ok
	}
	return 0, false
}

// emitCharHoleGuard ANDs fits with "reg is no hole of the glyph subset".
func (l *lowerer) emitCharHoleGuard(fits, reg, cmpTy string, ti *check.TypeInfo) string {
	if ti == nil {
		return fits
	}
	for _, h := range ti.CharHoles {
		ne := l.b.FreshReg()
		l.b.Emit("%s = icmp ne %s %s, %d", ne, cmpTy, reg, h)
		r := l.b.FreshReg()
		l.b.Emit("%s = and i1 %s, %s", r, fits, ne)
		fits = r
	}
	return fits
}

// lowerGlyphListLiteral builds `"GATTACA"` as a List(Base): one ordinal
// per glyph.
func (l *lowerer) lowerGlyphListLiteral(x *parse.StringLiteral, ti *check.TypeInfo) (value, bool) {
	el := ti.Elem
	if el == nil && len(ti.Params) > 0 {
		el = ti.Params[0]
	}
	if el == nil || el.Kind != check.TkEnum || el.EnumGlyphs == nil {
		return value{}, false
	}
	text, ok := parse.GlyphText(x)
	if !ok {
		return value{}, false
	}
	seq := l.b.FreshReg()
	l.emitSeqNewRawTag(seq, textSlotTag)
	for _, r := range text {
		ord := -1
		for i, g := range el.EnumGlyphs {
			if g == string(r) {
				ord = i
				break
			}
		}
		if ord < 0 {
			panic("lowerGlyphListLiteral: a glyph that is no member (the checker rejects it)")
		}
		l.emitRTCall("void @brava_rt_seq_append(ptr %s, i64 %d)", seq, ord)
	}
	return value{reg: seq, ty: "ptr"}, true
}

// lowerGlyphToCodePoint lowers `CodePoint(b)` for a value b of a glyph
// or code enumeration (R-02-GLYPH-6): a select chain from the member's
// ordinal to its code point. A glyph-less member has none; the checker
// admits the conversion only on glyph enumerations, so it maps to 0.
func (l *lowerer) lowerGlyphToCodePoint(argE parse.Expr, at *check.TypeInfo) value {
	ord := l.widenIntTypedI64(l.lowerExprV(argE), at)
	r := "0"
	for i := range at.EnumNames {
		code := int64(-1)
		switch {
		case at.EnumCodes != nil && i < len(at.EnumCodes):
			code = at.EnumCodes[i]
		case i < len(at.EnumGlyphs) && at.EnumGlyphs[i] != "":
			code = int64([]rune(at.EnumGlyphs[i])[0])
		}
		if code < 0 {
			continue
		}
		eq := l.b.FreshReg()
		l.b.Emit("%s = icmp eq i64 %s, %d", eq, ord, i)
		o := l.b.FreshReg()
		l.b.Emit("%s = select i1 %s, i64 %d, i64 %s", o, eq, code, r)
		r = o
	}
	return value{reg: r, ty: "i64"}
}
