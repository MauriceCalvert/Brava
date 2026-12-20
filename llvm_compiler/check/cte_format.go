package check

import (
	"math/big"
	"strconv"
	"strings"
	"unicode/utf8"

	"bravac/parse"
)

// The f-string arm of the compile-time evaluator (finding #1090,
// R-03-FSTR, R-17-FORMAT-3). An interpolated String is the concatenation
// of its literal parts and each interpolated value shown as the run-time
// formatter shows it (lower formatValue): an integer in decimal, a String
// as itself, a CodePoint as its glyph, a Boolean as TRUE or FALSE, an
// enumeration value as its variant name, a delta with exactly its type's
// places (`.0` appended at none), an approximate real in its shortest
// round-trip form (R-17-FORMAT-2). A triple-quoted f-string reads as the
// lowerer reads it: the parser normalises its body into the same Parts
// (R-03-MULTI-9, finding #1472). A glyph or quoted enumeration is not
// modelled: the f-string is unsupported there and its constant keeps its
// evaluation at the read.

func cteFormatString(env *cteEnv, sl *parse.StringLiteral) (cteValue, *cteError) {
	var sb strings.Builder
	for _, p := range sl.Parts {
		if !p.IsExpr {
			sb.WriteString(p.Text)
			continue
		}
		v, err := cteInterpret(env, p.Expr)
		if err != nil {
			return cteValue{}, err
		}
		var ti *TypeInfo
		if env.cr != nil {
			ti = env.cr.TypeOf[p.Expr]
		}
		text, ok := cteShow(v, ti)
		if !ok {
			return cteValue{}, cteErr(cteUnsupported, "cte: f-string interpolation of a value not modelled")
		}
		sb.WriteString(text)
	}
	s := sb.String()
	// R-12-CONST-10: the new string is created code point by code point.
	if err := env.allocate(int64(utf8.RuneCountInString(s))); err != nil {
		return cteValue{}, err
	}
	return cteString(s), nil
}

// cteShow is v as an f-string interpolation shows it, ok false for a
// value whose run-time rendering the evaluator does not model.
func cteShow(v cteValue, ti *TypeInfo) (string, bool) {
	switch v.kind {
	case cvString:
		return v.s, true
	case cvChar:
		return string(v.c), true
	case cvBool:
		if v.b {
			return "TRUE", true
		}
		return "FALSE", true
	case cvInt:
		// an integer past the 64-bit word (a 128-bit range) prints in
		// decimal as every integer does (R-17-FORMAT-4)
		if ti != nil {
			switch ti.Kind {
			case TkRange, TkCountable, TkIntegral, TkByte:
			default:
				return "", false
			}
		}
		return v.bigVal().String(), true
	case cvDec:
		return cteShowDecimal(v), true
	case cvReal:
		// R-17-FORMAT-2: the shortest round-trip digits of the value's own
		// precision, in the notation the rule fixes
		if ti == nil || ti.Kind != TkReal || !IsApproximate(ti) {
			return "", false
		}
		return cteShowReal(v.f, IsSingle(ti)), true
	case cvEnum:
		if ti == nil || ti.Kind != TkEnum || ti.EnumGlyphs != nil || strings.HasPrefix(v.s, `"`) {
			return "", false
		}
		return v.s, true
	}
	return "", false
}

// cteShowReal is an approximate real as R-17-FORMAT-2 prints it. With d the
// shortest digit string that reads back to the value (of binary32 for a
// single type) and n the exponent such that the value is 0.d x 10^n, the
// value is plain when -6 < n <= 21 and `d.ddde+XX` otherwise; a real
// always shows a decimal point, `.0` after digits with no fractional
// part. The value is finite and not negative zero (cteBindCheck).
func cteShowReal(f float64, single bool) string {
	bits := 64
	if single {
		bits = 32
	}
	if f == 0 {
		return "0.0"
	}
	neg := f < 0
	if neg {
		f = -f
	}
	e := strconv.FormatFloat(f, 'e', -1, bits) // d.ddde+XX
	mant, exp, _ := strings.Cut(e, "e")
	digits := strings.Replace(mant, ".", "", 1)
	e10, _ := strconv.Atoi(exp)
	n := e10 + 1
	var out string
	switch {
	case n > -6 && n <= 21:
		switch {
		case n <= 0:
			out = "0." + strings.Repeat("0", -n) + digits
		case n < len(digits):
			out = digits[:n] + "." + digits[n:]
		default:
			out = digits + strings.Repeat("0", n-len(digits)) + ".0"
		}
	default:
		frac := digits[1:]
		if frac == "" {
			frac = "0"
		}
		sign := "+"
		x := n - 1
		if x < 0 {
			sign, x = "-", -x
		}
		out = digits[:1] + "." + frac + "e" + sign + strconv.Itoa(x)
	}
	if neg {
		return "-" + out
	}
	return out
}

// cteShowDecimal formats a delta with exactly its scale's places
// (exact_format_int), `.0` after an integer-only one.
func cteShowDecimal(v cteValue) string {
	n := new(big.Int).Abs(v.dec)
	neg := v.dec.Sign() < 0
	scale := pow10Big(v.dscale)
	q, r := new(big.Int).QuoRem(n, scale, new(big.Int))
	var out string
	if v.dscale == 0 {
		out = q.String() + ".0"
	} else {
		frac := r.String()
		out = q.String() + "." + strings.Repeat("0", v.dscale-len(frac)) + frac
	}
	if neg {
		return "-" + out
	}
	return out
}
