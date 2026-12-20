package check

// Unit tests for the exact CTE arithmetic (R-12-CONST-6, finding #1090
// piece 1): big integers, binding-time range checks, binary32 rounding
// and signed-zero normalisation.

import (
	"math"
	"testing"

	"bravac/parse"
	"bravac/scan"
)

func TestCTEExactBigInteger(t *testing.T) {
	env := newCTEEnv(nil)
	// 2 ** 70 + 1 does not fit int64; the exact value survives a round
	// trip through subtraction.
	p := mustInterpret(t, binOp(scan.STARSTAR, intLit("2"), intLit("70")), env)
	if p.n == nil || p.bigVal().BitLen() != 71 {
		t.Fatalf("2**70 not exact: %+v", p)
	}
	d := mustInterpret(t, binOp(scan.MINUS, binOp(scan.PLUS, binOp(scan.STARSTAR, intLit("2"), intLit("70")), intLit("5")),
		binOp(scan.STARSTAR, intLit("2"), intLit("70"))), env)
	if d.kind != cvInt || d.n != nil || d.i != 5 {
		t.Fatalf("(2**70+5)-2**70 = %+v, want 5", d)
	}
	g := mustInterpret(t, binOp(scan.GT, binOp(scan.STARSTAR, intLit("2"), intLit("64")), intLit("9223372036854775807")), env)
	if !g.b {
		t.Fatalf("2**64 > int64 max must hold")
	}
	big := mustInterpret(t, intLit("340282366920938463463374607431768211456"), env)
	if big.n == nil {
		t.Fatalf("literal 2**128 must be exact")
	}
}

func TestCTEPowLimit(t *testing.T) {
	env := newCTEEnv(nil)
	_, err := cteInterpret(env, binOp(scan.STARSTAR, intLit("2"), intLit("1000000000")))
	if err == nil || err.kind != cteAllocLimit {
		t.Fatalf("runaway power: err=%v, want allocation limit", err)
	}
}

func TestCTEBindCheck(t *testing.T) {
	small := &TypeInfo{Kind: TkRange, Low: 0, High: 100}
	if _, err := cteBindCheck(cteInt(101), small); err == nil || err.kind != ctePanic {
		t.Fatalf("101 into 0..100: err=%v", err)
	}
	if v, err := cteBindCheck(cteInt(100), small); err != nil || v.i != 100 {
		t.Fatalf("100 into 0..100: %v %v", v, err)
	}
	huge := cteBigInt(cteIntFromText("99999999999999999999").bigVal())
	if _, err := cteBindCheck(huge, small); err == nil || err.kind != ctePanic {
		t.Fatalf("huge into 0..100 must panic")
	}
	flt := &TypeInfo{Kind: TkReal, FloatDigits: 15, HasRealBounds: true, RealLow: -10, RealHigh: 10}
	if _, err := cteBindCheck(cteReal(11), flt); err == nil || err.kind != ctePanic {
		t.Fatalf("11.0 outside -10..10 must panic")
	}
	if _, err := cteBindCheck(cteReal(math.Inf(1)), flt); err == nil {
		t.Fatalf("infinity must panic")
	}
	v, err := cteBindCheck(cteReal(math.Copysign(0, -1)), flt)
	if err != nil || math.Signbit(v.f) {
		t.Fatalf("-0.0 must bind as +0.0: %v %v", v, err)
	}
	f32 := &TypeInfo{Kind: TkReal, FloatDigits: 6}
	v, err = cteBindCheck(cteReal(0.1), f32)
	if err != nil || v.f != float64(float32(0.1)) {
		t.Fatalf("binary32 rounding: %v %v", v, err)
	}
}

// A real power folds only when its exact value is a binary64 one; any
// other power is the run-time power's (R-00-REALPOW-1). A fractional power
// once folded to 0.0, the evaluator's placeholder (R-12-CONST-5).
func TestCTERealPowerRoundsOnce(t *testing.T) {
	env := newCTEEnv(nil)
	exact := []struct {
		base, exp string
		want      float64
	}{
		{"2.0", "10", 1024},
		{"1.5", "3", 3.375},
		{"2.0", "0", 1},
		{"0.0", "3", 0},
		{"0.5", "4", 0.0625},
	}
	for _, c := range exact {
		v := mustInterpret(t, binOp(scan.STARSTAR, realLit(c.base), intLit(c.exp)), env)
		if v.kind != cvReal || v.f != c.want {
			t.Errorf("%s ** %s = %+v, want %g", c.base, c.exp, v, c.want)
		}
	}
	neg := mustInterpret(t, binOp(scan.STARSTAR, realLit("2.0"), unOp(scan.MINUS, realLit("2.0"))), env)
	if neg.kind != cvReal || neg.f != 0.25 {
		t.Errorf("2.0 ** -2.0 = %+v, want 0.25", neg)
	}
	rounded := []struct {
		base string
		exp  parse.Expr
		want float64
	}{
		{"4.0", realLit("0.5"), 2},
		{"9.0", realLit("0.5"), 3},
		{"2.0", realLit("10.5"), 1448.1546878700494},
		{"0.1", intLit("3"), 0.0010000000000000002},
		{"2.0", realLit("0.5"), math.Sqrt2},
	}
	for _, c := range rounded {
		v := mustInterpret(t, binOp(scan.STARSTAR, realLit(c.base), c.exp), env)
		if v.kind != cvReal || math.Abs(v.f-c.want) > math.Abs(c.want)*2e-16 {
			t.Errorf("%s ** x = %+v, want %.17g", c.base, v, c.want)
		}
	}
	declined := []struct {
		base string
		exp  parse.Expr
		why  string
	}{
		{"-4.0", realLit("0.5"), "a negative base with a fractional exponent"},
		{"10.0", intLit("400"), "beyond the binary64 range"},
		{"0.0", unOp(scan.MINUS, intLit("1")), "a zero base with a negative exponent"},
		{"2.0", intLit("2000"), "past the exponent bound"},
	}
	for _, c := range declined {
		_, err := cteInterpret(env, binOp(scan.STARSTAR, realLit(c.base), c.exp))
		if err == nil || err.kind != cteUnsupported {
			t.Errorf("%s ** (%s): err=%v, want cteUnsupported, left to the run-time power", c.base, c.why, err)
		}
	}
}
