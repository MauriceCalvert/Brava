package prove

import (
	"math"
	"testing"
)

// fltOf: the abstract float lo..hi (binary64) of two float64 values.
func fltOf(lo, hi float64) *AVal {
	return aflt(false, fltKey(math.Float64bits(lo)), fltKey(math.Float64bits(hi)))
}

// TestFmaCorners (finding #2287): fma's interval is x * y + z rounded once at
// the corners of the operands' box, and an interval that may reach ±∞ is an
// E_FLOAT_CEILING.
func TestFmaCorners(t *testing.T) {
	r, err := libFmaOf([]*AVal{fltOf(-1, 1), fltOf(-1, 1), fltOf(-9, 9.5)})
	if err != nil {
		t.Fatal(err)
	}
	if got := fltOf(-10, 10.5); r.Lo.Cmp(got.Lo) != 0 || r.Hi.Cmp(got.Hi) != 0 {
		t.Fatalf("fma interval %s..%s, want -10..10.5", fmtKey(r.Lo), fmtKey(r.Hi))
	}
	// one rounding: 1 + 2^-53 + 2^-80 rounds up once, where the two-step
	// x * y + z would round 1 + 2^-53 to even first
	x, y := 1+math.Ldexp(1, -27), 1+math.Ldexp(1, -26)
	z := -math.Ldexp(1, -26) - math.Ldexp(1, -27)
	r, err = libFmaOf([]*AVal{fltOf(x, x), fltOf(y, y), fltOf(z, z)})
	if err != nil {
		t.Fatal(err)
	}
	if want := math.FMA(x, y, z); r.Lo.Cmp(fltKey(math.Float64bits(want))) != 0 || r.Hi.Cmp(r.Lo) != 0 {
		t.Fatalf("fma point %s..%s, want %v", fmtKey(r.Lo), fmtKey(r.Hi), want)
	}
	_, err = libFmaOf([]*AVal{fltOf(0, 1e300), fltOf(0, 1e300), fltOf(0, 0)})
	if err == nil || !err.Ceiling {
		t.Fatalf("fma of 1e300 * 1e300: %v, want E_FLOAT_CEILING", err)
	}
	// a sum that rounds to +inf only by z: the product alone is finite
	_, err = libFmaOf([]*AVal{fltOf(1, 1), fltOf(math.MaxFloat64, math.MaxFloat64), fltOf(0, math.Ldexp(1, 970))})
	if err == nil || !err.Ceiling {
		t.Fatalf("fma reaching the overflow threshold: %v, want E_FLOAT_CEILING", err)
	}
}
