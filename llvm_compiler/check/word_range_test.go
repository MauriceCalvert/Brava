package check

import (
	"math"
	"testing"

	"bravac/diag"
	"bravac/parse"
)

// resolveWordSrc parses and resolves src, returning the resolver
// diagnostics and the package scope's type for name.
func resolveWordSrc(t *testing.T, src, name string) ([]diag.Diagnostic, *TypeInfo) {
	t.Helper()
	f, pdiags := parse.Parse([]byte(src), "t.brava")
	if diag.HasErrors(pdiags) {
		t.Fatalf("parse: %v", pdiags)
	}
	cr := NewCheckResult()
	pkg, rdiags := Resolve(parse.ProgramUnitPackage(f, "", ""), BuildUniverse(), cr)
	var ti *TypeInfo
	if sym := pkg.Lookup(name); sym != nil {
		ti = sym.Type
	}
	return rdiags, ti
}

// TestWordRangeBounds covers finding #506: range bounds past int64 are
// evaluated exactly, and a range inside the unsigned 64-bit word is a word
// type with its declared bounds (they used to wrap or fold to 0).
func TestWordRangeBounds(t *testing.T) {
	cases := []struct {
		decl   string
		lo, hi uint64
	}{
		{"0..18_446_744_073_709_551_615", 0, math.MaxUint64},
		{"0..0xFFFF_FFFF_FFFF_FFFF", 0, math.MaxUint64},
		{"0..2 ** 64 - 1", 0, math.MaxUint64},
		{"0..2 ** 63", 0, 1 << 63},
		{"5..TOP", 5, 1<<63 + 7},
	}
	for _, c := range cases {
		src := "TOP = 2 ** 63 + 7\ntype W is " + c.decl + "\n"
		ds, ti := resolveWordSrc(t, src, "W")
		if diag.HasErrors(ds) {
			t.Errorf("%s: unexpected diagnostics %v", c.decl, ds)
			continue
		}
		if !IsWord(ti) {
			t.Errorf("%s: got %+v, want a word type", c.decl, ti)
			continue
		}
		if lo, hi := WordBounds(ti); lo != c.lo || hi != c.hi {
			t.Errorf("%s: bounds %d..%d, want %d..%d", c.decl, lo, hi, c.lo, c.hi)
		}
	}
}

// TestRangeBoundsPastWordWide: a range needing more than 64 bits of
// storage, inside the signed 128-bit word, is a wide range stored as i128
// (finding #514); one inside the unsigned 128-bit word is read unsigned
// (finding #722); any other is rejected.
func TestRangeBoundsPastWordWide(t *testing.T) {
	for _, decl := range []string{"0..2 ** 64", "-(2 ** 64)..0", "-1..2 ** 63", "-(2 ** 127)..2 ** 127 - 1"} {
		ds, ti := resolveWordSrc(t, "type W is "+decl+"\n", "W")
		if diag.HasErrors(ds) || !IsWide(ti) {
			t.Errorf("%s: got %+v %v, want a wide type", decl, ti, ds)
		}
	}
	// Inside the unsigned 128-bit word: a wide range read unsigned
	// (finding #722).
	for _, decl := range []string{"0..2 ** 127", "0..2 ** 128 - 1", "2 ** 127..2 ** 128 - 1"} {
		ds, ti := resolveWordSrc(t, "type W is "+decl+"\n", "W")
		if diag.HasErrors(ds) || !IsWideUnsigned(ti) {
			t.Errorf("%s: got %+v %v, want an unsigned wide type", decl, ti, ds)
		}
	}
	for _, decl := range []string{"0..2 ** 128", "-(2 ** 127) - 1..0", "-1..2 ** 127"} {
		ds, _ := resolveWordSrc(t, "type W is "+decl+"\n", "W")
		if !hasDiagCode(ds, "E_RANGE", "more than 128 bits") {
			t.Errorf("%s: expected E_RANGE, got %v", decl, ds)
		}
	}
}

// TestRangeBoundsInt64Unchanged: ordinary ranges keep their TkRange form.
func TestRangeBoundsInt64Unchanged(t *testing.T) {
	ds, ti := resolveWordSrc(t, "type W is -9_223_372_036_854_775_808..9_223_372_036_854_775_807\n", "W")
	if diag.HasErrors(ds) || ti == nil || ti.Kind != TkRange || ti.Low != math.MinInt64 || ti.High != math.MaxInt64 {
		t.Fatalf("got %+v %v", ti, ds)
	}
}
