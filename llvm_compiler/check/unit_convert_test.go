package check

import (
	"math/big"
	"strconv"
	"testing"
)

// Units of measure: conversion `x to U` (unit_convert.go; R-02-UNIT-9,
// R-02-UNIT-10). The fixtures under verification/tests/core/02_types/
// R-02-UNIT-9 and -10 check the codes, their positions and the converted
// values; the texts are pinned here.

const unitConvPrelude = `use Io

unit Metre      as "m"
unit Millimetre as "mm"  is Metre / 1000
unit Foot       as "ft"  is 0.3048 * Metre
unit Second     as "s"
unit Day        as "d"   is 86_400 * Second
unit Week       as "wk"  is 7 * Day
unit Kilogram   as "kg"
unit Gram       as "g"   is Kilogram / 1000
unit Pound      as "lb"  is 0.453_592_37 * Kilogram
unit Radian     as "rad"
unit Milliradian as "mrad" is Radian / 1000
unit Degree     as "°"   is pi * Radian / 180

type FeetCount   is 0..60_000 unit Foot
type Metres      is delta 0.0001 0.0..20_000.0 unit Metre
type MetresF     is digits 15 0.0..20_000.0 unit Metre
type FeetF       is digits 15 0.0..80_000.0 unit Foot
type Pounds      is 0..1_000_000 unit Pound
type Kilograms   is delta 0.00000001 0.0..1_000_000.0 unit Kilogram
type Grams       is 0..1_000_000_000 unit Gram
type Weeks       is 0..100 unit Week
type Degrees     is 0..360 unit Degree
type Milliradians is 0..10_000 unit Milliradian
type Reach       is delta 0.001 0.0..100.0 unit Metre
type Millimetres is 0..100_000 unit Millimetre
`

func convDiag(t *testing.T, src, code, msg string) {
	t.Helper()
	errs := unitDiags(t, unitConvPrelude+src)
	found := false
	for _, d := range errs {
		if d.Code == code && d.Message == msg {
			found = true
		} else {
			t.Errorf("unexpected %s: %s", d.Code, d.Message)
		}
	}
	if !found {
		t.Fatalf("want %s %q, got %v", code, msg, errs)
	}
}

func TestUnitConversionAccepted(t *testing.T) {
	for _, d := range unitDiags(t, unitConvPrelude+`
function main() require none ensure none is
    cruise: FeetCount = 37_000 * Foot
    height: Metres = cruise to Metre
    load: Pounds = 22_300 * Pound
    fuel: Kilograms = load to Kilogram
    weeks: Weeks = 7 * Day to Week
    arm: Reach = 1.5 * Metre
    millis: Millimetres = arm to Millimetre
    span: MetresF = 100.0 * Metre
    feet: FeetF = span to Foot
    Io.print_line(f"{height / Metre} {fuel / Kilogram} {weeks / Week} {millis / Millimetre} {feet / Foot}")
end main
`) {
		t.Errorf("unexpected %s: %s", d.Code, d.Message)
	}
}

func TestUnitConversionMessages(t *testing.T) {
	main := func(src string) string {
		return "function main() require none ensure none is\n    " + src + "\nend main\n"
	}
	for _, tc := range []struct{ src, code, msg string }{
		{"wait: MetresF = 3.0 * Second to Metre", "E_UNIT_CONVERSION",
			"`to Metre`: the value is in s, and m measures something else: no conversion relates s and m (R-02-UNIT-9)"},
		{"turn: Degrees = 90 * Degree\n    angle: Milliradians = turn to Milliradian", "E_UNIT_CONVERSION_IRRATIONAL",
			"`to Milliradian`: 1 ° = 50·π/9 mrad, an irrational ratio, and `Degrees` is exact: no exact value has that product; convert a value of a digits type and round it from there (R-02-UNIT-10)"},
		{"load: Pounds = 22_300 * Pound\n    grams: Grams = load to Gram", "E_CONVERSION_INEXACT",
			"`Grams` holds multiples of 1 g, and one step of `Pounds` is 453.59237 g, which is not a whole number of them: the conversion would round; name the rounding, `round(… to Gram, HalfEven)`, or narrow with `Grams'try(… to Gram)` (R-02-UNIT-10, R-02-CONV-7)"},
		{"cruise: FeetCount = 3 * Foot\n    height: MetresF = cruise to Metre", "E_CONVERSION_INEXACT",
			"`MetresF` is a digits type, and `to Metre` of the exact `FeetCount` is exact: the binding would round it unnamed; convert a value of a digits type, `MetresF(…) to Metre` (R-02-UNIT-10, R-02-CONV-7)"},
		{"weeks: Weeks = 3 * Day to Week", "E_CONVERSION_INEXACT",
			"`Weeks` holds multiples of 1 wk, and this value is 3/7 wk: name the rounding, `round(… to Week, HalfEven)` (R-02-UNIT-10, R-02-NAMEDNUM-4)"},
		{"load: Pounds = 22_300 * Pound\n    grams: Grams = (load to Gram) + 1 * Gram", "E_CONVERSION_INEXACT",
			"`to Gram` of the exact `Pounds` gives multiples of 453.59237 g, which no grid holds here: bind it to an integer or delta slot whose step divides that, or name the rounding, `round(… to Gram, mode)` (R-02-UNIT-10)"},
	} {
		convDiag(t, main(tc.src), tc.code, tc.msg)
	}
}

// TestUnitConversionRoundedFactor: a digits operand multiplies by the
// ratio rounded once to its format, ties to even (R-02-UNIT-10), written
// as a literal that denotes that value exactly.
func TestUnitConversionRoundedFactor(t *testing.T) {
	foot := MagOfRat(big.NewRat(3048, 10000))
	if f, err := strconv.ParseFloat(RoundedFactor(foot, false), 64); err != nil || f != 0.3048 {
		t.Errorf("double factor of the foot: %v %v", f, err)
	}
	if f, err := strconv.ParseFloat(RoundedFactor(foot, true), 64); err != nil || f != float64(float32(0.3048)) {
		t.Errorf("single factor of the foot: %v %v", f, err)
	}
	third := MagOfRat(big.NewRat(1, 3))
	if f, _ := strconv.ParseFloat(RoundedFactor(third, false), 64); f != 1.0/3 {
		t.Errorf("double factor of a third: %v", f)
	}
}
