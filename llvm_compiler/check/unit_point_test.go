package check

import (
	"math/big"
	"testing"

	"bravac/diag"
	"bravac/parse"
)

// Points and scales (unit_expr.go, unit_erase.go, unit_convert.go;
// R-02-SCALE-2 to R-02-SCALE-4, si_units_plan item 6). The fixtures under
// verification/tests/core/02_types/R-02-SCALE-* check the codes, their
// positions and the converted values; the texts are pinned here.

const unitPointPrelude = `use Io

unit Kelvin  as "K"
unit Rankine as "°R" is Kelvin * 5 / 9
unit Metre   as "m"

scale Celsius      as "°C" unit Kelvin
scale Fahrenheit   as "°F" unit Rankine from Celsius - 32 * Rankine
scale MeanSeaLevel as "MSL" unit Metre
scale GroundLevel  as "AGL" unit Metre
scale Shifted      as "sh" unit Kelvin from Celsius - 0.05 * Kelvin

ABSOLUTE_ZERO = -273.15 * Celsius

type Cabin   is delta 0.1 -60.0..60.0 scale Celsius
type Oven    is delta 0.01 -500.0..600.0 scale Fahrenheit
type WholeC  is -100..100 scale Celsius
type WholeF  is -200..300 scale Fahrenheit
type Kelvins is delta 0.1 -1_000.0..1_000.0 unit Kelvin
type Tenths  is delta 0.1 -60.0..60.0
type Height  is delta 0.1 0.0..10_000.0 scale MeanSeaLevel
type Temp    is digits 15 -500.0..1_000.0 scale Celsius
type TempF   is digits 15 -1_000.0..2_000.0 scale Fahrenheit
type ShiftedT is delta 0.1 -100.0..100.0 scale Shifted
`

// pointProbe is a function body over the prelude's points.
func pointProbe(body string) string {
	return unitPointPrelude + `
function probe(noon: Cabin, dawn: Cabin, oven: Oven, rise: Kelvins, high: Height) require none ensure none is
    ` + body + `
end probe
`
}

// wantPointMessage asserts that body reports code with exactly msg, and no
// other error.
func wantPointMessage(t *testing.T, body, code, msg string) {
	t.Helper()
	errs := unitDiags(t, pointProbe(body))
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

func TestUnitPointAccepted(t *testing.T) {
	for _, d := range unitDiags(t, pointProbe(`mutable warm: Cabin = 21.5 * Celsius
    cold: Cabin = -12.0 * Celsius
    diff: Kelvins = warm - cold
    later: Cabin = warm + 2.0 * Kelvin
    sooner: Cabin = 2.0 * Kelvin + warm
    earlier: Cabin = warm - rise
    reading: Tenths = warm / Celsius
    zero: Cabin = 0.0 * Celsius
    warm += 0.5 * Kelvin
    warm -= rise
    absolute: Kelvins = warm - ABSOLUTE_ZERO
    american: Oven = noon to Fahrenheit
    room: Oven = 21.0 * Celsius to Fahrenheit
    same: Cabin = noon to Celsius
    float: Temp = 21.0 * Celsius
    floatf: TempF = float to Fahrenheit
    hot: Boolean = warm > cold and warm in cold..later and (float to Fahrenheit) >= 0.0 * Fahrenheit
    Io.print_line(f"{diff / Kelvin} {sooner / Celsius} {earlier / Celsius} {reading} {zero / Celsius} {absolute / Kelvin}")
    Io.print_line(f"{american / Fahrenheit} {room / Fahrenheit} {same / Celsius} {floatf / Fahrenheit} {hot}")
`)) {
		t.Errorf("unexpected %s: %s", d.Code, d.Message)
	}
}

func TestUnitPointArithmeticMessages(t *testing.T) {
	wantPointMessage(t, "sum: Cabin = noon + dawn", "E_POINT_ARITHMETIC",
		"two points cannot be added: both sides are readings in °C; subtract them to get a difference in K")
	wantPointMessage(t, "both: Cabin = noon + oven", "E_POINT_ARITHMETIC",
		"two points cannot be added: left is a reading in °C, right is a reading in °F; read both on one scale and subtract them to get a difference")
	wantPointMessage(t, "twice: Cabin = 2.0 * noon", "E_POINT_ARITHMETIC",
		"a point is not multiplied: this is a reading in °C; its reading is `… / Celsius`, and a difference of two points is an amount in K")
	wantPointMessage(t, "per: Tenths = noon / Kelvin", "E_POINT_ARITHMETIC",
		"a point is not multiplied or divided: this is a reading in °C; its reading is `… / Celsius`, and a difference of two points is an amount in K")
	wantPointMessage(t, "neg: Cabin = -noon", "E_POINT_ARITHMETIC",
		"a point is not negated: -p reads nothing on °C; subtract it from a point, `q - p`, to get an amount in K")
	wantPointMessage(t, "back: Kelvins = rise - noon", "E_POINT_ARITHMETIC",
		"an amount minus a point reads nothing: the right side is a reading in °C; move the point instead, `p - …`, or subtract two points to get an amount")
	wantPointMessage(t, "again: Cabin = noon * Celsius", "E_POINT_ARITHMETIC",
		"`* Celsius` reads a plain number on °C, and this is already a reading in °C: a point is not multiplied")
}

func TestUnitPointMismatchMessages(t *testing.T) {
	wantPointMessage(t, "amount: Kelvins = noon", "E_POINT_MISMATCH",
		"`Kelvins` is in K, got a reading in °C: a point is not an amount; subtract a point from it to get one: `… - p`")
	wantPointMessage(t, "plain: Tenths = noon", "E_POINT_MISMATCH",
		"`Tenths` takes a plain number, got a reading in °C; take the reading: `… / Celsius`")
	wantPointMessage(t, "cold: Cabin = 0.0", "E_POINT_MISMATCH",
		"`Cabin` holds readings in °C, got the literal zero, an amount: the zeros of two scales are different places; write the point: `0.0 * Celsius`")
	wantPointMessage(t, "warm: Cabin = rise", "E_POINT_MISMATCH",
		"`Cabin` holds readings in °C, got an amount in K: an amount is not a point; move a point by it: `p + …`")
	wantPointMessage(t, "warm: Cabin = 21.0", "E_UNIT_MISSING",
		"`Cabin` holds readings in °C, got a plain number; write the scale: `… * Celsius`")
	wantPointMessage(t, "low: Boolean = noon > 0.0", "E_POINT_MISMATCH",
		"`>` needs two points or two amounts: one side is a reading in °C, and the right side is the literal zero, an amount; a point is written `… * Celsius`")
	wantPointMessage(t, "read: Tenths = rise / Celsius", "E_POINT_MISMATCH",
		"`/ Celsius` takes the reading of a point on °C, and this is an amount in K; an amount's number is `… / Kelvin`")
	wantPointMessage(t, "kelvins: Kelvins = noon to Kelvin", "E_POINT_MISMATCH",
		"`to Kelvin` converts an amount, and this is a reading in °C: read it on another scale, `… to S`, or take a difference first, `(… - p) to Kelvin`")
	wantPointMessage(t, "warm: Cabin = rise to Celsius", "E_POINT_MISMATCH",
		"`to Celsius` reads a point on another scale, and this is an amount in K: an amount converts to a unit, `… to Kelvin`")
	wantPointMessage(t, "warm: Cabin = 5.0 * Kelvin to Celsius", "E_POINT_MISMATCH",
		"`to Celsius` reads a point on another scale, and this is an amount in K: an amount converts to a unit, `… to Kelvin`")
}

func TestUnitScaleMismatchMessages(t *testing.T) {
	wantPointMessage(t, "mixed: Kelvins = noon - oven", "E_SCALE_MISMATCH",
		"`-` needs one scale: left is a reading in °C, right is a reading in °F; read it on °C first: `… to Celsius`")
	wantPointMessage(t, "back: Cabin = oven", "E_SCALE_MISMATCH",
		"`Cabin` holds readings in °C, got a reading in °F; read it on °C first: `… to Celsius`")
	wantPointMessage(t, "datum: Cabin = noon to MeanSeaLevel", "E_SCALE_MISMATCH",
		"`to MeanSeaLevel`: the value is a reading in °C; the scales °C and MSL are unrelated, and no conversion relates them")
	wantPointMessage(t, "datum: Height = 20.0 * Celsius to MeanSeaLevel", "E_SCALE_MISMATCH",
		"`to MeanSeaLevel`: the value is a reading in °C; the scales °C and MSL are unrelated, and no conversion relates them")
	wantPointMessage(t, "read: Tenths = noon / Fahrenheit", "E_SCALE_MISMATCH",
		"`/ Fahrenheit` takes the reading of a point on °F, and this is a reading in °C; read it on °F first: `… to Fahrenheit`")
}

func TestUnitScaleMisplaced(t *testing.T) {
	msg := "Celsius is a scale: it stands in an expression only as `n * Celsius`, the point that reads n on it, as `p / Celsius`, the reading of a point p, and after `to` (R-02-SCALE-2, R-02-SCALE-4)"
	wantPointMessage(t, "warm: Cabin = Celsius", "E_TYPE", msg)
	wantPointMessage(t, "warm: Cabin = Celsius * 21.0", "E_TYPE", msg)
	wantPointMessage(t, "warm: Cabin = noon to Celsius / Kelvin", "E_TYPE",
		"`to Celsius / Kelvin`: a scale stands after `to` alone, `… to S`; a unit expression is made of units (R-02-SCALE-4, R-02-UNIT-4)")
}

func TestUnitPointConversionExactness(t *testing.T) {
	// °F in hundredths to a 0.1 °C grid: one step is 1/180 °C
	wantPointMessage(t, "warm: Cabin = oven to Celsius", "E_CONVERSION_INEXACT",
		"`Cabin` holds multiples of 0.1 °C, and one step of `Oven` is 1/180 °C, which is not a whole number of them: the conversion would round; name the rounding, `round(… to Celsius, to = Cabin, mode = HalfEven)`, or narrow with `Cabin'try(… to Celsius)` (R-02-UNIT-10, R-02-CONV-7)")
	// whole °C to whole °F: one step is 1.8 °F
	wantPointMessage(t, `whole: WholeC = 25 * Celsius
    hot: WholeF = whole to Fahrenheit`, "E_CONVERSION_INEXACT",
		"`WholeF` holds multiples of 1 °F, and one step of `WholeC` is 1.8 °F, which is not a whole number of them: the conversion would round; name the rounding, `round(… to Fahrenheit, HalfEven)`, or narrow with `WholeF'try(… to Fahrenheit)` (R-02-UNIT-10, R-02-CONV-7)")
	// whole °F to whole °C: one step is 5/9 °C
	wantPointMessage(t, `hot: WholeF = 77 * Fahrenheit
    whole: WholeC = hot to Celsius`, "E_CONVERSION_INEXACT",
		"`WholeC` holds multiples of 1 °C, and one step of `WholeF` is 5/9 °C, which is not a whole number of them: the conversion would round; name the rounding, `round(… to Celsius, HalfEven)`, or narrow with `WholeC'try(… to Celsius)` (R-02-UNIT-10, R-02-CONV-7)")
	// the steps agree and the offset is off the grid: 0 °C reads 0.05 sh
	wantPointMessage(t, "shifted: ShiftedT = noon to Shifted", "E_CONVERSION_INEXACT",
		"`ShiftedT` holds multiples of 0.1 sh, and the zero of °C reads 0.05 sh, which is not a whole number of them: the conversion would round; name the rounding, `round(… to Shifted, to = ShiftedT, mode = HalfEven)`, or narrow with `ShiftedT'try(… to Shifted)` (R-02-UNIT-10, R-02-SCALE-4)")
	// a static operand is judged by its value
	wantPointMessage(t, "warm: Cabin = 70.0 * Fahrenheit to Celsius", "E_CONVERSION_INEXACT",
		"`Cabin` holds multiples of 0.1 °C, and this value is 190/9 °C: name the rounding, `round(… to Celsius, to = Cabin, mode = HalfEven)` (R-02-UNIT-10, R-02-NAMEDNUM-4)")
}

// TestUnitPointStaticValues: a static point is read on a related scale by
// its exact value (R-02-SCALE-4, R-02-UNIT-10).
func TestUnitPointStaticValues(t *testing.T) {
	src := unitPointPrelude + `
function main() require none ensure none is
    room: Oven = 21.0 * Celsius to Fahrenheit
    cold: Oven = -273.15 * Celsius to Fahrenheit
    zero: Oven = ABSOLUTE_ZERO to Fahrenheit
    back: Cabin = 69.8 * Fahrenheit to Celsius
    Io.print_line(f"{room / Fahrenheit} {cold / Fahrenheit} {zero / Fahrenheit} {back / Celsius}")
end main
`
	f, pdiags := parse.Parse([]byte(src), "t.brava")
	if diag.HasErrors(pdiags) {
		t.Fatalf("parse: %v", pdiags)
	}
	cr := NewCheckResult()
	pkg, rdiags := ResolveWithLoader(parse.ProgramUnitPackage(f, "", ""), BuildUniverse(), cr, newIoLoader(t))
	all := append(rdiags, Check(parse.ProgramUnitPackage(f, "", ""), pkg, cr)...)
	for _, d := range all {
		if d.Severity == diag.Error {
			t.Errorf("unexpected %s: %s", d.Code, d.Message)
		}
	}
	want := map[string]bool{"69.8": false, "-459.67": false, "21": false}
	for _, cv := range cr.UnitConversions {
		if !cv.Static || cv.ToScale == nil || cv.Value == nil {
			continue
		}
		key := cv.Value.FloatString(2)
		if cv.Value.IsInt() {
			key = cv.Value.Num().String()
		}
		switch {
		case cv.Value.Cmp(big.NewRat(349, 5)) == 0:
			want["69.8"] = true
		case cv.Value.Cmp(big.NewRat(-45967, 100)) == 0:
			want["-459.67"] = true
		case cv.Value.Cmp(big.NewRat(21, 1)) == 0:
			want["21"] = true
		default:
			t.Errorf("unexpected static value %s", key)
		}
	}
	for v, seen := range want {
		if !seen {
			t.Errorf("no static conversion to %s", v)
		}
	}
}
