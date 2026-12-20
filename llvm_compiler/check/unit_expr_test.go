package check

import (
	"strings"
	"testing"
)

// Units of measure in expressions (unit_expr.go, unit_erase.go;
// R-02-UNIT-5 to R-02-UNIT-8, R-02-NAMEDNUM-6, R-02-CONV-1). The fixtures
// under verification/tests/core/02_types/R-02-UNIT-5..8 check the codes and
// their positions; the texts the design gives each diagnostic (design
// §7.18, §9) are pinned here, where a message can be compared.

const unitExprPrelude = `use Io

unit Metre    as "m"
unit Second   as "s"
unit Kilogram as "kg"
unit Gram     as "g"   is Kilogram / 1000
unit Kilometre as "km" is 1000 * Metre
unit Newton   as "N"   is Kilogram * Metre / Second ** 2
unit Joule    as "J"   is Newton * Metre
unit Foot     as "ft"  is 0.3048 * Metre
unit Pound    as "lb"  is 0.453_592_37 * Kilogram
STANDARD_GRAVITY = 9.806_65 * Metre / Second ** 2
unit PoundForce as "lbf" is Pound * STANDARD_GRAVITY

type Metres            is digits 15 0.0..1.0e6 unit Metre
type Feet              is digits 15 0.0..1.0e6 unit Foot
type Seconds           is digits 15 0.001..1.0e6 unit Second
type MetresPerSecond   is digits 15 -1.0e6..1.0e6 unit Metre / Second
type FeetPerSecond     is digits 15 -1.0e6..1.0e6 unit Foot / Second
type Newtons           is digits 15 0.0..1.0e9 unit Newton
type Joules            is digits 15 0.0..1.0e12 unit Joule
type NewtonSeconds     is digits 15 0.0..1.0e9 unit Newton * Second
type PoundForceSeconds is digits 15 0.0..1.0e9 unit PoundForce * Second
type Kilograms         is delta 0.000_000_01 0.0..500_000.0 unit Kilogram
type Pounds            is 0..1_000_000 unit Pound
type Plain             is digits 15 0.0..1.0e9
type Ratio             is digits 15 0.0..1.0e9 unit Metre / Metre
type Tally             is 0..1_000_000 unit Metre
type Count             is 0..1_000_000
`

// wantUnitMessage asserts that src reports code with exactly the message
// msg, and no other error.
func wantUnitMessage(t *testing.T, src, code, msg string) {
	t.Helper()
	errs := unitDiags(t, unitExprPrelude+src)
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

// wantUnitsAccepted asserts that src checks without an error.
func wantUnitsAccepted(t *testing.T, src string) {
	t.Helper()
	for _, d := range unitDiags(t, unitExprPrelude+src) {
		t.Errorf("unexpected %s: %s", d.Code, d.Message)
	}
}

func TestUnitExprAccepted(t *testing.T) {
	wantUnitsAccepted(t, `
function burn(impulse: NewtonSeconds) return Plain require none ensure none is
    return impulse / (Newton * Second)
end burn

function main() require none ensure none is
    span: Metres = 2_400.0 * Metre
    time: Seconds = 80.0 * Second
    pace: MetresPerSecond = span / time
    force: Newtons = 3.0 * Newton
    work: Joules = force * span
    total: Metres = 0.0
    total = total + span
    total += 1.5 * Metre
    total *= 2.0
    if pace > 0.0 and span >= 0.0 * Metre and total in 0.0 * Metre..10_000.0 * Metre
        Io.print_line(f"{span / Metre} {burn(120.5 * Newton * Second)}")
    end if
    bare: Plain = span / Metre
    reading: Plain = 12.0
    measured: Metres = reading * Metre
    steps: Tally = 7 * Metre
    whole: Count = steps / Metre
    shares: Ratio = span / span
    accel: MetresPerSecond = STANDARD_GRAVITY * time
    unit_speed: MetresPerSecond = Metre / Second
    spans: List(Metres) = List(1.0 * Metre, span, 0.0)
    square: Joules = force * span ** 1
    Io.print_line(f"{bare} {measured} {whole} {shares} {accel} {unit_speed} {count(spans)} {square}")
end main
`)
}

// The brief's cases (design §9) and the texts of §7.18.
func TestUnitExprBriefCases(t *testing.T) {
	wantUnitMessage(t, `
function burn(impulse: NewtonSeconds) require none ensure none is
    Io.print_line(f"{impulse / (Newton * Second)}")
end burn

function main() require none ensure none is
    impulse: PoundForceSeconds = 120.5 * PoundForce * Second
    burn(impulse)
end main
`, "E_UNIT_MISMATCH", "`NewtonSeconds` is in N·s, got lbf·s (1 lbf·s = 4.4482216152605 N·s exactly); convert it: `… to Newton * Second`")

	wantUnitMessage(t, `
function main() require none ensure none is
    approach: MetresPerSecond = 3.0 * Metre / Second
    retreat: FeetPerSecond = 4.0 * Foot / Second
    closing: MetresPerSecond = approach + retreat
    Io.print_line(f"{closing / (Metre / Second)}")
end main
`, "E_UNIT_MISMATCH", "`+` needs one unit: left is in m/s, right is in ft/s (1 ft/s = 0.3048 m/s exactly); convert one side: `… to Metre / Second`")

	wantUnitMessage(t, `
function main() require none ensure none is
    load: Pounds = 22_300 * Pound
    fuel: Kilograms = load
    Io.print_line(f"{fuel / Kilogram}")
end main
`, "E_UNIT_MISMATCH", "`Kilograms` is in kg, got lb (1 lb = 0.45359237 kg exactly); convert it: `… to Kilogram`")
}

func TestUnitExprMissing(t *testing.T) {
	wantUnitMessage(t, `
function main() require none ensure none is
    limit: Metres = 5.0
    Io.print_line(f"{limit / Metre}")
end main
`, "E_UNIT_MISSING", "`Metres` is in m, got a plain number; write the unit: `… * Metre`")

	wantUnitMessage(t, `
function main() require none ensure none is
    runway: Metres = 5.0 * Metre
    total: Metres = runway + 300.0
    Io.print_line(f"{total / Metre}")
end main
`, "E_UNIT_MISSING", "`+` needs one unit: left is in m, right is a plain number; write the unit: `… * Metre`")
}

func TestUnitExprDimension(t *testing.T) {
	wantUnitMessage(t, `
function main() require none ensure none is
    runway: Metres = 5.0 * Metre
    elapsed: Seconds = 2.0 * Second
    total: Metres = runway + elapsed
    Io.print_line(f"{total / Metre}")
end main
`, "E_DIMENSION_MISMATCH", "`+` needs one unit: left is in m, right is in s, which measure different things, and no conversion relates them")

	wantUnitMessage(t, `
function main() require none ensure none is
    runway: Metres = 5.0 * Metre
    bare: Plain = runway
    Io.print_line(f"{bare}")
end main
`, "E_DIMENSION_MISMATCH", "`Plain` takes a plain number, got a value in m; take its number: `… / Metre`")

	wantUnitMessage(t, `
function main() require none ensure none is
    runway: Metres = 5.0 * Metre
    bare: Seconds = runway
    Io.print_line(f"{bare / Second}")
end main
`, "E_DIMENSION_MISMATCH", "`Seconds` is in s, got m: they measure different things, and no conversion relates them")
}

// A value whose units cancel to a number other than one: the signature of
// a forgotten prefix (design §7.18).
func TestUnitExprCancelFactor(t *testing.T) {
	wantUnitMessage(t, `
function main() require none ensure none is
    runway: Metres = 5.0 * Metre
    bare: Plain = runway / Kilometre
    Io.print_line(f"{bare}")
end main
`, "E_UNIT_MISMATCH", "`Plain` takes a plain number, got a value in m/km: the units cancel but leave a factor of 0.001; convert it: `… to 1`")
}

func TestUnitExprExponent(t *testing.T) {
	wantUnitMessage(t, `
function power_of(base: Metres, n: Count) return Plain require none ensure none is
    return base ** n / Metre
end power_of

function main() require none ensure none is
    Io.print_line(f"{power_of(2.0 * Metre, 3)}")
end main
`, "E_UNIT_EXPONENT", "`**` on a value in m needs a static integer exponent: the unit of the result cannot follow a run-time value; a computed power takes plain numbers (`Math.power`, R-02-UNIT-7)")
}

// A conversion never changes a unit (R-02-CONV-1).
func TestUnitExprConversion(t *testing.T) {
	wantUnitMessage(t, `
function main() require none ensure none is
    cruise: Feet = 37_000.0 * Foot
    height: Metres = Metres(cruise)
    Io.print_line(f"{height / Metre}")
end main
`, "E_UNIT_MISMATCH", "`Metres` is in m, got ft (1 ft = 0.3048 m exactly); convert it: `… to Metre`")
	wantUnitsAccepted(t, `
type Coarse is digits 6 0.0..1.0e6 unit Metre

function main() require none ensure none is
    coarse: Coarse = 3.0 * Metre
    again: Metres = Metres(coarse)
    Io.print_line(f"{again / Metre}")
end main
`)
}

// A scale is a value only from item 6; a unit where no quantity stands.
func TestUnitExprNotAValue(t *testing.T) {
	errs := unitDiags(t, unitExprPrelude+`
function main() require none ensure none is
    height: Metres = Metre(3.0)
    Io.print_line(f"{height / Metre}")
end main
`)
	if len(errs) == 0 || errs[0].Code != "E_TYPE" || !strings.Contains(errs[0].Message, "Metre is a unit") {
		t.Fatalf("want E_TYPE for a unit as a callee, got %v", errs)
	}
}

// Every argument is a slot, in the method form as in the free form, the
// receiver being parameter 1 (R-02-UNIT-8).
func TestUnitExprMethodArgs(t *testing.T) {
	const legs = `
group Leg is
    span: Metres
    time: Seconds
end Leg

function stretched(leg: Leg, by: Metres) return Metres require none ensure none is
    return leg.span + by
end stretched
`
	wantUnitMessage(t, legs+`
function main() require none ensure none is
    leg: Leg = Leg(span = 1.0 * Metre, time = 2.0 * Second)
    longer: Metres = leg.stretched(5.0)
    Io.print_line(f"{longer / Metre}")
end main
`, "E_UNIT_MISSING", "`Metres` is in m, got a plain number; write the unit: `… * Metre`")
	wantUnitMessage(t, legs+`
function main() require none ensure none is
    leg: Leg = Leg(span = 1.0 * Metre, time = 2.0 * Second)
    longer: Metres = leg.stretched(by = 5.0 * Second)
    Io.print_line(f"{longer / Metre}")
end main
`, "E_DIMENSION_MISMATCH", "`Metres` is in m, got s: they measure different things, and no conversion relates them")
	wantUnitsAccepted(t, legs+`
function main() require none ensure none is
    leg: Leg = Leg(span = 1.0 * Metre, time = 2.0 * Second)
    longer: Metres = leg.stretched(5.0 * Metre)
    same: Metres = leg.stretched(0.0)
    Io.print_line(f"{longer / Metre} {same / Metre}")
end main
`)
	wantUnitMessage(t, `
function main() require none ensure none is
    mutable spans: List(Metres) = List(1.0 * Metre)
    spans = spans.append(5.0)
    Io.print_line(f"{count(spans)}")
end main
`, "E_UNIT_MISSING", "`Metres` is in m, got a plain number; write the unit: `… * Metre`")
	wantUnitMessage(t, `
function main() require none ensure none is
    mutable spans: List(Metres) = List(1.0 * Metre)
    spans = append(spans, 5.0)
    Io.print_line(f"{count(spans)}")
end main
`, "E_UNIT_MISSING", "`Metres` is in m, got a plain number; write the unit: `… * Metre`")
	wantUnitsAccepted(t, `
function main() require none ensure none is
    mutable spans: List(Metres) = List(1.0 * Metre)
    spans = spans.append(5.0 * Metre)
    spans = spans.append(0.0)
    spans = append(spans, 2.0 * Metre)
    Io.print_line(f"{count(spans)}")
end main
`)
}

// A Map's key and value are slots too.
func TestUnitExprMapArgs(t *testing.T) {
	wantUnitMessage(t, `
function main() require none ensure none is
    mutable legs: Map(String, Metres) = Map("first" = 1.0 * Metre)
    legs = legs.put("second", 2.0 * Second)
    Io.print_line(f"{count(legs)}")
end main
`, "E_DIMENSION_MISMATCH", "`Metres` is in m, got s: they measure different things, and no conversion relates them")
}
