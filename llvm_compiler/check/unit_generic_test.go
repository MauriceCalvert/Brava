package check

import "testing"

// Units of type parameters (unit_generic.go; R-11-TYPEPARAM-5, design
// §7.14). The fixtures under verification/tests/core/11_functions/
// R-11-TYPEPARAM-5 check the codes and their positions; the texts are
// pinned here.

const unitGenericPrelude = `
unit Radian   as "rad"
unit Degree   as "°" is pi / 180 * Radian
scale Celsius as "°C" unit Second

type Radians       is digits 15 -10.0..10.0 unit Radian
type Degrees       is digits 15 -1000.0..1000.0 unit Degree
type Cabin         is digits 15 -60.0..60.0 scale Celsius
type Kilos         is digits 15 0.0..1.0e6 unit Kilogram

function mean(a: T: Approximate, b: T) return T require none ensure none is
    return (a + b) / 2.0
end mean

function total(values: List(T: Approximate)) return T require none ensure none is
    mutable sum: T = 0.0
    for value in values
        sum += value
    end for
    return sum
end total

function kinetic_energy(mass: M: Approximate, speed: V: Approximate,
                        to: type E: Approximate unit M * V ** 2) return E
    require none
    ensure  none
is
    return 0.5 * mass * speed ** 2
end kinetic_energy

function wrapped(angle: T: Approximate unit Radian) return T require none ensure none is
    return angle
end wrapped

function shown(value: T: Numeric, places: Count) return String require none ensure none is
    return "shown"
end shown

function biggest(a: T: Comparable, b: T) return T require none ensure none is
    if a < b
        return b
    end if
    return a
end biggest
`

func wantGenericMessage(t *testing.T, src, code, msg string) {
	t.Helper()
	wantUnitMessage(t, unitGenericPrelude+src, code, msg)
}

func TestUnitGenericAccepted(t *testing.T) {
	wantUnitsAccepted(t, unitGenericPrelude+`
function midway(a: T: Approximate, b: T) return T require none ensure none is
    return mean(a, b)                                     # generic calls generic: [T] binds [T]
end midway

function main() require none ensure none is
    run: Metres = 2_400.0 * Metre
    walk: Metres = 600.0 * Metre
    middle: Metres = mean(run, walk)
    half: Metres = midway(run, 0.0)
    spans: List(Metres) = List(run, walk)
    whole: Metres = total(spans)
    mass: Kilos = 2.0 * Kilogram
    speed: MetresPerSecond = 3.0 * Metre / Second
    energy: Joules = kinetic_energy(mass, speed, to = Joules)
    turn: Radians = wrapped(1.5 * Radian)
    force: Newtons = 10.0 * Newton
    arm: Metres = 0.5 * Metre
    if mean(force * arm, force * arm) > 0.0 * Joule       # an intermediate binds T to N·m
        Io.print_line("turns")
    end if
    text: String = shown(force * arm, 1)
    pace: MetresPerSecond = mean(run, walk) / (80.0 * Second)
    warm: Cabin = biggest(21.0 * Celsius, 19.5 * Celsius) # Comparable: points compare
end main
`)
}

func TestUnitGenericBody(t *testing.T) {
	wantGenericMessage(t, `
function nudged(a: T: Approximate) return T require none ensure none is
    return a + 1.0
end nudged
`, "E_UNIT_MISSING", "`+` needs one unit: left is in [T], right is a plain number; [T] is the unit of type parameter T, fixed and unknown in this body, and no other unit stands for it (R-11-TYPEPARAM-5)")
	wantGenericMessage(t, `
function squared(a: T: Approximate) return T require none ensure none is
    return a * a
end squared
`, "E_UNIT_MISMATCH", "`T` is in [T], got [T]²; [T] is the unit of type parameter T, fixed and unknown in this body, and no other unit stands for it (R-11-TYPEPARAM-5)")
	wantGenericMessage(t, `
function stepped(a: T: Approximate) return T require none ensure none is
    return a + T(1.0)
end stepped
`, "E_UNIT_MISSING", "`T` is in [T], got a plain number; [T] is the unit of type parameter T, fixed and unknown in this body, and no other unit stands for it (R-11-TYPEPARAM-5)")
	wantUnitsAccepted(t, unitGenericPrelude+`
function plain(a: T: Approximate unit 1) return T require none ensure none is
    return a + T(1.0)                                     # held to plain numbers: one is one
end plain
`)
	wantGenericMessage(t, `
function longer(a: T: Approximate, b: Metres) return T require none ensure none is
    return a + b
end longer
`, "E_UNIT_MISMATCH", "`+` needs one unit: left is in [T], right is in m; [T] is the unit of type parameter T, fixed and unknown in this body, and no other unit stands for it (R-11-TYPEPARAM-5)")
	wantGenericMessage(t, `
function momentum(mass: M: Approximate, speed: V: Approximate,
                  to: type E: Approximate unit M * V ** 2) return E
    require none
    ensure  none
is
    return mass * speed
end momentum
`, "E_UNIT_MISMATCH", "`E` is in [M]·[V]², got [M]·[V]; [M] and [V] are the units of type parameters M and V, fixed and unknown in this body, and no other unit stands for them (R-11-TYPEPARAM-5)")
}

func TestUnitGenericCalls(t *testing.T) {
	wantGenericMessage(t, `
function main() require none ensure none is
    mass: Kilos = 2.0 * Kilogram
    speed: MetresPerSecond = 3.0 * Metre / Second
    push: Newtons = kinetic_energy(mass, speed, to = Newtons)
end main
`, "E_DIMENSION_MISMATCH", "type parameter E of `kinetic_energy` is in kg·m²/s² (`unit M * V ** 2`), got N: they measure different things, and no conversion relates them")
	wantGenericMessage(t, `
function main() require none ensure none is
    heading: Degrees = 84.0 * Degree
    turn: Degrees = wrapped(heading)
end main
`, "E_UNIT_MISMATCH", "type parameter T of `wrapped` is in rad (`unit Radian`), got ° (1 ° = π/180 rad exactly); convert it: `… to Radian`")
	wantGenericMessage(t, `
function main() require none ensure none is
    run: Metres = 2_400.0 * Metre
    climb: Feet = 300.0 * Foot
    middle: Metres = mean(run, climb)
end main
`, "E_UNIT_MISMATCH", "`Metres` is in m, got ft (1 ft = 0.3048 m exactly); convert it: `… to Metre`")
	wantGenericMessage(t, `
function main() require none ensure none is
    run: Metres = 2_400.0 * Metre
    middle: Seconds = mean(run, run)
end main
`, "E_DIMENSION_MISMATCH", "`Seconds` is in s, got m: they measure different things, and no conversion relates them")
	wantGenericMessage(t, `
function main() require none ensure none is
    noon: Cabin = 21.0 * Celsius
    middle: Cabin = mean(noon, noon)
end main
`, "E_POINT_MISMATCH", "type parameter T: Approximate of `mean` is checked as an amount of a fixed unknown unit, got a reading in °C: pass amounts, a difference of two points, or the reading `… / Celsius`")
}

func TestUnitGenericClauseNames(t *testing.T) {
	wantGenericMessage(t, `
function backwards(to: type E: Approximate unit M, mass: M: Approximate) return E require none ensure none is
    return mass
end backwards
`, "E_UNIT_DECL", "the unit of type parameter E names M, which is introduced after E: a clause names the type parameters introduced before it (R-11-TYPEPARAM-5)")
	wantGenericMessage(t, `
group Boxed(T: Approximate unit Metre) is
    value: T
end Boxed
`, "E_TYPE", "a unit clause on type parameter T of group Boxed is not implemented: a clause is checked on a function's type parameters (R-11-TYPEPARAM-5); hold the unit in a function's signature, or give the field a quantity type")
}
