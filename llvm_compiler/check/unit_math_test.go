package check

import (
	"strings"
	"testing"

	"bravac/diag"
	"bravac/parse"
)

// The unit rules of Math's numeric functions (unit_math.go; R-17-MATH-16,
// design §7.15). The fixtures under verification/tests/core/17_library/
// R-17-MATH-16 check the codes and their positions against the real
// standard_source/Math; the texts are pinned here, against a Math whose
// public signatures are the real ones (the checker's own test loader serves
// no other package, and the real Math needs its kernels).

const mathStub = `package Math is

public

type Rounding is (HalfEven, HalfUp, HalfDown, Floor, Ceiling,
                  TowardZero, AwayFromZero)

function sqrt(x: Real64) return Real64 require none ensure none is
    return x
end sqrt

function cbrt(x: Real64) return Real64 require none ensure none is
    return x
end cbrt

function floor(x: Real64) return Real64 require none ensure none is
    return x
end floor

function ceil(x: Real64) return Real64 require none ensure none is
    return x
end ceil

function truncate(x: Real64) return Real64 require none ensure none is
    return x
end truncate

function round(x: T: Numeric, mode: Rounding) return Integral require none ensure none

function round(x: T: Numeric, step: T, mode: Rounding) return T require none ensure none

function fma(x: Real64, y: Real64, z: Real64) return Real64 require none ensure none is
    return x
end fma

function abs(x: Real64) return Real64 require none ensure none is
    return x
end abs

function min(a: Real64, b: Real64) return Real64 require none ensure none is
    return a
end min

function max(a: Real64, b: Real64) return Real64 require none ensure none is
    return a
end max

function abs(x: T: Discrete) return T require none ensure none is
    return x
end abs

function abs(x: T: Exact) return T require none ensure none is
    return x
end abs

function min(a: T: Discrete, b: T) return T require none ensure none is
    return a
end min

function min(a: T: Exact, b: T) return T require none ensure none is
    return a
end min

function max(a: T: Discrete, b: T) return T require none ensure none is
    return a
end max

function max(a: T: Exact, b: T) return T require none ensure none is
    return a
end max

function clamp(x: Real64, low: Real64, high: Real64) return Real64
    require low <= high
is
    return x
end clamp

function sin(x: Real64) return Real64 require none ensure none is
    return x
end sin

function cos(x: Real64) return Real64 require none ensure none is
    return x
end cos

function tan(x: Real64) return Real64 require none ensure none is
    return x
end tan

function atan(x: Real64) return Real64 require none ensure none is
    return x
end atan

function atan2(y: Real64, x: Real64) return Real64 require none ensure none is
    return x
end atan2

function asin(x: Real64) return Real64 require none ensure none is
    return x
end asin

function acos(x: Real64) return Real64 require none ensure none is
    return x
end acos

function exp(x: Real64) return Real64 require none ensure none is
    return x
end exp

function ln(x: Real64) return Real64 require none ensure none is
    return x
end ln

function log10(x: Real64) return Real64 require none ensure none is
    return x
end log10

function log2(x: Real64) return Real64 require none ensure none is
    return x
end log2

function power(base: Real64, exponent: Real64) return Real64 require none ensure none is
    return base
end power

end Math
`

// mathLoader serves Io and the stub Math.
type mathLoader struct {
	io   *ioLoader
	math map[string][]*Symbol
}

func (l *mathLoader) LoadPackage(path []string) (map[string][]*Symbol, error) {
	if joinPath(path) == "Math" {
		return l.math, nil
	}
	return l.io.LoadPackage(path)
}

func newMathLoader(t *testing.T) *mathLoader {
	t.Helper()
	f, pdiags := parse.Parse([]byte(mathStub), "math.brava")
	if diag.HasErrors(pdiags) {
		t.Fatalf("parse math stub: %v", pdiags)
	}
	pkg := parse.ProgramUnitPackage(f, "", "Math")
	cr := NewCheckResult()
	scope, rdiags := Resolve(pkg, BuildUniverse(), cr)
	if diag.HasErrors(rdiags) {
		t.Fatalf("resolve math stub: %v", rdiags)
	}
	if cdiags := CheckWithOptions(pkg, scope, cr, true); diag.HasErrors(cdiags) {
		t.Fatalf("check math stub: %v", cdiags)
	}
	out := make(map[string][]*Symbol)
	for _, syms := range scope.Symbols {
		for _, s := range syms {
			if s == nil || s.Kind != SymPackage || s.Decl == nil {
				continue
			}
			if inner := cr.Scopes[s.Decl]; inner != nil {
				for name, ms := range inner.Symbols {
					for _, m := range ms {
						if m != nil && !m.Imported {
							out[name] = append(out[name], m)
						}
					}
				}
			}
		}
	}
	if len(out["sqrt"]) == 0 {
		t.Fatalf("math stub published no sqrt")
	}
	return &mathLoader{io: newIoLoader(t), math: out}
}

// mathDiags checks src with Io and Math in scope and returns every error.
func mathDiags(t *testing.T, src string) []diag.Diagnostic {
	t.Helper()
	f, pdiags := parse.Parse([]byte(src), "t.brava")
	if diag.HasErrors(pdiags) {
		t.Fatalf("parse: %v", pdiags)
	}
	cr := NewCheckResult()
	pkg, rdiags := ResolveWithLoader(parse.ProgramUnitPackage(f, "", ""), BuildUniverse(), cr, newMathLoader(t))
	all := append([]diag.Diagnostic{}, rdiags...)
	all = append(all, Check(parse.ProgramUnitPackage(f, "", ""), pkg, cr)...)
	var errs []diag.Diagnostic
	for _, d := range all {
		if d.Severity == diag.Error {
			errs = append(errs, d)
		}
	}
	return errs
}

// mathPrelude is the units and types of the tests below, after the
// prelude of unit_expr_test.go.
var mathPrelude = strings.Replace(unitExprPrelude, "use Io\n", "use Io\nuse Math\n", 1) + `
unit Radian   as "rad"
unit Degree   as "°"  is pi / 180 * Radian
unit Kelvin   as "K"
scale Celsius as "°C" unit Kelvin
scale Rankine as "°R" unit Kelvin

type SquareMetres is digits 15 0.0..1.0e9 unit Metre ** 2
type CubicMetres  is digits 15 0.0..1.0e12 unit Metre ** 3
type Radians      is digits 15 -10.0..10.0 unit Radian
type Degrees      is digits 15 -1000.0..1000.0 unit Degree
type Number       is digits 15 -1.0e9..1.0e9
type Masses       is digits 15 0.0..1.0e9 unit Kilogram
type Accels       is digits 15 -1.0e9..1.0e9 unit Metre / Second ** 2
type Forces       is digits 15 -1.0e9..1.0e9 unit Newton
type Cabin        is delta 0.1 -60.0..60.0 scale Celsius
type Deck         is delta 0.1 0.0..1000.0 scale Rankine
type Rounded      is delta 0.01 0.0..1000.0 unit Metre
type Steps        is delta 0.01 0.0..1000.0 unit Foot
type Ropes        is 0..1000 unit Metre
type Whole        is 0..1000
`

// wantMath asserts that src reports code with exactly the message msg;
// other errors are the type rules' own (a result bound to a slot of the
// operand's type) and are not judged.
func wantMath(t *testing.T, src, code, msg string) {
	t.Helper()
	found := false
	errs := mathDiags(t, mathPrelude+src)
	for _, d := range errs {
		if d.Code == code && d.Message == msg {
			found = true
		}
	}
	if !found {
		t.Fatalf("want %s %q, got %v", code, msg, errs)
	}
}

func TestUnitMathAccepted(t *testing.T) {
	for _, d := range mathDiags(t, mathPrelude+`
function main() require none ensure none is
    area: SquareMetres = 144.0 * Metre ** 2
    volume: CubicMetres = 27.0 * Metre ** 3
    side: Metres = sqrt(area)
    rooted: Metres = area.sqrt()
    qualified: Metres = Math.sqrt(area)
    edge: Metres = cbrt(volume)
    span: Metres = 2.0 * Metre
    again: Metres = sqrt(span) * sqrt(span)
    heading: Degrees = 90.0 * Degree
    turn: Radians = 1.5 * Radian
    height: Number = sin(heading to Radian)
    plain: Number = cos(0.5)
    bent: Number = tan(turn)
    zero: Number = sin(0.0)
    north: MetresPerSecond = 3.0 * Metre / Second
    east: MetresPerSecond = 4.0 * Metre / Second
    bearing: Radians = atan2(north, east) * Radian
    inverse: Radians = asin(0.5) * Radian
    arc: Radians = acos(0.5) * Radian + atan(1.0) * Radian
    shorter: Metres = min(side, 5.0 * Metre)
    named: Metres = max(a = side, b = 5.0 * Metre)
    clipped: Metres = clamp(side, 0.0, 20.0 * Metre)
    magnitude: MetresPerSecond = abs(north - east)
    down: Metres = floor(side / 5.0)
    up: Metres = ceil(side / 5.0)
    cut: Metres = truncate(side / 5.0)
    mass: Masses = 2.0 * Kilogram
    accel: Accels = 9.0 * Metre / Second ** 2
    push: Forces = 1.0 * Newton
    total: Forces = fma(mass, accel, push)
    free: Number = fma(2.0, 3.0, 4.0)
    decay: Number = exp(-span / (4.0 * Metre))
    logs: Number = ln(2.0) + log2(8.0) + log10(100.0) + power(2.0, 3.0)
    low: Cabin = 18.5 * Celsius
    high: Cabin = 21.0 * Celsius
    cold: Cabin = min(low, high)
    warm: Cabin = max(low, high)
    rope: Ropes = 7 * Metre
    pair: Ropes = 2 * Metre
    whole: Whole = Whole(quotient(rope, pair))
    rest: Ropes = remainder(rope, pair)
    near: Ropes = min(rope, pair)
    steps: Rounded = 1.37 * Metre
    snapped: Rounded = round(steps, step = 0.25 * Metre, mode = HalfEven)
    Io.print_line(f"{side} {rooted} {qualified} {edge} {again} {height} {plain} {bent} {zero} {bearing}")
    Io.print_line(f"{inverse} {arc} {shorter} {named} {clipped} {magnitude} {down} {up} {cut} {total} {free}")
    Io.print_line(f"{decay} {logs} {cold} {warm} {whole} {rest} {near} {snapped}")
end main
`) {
		t.Errorf("unexpected %s: %s", d.Code, d.Message)
	}
}

// A program without units is the program it was: every function over
// plain numbers, the result typed by its argument (R-17-MATH-1).
func TestUnitMathPlainNumbers(t *testing.T) {
	for _, d := range mathDiags(t, `use Io
use Math

type Wide is digits 15 -1.0e6..1.0e6

function main() require none ensure none is
    base: Wide = 2.0
    root: Wide = sqrt(base)
    turn: Wide = sin(base) + cos(base) + atan2(base, root)
    both: Wide = min(max(base, root), abs(turn))
    grow: Wide = exp(ln(base)) + power(base, 2.0) + fma(base, root, turn)
    Io.print_line(f"{root} {turn} {both} {grow}")
end main
`) {
		t.Errorf("unexpected %s: %s", d.Code, d.Message)
	}
}

func TestUnitMathAngle(t *testing.T) {
	wantMath(t, `
function main() require none ensure none is
    heading: Degrees = 84.0 * Degree
    height: Number = sin(heading)
    Io.print_line(f"{height}")
end main
`, "E_UNIT_MISMATCH",
		"`sin` takes a plain number or an angle in rad, got ° (1 ° = π/180 rad exactly); convert it: `sin(… to Radian)`")
	wantMath(t, `
function main() require none ensure none is
    elapsed: Seconds = 4.0 * Second
    height: Number = cos(elapsed)
    Io.print_line(f"{height}")
end main
`, "E_DIMENSION_MISMATCH",
		"`cos` takes a plain number or an angle in radians, got a value in s: they measure different things, and no conversion relates them")
}

func TestUnitMathPlainOnly(t *testing.T) {
	wantMath(t, `
function main() require none ensure none is
    elapsed: Seconds = 4.0 * Second
    growth: Number = exp(elapsed)
    Io.print_line(f"{growth}")
end main
`, "E_DIMENSION_MISMATCH",
		"`exp` takes a plain number, got a value in s; take its number: `… / Second`")
	wantMath(t, `
function main() require none ensure none is
    runway: Metres = 20.0 * Metre
    squared: Number = power(runway, 2.0)
    Io.print_line(f"{squared}")
end main
`, "E_DIMENSION_MISMATCH",
		"`power` takes a plain number, got a value in m; take its number: `… / Metre`")
	wantMath(t, `
function main() require none ensure none is
    reach: Metres = 1.0 * Metre
    angle: Number = asin(reach)
    Io.print_line(f"{angle}")
end main
`, "E_DIMENSION_MISMATCH",
		"`asin` takes a plain number, got a value in m; take its number: `… / Metre`")
	wantMath(t, `
function main() require none ensure none is
    ratio: Ratio = 3.0 * Metre / Metre
    scaled: Number = ln(ratio * 1000.0 * Metre / Kilometre)
    Io.print_line(f"{scaled}")
end main
`, "E_UNIT_MISMATCH",
		"`ln` takes a plain number, got a value in m/km: the units cancel but leave a factor of 0.001; convert it: `… to 1`")
}

func TestUnitMathSameUnit(t *testing.T) {
	wantMath(t, `
function main() require none ensure none is
    runway: Metres = 2_400.0 * Metre
    apron: Feet = 300.0 * Foot
    shorter: Metres = min(runway, apron)
    Io.print_line(f"{shorter}")
end main
`, "E_UNIT_MISMATCH",
		"`min` needs one unit: left is in m, right is in ft (1 ft = 0.3048 m exactly); convert one side: `… to Metre`")
	wantMath(t, `
function main() require none ensure none is
    runway: Metres = 2_400.0 * Metre
    shorter: Metres = max(runway, 300.0)
    Io.print_line(f"{shorter}")
end main
`, "E_UNIT_MISSING",
		"`max` needs one unit: left is in m, right is a plain number; write the unit: `… * Metre`")
	wantMath(t, `
function main() require none ensure none is
    runway: Metres = 2_400.0 * Metre
    elapsed: Seconds = 4.0 * Second
    shorter: Metres = clamp(runway, 0.0, elapsed)
    Io.print_line(f"{shorter}")
end main
`, "E_DIMENSION_MISMATCH",
		"`clamp` needs one unit: left is in m, right is in s, which measure different things, and no conversion relates them")
	wantMath(t, `
function main() require none ensure none is
    cabin: Cabin = 18.5 * Celsius
    deck: Deck = 530.0 * Rankine
    colder: Cabin = min(cabin, deck)
    Io.print_line(f"{colder}")
end main
`, "E_SCALE_MISMATCH",
		"`min` needs one scale: left is a reading in °C, right is a reading in °R; the scales °R and °C are unrelated, and no conversion relates them")
	wantMath(t, `
function main() require none ensure none is
    cabin: Cabin = 18.5 * Celsius
    size: Cabin = abs(cabin)
    Io.print_line(f"{size}")
end main
`, "E_POINT_MISMATCH",
		"`abs` takes an amount, and this is a reading in °C; a point is no amount, and a difference of two points is an amount in K")
}

func TestUnitMathResults(t *testing.T) {
	// the result carries the unit computed and binds like any expression
	wantMath(t, `
function main() require none ensure none is
    area: SquareMetres = 144.0 * Metre ** 2
    wait: Seconds = sqrt(area)
    Io.print_line(f"{wait}")
end main
`, "E_DIMENSION_MISMATCH",
		"`Seconds` is in s, got m: they measure different things, and no conversion relates them")
	// a root that does not come out stays a rational power
	wantMath(t, `
function main() require none ensure none is
    span: Metres = 4.0 * Metre
    bare: Number = sqrt(span)
    Io.print_line(f"{bare}")
end main
`, "E_DIMENSION_MISMATCH",
		"`Number` takes a plain number, got a value in m^(1/2); take its number: `… / Metre ** (1/2)`")
	wantMath(t, `
function main() require none ensure none is
    volume: CubicMetres = 27.0 * Metre ** 3
    wait: Metres = cbrt(volume) * 2.0 * Second
    Io.print_line(f"{wait}")
end main
`, "E_DIMENSION_MISMATCH",
		"`Metres` is in m, got m·s: they measure different things, and no conversion relates them")
	wantMath(t, `
function main() require none ensure none is
    north: MetresPerSecond = 3.0 * Metre / Second
    angle: Radians = atan2(north, north)
    Io.print_line(f"{angle}")
end main
`, "E_UNIT_MISSING",
		"`Radians` is in rad, got a plain number; write the unit: `… * Radian`")
}

func TestUnitMathFmaAndAtan2(t *testing.T) {
	wantMath(t, `
function main() require none ensure none is
    mass: Masses = 2.0 * Kilogram
    accel: Accels = 9.0 * Metre / Second ** 2
    reach: Metres = 1.0 * Metre
    total: Forces = fma(mass, accel, reach)
    Io.print_line(f"{total}")
end main
`, "E_DIMENSION_MISMATCH",
		"`fma` needs one unit: left is in kg·m/s², right is in m, which measure different things, and no conversion relates them")
	wantMath(t, `
function main() require none ensure none is
    north: MetresPerSecond = 3.0 * Metre / Second
    east: Metres = 4.0 * Metre
    angle: Number = atan2(north, east)
    Io.print_line(f"{angle}")
end main
`, "E_DIMENSION_MISMATCH",
		"`atan2` needs one unit: left is in m/s, right is in m, which measure different things, and no conversion relates them")
	wantMath(t, `
function main() require none ensure none is
    steps: Rounded = 1.37 * Metre
    cut: Steps = 1.0 * Foot
    snapped: Rounded = round(steps, step = cut, mode = HalfEven)
    Io.print_line(f"{snapped}")
end main
`, "E_UNIT_MISMATCH",
		"`round` needs one unit: left is in m, right is in ft (1 ft = 0.3048 m exactly); convert one side: `… to Metre`")
}

// A function of another package named like one of Math's has no rule.
func TestUnitMathOtherFunction(t *testing.T) {
	for _, d := range mathDiags(t, `use Io

unit Metre as "m"
type Metres is digits 15 0.0..1.0e6 unit Metre

function sqrt(x: Metres) return Metres require none ensure none is
    return x
end sqrt

function main() require none ensure none is
    span: Metres = 4.0 * Metre
    root: Metres = sqrt(span)
    Io.print_line(f"{root}")
end main
`) {
		t.Errorf("unexpected %s: %s", d.Code, d.Message)
	}
}
