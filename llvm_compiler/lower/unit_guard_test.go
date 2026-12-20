package lower

import (
	"bravac/check"
	"os"
	"path/filepath"
	"regexp"
	"sort"
	"strings"
	"testing"
)

// The guard of si_units_plan item 14 (R-02-UNIT-11): a unit costs
// nothing. One program is compiled twice, with its units and with them
// stripped (no `unit` declaration, no `unit` clause, no `* Unit` or
// `/ Unit` operand), and every function's IR must be the same. The program
// covers integer, `delta` and `digits` quantity types, a named quantity,
// `q / U`, `n * U` on each kind, a unit operand alone and as a dividend,
// arithmetic, comparisons, a group field and a list element, and a
// conversion `x to U` of factor 1 on each kind, which emits nothing
// (R-02-UNIT-10). Points (R-02-SCALE-2, -3) on a `delta` and a `digits`
// type of a scale: `n * S`, `p / S`, `p - q` passed and returned, `p + d`,
// `p - d` and comparisons. A conversion between scales other than the
// identity is arithmetic of its own (R-02-SCALE-4) and is not here.
// Generic code (R-11-TYPEPARAM-5): a function over a quantity type
// instantiated at two types, and one whose result type is held by a
// `unit` clause over the other type parameters (which stays in the
// unit-free program: it names no declared unit); units are erased before
// monomorphisation, so the instances are the unit-free program's.
//
//
// A formatted quantity is the one place the IR legitimately differs: the
// symbol is a string constant after the number (R-17-FORMAT-6). The
// stripped program writes that constant by hand where the program with
// units formats a quantity (formattedBySymbol), so the two must still
// compile to the same IR: the f-string of a quantity, `to_string` inside
// an f-string and outside one, each with its symbol and nothing more
// (`fixed` is rewritten as `to_string` is, and the test loader has no
// Format).

const unitGuardProgram = `use Io

unit Metre    as "m"
unit Second   as "s"
unit Kilogram as "kg"
unit Newton   as "N" is Kilogram * Metre / Second ** 2
unit Hertz    as "Hz" is 1 / Second
unit Kelvin   as "K"

scale Celsius as "°C" unit Kelvin

STANDARD_GRAVITY = 9.806_65 * Metre / Second ** 2
LEG = 120 * Metre

type Metres    is digits 15 0.0..100_000.0 unit Metre
type Seconds   is digits 15 0.001..10_000.0 unit Second
type Speed     is digits 15 0.0..1.0e9 unit Metre / Second
type Rate      is digits 15 0.0..1.0e9 unit Hertz
type Tally     is 0..1_000_000 unit Metre
type Mass      is delta 0.01 0.0..1_000_000.0 unit Kilogram
type Accel     is delta 0.000_01 0.0..100.0 unit Metre / Second ** 2
type Cabin     is delta 0.1 -60.0..60.0 scale Celsius
type Kelvins   is delta 0.1 -200.0..200.0 unit Kelvin
type Reading   is digits 15 -100.0..100.0 scale Celsius
type Newtons   is digits 15 0.0..1.0e9 unit Newton
type Torque    is digits 15 0.0..1.0e12 unit Newton * Metre

group Leg is
    span: Metres
    time: Seconds
end Leg

function speed_of(leg: Leg) return Speed require none ensure none is
    return leg.span / leg.time
end speed_of

function longer(a: Tally, b: Tally) return Tally require none ensure none is
    if a > b
        return a
    end if
    return b
end longer

function warmer(a: Cabin, b: Cabin) return Kelvins require none ensure none is
    return a - b
end warmer

function rate_of(t: Seconds) return Rate require none ensure none is
    return Hertz / (t / Second)
end rate_of

function mean(a: T: Approximate, b: T) return T require none ensure none is
    return (a + b) / 2.0
end mean

function moment(force: F: Approximate, arm: D: Approximate, to: type E: Approximate unit F * D) return E
    require none
    ensure  none
is
    return force * arm
end moment

function main() require none ensure none is
    run: Metres = 2_400.0 * Metre
    taxi: Metres = 0.0
    time: Seconds = 80.0 * Second
    leg: Leg = Leg(span = run + taxi, time = time)
    pace: Speed = speed_of(leg)
    unit_speed: Speed = Metre / Second
    steps: Tally = 7 * Metre
    far: Tally = longer(steps, LEG)
    cargo: Mass = 12.5 * Kilogram + 0.25 * Kilogram
    gravity: Accel = STANDARD_GRAVITY
    spans: List(Metres) = List(1.5 * Metre, run, 0.0)
    total: Metres = 0.0
    for s in spans
        total = total + s
    end for
    mutable acc: Metres = 0.0 * Metre
    acc += run
    acc *= 2.0
    if pace > 0.0 and far >= steps and cargo < 100.0 * Kilogram and total <= 10_000.0 * Metre
        Io.print_line(f"{pace / (Metre / Second)} {far / Metre} {cargo / Kilogram} {gravity / (Metre / Second ** 2)} {acc / Metre} {unit_speed / (Metre / Second)} {rate_of(time) / Hertz}")
    end if
    same: Metres = run to Metre
    again: Tally = steps to Metre
    held: Mass = cargo to Kilogram
    fast: Speed = pace to Metre / Second
    Io.print_line(f"{same / Metre} {again / Metre} {held / Kilogram} {fast / (Metre / Second)}")
    Io.print_line(f"{run}|{to_string(far)}|{pace}|" & to_string(steps) & f"|{cargo}")
    noon: Cabin = 21.5 * Celsius
    dawn: Cabin = 12.0 * Celsius
    rise: Kelvins = warmer(noon, dawn)
    later: Cabin = noon + 2.0 * Kelvin
    earlier: Cabin = noon - 1.5 * Kelvin
    shown: Reading = 20.0 * Celsius
    if later > noon and earlier < noon and noon >= dawn and shown > 0.5 * Celsius
        Io.print_line(f"{rise / Kelvin} {later / Celsius} {earlier / Celsius} {shown / Celsius}")
    end if
    middle: Metres = mean(run, taxi)
    pause: Seconds = mean(time, time)
    push: Newtons = 12.0 * Newton
    turn: Torque = moment(push, run, to = Torque)
    Io.print_line(f"{middle / Metre} {pause / Second} {turn / Newton / Metre}")
end main
`

// stripUnits removes the units of unitGuardProgram, keeping every line
// (and so every line number) in place.
func stripUnits(src string) string {
	unitNames := `(?:Metre|Second|Kilogram|Newton|Hertz|Kelvin|Celsius|Radian)`
	rules := []struct{ re, to string }{
		{regexp.QuoteMeta(formattedWithUnits), formattedBySymbol}, // R-17-FORMAT-6
		{`(?m)^unit .*$`, ``},                                  // declarations
		{`(?m)^scale .*$`, ``},                                 // scales
		{`(?m) scale Celsius$`, ``},                            // scale clauses
		{` to ` + unitNames + `( / ` + unitNames + `)?\b`, ``}, // to U, to U / V
		{`= ` + unitNames + ` / ` + unitNames + `\b`, `= 1.0`}, // a unit operand alone
		{`return Hertz / `, `return 1.0 / `},                   // a unit operand as a dividend
		{`(?m) unit ` + unitNames + `(?:(?: \*| /| \*\*) ` + `(?:` + unitNames + `|\d+))*$`, ``}, // clauses
		{` \* \(` + unitNames + ` / ` + unitNames + `( \*\* \d+)?\)`, ``},                        // * (U / V ** n)
		{` / \(` + unitNames + ` / ` + unitNames + `( \*\* \d+)?\)`, ``},                         // / (U / V ** n)
		{` \* ` + unitNames + `( / ` + unitNames + `( \*\* \d+)?)?\b`, ``},                       // * U / V ** n
		{` / ` + unitNames + `\b`, ``},                                                           // / U
	}
	for _, r := range rules {
		src = regexp.MustCompile(r.re).ReplaceAllString(src, r.to)
	}
	return src
}

// formattedWithUnits is the line of unitGuardProgram that formats
// quantities, and formattedBySymbol the same line in the stripped program,
// each symbol written as the string constant the compiler appends.
const (
	formattedWithUnits = `Io.print_line(f"{run}|{to_string(far)}|{pace}|" & to_string(steps) & f"|{cargo}")`
	formattedBySymbol  = `Io.print_line(f"{run} m|{to_string(far)} m|{pace} m/s|" & f"{to_string(steps)} m" & f"|{cargo} kg")`
)

var (
	irDefine = regexp.MustCompile(`(?m)^define [^@]*@([^(]+)\(`)
	irDebug  = regexp.MustCompile(`, !dbg ![0-9]+|!dbg ![0-9]+`)
)

// irFunctions splits a module's IR into its function definitions, by
// name, without debug locations.
func irFunctions(ir string) map[string]string {
	out := map[string]string{}
	lines := strings.Split(ir, "\n")
	for i := 0; i < len(lines); i++ {
		m := irDefine.FindStringSubmatch(lines[i])
		if m == nil {
			continue
		}
		var b strings.Builder
		for ; i < len(lines); i++ {
			b.WriteString(irDebug.ReplaceAllString(lines[i], ""))
			b.WriteString("\n")
			if lines[i] == "}" {
				break
			}
		}
		out[m[1]] = b.String()
	}
	return out
}

func TestUnitGuardSameIR(t *testing.T) {
	stripped := stripUnits(unitGuardProgram)
	if regexp.MustCompile(`\b(?:Metre|Second|Kilogram|Newton|Hertz|Kelvin|Celsius)\b`).MatchString(stripped) {
		t.Fatalf("stripping left a unit name:\n%s", stripped)
	}
	withIR, withoutIR := compileSource(t, unitGuardProgram), compileSource(t, stripped)
	if dir := os.Getenv("BRAVA_UNIT_GUARD_DUMP"); dir != "" {
		_ = os.WriteFile(filepath.Join(dir, "with.ll"), []byte(withIR), 0o644)
		_ = os.WriteFile(filepath.Join(dir, "without.ll"), []byte(withoutIR), 0o644)
	}
	with, without := irFunctions(withIR), irFunctions(withoutIR)
	if len(with) == 0 {
		t.Fatalf("no function in the IR")
	}
	var names []string
	for n := range with {
		names = append(names, n)
	}
	sort.Strings(names)
	for _, n := range names {
		if w, ok := without[n]; !ok {
			t.Errorf("function %s is missing from the program without units", n)
		} else if w != with[n] {
			t.Errorf("function %s differs:\n%s", n, lineDiff(with[n], w))
		}
	}
	for n := range without {
		if _, ok := with[n]; !ok {
			t.Errorf("function %s is missing from the program with units", n)
		}
	}
}

// lineDiff shows the lines of a and b that differ, a few around each.
func lineDiff(a, b string) string {
	al, bl := strings.Split(a, "\n"), strings.Split(b, "\n")
	var out strings.Builder
	n := len(al)
	if len(bl) > n {
		n = len(bl)
	}
	shown := 0
	for i := 0; i < n && shown < 40; i++ {
		var x, y string
		if i < len(al) {
			x = al[i]
		}
		if i < len(bl) {
			y = bl[i]
		}
		if x != y {
			out.WriteString("- " + x + "\n+ " + y + "\n")
			shown++
		}
	}
	return out.String()
}

// Math over quantities (R-17-MATH-16, si_units_plan item 8). The unit
// rules of the numeric functions are the checker's: a call over quantities
// lowers to the call the program without units makes. Math is an extern
// package here (a stub with the signatures of standard_source/Math, whose
// kernels the lowerer's tests do not build): the program with units and the
// stripped one must call the same functions with the same arguments.
const mathGuardStub = `package Math is
public
function sqrt(x: Real64) return Real64 require none ensure none is
    return x
end sqrt
function abs(x: Real64) return Real64 require none ensure none is
    return x
end abs
function min(a: Real64, b: Real64) return Real64 require none ensure none is
    return a
end min
function max(a: Real64, b: Real64) return Real64 require none ensure none is
    return a
end max
function clamp(x: Real64, low: Real64, high: Real64) return Real64 require none ensure none is
    return x
end clamp
function sin(x: Real64) return Real64 require none ensure none is
    return x
end sin
function exp(x: Real64) return Real64 require none ensure none is
    return x
end exp
function atan2(y: Real64, x: Real64) return Real64 require none ensure none is
    return x
end atan2
end Math
`

const mathGuardProgram = `use Io
use Math

unit Metre    as "m"

type Metres  is digits 15 0.0..100_000.0 unit Metre
type Number  is digits 15 -1.0e9..1.0e9

function diagonal(length: Metres, width: Metres) return Metres require none ensure none is
    return sqrt(length * width)
end diagonal

function nearest(a: Metres, b: Metres, far: Metres) return Metres require none ensure none is
    return clamp(min(a, b), abs(a - b), max(far, b))
end nearest

function swing(turn: Number, north: Number, east: Number) return Number require none ensure none is
    return sin(turn) + atan2(north, east) + exp(0.0)
end swing


function main() require none ensure none is
    run: Metres = 2_400.0 * Metre
    taxi: Metres = 600.0 * Metre
    Io.print_line(f"{diagonal(run, taxi) / Metre} {nearest(run, taxi, run) / Metre} {swing(1.5, 3.0, 4.0)}")
end main
`

func TestUnitGuardMathSameIR(t *testing.T) {
	stripped := stripUnits(mathGuardProgram)
	if regexp.MustCompile(`\b(?:Metre|Second|Radian)\b`).MatchString(stripped) {
		t.Fatalf("stripping left a unit name:\n%s", stripped)
	}
	mathPkg, mathCR, mathSyms := buildExternFixture(t, "Math", mathGuardStub)
	loader := &stdlibLoaderStub{syms: mathSyms}
	compile := func(src string) string {
		return compileUserWithExterns(t, src, mergedLoader{ioTestLoader(t), loader}, []ExternPkg{{Pkg: mathPkg, CR: mathCR}})
	}
	with, without := irFunctions(compile(mathGuardProgram)), irFunctions(compile(stripped))
	if len(with) == 0 {
		t.Fatalf("no function in the IR")
	}
	for _, f := range []string{"diagonal", "nearest", "swing"} {
		found := false
		for n, body := range with {
			if strings.Contains(n, f) {
				found = true
				if w := without[n]; w != body {
					t.Errorf("function %s differs:\n%s", n, lineDiff(body, w))
				}
			}
		}
		if !found {
			t.Errorf("function %s is missing from the IR", f)
		}
	}
	if len(with) != len(without) {
		t.Errorf("the programs lower to %d and %d functions", len(with), len(without))
	}
}

// mergedLoader serves Io and then Math: the first loader that knows the
// package.
type mergedLoader struct {
	io, math check.PackageLoader
}

func (l mergedLoader) LoadPackage(path []string) (map[string][]*check.Symbol, error) {
	if len(path) == 1 && path[0] == "Math" {
		return l.math.LoadPackage(path)
	}
	return l.io.LoadPackage(path)
}

// A function that changes the unit (the root of an area, the sine of an
// angle in radians) types its result as the approximate intermediate, which
// binds to any digits slot and is range-checked there (R-17-MATH-16, design
// §16.2): the program has no unit-free twin to compare with, since the
// stripped program types the call by its argument. It must lower, to the call
// of the Math function on the numbers, as the program with units is written.
func TestUnitGuardMathLowers(t *testing.T) {
	const program = `use Io
use Math

unit Metre  as "m"
unit Radian as "rad"

type Metres       is digits 15 0.0..100_000.0 unit Metre
type SquareMetres is digits 15 0.0..1.0e10 unit Metre ** 2
type Radians      is digits 15 -10.0..10.0 unit Radian
type Number       is digits 15 -1.0e9..1.0e9

function side_of(area: SquareMetres) return Metres require none ensure none is
    return sqrt(area)
end side_of

function height_of(turn: Radians) return Number require none ensure none is
    return sin(turn)
end height_of

function main() require none ensure none is
    area: SquareMetres = 144.0 * Metre ** 2
    turn: Radians = 1.5 * Radian
    Io.print_line(f"{side_of(area) / Metre} {height_of(turn)}")
end main
`
	mathPkg, mathCR, mathSyms := buildExternFixture(t, "Math", mathGuardStub)
	ir := irFunctions(compileUserWithExterns(t, program,
		mergedLoader{ioTestLoader(t), &stdlibLoaderStub{syms: mathSyms}}, []ExternPkg{{Pkg: mathPkg, CR: mathCR}}))
	for fn, callee := range map[string]string{"side_of": "@brava_Math_sqrt(ptr", "height_of": "@brava_Math_sin(ptr"} {
		found := false
		for n, body := range ir {
			if strings.Contains(n, fn) {
				found = true
				if !strings.Contains(body, callee) {
					t.Errorf("function %s does not call %s:\n%s", n, callee, body)
				}
			}
		}
		if !found {
			t.Errorf("function %s is missing from the IR", fn)
		}
	}
}
