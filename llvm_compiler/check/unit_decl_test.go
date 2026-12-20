package check

import (
	"strings"
	"testing"

	"bravac/diag"
	"bravac/parse"
)

// Units of measure at declaration level (unit_decl.go, R-02-UNIT-1/2/4,
// R-02-SCALE-1/2): what is decided without the unit algebra, and the
// clean rejection of the forms items 4 and 5 implement.

// unitDiags runs the pipeline on src and returns every error
// diagnostic, parse errors included.
func unitDiags(t *testing.T, src string) []diag.Diagnostic {
	t.Helper()
	f, pdiags := parse.Parse([]byte(src), "t.brava")
	if diag.HasErrors(pdiags) {
		t.Fatalf("parse: %v", pdiags)
	}
	cr := NewCheckResult()
	pkg, rdiags := ResolveWithLoader(parse.ProgramUnitPackage(f, "", ""), BuildUniverse(), cr, newIoLoader(t))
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

// wantUnitDiag asserts that src reports code with a message containing
// text, and no error of another code.
func wantUnitDiag(t *testing.T, src, code, text string) {
	t.Helper()
	errs := unitDiags(t, src)
	found := false
	for _, d := range errs {
		if d.Code == code && strings.Contains(d.Message, text) {
			found = true
		} else if d.Code != code {
			t.Errorf("unexpected %s: %s", d.Code, d.Message)
		}
	}
	if !found {
		t.Fatalf("want %s containing %q, got %v", code, text, errs)
	}
}

const unitPrelude = `unit Metre    as "m"
unit Second   as "s"
unit Kilogram as "kg"
unit Kelvin   as "K"
unit Radian   as "rad"
unit Newton   as "N"   is Kilogram * Metre / Second ** 2
unit Foot     as "ft"  is 0.3048 * Metre
unit Degree   as "°"   is pi / 180 * Radian
unit Noise             is Metre / Second ** (1/2)
HALF = 0.5
unit Half              is HALF * Metre
scale Celsius   as "°C" unit Kelvin
scale Offset    unit Kelvin from Celsius + 273 * Kelvin
`

func TestUnitDeclAccepted(t *testing.T) {
	assertChecks(t, unitPrelude+`
type Altitude is delta 0.1 -500.0..20_000.0 unit Metre
type Speed    is digits 15 0.0..400.0 unit Metre / Second
type Count    is 0..1_000 unit 1
type Cabin    is delta 0.1 -60.0..60.0 scale Celsius

function mean(a: T: Approximate unit Radian, b: T) return T
    require none
    ensure  none
is
    return b
end mean

function main() is
    height: Altitude = 120.5 * Metre
    pace: Speed = 3.0 * Metre / Second
    if height > 100.0 * Metre and pace > 1.0 * Metre / Second
        height = 0.0
    end if
end main
`)
}

func TestUnitDeclSelfReference(t *testing.T) {
	wantUnitDiag(t, unitPrelude+"unit Bad is 2 * Bad\n", "E_UNIT_DECL", "in terms of itself")
	errs := unitDiags(t, unitPrelude+"unit Ping is 2 * Pong\nunit Pong is Ping / 2\n")
	n := 0
	for _, d := range errs {
		if d.Code == "E_UNIT_DECL" && strings.Contains(d.Message, "through") {
			n++
		}
	}
	if n != 2 {
		t.Fatalf("want both units of the cycle reported, got %v", errs)
	}
	wantUnitDiag(t, unitPrelude+"scale Loop unit Kelvin from Loop + 1 * Kelvin\n", "E_UNIT_DECL", "in terms of itself")
}

func TestUnitDeclNotStatic(t *testing.T) {
	wantUnitDiag(t, unitPrelude+"type Small is 0..10\nLIMIT: Small = 3\nunit Bad is LIMIT * Metre\n", "E_UNIT_DECL", "not static")
	wantUnitDiag(t, unitPrelude+"unit Bad is Celsius * 2\n", "E_UNIT_DECL", "scale")
	wantUnitDiag(t, unitPrelude+"unit Bad is Nowhere * 2\n", "E_UNRESOLVED_IDENTIFIER", "Nowhere")
}

func TestUnitDeclNotPositive(t *testing.T) {
	wantUnitDiag(t, unitPrelude+"unit Bad is -2 * Metre\n", "E_UNIT_DECL", "negative")
	wantUnitDiag(t, unitPrelude+"unit Bad is 0 * Metre\n", "E_UNIT_DECL", "zero")
	wantUnitDiag(t, unitPrelude+"DOWN = -1.5\nunit Bad is DOWN * Metre\n", "E_UNIT_DECL", "negative")
	// Two negative factors make a positive one.
	assertChecks(t, unitPrelude+"DOWN = -1.5\nunit Good is DOWN * DOWN * Metre\nfunction main() is\nend main\n")
}

func TestUnitMeasureRejected(t *testing.T) {
	base := unitPrelude + "type Altitude is delta 0.1 -500.0..20_000.0 unit Metre\n"
	wantUnitDiag(t, base+"type Cruise is Altitude 8_000.0..13_000.0 unit Metre\n", "E_UNIT_DECL", "subtype")
	wantUnitDiag(t, unitPrelude+"type Colour is (Red, Green) unit Metre\n", "E_UNIT_DECL", "not numeric")
	wantUnitDiag(t, unitPrelude+"type Bad is 0..10 unit Celsius\n", "E_UNIT_DECL", "scale")
	wantUnitDiag(t, unitPrelude+"type Bad is 0..10 scale Metre\n", "E_UNIT_DECL", "not a scale")
}

func TestUnitNotAValue(t *testing.T) {
	// a scale stands in an expression only as `n * S`, `p / S` and after
	// `to` (R-02-SCALE-2)
	wantUnitDiag(t, unitPrelude+`type Cabin is delta 0.1 -60.0..60.0 scale Celsius
function main() is
    cabin: Cabin = Celsius * 21.5
end main
`, "E_TYPE", "Celsius is a scale")
	wantUnitDiag(t, unitPrelude+`function main() is
    height: Metre = 2.0
end main
`, "E_TYPE", "not a type")
}
