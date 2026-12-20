package check

import "testing"

// Formatting a quantity (unit_format.go, R-17-FORMAT-6). The run fixtures
// under verification/tests/core/17_library/R-17-FORMAT-6 print through the
// lowerer; the symbol text and its spacing, and the compile-time
// evaluator's text for a static value, are pinned here.

// TestUnitFormatSuffix: a space before the symbol, none before `°`, `′`
// and `″` where they lead it, nothing for the unit one; a scale's symbol
// likewise (R-17-FORMAT-6, design §7.16).
func TestUnitFormatSuffix(t *testing.T) {
	scope := resolveUnits(t, unitCatalogue+`
unit Arcminute as "′" is Degree / 60
unit Arcsecond as "″" is Arcminute / 60
unit Count     is 1
type Speed     is digits 15 0.0..1.0 unit Metre / Second
type Accel     is digits 15 0.0..1.0 unit Metre / Second ** 2
type Torques   is digits 15 0.0..1.0 unit Newton * Metre
type Rate      is digits 15 0.0..1.0 unit 1 / Second
type Turn      is digits 15 0.0..1.0 unit Degree / Second
type Square    is digits 15 0.0..1.0 unit Degree ** 2
type PerDegree is digits 15 0.0..1.0 unit 1 / Degree
type Plain     is digits 15 0.0..1.0 unit 1
type Tally     is 0..10 unit Count
scale Heading  as "°" unit Degree
scale Compass  unit Degree
`)
	u := unitsOf(t, scope)
	for name, want := range map[string]string{
		"Metre": " m", "Degree": "°", "Arcminute": "′", "Arcsecond": "″",
		"Percent": " %", "Newton": " N", "Kelvin": " K",
	} {
		if got := u(name).FormatSuffix(); got != want {
			t.Errorf("unit %s ends %q, want %q", name, got, want)
		}
	}
	for name, want := range map[string]string{
		"Speed": " m/s", "Accel": " m/s²", "Torques": " N·m", "Rate": " 1/s",
		"Turn": "°/s", "Square": "°²", "PerDegree": " 1/°", "Plain": "", "Tally": "",
	} {
		if got := UnitOfType(scope.Lookup(name).Type).FormatSuffix(); got != want {
			t.Errorf("type %s ends %q, want %q", name, got, want)
		}
	}
	for name, want := range map[string]string{"Celsius": " °C", "Fahrenheit": " °F", "Heading": "°", "Compass": " Compass"} {
		s := ScaleOfSymbol(scope.Lookup(name))
		if s == nil {
			t.Fatalf("%s has no meaning", name)
		}
		if got := s.FormatSuffix(); got != want {
			t.Errorf("scale %s ends %q, want %q", name, got, want)
		}
	}
	if got := (*Scale)(nil).FormatSuffix(); got != "" {
		t.Errorf("no scale ends %q", got)
	}
	if got := UnitOne().FormatSuffix(); got != "" {
		t.Errorf("the unit one ends %q", got)
	}
}

// TestUnitFormatStatic: a package constant folded by the compile-time
// evaluator has the symbol the run-time text has (cte_format.go reads the
// rewritten f-string), for a named quantity, a value of a quantity type,
// an intermediate, a conversion, a point and a plain number.
func TestUnitFormatStatic(t *testing.T) {
	cr := assertChecks(t, `
unit Metre      as "m"
unit Millimetre as "mm" is Metre / 1000
unit Second     as "s"
unit Radian     as "rad"
unit Revolution as "rev" is 2 * pi * Radian
unit Degree     as "°" is Revolution / 360
unit Kelvin     as "K"
scale Celsius   as "°C" unit Kelvin
LEG = 120 * Metre
type Speed   is digits 15 0.0..1.0e6 unit Metre / Second
type Metres  is delta 0.1 0.0..1.0e6 unit Metre
type Bearing is 0..359 unit Degree
type Cabin   is delta 0.1 -60.0..60.0 scale Celsius
function speed(x: Speed) return String require none ensure none is
    return f"v={x}!"
end speed
function bearing(b: Bearing) return String require none ensure none is
    return f"{b}"
end bearing
function both(d: Metres, s: Speed) return String require none ensure none is
    return f"{d} {d / Metre} {d + d} {s to Millimetre / Second}"
end both
function cabin(c: Cabin) return String require none ensure none is
    return f"{c}"
end cabin
NAMED: String = f"{LEG}"
SPEED: String = speed(12.5 * Metre / Second)
BEARING: String = bearing(84 * Degree)
BOTH: String = both(2.5 * Metre, 1.0 * Metre / Second)
CABIN: String = cabin(0.0 * Celsius)
function main() require none ensure none is
end main
`)
	for name, want := range map[string]string{
		"NAMED":   "120 m",
		"SPEED":   "v=12.5 m/s!",
		"BEARING": "84°",
		"BOTH":    "2.5 m 2.5 5.0 m 1000.0 mm/s",
		"CABIN":   "0.0 °C",
	} {
		sv, ok := staticConstNamed(cr, name)
		if !ok || sv == nil || !sv.IsText {
			t.Errorf("%s is not static text: %v", name, sv)
			continue
		}
		if sv.Text != want {
			t.Errorf("%s = %q, want %q", name, sv.Text, want)
		}
	}
}
