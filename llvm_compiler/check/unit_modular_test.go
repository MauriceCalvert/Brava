package check

import (
	"math"
	"strings"
	"testing"

	"bravac/diag"
	"bravac/parse"
)

// Modular scales (docs/spec/design/modular_scales_design.md, #2635 item 2;
// R-02-MOD-1 to R-02-MOD-8, R-02-CYCLIC-1). The fixtures under
// verification/tests/core/02_types/R-02-MOD-* check the codes and their
// positions; the texts and the residue ranges are pinned here.

// Modular scale declarations (R-02-MOD-1).

func TestModularScaleDeclAccepted(t *testing.T) {
	src := unitPrelude + `scale Compass   as "°"  unit Degree modulo 360 * Degree
scale Longitude as "°E" unit Degree modulo 360 * Degree centred
scale Astern            unit Degree modulo 360 * Degree from Compass + 180 * Degree
scale Winding           unit Degree modulo 2 * pi * Radian from Compass - 90 * Degree
scale Slot              unit 1      modulo 1024
scale Turning           unit Radian modulo 2 * pi * Radian
function main() require none ensure none is
end main
`
	if errs := unitDiags(t, src); len(errs) != 0 {
		t.Fatalf("errors: %v", errs)
	}
}

func TestModularScalePeriod(t *testing.T) {
	wantUnitDiag(t, unitPrelude+"scale Bad unit Degree modulo 0 * Degree\n", "E_UNIT_DECL", "not positive")
	wantUnitDiag(t, unitPrelude+"scale Bad unit Degree modulo 1 * Second\n", "E_UNIT_DECL", "not commensurable")
	wantUnitDiag(t, unitPrelude+"scale Bad unit Degree modulo 360\n", "E_UNIT_DECL", "commensurable")
}

func TestModularScaleFrom(t *testing.T) {
	// A circle is not related to a line, nor a line to a circle.
	wantUnitDiag(t, unitPrelude+`scale Compass unit Degree modulo 360 * Degree
scale Ground unit Degree from Compass + 0 * Degree
`, "E_UNIT_DECL", "a circle is not related to a line")
	wantUnitDiag(t, unitPrelude+`scale Line unit Degree
scale Ring unit Degree modulo 360 * Degree from Line + 0 * Degree
`, "E_UNIT_DECL", "a circle is not related to a line")
	// Related circles have one period, written in whatever units.
	wantUnitDiag(t, unitPrelude+`scale Compass unit Degree modulo 360 * Degree
scale Semi unit Degree modulo 180 * Degree from Compass + 0 * Degree
`, "E_UNIT_DECL", "different periods")
}

// modPrelude declares the circles, the types on them and a line.
const modPrelude = `use Io

unit Radian as "rad"
unit Degree as "°" is pi / 180 * Radian
unit Hour   as "h"

scale Compass   as "°"  unit Degree modulo 360 * Degree
scale Longitude as "°E" unit Degree modulo 360 * Degree centred
scale Astern            unit Degree modulo 360 * Degree from Compass + 180 * Degree
scale ClockHour as "h"  unit Hour   modulo 24 * Hour
scale Slot              unit 1      modulo 1024
scale Mid               unit 1      modulo 7 centred
scale Ground            unit Degree

type Heading   is delta 0.001 scale Compass
type Lon       is digits 15 scale Longitude
type Back      is delta 0.001 scale Astern
type Short     is digits 6 scale Compass
type HourOfDay is 0..23 scale ClockHour
type Morning   is HourOfDay 6..11
type SlotIndex is 0..1023 scale Slot
type Middle    is -3..3 scale Mid
type Turn      is delta 0.001 -180.0..180.0 unit Degree
type Delay     is 0..23 unit Hour
type Steps     is 0..6
type Level     is delta 0.1 0.0..100.0 scale Ground
type Day       is Cyclic (Monday, Tuesday, Wednesday, Thursday, Friday, Saturday, Sunday)
type Weekday   is Monday..Friday
`

// modProbe is a function body over modPrelude's values.
func modProbe(body string) string {
	return modPrelude + `
function probe(a: Heading, h: Heading, lon: Lon, hour: HourOfDay, head: SlotIndex, d: Turn, wait: Delay, g: Level, day: Day, other: Day) require none ensure none is
    ` + body + `
end probe
`
}

// modCheck checks src and returns its errors and the result.
func modCheck(t *testing.T, src string) ([]diag.Diagnostic, *CheckResult, *Scope) {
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
	return errs, cr, pkg
}

// wantMod asserts that body reports code, its message holding every text,
// and no error of another code.
func wantMod(t *testing.T, body, code string, texts ...string) {
	t.Helper()
	wantModSrc(t, modProbe(body), code, texts...)
}

func wantModSrc(t *testing.T, src, code string, texts ...string) {
	t.Helper()
	errs, _, _ := modCheck(t, src)
	found := false
	for _, d := range errs {
		if d.Code != code {
			t.Errorf("unexpected %s: %s", d.Code, d.Message)
			continue
		}
		ok := true
		for _, s := range texts {
			ok = ok && strings.Contains(d.Message, s)
		}
		found = found || ok
	}
	if !found {
		t.Fatalf("want %s containing %q, got %v", code, texts, errs)
	}
}

// R-02-MOD-2: the residue range and the grid of a type on a circle.

func TestModTypeResidues(t *testing.T) {
	errs, _, pkg := modCheck(t, modPrelude+"function main() require none ensure none is\nend main\n")
	if len(errs) != 0 {
		t.Fatalf("errors: %v", errs)
	}
	ty := func(name string) *TypeInfo {
		t.Helper()
		sym := pkg.Lookup(name)
		if sym == nil || sym.Type == nil {
			t.Fatalf("no type %s", name)
		}
		return sym.Type
	}
	if h := ty("Heading"); !h.HasRealBounds || h.ExactLow.Sign() != 0 || h.ExactHigh.FloatString(3) != "359.999" || h.Scale == nil || !h.Scale.Modular() {
		t.Errorf("Heading: %+v", h)
	}
	if l := ty("Lon"); l.RealHigh != 180 || l.RealLow != math.Nextafter(-180, 0) {
		t.Errorf("Lon: %v..%v", l.RealLow, l.RealHigh)
	}
	if s := ty("Short"); s.RealLow != 0 || s.RealHigh != float64(math.Nextafter32(360, 0)) {
		t.Errorf("Short: %v..%v", s.RealLow, s.RealHigh)
	}
	if m := ty("Middle"); m.Low != -3 || m.High != 3 {
		t.Errorf("Middle: %d..%d", m.Low, m.High)
	}
	if m := ty("Morning"); m.Low != 6 || m.High != 11 || m.Scale == nil {
		t.Errorf("Morning (an arc of ClockHour): %+v", m)
	}
}

func TestModTypeRangeAndGrid(t *testing.T) {
	wantModSrc(t, modPrelude+"type Wrong is 0..24 scale ClockHour\n", "E_MODULO_RANGE",
		"holds one period of residues", "0..23", "0..24")
	wantModSrc(t, modPrelude+"type Wrong is 1..24 scale ClockHour\n", "E_MODULO_RANGE", "0..23")
	wantModSrc(t, modPrelude+"type Wrong is -3..4 scale Mid\n", "E_MODULO_RANGE", "-3..3")
	wantModSrc(t, modPrelude+"type Wrong is delta 0.001 0.0..360.0 scale Compass\n", "E_MODULO_RANGE", "writes no range")
	wantModSrc(t, modPrelude+"type Wrong is digits 15 0.0..360.0 scale Compass\n", "E_MODULO_RANGE", "writes no range")
	wantModSrc(t, modPrelude+"scale Turning unit Radian modulo 2 * pi * Radian\ntype Phase is delta 0.001 scale Turning\n",
		"E_MODULO_GRID", "not a whole number of steps of delta 10**-3")
	wantModSrc(t, modPrelude+"scale Third unit 1 modulo 7 / 2\ntype Odd is 0..3 scale Third\n", "E_MODULO_GRID", "whole number of steps")
	// a straight type still declares its range
	wantModSrc(t, modPrelude+"type Bare is delta 0.1 scale Ground\n", "E_RANGE", "declares its range")
	wantModSrc(t, modPrelude+"type Bare is digits 15 scale Ground\n", "E_FLOAT_NO_RANGE", "range clause")
}

// R-02-MOD-3 to R-02-MOD-6: the operations, and what they leave for the
// later items of #2635.

func TestModOperationsAccepted(t *testing.T) {
	src := modProbe(`mutable ring: Heading = a
    sum: Heading = a + 30.0 * Degree
    back: Heading = 30.0 * Degree + a
    less: Heading = a - 30.0 * Degree
    wrapped: Heading = 725.0 * Compass
    reading: Heading = (a / Compass) * Compass
    next: SlotIndex = head + 1
    ring += 30.0 * Degree
    ring -= 10.0 * Degree
    turn: Turn = nearest(a, to = 10.0 * Compass)
    forward: Turn = ahead(a, to = h)
    late: Delay = ahead(19 * ClockHour, to = 7 * ClockHour)
    inside: Boolean = within(h, 350.0 * Compass, to = 10.0 * Compass)
    here: Boolean = a == h and head <> head
    steps: Steps = ahead(day, to = other)
    near: Steps = nearest(day, to = other)
    between: Boolean = within(day, other, to = day)
    east: Back = (a to Astern)
    Io.print_line(f"{turn} {forward} {late} {inside} {here} {steps} {near} {between}")
`)
	errs, cr, _ := modCheck(t, src)
	for _, d := range errs {
		t.Errorf("unexpected %s: %s", d.Code, d.Message)
	}
	kinds := map[ModularOpKind]int{}
	for _, op := range cr.ModularOps {
		kinds[op.Kind]++
	}
	want := map[ModularOpKind]int{ModReduce: 6, ModAdd: 4, ModSub: 2, ModConvert: 1, ModAhead: 3, ModNearest: 2, ModWithin: 2}
	for k, n := range want {
		if kinds[k] < n {
			t.Errorf("%s: %d operations recorded, want at least %d (%v)", k, kinds[k], n, kinds)
		}
	}
}

func TestModNoOperationNoMarker(t *testing.T) {
	// A type declared and compared for equality needs no reduction.
	_, cr, _ := modCheck(t, modProbe("e: Boolean = a == h"))
	if len(cr.ModularOps) != 0 {
		t.Errorf("recorded %d operations for a program with none", len(cr.ModularOps))
	}
}

func TestModDifference(t *testing.T) {
	wantMod(t, "d2: Turn = a - h", "E_MODULAR_DIFFERENCE",
		"`-` of two points of °, a circle, has no single answer",
		"`ahead(q, to = p)` is how far to walk forward from q to reach p, in [0, 360 Degree)",
		"`nearest(q, to = p)` is the short way round from q to p, signed, in (-180 Degree, 180 Degree]")
	wantMod(t, "mutable ring: Heading = a\n    ring -= h", "E_MODULAR_DIFFERENCE", "`-` of two points")
	// a sum of two points stays what it is on any scale
	wantMod(t, "total: Heading = a + h", "E_POINT_ARITHMETIC", "two points cannot be added")
}

func TestModDirection(t *testing.T) {
	wantMod(t, "out: Turn = nearest(a, 10.0 * Compass)", "E_MODULAR_DIRECTION",
		"the last point of `nearest` is the named argument `to`: write `nearest(p, to = q)`")
	wantMod(t, "out: Turn = ahead(a, h)", "E_MODULAR_DIRECTION", "`ahead(p, to = q)`")
	wantMod(t, "out: Boolean = within(a, h, h)", "E_MODULAR_DIRECTION", "`within(p, a, to = b)`")
	wantMod(t, "out: Turn = ahead(a, from = h)", "E_MODULAR_DIRECTION", "named argument `to`")
	wantMod(t, "out: Turn = nearest(a)", "E_TYPE", "takes 2 points")
}

func TestModOperandsJudged(t *testing.T) {
	wantMod(t, "out: Turn = nearest(a, to = head)", "E_SCALE_MISMATCH", "needs points of one circle")
	wantMod(t, "out: Turn = nearest(g, to = g)", "E_CONTRACT_MISSING", "a straight scale", "needs points of a circle")
	wantMod(t, "out: Turn = nearest(a, to = 0)", "E_POINT_MISMATCH", "not a point of a circle")
	wantMod(t, "out: Steps = nearest(day, to = a)", "E_TYPE", "different kinds")
}

func TestModOrder(t *testing.T) {
	wantMod(t, "flag: Boolean = a < h", "E_MODULAR_ORDER",
		"`<` needs an order, and the points of °, a circle, have none",
		"`nearest(p, to = q) > 0`", "`within(p, a, to = b)`")
	wantMod(t, "flag: Boolean = head >= head", "E_MODULAR_ORDER", "`>=`")
	wantMod(t, "flag: Boolean = hour in hour..hour", "E_MODULAR_ORDER", "a range `p..q` of points")
	wantMod(t, "flag: SlotIndex = min(head, head)", "E_MODULAR_ORDER", "`min`")
	wantMod(t, "flag: Boolean = day < other", "E_MODULAR_ORDER", "`<` orders the members of Day, a cyclic enumeration")
	wantMod(t, "flag: Boolean = day >= other", "E_MODULAR_ORDER", "cyclic enumeration")
}

// R-02-MOD-6.

func TestModConvert(t *testing.T) {
	wantMod(t, "crossed: Level = a to Ground", "E_SCALE_MISMATCH",
		"a circle is not related to a line", "`p / Compass`", "`n * Ground`")
	wantMod(t, "crossed: Heading = g to Compass", "E_SCALE_MISMATCH", "a circle is not related to a line")
	wantMod(t, "crossed: Back = (a to Longitude)", "E_SCALE_MISMATCH", "unrelated") // Longitude has no `from`
}

// R-02-MOD-8, R-02-CYCLIC-1: the contracts and the cyclic enumeration.

func TestModContracts(t *testing.T) {
	generic := modPrelude + `
function is_news(last: T: Modular, candidate: T) return Boolean
    require none
    ensure  none
is
    return nearest(last, to = candidate) > 0
end is_news

function steps_to(first: T: Cyclic, second: T) return Boolean
    require none
    ensure  none
is
    return within(first, second, to = first)
end steps_to

function bigger(x: T: Comparable, y: T) return Boolean
    require none
    ensure  none
is
    return x > y
end bigger
`
	call := func(body string) string {
		return generic + "\nfunction probe(a: Heading, h: Heading, hour: HourOfDay, d: Turn, day: Day, other: Day) require none ensure none is\n    " + body + "\nend probe\n"
	}
	if errs, _, _ := modCheck(t, call("news: Boolean = is_news(a, h) and is_news(day, other) and is_news(hour, hour) and steps_to(hour, hour) and steps_to(day, other)")); len(errs) != 0 {
		t.Fatalf("errors: %v", errs)
	}
	wantModSrc(t, call("news: Boolean = is_news(d, d)"), "E_CONTRACT_MISSING", "Modular")
	wantModSrc(t, call("news: Boolean = steps_to(a, h)"), "E_CONTRACT_MISSING", "Cyclic")
	wantModSrc(t, call("news: Boolean = bigger(a, h)"), "E_CONTRACT_MISSING", "Comparable")
	wantModSrc(t, call("news: Boolean = bigger(day, other)"), "E_CONTRACT_MISSING", "Comparable")
	wantModSrc(t, generic+`
function worse(x: T: Modular, y: T) return Boolean
    require none
    ensure  none
is
    return x < y
end worse
`, "E_MODULAR_ORDER", "orders values of T", "Modular")
	wantModSrc(t, generic+`
function lone(x: T) return Boolean
    require none
    ensure  none
is
    return within(x, x, to = x)
end lone
`, "E_CONTRACT_MISSING", "not declared `T: Modular`")
}

func TestCyclicEnumeration(t *testing.T) {
	f, pdiags := parse.Parse([]byte("type Muddled is Comparable Cyclic (Heads, Tails)\n"), "t.brava")
	if f == nil || len(pdiags) != 1 || pdiags[0].Code != "E_CONTRACT_CONFLICT" ||
		!strings.Contains(pdiags[0].Message, "ordered (`Comparable`) or circular (`Cyclic`), not both") {
		t.Errorf("Comparable Cyclic: %v", pdiags)
	}
	_, pdiags = parse.Parse([]byte("type Muddled is Cyclic Comparable (Heads, Tails)\n"), "t.brava")
	if len(pdiags) != 1 || pdiags[0].Code != "E_CONTRACT_CONFLICT" {
		t.Errorf("Cyclic Comparable: %v", pdiags)
	}
	f, pdiags = parse.Parse([]byte("type Day is Cyclic code (Monday, Tuesday)\ntype Side is Cyclic (Left, Right)\n"), "t.brava")
	if len(pdiags) != 0 || len(f.Decls) != 2 {
		t.Fatalf("Cyclic: %v", pdiags)
	}
	for _, d := range f.Decls {
		if et, ok := d.(*parse.TypeDecl).Body.(*parse.EnumType); !ok || !et.Cyclic || et.Comparable {
			t.Errorf("not a cyclic enumeration: %+v", d)
		}
	}
	errs, _, _ := modCheck(t, modProbe("same: Boolean = day == other"))
	if len(errs) != 0 {
		t.Errorf("equality of cyclic members: %v", errs)
	}
}

// Cyclic enumerations, #2635 item 5: the range value is rejected, a subset
// is Modular and not Cyclic, and the types that wrap at their ends are the
// non-subset cyclic enumeration and the integer type on a modular scale.
func TestCyclicEnumRangeValueRejected(t *testing.T) {
	wantMod(t, "for each in Saturday..Tuesday\n        Io.print_line(image(each))\n    end for", "E_MODULAR_ORDER", "cyclic enumeration", "arc(a, to = b)")
	wantMod(t, "inside: Boolean = day in Monday..Friday", "E_MODULAR_ORDER", "range value")
	// a plain enumeration keeps its declaration-order range, a subset
	// declaration is not a range value, and Day'range is the whole list
	errs, _, _ := modCheck(t, modPrelude+`
type Suit is (Clubs, Diamonds, Hearts, Spades)

function probe(day: Day) require none ensure none is
    for each in Clubs..Hearts
        Io.print_line(image(each))
    end for
    for each in Weekday'range
        Io.print_line(image(each))
    end for
end probe
`)
	if len(errs) != 0 {
		t.Errorf("errors: %v", errs)
	}
}

func TestCyclicSubsetIsModularNotCyclic(t *testing.T) {
	generic := modPrelude + `
function steps_to(first: T: Cyclic, second: T) return Boolean
    require none
    ensure  none
is
    return within(first, second, to = first)
end steps_to

function near(first: T: Modular, second: T) return Boolean
    require none
    ensure  none
is
    return within(first, second, to = first)
end near
`
	wantModSrc(t, generic+"\nfunction probe(work: Weekday, other: Weekday) require none ensure none is\n    ok: Boolean = steps_to(work, other)\nend probe\n", "E_CONTRACT_MISSING", "Cyclic")
	errs, _, _ := modCheck(t, generic+"\nfunction probe(work: Weekday, other: Weekday) require none ensure none is\n    ok: Boolean = near(work, other)\nend probe\n")
	if len(errs) != 0 {
		t.Errorf("a subset is Modular: %v", errs)
	}
}

func TestWrapsAtEnds(t *testing.T) {
	errs, _, pkg := modCheck(t, modProbe("same: Boolean = day == other"))
	if len(errs) != 0 {
		t.Fatalf("errors: %v", errs)
	}
	want := map[string]bool{"Day": true, "Weekday": false, "SlotIndex": true, "HourOfDay": true, "Steps": false, "Delay": false, "Heading": false}
	for name, wrap := range want {
		var ti *TypeInfo
		for _, s := range pkg.Symbols[name] {
			if s.Kind == SymType {
				ti = s.Type
			}
		}
		if ti == nil {
			t.Fatalf("no type %s", name)
		}
		if got := WrapsAtEnds(ti); got != wrap {
			t.Errorf("WrapsAtEnds(%s) = %v, want %v", name, got, wrap)
		}
	}
}

// R-02-MOD-1 (finding #2897): the names of a period are checked like every other
// name of a scale declaration; an undefined name or a scale there was accepted and
// left a straight scale.
func TestModuloPeriodNames(t *testing.T) {
	const decls = "unit Degree as \"°\"\nscale Ground unit Degree\n"
	wantModSrc(t, decls+"scale Ring unit Degree modulo 360 * Ground\nfunction main() require none ensure none is\nend main\n",
		"E_UNIT_DECL", "scale")
	wantModSrc(t, decls+"scale Wheel unit Degree modulo 360 * Rotation\nfunction main() require none ensure none is\nend main\n",
		"E_UNRESOLVED_IDENTIFIER", "Rotation", "the period of scale Wheel")
	if errs, _, _ := modCheck(t, decls+"scale Fine unit Degree modulo 360 * Degree\nfunction main() require none ensure none is\nend main\n"); len(errs) != 0 {
		t.Errorf("a period of the scale's own unit: %v", errs)
	}
}
