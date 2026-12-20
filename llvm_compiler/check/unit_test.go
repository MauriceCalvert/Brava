package check

import (
	"math/big"
	"os"
	"path/filepath"
	"strings"
	"testing"

	"bravac/diag"
	"bravac/parse"
)

// The unit algebra (unit.go) and the evaluation of unit and scale
// declarations (unit_decl.go), si_units_plan item 3. The reference is
// docs/spec/design/si_units_model.py: TestUnitCatalogue ports its
// catalogue section, check for check, with every unit declared in Brava
// and evaluated by the checker.

func rat(s string) *big.Rat {
	r, ok := new(big.Rat).SetString(s)
	if !ok {
		panic("bad rational " + s)
	}
	return r
}

func TestUnitMagnitude(t *testing.T) {
	two := MagOfRat(rat("2"))
	if !two.Pow(rat("1/2")).Pow(rat("2")).Equal(two) {
		t.Errorf("(√2)² is not 2")
	}
	if two.Pow(rat("1/2")).Rational() {
		t.Errorf("√2 is rational")
	}
	if !MagOfRat(rat("4")).Pow(rat("1/2")).Equal(two) || !MagOfRat(rat("4")).Pow(rat("1/2")).Rational() {
		t.Errorf("√4 is not the rational 2")
	}
	// 6 against 2·3, and a prime past the trial divisors in both forms
	big1 := rat("1000000007")
	a := MagOfRat(new(big.Rat).Mul(big1, rat("6")))
	b := MagOfRat(big1).Mul(MagOfRat(rat("2"))).Mul(MagOfRat(rat("3")))
	if !a.Equal(b) {
		t.Errorf("6·p is not 2·3·p")
	}
	// cofactors refined by gcd: (p·q)^(1/2) · (p/q)^(1/2) = p
	p, q := rat("1000000007"), rat("998244353")
	pq := MagOfRat(new(big.Rat).Mul(p, q)).Pow(rat("1/2")).Mul(MagOfRat(new(big.Rat).Quo(p, q)).Pow(rat("1/2")))
	if got, ok := pq.Rat(); !ok || got.Cmp(p) != 0 {
		t.Errorf("√(pq)·√(p/q) = %v, want %v", pq, p)
	}
	// a perfect power of a large cofactor: (p²)^(1/2) = p, rational
	if got, ok := MagOfRat(new(big.Rat).Mul(p, p)).Pow(rat("1/2")).Rat(); !ok || got.Cmp(p) != 0 {
		t.Errorf("√(p²) = %v", got)
	}
	pi := MagPi()
	if pi.Rational() || !pi.Div(pi).IsOne() || !pi.Div(MagOfRat(rat("180"))).Mul(MagOfRat(rat("180"))).Equal(pi) {
		t.Errorf("π does not cancel")
	}
	if got := MagOfRat(rat("1397/8400000")).String(); got != "1397/8400000" {
		t.Errorf("String = %q", got)
	}
	if got := MagOfRat(rat("44482216152605/10000000000000")).String(); got != "4.4482216152605" {
		t.Errorf("String = %q", got)
	}
}

// unitCatalogue is the model's catalogue in Brava: every unit from its
// definition, never a factor copied from a table. The named quantities
// (R-02-NAMEDNUM-6) are rejected by the resolver until a unit name is a
// value (si_units_plan item 4); the evaluator reads them already.
const unitCatalogue = `
unit Second   as "s"
unit Metre    as "m"
unit Kilogram as "kg"
unit Ampere   as "A"
unit Kelvin   as "K"
unit Mole     as "mol"
unit Candela  as "cd"
unit Radian   as "rad"

unit Steradian as "sr" is Radian ** 2
unit Hertz     as "Hz" is 1 / Second
unit Newton    as "N"  is Kilogram * Metre / Second ** 2
unit Pascal    as "Pa" is Newton / Metre ** 2
unit Joule     as "J"  is Newton * Metre
unit Watt      as "W"  is Joule / Second
unit Coulomb   as "C"  is Ampere * Second
unit Volt      as "V"  is Watt / Ampere
unit Farad     as "F"  is Coulomb / Volt
unit Ohm       as "Ω"  is Volt / Ampere
unit Siemens   as "S"  is Ampere / Volt
unit Weber     as "Wb" is Volt * Second
unit Tesla     as "T"  is Weber / Metre ** 2
unit Henry     as "H"  is Weber / Ampere
unit Lumen     as "lm" is Candela * Steradian
unit Lux       as "lx" is Lumen / Metre ** 2
unit Becquerel as "Bq" is 1 / Second
unit Gray      as "Gy" is Joule / Kilogram
unit Sievert   as "Sv"
unit Katal     as "kat" is Mole / Second
scale Celsius  as "°C" unit Kelvin

KILO = 1000
MILLI = 1.0e-3
unit Gram        as "g"  is Kilogram / 1000
unit Kilometre   as "km" is KILO * Metre
unit Millimetre  as "mm" is MILLI * Metre
unit Minute      as "min" is 60 * Second
unit Hour        as "h"  is 60 * Minute
unit Day         as "d"  is 24 * Hour
unit Revolution  as "rev" is 2 * pi * Radian
unit Degree      as "°"  is Revolution / 360
unit Litre       as "L"  is Metre ** 3 / 1000
unit Millilitre  as "mL" is Litre / 1000
unit NauticalMile as "M" is 1852 * Metre
unit Knot        as "kn" is NauticalMile / Hour
unit Percent     as "%"  is 1 / 100

ELEMENTARY_CHARGE = 1.602_176_634e-19 * Coulomb
BOLTZMANN         = 1.380_649e-23 * Joule / Kelvin
AVOGADRO          = 6.022_140_76e23 / Mole
STANDARD_GRAVITY  = 9.806_65 * Metre / Second ** 2
MOLAR_GAS_CONSTANT = AVOGADRO * BOLTZMANN
unit Electronvolt as "eV"  is ELEMENTARY_CHARGE * Volt
unit Atmosphere   as "atm" is 101_325 * Pascal
unit MolarGas              is MOLAR_GAS_CONSTANT

unit Inch     as "in" is 0.0254 * Metre
unit Foot     as "ft" is 12 * Inch
unit Yard     as "yd" is 3 * Foot
unit Mile     as "mi" is 5280 * Foot
unit Acre     as "ac" is 43_560 * Foot ** 2
unit Pound    as "lb" is 0.453_592_37 * Kilogram
unit Ounce    as "oz" is Pound / 16
unit Grain    as "gr" is Pound / 7000
unit ShortTon as "tn" is 2000 * Pound
unit LongTon  as "LT" is 2240 * Pound
unit PoundForce    as "lbf" is Pound * STANDARD_GRAVITY
unit KilogramForce as "kgf" is Kilogram * STANDARD_GRAVITY
unit Poundal  as "pdl" is Pound * Foot / Second ** 2
unit Slug     as "slug" is PoundForce * Second ** 2 / Foot
unit Psi      as "psi" is PoundForce / Inch ** 2
unit Torr     as "Torr" is Atmosphere / 760
unit Horsepower       as "hp" is 550 * Foot * PoundForce / Second
unit MetricHorsepower as "PS" is 75 * KilogramForce * Metre / Second
unit CalorieTh as "cal" is 4.184 * Joule
unit BtuIt     as "Btu" is 2326 * Joule / Kilogram * Pound
unit UsGallon     as "gal" is 231 * Inch ** 3
unit UsFluidOunce as "fl oz" is UsGallon / 128
unit ImperialGallon     as "imp gal" is 4.546_09 * Litre
unit ImperialFluidOunce as "imp fl oz" is ImperialGallon / 160
unit Rankine as "°R" is 5 / 9 * Kelvin
scale Fahrenheit as "°F" unit Rankine from Celsius - 32 * Rankine

unit Furlong   as "fur" is 660 * Foot
unit Fortnight as "fn"  is 14 * Day
`

// resolveUnits resolves src as a program unit and returns its scope; the
// only error it accepts is the resolver's "not implemented yet" for a
// unit name used as a value (a named quantity, item 4).
func resolveUnits(t *testing.T, src string) *Scope {
	t.Helper()
	return resolveUnitsWith(t, src, nil)
}

func resolveUnitsWith(t *testing.T, src string, loader PackageLoader) *Scope {
	t.Helper()
	f, pdiags := parse.Parse([]byte(src), "t.brava")
	if diag.HasErrors(pdiags) {
		t.Fatalf("parse: %v", pdiags)
	}
	cr := NewCheckResult()
	scope, rdiags := ResolveWithLoader(parse.ProgramUnitPackage(f, "", ""), BuildUniverse(), cr, loader)
	for _, d := range rdiags {
		if d.Severity == diag.Error && !(d.Code == "E_TYPE" && strings.Contains(d.Message, "not implemented yet")) {
			t.Errorf("%s: %s", d.Code, d.Message)
		}
	}
	return scope
}

// unitsOf looks units up by name in scope.
func unitsOf(t *testing.T, scope *Scope) func(string) *Unit {
	return func(name string) *Unit {
		t.Helper()
		u := UnitOfSymbol(scope.Lookup(name))
		if u == nil {
			t.Fatalf("%s has no meaning", name)
		}
		return u
	}
}

func factorOf(t *testing.T, a, b *Unit) *big.Rat {
	t.Helper()
	m, ok := UnitRatio(a, b)
	if !ok {
		t.Fatalf("%s and %s are not commensurable", a.Text(), b.Text())
	}
	r, ok := m.Rat()
	if !ok {
		t.Fatalf("1 %s = %s %s is irrational", a.Text(), m, b.Text())
	}
	return r
}

// TestUnitCatalogue: the model's 37 catalogue checks (si_units_model.py,
// catalogue()): the factors derived from the definitions against the
// published values, the reductions to base units, and the units that
// must stay apart.
func TestUnitCatalogue(t *testing.T) {
	scope := resolveUnits(t, unitCatalogue)
	u := unitsOf(t, scope)
	n := 0
	check := func(ok bool, title string) {
		t.Helper()
		n++
		if !ok {
			t.Errorf("WRONG %s", title)
		}
	}
	per := func(a, b string) *Unit { return u(a).Div(u(b)) }
	sq := func(a string) *Unit { return u(a).Pow(rat("2")) }
	cube := func(a string) *Unit { return u(a).Pow(rat("3")) }
	expect := []struct {
		a, b *Unit
		want string
	}{
		{u("Knot"), per("Metre", "Second"), "463/900"},
		{u("PoundForce"), u("Newton"), "4.4482216152605"},
		{u("Poundal"), u("Newton"), "0.138254954376"},
		{u("Psi"), u("Pascal"), "8896443230521/1290320000"},
		{u("Slug"), u("Kilogram"), "8896443230521/609600000000"},
		{u("Torr"), u("Pascal"), "101325/760"},
		{u("Horsepower"), u("Watt"), "745.69987158227022"},
		{u("MetricHorsepower"), u("Watt"), "735.49875"},
		{u("BtuIt"), u("Joule"), "1055.05585262"},
		{u("UsGallon"), u("Litre"), "3.785411784"},
		{u("UsFluidOunce"), u("Millilitre"), "29.5735295625"},
		{u("ImperialFluidOunce"), u("Millilitre"), "28.4130625"},
		{u("Acre"), sq("Metre"), "4046.8564224"},
		{u("Ounce"), u("Gram"), "28.349523125"},
		{u("Grain"), u("Gram"), "0.06479891"},
		{u("ShortTon"), u("Kilogram"), "907.18474"},
		{u("LongTon"), u("Kilogram"), "1016.0469088"},
		{u("Mile"), u("Metre"), "1609.344"},
		{u("Yard"), u("Metre"), "0.9144"},
		{u("Electronvolt"), u("Joule"), "1.602176634e-19"},
		{u("Litre"), cube("Metre"), "1/1000"},
		{u("Degree"), u("Revolution"), "1/360"},
	}
	for _, e := range expect {
		got := factorOf(t, e.a, e.b)
		check(got.Cmp(rat(e.want)) == 0, "1 "+e.a.Text()+" = "+ExactNumberText(got)+" "+e.b.Text()+", want "+e.want)
	}
	m, _ := UnitRatio(u("Degree"), u("Radian"))
	check(!m.Rational() && m.HasPi(), "1 ° = π/180 rad: an irrational factor, kept symbolic")
	psi := factorOf(t, u("Psi"), u("Pascal"))
	check(!psi.IsInt() && strings.Count(ExactNumberText(psi), "/") == 1, "psi to Pa is a non-terminating rational")
	gas := factorOf(t, u("MolarGas"), u("Joule").Div(u("Mole").Mul(u("Kelvin"))))
	check(gas.Cmp(rat("8.31446261815324")) == 0, "R = N_A·k = 8.31446261815324 J/(mol·K), exact")
	baseForms := []struct {
		name string
		form *Unit
	}{
		{"Volt", u("Kilogram").Mul(sq("Metre")).Div(cube("Second").Mul(u("Ampere")))},
		{"Farad", u("Second").Pow(rat("4")).Mul(u("Ampere").Pow(rat("2"))).Div(u("Kilogram").Mul(sq("Metre")))},
		{"Tesla", u("Kilogram").Div(sq("Second").Mul(u("Ampere")))},
		{"Lux", u("Candela").Mul(sq("Radian")).Div(sq("Metre"))},
		{"Gray", sq("Metre").Div(sq("Second"))},
	}
	for _, bf := range baseForms {
		check(u(bf.name).Same(bf.form), u(bf.name).Text()+" reduces to "+bf.form.Text())
	}
	check(u("Joule").Same(u("Newton").Mul(u("Metre"))) && u("Joule").Same(u("Watt").Mul(u("Second"))), "J = N·m = W·s")
	check(factorOf(t, u("Millilitre"), cube("Millimetre")).Cmp(rat("1000")) == 0, "1 mL = 1000 mm³")
	check(factorOf(t, per("Furlong", "Fortnight"), per("Metre", "Second")).Cmp(rat("1397/8400000")) == 0,
		"1 fur/fn = 1397/8400000 m/s (the traditional test)")
	check(u("Hertz").Same(u("Becquerel")), "Hz = Bq as units (kept apart by type name)")
	check(!u("Gray").Commensurable(u("Sievert")), "Gy and Sv are not commensurable")
	check(!per("Radian", "Second").Commensurable(u("Hertz")), "rad/s and Hz are not commensurable")
	check(!u("Joule").Div(u("Radian")).Same(u("Joule")), "torque in N·m/rad is not an energy")
	if n != 37 {
		t.Errorf("ran %d catalogue checks, the model has 37", n)
	}
	// The same unit, different spellings; the different unit, one dimension.
	if u("Metre").Same(u("Foot")) || !u("Metre").Commensurable(u("Foot")) || u("Metre").Commensurable(u("Second")) {
		t.Errorf("metre, foot and second are related wrongly")
	}
}

// TestUnitFixture3: the declarations of the fixture R-02-UNIT-3/pos.brava
// mean what its comment says: Joule, Newton * Metre and Watt * Second are
// one unit, a degree is 1/360 of a revolution, and the square of a root
// that does not come out is exact.
func TestUnitFixture3(t *testing.T) {
	path := filepath.Join("..", "..", "verification", "tests", "core", "02_types", "R-02-UNIT-3", "pos.brava")
	src, err := os.ReadFile(path)
	if err != nil {
		t.Fatal(err)
	}
	scope := resolveUnitsWith(t, string(src), newIoLoader(t))
	u := unitsOf(t, scope)
	ty := func(name string) *Unit { return UnitOfType(scope.Lookup(name).Type) }
	if !ty("Energy").Same(ty("Work")) || !ty("Work").Same(ty("Spent")) || !u("Joule").Same(u("Watt").Mul(u("Second"))) {
		t.Errorf("J, N·m and W·s are not one unit: %s, %s, %s", ty("Energy").Text(), ty("Work").Text(), ty("Spent").Text())
	}
	if ty("Work").Text() != "N·m" || ty("Spent").Text() != "W·s" || ty("Energy").Text() != "J" {
		t.Errorf("spelled %s, %s, %s", ty("Energy").Text(), ty("Work").Text(), ty("Spent").Text())
	}
	if got := factorOf(t, u("Degree"), u("Revolution")); got.Cmp(rat("1/360")) != 0 {
		t.Errorf("1 ° = %v rev", got)
	}
	if m, _ := UnitRatio(u("Root2"), u("Metre")); m.Rational() {
		t.Errorf("√2 m is a rational number of metres")
	}
	if got := factorOf(t, u("Square"), u("Metre").Pow(rat("2"))); got.Cmp(rat("2")) != 0 {
		t.Errorf("(√2 m)² = %v m²", got)
	}
}

// TestUnitText: the symbol is formed from the spelling (R-17-FORMAT-6,
// design §7.16): a declared unit prints its own symbol, a compound the
// names it was written with.
func TestUnitText(t *testing.T) {
	scope := resolveUnits(t, unitCatalogue+`
unit Torque is Newton * Metre / Radian
type Torques    is digits 15 0.0..1.0 unit Newton * Metre
type Accel      is digits 15 0.0..1.0 unit Metre / Second ** 2
type Noise      is digits 15 0.0..1.0 unit Volt / Hertz ** (1/2)
type Area       is digits 15 0.0..1.0 unit Metre ** 2
type Rate       is digits 15 0.0..1.0 unit 1 / Second
type Plain      is digits 15 0.0..1.0 unit 1
type Spread     is digits 15 0.0..1.0 unit Kilogram * Metre ** 2 / (Second ** 3 * Ampere)
type Cancelled  is digits 15 0.0..1.0 unit Metre * Second / Metre
type Twist      is digits 15 0.0..1.0 unit Newton * Metre / Radian
`)
	u := unitsOf(t, scope)
	for name, want := range map[string]string{
		"Torques": "N·m", "Accel": "m/s²", "Noise": "V/Hz^(1/2)", "Area": "m²",
		"Rate": "1/s", "Plain": "1", "Spread": "kg·m²/(s³·A)", "Cancelled": "s", "Twist": "N·m/rad",
	} {
		ti := scope.Lookup(name).Type
		if got := UnitOfType(ti).Text(); got != want {
			t.Errorf("%s prints %q, want %q", name, got, want)
		}
	}
	for name, want := range map[string]string{"Joule": "J", "Degree": "°", "Ohm": "Ω", "Torque": "Torque", "UsFluidOunce": "fl oz"} {
		if got := u(name).Text(); got != want {
			t.Errorf("%s prints %q, want %q", name, got, want)
		}
	}
	if got := u("Newton").Mul(u("Metre")).Div(u("Second").Pow(rat("2"))).Spell(); got != "Newton * Metre / Second ** 2" {
		t.Errorf("Spell = %q", got)
	}
	if !UnitOfType(scope.Lookup("Plain").Type).IsOne() || !UnitOfType(scope.Lookup("Twist").Type).Same(u("Torque")) {
		t.Errorf("type units are not the meanings declared")
	}
}

// TestUnitOfTypes: a type has the unit of its clause, a subtype its
// base's, a type without the clause the unit one; a type of points its
// scale and the scale's unit (R-02-UNIT-4, R-02-SCALE-2).
func TestUnitOfTypes(t *testing.T) {
	scope := resolveUnits(t, unitCatalogue+`
type Altitude is delta 0.1 -500.0..20_000.0 unit Metre
type Cruise   is Altitude 8_000.0..13_000.0
type Feet     is 0..60_000 unit Foot
type Low      is Feet 0..1_000
type Speed    is digits 15 0.0..400.0 unit Metre / Second
type Tally    is 0..100
type Cabin    is delta 0.1 -60.0..60.0 scale Celsius
type Inside   is Cabin -10.0..40.0
`)
	u := unitsOf(t, scope)
	ty := func(name string) *TypeInfo { return scope.Lookup(name).Type }
	cases := []struct {
		name string
		want *Unit
	}{
		{"Altitude", u("Metre")}, {"Cruise", u("Metre")}, {"Feet", u("Foot")}, {"Low", u("Foot")},
		{"Speed", u("Metre").Div(u("Second"))}, {"Tally", UnitOne()}, {"Cabin", u("Kelvin")}, {"Inside", u("Kelvin")},
	}
	for _, c := range cases {
		if got := UnitOfType(ty(c.name)); !got.Same(c.want) {
			t.Errorf("%s is in %s, want %s", c.name, got.Text(), c.want.Text())
		}
	}
	if ty("Cabin").Scale == nil || ty("Inside").Scale != ty("Cabin").Scale || ty("Altitude").Scale != nil {
		t.Errorf("the scales of the point types are wrong")
	}
	if ty("Altitude").Unit == ty("Feet").Unit || UnitOfType(ty("Altitude")).Same(UnitOfType(ty("Feet"))) {
		t.Errorf("metres and feet are one unit")
	}
}

// TestUnitScales: related scales map by the exact affine map of their
// declarations (R-02-SCALE-4): 21 °C is 69.8 °F, −273.15 °C is −459.67 °F.
func TestUnitScales(t *testing.T) {
	scope := resolveUnits(t, unitCatalogue+`
scale MeanSeaLevel unit Metre
scale GroundLevel  unit Metre
scale Heading      as "hdg" unit Degree
scale Bearing      unit Radian from Heading + 90 * Degree
`)
	sc := func(name string) *Scale {
		s := ScaleOfSymbol(scope.Lookup(name))
		if s == nil {
			t.Fatalf("%s has no meaning", name)
		}
		return s
	}
	c2f, ok := ScaleMap(sc("Celsius"), sc("Fahrenheit"))
	if !ok {
		t.Fatalf("Celsius and Fahrenheit are not related")
	}
	factor, _ := c2f.Factor.Rat()
	offset, ok := c2f.Offset.Rat()
	if !ok || factor.Cmp(rat("9/5")) != 0 || offset.Cmp(rat("32")) != 0 {
		t.Errorf("°C to °F is x·%v + %v, want x·9/5 + 32", factor, offset)
	}
	read := func(m ScaleMapping, x string) *big.Rat {
		f, _ := m.Factor.Rat()
		o, _ := m.Offset.Rat()
		r := new(big.Rat).Mul(rat(x), f)
		return r.Add(r, o)
	}
	if got := read(c2f, "21"); got.Cmp(rat("69.8")) != 0 {
		t.Errorf("21 °C is %v °F", got)
	}
	if got := read(c2f, "-273.15"); got.Cmp(rat("-459.67")) != 0 {
		t.Errorf("-273.15 °C is %v °F", got)
	}
	f2c, _ := ScaleMap(sc("Fahrenheit"), sc("Celsius"))
	if got := read(f2c, "212"); got.Cmp(rat("100")) != 0 {
		t.Errorf("212 °F is %v °C", got)
	}
	if _, ok := ScaleMap(sc("MeanSeaLevel"), sc("GroundLevel")); ok {
		t.Errorf("two datums declared without `from` are related")
	}
	// An irrational ratio between related scales: the map stays exact.
	h2b, ok := ScaleMap(sc("Heading"), sc("Bearing"))
	if !ok || h2b.Factor.Rational() {
		t.Fatalf("degrees to radians: %v", h2b.Factor)
	}
	if _, ok := h2b.Offset.Rat(); ok {
		t.Errorf("an offset of 90° read in radians is rational")
	}
	b2h, _ := ScaleMap(sc("Bearing"), sc("Heading"))
	if o, ok := b2h.Offset.Rat(); !ok || o.Cmp(rat("90")) != 0 {
		t.Errorf("a bearing of zero reads %v on the heading scale, want 90 (its zero lies 90° above)", b2h.Offset)
	}
	if got := sc("Fahrenheit").Text(); got != "°F" {
		t.Errorf("Fahrenheit prints %q", got)
	}
}

// TestUnitDeclEvaluated: what only the exact evaluation finds
// (E_UNIT_DECL, R-02-UNIT-2, R-02-SCALE-1).
func TestUnitDeclEvaluated(t *testing.T) {
	wantUnitDiag(t, unitPrelude+"TINY = 1.0e-3 - 0.001\nunit Bad is TINY * Metre\n", "E_UNIT_DECL", "zero")
	wantUnitDiag(t, unitPrelude+"unit Bad is Metre / 0\n", "E_UNIT_DECL", "divides by zero")
	wantUnitDiag(t, unitPrelude+"DOWN = -4\nunit Bad is DOWN ** (1/2) * Metre\n", "E_UNIT_DECL", "even root of a negative")
	wantUnitDiag(t, unitPrelude+"scale Bad unit Metre from Celsius + 1 * Metre\n", "E_UNIT_DECL", "commensurable unit")
	wantUnitDiag(t, unitPrelude+"scale Bad unit Kelvin from Celsius + 1 * Metre\n", "E_UNIT_DECL", "not commensurable")
	// A named quantity that holds a point (the resolver also rejects the
	// scale used as a value until item 4).
	found := false
	for _, d := range unitDiags(t, unitPrelude+"FREEZING = 0.0 * Celsius\nunit Bad is FREEZING * Metre\n") {
		found = found || d.Code == "E_UNIT_DECL" && strings.Contains(d.Message, "contains a point")
	}
	if !found {
		t.Errorf("a definition through a point is not rejected")
	}
	// Exactness decides the sign: the sum below is positive by 10⁻²⁰.
	assertChecks(t, unitPrelude+"EPS = 1.000_000_000_000_000_000_01 - 1.0\nunit Good is EPS * Metre\nfunction main() is\nend main\n")
}

// TestUnitAcrossPackages: a unit declared in one package is the same unit
// in a package that imports it; two packages' Metre are two units.
func TestUnitAcrossPackages(t *testing.T) {
	geo := `package Geo is
public
    unit Metre  as "m"
    unit Second as "s"
    unit Foot   as "ft" is 0.3048 * Metre
    type Metres is digits 15 0.0..1.0e6 unit Metre
end Geo
`
	other := `package Other is
public
    unit Metre as "m"
end Other
`
	loader := &memLoader{t: t, src: map[string]string{"Geo": geo, "Other": other}}
	scope := resolveProgram(t, `use Geo
use Other
type Pace    is digits 15 0.0..1.0 unit Geo.Metre / Geo.Second
type Lengths is digits 15 0.0..1.0 unit Geo.Metre
type Theirs  is digits 15 0.0..1.0 unit Other.Metre
function main() is
end main
`, loader)
	geoMetre := UnitOfType(loader.scopes["Geo"].Lookup("Metres").Type)
	lengths := UnitOfType(scope.Lookup("Lengths").Type)
	if !lengths.Same(geoMetre) || lengths.Text() != "m" {
		t.Errorf("Geo.Metre imported is %s, not Geo's metre", lengths.Text())
	}
	if UnitOfType(scope.Lookup("Theirs").Type).Commensurable(lengths) {
		t.Errorf("Other.Metre and Geo.Metre are one dimension")
	}
	if got := UnitOfType(scope.Lookup("Pace").Type).Text(); got != "m/s" {
		t.Errorf("Pace prints %q", got)
	}
	if _, ok := lengths.Dims[UnitKey("Geo", "Metre")]; !ok {
		t.Errorf("Geo's metre has identity %v", lengths.Dims)
	}
}

// memLoader serves packages from source text, each resolved and checked
// once.
type memLoader struct {
	t      *testing.T
	src    map[string]string
	syms   map[string]map[string][]*Symbol
	scopes map[string]*Scope
}

func (l *memLoader) LoadPackage(path []string) (map[string][]*Symbol, error) {
	name := joinPath(path)
	if s, ok := l.syms[name]; ok {
		return s, nil
	}
	src, ok := l.src[name]
	if !ok {
		return nil, &LoadError{Code: "E_USE_FAILED", Message: "no package " + name}
	}
	f, pdiags := parse.Parse([]byte(src), name+".brava")
	if diag.HasErrors(pdiags) {
		l.t.Fatalf("parse %s: %v", name, pdiags)
	}
	pkg, err := parse.MergePackage([]*parse.File{f}, "", name)
	if err != nil {
		l.t.Fatalf("merge %s: %v", name, err)
	}
	cr := NewCheckResult()
	scope, rdiags := ResolveWithLoader(pkg, BuildUniverse(), cr, l)
	if diag.HasErrors(rdiags) {
		l.t.Fatalf("resolve %s: %v", name, rdiags)
	}
	if cd := Check(pkg, scope, cr); diag.HasErrors(cd) {
		l.t.Fatalf("check %s: %v", name, cd)
	}
	out := map[string][]*Symbol{}
	var inner *Scope
	for _, d := range pkg.Synthesize().Decls {
		if pd, ok := d.(*parse.PackageDecl); ok {
			inner = cr.Scopes[pd]
		}
	}
	for n, ss := range inner.Symbols {
		for _, s := range ss {
			if s.Visibility == Public {
				out[n] = append(out[n], s)
			}
		}
	}
	if l.syms == nil {
		l.syms, l.scopes = map[string]map[string][]*Symbol{}, map[string]*Scope{}
	}
	l.syms[name], l.scopes[name] = out, inner
	return out, nil
}

func resolveProgram(t *testing.T, src string, loader PackageLoader) *Scope {
	t.Helper()
	f, pdiags := parse.Parse([]byte(src), "t.brava")
	if diag.HasErrors(pdiags) {
		t.Fatalf("parse: %v", pdiags)
	}
	cr := NewCheckResult()
	pkg := parse.ProgramUnitPackage(f, "", "")
	scope, rdiags := ResolveWithLoader(pkg, BuildUniverse(), cr, loader)
	if diag.HasErrors(rdiags) {
		t.Fatalf("resolve: %v", rdiags)
	}
	if cd := Check(pkg, scope, cr); diag.HasErrors(cd) {
		t.Fatalf("check: %v", cd)
	}
	return scope
}
