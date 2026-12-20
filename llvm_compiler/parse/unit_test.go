package parse

import (
	"testing"

	"bravac/diag"
	"bravac/scan"
)

// Units of measure (§2.14): unit and scale declarations, the measure
// clause, the unit clause of a type parameter and `x to U`, with the
// four contextual words (R-01-CONTEXTUAL-1) left usable as names.

func mustParseExpr(t *testing.T, src string) Expr {
	t.Helper()
	e, diags := ParseExpression([]byte(src), "t.brava")
	if diag.HasErrors(diags) {
		t.Fatalf("%s: unexpected diags:\n%s", src, diag.Report(diags, []byte(src)))
	}
	return e
}

func exprWithError(t *testing.T, src, code string) {
	t.Helper()
	_, diags := ParseExpression([]byte(src), "t.brava")
	for _, d := range diags {
		if d.Code == code {
			return
		}
	}
	t.Fatalf("%s: expected %s, got:\n%s", src, code, diag.Report(diags, []byte(src)))
}

func TestUnitDeclBase(t *testing.T) {
	f := mustParse(t, "unit Metre as \"m\"\nunit Pixel\n")
	if len(f.Decls) != 2 {
		t.Fatalf("want 2 decls, got %d", len(f.Decls))
	}
	m, ok := f.Decls[0].(*UnitDecl)
	if !ok || m.Name.Name != "Metre" || m.Symbol == nil || m.Symbol.Text != "\"m\"" || m.Def != nil {
		t.Fatalf("Metre: got %#v", f.Decls[0])
	}
	p, ok := f.Decls[1].(*UnitDecl)
	if !ok || p.Name.Name != "Pixel" || p.Symbol != nil || p.Def != nil {
		t.Fatalf("Pixel: got %#v", f.Decls[1])
	}
}

func TestUnitDeclDefinition(t *testing.T) {
	cases := map[string]string{
		"unit Newton as \"N\" is Kilogram * Metre / Second ** 2": "Kilogram * Metre / Second ** 2",
		"unit Degree as \"°\" is pi / 180 * Radian":              "pi / 180 * Radian",
		"unit Centi is 1 / 100":                                  "1 / 100",
		"unit Foot as \"ft\" is 0.3048 * Metre":                  "0.3048 * Metre",
		"unit Noise is Volt / Hertz ** (1/2)":                    "Volt / Hertz ** (1/2)",
		"unit Odd is Metre ** (-2/4)":                            "Metre ** (-1/2)",
		"unit Inverse is Second ** -1":                           "Second ** -1",
		"unit Force is Pound * STANDARD_GRAVITY":                 "Pound * STANDARD_GRAVITY",
		"unit Mile is (5280 * Foot)":                             "(5280 * Foot)",
		"unit Km is Si.Kilo * Si.Metre":                          "Si.Kilo * Si.Metre",
	}
	for src, want := range cases {
		f := mustParse(t, src+"\n")
		d, ok := f.Decls[0].(*UnitDecl)
		if !ok || d.Def == nil {
			t.Fatalf("%s: got %#v", src, f.Decls[0])
		}
		if got := d.Def.String(); got != want {
			t.Errorf("%s: definition %q, want %q", src, got, want)
		}
	}
	// `*` and `/` associate to the left; `**` binds tighter.
	d := mustParse(t, "unit Newton is Kilogram * Metre / Second ** 2\n").Decls[0].(*UnitDecl)
	if d.Def.Op != UnitDiv || d.Def.Left.Op != UnitMul || d.Def.Right.Op != UnitPow ||
		d.Def.Right.Num != 2 || d.Def.Right.Den != 1 {
		t.Fatalf("Newton: wrong shape %s", d.Def)
	}
	if pi := mustParse(t, "unit Rev is 2 * pi * Radian\n").Decls[0].(*UnitDecl).Def.Left.Right; pi.Op != UnitPi {
		t.Fatalf("pi: got op %d", pi.Op)
	}
}

func TestUnitDeclNegativeKeptForChecker(t *testing.T) {
	d := mustParse(t, "unit Bad is -2 * Metre\n").Decls[0].(*UnitDecl)
	if d.Def.Op != UnitMul || d.Def.Left.Op != UnitNeg {
		t.Fatalf("got %s", d.Def)
	}
}

func TestUnitDeclInPackage(t *testing.T) {
	f := mustParse(t, "package Units is\npublic\n    unit Metre as \"m\"\n    scale Celsius unit Kelvin\nend Units\n")
	pd := f.Decls[0].(*PackageDecl)
	if len(pd.Decls) != 2 {
		t.Fatalf("want 2 members, got %d", len(pd.Decls))
	}
	if _, ok := pd.Decls[0].(*UnitDecl); !ok {
		t.Fatalf("member 1: %T", pd.Decls[0])
	}
	if _, ok := pd.Decls[1].(*ScaleDecl); !ok {
		t.Fatalf("member 2: %T", pd.Decls[1])
	}
}

func TestUnitBadExponent(t *testing.T) {
	parseWithError(t, "unit X is Metre ** Second\n", "E_UNIT_DECL")
	parseWithError(t, "unit X is Metre ** (1/0)\n", "E_UNIT_DECL")
}

func TestScaleDecl(t *testing.T) {
	f := mustParse(t, "scale Celsius as \"°C\" unit Kelvin\n"+
		"scale Fahrenheit as \"°F\" unit Rankine from Celsius - 32 * Rankine\n"+
		"scale MeanSeaLevel unit Metre\n")
	c := f.Decls[0].(*ScaleDecl)
	if c.Name.Name != "Celsius" || c.Unit.String() != "Kelvin" || c.From != nil || c.Offset != nil {
		t.Fatalf("Celsius: %#v", c)
	}
	fa := f.Decls[1].(*ScaleDecl)
	if len(fa.From) != 1 || fa.From[0].Name != "Celsius" || !fa.Minus || fa.Offset.String() != "32 * Rankine" {
		t.Fatalf("Fahrenheit: %#v", fa)
	}
	if m := f.Decls[2].(*ScaleDecl); m.Symbol != nil || m.Unit.String() != "Metre" {
		t.Fatalf("MeanSeaLevel: %#v", m)
	}
	up := mustParse(t, "scale Up unit Metre from MeanSeaLevel + 1.5 * Metre\n").Decls[0].(*ScaleDecl)
	if up.Minus || up.Offset.String() != "1.5 * Metre" {
		t.Fatalf("Up: %#v", up)
	}
}

func TestScaleDeclErrors(t *testing.T) {
	parseWithError(t, "scale Celsius as \"°C\"\n", "E_UNIT_DECL")
	parseWithError(t, "scale F unit Rankine from Celsius 32\n", "E_UNIT_DECL")
}

func TestUnitMeasureClause(t *testing.T) {
	cases := []struct {
		src, unit string
		scale     bool
	}{
		{"type Altitude is delta 0.1 -500.0..20_000.0 unit Metre", "Metre", false},
		{"type Speed is digits 15 0.0..400.0 unit Metre / Second", "Metre / Second", false},
		{"type Millimetres is 0..60_000 unit Millimetre", "Millimetre", false},
		{"type Share is digits 6 0.0..1.0 unit 1", "1", false},
		{"type Noise is digits 15 0.0..1.0 unit Volt / Hertz ** (1/2)", "Volt / Hertz ** (1/2)", false},
		{"type Cabin is delta 0.1 -60.0..60.0 scale Celsius", "Celsius", true},
		{"type Far is delta 0.1 -60.0..60.0 unit Si.Metre", "Si.Metre", false},
	}
	for _, c := range cases {
		td, ok := mustParse(t, c.src+"\n").Decls[0].(*TypeDecl)
		if !ok || td.Measure == nil {
			t.Fatalf("%s: no measure", c.src)
		}
		if td.Measure.Scale != c.scale || td.Measure.Unit.String() != c.unit {
			t.Errorf("%s: measure %v %q", c.src, td.Measure.Scale, td.Measure.Unit.String())
		}
	}
	// Without the clause, nothing changes.
	if td := mustParse(t, "type Small is 0..10\n").Decls[0].(*TypeDecl); td.Measure != nil {
		t.Fatalf("unexpected measure")
	}
	// A subtype's clause parses, for the checker to reject (R-02-UNIT-4).
	sd, ok := mustParse(t, "type Cruise is Altitude 8_000.0..13_000.0 unit Metre\n").Decls[0].(*SubtypeDecl)
	if !ok || sd.Measure == nil {
		t.Fatalf("subtype measure: %#v", sd)
	}
	// A unit expression holds no number other than 1.
	parseWithError(t, "type K is 0..10 unit 1000 * Metre\n", "E_UNIT_DECL")
}

func TestUnitTypeParamClause(t *testing.T) {
	src := "function f(a: T: Approximate unit Radian, b: T,\n" +
		"           to: type E: Approximate unit M * V ** 2) return E\n" +
		"    require none\n    ensure none\nis\n    return b\nend f\n"
	fd := mustParse(t, src).Decls[0].(*FunctionDecl)
	ct, ok := fd.Params[0].Typ.(*ConstrainedType)
	if !ok || ct.Unit == nil || ct.Unit.String() != "Radian" {
		t.Fatalf("param a: %#v", fd.Params[0].Typ)
	}
	if fd.Params[2].Name.Name != "to" || fd.Params[2].TypeParam == nil ||
		fd.Params[2].TypeParam.Unit.String() != "M * V ** 2" {
		t.Fatalf("param to: %#v", fd.Params[2])
	}
	gd := mustParse(t, "group Pair(T: Approximate unit Metre) is\n    a: T\nend Pair\n").Decls[0].(*GroupDecl)
	if len(gd.Params) != 1 || gd.Params[0].Unit.String() != "Metre" {
		t.Fatalf("group params: %#v", gd.Params)
	}
}

func TestToExprPrecedence(t *testing.T) {
	// `to` binds looser than `+`: the operand is the whole sum.
	e := mustParseExpr(t, "a + b to Metre / Second")
	te, ok := e.(*ToExpr)
	if !ok {
		t.Fatalf("want ToExpr, got %T", e)
	}
	if b, ok := te.X.(*BinaryExpr); !ok || b.Op != scan.PLUS {
		t.Fatalf("operand: %#v", te.X)
	}
	if te.Unit.String() != "Metre / Second" {
		t.Fatalf("unit %q", te.Unit.String())
	}
	// ... and tighter than `&`, `..` and the comparisons.
	if c, ok := mustParseExpr(t, "s & x to Foot").(*ConcatExpr); !ok {
		t.Fatalf("concat: %T", c)
	} else if _, ok := c.Right.(*ToExpr); !ok {
		t.Fatalf("concat right: %T", c.Right)
	}
	if r, ok := mustParseExpr(t, "a to Metre .. b to Metre").(*RangeExpr); !ok {
		t.Fatalf("range: %T", r)
	} else if _, ok := r.Low.(*ToExpr); !ok {
		t.Fatalf("range low: %T", r.Low)
	}
	if c, ok := mustParseExpr(t, "a to Kelvin > b").(*BinaryExpr); !ok || c.Op != scan.GT {
		t.Fatalf("compare: %T", c)
	}
	// The unit one, a negated operand, a qualified unit, parentheses.
	if u := mustParseExpr(t, "rise / run to 1").(*ToExpr); u.Unit.String() != "1" {
		t.Fatalf("to 1: %q", u.Unit.String())
	}
	if u := mustParseExpr(t, "-x to Si.Metre").(*ToExpr); u.Unit.String() != "Si.Metre" {
		t.Fatalf("qualified: %q", u.Unit.String())
	}
	if b, ok := mustParseExpr(t, "(h to Foot) + c").(*BinaryExpr); !ok || !b.Left.(*ToExpr).Parenthesised {
		t.Fatalf("parenthesised: %#v", b)
	}
	if u := mustParseExpr(t, "x to (Metre / Second) ** 2").(*ToExpr); u.Unit.String() != "(Metre / Second) ** 2" {
		t.Fatalf("power: %q", u.Unit.String())
	}
	// In an argument and an f-string expression.
	call := mustParseExpr(t, "f(x to Metre, y)").(*CallExpr)
	if _, ok := call.Args[0].Value.(*ToExpr); !ok || len(call.Args) != 2 {
		t.Fatalf("argument: %#v", call.Args)
	}
}

func TestToExprNonAssociative(t *testing.T) {
	exprWithError(t, "x to Metre + 1", "E_TYPE")
	exprWithError(t, "x to Metre to Foot", "E_TYPE")
	exprWithError(t, "x to Metre * 2", "E_UNIT_DECL")
}

func TestToExprContextualName(t *testing.T) {
	// The argument name of round (R-02-CONV-8) stays a name.
	call := mustParseExpr(t, "round(x, to = T, mode = m)").(*CallExpr)
	if len(call.Args) != 3 || call.Args[1].Name.Name != "to" {
		t.Fatalf("round: %#v", call.Args)
	}
	// `to` as a variable and as a function.
	if b, ok := mustParseExpr(t, "to + 1").(*BinaryExpr); !ok || b.Left.(*IdentExpr).Name.Name != "to" {
		t.Fatalf("to + 1: %#v", b)
	}
	if c := mustParseExpr(t, "to(x)").(*CallExpr); c.Func.(*IdentExpr).Name.Name != "to" {
		t.Fatalf("to(x)")
	}
	if c := mustParseExpr(t, "f(to, pi, unit, scale)").(*CallExpr); len(c.Args) != 4 {
		t.Fatalf("names as arguments")
	}
	// A line ending in an operand, then a call of `to`: two statements.
	src := "function main() require none ensure none is\n" +
		"    unit: Small = 1\n    scale: Small = unit\n    pi: Small = scale\n" +
		"    to: Small = pi\n    to = to + 1\n    to(Small(3))\nend main\n"
	fd := mustParse(t, src).Decls[0].(*FunctionDecl)
	if n := len(fd.Body.Stmts); n != 6 {
		t.Fatalf("want 6 statements, got %d", n)
	}
	// `unit` and `scale` as named numbers.
	f := mustParse(t, "unit = 3\nscale = 4\n")
	for _, d := range f.Decls {
		if _, ok := d.(*ConstDecl); !ok {
			t.Fatalf("want ConstDecl, got %T", d)
		}
	}
}

func TestModularScaleDecl(t *testing.T) {
	f := mustParse(t, "scale Compass as \"°\" unit Degree modulo 360 * Degree\n"+
		"scale Longitude as \"°E\" unit Degree modulo 360 * Degree centred\n"+
		"scale Astern unit Degree modulo 360 * Degree from Compass + 180 * Degree\n"+
		"scale Slot unit 1 modulo 1024\n"+
		"scale Turning unit Radian modulo 2 * pi * Radian\n"+
		"scale Celsius unit Kelvin\n")
	c := f.Decls[0].(*ScaleDecl)
	if c.Modulo == nil || c.Modulo.String() != "360 * Degree" || c.Centred {
		t.Fatalf("Compass: %#v", c)
	}
	if l := f.Decls[1].(*ScaleDecl); l.Modulo == nil || !l.Centred {
		t.Fatalf("Longitude: %#v", l)
	}
	a := f.Decls[2].(*ScaleDecl)
	if a.Modulo == nil || len(a.From) != 1 || a.From[0].Name != "Compass" || a.Offset.String() != "180 * Degree" {
		t.Fatalf("Astern: %#v", a)
	}
	if s := f.Decls[3].(*ScaleDecl); s.Modulo == nil || s.Modulo.String() != "1024" {
		t.Fatalf("Slot: %#v", s)
	}
	if tn := f.Decls[4].(*ScaleDecl); tn.Modulo == nil {
		t.Fatalf("Turning: %#v", tn)
	}
	if st := f.Decls[5].(*ScaleDecl); st.Modulo != nil || st.Centred {
		t.Fatalf("Celsius: %#v", st)
	}
}

// A type on a modular scale states no range: the scale supplies it
// (R-02-MOD-2).
func TestModularTypeWithoutRange(t *testing.T) {
	for _, src := range []string{
		"type Heading is delta 0.001 scale Compass",
		"type Lon is digits 15 scale Longitude",
	} {
		td, ok := mustParse(t, src+"\n").Decls[0].(*TypeDecl)
		if !ok || td.Measure == nil || !td.Measure.Scale {
			t.Fatalf("%s: %#v", src, td)
		}
	}
	// A float type without a scale still needs its range.
	parseWithError(t, "type Bad is digits 15\n", "E_FLOAT_NO_RANGE")
}
