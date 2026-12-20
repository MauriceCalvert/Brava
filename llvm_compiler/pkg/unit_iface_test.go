package pkg

import (
	"bytes"
	"strings"
	"testing"

	"bravac/check"
	"bravac/diag"
	"bravac/parse"
)

// Units of measure cross a package boundary through the interface (format
// version 3, si_units_plan item 3): a public unit or scale is recorded as
// its declaration, and the unit read back from the interface is the unit
// its package declares.

const geoUnit = `package Geo is
public
    unit Metre  as "m"
    unit Second as "s"
    unit Foot   as "ft" is FOOT * Metre
    scale MeanSeaLevel as "MSL" unit Metre
    type Metres is digits 15 0.0..1.0e6 unit Metre
    type Feet   is 0..60_000 unit Foot
private
    FOOT = 0.3048
end Geo
`

// checkPackage resolves and checks src as package name; it returns the
// package's own scope.
func checkPackage(t *testing.T, src, file, name string) *check.Scope {
	t.Helper()
	f, ds := parse.Parse([]byte(src), file)
	if diag.HasErrors(ds) {
		t.Fatalf("parse %s: %v\n%s", file, ds, src)
	}
	p, err := parse.MergePackage([]*parse.File{f}, "", name)
	if err != nil {
		t.Fatalf("merge: %v", err)
	}
	cr := check.NewCheckResult()
	scope, rd := check.Resolve(p, check.BuildUniverse(), cr)
	if diag.HasErrors(rd) {
		t.Fatalf("resolve %s: %v\n%s", file, rd, src)
	}
	if cd := check.Check(p, scope, cr); diag.HasErrors(cd) {
		t.Fatalf("check %s: %v\n%s", file, cd, src)
	}
	for _, d := range p.Synthesize().Decls {
		if pd, ok := d.(*parse.PackageDecl); ok {
			return cr.Scopes[pd]
		}
	}
	t.Fatalf("%s declares no package", file)
	return nil
}

// TestUnitInterfaceRoundTrip: the interface records each public unit and
// scale (`unit` and `scale` lines, the declarations among the public
// texts, a private named number the definition reads among the private
// ones); written, read back and turned into source, the package declares
// the same units, and its types are in the same units, as the source.
func TestUnitInterfaceRoundTrip(t *testing.T) {
	f, ds := parse.Parse([]byte(geoUnit), "geo.brava")
	if diag.HasErrors(ds) {
		t.Fatalf("parse: %v", ds)
	}
	src := checkPackage(t, geoUnit, "geo.brava", "Geo")
	iface := FromUnit("Geo", f, nil, &Unit{Source: func(parse.Node) (string, []byte, bool) {
		return "geo.brava", []byte(geoUnit), true
	}})
	want := []UnitDef{{Name: "Metre"}, {Name: "Second"}, {Name: "Foot"}, {Name: "MeanSeaLevel", Scale: true}}
	if len(iface.Units) != len(want) {
		t.Fatalf("units = %+v", iface.Units)
	}
	for i := range want {
		if iface.Units[i] != want[i] {
			t.Errorf("unit %d = %+v, want %+v", i, iface.Units[i], want[i])
		}
	}
	if len(iface.Public) != len(iface.Types)+len(iface.Groups)+len(iface.Units) {
		t.Errorf("%d public texts for %d types and %d units", len(iface.Public), len(iface.Types), len(iface.Units))
	}
	var buf bytes.Buffer
	if err := Write(&buf, iface); err != nil {
		t.Fatal(err)
	}
	for _, line := range []string{"\nbravai 4\n", "\nunit Metre\n", "\nscale MeanSeaLevel\n", "type Feet is range 0..60_000 unit Foot"} {
		if !strings.Contains("\n"+buf.String(), line) {
			t.Errorf("interface lacks %q:\n%s", strings.TrimSpace(line), buf.String())
		}
	}
	back, err := Read(strings.NewReader(buf.String()))
	if err != nil {
		t.Fatalf("Read: %v\n%s", err, buf.String())
	}
	if len(back.Units) != len(iface.Units) || back.Units[3] != want[3] {
		t.Errorf("units read back = %+v", back.Units)
	}
	text, _ := back.Source()
	read := checkPackage(t, text, "geo.bravai", "Geo")
	for _, name := range []string{"Metres", "Feet"} {
		a, b := check.UnitOfType(src.Lookup(name).Type), check.UnitOfType(read.Lookup(name).Type)
		if !a.Same(b) || a.Text() != b.Text() || a.Spell() != b.Spell() {
			t.Errorf("%s: %s from source, %s from the interface", name, a.Text(), b.Text())
		}
	}
	foot := check.UnitOfSymbol(read.Lookup("Foot"))
	metre := check.UnitOfSymbol(src.Lookup("Metre"))
	m, ok := check.UnitRatio(foot, metre)
	if r, exact := m.Rat(); !ok || !exact || r.RatString() != "381/1250" {
		t.Errorf("1 ft read from the interface = %v m of the source", m)
	}
	if _, ok := foot.Dims[check.UnitKey("Geo", "Metre")]; !ok {
		t.Errorf("the interface's foot is not in Geo's metres: %v", foot.Dims)
	}
	if sc := check.ScaleOfSymbol(read.Lookup("MeanSeaLevel")); sc == nil || sc.Root != check.UnitKey("Geo", "MeanSeaLevel") || sc.Text() != "MSL" {
		t.Errorf("MeanSeaLevel read back = %+v", sc)
	}
}
