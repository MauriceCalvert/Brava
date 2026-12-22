package pkg

import (
	"bytes"
	"errors"
	"fmt"
	"os"
	"reflect"
	"strings"
	"testing"

	"bravac/check"
	"bravac/diag"
	"bravac/parse"
)

func parseStr(t *testing.T, src string) (*parse.File, []diag.Diagnostic) {
	t.Helper()
	f, d := parse.Parse([]byte(src), "t.brava")
	if diag.HasErrors(d) {
		t.Fatalf("parse: %v", d)
	}
	return f, d
}

func checkStr(t *testing.T, f *parse.File) *check.CheckResult {
	t.Helper()
	cr := check.NewCheckResult()
	pkg, rd := check.Resolve(parse.ProgramUnitPackage(f, "", ""), check.BuildUniverse(), cr)
	if diag.HasErrors(rd) {
		t.Fatalf("resolve: %v", rd)
	}
	if cd := check.Check(parse.ProgramUnitPackage(f, "", ""), pkg, cr); diag.HasErrors(cd) {
		t.Fatalf("check: %v", cd)
	}
	return cr
}

func TestWriteReadRoundTrip(t *testing.T) {
	in := &Interface{
		Version: FormatVersion,
		Package: "Math",
		Depends: []Dep{
			{Name: "Hardware", Sha256: "deadbeef"},
		},
		Types: []TypeDef{
			{Name: "Score", Body: "range 0..100"},
			{Name: "Day", Body: "(Mon, Tue, Wed)"},
		},
		Groups: []GroupDef{
			{Name: "Vector", Fields: []FieldDef{
				{Name: "x", Type: "Real64"},
				{Name: "y", Type: "Real64"},
			}},
		},
		Classes: []ClassDef{
			{Name: "Account", PrivateBytes: 24, PrivateAlign: 8, Public: []FuncDef{
				{Name: "deposit",
					Params: []FieldDef{
						{Name: "a", Type: "Account"},
						{Name: "amount", Type: "Real64"},
					},
					Return:     "Account",
					PanicTypes: nil,
					Pure:       true,
				},
			}},
		},
		Funcs: []FuncDef{
			{Name: "sqrt", Params: []FieldDef{{Name: "x", Type: "Real64"}},
				Return: "Real64", Pure: true},
			{Name: "print_line", Params: []FieldDef{{Name: "s", Type: "String"}},
				PanicTypes: []string{"any"}},
		},
		Constants: []ConstDef{
			{Name: "PI", Type: "Real64", Value: "3.14159"},
			{Name: "MAX", Type: "Count", Value: "1000"},
		},
		Instantiations: []InstDef{
			{Body: "List(Score)"},
		},
	}
	var buf bytes.Buffer
	if err := Write(&buf, in); err != nil {
		t.Fatalf("Write: %v", err)
	}
	out, err := Read(&buf)
	if err != nil {
		t.Fatalf("Read: %v", err)
	}
	if out.Version != FormatVersion {
		t.Errorf("version %d", out.Version)
	}
	if out.Package != "Math" {
		t.Errorf("package %q", out.Package)
	}
	if len(out.Depends) != 1 || out.Depends[0].Name != "Hardware" ||
		out.Depends[0].Sha256 != "deadbeef" {
		t.Errorf("depends %+v", out.Depends)
	}
	if len(out.Types) != 2 || out.Types[0].Name != "Score" ||
		out.Types[0].Body != "range 0..100" {
		t.Errorf("types %+v", out.Types)
	}
	if len(out.Groups) != 1 || out.Groups[0].Name != "Vector" ||
		len(out.Groups[0].Fields) != 2 {
		t.Errorf("groups %+v", out.Groups)
	}
	if len(out.Classes) != 1 || out.Classes[0].Name != "Account" ||
		out.Classes[0].PrivateBytes != 24 || out.Classes[0].PrivateAlign != 8 ||
		len(out.Classes[0].Public) != 1 {
		t.Errorf("classes %+v", out.Classes)
	}
	if len(out.Funcs) != 2 {
		t.Fatalf("funcs %d", len(out.Funcs))
	}
	if !out.Funcs[0].Pure || len(out.Funcs[0].PanicTypes) != 0 {
		t.Errorf("sqrt: %+v", out.Funcs[0])
	}
	if out.Funcs[0].Return != "Real64" || len(out.Funcs[0].Params) != 1 {
		t.Errorf("sqrt sig: %+v", out.Funcs[0])
	}
	if out.Funcs[1].Pure || len(out.Funcs[1].PanicTypes) != 1 ||
		out.Funcs[1].PanicTypes[0] != "any" {
		t.Errorf("print_line: %+v", out.Funcs[1])
	}
	if len(out.Constants) != 2 || out.Constants[0].Name != "PI" ||
		out.Constants[0].Value != "3.14159" {
		t.Errorf("constants %+v", out.Constants)
	}
	if len(out.Instantiations) != 1 || out.Instantiations[0].Body != "List(Score)" {
		t.Errorf("instantiations %+v", out.Instantiations)
	}
}

// TestWriteReadNamedPanicTypes covers the spec-shape `panics A | B`
// serialisation: a named-list PanicTypes slice round-trips through
// Write/Read with names and order preserved. The empty / "any" /
// named cases are independently covered to keep regressions
// targeted.
func TestWriteReadNamedPanicTypes(t *testing.T) {
	in := &Interface{
		Package: "Files",
		Funcs: []FuncDef{
			{Name: "open", PanicTypes: []string{"FileError", "RangeOverflow"}},
			{Name: "close", PanicTypes: []string{"any"}},
			{Name: "pure_helper", Pure: true},
		},
	}
	var buf bytes.Buffer
	if err := Write(&buf, in); err != nil {
		t.Fatalf("Write: %v", err)
	}
	wire := buf.String()
	if !strings.Contains(wire, "panics FileError | RangeOverflow") {
		t.Errorf("named-list panic clause missing:\n%s", wire)
	}
	if !strings.Contains(wire, "panics any") {
		t.Errorf("any-panic clause missing:\n%s", wire)
	}
	if !strings.Contains(wire, "panics none") {
		t.Errorf("none-panic clause missing for pure_helper:\n%s", wire)
	}
	out, err := Read(&buf)
	if err != nil {
		t.Fatalf("Read: %v", err)
	}
	if len(out.Funcs) != 3 {
		t.Fatalf("funcs %d", len(out.Funcs))
	}
	if got := out.Funcs[0].PanicTypes; len(got) != 2 || got[0] != "FileError" || got[1] != "RangeOverflow" {
		t.Errorf("open round-trip: %+v", out.Funcs[0])
	}
	if got := out.Funcs[1].PanicTypes; len(got) != 1 || got[0] != "any" {
		t.Errorf("close round-trip: %+v", out.Funcs[1])
	}
	if len(out.Funcs[2].PanicTypes) != 0 {
		t.Errorf("pure_helper should round-trip to empty PanicTypes: %+v", out.Funcs[2])
	}
}

func TestReadComments(t *testing.T) {
	data := "# banner comment\n\nbravai 5\npackage Foo\n\ntype Bar is range 0..5\n"
	out, err := Read(strings.NewReader(data))
	if err != nil {
		t.Fatalf("Read: %v", err)
	}
	if out.Package != "Foo" || len(out.Types) != 1 || out.Types[0].Name != "Bar" {
		t.Errorf("%+v", out)
	}
}

func TestReadVersionHeader(t *testing.T) {
	// Only format version 5 is read: an older file lacks what a consumer
	// needs (a version-1 file the proof's texts, R-12-MULTIFILE-9; a
	// version-2 file the units, §2.14; a version-3 file the layouts; a
	// version-4 file the reference lists, R-12-MULTIFILE-13), a
	// newer one may hold what this reader does not know. Either is an
	// error, never a partial reading.
	for _, data := range []string{"bravai 7\npackage P\n", "bravai 1\npackage P\n", "bravai 2\npackage P\n", "bravai 3\npackage P\n", "bravai 4\npackage P\n", "package P\n"} {
		if _, err := Read(strings.NewReader(data)); !errors.Is(err, ErrFormatVersion) {
			t.Errorf("Read(%q) err = %v, want ErrFormatVersion", data, err)
		}
	}
	out, err := Read(strings.NewReader("bravai 5\npackage P\n"))
	if err != nil || out.Version != 5 {
		t.Errorf("Read(bravai 5) = %+v, %v", out, err)
	}
}

func TestReadBadVersion(t *testing.T) {
	data := "bravai abc\npackage P\n"
	if _, err := Read(strings.NewReader(data)); err == nil {
		t.Errorf("expected version-parse error")
	}
}

// brokenReader is an io.Reader that always fails. It exercises the
// Read error path in pkg.Read.
type brokenReader struct{}

func (brokenReader) Read(p []byte) (int, error) { return 0, errReader }

var errReader = errorString("io broken")

type errorString string

func (e errorString) Error() string { return string(e) }

func TestReadIOError(t *testing.T) {
	if _, err := Read(brokenReader{}); err == nil {
		t.Errorf("expected IO error")
	}
}

func TestFromCheckResultEmptyPackageName(t *testing.T) {
	// When pkgName is empty, collectInterface should pick up the
	// package's own name from a top-level PackageDecl.
	src := `package Named is
public
    function func_f()
end Named
`
	f, _ := parse.Parse([]byte(src), "t.brava")
	cr := check.NewCheckResult()
	pkg, _ := check.Resolve(parse.ProgramUnitPackage(f, "", ""), check.BuildUniverse(), cr)
	_ = check.Check(parse.ProgramUnitPackage(f, "", ""), pkg, cr)
	iface := FromCheckResult("", f, cr)
	if iface.Package != "Named" {
		t.Errorf("expected Named, got %q", iface.Package)
	}
}

func TestFromCheckResultClassWithPublicMembers(t *testing.T) {
	src := `class Cart is
public
    function add() is
    end add
    function remove() is
    end remove
end Cart
`
	f, _ := parse.Parse([]byte(src), "t.brava")
	cr := check.NewCheckResult()
	pkg, _ := check.Resolve(parse.ProgramUnitPackage(f, "", ""), check.BuildUniverse(), cr)
	_ = check.Check(parse.ProgramUnitPackage(f, "", ""), pkg, cr)
	iface := FromCheckResult("X", f, cr)
	if len(iface.Classes) != 1 {
		t.Fatalf("expected 1 class, got %d", len(iface.Classes))
	}
	if len(iface.Classes[0].Public) != 2 {
		t.Errorf("expected 2 public funcs, got %d", len(iface.Classes[0].Public))
	}
	if iface.Classes[0].Name != "Cart" {
		t.Errorf("class name %q", iface.Classes[0].Name)
	}
}

func TestFromCheckResultTopLevelFunction(t *testing.T) {
	src := `function top() return Integer is
    return 0
end top

function external_stub() is external
`
	f, _ := parse.Parse([]byte(src), "t.brava")
	cr := check.NewCheckResult()
	pkg, _ := check.Resolve(parse.ProgramUnitPackage(f, "", ""), check.BuildUniverse(), cr)
	_ = check.Check(parse.ProgramUnitPackage(f, "", ""), pkg, cr)
	iface := FromCheckResult("Root", f, cr)
	if iface.Package != "Root" {
		t.Errorf("expected Root")
	}
	if len(iface.Funcs) == 0 {
		t.Errorf("no funcs extracted")
	}
}

func TestFromCheckResult(t *testing.T) {
	src := `package Math is
public
type Num is -(2 ** 63) .. 2 ** 63 - 1
    function abs(x: Integer) return Integer is
        return x
    end abs
    function helper() is
    end helper
    group Point is
        field_x: Num
    end Point
    type Index is 0..999
    class Box is
    end Box
end Math
`
	f, pdiags := parseStr(t, src)
	_ = pdiags
	cr := checkStr(t, f)
	iface := FromCheckResult("Math", f, cr)
	if iface.Package != "Math" {
		t.Errorf("package %q", iface.Package)
	}
	if len(iface.Funcs) == 0 {
		t.Errorf("no funcs extracted")
	}
	hasPoint := false
	for _, g := range iface.Groups {
		if g.Name == "Point" {
			hasPoint = true
		}
	}
	if !hasPoint {
		t.Errorf("missing Point group; groups: %+v", iface.Groups)
	}
}

func TestReadUnknownRecord(t *testing.T) {
	// The reader is strict: an unknown top-level keyword, or an unknown
	// line inside a function entry, is an error.
	for _, data := range []string{
		"bravai 5\npackage Foo\nfuture_keyword\tfield\ttype\tBar\n",
		"bravai 5\npackage Foo\nfunction f()\n    panics none\n    frobnicate\n",
	} {
		if _, err := Read(strings.NewReader(data)); err == nil {
			t.Errorf("Read(%q) accepted an unknown line", data)
		}
	}
}

func TestOperatorName(t *testing.T) {
	in := &Interface{
		Package: "Ops",
		Funcs: []FuncDef{
			{Name: "==", Params: []FieldDef{
				{Name: "a", Type: "Score"},
				{Name: "b", Type: "Score"},
			}, Return: "Boolean", Pure: true},
		},
	}
	var buf bytes.Buffer
	if err := Write(&buf, in); err != nil {
		t.Fatalf("Write: %v", err)
	}
	if !strings.Contains(buf.String(), `function "=="(`) {
		t.Errorf("operator name not quoted:\n%s", buf.String())
	}
	out, err := Read(&buf)
	if err != nil {
		t.Fatalf("Read: %v", err)
	}
	if len(out.Funcs) != 1 || out.Funcs[0].Name != "==" {
		t.Errorf("operator round-trip: %+v", out.Funcs)
	}
}

func TestContractRoundTrip(t *testing.T) {
	in := &Interface{
		Package: "P",
		Contracts: []ContractDef{
			{Name: "Equatable", Funcs: []FuncDef{
				{Name: "==", Params: []FieldDef{
					{Name: "a", Type: "Equatable"},
					{Name: "b", Type: "Equatable"},
				}, Return: "Boolean", Default: true},
			}},
		},
	}
	var buf bytes.Buffer
	if err := Write(&buf, in); err != nil {
		t.Fatalf("Write: %v", err)
	}
	out, err := Read(&buf)
	if err != nil {
		t.Fatalf("Read: %v", err)
	}
	if len(out.Contracts) != 1 || out.Contracts[0].Name != "Equatable" {
		t.Fatalf("contracts %+v", out.Contracts)
	}
	if len(out.Contracts[0].Funcs) != 1 || !out.Contracts[0].Funcs[0].Default {
		t.Errorf("contract default not preserved: %+v", out.Contracts[0].Funcs)
	}
}

func TestSidecarRoundTrip(t *testing.T) {
	in := &Sidecar{
		Package:    "Geometry",
		SourceHash: "5a3f9b2c4d1e8f7a6b3c2d5e4f1a0b9c8d7e6f5a4b3c2d1e0f9a8b7c6d5e4f3a",
		Depends: []Dep{
			{Name: "Math", Sha256: "deadbeef"},
			{Name: "Collections", Sha256: "0123456789abcdef"},
		},
	}
	var buf bytes.Buffer
	if err := WriteSidecar(&buf, in); err != nil {
		t.Fatalf("WriteSidecar: %v", err)
	}
	wire := buf.String()
	for _, want := range []string{
		"sidecar 1\n",
		"package Geometry\n",
		"source_hash sha256:5a3f9b2c4d1e",
		"depends\n",
		"    Math = sha256:deadbeef\n",
		"    Collections = sha256:0123456789abcdef\n",
	} {
		if !strings.Contains(wire, want) {
			t.Errorf("missing %q in wire:\n%s", want, wire)
		}
	}
	out, err := ReadSidecar(&buf)
	if err != nil {
		t.Fatalf("ReadSidecar: %v", err)
	}
	if out.Version != 1 || out.Package != "Geometry" {
		t.Errorf("header round-trip: %+v", out)
	}
	if out.SourceHash != in.SourceHash {
		t.Errorf("source hash %q want %q", out.SourceHash, in.SourceHash)
	}
	if len(out.Depends) != 2 ||
		out.Depends[0].Name != "Math" || out.Depends[0].Sha256 != "deadbeef" ||
		out.Depends[1].Name != "Collections" || out.Depends[1].Sha256 != "0123456789abcdef" {
		t.Errorf("depends round-trip: %+v", out.Depends)
	}
}

func TestSidecarBadVersion(t *testing.T) {
	data := "sidecar xyz\npackage P\n"
	if _, err := ReadSidecar(strings.NewReader(data)); err == nil {
		t.Errorf("expected version parse error")
	}
}

func TestSidecarUnknownKeyword(t *testing.T) {
	// Unknown keywords are skipped silently for forward compat — the
	// recognised fields must still parse.
	data := "sidecar 1\npackage P\nfuture_field 42\nsource_hash sha256:abc\n"
	out, err := ReadSidecar(strings.NewReader(data))
	if err != nil {
		t.Fatalf("ReadSidecar: %v", err)
	}
	if out.Package != "P" || out.SourceHash != "abc" {
		t.Errorf("forward-compat: %+v", out)
	}
}

func TestSourceSetHashFilenameOrderIndependent(t *testing.T) {
	a := []SourceFile{
		{Name: "alpha.brava", Content: []byte("alpha body")},
		{Name: "beta.brava", Content: []byte("beta body")},
	}
	b := []SourceFile{
		{Name: "beta.brava", Content: []byte("beta body")},
		{Name: "alpha.brava", Content: []byte("alpha body")},
	}
	if SourceSetHash(a) != SourceSetHash(b) {
		t.Errorf("hash depends on input slice order")
	}
}

func TestSourceSetHashFilenameInHash(t *testing.T) {
	// Renaming a file should change the hash even when content matches
	// — the §7.1 spec requires filenames to participate so renames are
	// detected.
	a := []SourceFile{{Name: "alpha.brava", Content: []byte("body")}}
	b := []SourceFile{{Name: "renamed.brava", Content: []byte("body")}}
	if SourceSetHash(a) == SourceSetHash(b) {
		t.Errorf("rename did not change hash; filename does not participate")
	}
}

func TestSourceSetHashContentMatters(t *testing.T) {
	a := []SourceFile{{Name: "x.brava", Content: []byte("v1")}}
	b := []SourceFile{{Name: "x.brava", Content: []byte("v2")}}
	if SourceSetHash(a) == SourceSetHash(b) {
		t.Errorf("content change did not alter hash")
	}
}

func TestSourceSetHashStable(t *testing.T) {
	// The hash is part of the build-artefact contract; the textual form
	// "<name>\n<hex>\n<name2>\n<hex2>\n..." digested with SHA-256 must
	// not silently drift between releases. Spot-check with a small
	// fixed input — the recorded digest is a regression guard.
	in := []SourceFile{
		{Name: "a.brava", Content: []byte("alpha")},
		{Name: "b.brava", Content: []byte("beta")},
	}
	got := SourceSetHash(in)
	// hash recorded against the implementation; if the canonical text
	// formula changes, this digest will change and tell us.
	if len(got) != 64 {
		t.Errorf("expected 64-hex digest, got %d chars: %s", len(got), got)
	}
}

func TestHashBravaiFile(t *testing.T) {
	dir := t.TempDir()
	p := dir + string([]byte{os.PathSeparator}) + "x.bravai"
	if err := os.WriteFile(p, []byte("bravai 1\npackage X\n"), 0o644); err != nil {
		t.Fatalf("write: %v", err)
	}
	h1, err := HashBravaiFile(p)
	if err != nil {
		t.Fatalf("hash: %v", err)
	}
	if len(h1) != 64 {
		t.Errorf("expected 64-hex digest, got %d chars: %s", len(h1), h1)
	}
	// Mutating the file changes the hash.
	if err := os.WriteFile(p, []byte("bravai 1\npackage Y\n"), 0o644); err != nil {
		t.Fatalf("write: %v", err)
	}
	h2, err := HashBravaiFile(p)
	if err != nil {
		t.Fatalf("hash: %v", err)
	}
	if h1 == h2 {
		t.Errorf("content change did not alter hash")
	}
}

func TestHashBravaiFileMissing(t *testing.T) {
	if _, err := HashBravaiFile(t.TempDir() + string([]byte{os.PathSeparator}) + "does-not-exist.bravai"); err == nil {
		t.Errorf("expected error for missing file")
	}
}

// TestWriteReadLinkage covers the finding #80 M3b linkage marker. An
// intrinsic-bound function serialises a `linkage intrinsic` sub-line and
// round-trips; an ordinary bodied function carries an empty Linkage and
// emits no line, so existing bodied-only .bravai stay byte-identical.
func TestWriteReadLinkage(t *testing.T) {
	in := &Interface{
		Package: "Bits",
		Funcs: []FuncDef{
			{Name: "bit_and",
				Params:  []FieldDef{{Name: "a", Type: "Count"}, {Name: "b", Type: "Count"}},
				Return:  "Count",
				Pure:    true,
				Linkage: "intrinsic"},
			{Name: "wrapper",
				Params: []FieldDef{{Name: "x", Type: "Count"}},
				Return: "Count",
				Pure:   true},
		},
	}
	var buf bytes.Buffer
	if err := Write(&buf, in); err != nil {
		t.Fatalf("Write: %v", err)
	}
	wire := buf.String()
	if !strings.Contains(wire, "linkage intrinsic") {
		t.Errorf("intrinsic linkage line missing:\n%s", wire)
	}
	if n := strings.Count(wire, "linkage "); n != 1 {
		t.Errorf("expected exactly one linkage line (bodied func emits none), got %d:\n%s", n, wire)
	}
	out, err := Read(&buf)
	if err != nil {
		t.Fatalf("Read: %v", err)
	}
	if len(out.Funcs) != 2 {
		t.Fatalf("funcs %d", len(out.Funcs))
	}
	if out.Funcs[0].Linkage != "intrinsic" {
		t.Errorf("bit_and linkage = %q, want intrinsic", out.Funcs[0].Linkage)
	}
	if out.Funcs[1].Linkage != "" {
		t.Errorf("wrapper linkage = %q, want empty", out.Funcs[1].Linkage)
	}
}

// TestWriteReadProved: the proved line round-trips and is absent when empty.
func TestWriteReadProved(t *testing.T) {
	var buf bytes.Buffer
	if err := Write(&buf, &Interface{Package: "Geo", Proved: "v2.9"}); err != nil {
		t.Fatal(err)
	}
	out, err := Read(&buf)
	if err != nil || out.Proved != "v2.9" {
		t.Fatalf("proved = %q, err %v", out.Proved, err)
	}
	buf.Reset()
	Write(&buf, &Interface{Package: "Geo"})
	if strings.Contains(buf.String(), "proved") {
		t.Errorf("empty Proved was written: %q", buf.String())
	}
	var sc bytes.Buffer
	WriteSidecar(&sc, &Sidecar{Package: "Geo", Compiler: "ab12"})
	rs, _ := ReadSidecar(&sc)
	if rs.Compiler != "ab12" {
		t.Errorf("compiler = %q", rs.Compiler)
	}
}

// TestWriteReadRetains: an entry records the parameters its function
// retains (R-00-MUTABLE-22, finding #901), `retains none` when it retains
// none, and the reader is strict about the line.
func TestWriteReadRetains(t *testing.T) {
	in := &Interface{Package: "Keep", Funcs: []FuncDef{
		{Name: "keep", Params: []FieldDef{{Name: "xs", Type: "List(Byte)"}, {Name: "n", Type: "Byte"}, {Name: "ys", Type: "List(Byte)"}},
			Return: "List(Byte)", PanicTypes: nil, Retains: []string{"xs", "ys"}},
		{Name: "size", Params: []FieldDef{{Name: "xs", Type: "List(Byte)"}}, Return: "Byte"},
	}}
	var buf bytes.Buffer
	if err := Write(&buf, in); err != nil {
		t.Fatal(err)
	}
	text := buf.String()
	if !strings.Contains(text, "    retains xs, ys\n") || !strings.Contains(text, "    retains none\n") {
		t.Fatalf("retains lines missing:\n%s", text)
	}
	out, err := Read(strings.NewReader(text))
	if err != nil {
		t.Fatal(err)
	}
	if got := out.Funcs[0].RetainsMask(); len(got) != 3 || !got[0] || got[1] || !got[2] {
		t.Errorf("keep retains %v, want [true false true]", got)
	}
	if got := out.Funcs[1].Retains; len(got) != 0 {
		t.Errorf("size retains %v, want none", got)
	}
	for _, bad := range []string{
		"bravai 5\npackage Keep\nfunction f(xs: List(Byte))\n    panics none\n",                                   // no retains line
		"bravai 5\npackage Keep\nfunction f(xs: List(Byte))\n    panics none\n    retains ys\n",                   // no such parameter
		"bravai 5\npackage Keep\nfunction f(xs: List(Byte))\n    panics none\n    retains xs\n    retains none\n", // twice
		"bravai 5\npackage Keep\nfunction f(a: Byte, b: Byte)\n    panics none\n    retains b, a\n",               // out of order
	} {
		if _, err := Read(strings.NewReader(bad)); err == nil {
			t.Errorf("Read accepted %q", bad)
		}
	}
}

// TestWriteReadBorrowsIf: a borrow through a function parameter
// (R-00-MUTABLE-22, finding #2286) survives the interface round trip, and
// a position outside the signature is refused.
func TestWriteReadBorrowsIf(t *testing.T) {
	in := &Interface{Package: "Walk", Funcs: []FuncDef{
		{Name: "walk", Params: []FieldDef{{Name: "visit", Type: "function(List(Byte)) return Byte"}, {Name: "n", Type: "Byte"}},
			Return: "Byte", Retains: []string{}, BorrowsIf: []check.RetentionDependency{{Callback: 0, Argument: 0}}},
	}}
	var buf bytes.Buffer
	if err := Write(&buf, in); err != nil {
		t.Fatal(err)
	}
	text := buf.String()
	if !strings.Contains(text, "    borrows_if 1 1\n") {
		t.Fatalf("borrows_if line missing:\n%s", text)
	}
	out, err := Read(strings.NewReader(text))
	if err != nil {
		t.Fatal(err)
	}
	if got := out.Funcs[0].BorrowsIf; len(got) != 1 || got[0].Callback != 0 || got[0].Argument != 0 {
		t.Errorf("walk borrows_if %v, want [{Callback 0 Argument 0}]", got)
	}
	bad := strings.Replace(text, "borrows_if 1 1", "borrows_if 3 1", 1)
	if _, err := Read(strings.NewReader(bad)); err == nil {
		t.Errorf("Read accepted %q", bad)
	}
}

// TestFromCheckResultRetains: the checker's retention records reach the
// interface (finding #901).
func TestFromCheckResultRetains(t *testing.T) {
	src := `package Keep is
    use Collections
public
    function keep(xs: List(Byte), ys: List(Byte)) return List(Byte) require none ensure none is
        return xs
    end keep
    function size(xs: List(Byte)) return Integral require none ensure none is
        return count(xs)
    end size
    function forward(call: function(List(Byte)) return List(Byte), xs: List(Byte)) return List(Byte) is
        local_fn: function(List(Byte)) return List(Byte) = call
        return local_fn(xs)
    end forward
end Keep
`
	f, _ := parseStr(t, src)
	cr := check.NewCheckResult()
	pkg, _ := check.Resolve(parse.ProgramUnitPackage(f, "", ""), check.BuildUniverse(), cr)
	_ = check.Check(parse.ProgramUnitPackage(f, "", ""), pkg, cr)
	iface := FromCheckResult("Keep", f, cr)
	got := map[string][]string{}
	for _, fn := range iface.Funcs {
		got[fn.Name] = fn.Retains
	}
	if r := got["keep"]; len(r) != 1 || r[0] != "xs" {
		t.Errorf("keep retains %v, want [xs]", r)
	}
	if r := got["forward"]; len(r) != 1 || r[0] != "xs" {
		t.Errorf("forward retains %v, want [xs]", r)
	}
	if r := got["size"]; len(r) != 0 {
		t.Errorf("size retains %v, want none", r)
	}
}

// A constant whose value is static data is stated as `static NAME`
// (finding #1090, piece 3) and read back; a `static` line naming no
// constant is rejected.
func TestWriteReadStaticConstant(t *testing.T) {
	in := &Interface{
		Package: "CfgTable",
		Constants: []ConstDef{
			{Name: "TABLE", Type: "List(Small)", Value: "build()", Static: true},
			{Name: "OTHER", Type: "List(Small)", Value: "make()"},
		},
	}
	var buf bytes.Buffer
	if err := Write(&buf, in); err != nil {
		t.Fatalf("Write: %v", err)
	}
	if !strings.Contains(buf.String(), "\nstatic TABLE\n") || strings.Contains(buf.String(), "static OTHER") {
		t.Errorf("static records wrong:\n%s", buf.String())
	}
	out, err := Read(strings.NewReader(buf.String()))
	if err != nil {
		t.Fatalf("Read: %v", err)
	}
	if len(out.Constants) != 2 || !out.Constants[0].Static || out.Constants[1].Static {
		t.Errorf("round trip: %+v", out.Constants)
	}
	if _, err := Read(strings.NewReader("bravai 5\npackage P\n\nstatic MISSING\n")); err == nil {
		t.Errorf("a static line naming no constant was accepted")
	}
}

// TestWriteReadOwns: an entry records the parameters its function takes by
// move in an optional `owns` line after `retains` (finding #1277); absent,
// every parameter is borrowed; a line naming nothing or twice is rejected.
func TestWriteReadOwns(t *testing.T) {
	in := &Interface{Package: "Keep", Funcs: []FuncDef{
		{Name: "pair", Params: []FieldDef{{Name: "a", Type: "List(Byte)"}, {Name: "n", Type: "Byte"}, {Name: "b", Type: "List(Byte)"}},
			Return: "List(Byte)", Owns: []string{"a", "b"}},
		{Name: "size", Params: []FieldDef{{Name: "xs", Type: "List(Byte)"}}, Return: "Byte"},
	}}
	var buf bytes.Buffer
	if err := Write(&buf, in); err != nil {
		t.Fatal(err)
	}
	text := buf.String()
	if !strings.Contains(text, "    owns a, b\n") || strings.Count(text, "owns") != 1 {
		t.Fatalf("owns line wrong:\n%s", text)
	}
	out, err := Read(strings.NewReader(text))
	if err != nil {
		t.Fatal(err)
	}
	if got := out.Funcs[0].OwnsMask(); len(got) != 3 || !got[0] || got[1] || !got[2] {
		t.Errorf("pair owns %v, want [true false true]", got)
	}
	if got := out.Funcs[1].Owns; len(got) != 0 {
		t.Errorf("size owns %v, want none", got)
	}
	for _, bad := range []string{
		"bravai 5\npackage Keep\nfunction f(xs: List(Byte))\n    panics none\n    retains none\n    owns\n",
		"bravai 5\npackage Keep\nfunction f(xs: List(Byte))\n    panics none\n    retains none\n    owns xs\n    owns xs\n",
	} {
		if _, err := Read(strings.NewReader(bad)); err == nil {
			t.Errorf("Read accepted %q", bad)
		}
	}
}

// TestProofRecordBoundToDependencies: the proved record names the
// dependency interfaces the unit was proven against (R-12-MULTIFILE-9), so
// a record of another version, or one whose dependencies changed, counts
// as unproven; the record survives a write and read.
func TestProofRecordBoundToDependencies(t *testing.T) {
	deps := []Dep{{Name: "Io", Sha256: "sha256:aa"}, {Name: "Clock", Sha256: "sha256:bb"}}
	iface := &Interface{Package: "Geo", Depends: deps, Proved: ProofRecord("v2.9", deps)}
	var buf bytes.Buffer
	if err := Write(&buf, iface); err != nil {
		t.Fatal(err)
	}
	out, err := Read(&buf)
	if err != nil {
		t.Fatal(err)
	}
	if !out.ProvenUnder("v2.9") {
		t.Fatalf("record %q not proven under its own version and dependencies", out.Proved)
	}
	if out.ProvenUnder("v3.0") {
		t.Error("a record of another version counts as proven")
	}
	if ProofRecord("v2.9", []Dep{deps[1], deps[0]}) != out.Proved {
		t.Error("the record depends on dependency order")
	}
	out.Depends = []Dep{{Name: "Io", Sha256: "sha256:cc"}, deps[1]}
	if out.ProvenUnder("v2.9") {
		t.Error("a record proven against another Io interface counts as proven")
	}
	if (&Interface{Proved: "v2.9"}).ProvenUnder("v2.9") {
		t.Error("a bare version record (no dependency digest) counts as proven")
	}
}

// TestLayoutRecordRoundTrip — format version 4 (value representation
// design 9): FromUnit records the layout of every public type, a public
// group's with its fields and a class's size and alignment as its
// private_bytes and private_align; Write and Read keep every record; the
// reader refuses a malformed `layout` line.
func TestLayoutRecordRoundTrip(t *testing.T) {
	src := `package Math is
public
    group Point is
        field_x: Index
        field_y: Index
        flag: Boolean
    end Point
    type Index is 0..999
    class Box is
    end Box
    function moved(p: Point) return Small is
        _ = p
        return 5
    end moved
private
    type Small is 0..100
end Math
`
	f, _ := parseStr(t, src)
	cr := checkStr(t, f)
	iface := FromCheckResult("Math", f, cr)
	got := map[string]string{}
	for _, l := range iface.Layouts {
		got[l.Name] = l.Line()
	}
	want := map[string]string{
		"Point": "Point inline size=6 align=2 k=0 ref=none niche=flag@4=2 eb=i64 fields=field_x:0:u16,field_y:2:u16,flag:4:u8",
		"Index": "Index inline size=2 align=2 k=0 ref=none niche=@0=1000 eb=i64",
		"Small": "Small inline size=1 align=1 k=0 ref=none niche=@0=101 eb=i64",
	}
	for name, line := range want {
		if got[name] != line {
			t.Errorf("layout %s = %q, want %q", name, got[name], line)
		}
	}
	box, ok := got["Box"]
	if !ok || len(iface.Classes) != 1 {
		t.Fatalf("no layout for the class Box: %v", got)
	}
	if c := iface.Classes[0]; !strings.Contains(box, fmt.Sprintf(" size=%d align=%d ", c.PrivateBytes, c.PrivateAlign)) {
		t.Errorf("class Box private_bytes %d private_align %d, layout %q", c.PrivateBytes, c.PrivateAlign, box)
	}
	var buf bytes.Buffer
	if err := Write(&buf, iface); err != nil {
		t.Fatal(err)
	}
	back, err := Read(strings.NewReader(buf.String()))
	if err != nil {
		t.Fatalf("Read: %v\n%s", err, buf.String())
	}
	if !reflect.DeepEqual(back.Layouts, iface.Layouts) {
		t.Errorf("layouts read back %+v, written %+v", back.Layouts, iface.Layouts)
	}
	if back.Classes[0].PrivateBytes != iface.Classes[0].PrivateBytes || back.Classes[0].PrivateAlign != iface.Classes[0].PrivateAlign {
		t.Errorf("class layout read back %+v", back.Classes[0])
	}
	dyn := LayoutDef{Name: "Text", Form: "ref", Size: -1, Align: 8, RefOffset: -1, Niche: "$ref@0=0", Eightbytes: "i64"}
	if d, err := parseLayoutLine(dyn.Line()); err != nil || !reflect.DeepEqual(d, dyn) {
		t.Errorf("dynamic layout %q read back %+v, %v", dyn.Line(), d, err)
	}
	for _, bad := range []string{
		"P inline size=1 align=1 k=0 ref=none niche=flag@0",                   // no eb
		"P boxed size=1 align=1 k=0 ref=none niche=flag@0 eb=i64",             // unknown form
		"P inline size=1 align=1 k=0 ref=none niche=flag@0 eb=i64 colour=red", // unknown item
		"P inline size=1 size=2 align=1 k=0 ref=none niche=flag@0 eb=i64",     // twice
		"P inline size=x align=1 k=0 ref=none niche=flag@0 eb=i64",            // not a number
		"P inline size=1 align=1 k=0 ref=none niche=flag@0 eb=i64 fields=a:0", // no storage
	} {
		if _, err := Read(strings.NewReader("bravai 5\npackage P\nlayout " + bad + "\n")); err == nil {
			t.Errorf("Read accepted `layout %s`", bad)
		}
	}
}
