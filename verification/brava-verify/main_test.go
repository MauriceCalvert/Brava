package main

import (
	"os"
	"path/filepath"
	"strconv"
	"strings"
	"testing"

	"brava/verification/internal/headerparse"
)

// TestBuildLLVMArgsThreadsStdlibPath is the regression guard for
// finding #84: buildLLVM must include `--stdlib-path <path>` in
// bravac's argument list when stdlibPath is non-empty, so a
// compile-and-run test that depends on a fixture-local stdlib
// package can link as well as parse/check.
func TestBuildLLVMArgsThreadsStdlibPath(t *testing.T) {
	args := buildLLVMArgs("dir", "rt.obj", "out", "/path/to/fixture", "src.brava")
	if !containsAdjacent(args, "--stdlib-path", "/path/to/fixture") {
		t.Errorf("buildLLVMArgs did not thread --stdlib-path through to bravac: %v", args)
	}
	// The source path must remain the last positional argument so
	// bravac's argument parser sees it as the input file rather than
	// a flag value.
	if args[len(args)-1] != "src.brava" {
		t.Errorf("source must be last arg, got %q", args[len(args)-1])
	}
}

// TestBuildLLVMArgsNoStdlibPath confirms the omitted-stdlib path
// emits no --stdlib-path entry — the default invocation stays
// byte-identical to the pre-fix shape.
func TestBuildLLVMArgsNoStdlibPath(t *testing.T) {
	args := buildLLVMArgs("dir", "rt.obj", "out", "", "src.brava")
	for _, a := range args {
		if a == "--stdlib-path" {
			t.Errorf("--stdlib-path leaked when stdlibPath was empty: %v", args)
		}
	}
	if args[len(args)-1] != "src.brava" {
		t.Errorf("source must be last arg, got %q", args[len(args)-1])
	}
}

// TestBuildLLVMArgsCarriesCoreFlags is a smoke check that the
// known --out / --link / --runtime / --exe flags still appear in
// the argument list; without these bravac would not produce an
// .exe at all.
func TestBuildLLVMArgsCarriesCoreFlags(t *testing.T) {
	args := buildLLVMArgs("D:/tmp/dir", "D:/tmp/rt.obj", "myexe", "", "src.brava")
	joined := strings.Join(args, " ")
	for _, want := range []string{
		"--out D:/tmp/dir",
		"--link",
		"--runtime D:/tmp/rt.obj",
		"--exe myexe",
	} {
		if !strings.Contains(joined, want) {
			t.Errorf("buildLLVMArgs missing %q in: %s", want, joined)
		}
	}
}

func containsAdjacent(slice []string, a, b string) bool {
	for i := 0; i+1 < len(slice); i++ {
		if slice[i] == a && slice[i+1] == b {
			return true
		}
	}
	return false
}

// Finding #607: `@expect-diagnostic: CODE @ L:C` positions are checked.
func TestClassifyDiagnosticsPositions(t *testing.T) {
	emitted := []diag{{Code: "E_CONTRACT_MISSING", Line: 39, Col: 21}, {Code: "E_TYPE", Line: 5, Col: 3}}
	cases := []struct {
		name    string
		want    []diag
		outcome string
	}{
		{"right position", []diag{{"E_CONTRACT_MISSING", 39, 21}}, OutcomeCompiledFailExpected},
		{"code only", []diag{{"E_CONTRACT_MISSING", 0, 0}}, OutcomeCompiledFailExpected},
		{"line only", []diag{{"E_CONTRACT_MISSING", 39, 0}}, OutcomeCompiledFailExpected},
		{"wrong line", []diag{{"E_CONTRACT_MISSING", 38, 21}}, OutcomeCompiledFailWrongPos},
		{"wrong column", []diag{{"E_CONTRACT_MISSING", 39, 5}}, OutcomeCompiledFailWrongPos},
		{"wrong line, line only", []diag{{"E_CONTRACT_MISSING", 40, 0}}, OutcomeCompiledFailWrongPos},
		{"missing diagnostic", []diag{{"E_RANGE", 39, 21}}, OutcomeCompiledFailWrongDiag},
		{"missing code-only diagnostic", []diag{{"E_RANGE", 0, 0}}, OutcomeCompiledFailWrongDiag},
		{"second entry wrong", []diag{{"E_CONTRACT_MISSING", 39, 21}, {"E_TYPE", 5, 4}}, OutcomeCompiledFailWrongPos},
	}
	for _, c := range cases {
		var r testResult
		classifyDiagnostics(&r, c.want, emitted)
		if r.Outcome != c.outcome || r.Pass != (c.outcome == OutcomeCompiledFailExpected) {
			t.Errorf("%s: outcome=%s pass=%v, want %s (%s)", c.name, r.Outcome, r.Pass, c.outcome, r.Message)
		}
	}
}

// The `@ L:C` header form reaches the classifier with its position.
func TestParseExpectedDiagnosticsAtForm(t *testing.T) {
	h := &headerparse.Header{Directives: []headerparse.Directive{
		{Key: "expect-diagnostic", Value: "E_CONTRACT_MISSING @ 39:21"},
		{Key: "expect-diagnostic", Value: "E_TYPE at 5:3"},
		{Key: "expect-diagnostic", Value: "E_RANGE"},
	}}
	got := parseExpectedDiagnostics(h)
	want := []diag{{"E_CONTRACT_MISSING", 39, 21}, {"E_TYPE", 5, 3}, {"E_RANGE", 0, 0}}
	if len(got) != len(want) {
		t.Fatalf("got %+v", got)
	}
	for i := range want {
		if got[i] != want[i] {
			t.Errorf("entry %d: got %+v want %+v", i, got[i], want[i])
		}
	}
}

// bravac's real diagnostic line shape carries its position through.
func TestParseEmittedDiagnosticsPositions(t *testing.T) {
	stderr := `D:\x\neg.brava:19:1: error E_TYPE: unexpected token at top level: KW_MUTABLE
D:\x\neg.brava:3:7: error E0011: bad
D:\x\neg.brava:4:2: warning [W_FOO]: old spelling
`
	got := parseEmittedDiagnostics(stderr)
	want := []diag{{"E_TYPE", 19, 1}, {"E0011", 3, 7}}
	if len(got) < 2 || got[0] != want[0] || got[1] != want[1] {
		t.Fatalf("got %+v, want prefix %+v", got, want)
	}
}

// TestSingleAndLayerBuildSameCommand is the regression guard for
// finding #741: a fixture named relatively on --single must reach
// bravac with the same arguments a layer run (gatherTests, absolute
// paths) and the --incremental cache (same runOne) give it.
func TestSingleAndLayerBuildSameCommand(t *testing.T) {
	repo, err := filepath.Abs(filepath.Join("..", ".."))
	if err != nil {
		t.Fatal(err)
	}
	layerTests := gatherTests(repo, "core")
	if len(layerTests) == 0 {
		t.Fatalf("no core fixtures found under %s", repo)
	}
	wd, _ := os.Getwd()
	defer os.Chdir(wd)
	if err := os.Chdir(repo); err != nil {
		t.Fatal(err)
	}
	for _, layerPath := range layerTests[:10] {
		rel, err := filepath.Rel(repo, layerPath)
		if err != nil {
			t.Fatal(err)
		}
		singlePath := singleTestPath(rel)
		if singlePath != layerPath {
			t.Fatalf("--single %s resolves to %s, layer run uses %s", rel, singlePath, layerPath)
		}
		h, err := headerparse.ParseFile(layerPath)
		if err != nil {
			continue
		}
		profile, _ := h.First("profile")
		cte, _ := h.First("cte-step-limit")
		a := compileArgs(layerPath, profile, resolveStdlibPath(h, layerPath), cte, "")
		b := compileArgs(singlePath, profile, resolveStdlibPath(h, singlePath), cte, "")
		if strings.Join(a, "\x00") != strings.Join(b, "\x00") {
			t.Errorf("compile command differs:\n layer:  %v\n single: %v", a, b)
		}
		la := buildLLVMArgs("d", "rt.obj", "out", resolveStdlibPath(h, layerPath), layerPath)
		lb := buildLLVMArgs("d", "rt.obj", "out", resolveStdlibPath(h, singlePath), singlePath)
		if strings.Join(la, "\x00") != strings.Join(lb, "\x00") {
			t.Errorf("link command differs:\n layer:  %v\n single: %v", la, lb)
		}
	}
}

// R-16-CB-18: a fixture without a manifest builds with a callback count
// large enough for any of them; a fixture whose directory has a manifest is
// held to the manifest's own `callback_values`.
func TestBuildLLVMArgsCallbackValues(t *testing.T) {
	dir := t.TempDir()
	src := filepath.Join(dir, "run.brava")
	if err := os.WriteFile(src, []byte("function main() require none ensure none is\nend main\n"), 0o600); err != nil {
		t.Fatal(err)
	}
	joined := strings.Join(buildLLVMArgs("d", "rt.obj", "out", "", src), " ")
	if !strings.Contains(joined, "--callback-values "+strconv.Itoa(fixtureCallbackValues)) {
		t.Errorf("a fixture without a manifest builds without a callback count: %s", joined)
	}
	if err := os.WriteFile(filepath.Join(dir, "manifest.brava"), []byte("x"), 0o600); err != nil {
		t.Fatal(err)
	}
	joined = strings.Join(buildLLVMArgs("d", "rt.obj", "out", "", src), " ")
	if strings.Contains(joined, "--callback-values") {
		t.Errorf("a fixture with a manifest is given a callback count over the manifest's: %s", joined)
	}
}

// R-16-REGION-1: a program is elastic unless its manifest selects Static, so
// the harness declares no memory region for a fixture, with or without a
// manifest: the memory a fixture may take is its manifest's `memory_region`
// ceiling, else the memory-limit budget.
func TestBuildLLVMArgsMemoryRegion(t *testing.T) {
	dir := t.TempDir()
	src := filepath.Join(dir, "run.brava")
	if err := os.WriteFile(src, []byte("function main() require none ensure none is\nend main\n"), 0o600); err != nil {
		t.Fatal(err)
	}
	joined := strings.Join(buildLLVMArgs("d", "rt.obj", "out", "", src), " ")
	if strings.Contains(joined, "--memory-region") {
		t.Errorf("a fixture without a manifest is given a memory region: %s", joined)
	}
	if err := os.WriteFile(filepath.Join(dir, "manifest.brava"), []byte("x"), 0o600); err != nil {
		t.Fatal(err)
	}
	joined = strings.Join(buildLLVMArgs("d", "rt.obj", "out", "", src), " ")
	if strings.Contains(joined, "--memory-region") {
		t.Errorf("a fixture with a manifest is given a memory region over the manifest's: %s", joined)
	}
}

// R-16-REGION-1: a fixture of the fixed mode commits its manifest's region
// at start-up, so the operating system's cap holds it besides the budget.
func TestBackstopHoldsManifestRegion(t *testing.T) {
	dir := t.TempDir()
	src := filepath.Join(dir, "run.brava")
	if err := os.WriteFile(src, []byte("x"), 0o600); err != nil {
		t.Fatal(err)
	}
	if got := manifestMemoryRegion(src); got != 0 {
		t.Errorf("no manifest: region %d, want 0", got)
	}
	manifest := "MANIFEST: BuildManifest = BuildManifest(\n    target_triple = \"x\",\n    memory_region = 536_870_912)\n"
	if err := os.WriteFile(filepath.Join(dir, "manifest.brava"), []byte(manifest), 0o600); err != nil {
		t.Fatal(err)
	}
	if got := manifestMemoryRegion(src); got != 536870912 {
		t.Errorf("region %d, want 536870912", got)
	}
	limit := uint64(64 << 20)
	if got, want := backstopMemoryLimit(limit, 536870912), 4*limit+64<<20+536870912; got != want {
		t.Errorf("backstop %d, want %d", got, want)
	}
	if got, want := backstopMemoryLimit(limit, 0), 4*limit+64<<20; got != want {
		t.Errorf("backstop without a region %d, want %d", got, want)
	}
}

// TestImageHoldsNot: `#@expect-image-not` reads the linker's map beside the
// image. A symbol, or a variant of it (`.leaf`, `.nr`, a clone), in the map's
// text fails the fixture; a longer name it is a prefix of does not; a map
// that is missing, or that does not name `brava_main`, fails it too, so the
// check cannot pass for want of evidence.
func TestImageHoldsNot(t *testing.T) {
	dir := t.TempDir()
	exe := filepath.Join(dir, "out.exe")
	mapText := "  Address         Publics by Value              Rva+Base               Lib:Object\n\n" +
		" 0001:000000e0       brava_main                 00000001400010e0     out.exe.lto.obj\n" +
		" 0001:000001e0       brava_Math_sqrt.leaf       00000001400011e0     out.exe.lto.obj\n" +
		" 0001:000002e0       brava_Math_cosine          00000001400012e0     out.exe.lto.obj\n"
	header := func(want ...string) *headerparse.Header {
		h := &headerparse.Header{}
		for _, w := range want {
			h.Directives = append(h.Directives, headerparse.Directive{Key: "expect-image-not", Value: w})
		}
		return h
	}
	if got := imageHoldsNot(header(), exe); got != "" {
		t.Errorf("no directive: %q", got)
	}
	if got := imageHoldsNot(header("brava_Math_cos"), exe); !strings.Contains(got, "no linker map") {
		t.Errorf("no map: %q", got)
	}
	if err := os.WriteFile(strings.TrimSuffix(exe, ".exe")+".map", []byte(mapText), 0o644); err != nil {
		t.Fatal(err)
	}
	if got := imageHoldsNot(header("brava_Math_cos"), exe); got != "" {
		t.Errorf("a longer name is not the symbol: %q", got)
	}
	if got := imageHoldsNot(header("brava_Math_sqrt", "brava_Math_cos"), exe); !strings.Contains(got, "brava_Math_sqrt.leaf") {
		t.Errorf("a variant of the symbol is in the image: %q", got)
	}
	if err := os.WriteFile(strings.TrimSuffix(exe, ".exe")+".map", []byte("nothing\n"), 0o644); err != nil {
		t.Fatal(err)
	}
	if got := imageHoldsNot(header("brava_Math_cos"), exe); !strings.Contains(got, "does not name brava_main") {
		t.Errorf("a map without the entry: %q", got)
	}
}
