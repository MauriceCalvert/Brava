package lower

import (
	"os"
	"path/filepath"
	"strings"
	"testing"
)

// W6 (docs/spec/design/rc_reliability.md section 3): the seal accepts bravac's own output
// and rejects a module it did not emit or one changed after emission.

const sealProbe = "; ModuleID = 'probe'\ndefine i64 @brava_probe(i64 %x) {\nentry:\n  ret i64 %x\n}\n"

func TestSealAccepts(t *testing.T) {
	if err := CheckSeal(SealModule(sealProbe)); err != nil {
		t.Fatalf("a sealed module is refused: %v", err)
	}
	// (a module without its last newline is sealed the same way)
	if err := CheckSeal(SealModule(strings.TrimSuffix(sealProbe, "\n"))); err != nil {
		t.Fatalf("a sealed module is refused: %v", err)
	}
}

func TestSealRejects(t *testing.T) {
	sealed := SealModule(sealProbe)
	for _, c := range []struct{ name, ll, want string }{
		{"a hand-written module", sealProbe, "no seal"},
		{"an empty module", "", "no seal"},
		{"a fragment spliced in after the seal", sealed + "define void @__chkstk() {\nentry:\n  ret void\n}\n", "no seal"},
		{"a fragment spliced in before the seal", strings.Replace(sealed, "define i64", "define void @f() {\nentry:\n  ret void\n}\ndefine i64", 1), "does not match"},
		{"an edited line", strings.Replace(sealed, "ret i64 %x", "ret i64 0", 1), "does not match"},
		{"a forged seal", sealProbe + sealPrefix + strings.Repeat("0", 64) + "\n", "does not match"},
	} {
		err := CheckSeal(c.ll)
		if err == nil {
			t.Errorf("%s: accepted", c.name)
			continue
		}
		if !strings.Contains(err.Error(), "W6") || !strings.Contains(err.Error(), c.want) {
			t.Errorf("%s: %v, want a W6 refusal (%s)", c.name, err, c.want)
		}
	}
}

// TestNoHandWrittenRuntime: the runtime's directory holds Brava source and
// the platform's import descriptions only: no hand-written `.ll` (only the
// modules rt.bat and rt_debug.bat generate and seal) and no patch step
// that would splice one in; both builds run the W6 check (D-RC-19, R11a).
func TestNoHandWrittenRuntime(t *testing.T) {
	dir := storeRuntimeDir(t)
	entries, err := os.ReadDir(dir)
	if err != nil {
		t.Fatal(err)
	}
	generated := map[string]bool{"runtime.ll": true, "runtime_debug.ll": true}
	for _, e := range entries {
		n := e.Name()
		if strings.EqualFold(filepath.Ext(n), ".ll") && !generated[strings.ToLower(n)] {
			t.Errorf("Runtime/%s: a hand-written .ll in the runtime (W6: the runtime is Brava source)", n)
		}
		if strings.EqualFold(filepath.Ext(n), ".ps1") {
			t.Errorf("Runtime/%s: a script in the runtime's directory (the patch step is gone with W6)", n)
		}
	}
	// the runtime's packages hold Brava source only
	pkgLL, err := filepath.Glob(filepath.Join(dir, "Rt*", "*.ll"))
	if err != nil {
		t.Fatal(err)
	}
	for _, f := range pkgLL {
		t.Errorf("%s: a hand-written .ll in the runtime (W6: the runtime is Brava source)", f)
	}
	// the runtime builder runs the W1/W2/W6 check on every module it
	// builds (the units' and the debug runtime's), and the scripts are its
	// wrappers, with no step of their own
	builder, err := os.ReadFile(filepath.Join(dir, "..", "cmd", "bravac", "rtbuild.go"))
	if err != nil {
		t.Fatal(err)
	}
	if n := strings.Count(string(builder), `"--store-check"`); n < 2 {
		t.Errorf("rtbuild.go runs the store check (bravac --store-check) %d times; the units and the debug runtime each need it", n)
	}
	for _, script := range []string{"rt.bat", "rt_debug.bat", "rt.sh", "rt_debug.sh"} {
		src, err := os.ReadFile(filepath.Join(dir, "..", script))
		if err != nil {
			t.Fatal(err)
		}
		s := string(src)
		if !strings.Contains(s, "--build-runtime") {
			t.Errorf("%s does not build through the runtime builder (bravac --build-runtime)", script)
		}
		if strings.Contains(strings.ToLower(s), "patch_runtime") || strings.Contains(s, "FragPath") {
			t.Errorf("%s still splices a fragment into the runtime's module", script)
		}
	}
}
