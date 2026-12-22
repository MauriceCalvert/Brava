package oir

import (
	"encoding/json"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"testing"
)

// countedExe locates the Lean validator's executable, a build product of the
// Lean toolchain (`lake build counted` in lean/featherweight): a host without
// that toolchain has nothing to compare with and skips; a host that has it
// and no product fails, naming the build step (BL-4, #3382).
func countedExe(t *testing.T) string {
	t.Helper()
	if p := os.Getenv("COUNTED_EXE"); p != "" {
		return p
	}
	if _, err := exec.LookPath("lake"); err != nil {
		t.Skip("the Lean toolchain (lake) is not installed on this host")
	}
	p, _ := filepath.Abs("../../lean/featherweight/.lake/build/bin/counted.exe")
	if _, err := os.Stat(p); err != nil {
		t.Fatalf("counted.exe is not built: run `lake build counted` in lean/featherweight (or set COUNTED_EXE): %v", err)
	}
	return p
}

func leanVerdict(t *testing.T, exe string, prog []byte) string {
	t.Helper()
	f := filepath.Join(t.TempDir(), "p.json")
	if err := os.WriteFile(f, prog, 0o644); err != nil {
		t.Fatal(err)
	}
	out, _ := exec.Command(exe, "check", f).CombinedOutput()
	s := strings.TrimSpace(string(out))
	if strings.HasPrefix(s, "accepted") {
		return "accepted"
	}
	if strings.HasPrefix(s, "rejected") {
		return "rejected"
	}
	t.Fatalf("counted check: unexpected output %q", s)
	return ""
}

// TestExportShape: the export is well-formed JSON with the fields of
// Lean's derived encoding of Counted.Prog.
func TestExportShape(t *testing.T) {
	u := testUnit()
	f := complete(t, loop())
	data, err := ExportProgram(u, f)
	if err != nil {
		t.Fatal(err)
	}
	var prog map[string]any
	if err := json.Unmarshal(data, &prog); err != nil {
		t.Fatal(err)
	}
	for _, k := range []string{"descs", "lits", "fns", "main", "panicKind"} {
		if _, ok := prog[k]; !ok {
			t.Errorf("no %q in the export", k)
		}
	}
	// a linear function is outside the fragment
	b := newFB("lin")
	h := b.v("h", kLin)
	b.add(op("open", []int{h}))
	b.add(&Instr{Op: IDrop, Args: []Arg{{h, Consume}}})
	b.term(Term{Tag: TRet})
	if _, err := ExportProgram(u, b.f); err == nil {
		t.Error("a function with a Releasable variable was exported")
	}
}

// TestW4Agreement: the Go validator and the proved Lean validator agree on
// the hand-built functions and on every mutant of them (W4 of
// docs/spec/design/rc_reliability.md 3; the corpus run is workflow/tools/oir_p4/w4.py).
func TestW4Agreement(t *testing.T) {
	exe := countedExe(t)
	u := testUnit()
	var fs []*Func
	for _, mk := range []func() *Func{straight, loop, loan} {
		fs = append(fs, complete(t, mk()))
	}
	data, n, outside := ExportLean(u, fs, 50)
	if n != len(fs)-1 || outside["scalar-loan-param"] != 1 { // loan() has a scalar loan
		t.Fatalf("exported %d of %d (outside: %v)", n, len(fs), outside)
	}
	var cases []ExportCase
	if err := json.Unmarshal(data, &cases); err != nil {
		t.Fatal(err)
	}
	agree, rejected := 0, 0
	for _, c := range cases {
		lv := leanVerdict(t, exe, c.Prog)
		if lv != c.Go {
			t.Errorf("%s: Go %s, Lean %s", c.Name, c.Go, lv)
			continue
		}
		agree++
		if lv == "rejected" {
			rejected++
		}
	}
	t.Logf("W4: %d cases agree (%d rejected by both)", agree, rejected)
	if rejected == 0 {
		t.Error("no mutant was rejected: the test proves nothing")
	}
}
