package main

import (
	"os"
	"path/filepath"
	"strings"
	"testing"

	"bravac/lower"
)

// TestLinkRefusesHandWrittenModule (W6, docs/spec/design/rc_reliability.md section 3): the
// link checks the module behind every object it links; an object compiled
// from a hand-written `.ll`, from a sealed module changed afterwards, or with
// no module beside it is refused, and sealed modules are linked.
func TestLinkRefusesHandWrittenModule(t *testing.T) {
	dir := t.TempDir()
	mod := "define i64 @brava_probe(i64 %x) {\nentry:\n  ret i64 %x\n}\n"
	write := func(name, text string) string {
		p := filepath.Join(dir, name)
		if err := os.WriteFile(p, []byte(text), 0o644); err != nil {
			t.Fatal(err)
		}
		return p
	}
	user := write("user.obj", "")
	write("user.ll", lower.SealModule(mod))
	rt := write("runtime.obj", "")
	ctx := &compileContext{}
	f := flags{runtime: rt}
	cases := []struct {
		name, runtimeLL, want string
	}{
		{"a sealed runtime module", lower.SealModule(mod), ""},
		{"a hand-written runtime module", mod, "no seal"},
		{"a fragment spliced into the runtime module", lower.SealModule(mod) + "define void @__chkstk() {\nentry:\n  ret void\n}\n", "no seal"},
		{"an edited runtime module", strings.Replace(lower.SealModule(mod), "ret i64 %x", "ret i64 0", 1), "does not match"},
	}
	for _, c := range cases {
		write("runtime.ll", c.runtimeLL)
		err := verifyLinkSeals(&compiledFile{bcPath: user}, ctx, f)
		switch {
		case c.want == "" && err != nil:
			t.Errorf("%s: refused: %v", c.name, err)
		case c.want != "" && (err == nil || !strings.Contains(err.Error(), "W6") || !strings.Contains(err.Error(), c.want)):
			t.Errorf("%s: %v, want a W6 refusal (%s)", c.name, err, c.want)
		}
	}
	// an object with no module beside it
	if err := os.Remove(filepath.Join(dir, "runtime.ll")); err != nil {
		t.Fatal(err)
	}
	if err := verifyLinkSeals(&compiledFile{bcPath: user}, ctx, f); err == nil || !strings.Contains(err.Error(), "W6") {
		t.Errorf("an object with no module beside it: %v", err)
	}
}

// sealBeside writes the sealed module a fake object of a driver test was
// compiled from, beside it (the link's W6 check reads it).
func sealBeside(t *testing.T, obj string) {
	t.Helper()
	ll := strings.TrimSuffix(obj, filepath.Ext(obj)) + ".ll"
	if err := os.MkdirAll(filepath.Dir(ll), 0o755); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(ll, []byte(lower.SealModule("; a test module\n")), 0o644); err != nil {
		t.Fatal(err)
	}
	if filepath.Ext(obj) == ".obj" {
		// a runtime object: its LTO bitcode beside it (runtimeBitcode)
		if err := os.WriteFile(runtimeBitcode(obj), nil, 0o644); err != nil {
			t.Fatal(err)
		}
	}
}
