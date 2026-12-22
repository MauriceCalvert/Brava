package main

import (
	"os"
	"path/filepath"
	"strings"
	"testing"
	"time"
)

// withCoreSeed turns the Core seed on for one test, in a directory of its own.
func withCoreSeed(t *testing.T) {
	t.Helper()
	oldRoot, oldBase := coreSeedRoot, coreSeedBase
	coreSeedRoot, coreSeedBase = t.TempDir(), "base"
	t.Cleanup(func() { coreSeedRoot, coreSeedBase = oldRoot, oldBase })
}

func writeFixture(t *testing.T, dir, name, text string) string {
	t.Helper()
	p := filepath.Join(dir, name)
	if err := os.MkdirAll(filepath.Dir(p), 0o755); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(p, []byte(text), 0o644); err != nil {
		t.Fatal(err)
	}
	return p
}

// TestCoreSeedEligible: a fixture uses the seed only when every library its
// build can load is the standard one.
func TestCoreSeedEligible(t *testing.T) {
	withCoreSeed(t)
	plain := writeFixture(t, t.TempDir(), "pos.brava", "#@mode: compile-and-run\n")
	if !coreSeedEligible(plain, "") {
		t.Errorf("a fixture alone in its directory: want eligible")
	}
	if coreSeedEligible(plain, "/x/lib") {
		t.Errorf("a fixture with #@stdlib-path: want not eligible")
	}

	withPackage := t.TempDir()
	p := writeFixture(t, withPackage, "pos.brava", "#@mode: compile-and-run\n")
	if err := os.MkdirAll(filepath.Join(withPackage, "Shapes"), 0o755); err != nil {
		t.Fatal(err)
	}
	if coreSeedEligible(p, "") {
		t.Errorf("a source directory holding a package directory: want not eligible")
	}
	// a lowercase directory cannot be named by a `use`
	lower := t.TempDir()
	p = writeFixture(t, lower, "pos.brava", "#@mode: compile-and-run\n")
	if err := os.MkdirAll(filepath.Join(lower, "assets"), 0o755); err != nil {
		t.Fatal(err)
	}
	if !coreSeedEligible(p, "") {
		t.Errorf("a source directory holding only lowercase directories: want eligible")
	}

	roots := t.TempDir()
	p = writeFixture(t, roots, "pos.brava", "#@mode: compile-and-run\n")
	writeFixture(t, roots, "manifest.brava", "manifest M\n  roots = Set(\"../lib\")\n")
	if coreSeedEligible(p, "") {
		t.Errorf("a manifest naming library roots: want not eligible")
	}
	noRoots := t.TempDir()
	p = writeFixture(t, noRoots, "pos.brava", "#@mode: compile-and-run\n")
	writeFixture(t, noRoots, "manifest.brava", "manifest M\n  workers = 2\n")
	if !coreSeedEligible(p, "") {
		t.Errorf("a manifest without library roots: want eligible")
	}

	pkgDir := writeFixture(t, t.TempDir(), "p.brava", "#@mode: compile-and-run\n#@package-dir: true\n")
	if coreSeedEligible(pkgDir, "") {
		t.Errorf("a directory-form program: want not eligible")
	}

	coreSeedRoot = ""
	if coreSeedEligible(plain, "") || newCoreSeed(plain, "", "", false, nil) != nil {
		t.Errorf("with the seed off: want not eligible and no seed")
	}
}

// TestCoreSeedNames: what reaches the Core units names the seed directory.
func TestCoreSeedNames(t *testing.T) {
	withCoreSeed(t)
	dir := t.TempDir()
	p := writeFixture(t, dir, "pos.brava", "#@mode: compile-and-run\n")
	base := newCoreSeed(p, "", "", false, nil).dir
	if same := newCoreSeed(p, "", "", false, nil).dir; same != base {
		t.Errorf("the same fixture twice: %s and %s", base, same)
	}
	for name, other := range map[string]*coreSeed{
		"the proof header": newCoreSeed(p, "", "off", false, nil),
		"the guarded heap": newCoreSeed(p, "", "", true, nil),
		"an extra flag":    newCoreSeed(p, "", "", false, []string{"--sched-seed", "3"}),
	} {
		if other.dir == base {
			t.Errorf("a different %s shares the seed directory", name)
		}
	}
	withManifest := t.TempDir()
	q := writeFixture(t, withManifest, "pos.brava", "#@mode: compile-and-run\n")
	writeFixture(t, withManifest, "manifest.brava", "manifest M\n  workers = 2\n")
	if newCoreSeed(q, "", "", false, nil).dir == base {
		t.Errorf("a fixture with a manifest shares the seed directory of one without")
	}
}

// TestCoreSeedRoundTrip: a build's units go into the seed once it has
// succeeded, the next build starts with them, a unit that changed replaces
// the old one, and a unit without its record is not published.
func TestCoreSeedRoundTrip(t *testing.T) {
	withCoreSeed(t)
	p := writeFixture(t, t.TempDir(), "pos.brava", "#@mode: compile-and-run\n")
	seed := newCoreSeed(p, "", "", false, nil)

	first := t.TempDir()
	stdlib := filepath.Join(first, "stdlib")
	writeFixture(t, stdlib, "io.bc", "bc1")
	writeFixture(t, stdlib, "io.bravai", "iface1")
	writeFixture(t, stdlib, "io.bravai.deps", "deps1")
	writeFixture(t, stdlib, "broken.bc", "no record")
	seed.seedInto(first) // nothing seeded yet
	seed.publish(first)
	if _, err := os.Stat(filepath.Join(seed.dir, "broken.bc")); err == nil {
		t.Errorf("a unit without its record was published")
	}

	// a publication that died leaves a file it was still writing
	writeFixture(t, seed.dir, "io.bc.new", "half")
	second := t.TempDir()
	seed.seedInto(second)
	if _, err := os.Stat(filepath.Join(second, "stdlib", "io.bc.new")); err == nil {
		t.Errorf("a half-written file reached a build")
	}
	for name, want := range map[string]string{"io.bc": "bc1", "io.bravai": "iface1", "io.bravai.deps": "deps1"} {
		got, err := os.ReadFile(filepath.Join(second, "stdlib", name))
		if err != nil || string(got) != want {
			t.Errorf("seeded %s = %q, %v; want %q", name, got, err, want)
		}
	}
	if _, err := os.Stat(filepath.Join(second, "stdlib", "broken.bc")); err == nil {
		t.Errorf("an unpublished unit reached the next build")
	}

	// a build that recompiled io (a changed source) replaces the seed's unit
	writeFixture(t, filepath.Join(second, "stdlib"), "io.bc", "bc2")
	writeFixture(t, filepath.Join(second, "stdlib"), "io.bravai.deps", "deps2")
	seed.publish(second)
	third := t.TempDir()
	seed.seedInto(third)
	if got, _ := os.ReadFile(filepath.Join(third, "stdlib", "io.bc")); string(got) != "bc2" {
		t.Errorf("after the unit changed the seed holds %q; want bc2", got)
	}
	var none *coreSeed
	none.seedInto(t.TempDir()) // a fixture with no seed: nothing happens
	none.publish(t.TempDir())
}

// TestPruneSeeds: the newest seed directories stay, the older go.
func TestPruneSeeds(t *testing.T) {
	dir := t.TempDir()
	now := time.Now()
	for i, name := range []string{"a", "b", "c", "d"} {
		p := filepath.Join(dir, name)
		if err := os.Mkdir(p, 0o755); err != nil {
			t.Fatal(err)
		}
		when := now.Add(time.Duration(i-10) * time.Hour) // a is the oldest
		if err := os.Chtimes(p, when, when); err != nil {
			t.Fatal(err)
		}
	}
	pruneSeeds(dir, 2)
	for name, want := range map[string]bool{"a": false, "b": false, "c": true, "d": true} {
		_, err := os.Stat(filepath.Join(dir, name))
		if (err == nil) != want {
			t.Errorf("seed %s kept = %v; want %v", name, err == nil, want)
		}
	}
	pruneSeeds(dir, 5)
	if _, err := os.Stat(filepath.Join(dir, "c")); err != nil {
		t.Errorf("below the limit nothing is pruned: %v", err)
	}
}

// TestFrontEndSummary: the end-of-run line reports what the shortcuts did.
func TestFrontEndSummary(t *testing.T) {
	coreSeeds.builds.Store(0)
	coreSeeds.copied.Store(0)
	coreSeeds.published.Store(0)
	if got := frontEndSummary(); got != "" {
		t.Fatalf("no shortcut ran: got %q", got)
	}
	separateCompiles.clean.Add(3)
	separateCompiles.judged.Add(1)
	seededCompiles.tried.Add(2)
	seededCompiles.clean.Add(1)
	coreSeeds.builds.Add(4)
	t.Cleanup(func() {
		separateCompiles.clean.Store(0)
		separateCompiles.judged.Store(0)
		seededCompiles.tried.Store(0)
		seededCompiles.clean.Store(0)
		coreSeeds.builds.Store(0)
	})
	got := frontEndSummary()
	for _, want := range []string{"3 run fixtures built first", "1 judged", "2 compile-only", "1 clean", "1 re-compiled", "4 builds seeded"} {
		if !strings.Contains(got, want) {
			t.Errorf("summary %q lacks %q", got, want)
		}
	}
}
