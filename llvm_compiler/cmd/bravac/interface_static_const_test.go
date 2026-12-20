package main

import (
	"os"
	"path/filepath"
	"strings"
	"testing"
)

// cfgSource: a package with public types, a group and static constants (a
// computed List, a group, a Set, a Map) — what a consumer reads from its
// interface (finding #1090, item B).
const cfgSource = `package CfgK is

public

type Small is 0..255
type Color is (Red, Green, Blue)

group Entry is
    year: Small
    tag: String
    shade: Color
end Entry

function build() return List(Small) require none ensure none is
    return List(4, 5, 6)
end build

function twice(x: Small) return Small require x <= 100 ensure none is
    return Small(x * 2)
end twice

TABLE: List(Small) = build()
FIRST: Entry = Entry(year = 9, tag = "first""q", shade = Color.Green)
NAMES: Map(String, Small) = Map("a" = 1, "b" = 2)
IDS: Set(Small) = Set(3, 1, 2)
NESTED: List(Set(Small)) = List(Set(2, 1), Set(3))
LIMIT: Small = twice(50)

end CfgK
`

const cfgConsumer = `use CfgK

function main() require none ensure none is
    a_v: CfgK.Small = CfgK.TABLE[2]
    b_v: CfgK.Small = CfgK.FIRST.year
    c_v: String = CfgK.FIRST.tag
    e_v: Count = count(CfgK.IDS)
    f_v: Count = count(CfgK.NAMES)
    g_v: CfgK.Color = CfgK.FIRST.shade
    h_v: Count = count(CfgK.NESTED[1])
    _ = h_v
    _ = a_v
    _ = b_v
    _ = c_v
    _ = e_v
    _ = f_v
    _ = g_v
end main
`

func cfgSetup(t *testing.T, pkgText string) (root, src, out string) {
	t.Helper()
	dir := t.TempDir()
	root = filepath.Join(dir, "lib")
	if err := os.MkdirAll(filepath.Join(root, "CfgK"), 0o755); err != nil {
		t.Fatal(err)
	}
	writeFile(t, filepath.Join(root, "CfgK", "cfg_k.brava"), pkgText)
	src = filepath.Join(dir, "uses_cfg.brava")
	writeFile(t, src, cfgConsumer)
	return root, src, filepath.Join(dir, "out")
}

func cfgCompile(root, src, out string) error {
	fake := &fakeRunner{succeed: map[string]bool{"opt": true, "llc": true}, produceOutput: true}
	return compile(src, flags{out: out, stdlibPath: root, prove: false, runner: fake.run, optPath: "opt", llcPath: "llc"})
}

// TestInterfaceUnitCarriesStaticConstants — finding #1090, item B. The
// first build writes the interface: the public types and the group as
// source text, each constant as `static NAME sha256:DIGEST = LITERAL`. The
// second reads the package from it (its .ll is not recreated) and the
// consumer reads every constant as a static global: no call of the
// package's `build` and no allocation at the read. A tampered literal (the
// rebuilt value's digest differs) sends the unit back to its source.
func TestInterfaceUnitCarriesStaticConstants(t *testing.T) {
	root, src, out := cfgSetup(t, cfgSource)
	if err := cfgCompile(root, src, out); err != nil {
		t.Fatalf("first compile: %v", err)
	}
	bravai := filepath.Join(out, "stdlib", "cfg_k.bravai")
	b, err := os.ReadFile(bravai)
	if err != nil {
		t.Fatal(err)
	}
	text := string(b)
	for _, want := range []string{"| type Small is 0..255", "| group Entry is", "static TABLE sha256:",
		"= List(4, 5, 6)", `= Entry(year = 9, tag = "first""q", shade = Color.Green)`,
		`= Map("a" = 1, "b" = 2)`, "= Set(1, 2, 3)", "= List(Set(1, 2), Set(3))", "static LIMIT sha256:", "= 100"} {
		if !strings.Contains(text, want) {
			t.Errorf("interface lacks %q:\n%s", want, text)
		}
	}
	fromSource, err := os.ReadFile(filepath.Join(out, "uses_cfg.ll"))
	if err != nil {
		t.Fatal(err)
	}
	ll := filepath.Join(out, "stdlib", "cfg_k.ll")
	if err := os.Remove(ll); err != nil {
		t.Fatal(err)
	}
	if err := os.Remove(filepath.Join(out, "uses_cfg.ll")); err != nil {
		t.Fatal(err)
	}
	if err := cfgCompile(root, src, out); err != nil {
		t.Fatalf("second compile: %v", err)
	}
	// layout agreement: the consumer's static globals (headers, descriptors,
	// field slots, strings) are the same text whether the package was read
	// from its source or from its interface
	fromIface, err := os.ReadFile(filepath.Join(out, "uses_cfg.ll"))
	if err != nil {
		t.Fatal(err)
	}
	staticLines := func(ll []byte) string {
		var keep []string
		for _, l := range strings.Split(string(ll), "\n") {
			if strings.HasPrefix(l, "@.cst.") || strings.HasPrefix(l, "@.str") || strings.HasPrefix(l, "@brava_desc") {
				keep = append(keep, l)
			}
		}
		return strings.Join(keep, "\n")
	}
	if dir := os.Getenv("BRAVA_TEST_DUMP"); dir != "" {
		_ = os.WriteFile(filepath.Join(dir, "src.ll"), []byte(staticLines(fromSource)), 0o644)
		_ = os.WriteFile(filepath.Join(dir, "iface.ll"), []byte(staticLines(fromIface)), 0o644)
	}
	if a, b := staticLines(fromSource), staticLines(fromIface); a == "" || a != b {
		t.Errorf("static globals differ between the source and the interface read:\nsource:\n%s\ninterface:\n%s", a, b)
	}
	if _, err := os.Stat(ll); !os.IsNotExist(err) {
		t.Fatalf("cfg_k.ll was recreated: the package was compiled from source, not read from its interface (%v)", err)
	}
	mainLL, err := os.ReadFile(filepath.Join(out, "uses_cfg.ll"))
	if err != nil {
		t.Fatal(err)
	}
	if n := strings.Count(string(mainLL), "@.cst."); n < 4 {
		t.Errorf("the consumer holds %d static globals, want the constants' (IR:\n%s)", n, mainLL)
	}
	if strings.Contains(string(mainLL), "call ptr @brava_CfgK_build") || strings.Contains(string(mainLL), "call i64 @brava_CfgK_twice") {
		t.Errorf("the consumer evaluates a constant's initialiser at its read")
	}

	// a tampered literal: the digest of the rebuilt value differs
	tampered := strings.Replace(text, "= List(4, 5, 6)", "= List(4, 5, 7)", 1)
	if tampered == text {
		t.Fatal("no literal to tamper with")
	}
	if err := os.WriteFile(bravai, []byte(tampered), 0o644); err != nil {
		t.Fatal(err)
	}
	if err := cfgCompile(root, src, out); err != nil {
		t.Fatalf("third compile: %v", err)
	}
	if _, err := os.Stat(ll); err != nil {
		t.Errorf("a tampered literal was read from the interface (cfg_k.ll not recreated: %v)", err)
	}
}

// TestConstantWithoutStaticValueIsRefused — every package constant is
// evaluated at compile time and held as static data (R-12-CONST-11): a
// constant the evaluator does not model (a String interpolating a real) is
// the compile error E_CTE_UNSUPPORTED, so no unit is read from source for
// want of a static value.
func TestConstantWithoutStaticValueIsRefused(t *testing.T) {
	text := strings.Replace(cfgSource, "LIMIT: Small = twice(50)",
		"LIMIT: Small = twice(50)\nLABEL: String = f\"{1.5}\"", 1)
	root, src, out := cfgSetup(t, text)
	err := cfgCompile(root, src, out)
	if err == nil || !strings.Contains(err.Error(), "E_CTE_UNSUPPORTED") {
		t.Fatalf("a constant outside the evaluator's model compiled (want E_CTE_UNSUPPORTED): %v", err)
	}
}
