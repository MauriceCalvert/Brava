package main

import (
	"os"
	"path/filepath"
	"strings"
	"testing"
)

// TestProofCacheReusesUnitProof (docs/implement/runtime_units_plan.md step
// 5): a used unit compiled from source (here a -g build, which never reads
// a unit from its interface) is proven once; a second build reads its proof
// from <stem>.proof. A changed contract in a package it uses changes its
// key: both units are proven again.
func TestProofCacheReusesUnitProof(t *testing.T) {
	root, src, out := stepsSetup(t)
	var runs []string
	proofRunHook = func(stem string) { runs = append(runs, stem) }
	defer func() { proofRunHook = nil }()
	build := func() []string {
		t.Helper()
		runs = nil
		fake := &fakeRunner{succeed: map[string]bool{"opt": true, "llc": true}, produceOutput: true}
		if err := compile(src, flags{out: out, stdlibPath: root, prove: true, proveStdlib: true, debugInfo: true,
			runner: fake.run, optPath: "opt", llcPath: "llc"}); err != nil {
			t.Fatalf("compile: %v", err)
		}
		return append([]string(nil), runs...)
	}
	has := func(stems []string, want string) bool {
		for _, s := range stems {
			if s == want {
				return true
			}
		}
		return false
	}
	first := build()
	if !has(first, "steps") || !has(first, "unit") {
		t.Fatalf("first build proved %v; want steps and unit", first)
	}
	for _, stem := range []string{"steps", "unit"} {
		if _, err := os.Stat(filepath.Join(out, "stdlib", stem+".proof")); err != nil {
			t.Fatalf("no proof cache for %s: %v", stem, err)
		}
	}
	if second := build(); has(second, "steps") || has(second, "unit") {
		t.Fatalf("second build proved %v again; want both read from the cache", second)
	}
	unit := filepath.Join(root, "Unit", "unit.brava")
	data, err := os.ReadFile(unit)
	if err != nil {
		t.Fatal(err)
	}
	changed := strings.Replace(string(data), "ensure one'result == 1", "ensure one'result == 2 - 1", 1)
	if changed == string(data) {
		t.Fatal("the Unit source has no contract to change")
	}
	writeFile(t, unit, changed)
	if third := build(); !has(third, "unit") || !has(third, "steps") {
		t.Fatalf("after Unit's contract changed the build proved %v; want unit and steps", third)
	}
}
