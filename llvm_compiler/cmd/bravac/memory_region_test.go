package main

import (
	"strings"
	"testing"

	pkgiface "bravac/pkg"
)

func TestMemoryRegionDeclared(t *testing.T) {
	if n := memoryRegion(nil); n != 0 {
		t.Errorf("no context: %d, want 0", n)
	}
	ctx := &compileContext{Manifest: &pkgiface.Manifest{MemoryRegion: 1 << 20}}
	if n := memoryRegion(ctx); n != 1<<20 {
		t.Errorf("manifest: %d, want %d", n, 1<<20)
	}
	ctx.flags.memoryRegion = 4096
	if n := memoryRegion(ctx); n != 4096 {
		t.Errorf("the flag wins over the manifest: %d, want 4096", n)
	}
	if n := memoryRegion(&compileContext{}); n != 0 {
		t.Errorf("no manifest, no flag: %d, want 0", n)
	}
}

// The memory mode follows memory_discipline (R-16-REGION-1): Static is the
// fixed mode, Unrestricted (and no manifest) the elastic one.
func TestMemoryRegionFixed(t *testing.T) {
	if memoryRegionFixed(nil) || memoryRegionFixed(&compileContext{}) {
		t.Errorf("no manifest is the elastic mode")
	}
	if memoryRegionFixed(&compileContext{Manifest: &pkgiface.Manifest{MemoryRegion: 1 << 20}}) {
		t.Errorf("Unrestricted is the elastic mode, whatever memory_region says")
	}
	if !memoryRegionFixed(&compileContext{Manifest: &pkgiface.Manifest{SteadyStateFunction: "run"}}) {
		t.Errorf("Static(steady_state_function) is the fixed mode")
	}
}

// R-16-REGION-2: a Static program without a region does not link; an
// Unrestricted one needs none, and a Static one that declares it does.
func TestCheckMemoryRegion(t *testing.T) {
	if err := checkMemoryRegion(nil); err != nil {
		t.Errorf("no context: %v", err)
	}
	if err := checkMemoryRegion(&compileContext{Manifest: &pkgiface.Manifest{}}); err != nil {
		t.Errorf("Unrestricted without a region: %v", err)
	}
	static := &compileContext{Manifest: &pkgiface.Manifest{SteadyStateFunction: "run"}}
	err := checkMemoryRegion(static)
	if err == nil || !strings.Contains(err.Error(), "E_MEMORY_REGION_UNDECLARED") || !strings.Contains(err.Error(), "memory_discipline") {
		t.Errorf("Static without a region: %v", err)
	}
	static.Manifest.MemoryRegion = 1 << 20
	if err := checkMemoryRegion(static); err != nil {
		t.Errorf("Static with the manifest's region: %v", err)
	}
	static.Manifest.MemoryRegion = 0
	static.flags.memoryRegion = 1 << 20
	if err := checkMemoryRegion(static); err != nil {
		t.Errorf("Static with -memory-region: %v", err)
	}
}

func TestMemoryRegionFragment(t *testing.T) {
	frag := memoryRegionFragment(33554432, true)
	if !strings.Contains(frag, "@brava_region_bytes = global i64 33554432") {
		t.Errorf("fragment lacks the size word:\n%s", frag)
	}
	if !strings.Contains(frag, "@brava_region_fixed = global i64 1") {
		t.Errorf("a fixed build's mode word is 1:\n%s", frag)
	}
	frag = memoryRegionFragment(0, false)
	if !strings.Contains(frag, "@brava_region_bytes = global i64 0") || !strings.Contains(frag, "@brava_region_fixed = global i64 0") {
		t.Errorf("an elastic build with no ceiling has both words 0:\n%s", frag)
	}
}

func TestMemoryRegionCacheKey(t *testing.T) {
	a := memoryRegionCacheKey("abc", 1<<20, false)
	b := memoryRegionCacheKey("abc", 2<<20, false)
	c := memoryRegionCacheKey("abc", 1<<20, true)
	if a == b || a == "abc" {
		t.Errorf("the region size must change the unit cache key: %q %q", a, b)
	}
	if a == c {
		t.Errorf("the mode must change the unit cache key")
	}
}
