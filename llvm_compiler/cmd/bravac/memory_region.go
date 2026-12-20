package main

import (
	"crypto/sha256"
	"encoding/hex"
	"fmt"
	"strconv"
)

// The hosted program's memory (R-16-REGION-1, #2700). The mode follows the
// manifest's `memory_discipline` (R-14-NOALLOC-1):
//
//   - Unrestricted (the default) is elastic: the runtime's allocator
//     (Runtime/RtRegion, Brava code) takes arenas from the operating system
//     on demand and gives idle ones back. No declaration is needed. The
//     manifest's `memory_region` (R-14-MANIFEST-25) or `-memory-region` is
//     an optional ceiling on the bytes the arenas hold together.
//   - Static(steady_state_function) is fixed: one region of the declared
//     bytes, requested at start-up, never grown or released.
//
// The link fragment defines two words the runtime reads with
// brava.link_word (the declared callback count, callback_table.go, is its
// precedent): `brava_region_bytes`, the declared size (0 when none), and
// `brava_region_fixed`, 1 for the fixed mode.
//
// A Static program has no elastic fallback: its link needs the region
// (E_MEMORY_REGION_UNDECLARED, R-16-REGION-2), and while its steady-state
// code runs the region is frozen (R-14-NOALLOC-10).
//
// Every link bravac makes is hosted today (Windows and Linux processes);
// an embedded image will reserve the region in its image instead.

// memoryRegion is the number of bytes of memory region the build declares:
// `-memory-region` when given, else the manifest's `memory_region`; 0 when
// neither declares one.
func memoryRegion(ctx *compileContext) int64 {
	if ctx == nil {
		return 0
	}
	if ctx.flags.memoryRegion > 0 {
		return ctx.flags.memoryRegion
	}
	if ctx.Manifest != nil {
		return ctx.Manifest.MemoryRegion
	}
	return 0
}

// memoryRegionFixed reports the fixed mode: the manifest selects the
// certified no-allocation profile, `memory_discipline =
// Static(steady_state_function = ...)`.
func memoryRegionFixed(ctx *compileContext) bool {
	return ctx != nil && ctx.Manifest != nil && ctx.Manifest.SteadyStateFunction != ""
}

// memoryRegionFragment is the part of the program's link fragment that
// defines the two words naming the program's memory: the declared bytes
// (0 when nothing is declared) and 1 for the fixed mode.
func memoryRegionFragment(n int64, fixed bool) string {
	f := 0
	if fixed {
		f = 1
	}
	return "\n; R-16-REGION-1 / R-14-MANIFEST-25: the declared bytes of the program's memory region and its mode\n" +
		fmt.Sprintf("@brava_region_bytes = global i64 %d, align 8\n", n) +
		fmt.Sprintf("@brava_region_fixed = global i64 %d, align 8\n", f)
}

// memoryRegionCacheKey folds the declared region and its mode into the
// program unit's cache hash: the unit's object defines the words, so a
// different declaration is a different object.
func memoryRegionCacheKey(srcSetHash string, n int64, fixed bool) string {
	sum := sha256.Sum256([]byte(srcSetHash + "|memory-region:" + strconv.FormatInt(n, 10) + "|fixed:" + strconv.FormatBool(fixed)))
	return hex.EncodeToString(sum[:])
}

// checkMemoryRegion is E_MEMORY_REGION_UNDECLARED (R-16-REGION-2): a program
// of the fixed mode (memory_discipline = Static) asks the operating system
// for one region at start-up, so the build declares its size. A program of
// the elastic mode declares nothing.
func checkMemoryRegion(ctx *compileContext) error {
	if !memoryRegionFixed(ctx) || memoryRegion(ctx) > 0 {
		return nil
	}
	return fmt.Errorf("link: the manifest's memory_discipline is Static, which needs a memory region: state the bytes the program asks the " +
		"operating system for at start-up in its manifest (memory_region, R-14-MANIFEST-25) or with -memory-region (R-16-REGION-2); " +
		"an Unrestricted program declares none [E_MEMORY_REGION_UNDECLARED]")
}
