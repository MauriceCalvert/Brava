package lower

import (
	"os"
	"path/filepath"
	"strings"
	"testing"
)

// TestRuntimeExternsMatchBrava verifies that every @brava_rt_* entry
// in the runtimeExterns table has a corresponding definition in a
// hand-written runtime source: the per-concern .brava files in the
// post-09 runtime/ package directory, plus runtime_panic.ll.
//
// The runtime is not pure Brava. The panic save/restore/resume path and
// the suppressed-record machinery (finding #43 M2/M6/M6b) are hand-rolled
// LLVM IR in runtime_panic.ll, which rt.bat appends to the bravac-emitted
// runtime.ll (see runtime/patch_runtime_ll.ps1) so their @brava_rt_*
// symbols land in runtime.obj. Those five —
// panic_save_state / panic_restore_state / panic_resume /
// panic_record_suppressed / panic_suppressed_count — have no .brava body,
// so the corpus must include the .ll fragment too or the check reports
// false positives (finding #225). Generated artefacts (runtime.ll/.bc/.obj)
// are deliberately excluded: scanning them would make the check vacuous.
func TestRuntimeExternsMatchBrava(t *testing.T) {
	rt := runtimeDir(t)
	var src strings.Builder
	for _, f := range runtimeGlob(t, rt, "*.brava") {
		src.WriteString(readFileStr(t, f))
		src.WriteString("\n")
	}
	// Hand-written IR fragment: rt.bat appends this to runtime.ll, so its
	// definitions are part of the runtime exactly as the .brava bodies are.
	for _, name := range []string{"runtime_panic.ll"} {
		if frag := filepath.Join(rt, name); fileExists(frag) {
			src.WriteString(readFileStr(t, frag))
			src.WriteString("\n")
		}
	}
	corpus := src.String()

	for name := range runtimeExterns {
		if !strings.HasPrefix(name, "@brava_rt_") {
			continue
		}
		// Strip the @brava_rt_ prefix to get the bare function name.
		bare := strings.TrimPrefix(name, "@brava_rt_")
		if !strings.Contains(corpus, bare) {
			t.Errorf("runtimeExterns has %s but runtime/*.brava has no matching function", name)
		}
	}
}

// TestFieldSetPanicsOnNoSlot guards finding #267: field_set must not
// silently return when its slot search finds neither a matching name
// nor an empty (null name_ptr) triple — that was a dropped write with
// no panic and no grow, the wrong failure mode for §0 ("every
// operation produces a defined value or panics"). The obj_new backing
// is an O(n) prototype sized to field_count with no grow path, so the
// fall-through case panics AllocationFailure rather than dropping the
// store. This is a defense-in-depth runtime-kernel property: the
// lowerer sizes obj_new to the field count and class fields are
// immutable, so well-typed source does not reach the overflow, and
// there is no compile-and-run fixture that can trigger it from clean
// source. The assertion therefore pins the kernel source: the
// field_set body must end in a panic call, with no reachable silent
// `return` after the slot loop. Asserting runtime-source structure
// mirrors TestRuntimeExternsMatchBrava above.
func TestFieldSetPanicsOnNoSlot(t *testing.T) {
	rt := runtimeDir(t)
	src := readFileStr(t, runtimeFile(t, rt, "collections.brava"))

	// Carve out the field_set function body.
	const open = "function field_set("
	start := strings.Index(src, open)
	if start < 0 {
		t.Fatalf("field_set not found in collections.brava")
	}
	end := strings.Index(src[start:], "end field_set")
	if end < 0 {
		t.Fatalf("end field_set not found")
	}
	body := src[start : start+end]

	// The fall-through (no matching name, no empty slot) must panic,
	// not silently return. panic_allocation_failure is the
	// AllocationFailure kind the no-slot/full condition raises.
	if !strings.Contains(body, "panic_allocation_failure()") {
		t.Errorf("field_set must panic on no-slot fall-through (finding #267), "+
			"but no panic_allocation_failure() call is present:\n%s", body)
	}

	// Guard against a silent terminal: the only `return` in field_set
	// is the in-slot early return inside the loop; the loop must be
	// followed by the panic, not by a bare `return` / fall-off.
	loopEnd := strings.LastIndex(body, "end for")
	if loopEnd < 0 {
		t.Fatalf("field_set loop (end for) not found:\n%s", body)
	}
	tail := body[loopEnd:]
	if strings.Contains(tail, "return") {
		t.Errorf("field_set must not silently `return` after the slot loop "+
			"(finding #267 — that is the dropped write):\n%s", tail)
	}
	if !strings.Contains(tail, "panic_allocation_failure()") {
		t.Errorf("the slot loop must be followed by panic_allocation_failure() "+
			"(finding #267):\n%s", tail)
	}
}

// runtimeDir walks up from the test's working directory to locate
// llvm_compiler/runtime.
func runtimeDir(t *testing.T) string {
	t.Helper()
	dir, err := os.Getwd()
	if err != nil {
		t.Fatalf("getwd: %v", err)
	}
	for i := 0; i < 6; i++ {
		for _, name := range []string{"runtime", "Runtime"} {
			rt := filepath.Join(dir, name)
			if st, err := os.Stat(filepath.Join(rt, "runtime.brava")); err == nil && !st.IsDir() {
				return rt
			}
		}
		parent := filepath.Dir(dir)
		if parent == dir {
			break
		}
		dir = parent
	}
	t.Fatalf("runtime directory not found (need runtime/kernel32.brava)")
	return ""
}

func readFileStr(t *testing.T, path string) string {
	t.Helper()
	b, err := os.ReadFile(path)
	if err != nil {
		t.Fatalf("read %s: %v", path, err)
	}
	return string(b)
}

func fileExists(path string) bool {
	st, err := os.Stat(path)
	return err == nil && !st.IsDir()
}

// TestDebugHeapTransformShapeStable guards the -debug-heap runtime build
// (BRIEF 2026-87). the runtime builder (cmd/bravac/rtbuild.go, assembleDebugRuntime)
// regenerates the slot-aware debug seq
// accessors by inserting a dbg_check_slot(s, data, ...) before every element-slot
// load/store in sequences.brava of the shape
//
//	slot_load(data, <index>, <tag>)   /   slot_store(data, <index>, <tag>, ...)
//
// If a sequences.brava refactor changes that shape (e.g. renames `data`,
// or stops routing element access through ptr_add(data, ...)), the
// transform silently inserts nothing and the debug runtime loses its
// slot-aware checks. assembleDebugRuntime itself fails when fewer than 4 checks
// are inserted; this test catches the same drift at `go test` time
// (no debug-runtime build needed), and asserts the overlay allocator
// source is present where the assembler expects it.
func TestDebugHeapTransformShapeStable(t *testing.T) {
	rt := runtimeDir(t)
	seq := readFileStr(t, runtimeFile(t, rt, "sequences.brava"))

	// Count load_i64(ptr_add(data, ...)) and store_i64(ptr_add(data, ...))
	// occurrences — the exact element-slot accesses the transform targets.
	loads := strings.Count(seq, "slot_load(data,")
	stores := strings.Count(seq, "slot_store(data,")
	if loads+stores < 4 {
		t.Errorf("sequences.brava has only %d data-slot accesses (load=%d store=%d); "+
			"assembleDebugRuntime's slot-check transform would under-insert — update the transform "+
			"or this guard if the runtime element-access shape changed", loads+stores, loads, stores)
	}

	// The guarded-allocator overlay must live in runtime_debug_src/ (NOT
	// runtime/, or rt.bat would compile a second heap_new definition).
	overlay := filepath.Join(filepath.Dir(rt), "runtime_debug_src", "memory_debug.brava")
	if !fileExists(overlay) {
		t.Errorf("missing -debug-heap allocator overlay at %s", overlay)
	}
	if len(runtimeGlob(t, rt, "memory_debug.brava")) > 0 {
		t.Errorf("memory_debug.brava must NOT sit in runtime/ (duplicate heap_new for the default build)")
	}
}
