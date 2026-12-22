package lower

import (
	"fmt"
	"os"
	"path/filepath"
	"regexp"
	"sort"
	"strconv"
	"strings"
	"testing"
)

// W1 and W2 are falsifiable: each rejects the shapes it exists to reject
// and accepts the Store's own functions and ordinary code.
func TestCheckStoreRejects(t *testing.T) {
	cases := []struct {
		name, ll string
		runtime  bool
		want     string
	}{
		{"W1 runtime HeapAlloc", "define ptr @brava_rt_sched_x(i64 %n) {\nentry:\n  %h = call ptr @GetProcessHeap()\n  %p = call ptr @HeapAlloc(ptr %h, i64 8, i64 %n)\n  ret ptr %p\n}\n", true, "W1: @brava_rt_sched_x calls the platform allocator @GetProcessHeap"},
		{"W1 runtime VirtualAlloc", "define ptr @f() {\nentry:\n  %p = call ptr @VirtualAlloc(ptr null, i64 65536, i32 12288, i32 64)\n  ret ptr %p\n}\n", true, "W1: @f calls the platform allocator @VirtualAlloc"},
		{"W1 runtime import is no excuse", "; brava-import kernel32.dll HeapFree\ndefine void @f(ptr %p) {\nentry:\n  %f = call i1 @HeapFree(ptr null, i64 0, ptr %p)\n  ret void\n}\n", true, "W1: @f calls the platform allocator @HeapFree"},
		{"W1 a program's own foreign binding is no excuse", "; brava-import kernel32.dll HeapAlloc\ndefine ptr @user_raw(i64 %n) {\nentry:\n  %p = call ptr @HeapAlloc(ptr null, i64 0, i64 %n)\n  ret ptr %p\n}\n", false, "W1: @user_raw calls the platform allocator @HeapAlloc"},
		{"W1 unit, compiler-emitted", "define void @f(ptr %p) {\nentry:\n  %f = call i1 @HeapFree(ptr null, i64 0, ptr %p)\n  ret void\n}\n", false, "W1: @f calls the platform allocator @HeapFree"},
		{"W2 load at -8", "define i64 @f(ptr %v) {\nentry:\n  %rc = getelementptr inbounds i8, ptr %v, i64 -8\n  %c = load i64, ptr %rc, align 8\n  ret i64 %c\n}\n", false, "W2: @f loads a header word"},
		{"W2 atomicrmw at -8", "define void @f(ptr %v) {\nentry:\n  %rc = getelementptr inbounds i8, ptr %v, i64 -8\n  %o = atomicrmw add ptr %rc, i64 1 monotonic\n  ret void\n}\n", false, "W2: @f atomicrmws a header word"},
		{"W2 store via -16 then +8", "define void @f(ptr %v) {\nentry:\n  %b = getelementptr inbounds i8, ptr %v, i64 -16\n  %c = getelementptr inbounds i8, ptr %b, i64 8\n  store i64 1, ptr %c, align 8\n  ret void\n}\n", false, "W2: @f stores a header word"},
		{"W2 register offset 0 - 16", "define i64 @f(ptr %v) {\nentry:\n  %0 = call {i64, i1} @llvm.ssub.with.overflow.i64(i64 0, i64 16)\n  %1 = extractvalue {i64, i1} %0, 0\n  %2 = getelementptr inbounds i8, ptr %v, i64 %1\n  %3 = load i64, ptr %2\n  ret i64 %3\n}\n", true, "W2: @f loads a header word"},
		{"W2 constant expression", "define i64 @f(ptr %v) {\nentry:\n  %c = load i64, ptr getelementptr inbounds (i8, ptr %v, i64 -8), align 8\n  ret i64 %c\n}\n", false, "W2: @f loads a header word"},
	}
	for _, c := range cases {
		got := CheckStore(c.ll, c.runtime)
		if len(got) == 0 || !strings.HasPrefix(got[0], c.want) {
			t.Errorf("%s: got %q, want a message starting %q", c.name, got, c.want)
		}
	}
}

func TestCheckStoreAccepts(t *testing.T) {
	cases := []struct {
		name, ll string
		runtime  bool
	}{
		{"the Store's acquire", "define ptr @brava_rt_acquire_or_none(i64 %k, i64 %n, i1 %z) {\nentry:\n  %h = call ptr @GetProcessHeap()\n  %p = call ptr @HeapAlloc(ptr %h, i64 0, i64 %n)\n  store i64 %k, ptr %p\n  ret ptr %p\n}\n", true},
		{"the Store's free", "define void @brava_rt_free(ptr %p) {\nentry:\n  %b = getelementptr inbounds i8, ptr %p, i64 -16\n  %f = call i1 @HeapFree(ptr null, i64 0, ptr %b)\n  ret void\n}\n", true},
		{"the region's allocator reads a block header", "define i64 @brava_rt_region_free(ptr %p) {\nentry:\n  %b = getelementptr inbounds i8, ptr %p, i64 -16\n  %w = load i64, ptr %b, align 8\n  ret i64 %w\n}\n", true},
		{"an arena is taken", "define ptr @brava_rt_region_os_take() {\nentry:\n  %p = call ptr @VirtualAlloc(ptr null, i64 65536, i32 12288, i32 4)\n  ret ptr %p\n}\n", true},
		{"an arena goes back", "define void @brava_rt_region_os_give() {\nentry:\n  %p = call i32 @VirtualFree(ptr null, i64 0, i32 32768)\n  ret void\n}\n", true},
		{"the emitted count primitive", storeHelpers("", "") + "\n", false},
		{"positive offsets", "define i64 @f(ptr %v) {\nentry:\n  %rc = getelementptr inbounds i8, ptr %v, i64 24\n  %c = load i64, ptr %rc, align 8\n  ret i64 %c\n}\n", false},
		{"storing a header address as data", "define void @f(ptr %v, ptr %slot) {\nentry:\n  %b = getelementptr inbounds i8, ptr %v, i64 -16\n  store ptr %b, ptr %slot, align 8\n  ret void\n}\n", false},
		{"the String static ref", "define ptr @f() {\nentry:\n  %r = getelementptr inbounds i8, ptr @.strh.0, i64 16\n  %n = load i64, ptr %r\n  ret ptr %r\n}\n", false},
	}
	for _, c := range cases {
		if got := CheckStore(c.ll, c.runtime); len(got) != 0 {
			t.Errorf("%s: unexpected %q", c.name, got)
		}
	}
}

var reBravaFunction = regexp.MustCompile(`(?m)^\s*function\s+([a-z_][a-z0-9_]*)\s*\(`)

func storeRuntimeDir(t *testing.T) string {
	t.Helper()
	d, err := filepath.Abs(filepath.Join("..", "Runtime"))
	if err != nil {
		t.Fatal(err)
	}
	return d
}

// runtimeGlob is the runtime's source files whose names match pattern: the
// entry's and those of every package of the runtime (Runtime/Rt<Leaf>/).
func runtimeGlob(t *testing.T, rt, pattern string) []string {
	t.Helper()
	var out []string
	for _, dir := range []string{rt, filepath.Join(rt, "Rt*")} {
		ms, err := filepath.Glob(filepath.Join(dir, pattern))
		if err != nil {
			t.Fatal(err)
		}
		out = append(out, ms...)
	}
	sort.Strings(out)
	return out
}

// runtimeFile is the runtime source file name, in whichever package of the
// runtime holds it.
func runtimeFile(t *testing.T, rt, name string) string {
	t.Helper()
	ms := runtimeGlob(t, rt, name)
	if len(ms) != 1 {
		t.Fatalf("the runtime has %d files named %s: %v", len(ms), name, ms)
	}
	return ms[0]
}

// The Store's list is closed and complete: exactly the functions of
// memory.brava, its layers memory_l<n>.brava, memory_debug.brava,
// store_count.brava and the region's allocator (region*.brava), the release machinery (every `release_*` function and
// `store_thread`, in whichever runtime file the layering put them: the
// release of a nested object recurses through the collection kinds, so
// they share a layer with collection code), plus the emitted count
// primitives.
func TestStoreFunctionsClosed(t *testing.T) {
	want := map[string]bool{}
	for _, m := range regexp.MustCompile(`(?m)^define internal \S+ @([\w.]+)\(`).FindAllStringSubmatch(storeHelpers("", ""), -1) {
		want[m[1]] = true
	}
	layers := runtimeGlob(t, storeRuntimeDir(t), "memory_l*.brava")
	// the program's memory region and its allocator (R-16-REGION-1)
	layers = append(layers, runtimeGlob(t, storeRuntimeDir(t), "region*.brava")...)
	for _, f := range append(layers,
		runtimeFile(t, storeRuntimeDir(t), "memory.brava"),
		filepath.Join("..", "runtime_debug_src", "memory_debug.brava"),
		runtimeFile(t, storeRuntimeDir(t), "store_count.brava"),
	) {
		src, err := os.ReadFile(f)
		if err != nil {
			t.Fatal(err)
		}
		for _, m := range reBravaFunction.FindAllStringSubmatch(string(src), -1) {
			switch m[1] {
			case "virtual_alloc", "virtual_free", "win32_virtual_free",
				"virtual_lock", "win32_virtual_lock", "set_working_set", "win32_set_working_set":
				continue // the region's gateway bindings (region_windows.brava), not functions of the Store
			}
			want["brava_rt_"+m[1]] = true
		}
	}
	all := runtimeGlob(t, storeRuntimeDir(t), "*.brava")
	for _, f := range all {
		if b := filepath.Base(f); b == "kernel32.brava" || IsShimFile(b) {
			continue // the platform's bindings (release_srw_lock_exclusive)
		}
		src, err := os.ReadFile(f)
		if err != nil {
			t.Fatal(err)
		}
		for _, m := range reBravaFunction.FindAllStringSubmatch(string(src), -1) {
			if strings.HasPrefix(m[1], "release_") || m[1] == "store_thread" {
				want["brava_rt_"+m[1]] = true
			}
		}
	}
	for n := range want {
		if !storeFunctions[n] {
			t.Errorf("Store function %s is not in storeFunctions", n)
		}
	}
	for n := range storeFunctions {
		if !want[n] {
			t.Errorf("storeFunctions lists %s, which the Store does not define", n)
		}
	}
}

// The kind codes the lowerer and the hand-written runtime pass are
// store_kinds.brava's.
func TestStoreKindsInStep(t *testing.T) {
	src, err := os.ReadFile(runtimeFile(t, storeRuntimeDir(t), "store_kinds.brava"))
	if err != nil {
		t.Fatal(err)
	}
	re := regexp.MustCompile(`(?m)^\s*(STORE_[A-Z_]+):\s*Count\s*=\s*(\d+)`)
	got := map[string]int{}
	for _, m := range re.FindAllStringSubmatch(string(src), -1) {
		n, _ := strconv.Atoi(m[2])
		got[m[1]] = n
	}
	for name, v := range map[string]int{"STORE_IMMORTAL": storeImmortal,
		"STORE_WIDE": storeKindWide, "STORE_TASK": 3, "STORE_PANIC_BLOCK": 4, "STORE_PANIC_RECORD": 5,
		"STORE_CHANNEL": 6, "STORE_RING": 7, "STORE_CALLBACK": 8, "STORE_CALLBACK_ARGS": 9,
		"STORE_WORKER": 10, "STORE_SCOPE": 11, "STORE_COLLECTION": storeKindCollection,
		"STORE_OBJECT": storeKindObject, "STORE_VARIANT": storeKindVariant, "STORE_RAW_SEQ": storeKindRawSeq, "STORE_SEQ_SEQ": storeKindSeqSeq, "STORE_KINDS": storeKinds,
		"STORE_HEADER": 16} {
		if g, ok := got[name]; !ok || g != v {
			t.Errorf("%s = %d in store_kinds.brava, want %d (lower/store.go passes it)", name, g, v)
		}
	}
}

// referencedSymbols finds a listed name exactly when the line contains
// "@name(" or "@name," or ends in "@name", provided no listed name contains
// '(', ',' or white space: CheckStore's W1 scan relies on it.
func TestPlatformNamesScannable(t *testing.T) {
	for _, list := range [][]string{platformAllocator, platformStacks} {
		for _, n := range list {
			if n == "" || strings.ContainsAny(n, "(, \t\r\n\v\f") {
				t.Errorf("platform name %q cannot be found by referencedSymbols", n)
			}
		}
	}
}

// referencedSymbols agrees with a search for each name's three forms.
func TestReferencedSymbolsMatchesSearch(t *testing.T) {
	names := []string{"HeapAlloc", "HeapAllocEx", "f", "brava_Kernel32_heap_alloc"}
	lines := []string{
		"",
		"  %x = add i64 %a, 1",
		"  %p = call ptr @HeapAlloc(ptr %h, i64 8, i64 %n)",
		"  %p = call ptr @HeapAllocEx(ptr %h)",
		"  store ptr @HeapAlloc, ptr %slot",
		"  store ptr @f, ptr @HeapAlloc   ",
		"  %q = select i1 %c, ptr @HeapAlloc, ptr @f",
		"  call void @g(ptr @HeapAlloc) ; @HeapAlloc(",
		"@HeapAlloc",
		"@xHeapAlloc(",
		"  call void @HeapAlloc @HeapAlloc(",
		"  @ HeapAlloc(",
		"  @@HeapAlloc(@f,",
		"  %r = call ptr @brava_Kernel32_heap_alloc(i64 1)\t",
	}
	for _, ln := range lines {
		got := map[string]bool{}
		for _, n := range referencedSymbols(ln) {
			got[n] = true
		}
		for _, n := range names {
			want := strings.Contains(ln, "@"+n+"(") || strings.Contains(ln, "@"+n+",") ||
				strings.HasSuffix(strings.TrimSpace(ln), "@"+n)
			if got[n] != want {
				t.Errorf("line %q, name %s: referencedSymbols says %v, the search %v", ln, n, got[n], want)
			}
		}
	}
}

// A unit built with --debug-heap counts every count update of its own code by kind (the debug heap's
// exit report line `debug-heap counts`): the retain and release primitives each call brava_rt_store_tally
// on their plain and their atomic path, and a production unit emits none.
func TestStoreHelpersTally(t *testing.T) {
	debug := storeHelpers("call void @brava_rt_store_check(ptr %v)", "")
	for code := 0; code < 4; code++ {
		if n := strings.Count(debug, fmt.Sprintf("call void @brava_rt_store_tally(i64 %d)", code)); n != 1 {
			t.Errorf("the debug helpers call brava_rt_store_tally(i64 %d) %d times, want once", code, n)
		}
	}
	if prod := storeHelpers("", ""); strings.Contains(prod, "store_tally") || strings.Contains(prod, "TALLY") {
		t.Error("the production helpers mention the tally")
	}
}
