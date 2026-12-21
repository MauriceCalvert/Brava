package lower

import (
	"os"
	"path/filepath"
	"regexp"
	"strings"
	"testing"

	"bravac/parse"
)

// W1 is the memory door on every platform: nothing but the Store, the
// memory door's own functions and the platform shim takes memory from the
// operating system, by any of the ways each platform offers.
func TestMemoryDoorRejects(t *testing.T) {
	// every platform name is a way in; each is refused in an ordinary
	// runtime function and in a compiler-emitted unit
	names := []string{
		// Windows: heap, virtual memory, sections, AWE, enclaves, COM, legacy
		"HeapAlloc", "HeapCreate", "GetProcessHeap", "RtlAllocateHeap",
		"VirtualAlloc", "VirtualAllocEx", "VirtualFree", "NtAllocateVirtualMemory",
		"VirtualLock", "SetProcessWorkingSetSize", "mlock", "mlockall",
		"CreateFileMappingW", "MapViewOfFile", "MapViewOfFileEx", "NtMapViewOfSection",
		"AllocateUserPhysicalPages", "MapUserPhysicalPages",
		"CreateEnclave", "LoadEnclaveData", "InitializeEnclave",
		"CoTaskMemAlloc", "GlobalAlloc", "LocalAlloc", "_aligned_malloc",
		// Linux and the C library
		"malloc", "mmap", "brk", "sbrk", "shmat", "shm_open", "memfd_create", "userfaultfd",
		// stacks
		"CreateFiberEx", "CreateThread", "brava_clone_thread", "brava_rt_linux_map",
		// the Linux runtime's shim spelling of the same bindings
		"brava_Kernel32_heap_alloc", "brava_Kernel32_virtual_alloc_ex",
		"brava_Kernel32_heap_free",
		"brava_Kernel32_map_view_of_file", "brava_Kernel32_create_fiber_ex",
	}
	for _, n := range names {
		ll := "define void @brava_rt_sched_x() {\nentry:\n  %p = call ptr @" + n + "(i64 8)\n  ret void\n}\n"
		for _, runtime := range []bool{true, false} {
			if !runtime && isStackName(n) {
				continue // a program's foreign thread is foreign (R-16-CB-*)
			}
			got := CheckStore(ll, runtime)
			if len(got) == 0 || !strings.HasPrefix(got[0], "W1: @brava_rt_sched_x ") {
				t.Errorf("%s (runtime=%v): not refused: %q", n, runtime, got)
			}
		}
	}
}

func isStackName(n string) bool {
	for _, s := range platformStacks {
		if s == n {
			return true
		}
	}
	return false
}

// A program's own binding of a thread-creating call is foreign code.
func TestMemoryDoorForeignThread(t *testing.T) {
	ll := "define void @brava_ext_CreateThread() {\nentry:\n  %p = call ptr @CreateThread(i64 0)\n  ret void\n}\n"
	if got := CheckStore(ll, false); len(got) != 0 {
		t.Errorf("a program's foreign CreateThread refused: %q", got)
	}
}

func TestMemoryDoorAccepts(t *testing.T) {
	cases := []struct{ name, fn, sym string }{
		{"an arena is taken", "brava_rt_region_os_take", "VirtualAlloc"},
		{"an arena goes back", "brava_rt_region_os_give", "VirtualFree"},
		{"the fixed region is locked", "brava_rt_region_os_resident", "VirtualLock"},
		{"the working-set quota is raised", "brava_rt_region_os_resident", "SetProcessWorkingSetSize"},
		{"the scheduler starts a worker", "brava_rt_sched_grow.nr", "CreateThread"},
		{"Linux spawn clones a thread", "brava_rt_linux_spawn", "brava_clone_thread"},
		{"Linux maps pages", "brava_rt_linux_start", "brava_rt_linux_map"},
		{"the Linux shim's fiber over its mapper", "brava_Kernel32_create_fiber_ex", "brava_rt_linux_map"},
	}
	for _, c := range cases {
		ll := "define void @" + c.fn + "() {\nentry:\n  %p = call ptr @" + c.sym + "(i64 8)\n  ret void\n}\n"
		if got := CheckStore(ll, true); len(got) != 0 {
			t.Errorf("%s: refused: %q", c.name, got)
		}
	}
}

func syscallFile(t *testing.T, name, body string) *parse.File {
	t.Helper()
	src := "package P is\ninternal\n    SYS_BAD: Count = 9\n    SYS_OK: Count = 202\n" +
		"    function syscall3(n: Count, a: Count, b: Count, c: Count) return Count is intrinsic \"brava.syscall\"\n" +
		"    function f(x: Count) return Count is\n" + body + "    end f\nend P\n"
	f, diags := parse.Parse([]byte(src), "/runtime/"+name)
	if len(diags) > 0 {
		t.Fatalf("%s: %v", name, diags)
	}
	return f
}

// brava.syscall of a memory call is the shim file's alone, and a number the
// compiler cannot read is taken for one.
func TestMemorySyscallDoor(t *testing.T) {
	cases := []struct {
		name, file, body string
		bad              bool
	}{
		{"mmap by constant outside the shim", "x.brava", "        return syscall3(SYS_BAD, 0, 1, 2)\n", true},
		{"mmap by literal outside the shim", "x.brava", "        return syscall3(9, 0, 1, 2)\n", true},
		{"mlock", "x.brava", "        return syscall3(149, 0, 1, 2)\n", true},
		{"mlock in the region's file", "region_linux.brava", "        return syscall3(149, 0, 1, 2)\n", false},
		{"munmap", "x.brava", "        return syscall3(11, 0, 1, 2)\n", true},
		{"brk", "x.brava", "        return syscall3(12, 0, 1, 2)\n", true},
		{"mremap", "x.brava", "        return syscall3(25, 0, 1, 2)\n", true},
		{"shmat", "x.brava", "        return syscall3(30, 0, 1, 2)\n", true},
		{"memfd_create", "x.brava", "        return syscall3(319, 0, 1, 2)\n", true},
		{"userfaultfd", "x.brava", "        return syscall3(323, 0, 1, 2)\n", true},
		{"clone", "x.brava", "        return syscall3(56, 0, 1, 2)\n", true},
		{"qualified call", "x.brava", "        return Other.syscall3(9, 0, 1, 2)\n", true},
		{"a number in a variable", "x.brava", "        return syscall3(x, 0, 1, 2)\n", true},
		{"an ordinary call", "x.brava", "        return syscall3(SYS_OK, 0, 1, 2)\n", false},
		{"mmap in the shim file", "linux.brava", "        return syscall3(SYS_BAD, 0, 1, 2)\n", false},
		{"a variable number in the shim file", "linux.brava", "        return syscall3(x, 0, 1, 2)\n", false},
	}
	for _, c := range cases {
		got := CheckMemorySyscalls([]*parse.File{syscallFile(t, c.file, c.body)})
		if (len(got) > 0) != c.bad {
			t.Errorf("%s: violations %q, want bad=%v", c.name, got, c.bad)
		}
	}
}

// functionBody is the text of function name in the Runtime source file.
func functionBody(t *testing.T, path, name string) string {
	t.Helper()
	data, err := os.ReadFile(path)
	if err != nil {
		t.Fatal(err)
	}
	src := string(data)
	i := strings.Index(src, "function "+name+"(")
	j := strings.Index(src, "end "+name+"\n")
	if i < 0 || j < i {
		t.Fatalf("%s: function %s not found", filepath.Base(path), name)
	}
	return src[i:j]
}

// runtimeFunctionFile is the runtime source file that defines function fn.
func runtimeFunctionFile(t *testing.T, rt, fn string) string {
	t.Helper()
	re := regexp.MustCompile(`(?m)^\s*function\s+` + regexp.QuoteMeta(fn) + `\s*\(`)
	var found []string
	for _, f := range runtimeGlob(t, rt, "*.brava") {
		data, err := os.ReadFile(f)
		if err != nil {
			t.Fatal(err)
		}
		if re.Match(data) {
			found = append(found, f)
		}
	}
	if len(found) != 1 {
		t.Fatalf("the runtime defines function %s in %d files: %v", fn, len(found), found)
	}
	return found[0]
}

// Every function that takes memory from the platform charges the budget
// (budget.brava), and every memory-door function named in the compiler's
// list exists: the door and the budget are one list.
func TestMemoryDoorChargesBudget(t *testing.T) {
	rt := storeRuntimeDir(t)
	debug := filepath.Join(rt, "..", "runtime_debug_src", "memory_debug.brava")
	reserve := []struct{ file, fn string }{
		{runtimeFunctionFile(t, rt, "store_refill"), "store_refill"},           // the pool's slab (the cold half of store_take)
		{runtimeFunctionFile(t, rt, "store_big_acquire"), "store_big_acquire"}, // a platform block (the cold half of acquire_or_none)
		{debug, "acquire_aligned_or_none"}, // acquire_or_none of the debug heap delegates to it
		{runtimeFunctionFile(t, rt, "sched_grow"), "sched_grow"},
	}
	for _, c := range reserve {
		if !strings.Contains(functionBody(t, c.file, c.fn), "budget_reserve(") {
			t.Errorf("%s: %s takes memory from the platform and does not call budget_reserve", filepath.Base(c.file), c.fn)
		}
	}
	// a task's stack is a Store block: the Store charges it, and no runtime
	// function calls the system's fiber API (R-13-FIBER-1)
	if !strings.Contains(functionBody(t, runtimeFunctionFile(t, rt, "task_start"), "task_start"), "acquire_or_none(") {
		t.Errorf("tasks.brava: task_start takes a task's stack from the Store (acquire_or_none)")
	}
	if !strings.Contains(functionBody(t, runtimeFunctionFile(t, rt, "sched_reap"), "sched_reap"), "free(") {
		t.Errorf("sched.brava: sched_reap gives a task's stack block back to the Store (free)")
	}
	// every named door function exists in the Runtime sources
	files := runtimeGlob(t, rt, "*.brava")
	var all strings.Builder
	for _, f := range files {
		data, _ := os.ReadFile(f)
		all.Write(data)
	}
	for fn := range memoryDoor {
		name := strings.TrimPrefix(fn, "brava_rt_")
		if !strings.Contains(all.String(), "function "+name+"(") {
			t.Errorf("memoryDoor names %s, which no Runtime file defines", name)
		}
	}
}
