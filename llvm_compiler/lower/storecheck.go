package lower

import (
	"fmt"
	"path/filepath"
	"regexp"
	"sort"
	"strconv"
	"strings"
	"unicode"

	"bravac/check"
	"bravac/parse"
)

// The Store principle checked on emitted LLVM IR (docs/spec/design/rc_reliability.md section
// 3; D-RC-11). Two of the seven build-failing checks:
//
//   - W1, the door: no function outside the Store references the platform
//     allocator (HeapAlloc, HeapReAlloc, HeapFree, VirtualAlloc,
//     GetProcessHeap). The hosted runtime makes one such request, the
//     program's memory (R-16-REGION-1): region_os_take and region_os_give
//     in Runtime/RtRegion, Store functions, call VirtualAlloc and
//     VirtualFree (Windows) or mmap and munmap (Linux); every block comes
//     from the region's allocator over those arenas, which is Brava. The
//     fixed mode's region is made resident by region_os_resident, a Store
//     function too, which calls SetProcessWorkingSetSize and VirtualLock
//     (Windows) or prlimit64 and mlock (Linux; R-16-REGION-9). The
//     same door covers every other way memory enters the process, on every platform: a worker thread's stack (CreateThread,
//     clone), the system's fibers (CreateFiberEx: a task's stack is a
//     Store block, R-13-FIBER-1, so the runtime calls none), the Linux
//     address-space calls (mmap, munmap, brk, mremap, shmat, clone) and the
//     Linux shim's page mapper. Those are reachable from the Store, from
//     the few runtime functions that start threads (memoryDoor), and from
//     the platform shim itself, and each of those functions charges the
//     memory budget (budget.brava; a Go test keeps the two lists in
//     step).
//   - W2, the header: no function outside the Store loads, stores, or
//     updates atomically through an address formed by a negative offset
//     from a pointer (the header sits at -16 and -8 of every value).
//
// Both run on the IR before opt: bravac scans every unit it lowers
// (CheckStore), and rt.bat / rt_debug.bat scan the whole runtime module
// after the hand-written runtime_*.ll is spliced in (bravac --store-check).
// Together these are every module of a link: a Brava executable links no
// object the project did not emit (no C, R-00-NOC-1), so scanning each
// module's IR covers the linked image function by function.
//
// The analysis is bounded, as documented: an offset is negative when it is
// a negative integer constant, or a register defined from one by `sub 0,
// C`, `add 0, -C` or the checked-subtraction form the lowerer emits for
// `0 - C`. An offset computed at run time is not traced.
//
// Foreign code is no way round the door: a program's `is external` binding
// to a memory API is refused by the checker (E_FOREIGN_MEMORY_API,
// R-16-EXT-4), and a reference to one that reaches the IR anyway (an
// import the compiler did not see) fails here, in a runtime module and in a
// program alike.

// storeFunctions is the Store: the closed list of functions that may call
// the platform allocator or touch a header. The run-time half is every
// function of Runtime/memory.brava, of its debug twin
// runtime_debug_src/memory_debug.brava, of Runtime/store_count.brava and
// of Runtime/release.brava
// (TestStoreFunctionsClosed keeps the list equal to them); the compile-time
// half is the count primitives the lowerer emits (store.go).
var storeFunctions = map[string]bool{
	// Runtime/memory.brava (and its debug twin)
	"brava_rt_acquire_or_none":         true,
	"brava_rt_acquire_aligned_or_none": true,
	"brava_rt_acquire_aligned":         true,
	"brava_rt_heap_new_aligned":        true,
	"brava_rt_store_class":             true,
	"brava_rt_store_class_size":        true,
	"brava_rt_store_take":              true,
	"brava_rt_store_refill":            true,
	"brava_rt_store_big_acquire":       true,
	"brava_rt_store_big_free":          true,
	"brava_rt_store_stacks_keepable":   true,
	"brava_rt_store_region_alloc":      true,
	"brava_rt_store_mc_class_for":      true,
	"brava_rt_store_mc_cap":            true,
	"brava_rt_store_mc_cell":           true,
	"brava_rt_store_mc_pop":            true,
	"brava_rt_store_mc_push":           true,
	"brava_rt_store_mc_flush":          true,
	"brava_rt_store_cache_flush":       true,
	// Runtime/RtRegion: the program's memory region and its allocator
	// (R-16-REGION-1..7); they touch block headers at negative offsets and
	// make the image's one memory request
	"brava_rt_region_declared":        true,
	"brava_rt_region_fixed_declared":  true,
	"brava_rt_region_state":           true,
	"brava_rt_region_ready":           true,
	"brava_rt_region_is_fixed":        true,
	"brava_rt_region_main_frozen":     true,
	"brava_rt_region_set_main_frozen": true,
	"brava_rt_region_ceiling":         true,
	"brava_rt_region_held":            true,
	"brava_rt_region_block_size":      true,
	"brava_rt_region_bin":             true,
	"brava_rt_region_head":            true,
	"brava_rt_region_push":            true,
	"brava_rt_region_unlink":          true,
	"brava_rt_region_find":            true,
	"brava_rt_region_room":            true,
	"brava_rt_region_carve":           true,
	"brava_rt_region_dirty":           true,
	"brava_rt_region_adopt":           true,
	"brava_rt_region_release":         true,
	"brava_rt_region_arena_bytes":     true,
	"brava_rt_region_grow":            true,
	"brava_rt_region_alloc":           true,
	"brava_rt_region_zero":            true,
	"brava_rt_region_arena_of":        true,
	"brava_rt_region_trim":            true,
	"brava_rt_region_free":            true,
	"brava_rt_region_init":            true,
	"brava_rt_region_refusal":         true,
	"brava_rt_region_syscall6":        true,
	"brava_rt_region_os_take":         true,
	"brava_rt_region_os_give":         true,
	"brava_rt_region_os_resident":     true,
	"brava_rt_region_touch":           true,
	"brava_rt_region_cgroup_read":     true,
	"brava_rt_region_default_ceiling": true,
	"brava_rt_heap_new":               true,
	"brava_rt_acquire":                true,
	"brava_rt_acquire_zeroed":         true,
	"brava_rt_try_acquire_zeroed":     true,
	"brava_rt_free":                   true,
	"brava_rt_alloc":                  true,
	"brava_rt_heap_exit_report":       true,
	"brava_rt_with_release":           true,
	"brava_rt_store_check":            true,
	"brava_rt_store_tally":            true,
	"brava_rt_store_descriptor":       true,
	"brava_rt_store_queued":           true,
	// Runtime/release.brava (the release queue reads and writes a dead
	// value's header: R-00-PERF-4, P10)
	"brava_rt_store_thread":             true,
	"brava_rt_release_queue":            true,
	"brava_rt_release_push":             true,
	"brava_rt_release_seq_owns":         true,
	"brava_rt_release_step":             true,
	"brava_rt_release_described_object": true,
	"brava_rt_release_object":           true,
	"brava_rt_release_object_now":       true,
	"brava_rt_release_now_from":         true,
	"brava_rt_release_seq_eager":        true,
	"brava_rt_release_seq":              true,
	"brava_rt_release_drain":            true,
	"brava_rt_release_run":              true,
	"brava_rt_release_drain_all":        true,
	"brava_rt_release_pending":          true,
	"brava_rt_release_allocating":       true,
	// Runtime/store_count.brava
	"brava_rt_dup":      true,
	"brava_rt_drop":     true,
	"brava_rt_unique":   true,
	"brava_rt_immortal": true,
	// the link word choosing plain or atomic counts (rule A1)
	"brava_rt_multitask_word": true,
	// runtime_debug_src/memory_debug.brava only
	"brava_rt_dbg_raw_alloc":        true,
	"brava_rt_dbg_fill":             true,
	"brava_rt_dbg_base":             true,
	"brava_rt_dbg_user_size":        true,
	"brava_rt_dbg_align":            true,
	"brava_rt_dbg_platform":         true,
	"brava_rt_dbg_align_room":       true,
	"brava_rt_dbg_put_dec":          true,
	"brava_rt_dbg_put_str":          true,
	"brava_rt_dbg_put_text":         true,
	"brava_rt_dbg_report":           true,
	"brava_rt_dbg_verify":           true,
	"brava_rt_dbg_check_at":         true,
	"brava_rt_dbg_check_slot":       true,
	"brava_rt_dbg_kind_name":        true,
	"brava_rt_dbg_planted_fault":    true,
	"brava_rt_dbg_total":            true,
	"brava_rt_dbg_release":          true,
	"brava_rt_dbg_quarantine":       true,
	"brava_rt_dbg_quarantine_yield": true,
	"brava_rt_dbg_verify_block":     true,
	"brava_rt_dbg_check_descriptor": true,
	"brava_rt_dbg_live_named":       true,
	"brava_rt_dbg_acquired_named":   true,
	"brava_rt_dbg_named_before":     true,
	"brava_rt_dbg_report_types":     true,
	"brava_rt_dbg_report_tally":     true,
	// lower/store.go
	"brava_store_dup":        true,
	"brava_store_drop":       true,
	"brava_store_immortal":   true,
	"brava_store_unique":     true,
	"brava_store_pair":       true,
	"brava_store_count_is":   true,
	"brava_store_descriptor": true,
}

// platformAllocator is every platform call that hands out, maps or takes
// back memory (check.MemoryAPIs: Win32 heap and virtual memory, sections,
// AWE, enclaves, COM, Global/Local, the C library), by the Windows or C name
// and, after each, the Linux runtime's shim function of the same binding
// (Runtime/linux.brava defines package Kernel32 over mmap): VirtualAlloc is
// brava_Kernel32_virtual_alloc. Only the Store references one.
var platformAllocator = withShimNames(append(append([]string{}, check.MemoryAPIs...), check.DynamicResolution...))

// platformStacks is every other call by which the platform gives or takes
// address space: a fiber's stack, a thread's stack. Within the runtime
// module only the functions that start threads (memoryDoor) call one; a
// task's fiber is a Store block and no call here (R-13-FIBER-1). A program's own foreign binding to a thread-creating call starts a
// foreign thread with a foreign stack (R-16-CB-*), and is no concern here.
var platformStacks = withShimNames([]string{
	"CreateFiber", "CreateFiberEx", "DeleteFiber", "CreateThread",
	"CreateRemoteThread", "_beginthreadex", "pthread_create", "clone",
	"brava_clone_thread", "brava_rt_linux_map",
})

// platformAllocatorNames and platformStacksNames count each name of their
// list (a name listed twice is reported twice), for the per-line lookup of
// referencedSymbols in CheckStore.
var (
	platformAllocatorNames = countNames(platformAllocator)
	platformStacksNames    = countNames(platformStacks)
)

func countNames(names []string) map[string]int {
	m := make(map[string]int, len(names))
	for _, n := range names {
		m[n]++
	}
	return m
}

// referencedSymbols returns, each once, the names a line of IR references in
// the forms W1 looks for: @name followed by '(' (a call) or ',' (an operand),
// or @name ending the line (trailing white space aside). A name containing
// neither '(' nor ',' nor white space (TestPlatformNamesScannable) is found
// here exactly when the line contains "@name(" or "@name," or ends in
// "@name", so one pass over the line replaces a search per listed name: the
// module of Math, 11.8 MB of IR, took 8 s under that search.
func referencedSymbols(code string) []string {
	if strings.IndexByte(code, '@') < 0 {
		return nil
	}
	end := strings.TrimRightFunc(code, unicode.IsSpace)
	var out []string
	add := func(name string) {
		for _, n := range out {
			if n == name {
				return
			}
		}
		out = append(out, name)
	}
	for i := 0; i < len(code); i++ {
		if code[i] != '@' {
			continue
		}
		rest := code[i+1:]
		if j := strings.IndexAny(rest, "(,"); j >= 0 {
			add(rest[:j])
		}
		if i < len(end) {
			add(end[i+1:])
		}
	}
	return out
}

// withShimNames returns names with, after each Windows or C name, the Linux
// shim function that implements the binding of the same name in package
// Kernel32 (snake_case, brava_Kernel32_ prefix).
func withShimNames(names []string) []string {
	out := make([]string, 0, 2*len(names))
	for _, n := range names {
		out = append(out, n)
		if strings.HasPrefix(n, "brava_") || strings.HasPrefix(n, "_") || n == strings.ToLower(n) {
			continue
		}
		var sb strings.Builder
		for i, r := range n {
			if i > 0 && r >= 'A' && r <= 'Z' && !(n[i-1] >= 'A' && n[i-1] <= 'Z') {
				sb.WriteByte('_')
			}
			sb.WriteRune(r)
		}
		out = append(out, "brava_Kernel32_"+strings.ToLower(sb.String()))
	}
	return out
}

// memoryDoor is the runtime's functions, besides the Store, that may call
// platformStacks: they start worker threads, or are the Linux shim's own
// spawn and start-up. Each charges the memory
// budget (budget.brava; TestMemoryDoorChargesBudget). A function of the
// Linux shim's Kernel32 package is the platform itself and is a door by
// its package (brava_Kernel32_ prefix).
var memoryDoor = map[string]bool{
	"brava_rt_sched_grow":  true, // a worker thread, started on demand
	"brava_rt_linux_spawn": true, // Linux: the thread behind CreateThread
	"brava_rt_linux_start": true, // Linux: the main thread's TLS block
	"brava_rt_linux_map":   true, // Linux: the page mapper itself

	"brava_rt_stream_file_start_worker": true, // the budgeted regular-file worker
}

// MemorySyscalls are the Linux system calls that acquire, map, share or
// release address space, by number (x86-64): anonymous, file-backed, huge-
// page and device mappings (mmap), the program break (brk), unmapping and
// remapping (munmap, mremap, remap_file_pages), System V shared memory
// (shmget, shmat, shmdt, shmctl), in-memory files that are then mapped
// (memfd_create, memfd_secret), locking pages into RAM (mlock, mlock2,
// mlockall: the fixed region's residency, R-16-REGION-9), user-space fault handling over mapped
// regions (userfaultfd), and the calls that create a stack or an address
// space (clone, clone3; fork and vfork start a child that execs and keep none of the program's memory). POSIX shared memory (shm_open) is an
// open of a file followed by an mmap, so mmap covers it. brava.syscall with
// one of these numbers, or with a number the compiler cannot read, is
// allowed only in the platform shim file (ShimFile).
var MemorySyscalls = map[int64]string{
	9: "mmap", 11: "munmap", 12: "brk", 25: "mremap", 29: "shmget",
	30: "shmat", 31: "shmctl", 56: "clone",
	67: "shmdt", 216: "remap_file_pages", 319: "memfd_create",
	323: "userfaultfd", 435: "clone3", 447: "memfd_secret",
	// locking pages into RAM (R-16-REGION-9): the runtime's region file alone
	149: "mlock", 151: "mlockall", 325: "mlock2",
}

// ShimFile is the Linux platform shim, the counterpart of kernel32 on
// Windows: it and its layers (IsShimFile) are the runtime files that may
// issue MemorySyscalls.
const ShimFile = "linux.brava"

// RegionShimFile is the Linux file that makes the image's one memory
// request, the program's region (Runtime/RtRegion, R-16-REGION-1): the
// region lies below the platform layers, so its mapping is a file of its
// own and a shim file by name.
const RegionShimFile = "region_linux.brava"

// IsShimFile reports whether the runtime file base name is the Linux
// platform shim, one of its layers `platform_l<n>_linux.brava` (the shim's
// declarations below those that use them: the runtime's files call no file
// above them), or the region's one mapping (RegionShimFile).
func IsShimFile(base string) bool {
	return base == ShimFile || base == RegionShimFile ||
		(strings.HasPrefix(base, "platform_l") && strings.HasSuffix(base, "_linux.brava"))
}

var (
	reDefine   = regexp.MustCompile(`^define\b[^@]*@([-\w.$]+)\s*\(`)
	reAssign   = regexp.MustCompile(`^\s*(%[-\w.$]+)\s*=\s*(.*)$`)
	reNegSub   = regexp.MustCompile(`^sub (?:nsw |nuw )*i64 0, (\d+)$`)
	reNegAdd   = regexp.MustCompile(`^add (?:nsw |nuw )*i64 0, -(\d+)$`)
	reNegPair  = regexp.MustCompile(`^call \{ ?i64, i1 ?\} @llvm\.ssub\.with\.overflow\.i64\(i64 0, i64 (\d+)\)$`)
	reExtract  = regexp.MustCompile(`^extractvalue \{ ?i64, i1 ?\} (%[-\w.$]+), 0$`)
	reGEP      = regexp.MustCompile(`^getelementptr (?:inbounds )?i8, ptr (%[-\w.$]+|@[-\w.$]+), i64 (-?\d+|%[-\w.$]+)$`)
	reGEPInner = regexp.MustCompile(`getelementptr (?:inbounds )?\(i8, ptr [%@][-\w.$]+, i64 -\d+\)`)
	reAccess   = regexp.MustCompile(`^\s*(?:%[-\w.$]+\s*=\s*)?(load|store|atomicrmw|cmpxchg)\b(.*)$`)
	rePtrOp    = regexp.MustCompile(`ptr (%[-\w.$]+)`)
)

// CheckStore scans the textual module ll and returns one message per
// violation of W1 or W2, sorted. runtime is true for the runtime module,
// where no function outside the Store may reference the allocator at all.
func CheckStore(ll string, runtime bool) []string {
	lines := strings.Split(ll, "\n")
	var out []string
	fn := ""
	var neg, negPair, hdr map[string]bool
	for _, raw := range lines {
		ln := strings.TrimRight(raw, "\r")
		if fn == "" {
			if m := reDefine.FindStringSubmatch(ln); m != nil {
				fn = m[1]
				neg, negPair, hdr = map[string]bool{}, map[string]bool{}, map[string]bool{}
			}
			continue
		}
		if ln == "}" {
			fn = ""
			continue
		}
		// (a Store function's no-raise form `@f.nr` is the same function
		// under the status ABI's symbol, docs/spec/design/p6_status_abi.md section 3)
		if storeFunctions[strings.TrimSuffix(fn, SuffixNR)] {
			continue
		}
		if strings.HasPrefix(fn, "brava_ext_") {
			// a gateway's width shim (emitGatewayExtern) is the binding
			// itself: its callers are checked as callers of the C symbol
			continue
		}
		code := ln
		if i := strings.Index(code, ";"); i >= 0 && !strings.Contains(code[:i], "c\"") {
			code = code[:i]
		}
		refs := referencedSymbols(code)
		for _, sym := range refs {
			for range platformAllocatorNames[sym] {
				out = append(out, fmt.Sprintf("W1: @%s calls the platform allocator @%s outside the Store", fn, sym))
			}
		}
		if runtime && len(refs) > 0 && !memoryDoor[strings.TrimSuffix(fn, SuffixNR)] && !strings.HasPrefix(fn, "brava_Kernel32_") {
			for _, sym := range refs {
				for range platformStacksNames[sym] {
					out = append(out, fmt.Sprintf("W1: @%s takes memory from the platform through @%s outside the Store and the memory door", fn, sym))
				}
			}
		}
		if m := reAssign.FindStringSubmatch(code); m != nil {
			reg, rhs := m[1], strings.TrimSpace(m[2])
			switch {
			case reNegSub.MatchString(rhs) && reNegSub.FindStringSubmatch(rhs)[1] != "0",
				reNegAdd.MatchString(rhs):
				neg[reg] = true
			case reNegPair.MatchString(rhs) && reNegPair.FindStringSubmatch(rhs)[1] != "0":
				negPair[reg] = true
			}
			if x := reExtract.FindStringSubmatch(rhs); x != nil && negPair[x[1]] {
				neg[reg] = true
			}
			if g := reGEP.FindStringSubmatch(rhs); g != nil {
				off := g[2]
				if (strings.HasPrefix(off, "-") && off != "-0") || neg[off] || hdr[g[1]] {
					hdr[reg] = true
				}
			}
		}
		if a := reAccess.FindStringSubmatch(code); a != nil {
			// the address operand: a store's last pointer operand (its
			// first may be the value stored), every other access's first
			bad := reGEPInner.MatchString(a[2])
			if ps := rePtrOp.FindAllStringSubmatch(a[2], -1); len(ps) > 0 {
				addr := ps[0][1]
				if a[1] == "store" {
					addr = ps[len(ps)-1][1]
				}
				if hdr[addr] {
					bad = true
				}
			}
			if bad {
				out = append(out, fmt.Sprintf("W2: @%s %ss a header word (a negative offset from a pointer) outside the Store: %s",
					fn, a[1], strings.TrimSpace(code)))
			}
		}
	}
	sort.Strings(out)
	return out
}

// CheckMemorySyscalls is W1 for system calls, on the parsed package files
// of one unit: a call of a function bound `is intrinsic "brava.syscall"`
// whose number is a memory call (MemorySyscalls), or is not an integer
// literal or a package constant of one, is allowed only in the platform
// shim file. It returns one message per violation. Everything a program
// receives from the kernel as address space then passes through the Store,
// the memory door or the shim file, each of which charges the memory
// budget.
func CheckMemorySyscalls(files []*parse.File) []string {
	wrappers := map[string]bool{}
	consts := map[string]int64{}
	for _, f := range files {
		for _, d := range f.Decls {
			parse.Walk(d, func(n parse.Node) {
				switch x := n.(type) {
				case *parse.FunctionDecl:
					if x.IntrinsicName == "brava.syscall" {
						wrappers[x.Name.Name] = true
					}
				case *parse.ConstDecl:
					if lit, ok := x.Init.(*parse.IntLiteral); ok {
						if v, err := strconv.ParseInt(strings.ReplaceAll(lit.Text, "_", ""), 0, 64); err == nil {
							consts[x.Name.Name] = v
						}
					}
				}
			})
		}
	}
	if len(wrappers) == 0 {
		return nil
	}
	var out []string
	for _, f := range files {
		if IsShimFile(filepath.Base(f.Name)) {
			continue
		}
		for _, d := range f.Decls {
			parse.Walk(d, func(n parse.Node) {
				c, ok := n.(*parse.CallExpr)
				if !ok || len(c.Args) == 0 {
					return
				}
				// `syscall6(...)` and the qualified `Pkg.syscall6(...)` alike
				var id *parse.IdentExpr
				switch fn := c.Func.(type) {
				case *parse.IdentExpr:
					id = fn
				case *parse.MemberExpr:
					id = &parse.IdentExpr{Name: fn.Member}
				}
				if id == nil || !wrappers[id.Name.Name] {
					return
				}
				num, known := int64(0), false
				switch a := c.Args[0].Value.(type) {
				case *parse.IntLiteral:
					v, err := strconv.ParseInt(strings.ReplaceAll(a.Text, "_", ""), 0, 64)
					num, known = v, err == nil
				case *parse.IdentExpr:
					num, known = consts[a.Name.Name]
				}
				name, memory := MemorySyscalls[num]
				if !known {
					name, memory = "a call whose number is not a constant", true
				}
				if memory {
					out = append(out, fmt.Sprintf("W1: %s calls %s (brava.syscall of %s): memory calls are allowed only in %s",
						filepath.Base(f.Name), id.Name.Name, name, ShimFile))
				}
			})
		}
	}
	sort.Strings(out)
	return out
}
