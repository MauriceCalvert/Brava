package check

import "strings"

// MemoryAPIs is every platform call that hands out, maps, shares, takes
// back or locks memory, by its Windows or C name: the Win32 heap and virtual-memory
// APIs (and the Nt and Rtl layers under them), file-mapping sections and
// views, Address Windowing Extensions, enclaves, the COM task allocator, the
// legacy Global and Local memory, and the C library's allocators and
// mappers. In Brava code the Store is the only way memory comes from the
// platform (R-16-EXT-4): a foreign binding may name none of these, and the
// build refuses a reference to one outside the Store (lower.CheckStore).
var MemoryAPIs = []string{
	// heap
	"HeapAlloc", "HeapReAlloc", "HeapFree", "HeapCreate", "HeapDestroy",
	"GetProcessHeap", "GetProcessHeaps", "RtlAllocateHeap", "RtlReAllocateHeap",
	"RtlFreeHeap", "RtlCreateHeap", "RtlDestroyHeap",
	// virtual address space
	"VirtualAlloc", "VirtualAllocEx", "VirtualAllocExNuma", "VirtualAlloc2",
	"VirtualFree", "VirtualFreeEx", "NtAllocateVirtualMemory", "NtFreeVirtualMemory",
	// residency: locking pages into physical memory and the working-set
	// quota that bounds the lock. The runtime's region code makes the fixed
	// region resident with these (R-16-REGION-9); user code binds none.
	"VirtualLock", "VirtualUnlock", "SetProcessWorkingSetSize", "SetProcessWorkingSetSizeEx",
	"mlock", "mlock2", "mlockall", "munlock", "munlockall",
	// sections and views (anonymous, paging-file or file backed)
	"CreateFileMapping", "OpenFileMapping", "CreateFileMappingA", "CreateFileMappingW", "CreateFileMappingNumaW",
	"CreateFileMappingFromApp", "OpenFileMappingA", "OpenFileMappingW",
	"MapViewOfFile", "MapViewOfFileEx", "MapViewOfFile3", "MapViewOfFileFromApp",
	"UnmapViewOfFile", "NtCreateSection", "NtMapViewOfSection", "NtUnmapViewOfSection",
	// physical pages, enclaves
	"AllocateUserPhysicalPages", "AllocateUserPhysicalPagesNuma",
	"MapUserPhysicalPages", "FreeUserPhysicalPages",
	"CreateEnclave", "LoadEnclaveData", "InitializeEnclave",
	// COM task allocator, legacy Global and Local memory
	"CoTaskMemAlloc", "CoTaskMemRealloc", "CoTaskMemFree",
	"GlobalAlloc", "GlobalReAlloc", "GlobalFree", "LocalAlloc", "LocalReAlloc", "LocalFree",
	// the C library (Windows CRT and glibc/musl)
	"malloc", "calloc", "realloc", "free", "_aligned_malloc", "_aligned_free",
	"posix_memalign", "aligned_alloc", "memalign", "valloc",
	"mmap", "mmap64", "munmap", "mremap", "brk", "sbrk",
	"shmget", "shmat", "shmdt", "shm_open", "memfd_create", "userfaultfd",
}

// DynamicResolution is the calls that find a symbol by name at run time,
// the way round a list of names: a binding to one is refused as a memory
// API is, because it could fetch any of them.
var DynamicResolution = []string{
	"GetProcAddress", "LoadLibraryA", "LoadLibraryW", "LoadLibraryExA", "LoadLibraryExW",
	"LdrLoadDll", "LdrGetProcedureAddress",
	"dlopen", "dlsym", "dlmopen", "dlvsym", "syscall",
}

var foreignMemoryAPI = func() map[string]string {
	m := map[string]string{}
	for _, list := range [][]string{MemoryAPIs, DynamicResolution} {
		for _, n := range list {
			m[canonicalForeignSymbol(n)] = n
		}
	}
	return m
}()

// canonicalForeignSymbol is a symbol name as the lookup compares it: a
// stdcall suffix (`@12`) and a C leading underscore removed, lower case, and
// a trailing ANSI or wide letter (`A`, `W`) left to the caller to try both.
func canonicalForeignSymbol(sym string) string {
	if i := strings.IndexByte(sym, '@'); i > 0 {
		sym = sym[:i]
	}
	sym = strings.TrimLeft(sym, "_")
	return strings.ToLower(sym)
}

// ForeignMemoryAPI reports whether the foreign symbol sym names a memory
// API (or a dynamic resolver that reaches one) and, if so, the name it
// matches. The comparison ignores case, a leading underscore, a stdcall
// `@N` suffix and an `A`/`W` suffix, so decoration is no way round it. The
// library the symbol comes from and the name the Brava code gives the
// binding play no part.
func ForeignMemoryAPI(sym string) (string, bool) {
	c := canonicalForeignSymbol(sym)
	if n, ok := foreignMemoryAPI[c]; ok {
		return n, true
	}
	for _, suffix := range []string{"a", "w", "exa", "exw", "64"} {
		if strings.HasSuffix(c, suffix) {
			if n, ok := foreignMemoryAPI[strings.TrimSuffix(c, suffix)]; ok {
				return n, true
			}
		}
	}
	return "", false
}
