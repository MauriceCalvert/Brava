package check

import "testing"

// A foreign binding names no memory API, however it is dressed.
func TestForeignMemoryAPI(t *testing.T) {
	bad := []string{
		"malloc", "calloc", "realloc", "free", "_malloc", "MALLOC", "_aligned_malloc",
		"HeapAlloc", "HeapAlloc@12", "_HeapAlloc@12", "heapalloc", "HeapCreate",
		"VirtualAlloc", "VirtualAllocEx", "VirtualAlloc2", "NtAllocateVirtualMemory",
		"CreateFileMappingW", "CreateFileMappingA", "CreateFileMapping", "MapViewOfFile", "MapViewOfFile3",
		"AllocateUserPhysicalPages", "CreateEnclave", "CoTaskMemAlloc", "GlobalAlloc", "LocalAlloc",
		"mmap", "mmap64", "brk", "sbrk", "shmat", "shm_open", "memfd_create", "userfaultfd", "posix_memalign",
		"GetProcAddress", "LoadLibraryA", "LoadLibraryExW", "dlopen", "dlsym", "syscall",
	}
	for _, s := range bad {
		if _, ok := ForeignMemoryAPI(s); !ok {
			t.Errorf("%q not refused", s)
		}
	}
	good := []string{"CreateThread", "WaitForSingleObject", "GetExitCodeThread", "RtlMoveMemory",
		"SDL_Init", "GetCurrentProcessId", "GetModuleHandleW", "GetModuleHandleA", "memcpy", "strlen", "printf", "freeaddrinfo", "allocate_report"}
	for _, s := range good {
		if n, ok := ForeignMemoryAPI(s); ok {
			t.Errorf("%q refused as %q", s, n)
		}
	}
}
