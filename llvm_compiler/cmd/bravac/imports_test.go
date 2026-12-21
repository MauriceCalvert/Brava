package main

import (
	"strings"
	"testing"
)

// The output of `llvm-readobj --coff-imports` on an image that still
// imported `__chkstk` from ntdll (bin/brava-display-windows.exe before
// #2700), trimmed to the entries the tests use.
const readobjImports = `
File: brava-display-windows.exe
Format: COFF-x86-64
Arch: x86_64
AddressSize: 64bit
Import {
  Name: kernel32.dll
  ImportLookupTableRVA: 0x1B0320
  ImportAddressTableRVA: 0x1B0790
  Symbol: CloseHandle (0)
  Symbol: CreateFileW (0)
}
Import {
  Name: KERNEL32.dll
  ImportLookupTableRVA: 0x1B0320
  ImportAddressTableRVA: 0x1B0790
  Symbol: WriteFile (0)
}
Import {
  Name: ntdll.dll
  ImportLookupTableRVA: 0x1B0640
  ImportAddressTableRVA: 0x1B0AB0
  Symbol: NtOpenFile (0)
  Symbol: __chkstk (0)
}
`

func TestParseCoffImports(t *testing.T) {
	got := parseCoffImports(readobjImports)
	want := []importRef{
		{"kernel32.dll", "CloseHandle"}, {"kernel32.dll", "CreateFileW"},
		{"kernel32.dll", "WriteFile"},
		{"ntdll.dll", "NtOpenFile"}, {"ntdll.dll", "__chkstk"},
	}
	if len(got) != len(want) {
		t.Fatalf("parsed %v, want %v", got, want)
	}
	for i := range want {
		if got[i] != want[i] {
			t.Errorf("import %d: %v, want %v", i, got[i], want[i])
		}
	}
}

func declare(refs ...importRef) map[importRef]bool {
	m := map[importRef]bool{}
	for _, r := range refs {
		m[r] = true
	}
	return m
}

// TestVerifyImportsRefusesWhatBravaDoesNotCompile (#2700): an image whose
// import table holds a C-runtime support routine, a byte-copy helper or any
// name no linked module declares is refused, each violation named; one that
// holds only declared concrete operations (and the unwinder's entry) passes.
func TestVerifyImportsRefusesWhatBravaDoesNotCompile(t *testing.T) {
	declared := declare(
		importRef{"kernel32.dll", "CloseHandle"}, importRef{"kernel32.dll", "CreateFileW"},
		importRef{"kernel32.dll", "WriteFile"}, importRef{"ntdll.dll", "NtOpenFile"})
	actual := parseCoffImports(readobjImports)

	err := verifyImports(actual, declared)
	if err == nil || !strings.Contains(err.Error(), "E_IMAGE_IMPORT") || !strings.Contains(err.Error(), "ntdll.dll!__chkstk") ||
		!strings.Contains(err.Error(), "C library or C runtime routine") {
		t.Fatalf("an image importing __chkstk: %v, want it refused as a C runtime routine", err)
	}
	if strings.Contains(err.Error(), "CloseHandle") {
		t.Errorf("a declared import was reported: %v", err)
	}

	// without __chkstk the same image passes, and the unwinder's entry needs no declaration
	clean := append(actual[:4:4], importRef{"ntdll.dll", "__C_specific_handler"})
	if err := verifyImports(clean, declared); err != nil {
		t.Errorf("declared concrete imports refused: %v", err)
	}

	// a name nobody declared, though no C library's: refused by the closed list
	odd := append(actual[:4:4], importRef{"kernel32.dll", "VirtualProtect"})
	if err := verifyImports(odd, declare()); err == nil || !strings.Contains(err.Error(), "kernel32.dll!VirtualProtect") ||
		!strings.Contains(err.Error(), "no linked module declares it") {
		t.Errorf("an undeclared import: %v", err)
	}

	// the libc names are refused even when something declared them
	for _, n := range []string{"memcpy", "RtlMoveMemory", "malloc", "___chkstk_ms"} {
		r := importRef{"ntdll.dll", n}
		if err := verifyImports([]importRef{r}, declare(r)); err == nil || !strings.Contains(err.Error(), "C library or C runtime routine") {
			t.Errorf("%s declared but not refused: %v", n, err)
		}
	}
}

// TestVerifyImportsMemoryRegion (R-16-REGION-1, R-16-REGION-9): the
// region's four calls (the arenas' VirtualAlloc and VirtualFree, and the
// residency of the fixed region, VirtualLock and SetProcessWorkingSetSize)
// are the only memory APIs an image may import; the heap and mapping calls,
// the other residency and release calls are refused even when a module
// declares them.
func TestVerifyImportsMemoryRegion(t *testing.T) {
	for _, n := range []string{"VirtualAlloc", "VirtualFree", "VirtualLock", "SetProcessWorkingSetSize"} {
		region := importRef{"kernel32.dll", n}
		if err := verifyImports([]importRef{region}, declare(region)); err != nil {
			t.Errorf("the arenas' %s was refused: %v", n, err)
		}
	}
	for _, n := range []string{"HeapAlloc", "HeapFree", "GetProcessHeap", "VirtualAllocEx", "VirtualFreeEx", "MapViewOfFile", "VirtualUnlock", "SetProcessWorkingSetSizeEx", "mlockall"} {
		r := importRef{"kernel32.dll", n}
		if err := verifyImports([]importRef{r}, declare(r)); err == nil || !strings.Contains(err.Error(), "platform memory API") {
			t.Errorf("%s declared but not refused as a memory API: %v", n, err)
		}
	}
}
