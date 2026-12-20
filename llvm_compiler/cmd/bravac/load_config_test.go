package main

import (
	"debug/pe"
	"encoding/binary"
	"os"
	"os/exec"
	"path/filepath"
	"runtime"
	"strings"
	"testing"
)

func TestDriverWindowsSystemImportConfig(t *testing.T) {
	if runtime.GOOS != "windows" {
		t.Skip("requires Windows execution")
	}
	for _, tool := range []string{optPath, llcPath, lldPath} {
		if _, err := os.Stat(tool); err != nil {
			t.Skipf("LLVM tool not found: %s", tool)
		}
	}
	root := e2eModuleRoot(t)
	rtObj := filepath.Join(root, "runtime", "runtime.obj")
	if _, err := os.Stat(rtObj); err != nil {
		t.Skipf("runtime object not found: %s", rtObj)
	}
	dir := t.TempDir()
	source := filepath.Join(dir, "load_config.brava")
	writeFile(t, source, `use Io

function main() require none ensure none is
    Io.print_line("system imports ready")
end main
`)
	if err := run([]string{"--prove", "--stdlib", filepath.Join(root, "..", "standard_source"),
		"--out", dir, "--link", "--runtime", rtObj, "--opt", optPath, "--llc", llcPath,
		"--linker", lldPath, source}); err != nil {
		t.Fatal(err)
	}
	exe := filepath.Join(dir, "load_config.exe")
	if got := dependentLoadFlags(t, exe); got != 0x800 {
		t.Fatalf("DependentLoadFlags = %#x, want LOAD_LIBRARY_SEARCH_SYSTEM32 (0x800)", got)
	}
	output, err := exec.Command(exe).CombinedOutput()
	if err != nil || strings.TrimSpace(string(output)) != "system imports ready" {
		t.Fatalf("compiled executable returned %v\n%s", err, output)
	}
}

func dependentLoadFlags(t *testing.T, exe string) uint16 {
	t.Helper()
	const dependentLoadFlagsOffset = 78
	file, err := pe.Open(exe)
	if err != nil {
		t.Fatal(err)
	}
	defer file.Close()
	header, ok := file.OptionalHeader.(*pe.OptionalHeader64)
	if !ok {
		t.Fatal("want a PE32+ executable")
	}
	config := header.DataDirectory[pe.IMAGE_DIRECTORY_ENTRY_LOAD_CONFIG]
	if config.Size < dependentLoadFlagsOffset+2 {
		t.Fatalf("load configuration too short: %d bytes", config.Size)
	}
	for _, section := range file.Sections {
		if config.VirtualAddress < section.VirtualAddress {
			continue
		}
		offset := uint64(config.VirtualAddress-section.VirtualAddress) + dependentLoadFlagsOffset
		if offset+2 > uint64(section.Size) {
			continue
		}
		data, err := section.Data()
		if err != nil {
			t.Fatal(err)
		}
		return binary.LittleEndian.Uint16(data[offset : offset+2])
	}
	t.Fatal("load configuration is outside the file sections")
	return 0
}
