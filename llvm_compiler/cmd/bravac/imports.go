package main

// The image's import table (#2700). Everything a Brava program delivers is
// the result of compiling Brava: it calls the operating system's concrete
// operations (open a file, make a thread, read a clock) and nothing else.
// No C library, no C-runtime support routine (`__chkstk`), no byte-copy or
// memory-supplying helper the compiler did not write. The linker already
// refuses an undefined name, but a name the operating system's own import
// libraries happen to carry resolves silently, so the build reads the
// finished image: every import must be one a linked module declared with
// `is external` (each is on the closed policy list, check.AllowedHostBinding,
// which gatewayImportLibs enforces) or the one support entry the platform's
// unwinder names. The check runs on every link, whatever it builds.

import (
	"bufio"
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"sort"
	"strings"

	"bravac/check"
)

// importRef is one entry of an image's import table: the library (lower
// case) and the symbol.
type importRef struct{ Lib, Sym string }

func (r importRef) String() string { return r.Lib + "!" + r.Sym }

// supportImports are the imports no module declares: the platform's own
// unwinding entry, which LLVM names in the unwind data of every Windows
// function that has a personality routine. It is the operating system's
// exception dispatch, not the C library's.
var supportImports = []importRef{
	{"ntdll.dll", "__C_specific_handler"},
}

// libcNames are the C library's and the C runtime's names, including the
// helpers the operating system exports under another name (`RtlMoveMemory`
// is a memmove). An image that imports one is refused with a message that
// says why, before the general "not declared" refusal.
var libcNames = []string{
	"memcpy", "memmove", "memset", "memcmp", "memchr", "strlen", "strcmp", "strcpy",
	"wcslen", "malloc", "calloc", "realloc", "free", "qsort", "printf", "sprintf",
	"__chkstk", "_chkstk", "___chkstk_ms", "__security_cookie", "__security_check_cookie",
	"__GSHandlerCheck",
	"RtlMoveMemory", "RtlCopyMemory", "RtlFillMemory", "RtlZeroMemory",
}

// parseCoffImports reads `llvm-readobj --coff-imports` output: an `Import {`
// block per library, `Name: <dll>` then one `Symbol: <name> (<hint>)` line
// per imported name. An import by ordinal has no name and is returned as
// `#<ordinal>`.
func parseCoffImports(out string) []importRef {
	var refs []importRef
	lib := ""
	sc := bufio.NewScanner(strings.NewReader(out))
	for sc.Scan() {
		line := strings.TrimSpace(sc.Text())
		switch {
		case strings.HasPrefix(line, "Name: "):
			lib = strings.ToLower(strings.TrimSpace(strings.TrimPrefix(line, "Name: ")))
		case strings.HasPrefix(line, "Symbol: "):
			sym := strings.TrimSpace(strings.TrimPrefix(line, "Symbol: "))
			if i := strings.LastIndex(sym, " ("); i >= 0 && strings.HasSuffix(sym, ")") {
				sym = sym[:i]
			}
			if strings.HasPrefix(sym, "(") { // an ordinal: `Symbol: (12) (0)` style
				sym = "#" + strings.Trim(sym, "()")
			}
			refs = append(refs, importRef{lib, sym})
		}
	}
	return refs
}

// regionImports are the memory imports an image has: the program's arenas,
// which the runtime takes with VirtualAlloc and gives back with VirtualFree
// (R-16-REGION-1; the fixed mode takes one and keeps it), and the two calls
// that make the fixed mode's region resident, SetProcessWorkingSetSize
// (the working-set quota the lock needs) and VirtualLock (R-16-REGION-9).
// Every other way the operating system gives or pins memory (the Win32
// heap, a further VirtualAlloc-family call, a section, the C library's
// allocators) is refused by name, whatever a module declares.
var regionImports = []importRef{
	{"kernel32.dll", "VirtualAlloc"},
	{"kernel32.dll", "VirtualFree"},
	{"kernel32.dll", "VirtualLock"},
	{"kernel32.dll", "SetProcessWorkingSetSize"},
}

// verifyImports holds an image's imports to the declared set: each must be
// declared or a support import, and none may be a libc name or a memory
// API but the arenas' two. Every violation is listed, sorted, so
// one build shows them all.
func verifyImports(actual []importRef, declared map[importRef]bool) error {
	libc := map[string]bool{}
	for _, n := range libcNames {
		libc[strings.ToLower(n)] = true
	}
	for _, s := range supportImports {
		declared[s] = true
	}
	var bad []string
	for _, r := range actual {
		switch {
		case libc[strings.ToLower(r.Sym)]:
			bad = append(bad, fmt.Sprintf("%s (a C library or C runtime routine; Brava code calls none: write it in Brava)", r))
		case isMemoryImport(r):
			bad = append(bad, fmt.Sprintf("%s (a platform memory API; the program's arenas are its only memory, R-16-REGION-1)", r))
		case !declared[r]:
			bad = append(bad, fmt.Sprintf("%s (no linked module declares it with `is external`)", r))
		}
	}
	if len(bad) == 0 {
		return nil
	}
	sort.Strings(bad)
	return fmt.Errorf("link: the image imports what no Brava code declares, or a routine Brava did not compile (R-16-EXT-5) [E_IMAGE_IMPORT]:\n  %s", strings.Join(bad, "\n  "))
}

// isMemoryImport reports an import that hands out, maps or takes back
// memory (check.MemoryAPIs, check.DynamicResolution) other than the
// region's memory calls (regionImports).
func isMemoryImport(r importRef) bool {
	for _, ok := range regionImports {
		if r == ok {
			return false
		}
	}
	_, bad := check.ForeignMemoryAPI(r.Sym)
	return bad
}

// declaredImports is every `; brava-import <lib> <sym>` the linked modules
// carry: the program's, the libraries', the driver's own and the runtime's.
func declaredImports(user *compiledFile, ctx *compileContext, f flags) (map[importRef]bool, error) {
	inputs := []string{user.bcPath}
	for _, cf := range ctx.compiledFiles {
		if cf.isStdlib && cf.bcPath != "" {
			inputs = append(inputs, cf.bcPath)
		}
	}
	inputs = append(inputs, ctx.extraBCs...)
	rtMods, err := runtimeModules(f.runtime)
	if err != nil {
		return nil, err
	}
	inputs = append(inputs, rtMods...)
	declared := map[importRef]bool{}
	for _, in := range inputs {
		data, err := os.ReadFile(sealedModuleOf(in))
		if err != nil {
			return nil, fmt.Errorf("link: %s has no module beside it to read its imports from: %w", in, err)
		}
		for _, line := range strings.Split(string(data), "\n") {
			rest, ok := strings.CutPrefix(strings.TrimSpace(line), "; brava-import ")
			if !ok {
				continue
			}
			parts := strings.Fields(rest)
			if len(parts) != 2 || !check.AllowedHostBinding("", parts[0], parts[1]) {
				return nil, fmt.Errorf("link: %s records an invalid host binding %q (R-16-CIF-1)", in, rest)
			}
			declared[importRef{strings.ToLower(parts[0]), parts[1]}] = true
		}
	}
	return declared, nil
}

// checkLinkedImports reads the finished Windows image's import table with
// llvm-readobj (beside the linker) and holds it to the modules' declared
// bindings. An image that fails is removed: the build fails. A build that
// cannot read the table fails too, since an unread table proves nothing.
func checkLinkedImports(user *compiledFile, ctx *compileContext, f flags, linker, image string) error {
	capture := f.capture
	if capture == nil {
		// a link entered without compile's defaults (as runLink reads them)
		if f.runner != nil {
			return nil // a test's fake runner made no image to read
		}
		capture = toolCapture(f.toolTimeout)
	}
	if f.fakeTools {
		return nil // a test's fake runner made no image to read
	}
	readobj, err := llvmReadobj(linker)
	if err != nil {
		return err
	}
	declared, err := declaredImports(user, ctx, f)
	if err != nil {
		os.Remove(image)
		return err
	}
	out, err := capture(readobj, "--coff-imports", image)
	if err != nil {
		return fmt.Errorf("link: reading the image's imports with %s: %w", readobj, err)
	}
	if err := verifyImports(parseCoffImports(out), declared); err != nil {
		os.Remove(image)
		return err
	}
	return nil
}

// llvmReadobj is the llvm-readobj of the LLVM installation the linker is
// from.
func llvmReadobj(linker string) (string, error) {
	path, err := exec.LookPath(linker)
	if err != nil {
		return "", fmt.Errorf("link: cannot find the linker %q to read the image's imports: %w", linker, err)
	}
	for _, name := range []string{"llvm-readobj.exe", "llvm-readobj"} {
		p := filepath.Join(filepath.Dir(path), name)
		if _, err := os.Stat(p); err == nil {
			return p, nil
		}
	}
	return "", fmt.Errorf("link: llvm-readobj is not beside %s: the image's imports cannot be checked (#2700)", path)
}
