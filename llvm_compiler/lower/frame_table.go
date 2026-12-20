package lower

import (
	"fmt"
	"strings"

	"bravac/lower/ir"
	"bravac/parse"
)

// ftEntry is one row of the unit's function table: the function's symbol and
// the name a PanicInfo.stack frame reports for it ("" for a runtime function,
// whose frames a stack leaves out). A frame in a function the table does not
// list (a helper the compiler generated, a runtime function) is left out.
type ftEntry struct {
	sym   string
	label string
}

// noteFrameEntry records the function whose body is being defined, for the
// function table (R-15-INFO-1: PanicInfo.stack is the call chain).
func (l *lowerer) noteFrameEntry(sym string, fd *parse.FunctionDecl) {
	label := fd.Name.Name
	if l.runtime {
		label = ""
	}
	if strings.HasPrefix(l.curSig, "internal") {
		if !l.isLinux() {
			return // not kept by the table: a dead internal function must stay removable
		}
		// Linux has no unwind data to give a frame's function its exact
		// start: the lookup takes the greatest table entry at or below the
		// address, so every function needs an entry. An internal one is
		// listed without a name (its frame is left out, as on Windows).
		label = ""
	}
	l.ftEntries = append(l.ftEntries, ftEntry{sym: sym, label: label})
}

// emitFrameTable emits the unit's function table: one { start, name } pair per
// function in the linker section ".bravaft$m". The linker merges the sections of
// every unit between the runtime's ".bravaft$a" and ".bravaft$z" markers, so the
// runtime finds the table of the whole program there and turns the return
// addresses a panic captured into function names when the stack is read
// (brava_rt_panic_symbolize): the unwind data gives the exact start of the function
// a frame is in, and the table gives its name. Costs nothing at a call or a return.
func (l *lowerer) emitFrameTable() {
	if len(l.ftEntries) == 0 {
		return
	}
	if l.staticStrs == nil {
		l.staticStrs = make(map[int]bool)
	}
	var used []string
	for i, e := range l.ftEntries {
		name := "null"
		if e.label != "" {
			sym, _ := l.internString(e.label)
			idx := l.stringIdx[e.label]
			l.staticStrs[idx] = true
			name = staticStringRef(sym[len("@.str."):])
		}
		g := fmt.Sprintf("@brava_ft.%d", i)
		l.b.Mod.AddGlobal(fmt.Sprintf("%s = internal constant { ptr, ptr } { ptr %s, ptr %s }, section %q, align 8",
			g, e.sym, name, l.frameTableSection()))
		used = append(used, "ptr "+g)
	}
	l.usedGlobals = append(l.usedGlobals, used...)
}

// keepEntry is one name of the whole-program link's closed keep list
// (docs/spec/design/llvm_facts_design.md 6.2) and the module that defines it.
type keepEntry struct {
	name    string
	elf     bool
	runtime bool // defined in the runtime's module; else the program unit's
}

// keepList: on COFF the image's toolchain contract (`_fltused`), the TLS
// directory the runtime supplies in place of the CRT's (emitRuntimeThread
// Locals) and the function table's bounds (emitRuntimeLinkData); on ELF the
// table's first entry and the start routine's callee in the runtime, and
// the program's entry. No code refers to them, so LTO would drop them.
var keepList = []keepEntry{
	{"_fltused", false, true},
	{"_tls_index", false, true},
	{"_tls_used", false, true},
	{"_tls_start", false, true},
	{"_tls_end", false, true},
	{"__xl_z", false, true},
	{"brava_ft_begin", false, true},
	{"brava_ft_end", false, true},
	// the stack probe LLVM's code generator calls from a Windows prologue:
	// no IR refers to it, so LTO would drop it (ir.StackProbeSymbol)
	{"brava_stack_probe", false, true},
	{"brava_ft.start", true, true},
	{"brava_rt_linux_start.nr", true, true},
	{"brava_main", true, false},
}

// StackRootRuntime are the runtime's functions the steady-state stack bound
// (R-14-NOALLOC-9, cmd/bravac stackbound.go) reads by name in the
// whole-program module: the fiber entry under every task body, and the
// panic path above a registered sink. Each keeps a frame and a call edge of
// its own there (noinline, kept), so the bound finds it
// (docs/spec/design/llvm_facts_design.md 6.3).
var StackRootRuntime = []string{
	"brava_rt_task_fiber.nr",
	"brava_rt_panic",
	"brava_rt_panic_sink_invoke_protected_slot.nr",
}

// keepStackRoots marks the runtime's StackRootRuntime functions noinline and
// returns their @llvm.used entries. A missing one is a lowerer defect: the
// bound would silently lose a root's prefix.
func (l *lowerer) keepStackRoots() []string {
	var used []string
	for _, name := range StackRootRuntime {
		var fn *ir.Function
		for _, f := range l.b.Mod.Funcs {
			if f.Sig.Name == "@"+name {
				fn = f
				break
			}
		}
		if fn == nil {
			// another runtime unit's: the runtime builder checks that
			// some unit defines every root (rtbuild.go)
			continue
		}
		fn.Sig.AddAttr("noinline")
		used = append(used, "ptr @"+name)
	}
	return used
}

// RuntimeKeepList is the keep list's entries the runtime defines, for an
// ELF (elf) or COFF image: the runtime builder checks that one of its
// units defines each (a unit keeps only those it defines, emitUsed).
func RuntimeKeepList(elf bool) []string {
	var out []string
	for _, e := range keepList {
		if e.elf == elf && e.runtime {
			out = append(out, e.name)
		}
	}
	return out
}

// KeepList is the closed keep list for an ELF (elf) or COFF image: the
// link names each (lld-link /include:, ld.lld -u) and the defining module
// lists it in its @llvm.used (emitUsed).
func KeepList(elf bool) []string {
	var out []string
	for _, e := range keepList {
		if e.elf == elf {
			out = append(out, e.name)
		}
	}
	return out
}

// emitUsed emits the module's one @llvm.used (6.2): the function table's
// entries (emitFrameTable) and the names of the keep list this module
// defines, so neither the unit's optimisation nor the whole-program link
// removes them.
func (l *lowerer) emitUsed() {
	used := append([]string(nil), l.usedGlobals...)
	for _, e := range keepList {
		if e.elf != l.isLinux() {
			continue
		}
		// (a runtime entry: kept by the runtime unit that defines it; the
		// runtime builder checks that one does, rtbuild.go)
		if e.runtime && l.runtime && l.definesSymbol("@"+e.name) || !e.runtime && l.programUnit && l.mangledExists("@"+e.name) {
			used = append(used, "ptr @"+e.name)
		}
	}
	if l.runtime {
		used = append(used, l.keepStackRoots()...)
	}
	if len(used) == 0 {
		return
	}
	l.b.Mod.AddGlobal(fmt.Sprintf("@llvm.used = appending global [%d x ptr] [%s], section \"llvm.metadata\"",
		len(used), strings.Join(used, ", ")))
}

// frameTableSection is the linker section of a unit's function-table
// entries: COFF merges `.bravaft$m` between the runtime's `$a` and `$z`
// markers; on ELF the section `bravaft` is bounded by the linker's
// `__start_bravaft` / `__stop_bravaft`.
func (l *lowerer) frameTableSection() string {
	if l.isLinux() {
		return "bravaft"
	}
	return ".bravaft$m"
}

// emitFrameTableRemainder (Linux) gives every function the table does not
// list yet (a thunk, a `.nr` variant, a text-defined helper, a naked
// start-up routine) a nameless entry: the lookup takes the greatest entry
// at or below a return address, so a function without one would be
// reported as the listed function before it. The entries are kept by
// @llvm.compiler.used beside the main table's @llvm.used.
func (l *lowerer) emitFrameTableRemainder() {
	if !l.isLinux() {
		return
	}
	listed := make(map[string]bool, len(l.ftEntries))
	for _, e := range l.ftEntries {
		listed[e.sym] = true
	}
	var used []string
	text := l.b.Mod.String()
	for _, line := range strings.Split(text, "\n") {
		if !strings.HasPrefix(line, "define ") {
			continue
		}
		m := p6DefineRe.FindStringSubmatch(line)
		if m == nil || listed[m[1]] || strings.HasPrefix(m[1], "@llvm.") {
			continue
		}
		if strings.HasPrefix(line, "define internal") && strings.Count(text, m[1]+"(")+strings.Count(text, m[1]+",")+strings.Count(text, m[1]+" ")+strings.Count(text, m[1]+")") <= 1 {
			continue // an internal function nothing refers to: left to be removed, not kept alive by an entry
		}
		listed[m[1]] = true
		g := fmt.Sprintf("@brava_ft.x%d", len(used))
		l.b.Mod.AddGlobal(fmt.Sprintf("%s = internal constant { ptr, ptr } { ptr %s, ptr null }, section %q, align 8",
			g, m[1], l.frameTableSection()))
		used = append(used, "ptr "+g)
	}
	if len(used) > 0 {
		l.b.Mod.AddGlobal(fmt.Sprintf("@llvm.compiler.used = appending global [%d x ptr] [%s], section \"llvm.metadata\"",
			len(used), strings.Join(used, ", ")))
	}
}

// definesSymbol reports whether the module defines the function or global
// sym (with its `@`).
func (l *lowerer) definesSymbol(sym string) bool {
	for _, fn := range l.b.Mod.Funcs {
		if fn.Sig.Name == sym {
			return true
		}
	}
	for _, g := range l.b.Mod.Globals {
		if strings.HasPrefix(g, sym+" = ") && !strings.Contains(g, " external ") {
			return true
		}
		// a function a helper wrote whole (define ... @sym(...) ...)
		if strings.HasPrefix(g, "define ") && strings.Contains(g, sym+"(") {
			return true
		}
	}
	return false
}
