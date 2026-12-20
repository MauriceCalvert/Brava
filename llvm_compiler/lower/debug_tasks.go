package lower

import (
	"fmt"
	"strconv"
	"strings"

	"bravac/check"
	"bravac/parse"
)

// Record the Windows x64 integer registers and a PC at one
// instruction in the scheduler frame. Suspending the fiber keeps its
// stack and unwind information alive. This snapshot is only for inspection.
func (l *lowerer) emitWindowsTaskRegisters(address string) {
	// PE unwind plans use LLDB's native register numbers.
	registers := []string{"rax", "rbx", "rcx", "rdx", "rdi", "rsi", "rbp", "rsp", "r8", "r9", "r10", "r11", "r12", "r13", "r14", "r15"}
	var instructions []string
	for i, reg := range registers {
		instructions = append(instructions, fmt.Sprintf("movq %%%s, %d($0)", reg, i*8))
	}
	instructions = append(instructions, "leaq 0f(%rip), %rax",
		fmt.Sprintf("movq %%rax, %d($0)", len(registers)*8), "movq 0($0), %rax", "0:")
	l.b.Emit("call void asm sideeffect \"%s\", \"{r10},~{rax},~{memory}\"(ptr %s)",
		strings.Join(instructions, `\0A\09`), address)
}

// emitDebuggerTaskLayout describes the image's scheduler for an external
// reader. The offsets come from the same declarations the scheduler uses.
func (l *lowerer) emitDebuggerTaskLayout(pkg *parse.Package) {
	const symbol = "brava_debug_task_layout"
	// the runtime's entry describes it, from the constants of whichever
	// unit of the runtime declares them (the entry links them all)
	if !l.runtimeEntry || !l.declaredExterns[staticBlockGlobal] {
		return
	}
	constants := []string{"STATIC_SCHED", "Sched.head", "T_NEXT", "T_ID", "TASK_STATE",
		"T_WAIT_KIND", "T_ACTIVE", "T_FIBER"}
	values := make(map[string]int64)
	collect := func(cr *check.CheckResult, zones ...[]parse.PackageEntry) {
		for _, zone := range zones {
			for _, e := range zone {
				if decl, ok := e.Decl.(*parse.ConstDecl); ok {
					if v := check.StaticConst(cr, decl); v != nil {
						values[decl.Name.Name] = v.Word
					}
				}
			}
		}
	}
	collect(l.cr, pkg.Internal, pkg.Public)
	for _, ext := range l.externs {
		if ext.IsRuntime && ext.Pkg != nil && ext.CR != nil {
			collect(ext.CR, ext.Pkg.Public)
		}
	}
	words := []string{"i64 1", "i64 ptrtoint (ptr " + staticBlockGlobal + " to i64)"}
	for _, name := range constants {
		if rec, field, ok := strings.Cut(name, "."); ok {
			// a runtime record's field (R-16-INTR-17): its offset, as the
			// record's layout places it
			gl, found := l.groupLayouts[rec]
			i, has := gl.fieldIndex(field)
			if !found || !has {
				panic("lower: missing runtime debugger layout field " + name)
			}
			words = append(words, fmt.Sprintf("i64 ptrtoint (ptr getelementptr (%%%s, ptr null, i32 0, i32 %d) to i64)", gl.typeName, gl.slot(i)))
			continue
		}
		offset, ok := values[name]
		if !ok {
			panic("lower: missing runtime debugger layout constant " + name)
		}
		words = append(words, "i64 "+strconv.FormatInt(offset, 10))
	}
	if l.isLinux() {
		words = append(words, "i64 1")
		for _, name := range []string{"FB_STACK", "FB_BYTES"} {
			offset, ok := values[name]
			if !ok {
				panic("lower: missing runtime debugger layout constant " + name)
			}
			words = append(words, "i64 "+strconv.FormatInt(offset, 10))
		}
	} else {
		words[0] = "i64 3"
		words = append(words, "i64 2")
		for _, name := range []string{"T_DEBUG_STACK_COUNT", "T_DEBUG_STACK_PCS", "DEBUG_STACK_FRAMES", "T_DEBUG_STACK_REGISTERS", "DEBUG_STACK_REGISTERS"} {
			offset, ok := values[name]
			if !ok {
				panic("lower: missing runtime debugger layout constant " + name)
			}
			words = append(words, "i64 "+strconv.FormatInt(offset, 10))
		}
	}
	d := l.debug
	word := d.unique("!DIBasicType(name: \"i64\", size: 64, encoding: DW_ATE_unsigned)")
	subrange := d.unique(fmt.Sprintf("!DISubrange(count: %d)", len(words)))
	elements := d.unique("!{" + subrange + "}")
	typ := d.unique(fmt.Sprintf("!DICompositeType(tag: DW_TAG_array_type, baseType: %s, size: %d, elements: %s)", word, len(words)*64, elements))
	expr := d.global(symbol, d.file(pkg.Files[0].Name), typ, 0, false, 0)
	l.b.Mod.AddGlobal(fmt.Sprintf("@%s = constant [%d x i64] [%s], align 8, !dbg %s",
		symbol, len(words), strings.Join(words, ", "), expr))
}
