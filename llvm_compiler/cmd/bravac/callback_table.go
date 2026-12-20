package main

import (
	"fmt"
	"os"
	"path/filepath"
	"regexp"
	"strings"
)

// The table of callback entry points (R-16-CB-18, #2700). A callback value
// is the C function pointer a foreign library calls: its address must be
// code that loads the value's record and the declaration's trampoline and
// jumps to the trampoline. The image carries that code ready made, one
// fixed entry per callback value the program may construct, in the
// read-execute text of the program; the run time fills in two data arrays
// (the record and the trampoline of each entry) and never writes code.
//
// The program's link fragment defines the table, since only the build knows
// how many values the program declares (the manifest's `callback_values`,
// R-14-MANIFEST-24, or `-callback-values`). The runtime finds it through
// four words the fragment always defines (the declared count and the three
// addresses; all 0 when nothing is declared): Runtime/RtCallbacksL0 reads
// them with brava.link_word.

// callbackEntryBytes is the size of one entry of the table. The entry of
// index i is at table + i*callbackEntryBytes, so a callback value's index is
// (its address - the table's) / callbackEntryBytes
// (Runtime/RtCallbacksL0, cb_obj). The runtime holds the same number
// (CB_ENTRY_BYTES).
const callbackEntryBytes = 32

// callbackValues is the number of callback values the build declares:
// `-callback-values` when given, else the manifest's `callback_values`;
// 0 when neither declares any.
func callbackValues(ctx *compileContext) int {
	if ctx == nil {
		return 0
	}
	if ctx.flags.callbackValues > 0 {
		return ctx.flags.callbackValues
	}
	if ctx.Manifest != nil {
		return ctx.Manifest.CallbackValues
	}
	return 0
}

// callbackTableFragment is the part of the program's link fragment that
// defines the callback table of n entries and the four words naming it
// (n = 0: the words, all 0, and no table). Each entry is
//
//	mov r10, [records + 8*i]     ; the value's record: the trampoline's `nest`
//	mov r11, [targets + 8*i]     ; the declaration's trampoline
//	jmp r11
//
// padded to callbackEntryBytes with int3. The arrays are the only writable
// part; the table function takes their addresses as operands, so they stay
// with it. A build that declares none gets no table: an entry costs 48
// bytes of the image (32 of code, 16 of data), which is why the number is
// the program's to state.
func callbackTableFragment(n int) string {
	var sb strings.Builder
	sb.WriteString("\n; R-16-CB-18 / R-14-MANIFEST-24: the table of callback entry points\n")
	fmt.Fprintf(&sb, "@brava_cb_values = global i64 %d, align 8\n", n)
	if n == 0 {
		sb.WriteString("@brava_cb_table_base = global i64 0, align 8\n")
		sb.WriteString("@brava_cb_records_base = global i64 0, align 8\n")
		sb.WriteString("@brava_cb_targets_base = global i64 0, align 8\n")
		return sb.String()
	}
	fmt.Fprintf(&sb, "@brava_cb_records = dso_local global [%d x ptr] zeroinitializer, align 8\n", n)
	fmt.Fprintf(&sb, "@brava_cb_targets = dso_local global [%d x ptr] zeroinitializer, align 8\n", n)
	// (`dso_local`: an operand of the table's asm must be a symbol the image
	// binds itself, on ELF as on COFF. `${0:P}` prints the operand's symbol
	// without a `$`: the entry's displacement is relative to the instruction
	// pointer, resolved by the linker; the counter keeps each entry's slot)
	fmt.Fprintf(&sb, "define void @brava_cb_table() naked noinline nounwind align %d {\n", callbackEntryBytes)
	fmt.Fprintf(&sb, "  call void asm sideeffect \".set .Lbrava_cb_i, 0\\0A\\09.rept %d\\0A\\09.p2align 5, 0xCC\\0A\\09"+
		"mov ${0:P}+8*.Lbrava_cb_i(%%rip), %%r10\\0A\\09mov ${1:P}+8*.Lbrava_cb_i(%%rip), %%r11\\0A\\09jmp *%%r11\\0A\\09"+
		".set .Lbrava_cb_i, .Lbrava_cb_i+1\\0A\\09.endr\\0A\\09.p2align 5, 0xCC\", \"i,i,~{memory}\"(ptr @brava_cb_records, ptr @brava_cb_targets)\n", n)
	sb.WriteString("  unreachable\n}\n")
	sb.WriteString("@brava_cb_table_base = global i64 ptrtoint (ptr @brava_cb_table to i64), align 8\n")
	sb.WriteString("@brava_cb_records_base = global i64 ptrtoint (ptr @brava_cb_records to i64), align 8\n")
	sb.WriteString("@brava_cb_targets_base = global i64 ptrtoint (ptr @brava_cb_targets to i64), align 8\n")
	return sb.String()
}

// constructsCallback reports a module that constructs a callback value: a
// call of the runtime's cb_new.
var constructsCallback = regexp.MustCompile(`call [^\n]*@brava_rt_cb_new\(`)

// checkCallbackValues is E_CALLBACK_VALUES_UNDECLARED (R-16-CB-18): a
// program that constructs callback values declares how many, since the
// image's table of callback entry points is that long. It reads the sealed
// module of every unit of the link but the runtime's (which defines
// cb_new and constructs nothing).
func checkCallbackValues(ctx *compileContext, inputs []string, rtObj string) error {
	if callbackValues(ctx) > 0 {
		return nil
	}
	rtMods := map[string]bool{}
	if mods, err := runtimeModules(rtObj); err == nil {
		for _, m := range mods {
			rtMods[filepath.Clean(sealedModuleOf(m))] = true
		}
	}
	for _, in := range inputs {
		mod := sealedModuleOf(in)
		if rtMods[filepath.Clean(mod)] {
			continue
		}
		data, err := os.ReadFile(mod)
		if err != nil {
			continue // (the seal check refuses a missing module)
		}
		if constructsCallback.Match(data) {
			return fmt.Errorf("link: %s constructs callback values and the build declares none: state the most the program "+
				"constructs over its whole run in its manifest (callback_values, R-14-MANIFEST-24) or with "+
				"-callback-values (R-16-CB-18) [E_CALLBACK_VALUES_UNDECLARED]", filepath.Base(mod))
		}
	}
	return nil
}
