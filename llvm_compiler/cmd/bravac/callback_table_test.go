package main

import (
	"os"
	"path/filepath"
	"regexp"
	"strings"
	"testing"

	pkgiface "bravac/pkg"
)

// R-16-CB-18: the declared number is -callback-values when given, else the
// manifest's callback_values, else 0.
func TestCallbackValuesDeclared(t *testing.T) {
	if n := callbackValues(nil); n != 0 {
		t.Errorf("no context: %d", n)
	}
	ctx := &compileContext{Manifest: &pkgiface.Manifest{CallbackValues: 7}}
	if n := callbackValues(ctx); n != 7 {
		t.Errorf("manifest 7: %d", n)
	}
	ctx.flags.callbackValues = 3
	if n := callbackValues(ctx); n != 3 {
		t.Errorf("flag 3 over manifest 7: %d, want the flag", n)
	}
	if n := callbackValues(&compileContext{}); n != 0 {
		t.Errorf("nothing declared: %d", n)
	}
}

// The link fragment of a program that declares N values defines the table
// of N entries and the two arrays of N slots, and names all three by words;
// a program that declares none defines the words as 0 and no table.
func TestCallbackTableFragment(t *testing.T) {
	frag, err := emitFloorDeliverFragment(&compileContext{Manifest: &pkgiface.Manifest{CallbackValues: 5}})
	if err != nil {
		t.Fatal(err)
	}
	for _, want := range []string{
		"@brava_cb_values = global i64 5, align 8",
		"@brava_cb_records = dso_local global [5 x ptr] zeroinitializer",
		"@brava_cb_targets = dso_local global [5 x ptr] zeroinitializer",
		"define void @brava_cb_table() naked noinline nounwind align 32",
		".rept 5",
		"@brava_cb_table_base = global i64 ptrtoint (ptr @brava_cb_table to i64)",
		"@brava_cb_records_base = global i64 ptrtoint (ptr @brava_cb_records to i64)",
		"@brava_cb_targets_base = global i64 ptrtoint (ptr @brava_cb_targets to i64)",
	} {
		if !strings.Contains(frag, want) {
			t.Errorf("a program declaring 5 callback values: fragment lacks %q", want)
		}
	}
	// the entry is the one the runtime indexes: 32 bytes, read-execute code
	if !strings.Contains(frag, ".p2align 5") || callbackEntryBytes != 32 {
		t.Errorf("the entry is not 32 bytes aligned to 32")
	}

	// the flag wins over the manifest
	frag, err = emitFloorDeliverFragment(&compileContext{
		Manifest: &pkgiface.Manifest{CallbackValues: 5}, flags: flags{callbackValues: 9}})
	if err != nil {
		t.Fatal(err)
	}
	if !strings.Contains(frag, "@brava_cb_records = dso_local global [9 x ptr]") {
		t.Errorf("-callback-values 9 over callback_values 5:\n%s", frag)
	}

	// none declared: the words, all zero, and no table
	frag, err = emitFloorDeliverFragment(&compileContext{Manifest: &pkgiface.Manifest{}})
	if err != nil {
		t.Fatal(err)
	}
	for _, want := range []string{
		"@brava_cb_values = global i64 0, align 8",
		"@brava_cb_table_base = global i64 0, align 8",
		"@brava_cb_records_base = global i64 0, align 8",
		"@brava_cb_targets_base = global i64 0, align 8",
	} {
		if !strings.Contains(frag, want) {
			t.Errorf("no callback values declared: fragment lacks %q", want)
		}
	}
	for _, none := range []string{"@brava_cb_table()", "@brava_cb_records =", "@brava_cb_targets =", "asm sideeffect \".set .Lbrava_cb_i"} {
		if strings.Contains(frag, none) {
			t.Errorf("no callback values declared: fragment holds %q", none)
		}
	}
}

// Every entry of the table is reachable by the runtime's arithmetic: the
// fragment's asm repeats one 32-byte entry N times with a counter for the
// slot.
func TestCallbackTableEntryShape(t *testing.T) {
	frag := callbackTableFragment(3)
	re := regexp.MustCompile(`mov \$\{0:P\}\+8\*\.Lbrava_cb_i\(%rip\), %r10.*mov \$\{1:P\}\+8\*\.Lbrava_cb_i\(%rip\), %r11.*jmp \*%r11`)
	if !re.MatchString(frag) {
		t.Errorf("the entry does not load the record into r10 and the trampoline into r11 and jump:\n%s", frag)
	}
	if !strings.Contains(frag, "\"i,i,~{memory}\"(ptr @brava_cb_records, ptr @brava_cb_targets)") {
		t.Errorf("the table does not take its arrays as operands (they would not stay with it):\n%s", frag)
	}
}

// E_CALLBACK_VALUES_UNDECLARED: a unit of the link that constructs a
// callback value with nothing declared fails the link; a declaration (the
// manifest's or the flag's), a unit that only declares the runtime function
// and the runtime's own module do not.
func TestCheckCallbackValues(t *testing.T) {
	dir := t.TempDir()
	unit := func(name, body string) string {
		bc := filepath.Join(dir, name+".bc")
		if err := os.WriteFile(filepath.Join(dir, name+".ll"), []byte(body), 0o600); err != nil {
			t.Fatal(err)
		}
		return bc
	}
	constructs := unit("uses", "define void @f() {\n  %p = call ptr @brava_rt_cb_new(i64 1, i64 0, i64 0, i64 1, ptr @t)\n  ret void\n}\n")
	declares := unit("declares", "declare ptr @brava_rt_cb_new(i64, i64, i64, i64, ptr)\ndefine void @g() {\n  ret void\n}\n")
	runtime := unit("runtime", "define ptr @brava_rt_cb_new(i64 %a, i64 %b, i64 %c, i64 %d, ptr %e) {\n  ret ptr null\n}\ndefine void @h() {\n  %p = call ptr @brava_rt_cb_new(i64 1, i64 0, i64 0, i64 1, ptr null)\n  ret void\n}\n")
	rtObj := filepath.Join(dir, "runtime.obj")
	if err := os.WriteFile(filepath.Join(dir, "runtime.units"), []byte("runtime.bc\n"), 0o600); err != nil {
		t.Fatal(err)
	}

	none := &compileContext{Manifest: &pkgiface.Manifest{}}
	err := checkCallbackValues(none, []string{constructs, declares, runtime}, rtObj)
	if err == nil || !strings.Contains(err.Error(), "E_CALLBACK_VALUES_UNDECLARED") || !strings.Contains(err.Error(), "uses.ll") {
		t.Errorf("a unit that constructs callback values, none declared: %v", err)
	}
	if err := checkCallbackValues(none, []string{declares, runtime}, rtObj); err != nil {
		t.Errorf("no unit constructs a callback value (a declaration, and the runtime's own call): %v", err)
	}
	if err := checkCallbackValues(&compileContext{Manifest: &pkgiface.Manifest{CallbackValues: 2}}, []string{constructs, runtime}, rtObj); err != nil {
		t.Errorf("the manifest declares callback values: %v", err)
	}
	if err := checkCallbackValues(&compileContext{Manifest: &pkgiface.Manifest{}, flags: flags{callbackValues: 2}}, []string{constructs, runtime}, rtObj); err != nil {
		t.Errorf("-callback-values declares them: %v", err)
	}
}
