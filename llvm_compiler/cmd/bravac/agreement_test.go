package main

import (
	"os"
	"path/filepath"
	"strings"
	"testing"
)

// TestCheckAgreement: a declaration whose types differ from another module's
// definition refuses the link, naming both modules; matching types (whatever
// the attributes and parameter names), internal definitions and
// declarations nothing defines pass (docs/spec/design/llvm_facts_design.md 6.5).
func TestCheckAgreement(t *testing.T) {
	dir := t.TempDir()
	write := func(name, text string) string {
		if err := os.WriteFile(filepath.Join(dir, name+".ll"), []byte(text), 0o644); err != nil {
			t.Fatal(err)
		}
		return filepath.Join(dir, name+".bc")
	}
	rt := write("runtime", "define i64 @brava_rt_read_char(ptr noalias captures(none) %p6.st) #1 {\n"+
		"define internal void @helper(i64 %x) {\n"+
		"@brava_sched_workers = global i64 0, align 8\n")
	good := write("good", "declare i64 @brava_rt_read_char(ptr)\n"+
		"declare {i1, i64} @helper(ptr)\n"+
		"declare void @brava_Elsewhere_f(i64)\n"+
		"declare i64 @llvm.ctpop.i64(i64)\n"+
		"@brava_sched_workers = external global i64, align 8\n")
	if err := checkAgreement([]string{good, rt}); err != nil {
		t.Errorf("agreeing modules refused: %v", err)
	}
	bad := write("bad", "declare {i1, i64} @brava_rt_read_char(ptr noalias captures(none))\n")
	err := checkAgreement([]string{bad, rt})
	if err == nil || !strings.Contains(err.Error(), "E_LINK_AGREEMENT") ||
		!strings.Contains(err.Error(), "@brava_rt_read_char") || !strings.Contains(err.Error(), "bad.ll") ||
		!strings.Contains(err.Error(), "runtime.ll") {
		t.Errorf("a disagreeing declaration: %v, want E_LINK_AGREEMENT naming the symbol and both modules", err)
	}
	badGlobal := write("badg", "@brava_sched_workers = external global i32, align 4\n")
	if err := checkAgreement([]string{badGlobal, rt}); err == nil || !strings.Contains(err.Error(), "@brava_sched_workers") {
		t.Errorf("a disagreeing external global: %v, want E_LINK_AGREEMENT naming it", err)
	}
}
