package lower

import (
	"strconv"
	"strings"
	"testing"

	"bravac/lower/ir"
)

// TestP6InferRemovesTests: a call of a function whose body raises nothing
// loses its test; a call of one that raises keeps it; a cycle with no
// raise raises nothing.
func TestP6InferRemovesTests(t *testing.T) {
	test := func(n int, callee string) []string {
		return []string{
			"  call void " + callee + "()",
			"  %p6w." + strconv.Itoa(n) + " = load i64, ptr @brava_rt_pword, align 8",
			"  %p6z." + strconv.Itoa(n) + " = icmp ne i64 %p6w." + strconv.Itoa(n) + ", 0",
			"  br i1 %p6z." + strconv.Itoa(n) + ", label %p6.l" + strconv.Itoa(n) + ", label %p6.c" + strconv.Itoa(n),
		}
	}
	exit := &ir.BasicBlock{Label: "p6.exit", Lines: []string{"  store i64 1, ptr @brava_rt_pword, align 8", "  ret void"}}
	leaf := &ir.Function{Name: "@leaf", Sig: ir.MustSignature("void @leaf()"), Blocks: []*ir.BasicBlock{{Label: "entry", Lines: []string{"  ret void"}}}}
	cyc := &ir.Function{Name: "@cyc", Sig: ir.MustSignature("void @cyc()"), Blocks: []*ir.BasicBlock{
		{Label: "entry", Lines: test(1, "@cyc")}, {Label: "p6.c1", Lines: []string{"  ret void"}},
		{Label: "p6.l1", Lines: []string{"  br label %p6.exit"}}, exit}}
	bad := &ir.Function{Name: "@bad", Sig: ir.MustSignature("void @bad()"), Blocks: []*ir.BasicBlock{{Label: "entry", Lines: []string{
		"  call void @brava_rt_panic(ptr null, i64 0)", "  ret void"}}}}
	caller := &ir.Function{Name: "@caller", Sig: ir.MustSignature("void @caller()"), Blocks: []*ir.BasicBlock{
		{Label: "entry", Lines: test(1, "@leaf")}, {Label: "p6.c1", Lines: test(2, "@bad")},
		{Label: "p6.c2", Lines: test(3, "@cyc")}, {Label: "p6.c3", Lines: []string{"  ret void"}},
		{Label: "p6.l1", Lines: []string{"  br label %p6.exit"}}, exit}}
	l := &lowerer{b: ir.NewBuilder(ir.NewModule("t")), funcByDecl: nil}
	l.b.Mod.Funcs = []*ir.Function{leaf, cyc, bad, caller}
	l.p6Infer(nil)
	last := func(b *ir.BasicBlock) string { return strings.TrimSpace(b.Lines[len(b.Lines)-1]) }
	if got := last(caller.Blocks[0]); got != "br label %p6.c1" {
		t.Errorf("leaf call: %q", got)
	}
	if got := last(caller.Blocks[1]); !strings.HasPrefix(got, "br i1 %p6z.2") {
		t.Errorf("raising call lost its test: %q", got)
	}
	if got := last(caller.Blocks[2]); got != "br label %p6.c3" {
		t.Errorf("cycle call: %q", got)
	}
}
