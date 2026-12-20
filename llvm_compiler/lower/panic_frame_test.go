package lower

import (
	"testing"

	"bravac/lower/ir"
)

// TestKeepRaiserFrames: a function holding a `panic` keeps a frame of its
// own only when a raise can pass through it (finding #2330): a call of a
// callee that may raise, or a resumed panic. Its own raise sites (which
// record it as the chain's head) and the prologue's StackExhausted do not
// count; a frame-guarded raiser is judged by its `.frame` body and its
// guard is marked.
func TestKeepRaiserFrames(t *testing.T) {
	fn := func(sym string, blocks ...*ir.BasicBlock) *p6Def {
		return &p6Def{sym: sym, fn: &ir.Function{Name: sym, Sig: ir.Signature{Name: sym}, Blocks: blocks}}
	}
	blk := func(label string, lines ...string) *ir.BasicBlock {
		return &ir.BasicBlock{Label: label, Lines: lines}
	}
	ovf := blk(".stk.ovf", "  call void @brava_rt_panic(ptr @.m, i64 0) "+p6RaiseMark)
	defs := map[string]*p6Def{
		"@leaf": fn("@leaf", blk("entry",
			"  call void @brava_rt_panic_head(ptr @leaf)",
			"  %s = call i1 @brava_rt_panic_index_out_of_range() "+p6RaiseMark), ovf),
		"@through": fn("@through", blk("entry",
			"  %r = call i1 @callee(i64 1)",
			"  call void @brava_rt_panic_site(ptr @.s, i64 3, ptr @through)",
			"  %s = call i1 @brava_rt_panic_user(ptr @.s, i64 0) "+p6RaiseMark)),
		"@resumes": fn("@resumes", blk("entry",
			"  %s = call i1 @brava_rt_panic_resume() "+p6RaiseMark)),
		"@quiet":         fn("@quiet", blk("entry", "  call void @quiet_callee()")),
		"@guarded":       fn("@guarded", blk(".stk.entry", "  %r = call i1 @guarded.frame()")),
		"@guarded.frame": fn("@guarded.frame", blk("entry", "  %r = call i1 @callee(i64 2)")),
	}
	l := &lowerer{raiserSyms: map[string]bool{"@leaf": true, "@through": true, "@resumes": true, "@quiet": true, "@guarded": true}}
	mayRaise := func(c string) bool { return c == "@callee" || c == "@guarded.frame" }
	l.keepRaiserFrames(defs, mayRaise)
	want := map[string]bool{"@leaf": false, "@through": true, "@resumes": true, "@quiet": false, "@guarded": true, "@guarded.frame": false}
	for sym, keep := range want {
		if got := defs[sym].fn.Sig.HasAttr("noinline"); got != keep {
			t.Errorf("%s: noinline %v, want %v", sym, got, keep)
		}
	}
}
