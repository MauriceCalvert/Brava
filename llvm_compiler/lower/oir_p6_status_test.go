package lower

import (
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"regexp"
	"strconv"
	"strings"
	"testing"

	"bravac/check"
	"bravac/diag"
	"bravac/lower/ir"
	"bravac/parse"
)

// p6WordTestLines is p6Text's test of the word after a call.
func p6WordTestLines(call string, n int) []string {
	s := strconv.Itoa(n)
	return []string{
		"  " + call,
		"  %p6w." + s + " = load i64, ptr @brava_rt_pword, align 8",
		"  %p6z." + s + " = icmp ne i64 %p6w." + s + ", 0",
		"  br i1 %p6z." + s + ", label %p6.l" + s + ", label %p6.c" + s + ", !prof !7006",
	}
}

func p6Stub(n int, to string) *ir.BasicBlock {
	return &ir.BasicBlock{Label: "p6.l" + strconv.Itoa(n), Lines: []string{
		"  store i64 0, ptr @brava_rt_pword, align 8", "  br label %" + to}}
}

func p6ExitBlock(ret string) *ir.BasicBlock {
	return &ir.BasicBlock{Label: "p6.exit", Lines: []string{"  store i64 1, ptr @brava_rt_pword, align 8", "  " + ret}}
}

func p6StatusLowerer(funcs []*ir.Function, raises map[string]bool) *lowerer {
	l := &lowerer{b: ir.NewBuilder(ir.NewModule("t")), oirAuto: &oirAutoState{}, rtFacts: testRuntimeFacts}
	l.b.Mod.Funcs = funcs
	l.p6Raises = raises
	// (each function is named by the unit's interface, as a declared
	// Brava function is)
	l.funcByDecl = map[*parse.FunctionDecl]funcEntry{}
	for _, fn := range funcs {
		l.funcByDecl[&parse.FunctionDecl{}] = funcEntry{mangled: p6Sym(fn)}
	}
	return l
}

func p6FnText(fn *ir.Function) string {
	var b strings.Builder
	b.WriteString("define " + fn.Sig.String() + " {\n")
	for _, bl := range fn.Blocks {
		b.WriteString(bl.Label + ":\n" + strings.Join(bl.Lines, "\n") + "\n")
	}
	return b.String() + "}\n"
}

// TestP6StatusPass: the status pass on table inputs. A raising void
// function returns i1; a raising function with a result (scalar, Real,
// aggregate, pointer) writes its status through the slot; a no-raise
// function keeps its signature under `.nr` and its call loses nothing; an
// indirect call reads the status; a runtime call keeps the word's test;
// every `ret` of a status function is classified (the panic exit and the
// stack check's raise 1, the others 0); the landing of a converted test no
// longer clears the word.
func TestP6StatusPass(t *testing.T) {
	mk := func(name, rty, params string) *ir.Function {
		body := []string{"  call void @brava_rt_panic(ptr null, i64 0) " + p6RaiseMark, "  store i64 0, ptr @brava_rt_pword, align 8", "  br label %p6.exit"}
		ret := "ret void"
		zero := "ret void"
		if rty != "void" {
			ret = "ret " + rty + " %v"
			zero = "ret " + rty + " zeroinitializer"
		}
		return &ir.Function{Name: name, Sig: ir.MustSignature(rty + " " + name + "(" + params + ") \"no-builtins\""), Blocks: []*ir.BasicBlock{
			{Label: ".stk.entry", Lines: []string{"  br i1 %.stk.low, label %.stk.ovf, label %entry"}},
			{Label: "entry", Lines: []string{"  br i1 %c, label %bad, label %ok"}},
			{Label: "bad", Lines: body},
			{Label: "ok", Lines: []string{"  " + ret}},
			p6ExitBlock(zero),
			{Label: ".stk.ovf", Lines: []string{"  call void @brava_rt_panic(ptr null, i64 0) " + p6RaiseMark, "  " + zero}},
		}}
	}
	v := mk("@v", "void", "")
	sc := mk("@sc", "i64", "i64 %x")
	re := mk("@re", "double", "double %x")
	ag := mk("@ag", "{i64, ptr}", "")
	pt := mk("@pt", "ptr", "ptr %s")
	leaf := &ir.Function{Name: "@leaf", Sig: ir.MustSignature("i64 @leaf(i64 %x)"), Blocks: []*ir.BasicBlock{{Label: "entry", Lines: []string{"  ret i64 %x"}}}}
	var lines []string
	lines = append(lines, p6WordTestLines("call void @v()", 1)...)
	cb := []*ir.BasicBlock{{Label: "entry", Lines: lines}}
	add := func(call string, n int) {
		cb = append(cb, &ir.BasicBlock{Label: "p6.c" + strconv.Itoa(n-1), Lines: p6WordTestLines(call, n)})
	}
	add("%a = call i64 @sc(i64 1)", 2)
	add("%b = call double @re(double 1.0)", 3)
	add("%c = call {i64, ptr} @ag()", 4)
	add("%d = call ptr @pt(ptr null)", 5)
	add("%e = call i64 %fp(ptr %env)", 6)
	add("%f = call ptr @brava_rt_seq_concat(ptr %d, ptr %d)", 7)
	cb = append(cb, &ir.BasicBlock{Label: "p6.c7", Lines: []string{"  %g = call i64 @leaf(i64 2)", "  ret void"}})
	for n := 1; n <= 7; n++ {
		cb = append(cb, p6Stub(n, "p6.exit"))
	}
	cb = append(cb, p6ExitBlock("ret void"))
	caller := &ir.Function{Name: "@caller", Sig: ir.MustSignature("void @caller(ptr %fp, ptr %env)"), Blocks: cb}
	raises := map[string]bool{"@v": true, "@sc": true, "@re": true, "@ag": true, "@pt": true, "@caller": true}
	l := p6StatusLowerer([]*ir.Function{v, sc, re, ag, pt, leaf, caller}, raises)
	l.p6StatusPass(nil)

	want := map[*ir.Function]string{
		v:  "i1 @v()",
		sc: "i64 @sc(ptr noalias captures(none) nonnull dereferenceable(1) writeonly %p6.st, i64 %x)",
		re: "double @re(ptr noalias captures(none) nonnull dereferenceable(1) writeonly %p6.st, double %x)",
		ag: "{i64, ptr} @ag(ptr noalias captures(none) nonnull dereferenceable(1) writeonly %p6.st)",
		pt: "ptr @pt(ptr noalias captures(none) nonnull dereferenceable(1) writeonly %p6.st, ptr %s)",
	}
	for fn, sig := range want {
		if !strings.HasPrefix(fn.Sig.String(), sig) {
			t.Errorf("%s: signature %q, want %q", fn.Name, fn.Sig.String(), sig)
		}
		txt := p6FnText(fn)
		if strings.Contains(txt, "store i64 1, ptr @brava_rt_pword") {
			t.Errorf("%s: the panic exit still sets the word:\n%s", fn.Name, txt)
		}
		// every ret classified: normal 0, exit and stack raise 1
		var rets []string
		for _, b := range fn.Blocks {
			for i, ln := range b.Lines {
				t := strings.TrimSpace(ln)
				if !strings.HasPrefix(t, "ret ") {
					continue
				}
				if fn == v {
					rets = append(rets, b.Label+"="+t)
				} else {
					rets = append(rets, b.Label+"="+strings.TrimSpace(b.Lines[i-1]))
				}
			}
		}
		got := strings.Join(rets, " ")
		var exp string
		if fn == v {
			exp = "ok=ret i1 0 p6.exit=ret i1 1 .stk.ovf=ret i1 1"
		} else {
			exp = "ok=store i1 0, ptr %p6.st p6.exit=store i1 1, ptr %p6.st .stk.ovf=store i1 1, ptr %p6.st"
		}
		if got != exp {
			t.Errorf("%s: returns %q, want %q", fn.Name, got, exp)
		}
		// the stack check's raise: the runtime's raise entry returns its
		// status (R11a), which the frame does not read (it returns 1)
		ovf := fn.Blocks[len(fn.Blocks)-1]
		if !regexp.MustCompile(`%p6s\.\d+ = call i1 @brava_rt_panic\(ptr null, i64 0\)`).MatchString(strings.Join(ovf.Lines, "\n")) {
			t.Errorf("%s: the stack raise's call:\n%s", fn.Name, strings.Join(ovf.Lines, "\n"))
		}
	}
	if !strings.HasPrefix(leaf.Sig.String(), "i64 @leaf.nr(") {
		t.Errorf("no-raise: %q", leaf.Sig.String())
	}
	txt := p6FnText(caller)
	for _, s := range []string{
		`%p6s\.(\d+) = call i1 @v\(\)\n  br i1 %p6s\.\d+, label %p6\.l1, label %p6\.c1, !prof !7006`,
		`%a = call i64 @sc\(ptr %p6\.sa(\d+), i64 1\)\n  %p6s\.\d+ = load i1, ptr %p6\.sa\d+\n  br i1 %p6s\.\d+,`,
		`%b = call double @re\(ptr %p6\.sa\d+, double 1\.0\)`,
		`%c = call \{i64, ptr\} @ag\(ptr %p6\.sa\d+\)`,
		`%d = call ptr @pt\(ptr %p6\.sa\d+, ptr null\)`,
		`%e = call i64 %fp\(ptr %p6\.sa\d+, ptr %env\)`,
		// a runtime function has the status ABI too (R11a)
		`%f = call ptr @brava_rt_seq_concat\(ptr %p6\.sa\d+, ptr %d, ptr %d\)\n  %p6s\.\d+ = load i1`,
		`%g = call i64 @leaf\.nr\(i64 2\)`,
		`%p6\.sa\d+ = alloca i1`,
		`p6\.l1:\n  br label %p6\.exit`,
		`p6\.l7:\n  br label %p6\.exit`,
	} {
		if !regexp.MustCompile(s).MatchString(txt) {
			t.Errorf("caller lacks %q:\n%s", s, txt)
		}
	}
	if strings.Contains(txt, "pword") {
		t.Errorf("a converted test's landing still clears the word:\n%s", txt)
	}
}

// TestP6StatusValuesAndEdges: a no-raise function taken as a value is
// referred to through its status adapter `@f`; a status function handed to
// the runtime is handed as itself, and so is a raising function only the
// runtime receives (a task's entry, with the status ABI); `brava_main` is
// the program's entry: plain signature (R11a).
func TestP6StatusValuesAndEdges(t *testing.T) {
	nr := &ir.Function{Name: "@nr", Sig: ir.MustSignature("internal i64 @nr(ptr %env)"), Blocks: []*ir.BasicBlock{{Label: "entry", Lines: []string{"  ret i64 1"}}}}
	st := &ir.Function{Name: "@st", Sig: ir.MustSignature("void @st(ptr %x)"), Blocks: []*ir.BasicBlock{
		{Label: "entry", Lines: []string{"  br label %p6.exit"}}, p6ExitBlock("ret void")}}
	thunk := &ir.Function{Name: "@thunk", Sig: ir.MustSignature("internal i64 @thunk(ptr %pack)"), Blocks: []*ir.BasicBlock{
		{Label: "entry", Lines: []string{"  call void @brava_rt_panic(ptr null, i64 0) " + p6RaiseMark, "  store i64 1, ptr @brava_rt_pword, align 8", "  ret i64 0"}}}}
	var ml []string
	ml = append(ml, "  store ptr @nr, ptr %clo")
	ml = append(ml, p6WordTestLines("%h = call ptr @brava_rt_panic_register_impl(ptr null, ptr @st, i64 0, i64 0)", 1)...)
	main := &ir.Function{Name: "@brava_main", Sig: ir.MustSignature("void @brava_main()"), Blocks: []*ir.BasicBlock{{Label: "entry", Lines: ml},
		{Label: "p6.c1", Lines: p6WordTestLines("%k = call ptr @brava_rt_task_start(ptr %s, ptr @thunk, ptr %p, ptr null)", 2)},
		{Label: "p6.c2", Lines: []string{"  ret void"}}, p6Stub(1, "p6.exit"), p6Stub(2, "p6.exit"),
		{Label: "p6.exit", Lines: []string{"  store i64 1, ptr @brava_rt_pword, align 8", "  call void @brava_rt_panic_unwound()", "  unreachable"}}}}
	l := p6StatusLowerer([]*ir.Function{nr, st, thunk, main}, map[string]bool{"@st": true, "@thunk": true, "@brava_main": true})
	for _, d := range []string{"ptr @brava_rt_panic_register_impl(ptr, ptr, i64, i64)", "ptr @brava_rt_task_start(ptr, ptr, ptr, ptr)",
		"void @brava_rt_panic_unwound()", "void @brava_rt_panic(ptr, i64)"} {
		l.b.Mod.AddExtern(d)
	}
	l.p6StatusPass(nil)
	txt := p6FnText(main)
	for _, s := range []string{"store ptr @nr, ptr %clo", "ptr null, ptr @st, i64 0", "ptr %s, ptr @thunk, ptr %p",
		"call void @brava_rt_panic_unwound.nr()"} { // (C4, C6 by the runtime record)
		if !strings.Contains(txt, s) {
			t.Errorf("main lacks %q:\n%s", s, txt)
		}
	}
	if strings.Contains(txt, "store i64 1, ptr @brava_rt_pword") {
		t.Errorf("the entry's exit keeps the marker:\n%s", txt)
	}
	if main.Sig.String() != "void @brava_main()" || thunk.Sig.String() != "internal i64 @thunk(ptr noalias captures(none) nonnull dereferenceable(1) writeonly %p6.st, ptr %pack)" {
		t.Errorf("signatures: %q %q", main.Sig.String(), thunk.Sig.String())
	}
	if !strings.HasPrefix(nr.Sig.String(), "internal i64 @nr.nr(") {
		t.Errorf("no-raise body: %q", nr.Sig.String())
	}
	var ads []string
	for _, fn := range l.b.Mod.Funcs[4:] {
		ads = append(ads, p6FnText(fn))
	}
	all := strings.Join(ads, "")
	for _, s := range []string{
		"define internal i64 @nr(ptr noalias captures(none) nonnull dereferenceable(1) writeonly %p6.st, ptr %a0)",
		"%r = call i64 @nr.nr(ptr %a0)\n  store i1 0, ptr %p6.st",
	} {
		if !strings.Contains(all, s) {
			t.Errorf("adapters lack %q:\n%s", s, all)
		}
	}
	if strings.Contains(all, ".w(") || strings.Contains(all, ".sv(") {
		t.Errorf("a word adapter was made:\n%s", all)
	}
}

// TestP6StatusForwards: a stack guard's call of its body returns the
// body's status as its own.
func TestP6StatusForwards(t *testing.T) {
	body := &ir.Function{Name: "@f.frame", Sig: ir.MustSignature("internal double @f.frame(double %x)"), Blocks: []*ir.BasicBlock{
		{Label: "entry", Lines: []string{"  br label %p6.exit"}}, p6ExitBlock("ret double zeroinitializer")}}
	guard := &ir.Function{Name: "@f", Sig: ir.MustSignature("double @f(double %.a0)"), Blocks: []*ir.BasicBlock{
		{Label: "call", Lines: []string{"  %.r = call double @f.frame(double %.a0)", "  ret double %.r"}}}}
	l := p6StatusLowerer([]*ir.Function{body, guard}, map[string]bool{"@f.frame": true, "@f": true})
	l.p6StatusPass(nil)
	txt := p6FnText(guard)
	if !strings.Contains(txt, "%.r = call double @f.frame(ptr %p6.st, double %.a0)\n  ret double %.r ; p6.fwd") ||
		strings.Contains(txt, "store i1") {
		t.Errorf("guard:\n%s", txt)
	}
}

// TestW3StatusForm: W3 reads the status form with its rules unchanged: a
// status test's panic edge is the state before the call; a status-0
// return that leaks, and a status-1 return that still owns, are
// rejected; an owned result read through extractvalue of a pack is the
// caller's.
func TestW3StatusForm(t *testing.T) {
	facts := w3Facts{counted: map[string]bool{"%s": true}, borrow: map[string]bool{}, loans: map[string]bool{},
		views: map[string]bool{}, packs: map[string]bool{"%pk": true}, cells: map[string]bool{}}
	run := func(blocks ...*ir.BasicBlock) []string {
		return oirW3(&ir.Function{Name: "f", Sig: ir.MustSignature("i64 @f(ptr noalias captures(none) nonnull dereferenceable(1) writeonly %p6.st)"), Blocks: blocks}, facts)
	}
	// correct: the call's result stored, dropped on the normal path; the
	// panic edge owns nothing (the call defined nothing there)
	ok := run(
		&ir.BasicBlock{Label: "entry", Lines: []string{"  %s = alloca ptr", "  store ptr null, ptr %s",
			"  %r = call ptr @g(ptr %p6.sa1)", "  %p6s.1 = load i1, ptr %p6.sa1", "  br i1 %p6s.1, label %p6.l1, label %c"}},
		&ir.BasicBlock{Label: "c", Lines: []string{"  store ptr %r, ptr %s", "  %x = load ptr, ptr %s",
			"  call void @brava_held_release.1(ptr %x)", "  store i1 0, ptr %p6.st", "  ret i64 0"}},
		&ir.BasicBlock{Label: "p6.l1", Lines: []string{"  br label %p6.exit"}},
		&ir.BasicBlock{Label: "p6.exit", Lines: []string{"  store i1 1, ptr %p6.st", "  ret i64 0"}})
	if len(ok) > 0 {
		t.Errorf("correct status form rejected: %v", ok)
	}
	leak0 := run(
		&ir.BasicBlock{Label: "entry", Lines: []string{"  %s = alloca ptr", "  store ptr null, ptr %s",
			"  %r = call ptr @g(ptr %p6.sa1)", "  %p6s.1 = load i1, ptr %p6.sa1", "  br i1 %p6s.1, label %p6.exit, label %c"}},
		&ir.BasicBlock{Label: "c", Lines: []string{"  store ptr %r, ptr %s", "  store i1 0, ptr %p6.st", "  ret i64 0"}},
		&ir.BasicBlock{Label: "p6.exit", Lines: []string{"  store i1 1, ptr %p6.st", "  ret i64 0"}})
	if len(leak0) == 0 || !strings.Contains(strings.Join(leak0, ";"), "c:2") {
		t.Errorf("a status-0 return that leaks: %v", leak0)
	}
	own1 := run(
		&ir.BasicBlock{Label: "entry", Lines: []string{"  %s = alloca ptr", "  store ptr null, ptr %s",
			"  %r = call ptr @brava_rt_seq_new()", "  store ptr %r, ptr %s",
			"  %p6s.2 = call i1 @h()", "  br i1 %p6s.2, label %p6.exit, label %c"}},
		&ir.BasicBlock{Label: "c", Lines: []string{"  %x = load ptr, ptr %s", "  call void @brava_held_release.1(ptr %x)", "  ret i1 0"}},
		&ir.BasicBlock{Label: "p6.exit", Lines: []string{"  ret i1 1"}})
	if len(own1) == 0 || !strings.Contains(strings.Join(own1, ";"), "p6.exit") {
		t.Errorf("a status-1 return that still owns: %v", own1)
	}
	pack := run(
		&ir.BasicBlock{Label: "entry", Lines: []string{"  %s = alloca ptr", "  store ptr null, ptr %s",
			"  %pk = call {ptr, i64} @g2(ptr %p6.sa3)", "  %p6s.3 = load i1, ptr %p6.sa3", "  br i1 %p6s.3, label %p6.exit, label %c"}},
		&ir.BasicBlock{Label: "c", Lines: []string{"  %e = extractvalue {ptr, i64} %pk, 0", "  store ptr %e, ptr %s",
			"  %x = load ptr, ptr %s", "  call void @brava_held_release.1(ptr %x)", "  store i1 0, ptr %p6.st", "  ret i64 0"}},
		&ir.BasicBlock{Label: "p6.exit", Lines: []string{"  store i1 1, ptr %p6.st", "  ret i64 0"}})
	if len(pack) > 0 {
		t.Errorf("an owned result read through extractvalue: %v", pack)
	}
}

// p6StatusCompile lowers src (the status ABI).
func p6StatusCompile(t *testing.T, src string) string {
	t.Helper()
	f, pdiags := parse.Parse([]byte(src), "t.brava")
	if diag.HasErrors(pdiags) {
		t.Fatalf("parse errors:\n%s", diag.Report(pdiags, []byte(src)))
	}
	cr := check.NewCheckResult()
	pkg, rdiags := check.ResolveWithLoader(parse.ProgramUnitPackage(f, "", ""), check.BuildUniverse(), cr, ioTestLoader(t))
	if diag.HasErrors(rdiags) {
		t.Fatalf("resolve errors:\n%s", diag.Report(rdiags, []byte(src)))
	}
	if cd := check.CheckWithOptions(parse.ProgramUnitPackage(f, "", ""), pkg, cr, false); diag.HasErrors(cd) {
		t.Fatalf("check errors:\n%s", diag.Report(cd, []byte(src)))
	}
	out, errs := LowerWithOptions(parse.ProgramUnitPackage(f, "", "t"), cr, nil, "", Options{})
	if len(errs) > 0 {
		t.Fatalf("lower: %v", errs)
	}
	return out
}

// p6Opt runs opt with args on ir and gives its output; a missing opt fails
// the test (LLVM is a requirement of the toolchain, BL-4).
func p6Opt(t *testing.T, ir string, args ...string) string {
	t.Helper()
	opt, err := exec.LookPath("opt")
	if err != nil {
		opt = `C:\Program Files\LLVM\bin\opt.exe`
		if _, err := os.Stat(opt); err != nil {
			t.Fatalf("opt not found on PATH or at %s (install LLVM)", opt)
		}
	}
	dir := t.TempDir()
	in := filepath.Join(dir, "in.ll")
	if err := os.WriteFile(in, []byte(ir), 0o644); err != nil {
		t.Fatal(err)
	}
	out, err := exec.Command(opt, append(args, in, "-S", "-o", "-")...).CombinedOutput()
	if err != nil {
		t.Fatalf("opt %v: %v\n%s", args, err, out)
	}
	return string(out)
}

// TestP6StatusFolds (docs/spec/design/p6_status_abi.md section 11, the IR folding test): a
// loop calling an inlinable String-returning function that may raise keeps
// no status test on its normal path once optimised at -O2: the slot
// becomes an SSA value after inlining and the test folds into the callee's
// own raise branch (the regression the {T, i1} form showed).
func TestP6StatusFolds(t *testing.T) {
	src := `use Io

type Small is 0..9
type Acc is 0..1000

function pick(i: Integer) return String require none ensure none is
    value_s: Small = i
    if value_s > 4
        return "big"
    end if
    return "small"
end pick

function main() require none ensure none is
    total: Acc = 0
    for i in 1..9
        if pick(i) == "big"
            total = total + 1
        end if
    end for
    Io.print_line(f"{total}")
end main
`
	ir := p6StatusCompile(t, src)
	if !strings.Contains(ir, "@brava_pick(ptr noalias captures(none) nonnull dereferenceable(1) writeonly %p6.st, i128 noundef %") {
		t.Fatalf("pick is not in the status form:\n%s", ir)
	}
	opt := p6Opt(t, ir, "-O2")
	main := opt[strings.Index(opt, "define void @brava_main("):]
	main = main[:strings.Index(main, "\n}\n")]
	if strings.Contains(main, "@brava_pick(") {
		t.Fatalf("pick was not inlined:\n%s", main)
	}
	// every status slot left belongs to a call of the runtime (out of
	// line, with the status ABI since R11a): none is pick's
	for _, m := range regexp.MustCompile(`%p6\.sa\d+`).FindAllString(main, -1) {
		if !regexp.MustCompile(`call \S+ @brava_rt_\w+(\.nr)?\(ptr (nonnull )?` + regexp.QuoteMeta(m) + `\b`).MatchString(main) {
			t.Errorf("a status test survives inlining (%s):\n%s", m, main)
			break
		}
	}
}

// TestP6StatusLinkRule (section 11, the link test): a caller compiled
// against an interface that states a function raises nothing calls its
// `.nr` symbol; a definition that raises defines only the status symbol,
// so the two fail to link instead of misreading a register; and the other
// way round.
func TestP6StatusLinkRule(t *testing.T) {
	// the definition: raises
	def := &ir.Function{Name: "@brava_P_f", Sig: ir.MustSignature("i64 @brava_P_f(i64 %x)"), Blocks: []*ir.BasicBlock{
		{Label: "entry", Lines: []string{"  br label %p6.exit"}}, p6ExitBlock("ret i64 zeroinitializer")}}
	l := p6StatusLowerer([]*ir.Function{def}, map[string]bool{"@brava_P_f": true})
	l.p6StatusPass(nil)
	// the caller: its interface says no_raise
	call := &ir.Function{Name: "@brava_main", Sig: ir.MustSignature("void @brava_main()"), Blocks: []*ir.BasicBlock{{Label: "entry", Lines: []string{
		"  %r = call i64 @brava_P_f(i64 1)", "  ret void"}}}}
	c := p6StatusLowerer([]*ir.Function{call}, map[string]bool{})
	c.b.Mod.Externs = testSigs("declare i64 @brava_P_f(i64)")
	s := &p6Status{l: c, kind: map[string]p6Kind{"@brava_main": p6KEntry}, ext: map[string]p6Kind{"@brava_P_f": p6KNoRaise}}
	s.run()
	if p6Sym(def) != "@brava_P_f" || !strings.Contains(p6FnText(call), "call i64 @brava_P_f.nr(i64 1)") ||
		c.b.Mod.Externs[0].String() != "i64 @brava_P_f.nr(i64)" {
		t.Fatalf("symbols: def %s, caller %s, decl %s", p6Sym(def), p6FnText(call), c.b.Mod.Externs[0])
	}
	// and the other way round: a raising interface against a no-raise
	// definition
	def2 := &ir.Function{Name: "@brava_P_g", Sig: ir.MustSignature("i64 @brava_P_g(i64 %x)"), Blocks: []*ir.BasicBlock{{Label: "entry", Lines: []string{"  ret i64 %x"}}}}
	l2 := p6StatusLowerer([]*ir.Function{def2}, map[string]bool{})
	l2.p6StatusPass(nil)
	c2 := p6StatusLowerer(nil, nil)
	c2.b.Mod.Externs = testSigs("declare i64 @brava_P_g(i64)")
	s2 := &p6Status{l: c2, kind: map[string]p6Kind{}, ext: map[string]p6Kind{"@brava_P_g": p6KStatus}}
	s2.run()
	if p6Sym(def2) != "@brava_P_g.nr" || c2.b.Mod.Externs[0].String() != "i64 @brava_P_g(ptr noalias captures(none) nonnull dereferenceable(1) writeonly, i64)" {
		t.Fatalf("symbols: def %s, decl %s", p6Sym(def2), c2.b.Mod.Externs[0])
	}
}

// TestP6ShareLandings: equal landings (the same drops, the same successor)
// become one, every edge pointing at it; a landing whose register another
// block reads, or one a phi names, stays its own.
func TestP6ShareLandings(t *testing.T) {
	fn := &ir.Function{Name: "f", Sig: ir.MustSignature("void @f()"), Blocks: []*ir.BasicBlock{
		{Label: "entry", Lines: []string{"  br i1 %a, label %l1, label %n1"}},
		{Label: "n1", Lines: []string{"  br i1 %b, label %l2, label %n2"}},
		{Label: "n2", Lines: []string{"  br i1 %c, label %l3, label %n3"}},
		{Label: "n3", Lines: []string{"  %v = phi i64 [ 0, %n2 ], [ 1, %l4 ]", "  ret void"}},
		{Label: "l1", Lines: []string{"  %1 = load ptr, ptr %o.v3", "  call void @brava_held_release.1(ptr %1)", "  br label %o.b1"}},
		{Label: "l2", Lines: []string{"  %2 = load ptr, ptr %o.v3", "  call void @brava_held_release.1(ptr %2)", "  br label %o.b1"}},
		{Label: "l3", Lines: []string{"  %3 = load ptr, ptr %o.v4", "  call void @brava_held_release.1(ptr %3)", "  br label %o.b1"}},
		{Label: "l4", Lines: []string{"  %4 = load ptr, ptr %o.v3", "  call void @brava_held_release.1(ptr %4)", "  br label %o.b1"}},
		{Label: "o.b1", Lines: []string{"  ret void"}},
	}}
	fn.Blocks[4].Locations = []string{"!1", "!1", "!1"}
	fn.Blocks[5].Locations = []string{"!2", "!2", "!2"}
	p6ShareLandings(fn, true)
	if !strings.Contains(p6FnText(fn), "\nl2:") {
		t.Fatal("debug landings that raise on different lines were shared")
	}
	p6ShareLandings(fn, false)
	txt := p6FnText(fn)
	if strings.Contains(txt, "\nl2:") || !strings.Contains(txt, "br i1 %b, label %l1, label %n2") {
		t.Errorf("equal landings not shared:\n%s", txt)
	}
	if !strings.Contains(txt, "\nl3:") || !strings.Contains(txt, "\nl4:") {
		t.Errorf("a different landing, or one a phi names, was merged:\n%s", txt)
	}
}

// TestP6StatusUnnamedValue: an external function no interface names (a
// derived equality another unit declares by its symbol) has the status
// ABI, a function value like any other: its closure points at it, no
// adapter (R11a: no function keeps a panic word).
func TestP6StatusUnnamedValue(t *testing.T) {
	eq := &ir.Function{Name: "@brava_T_eq", Sig: ir.MustSignature("i1 @brava_T_eq(i64 %a, i64 %b)"), Blocks: []*ir.BasicBlock{{Label: "entry", Lines: []string{"  ret i1 1"}}}}
	l := &lowerer{b: ir.NewBuilder(ir.NewModule("t")), oirAuto: &oirAutoState{}, rtFacts: testRuntimeFacts}
	l.b.Mod.Funcs = []*ir.Function{eq}
	l.p6Raises = map[string]bool{"@brava_T_eq": true}
	l.b.Mod.Globals = []string{"@brava_T_eq.clo = private constant { ptr, ptr } { ptr @brava_T_eq, ptr null }"}
	l.p6StatusPass(nil)
	if eq.Sig.String() != "i1 @brava_T_eq(ptr noalias captures(none) nonnull dereferenceable(1) writeonly %p6.st, i64 %a, i64 %b)" {
		t.Errorf("the unnamed function's signature: %q", eq.Sig.String())
	}
	if !strings.Contains(l.b.Mod.Globals[0], "{ ptr @brava_T_eq, ptr null }") {
		t.Errorf("closure: %q", l.b.Mod.Globals[0])
	}
	if len(l.b.Mod.Funcs) != 1 {
		t.Errorf("an adapter was made: %d functions", len(l.b.Mod.Funcs))
	}
}

// TestP6StatusExternRefs: another unit's function taken by address is a
// function value: a no-raise one through a local status entry `@f.sa`, a
// status one as itself, also when it is handed to the runtime (the runtime
// calls what it is handed through status calls, R11a); handed to foreign
// code a no-raise one is its `.nr` body, and a raising one is refused.
func TestP6StatusExternRefs(t *testing.T) {
	main := &ir.Function{Name: "@brava_main", Sig: ir.MustSignature("void @brava_main()"), Blocks: []*ir.BasicBlock{{Label: "entry", Lines: []string{
		"  store ptr @brava_P_nr, ptr %clo",
		"  %h = call ptr @brava_rt_panic_register_impl(ptr null, ptr @brava_P_nr, i64 0, i64 0)",
		"  %pw.1 = load i64, ptr @brava_rt_pword, align 8",
		"  %pz.1 = icmp ne i64 %pw.1, 0",
		"  br i1 %pz.1, label %p6.l1, label %c1",
		"c1:",
		"  %k = call ptr @brava_rt_panic_register_impl(ptr null, ptr @brava_P_st, i64 0, i64 0)",
		"  %pw.2 = load i64, ptr @brava_rt_pword, align 8",
		"  %pz.2 = icmp ne i64 %pw.2, 0",
		"  br i1 %pz.2, label %p6.l1, label %c2",
		"c2:",
		"  %t = call ptr @CreateThread(ptr null, i64 0, ptr @brava_P_nr, ptr null, i32 0, ptr null)",
		"  ret void"}}}}
	l := p6StatusLowerer([]*ir.Function{main}, map[string]bool{})
	l.b.Mod.Externs = testSigs("declare ptr @brava_P_nr(ptr, ptr)", "declare ptr @brava_P_st(ptr, ptr)",
		"declare ptr @brava_rt_panic_register_impl(ptr, ptr, i64, i64)", "declare ptr @CreateThread(ptr, i64, ptr, ptr, i32, ptr)")
	s := &p6Status{l: l, kind: map[string]p6Kind{"@brava_main": p6KEntry}, ext: map[string]p6Kind{"@brava_P_nr": p6KNoRaise, "@brava_P_st": p6KStatus}}
	s.run()
	txt := p6FnText(main)
	for _, want := range []string{"store ptr @brava_P_nr.sa, ptr %clo", "(ptr %p6.sa1, ptr null, ptr @brava_P_nr.sa, i64 0",
		"(ptr %p6.sa2, ptr null, ptr @brava_P_st, i64 0", "ptr @brava_P_nr.nr, ptr null, i32 0"} {
		if !strings.Contains(txt, want) {
			t.Errorf("main lacks %q:\n%s", want, txt)
		}
	}
	var all strings.Builder
	for _, fn := range l.b.Mod.Funcs[1:] {
		all.WriteString(p6FnText(fn))
	}
	for _, want := range []string{"define internal ptr @brava_P_nr.sa(ptr noalias captures(none) nonnull dereferenceable(1) writeonly %p6.st, ptr %a0, ptr %a1)",
		"call ptr @brava_P_nr.nr(ptr %a0, ptr %a1)"} {
		if !strings.Contains(all.String(), want) {
			t.Errorf("adapters lack %q:\n%s", want, all.String())
		}
	}
	if l.b.Mod.Externs[0].String() != "ptr @brava_P_nr.nr(ptr, ptr)" || l.b.Mod.Externs[1].String() != "ptr @brava_P_st(ptr noalias captures(none) nonnull dereferenceable(1) writeonly, ptr, ptr)" ||
		l.b.Mod.Externs[2].String() != "ptr @brava_rt_panic_register_impl(ptr noalias captures(none) nonnull dereferenceable(1) writeonly, ptr, ptr, i64, i64)" {
		t.Errorf("declarations: %q", l.b.Mod.Externs)
	}
	// a raising function handed to foreign code has no status to give it
	bad := &ir.Function{Name: "@brava_main", Sig: ir.MustSignature("void @brava_main()"), Blocks: []*ir.BasicBlock{{Label: "entry", Lines: []string{
		"  %t = call ptr @CreateThread(ptr null, i64 0, ptr @brava_P_st, ptr null, i32 0, ptr null)", "  ret void"}}}}
	lb := p6StatusLowerer([]*ir.Function{bad}, map[string]bool{})
	lb.b.Mod.Externs = testSigs("declare ptr @brava_P_st(ptr, ptr)", "declare ptr @CreateThread(ptr, i64, ptr, ptr, i32, ptr)")
	func() {
		defer func() {
			if r := recover(); r == nil || !strings.Contains(fmt.Sprint(r), "foreign code") {
				t.Errorf("a raising function handed to foreign code: %v", r)
			}
		}()
		(&p6Status{l: lb, kind: map[string]p6Kind{"@brava_main": p6KEntry}, ext: map[string]p6Kind{"@brava_P_st": p6KStatus}}).run()
	}()
}

// testSigs reads declarations written as text (with or without the
// `declare` keyword) as the module's structured externs.
func testSigs(decls ...string) []ir.Signature {
	var out []ir.Signature
	for _, d := range decls {
		out = append(out, ir.MustSignature(strings.TrimPrefix(d, "declare ")))
	}
	return out
}
