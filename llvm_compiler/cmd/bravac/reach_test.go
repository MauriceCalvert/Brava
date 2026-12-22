package main

import (
	"context"
	"os"
	"os/exec"
	"path/filepath"
	"regexp"
	"strings"
	"testing"
	"time"
)

// reachRuntime is a runtime module in miniature: the allocator, a printing
// function and one the program never names, each with a frame-table entry
// (external, named for its unit and function, as the lowerer emits it).
const reachRuntime = `@brava_ft.rt.brava_rt_print = constant { ptr, ptr } { ptr @brava_rt_print, ptr null }, section ".bravaft$m", align 8
@brava_ft.rt.brava_rt_unused = constant { ptr, ptr } { ptr @brava_rt_unused, ptr null }, section ".bravaft$m", align 8
@brava_ft.rt.brava_rt_helper = constant { ptr, ptr } { ptr @brava_rt_helper.nr, ptr null }, section ".bravaft$m", align 8
@brava_table = internal constant [1 x ptr] [ptr @brava_rt_helper], align 8
define ptr @brava_rt_acquire(i64 %d, i64 %n) {
entry:
  ret ptr null
}
define void @brava_rt_print(ptr %s) {
entry:
  call void @brava_rt_helper(ptr %s)
  ret void
}
define internal void @brava_rt_helper(ptr %s) {
entry:
  ret void
}
define internal void @brava_rt_helper.nr(ptr %s) {
entry:
  ret void
}
define void @brava_rt_unused(ptr %s) {
entry:
  call void @brava_rt_acquire(ptr %s)
  ret void
}
`

func bindModules(t *testing.T, mods map[string]string) *reachReport {
	t.Helper()
	r, err := bindReach(mtModules(t, mods), linkEntries(false))
	if err != nil {
		t.Fatal(err)
	}
	return r
}

// TestBindReachWalk: what the binder reports is what the references reach
// from the entry, the keep list and the graph's own roots, and the frame
// table, which names every function and calls none, reaches nothing.
func TestBindReachWalk(t *testing.T) {
	r := bindModules(t, map[string]string{"prog": mtProgram("brava_rt_print", ""), "runtime": reachRuntime})
	for _, want := range []string{"brava_main", "brava_rt_print", "brava_rt_helper"} {
		if !r.has(want) {
			t.Errorf("%s is reachable and missing from the report", want)
		}
	}
	// brava_rt_unused is named only by the function table: the table is no edge
	for _, not := range []string{"brava_rt_unused", "brava_rt_acquire", "brava_ft.rt.brava_rt_unused", "brava_ft.rt.brava_rt_print"} {
		if r.has(not) {
			t.Errorf("%s is reachable only through the function table and is in the report", not)
		}
	}
	e := r.entries["brava_rt_helper"]
	if e == nil || strings.Join(e.chain, " > ") != "brava_main > brava_rt_print > brava_rt_helper" || e.module != "runtime" || !e.fn {
		t.Errorf("brava_rt_helper: %+v", e)
	}
	if d := r.entries["brava_main"]; d == nil || d.module != "prog" || len(d.chain) != 1 {
		t.Errorf("brava_main: %+v", d)
	}
}

// TestBindReachRoots: the roots besides the entry are the keep list's and the runtime's fixed roots,
// the constructors', the loader's sections and every function
// foreign code can enter; a function value taken in data is a reference.
func TestBindReachRoots(t *testing.T) {
	prog := mtProgram("brava_rt_print", `
@brava_ca.cb = internal constant ptr @on_callback, align 8
@llvm.used = appending global [1 x ptr] [ptr @kept], section "llvm.metadata"
@tls_cb = internal constant ptr @loader_cb, section ".CRT$XLB"
define void @kept() {
entry:
  ret void
}
define void @loader_cb() {
entry:
  ret void
}
define void @on_callback(ptr %p) {
entry:
  ret void
}
define void @entered(ptr %p) "brava-foreign-entry" {
entry:
  ret void
}
define void @dead() {
entry:
  call void @on_callback(ptr null)
  ret void
}
`)
	r := bindModules(t, map[string]string{"prog": prog, "runtime": reachRuntime})
	for _, want := range []string{"loader_cb", "entered"} {
		if !r.has(want) {
			t.Errorf("root %s is missing from the report", want)
		}
	}
	// @llvm.used roots only the closed keep list and the runtime's fixed
	// roots: a function listed there for any other reason is one the image
	// must not hold, and the symbol check finds it (TestReachGateRefusesKeptFunction)
	if r.has("kept") {
		t.Errorf("a function only @llvm.used lists is in the report")
	}
	// a data table holding a function's address is reached only when something reaches the table
	if r.has("on_callback") || r.has("dead") {
		t.Errorf("a function reached only from unreachable code is in the report")
	}
	if !r.has("tls_cb") {
		t.Errorf("data in a loader section is a root")
	}
}

// TestReachReportText: the report is deterministic and lists, per symbol,
// its kind, module and chain.
func TestReachReportText(t *testing.T) {
	mods := map[string]string{"prog": mtProgram("brava_rt_print", ""), "runtime": reachRuntime}
	a := bindModules(t, mods).text()
	b := bindModules(t, mods).text()
	if a != b {
		t.Fatalf("two reports of one link differ:\n%s\n%s", a, b)
	}
	lines := strings.Split(strings.TrimSpace(a), "\n")
	if lines[0] != reachReportHeader || !strings.HasPrefix(lines[1], "roots brava_main") {
		t.Errorf("header: %q", lines[:2])
	}
	want := "F brava_rt_helper runtime brava_main > brava_rt_print > brava_rt_helper"
	found := false
	for _, ln := range lines {
		found = found || ln == want
	}
	if !found {
		t.Errorf("no line %q in\n%s", want, a)
	}
	// symbol lines are in name order
	var syms []string
	for _, ln := range lines[3:] {
		syms = append(syms, strings.Fields(ln)[1])
	}
	for i := 1; i < len(syms); i++ {
		if syms[i-1] >= syms[i] {
			t.Errorf("symbols out of order: %s before %s", syms[i-1], syms[i])
		}
	}
}

// TestBindReachUnreadableModule: a link whose module cannot be read has no
// report: the build fails instead of writing a partial one.
func TestBindReachUnreadableModule(t *testing.T) {
	if _, err := bindReach([]string{filepath.Join(t.TempDir(), "gone.bc")}, linkEntries(false)); err == nil {
		t.Errorf("an unreadable module gave a report")
	}
}

const reachHelloSrc = `use Io

function main() require none ensure none is
    Io.print_line("hello")
end main
`

// TestReachReportImage: a real link writes the report beside the image, and
// the report has what a program that prints a line reaches: its own entry, a
// chain into the runtime, and none of the Core units' functions nothing
// calls.
func TestReachReportImage(t *testing.T) {
	requireLLVM(t)
	root := e2eModuleRoot(t)
	build := func() string {
		dir := t.TempDir()
		src := filepath.Join(dir, "hello.brava")
		if err := os.WriteFile(src, []byte(reachHelloSrc), 0o644); err != nil {
			t.Fatal(err)
		}
		err := compile(src, flags{
			out: dir, stdlibPath: filepath.Join(root, "..", "standard_source"), optLevel: "2",
			optPath: optPath, llcPath: llcPath, link: true, linker: lldPath,
			runtime: filepath.Join(root, "Runtime", "runtime.obj"), exe: "hello",
			runner: toolRunner(defaultToolTimeout),
		})
		if err != nil {
			t.Fatalf("compile: %v", err)
		}
		data, err := os.ReadFile(filepath.Join(dir, "hello.exe.reach"))
		if err != nil {
			t.Fatalf("no report beside the image: %v", err)
		}
		return string(data)
	}
	text := build()
	// two builds of one program write one report (R-14-REACH-3: the report
	// is evidence, so it must not vary with the run)
	if again := build(); again != text {
		t.Errorf("two builds of one program wrote different reports (%d and %d bytes)", len(text), len(again))
	}
	if !strings.HasPrefix(text, reachReportHeader+"\n") {
		t.Errorf("header: %.60q", text)
	}
	for _, want := range []string{"\nF brava_main hello ", "\nF brava_rt_panic ", "\nF brava_rt_acquire "} {
		if !strings.Contains(text, want) {
			t.Errorf("the report lacks %q", strings.TrimSpace(want))
		}
	}
	// nothing in hello names a Math function, and the function table is no
	// edge: the report holds none
	if strings.Contains(text, "brava_Math_") {
		t.Errorf("the report lists a Math symbol: %s", firstLineWith(text, "brava_Math_"))
	}
}

func firstLineWith(text, sub string) string {
	for _, ln := range strings.Split(text, "\n") {
		if strings.Contains(ln, sub) {
			return ln
		}
	}
	return ""
}

// reachBuild links the source file (a path under the repository root, or
// absolute) into a new directory with the flags edit leaves, and returns the
// directory and the link's error. The image is out.exe.
func reachBuild(t *testing.T, src string, edit func(*flags)) (string, error) {
	t.Helper()
	requireLLVM(t)
	root := e2eModuleRoot(t)
	if !filepath.IsAbs(src) {
		src = filepath.Join(root, "..", src)
	}
	dir := t.TempDir()
	f := flags{
		out: dir, stdlibPath: filepath.Join(root, "..", "standard_source"), optLevel: "2",
		optPath: optPath, llcPath: llcPath, link: true, linker: lldPath,
		runtime: filepath.Join(root, "Runtime", "runtime.obj"), exe: "out",
		runner: toolRunner(defaultToolTimeout),
	}
	if edit != nil {
		edit(&f)
	}
	return dir, compile(src, f)
}

// reachImage reads the report and the map a link wrote beside its image.
func reachImage(t *testing.T, dir string) (report, mapText string) {
	t.Helper()
	rep, err := os.ReadFile(filepath.Join(dir, "out.exe.reach"))
	if err != nil {
		t.Fatal(err)
	}
	mp, err := os.ReadFile(filepath.Join(dir, "out.map"))
	if err != nil {
		t.Fatal(err)
	}
	return string(rep), string(mp)
}

func imageSize(t *testing.T, dir string) int64 {
	t.Helper()
	fi, err := os.Stat(filepath.Join(dir, "out.exe"))
	if err != nil {
		t.Fatal(err)
	}
	return fi.Size()
}

// TestReachReportAstar: the image holds what the report reaches. astar
// reaches no Math function, so the image holds none, and no other `brava_`
// function the report omits; its size is what the reached code needs
// (726,528 bytes while the frame table kept every function of every linked
// unit, #2961), with 10 per cent of margin on the measured 154,112.
func TestReachReportAstar(t *testing.T) {
	dir, err := reachBuild(t, filepath.Join("examples", "astar", "astar.brava"), nil)
	if err != nil {
		t.Fatalf("compile: %v", err)
	}
	report, mp := reachImage(t, dir)
	if strings.Contains(report, " brava_Math_") || strings.Contains(mp, "brava_Math_") {
		t.Errorf("astar reaches no Math function, and one is in the report or the image")
	}
	if extra := parseReachReport(report).extras(mp); len(extra) != 0 {
		t.Errorf("%d functions in the image outside the report, the first %s", len(extra), extra[0])
	}
	if size := imageSize(t, dir); size > 170_000 {
		t.Errorf("astar.exe is %d bytes, over the 170,000 its reached code needs", size)
	}
}

// TestHelloHasNoMath: a program that prints a line holds no Math function and
// none of the runtime's it does not reach (684,032 bytes while the frame table
// kept them, #2961; 84,992 measured, 10 per cent of margin).
func TestHelloHasNoMath(t *testing.T) {
	src := filepath.Join(t.TempDir(), "hello.brava")
	if err := os.WriteFile(src, []byte(reachHelloSrc), 0o644); err != nil {
		t.Fatal(err)
	}
	dir, err := reachBuild(t, src, nil)
	if err != nil {
		t.Fatalf("compile: %v", err)
	}
	_, mp := reachImage(t, dir)
	if strings.Contains(mp, "brava_Math_") {
		t.Errorf("hello holds a Math function")
	}
	if size := imageSize(t, dir); size > 94_000 {
		t.Errorf("hello.exe is %d bytes, over the 94,000 its reached code needs", size)
	}
}

const reachDeadSrc = `use Io

function unused_helper() require none ensure none is
    Io.print_line("never called")
end unused_helper

function main() require none ensure none is
    Io.print_line("hello")
end main
`

// TestReachGateRefusesKeptFunction is the gate's mutation: a function nothing
// reaches, forced into @llvm.used, makes the linker keep it, and the build
// fails naming it. Without the mutation the image holds no such function.
func TestReachGateRefusesKeptFunction(t *testing.T) {
	src := filepath.Join(t.TempDir(), "dead.brava")
	if err := os.WriteFile(src, []byte(reachDeadSrc), 0o644); err != nil {
		t.Fatal(err)
	}
	dir, err := reachBuild(t, src, nil)
	if err != nil {
		t.Fatalf("compile: %v", err)
	}
	if _, mp := reachImage(t, dir); strings.Contains(mp, "brava_unused_helper") {
		t.Fatalf("the unreached function is in the image without the mutation")
	}
	dir, err = reachBuild(t, src, func(f *flags) { f.testKeep = "brava_unused_helper" })
	if err == nil || !strings.Contains(err.Error(), "R-14-REACH-1") || !strings.Contains(err.Error(), "brava_unused_helper") {
		t.Fatalf("a kept function the report does not reach: err %v", err)
	}
	if _, serr := os.Stat(filepath.Join(dir, "out.exe")); serr == nil {
		t.Errorf("the refused image was left behind")
	}
}

// reachFrameSrc panics two calls deep (the middle function recursive, so it
// stays a frame) and prints whether the panic's stack names both frames.
// Tasks are left to reachTaskSrc.
const reachFrameSrc = `use Io

group Oops is Formattable
    note: String
end Oops

function inner(n: Integer) require none ensure none is
    if n > 0
        panic Oops(note = "x")
    end if
end inner

function middle(n: Integer) require none ensure none is
    if n > 1
        middle(n - 1)
    else
        inner(n)
    end if
    Io.print_line(f"after {n}")
end middle

function has(frames: List(String), want: String) return Boolean require none ensure none is
    for name in frames
        if name == want
            return true
        end if
    end for
    return false
end has

function main() require none ensure none is
    try
        middle(3)
    when panic(e, info: PanicInfo)
        found_inner: Boolean = has(info.stack, "inner")
        found_middle: Boolean = has(info.stack, "middle")
        Io.print_line(f"direct {found_inner} {found_middle}")
    end try
end main
`

// reachTaskSrc panics in a function the program passes to the task
// scheduler: the function is reached only as a function value the runtime
// calls.
const reachTaskSrc = `use Io
use Task

group Oops is Formattable
    note: String
end Oops

function inner(n: Integer) require none ensure none is
    if n > 0
        panic Oops(note = "x")
    end if
end inner

function worker() require none ensure none is
    inner(1)
end worker

function has(frames: List(String), want: String) return Boolean require none ensure none is
    for name in frames
        if name == want
            return true
        end if
    end for
    return false
end has

function main() require none ensure none is
    with root: TaskScope = Task.scope()
        job: Task() = Task.start(root, worker)
        try
            Task.join(job)
        when panic(e, info: PanicInfo)
            task_inner: Boolean = has(info.stack, "inner")
            Io.print_line(f"task {task_inner}")
        end try
    end with
end main
`

// TestReachKeepsFramesAndCallbacks: the entry and the body of a function the
// report reaches survive, and the panic's call chain names the frames. One
// program panics through two calls, the other in a function reached only as
// a function value the scheduler calls; each as a release build and as a
// `-g -debug-mode` build (an unoptimised build of a program using Task links:
// finding #3310).
func TestReachKeepsFramesAndCallbacks(t *testing.T) {
	debug := func(f *flags) { f.debugInfo, f.debugMode, f.optLevel = true, true, "0" }
	// the debug build links the dwarf variant of the runtime, which the build
	// wrapper makes (`llvm_compiler\rt.bat dwarf`); its absence fails the test
	_, dwarfErr := os.Stat(filepath.Join(e2eModuleRoot(t), "Runtime", "dwarf", "runtime.units"))
	for _, c := range []struct {
		name, src, want string
		fns             []string
		edit            func(*flags)
	}{
		{"calls", reachFrameSrc, "direct TRUE TRUE", []string{"inner", "middle"}, nil},
		{"calls debug-mode", reachFrameSrc, "direct TRUE TRUE", []string{"inner", "middle"}, debug},
		{"function value", reachTaskSrc, "task TRUE", []string{"inner", "worker"}, nil},
		{"function value debug-mode", reachTaskSrc, "task TRUE", []string{"inner", "worker"}, debug},
	} {
		t.Run(c.name, func(t *testing.T) {
			if c.edit != nil && dwarfErr != nil {
				t.Fatalf("the dwarf runtime is not built: run llvm_compiler\\rt.bat dwarf")
			}
			src := filepath.Join(t.TempDir(), "frames.brava")
			if err := os.WriteFile(src, []byte(c.src), 0o644); err != nil {
				t.Fatal(err)
			}
			dir, err := reachBuild(t, src, c.edit)
			if err != nil {
				t.Fatalf("compile: %v", err)
			}
			report, mp := reachImage(t, dir)
			for _, fn := range c.fns {
				if !strings.Contains(report, "\nF brava_"+fn+" ") && !strings.Contains(report, "\nF brava_"+fn+".") {
					t.Errorf("the report lacks %s", fn)
				}
				if !regexp.MustCompile(`\s brava_` + fn + `[\s.]`).MatchString(mp) {
					t.Errorf("the image holds no body of %s", fn)
				}
				if !regexp.MustCompile(`\s brava_ft\.\w+\.brava_` + fn + `[\s.]`).MatchString(mp) {
					t.Errorf("the image holds no frame entry of %s", fn)
				}
			}
			ctx, cancel := context.WithTimeout(context.Background(), 30*time.Second)
			defer cancel()
			out, err := exec.CommandContext(ctx, filepath.Join(dir, "out.exe")).Output()
			if err != nil {
				t.Fatalf("run: %v\n%s", err, out)
			}
			if got := strings.TrimSpace(strings.ReplaceAll(string(out), "\r\n", "\n")); !strings.HasSuffix(got, c.want) {
				t.Errorf("the panic's chain: %q, want it to end %q", got, c.want)
			}
		})
	}
}

// TestFrameEntryArgs: the link names the function-table entry of each
// function the report reaches, and no other. An entry follows the function it
// points at, not the one its name says (the status ABI retargets the entry of
// a function that cannot raise to its `.nr` body); the entry of a function
// nothing reaches is not named, so it and its function leave with the unit's
// unreached code.
func TestFrameEntryArgs(t *testing.T) {
	r := bindModules(t, map[string]string{"prog": mtProgram("brava_rt_print", ""), "runtime": reachRuntime})
	got := r.frameEntryArgs(false)
	want := "/include:brava_ft.rt.brava_rt_print\n"
	if got != want {
		t.Errorf("frame entry args %q, want %q", got, want)
	}
	if elf := r.frameEntryArgs(true); elf != "--undefined=brava_ft.rt.brava_rt_print\n" {
		t.Errorf("ELF frame entry args %q", elf)
	}
}

// TestReachExtrasCoroutineParts: the optimiser's coroutine split makes
// `<fn>.resume`, `<fn>.destroy` and `<fn>.cleanup` from a generator's body
// `<fn>` (a function with the `$coro` suffix); the modules hold only the body,
// so the parts of a reached body are covered, and the parts of one the report
// does not reach are not.
func TestReachExtrasCoroutineParts(t *testing.T) {
	r := &reachReport{entries: map[string]*reachEntry{
		"brava_Retail_rolling$coro": {sym: "brava_Retail_rolling$coro", fn: true},
	}}
	mp := "  Address         Publics by Value              Rva+Base               Lib:Object\n\n" +
		" 0001:00000100       brava_Retail_rolling$coro.resume 0000000140001100 out.exe.lto.obj\n" +
		" 0001:00000200       brava_Retail_rolling$coro.destroy 0000000140001200 out.exe.lto.obj\n" +
		" 0001:00000300       brava_Retail_rolling$coro.cleanup 0000000140001300 out.exe.lto.obj\n" +
		" 0001:00000400       brava_Other$coro.resume   0000000140001400 out.exe.lto.obj\n"
	got := r.extras(mp)
	if len(got) != 1 || got[0] != "brava_Other$coro.resume" {
		t.Errorf("extras %v, want only brava_Other$coro.resume", got)
	}
}
