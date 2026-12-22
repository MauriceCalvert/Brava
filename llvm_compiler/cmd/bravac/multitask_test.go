package main

import (
	"context"
	"io/fs"
	"os"
	"os/exec"
	"path/filepath"
	"regexp"
	"strings"
	"testing"
	"time"
)

// mtModules writes each module text as <dir>/<name>.ll and returns the
// bitcode paths a link would name (multitaskOf reads the .ll beside each).
func mtModules(t *testing.T, mods map[string]string) []string {
	t.Helper()
	dir := t.TempDir()
	var inputs []string
	for name, text := range mods {
		if err := os.WriteFile(filepath.Join(dir, name+".ll"), []byte(text), 0o644); err != nil {
			t.Fatal(err)
		}
		inputs = append(inputs, filepath.Join(dir, name+".bc"))
	}
	return inputs
}

// mtRuntime is a runtime module in miniature: the allocator (the mark of
// the runtime's presence), a task start, a timer whose callback is count
// free, a file worker whose entry touches a count, and the count helper.
const mtRuntime = `@brava_multitask = external global i64, align 8
@brava_ca.fire = internal constant ptr @brava_rt_fire.nr, align 8
@brava_ca.worker = internal constant ptr @brava_rt_worker.nr, align 8
@brava_ft.0 = internal constant { ptr, ptr } { ptr @brava_rt_task_start, ptr null }, section ".bravaft$m", align 8
@llvm.used = appending global [1 x ptr] [ptr @brava_ft.0], section "llvm.metadata"
declare ptr @CreateThread(ptr, i64, ptr, ptr, i32, ptr)
declare i32 @CreateTimerQueueTimer(ptr, ptr, ptr, ptr, i32, i32, i32)
declare ptr @CreateFiberEx(i64, i64, i32, ptr, ptr)
declare i32 @WriteFile(ptr, ptr, i32, ptr, ptr)
define ptr @brava_rt_acquire(i64 %d, i64 %n) {
entry:
  ret ptr null
}
define internal void @brava_store_dup(ptr %v) {
entry:
  %mt = load i64, ptr @brava_multitask, align 8
  ret void
}
define void @brava_rt_print(ptr %s) {
entry:
  %r = call i32 @WriteFile(ptr null, ptr %s, i32 0, ptr null, ptr null)
  ret void
}
define void @brava_rt_task_start(ptr %f) {
entry:
  %r = call ptr @CreateFiberEx(i64 0, i64 0, i32 0, ptr %f, ptr null)
  ret void
}
define void @brava_rt_deadline(ptr %d) {
entry:
  %a = load ptr, ptr @brava_ca.fire, align 8
  %r = call i32 @CreateTimerQueueTimer(ptr %d, ptr null, ptr %a, ptr %d, i32 1, i32 0, i32 8)
  ret void
}
define void @brava_rt_fire.nr(ptr %d) {
entry:
  ret void
}
define void @brava_rt_file_read(ptr %d) {
entry:
  %a = load ptr, ptr @brava_ca.worker, align 8
  %r = call ptr @CreateThread(ptr null, i64 0, ptr %a, ptr %d, i32 0, ptr null)
  ret void
}
define void @brava_rt_worker.nr(ptr %d) {
entry:
  call void @brava_store_dup(ptr %d)
  ret void
}
`

// mtProgram is a program unit whose main calls the runtime function fn.
func mtProgram(fn, extra string) string {
	return `declare void @` + fn + `(ptr)
` + extra + `
define void @brava_main() {
entry:
  call void @` + fn + `(ptr null)
  ret void
}
`
}

// TestMultitaskDecision: the link word is 0 only when nothing the program
// reaches can share a count with another thread (rule A1, multitask.go).
func TestMultitaskDecision(t *testing.T) {
	for _, c := range []struct {
		name, fn, extra, want string // want: "" single-task, else a substring of the reason
	}{
		{"print only", "brava_rt_print", "", ""},
		// the frame table keeps task_start in the image, but is no edge
		{"task start", "brava_rt_task_start", "", "task or channel operation"},
		{"timer, count-free callback", "brava_rt_deadline", "", ""},
		{"thread whose entry counts", "brava_rt_file_read", "", "code another thread runs reaches a count"},
		{"unknown foreign function", "gateway_call", "", "foreign function gateway_call"},
		{"foreign entry", "brava_rt_print",
			"define void @cb(ptr %p) \"brava-foreign-entry\" {\nentry:\n  ret void\n}\n", "foreign code can enter at cb"},
		// every Windows runtime defines the fiber entry: it counts only when reached (#3381)
		{"fiber entry, unreached", "brava_rt_print",
			"define linkonce_odr void @brava_fiber_entry(ptr %f) \"brava-foreign-entry\" {\nentry:\n  ret void\n}\n", ""},
		{"fiber entry, reached", "brava_rt_print",
			"define linkonce_odr void @brava_fiber_entry(ptr %f) \"brava-foreign-entry\" {\nentry:\n  ret void\n}\n" +
				"@tab = internal constant ptr @brava_fiber_entry, section \".CRT$XLB\"\n", "task or channel operation"},
		{"address taken in data", "brava_rt_print",
			"@tab = internal constant ptr @brava_rt_task_start, section \".CRT$XLB\"\n", "task or channel operation"},
	} {
		t.Run(c.name, func(t *testing.T) {
			inputs := mtModules(t, map[string]string{"prog": mtProgram(c.fn, c.extra), "runtime": mtRuntime})
			reason, _ := multitaskOf(inputs, linkEntries(false), false)
			if c.want == "" && reason != "" || c.want != "" && !strings.Contains(reason, c.want) {
				t.Errorf("reason %q, want %q", reason, c.want)
			}
		})
	}
	// unsure is multitask
	prog := mtModules(t, map[string]string{"prog": mtProgram("brava_rt_print", "")})
	if r, _ := multitaskOf(prog, linkEntries(false), false); r == "" {
		t.Errorf("a link whose runtime module is missing is single-task")
	}
	if r, _ := multitaskOf([]string{filepath.Join(t.TempDir(), "gone.bc")}, linkEntries(false), false); r == "" {
		t.Errorf("an unreadable module is single-task")
	}
	if r, _ := multitaskOf(nil, linkEntries(true), true); r == "" {
		t.Errorf("a Linux image is single-task")
	}
}

// TestMultitaskDormantGuards holds the runtime to the facts the walk relies
// on for its dormant functions: the worker pool grows only once a fiber
// exists, and only the task start makes the first one.
func TestMultitaskDormantGuards(t *testing.T) {
	rt := filepath.Join(e2eModuleRoot(t), "Runtime")
	// the runtime is a tree of packages: every .brava file under it
	var files []string
	_ = filepath.WalkDir(rt, func(p string, d fs.DirEntry, err error) error {
		if err == nil && !d.IsDir() && strings.HasSuffix(p, ".brava") {
			files = append(files, p)
		}
		return nil
	})
	var sched []byte
	for _, f := range files {
		if filepath.Base(f) == "sched_l2.brava" {
			data, err := os.ReadFile(f)
			if err != nil {
				t.Fatal(err)
			}
			sched = data
		}
	}
	grow := regexp.MustCompile(`(?s)function sched_grow\(\) is\s+s: @Sched = sched_s\(\)\s+if s\.fibers == 0 or [^\n]*\n\s+return\n`)
	if !grow.Match(sched) {
		t.Errorf("sched_grow no longer returns at once while no fiber exists: update multitask.go's dormant list")
	}
	setter := regexp.MustCompile(`\.fibers\s*=[^=]`)
	for _, f := range files {
		data, _ := os.ReadFile(f)
		for _, loc := range setter.FindAllIndex(data, -1) {
			fn := strings.LastIndex(string(data[:loc[0]]), "function ")
			if filepath.Base(f) != "tasks.brava" || !strings.HasPrefix(string(data[fn:]), "function task_start(") {
				t.Errorf("%s sets s.fibers outside task_start: update multitask.go's dormant list", filepath.Base(f))
			}
		}
	}
	for _, s := range shareEntries {
		want := "function " + strings.TrimPrefix(s, "brava_rt_") + "("
		if s == fiberEntry { // the compiler's own (lower.ensureFiberEntry), read through an intrinsic
			want = `is intrinsic "brava.fiber_entry"`
		}
		found := false
		for _, f := range files {
			data, _ := os.ReadFile(f)
			found = found || strings.Contains(string(data), want)
		}
		if !found {
			t.Errorf("share entry %s names no runtime function", s)
		}
	}
}

// countWordAtomics counts the atomic accesses of a textual module whose
// address is a value's count word (a getelementptr of -8 bytes).
func countWordAtomics(ll string) (atomic, onCount int) {
	acc := regexp.MustCompile(`(?:atomicrmw\s+\w+\s+(?:volatile\s+)?|cmpxchg\s+(?:weak\s+)?(?:volatile\s+)?|load atomic\s+i64,\s*|store atomic\s+i64\s+[^,]+,\s*)ptr\s+(%[-\w.$"]+)`)
	def := regexp.MustCompile(`^\s*(%[-\w.$"]+) = (.*)$`)
	count := regexp.MustCompile(`getelementptr[^,]*i8, ptr [^,]+, i64 -8\b`)
	defs := map[string]string{}
	for _, line := range strings.Split(ll, "\n") {
		if strings.HasPrefix(line, "define") {
			defs = map[string]string{}
		}
		if m := def.FindStringSubmatch(line); m != nil {
			defs[m[1]] = m[2]
		}
		if m := acc.FindStringSubmatch(line); m != nil {
			atomic++
			if count.MatchString(defs[m[1]]) {
				onCount++
			}
		}
	}
	return
}

const mtSingleSrc = `use Io

type Small is 0..1000

function main() require none ensure none is
    mutable xs: List(Small) = List()
    for i in 1..100
        xs = append(xs, Small(i))
    end for
    ys: List(Small) = xs
    total: Count = 0
    for y in ys
        total = total + y
    end for
    Io.print_line(f"single {count(ys)} {total}")
end main
`

const mtTasksSrc = `use Io
use Task

type Round is 0..2000
type Small is 0..1000

function copier(xs: List(Small)) return Round require none ensure none is
    value_n: Round = 0
    for k in 1..2000
        value_c: List(Small) = xs
        value_d: List(Small) = value_c
        if count(value_d) == 100
            value_n = value_n + 1
        end if
    end for
    return value_n
end copier

function main() require none ensure none is
    mutable xs: List(Small) = List()
    for i in 1..100
        xs = append(xs, Small(i))
    end for
    total: Count = 0
    with root: TaskScope = Task.scope()
        t1: Task(Round) = Task.start(root, copier, xs)
        t2: Task(Round) = Task.start(root, copier, xs)
        t3: Task(Round) = Task.start(root, copier, xs)
        t4: Task(Round) = Task.start(root, copier, xs)
        total = Task.join(t1) + Task.join(t2) + Task.join(t3) + Task.join(t4)
    end with
    Io.print_line(f"tasks {total} {count(xs)}")
end main
`

// TestMultitaskImage links a single-task program and a program whose tasks
// share a List, and reads the whole-program module the link optimised: the
// first keeps no atomic access to a count word, the second keeps them, and
// both run correctly.
func TestMultitaskImage(t *testing.T) {
	requireLLVM(t)
	root := e2eModuleRoot(t)
	rtObj := requireRuntime(t)
	for _, c := range []struct {
		name, src, out string
		multi          bool
	}{
		{"single", mtSingleSrc, "single 100 5050", false},
		{"tasks", mtTasksSrc, "tasks 8000 100", true},
	} {
		t.Run(c.name, func(t *testing.T) {
			dir := t.TempDir()
			src := filepath.Join(dir, c.name+".brava")
			if err := os.WriteFile(src, []byte(c.src), 0o644); err != nil {
				t.Fatal(err)
			}
			run := toolRunner(defaultToolTimeout)
			err := compile(src, flags{
				out:        dir,
				stdlibPath: filepath.Join(root, "..", "standard_source"),
				optLevel:   "2",
				optPath:    optPath,
				llcPath:    llcPath,
				link:       true,
				linker:     lldPath,
				runtime:    rtObj,
				exe:        c.name,
				runner: func(tool string, args ...string) error {
					if tool == lldPath {
						args = append(args, "/lldsavetemps:precodegen")
					}
					return run(tool, args...)
				},
			})
			if err != nil {
				t.Fatalf("compile: %v", err)
			}
			exe := filepath.Join(dir, c.name+".exe")
			word, _ := os.ReadFile(filepath.Join(dir, c.name+multitaskModuleSuffix+".ll"))
			if got := strings.Contains(string(word), "constant i64 1"); got != c.multi {
				t.Errorf("multitask %v, want %v:\n%s", got, c.multi, word)
			}
			ll := filepath.Join(dir, "pre.ll")
			if out, err := exec.Command(optPath, "-S", exe+".0.5.precodegen.bc", "-o", ll).CombinedOutput(); err != nil {
				t.Fatalf("opt -S: %v\n%s", err, out)
			}
			text, _ := os.ReadFile(ll)
			atomic, onCount := countWordAtomics(string(text))
			if c.multi && onCount == 0 || !c.multi && onCount != 0 {
				t.Errorf("%d atomic accesses on a count word (of %d atomic accesses)", onCount, atomic)
			}
			ctx, cancel := context.WithTimeout(context.Background(), 30*time.Second)
			defer cancel()
			out, err := exec.CommandContext(ctx, exe).CombinedOutput()
			if err != nil || strings.TrimSpace(string(out)) != c.out {
				t.Errorf("run: %v: %q, want %q", err, out, c.out)
			}
		})
	}
}
