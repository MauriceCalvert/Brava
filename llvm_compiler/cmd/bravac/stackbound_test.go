package main

import (
	"path/filepath"
	"strings"
	"testing"
)

// A small optimised module: main calls steady, steady calls helper and
// calls through a function value of signature i64(ptr); thunk has that
// signature and its address is taken by a closure record; fiber's address
// is handed to an operating-system import and must not be a target.
const stackTestIR = `
@clo = private constant { ptr, ptr } { ptr @thunk, ptr null }
@brava_ft.0 = internal constant { ptr, ptr } { ptr @fiber, ptr null }, section ".bravaft$m", align 8
@llvm.used = appending global [1 x ptr] [ptr @brava_ft.0], section "llvm.metadata"

declare ptr @CreateFiberEx(i64, i64, i64, ptr, ptr)
declare i1 @brava_rt_panic(ptr, i64)

define void @brava_main() {
entry:
  call void @brava_steady(ptr null)
  ret void
}

define i1 @brava_steady(ptr %f) {
entry:
  %a = call i64 @helper(i64 1)
  %b = call i64 %f(ptr null)
  %c = call ptr @CreateFiberEx(i64 1, i64 1, i64 0, ptr nonnull @fiber, ptr null)
  %p = call i1 @brava_rt_panic(ptr null, i64 0)
  ret i1 true
}

define internal i64 @helper(i64 %n) {
  ret i64 %n
}

define internal i64 @thunk(ptr %e) {
  %r = call i64 @helper(i64 2)
  ret i64 %r
}

define void @fiber(ptr %t) {
  call void @llvm.lifetime.start.p0(ptr %t)
  ret void
}
`

func TestParseCallGraph(t *testing.T) {
	frames := map[string]int64{
		"brava_main": 40, "brava_steady": 100, "helper": 16, "thunk": 3000, "fiber": 500,
	}
	p := parseCallGraph(stackTestIR, frames, "m")
	if !p.calls["brava_main"]["brava_steady"] {
		t.Errorf("main -> steady missing: %v", p.calls["brava_main"])
	}
	if !p.calls["brava_steady"]["m::helper"] {
		t.Errorf("an internal callee is qualified with the module tag: %v", p.calls["brava_steady"])
	}
	if p.calls["brava_steady"]["llvm.lifetime.start.p0"] || p.calls["fiber"]["llvm.lifetime.start.p0"] {
		t.Errorf("intrinsics are not calls")
	}
	if got := p.sig["brava_steady"]; got != "i1(ptr)" {
		t.Errorf("steady signature = %q", got)
	}
	if got := p.sig["m::thunk"]; got != "i64(ptr)" {
		t.Errorf("thunk signature = %q", got)
	}
	if len(p.indirect["brava_steady"]) != 1 || !p.indirect["brava_steady"]["i64(ptr)"] {
		t.Errorf("steady's call through a function value: %v", p.indirect["brava_steady"])
	}
	if !p.addrTaken["m::thunk"] {
		t.Errorf("a closure record takes thunk's address")
	}
	if p.addrTaken["fiber"] {
		t.Errorf("a frame table does not take an address as a value")
	}
	if !p.passed["CreateFiberEx"]["fiber"] {
		t.Errorf("an argument of a direct call is recorded for the link to judge: %v", p.passed)
	}
	if p.frame["m::helper"] != 16 || p.frame["m::thunk"] != 3000 {
		t.Errorf("frames of internal functions follow their qualified names: %v", p.frame)
	}
}

func TestStackBoundPaths(t *testing.T) {
	frames := map[string]int64{
		"brava_main": 40, "brava_steady": 100, "helper": 16, "thunk": 3000, "fiber": 500,
		"brava_rt_panic": 9000,
	}
	p := parseCallGraph(stackTestIR, frames, "m")
	g := buildStackGraph(p, true, true)
	// steady: its frame, then the deepest of helper and the function-value
	// target thunk (which calls helper); the panic raise is cut, the OS
	// import costs nothing and fiber is not a function-value target
	c := g.cost("brava_steady")
	want := int64(100+retAddr) + int64(3000+retAddr) + int64(16+retAddr)
	if c.bytes != want {
		t.Errorf("steady bound = %d, want %d (chain %v)", c.bytes, want, c.chain)
	}
	for _, n := range c.chain {
		if n == "fiber" || n == "brava_rt_panic" {
			t.Errorf("chain %v enters %s", c.chain, n)
		}
	}
	above, ok := g.depthAbove("brava_main", "brava_steady")
	if !ok || above != 40+retAddr {
		t.Errorf("frames above steady = %d, %v; want %d", above, ok, 40+retAddr)
	}
	// without the cut the raise is on the path
	full := buildStackGraph(p, false, true)
	if c := full.cost("brava_steady"); c.bytes != want && c.bytes != int64(100+retAddr)+int64(9000+retAddr) {
		t.Errorf("uncut steady bound = %d", c.bytes)
	}
}

func TestStackBoundGroupAndFindings(t *testing.T) {
	p := newStackProfile()
	for n, fr := range map[string]int64{"a": 10, "b": 20, "c": 30, "leaf": 1000} {
		p.frame[n] = fr
	}
	// a -> b -> a is a group counted once per member, c -> a, b -> leaf
	p.calls["a"] = map[string]bool{"b": true}
	p.calls["b"] = map[string]bool{"a": true, "leaf": true}
	p.calls["c"] = map[string]bool{"a": true}
	g := buildStackGraph(p, true, true)
	if got, want := g.cost("c").bytes, int64(30+retAddr+10+retAddr+20+retAddr+1000+retAddr); got != want {
		t.Errorf("group bound = %d, want %d", got, want)
	}
	roots := []stackRoot{
		{name: "c", role: "a task body", prefix: 4096, reserve: stackReserve, limit: 1 << 20},
		{name: "leaf", role: "a task body", prefix: 0, reserve: stackReserve, limit: 1000},
	}
	fs := g.boundRoots(roots)
	if len(fs) != 1 || fs[0].root.name != "leaf" {
		t.Fatalf("findings = %+v, want only leaf", fs)
	}
	msg := fs[0].message()
	if !strings.HasPrefix(msg, "E_STACK_BOUND_EXCEEDED: ") || !strings.Contains(msg, "R-14-NOALLOC-9") {
		t.Errorf("message = %q", msg)
	}
}

func TestStackProfileRoundTrip(t *testing.T) {
	p := parseCallGraph(stackTestIR, map[string]int64{"brava_main": 40, "brava_steady": 100, "helper": 16}, "m")
	p.taskBodies["m::thunk"] = true
	p.sinks["brava_main"] = true
	path := filepath.Join(t.TempDir(), "x.stack")
	if err := writeStackProfile(path, p); err != nil {
		t.Fatal(err)
	}
	q, err := readStackProfile(path)
	if err != nil {
		t.Fatal(err)
	}
	if q.frame["brava_steady"] != 100 || !q.calls["brava_steady"]["m::helper"] || !q.indirect["brava_steady"]["i64(ptr)"] ||
		!q.addrTaken["m::thunk"] || !q.passed["CreateFiberEx"]["fiber"] || !q.taskBodies["m::thunk"] || !q.sinks["brava_main"] ||
		q.sig["m::thunk"] != "i64(ptr)" {
		t.Errorf("a profile does not survive its sidecar: %+v", q)
	}
	if _, err := readStackProfile(filepath.Join(t.TempDir(), "missing.stack")); err == nil {
		t.Errorf("a missing sidecar is an error")
	}
}

func TestParseFramesAndRemarks(t *testing.T) {
	got := parseFrames("remark: <unknown>:0:0: 56 stack bytes in function 'brava_dive'\nremark: <unknown>:0:0: 0 stack bytes in function 'f.nr'\n")
	if got["brava_dive"] != 56 || got["f.nr"] != 0 || len(got) != 2 {
		t.Errorf("frames = %v", got)
	}
}

func TestStackSidecarPath(t *testing.T) {
	if got := stackSidecarPath(filepath.Join("a", "runtime.obj")); got != filepath.Join("a", "runtime.stack") {
		t.Errorf("sidecar = %q", got)
	}
	if got := stackSidecarPath(filepath.Join("a", "runtime_debug.obj")); got != filepath.Join("a", "runtime_debug.stack") {
		t.Errorf("debug sidecar = %q", got)
	}
}
