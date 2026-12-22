package lower

import (
	"strings"
	"testing"

	"bravac/check"
	"bravac/diag"
	"bravac/parse"
)

// Sub-step 7.1 of value-representation plan step 7 (inline_value.go): which
// types are held by value, and the helpers that box, unbox, copy, drop and
// dup such a value, checked on the IR they emit.

const inlineValueSource = `type Index is 0..999

type State is group
    running: Boolean
    held: Boolean
    waiting: Boolean
end State

type Metre is digits 15 0.0..1000.0

type Pointish is group
    across: Index
    down: Index
    weight: Metre
end Pointish

type Packet is group
    link: Index
    id: Index
    data: List(Index)
end Packet

type Wrapped is group
    state: State
    count: Index
end Wrapped

type Choice is (Small(n: Index), Big(items: List(Index)))

type Holder is group
    choice: Choice
end Holder

function make_packet(d: List(Index)) return Packet require none ensure none is
    return Packet(link = Index(1), id = Index(2), data = d)
end make_packet

function main() require none ensure none is
    my_state: State = State(running = true, held = false, waiting = false)
    my_point: Pointish = Pointish(across = Index(1), down = Index(2), weight = Metre(1.5))
    my_wrap: Wrapped = Wrapped(state = my_state, count = Index(3))
    my_hold: Holder = Holder(choice = Small(n = Index(1)))
    _ = my_state
    _ = my_point
    _ = my_wrap
    _ = my_hold
end main
`

// lowerInlineProbe lowers inlineValueSource at the knob level and runs
// probe on the lowerer once the bodies are lowered.
func lowerInlineProbe(t *testing.T, level int, probe func(l *lowerer)) {
	t.Helper()
	src := inlineValueSource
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
	_, errs := LowerWithOptions(parse.ProgramUnitPackage(f, "", "t"), cr, nil, "", Options{TestInlineValues: level, testAfterBodies: probe})
	if len(errs) != 0 {
		t.Fatalf("lowering errors: %q", errs)
	}
}

func probeType(t *testing.T, l *lowerer, name string) *check.TypeInfo {
	t.Helper()
	for ti := range l.layoutByType {
		if check.DisplayName(l.cr, ti) == name {
			return ti
		}
	}
	t.Fatalf("no type %s among the layouts", name)
	return nil
}

// emitProbe runs emit in a scratch function and returns its IR lines; the
// function leaves the module.
func emitProbe(l *lowerer, emit func()) string {
	fn, blk := l.b.Fn, l.b.Block
	probe := l.b.NewFunction("void @probe(ptr %p, ptr %q)", "probe")
	l.b.StartBlock("entry")
	emit()
	var sb strings.Builder
	for _, b := range probe.Blocks {
		sb.WriteString(b.Label + ":\n")
		sb.WriteString(strings.Join(b.Lines, "\n") + "\n")
	}
	l.b.Mod.Funcs = l.b.Mod.Funcs[:len(l.b.Mod.Funcs)-1]
	l.b.Fn, l.b.Block = fn, blk
	return sb.String()
}

// TestInlineHeldKnob: off, no type is held by value; at level 1 the
// k = 0 groups are, at level 2 the k = 1 group too; a group holding an
// inline aggregate or a union is not (its cell holds a pointer), at any level.
func TestInlineHeldKnob(t *testing.T) {
	for level, want := range map[int]map[string]bool{
		0: {},
		1: {"State": true, "Pointish": true},
		2: {"State": true, "Pointish": true, "Packet": true},
	} {
		lowerInlineProbe(t, level, func(l *lowerer) {
			for _, name := range []string{"State", "Pointish", "Packet", "Wrapped", "Holder"} {
				_, got := l.inlineHeld(probeType(t, l, name))
				if got != want[name] {
					t.Errorf("level %d: %s held by value = %v, want %v", level, name, got, want[name])
				}
			}
		})
	}
}

// TestInlineHelpersK0: a k = 0 value is boxed by a cell acquire and a
// payload copy, unboxed and copied by a payload copy; dup and drop emit
// nothing.
func TestInlineHelpersK0(t *testing.T) {
	lowerInlineProbe(t, 2, func(l *lowerer) {
		info, ok := l.inlineHeld(probeType(t, l, "Pointish"))
		if !ok {
			t.Fatal("Pointish not held by value")
		}
		if info.refTI != nil || info.lay.Refs != 0 {
			t.Errorf("k = 0 value with a reference")
		}
		ir := emitProbe(l, func() {
			blk := l.blockAlloca(info)
			cell := l.boxBlock(info, blk)
			_ = cell
		})
		for _, want := range []string{"alloca %Pointish, align 8", "@brava_rt_acquire", "call void @llvm.memcpy.p0.p0.i64("} {
			if !strings.Contains(ir, want) {
				t.Errorf("box: missing %q in\n%s", want, ir)
			}
		}
		if got := emitProbe(l, func() { l.dupRef(info, "%p"); l.dropRef(info, "%p") }); strings.TrimSpace(strings.TrimPrefix(got, "entry:")) != "" {
			t.Errorf("dup/drop of a k = 0 value emitted:\n%s", got)
		}
		if got := emitProbe(l, func() { l.unboxBlock(info, "%p", "%q") }); strings.Count(got, "llvm.memcpy") != 1 || strings.Contains(got, "call void @brava_") {
			t.Errorf("unbox of a k = 0 value:\n%s", got)
		}
		if got := emitProbe(l, func() { l.copyBlock(info, "%p", "%q") }); strings.Count(got, "llvm.memcpy") != 1 {
			t.Errorf("copy of a k = 0 value:\n%s", got)
		}
	})
}

// TestInlineHelpersK1: the reference of a k = 1 value is loaded from its
// offset and retained by unbox, copy and dup, released by drop, and given
// to the cell by box without a count.
func TestInlineHelpersK1(t *testing.T) {
	lowerInlineProbe(t, 2, func(l *lowerer) {
		info, ok := l.inlineHeld(probeType(t, l, "Packet"))
		if !ok {
			t.Fatal("Packet not held by value")
		}
		if info.lay.Refs != 1 || info.lay.RefOffset != 0 || info.refTI == nil {
			t.Fatalf("Packet: refs %d at %d, type %v", info.lay.Refs, info.lay.RefOffset, info.refTI)
		}
		drop := emitProbe(l, func() { l.dropRef(info, "%p") })
		if !strings.Contains(drop, "load ptr, ptr %p") || !strings.Contains(drop, "release") {
			t.Errorf("drop:\n%s", drop)
		}
		dup := emitProbe(l, func() { l.dupRef(info, "%p") })
		if !strings.Contains(dup, "load ptr, ptr %p") || !strings.Contains(dup, "retain") {
			t.Errorf("dup:\n%s", dup)
		}
		for name, emit := range map[string]func(){
			"unbox": func() { l.unboxBlock(info, "%p", "%q") },
			"copy":  func() { l.copyBlock(info, "%p", "%q") },
		} {
			got := emitProbe(l, emit)
			if strings.Count(got, "llvm.memcpy") != 1 || !strings.Contains(got, "retain") {
				t.Errorf("%s:\n%s", name, got)
			}
		}
		box := emitProbe(l, func() { l.boxBlock(info, "%p") })
		if !strings.Contains(box, "llvm.memcpy") || strings.Contains(box, "retain") || strings.Contains(box, "release") {
			t.Errorf("box must move the reference, not count it:\n%s", box)
		}
	})
}

// TestInlineRefWhen: a reference present for some members of a union only
// is guarded by the tag test, at the tag's offset and width, and is at the
// reference's offset.
func TestInlineRefWhen(t *testing.T) {
	lowerInlineProbe(t, 2, func(l *lowerer) {
		lay := &check.Layout{Refs: 1, RefOffset: 8, RefWhen: &check.RefPresence{TagOffset: 0, TagBytes: 1, Members: []bool{false, true, true}}}
		got := emitProbe(l, func() {
			l.withRef(lay, "%p", func(r string) { l.b.Emit("call void @use(ptr %s)", r) })
		})
		for _, want := range []string{
			"load i8, ptr %p",
			"icmp eq i8", ", 1", ", 2",
			"or i1",
			"br i1",
			"i8, ptr %p, i64 8",
			"load ptr, ptr",
			"call void @use(",
		} {
			if !strings.Contains(got, want) {
				t.Errorf("missing %q in\n%s", want, got)
			}
		}
		if strings.Contains(got, "icmp eq i8 %") && strings.Contains(got, ", 0\n") {
			t.Errorf("an absent member tested:\n%s", got)
		}
	})
}

// Sub-step 7.2 (oir_inline_value.go): a local of a group that holds no
// reference lives in a block of the frame; a use outside the native ones
// (a result leaving the frame) takes a heap copy.

const inlineLocalsSource = `type Index is 0..999

type Task is group
    running: Boolean
    held: Boolean
    count: Index
end Task

function spin(limit: Index) return Index require none ensure none is
    mutable current: Task = Task(running = true, held = false, count = Index(0))
    for step in 1..limit
        current = Task(from current, count = Index(current.count + 1), held = not current.held)
    end for
    return current.count
end spin

function build(count: Index) return Task require none ensure none is
    first: Task = Task(running = true, held = false, count = count)
    second: Task = Task(from first, held = true)
    return second
end build

function main() require none ensure none is
    _ = spin(Index(3))
    _ = build(Index(4))
end main
`

// functionIR is the IR text of the lowered function whose name ends in
// suffix.
func functionIR(t *testing.T, l *lowerer, suffix string) string {
	t.Helper()
	for _, fn := range l.b.Mod.Funcs {
		if strings.HasSuffix(fn.Sig.Name, suffix) || strings.HasSuffix(fn.Name, suffix) {
			var sb strings.Builder
			for _, b := range fn.Blocks {
				sb.WriteString(b.Label + ":\n" + strings.Join(b.Lines, "\n") + "\n")
			}
			return sb.String()
		}
	}
	t.Fatalf("no function %s", suffix)
	return ""
}

// TestInlineLocalsByValue: with the knob on, the group a loop rebuilds
// never touches the Store (its fields live in a frame block, rebuilt by
// field stores), and a group returned is copied to a cell once, at the
// return; with the knob off both allocate as they did.
func TestInlineLocalsByValue(t *testing.T) {
	src := inlineLocalsSource
	run := func(level int) (spin, build string) {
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
		_, errs := LowerWithOptions(parse.ProgramUnitPackage(f, "", "t"), cr, nil, "", Options{TestInlineValues: level, testAfterBodies: func(l *lowerer) {
			spin, build = functionIR(t, l, "spin"), functionIR(t, l, "build")
		}})
		if len(errs) != 0 {
			t.Fatalf("lowering errors: %q", errs)
		}
		return
	}
	spin0, build0 := run(0)
	spin1, build1 := run(1)
	if strings.Count(spin0, "@brava_rt_acquire") == 0 {
		t.Errorf("knob off: spin allocates nothing, the test proves nothing:\n%s", spin0)
	}
	if n := strings.Count(spin1, "@brava_rt_acquire"); n != 0 {
		t.Errorf("knob on: spin acquires %d cells, want none:\n%s", n, spin1)
	}
	if n := strings.Count(build1, "@brava_rt_acquire"); n != 1 {
		t.Errorf("knob on: build acquires %d cells, want one (the result):\n%s", n, build1)
	}
	if n := strings.Count(build1, "llvm.memcpy"); n == 0 {
		t.Errorf("knob on: build boxes its result without a payload copy:\n%s", build1)
	}
	if n0, n1 := strings.Count(build0, "@brava_rt_acquire"), strings.Count(build1, "@brava_rt_acquire"); n1 > n0 {
		t.Errorf("knob on: build allocates more (%d) than off (%d)", n1, n0)
	}
}

const inlineBoxSource = `type Index is 0..999

type Task is group
    running: Boolean
    held: Boolean
    count: Index
end Task

function read(task: Task) return Index require none ensure none is
    return task.count
end read

function through(count: Index) return Index require none ensure none is
    mutable current: Task = Task(running = true, held = false, count = Index(0))
    for step in 1..count
        current = Task(from current, held = not current.held)
    end for
    return read(current)
end through

function stored(count: Index) return List(Task) require none ensure none is
    first: Task = Task(running = true, held = false, count = count)
    second: Task = Task(from first, held = true)
    return List(first, second)
end stored

function keep(task: Task) return Task require none ensure none is
    return task
end keep

function kept(count: Index) return Index require none ensure none is
    mutable current: Task = Task(running = true, held = false, count = Index(0))
    for step in 1..count
        current = Task(from current, held = not current.held)
    end for
    return keep(current).count
end kept

function main() require none ensure none is
    _ = through(Index(3))
    _ = stored(Index(4))
    _ = kept(Index(3))
end main
`

// TestInlineBoxAtCall: a by-value group handed to a function that only
// reads its parameter is passed by address (sub-step 7.5, the callee's .vp
// variant): no box, no acquisition. Handed to a function the variant cannot
// serve (here one that returns its parameter, which owns it, so the plain
// symbol is called) it is boxed once, for the call, and the box is released
// after it. A group an element store consumes stays by reference,
// allocating as it did.
func TestInlineBoxAtCall(t *testing.T) {
	src := inlineBoxSource
	run := func(level int) (through, stored, kept string) {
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
		_, errs := LowerWithOptions(parse.ProgramUnitPackage(f, "", "t"), cr, nil, "", Options{TestInlineValues: level, testAfterBodies: func(l *lowerer) {
			through, stored, kept = functionIR(t, l, "through"), functionIR(t, l, "stored"), functionIR(t, l, "kept")
		}})
		if len(errs) != 0 {
			t.Fatalf("lowering errors: %q", errs)
		}
		return
	}
	through0, stored0, kept0 := run(0)
	through1, stored1, kept1 := run(1)
	if n := strings.Count(through1, "@brava_rt_acquire"); n != 0 {
		t.Errorf("knob on: through acquires %d cells, want none (read takes the block's address):\n%s", n, through1)
	}
	if !strings.Contains(through1, "read.vp") {
		t.Errorf("knob on: through does not call the by-value-parameter variant of read:\n%s", through1)
	}
	if n0, n1 := strings.Count(through0, "@brava_rt_acquire"), strings.Count(through1, "@brava_rt_acquire"); n1 >= n0 {
		t.Errorf("knob on: through acquires %d cells, off %d: no gain", n1, n0)
	}
	if strings.Contains(kept1, "keep.vp") {
		t.Errorf("knob on: kept calls a variant of keep, which owns its parameter:\n%s", kept1)
	}
	if n := strings.Count(kept1, "@brava_rt_acquire"); n < 1 {
		t.Errorf("knob on: kept acquires %d cells, want at least one (the box for the call):\n%s", n, kept1)
	}
	if n0, n1 := strings.Count(kept0, "@brava_rt_acquire"), strings.Count(kept1, "@brava_rt_acquire"); n1 > n0 {
		t.Errorf("knob on: kept acquires %d cells, off %d: worse than off", n1, n0)
	}
	if !strings.Contains(kept1, "release") {
		t.Errorf("knob on: kept never releases its box:\n%s", kept1)
	}
	if n0, n1 := strings.Count(stored0, "@brava_rt_acquire"), strings.Count(stored1, "@brava_rt_acquire"); n1 < n0 {
		t.Errorf("knob on: stored acquires %d cells, off %d: an element store took a block", n1, n0)
	}
}
