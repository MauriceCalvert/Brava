package lower

import (
	"strings"
	"testing"

	"bravac/check"
	"bravac/diag"
	"bravac/parse"
)

// Sub-step 7.3 of value-representation plan step 7 (oir_inline_value.go,
// inline_value.go): a group that holds one reference lives in a frame block
// whose reference word owns the reference; the drop, the copy, the move and
// the box of the value count it exactly once. The runtime side is the
// fixture 00_general/R-00-REPR-2/run_by_value_refs.

// inlineFunctions lowers src at the knob's level and returns the IR text of
// the functions whose names end in each of names.
func inlineFunctions(t *testing.T, src string, level int, names ...string) map[string]string {
	t.Helper()
	return inlineFunctionsWith(t, src, level, names, nil)
}

// inlineFunctionsWith is inlineFunctions with a probe run on the lowered
// module too.
func inlineFunctionsWith(t *testing.T, src string, level int, names []string, probe func(l *lowerer)) map[string]string {
	t.Helper()
	out := map[string]string{}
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
		for _, n := range names {
			out[n] = functionIR(t, l, n)
		}
		if probe != nil {
			probe(l)
		}
	}})
	if len(errs) != 0 {
		t.Fatalf("lowering errors: %q", errs)
	}
	return out
}

const inlineRefSource = `type Index is 0..999

type Note is group
    count: Index
    text: String
end Note

type Packet is group
    count: Index
    data: List(Index)
end Packet

function spin(limit: Index) return Index require none ensure none is
    mutable current: Note = Note(count = Index(0), text = "abc")
    for step in 1..limit
        current = Note(from current, count = Index(current.count + 1))
    end for
    return current.count
end spin

function build(count: Index) return Note require none ensure none is
    first: Note = Note(count = count, text = "x")
    second: Note = Note(from first, count = Index(1))
    return second
end build

function copies() return Index require none ensure none is
    first: Note = Note(count = Index(1), text = "x")
    second: Note = first
    third: Note = Note(from second, count = Index(2))
    return Index(first.count + third.count)
end copies

function grow(limit: Index) return Index require none ensure none is
    mutable current: Packet = Packet(count = Index(0), data = List())
    for step in 1..limit
        current = Packet(from current, count = Index(current.count + 1), data = append(current.data, step))
    end for
    return current.count
end grow

function twice(limit: Index) return Index require none ensure none is
    mutable current: Packet = Packet(count = Index(0), data = List())
    for step in 1..limit
        current = Packet(from current, data = append(current.data, Index(count(current.data))))
    end for
    return Index(count(current.data))
end twice

function main() require none ensure none is
    _ = spin(Index(3))
    _ = build(Index(4))
    _ = copies()
    _ = grow(Index(3))
    _ = twice(Index(3))
end main
`

// TestInlineRefLocalsByValue: a group holding a String, rebuilt in a loop,
// never touches the Store, and its reference is released where the value
// dies; returned, it is copied to a cell once and the reference moves with
// it (no retain); a copy of it counts the reference once more. With the
// knob below 2 the group is by reference, as it was.
func TestInlineRefLocalsByValue(t *testing.T) {
	names := []string{"spin", "build", "copies", "grow", "twice"}
	off := inlineFunctions(t, inlineRefSource, 1, names...)
	on := inlineFunctions(t, inlineRefSource, 2, names...)
	if strings.Count(off["spin"], "@brava_rt_acquire") == 0 {
		t.Errorf("level 1: spin acquires nothing, the test proves nothing:\n%s", off["spin"])
	}
	if n := strings.Count(on["spin"], "@brava_rt_acquire"); n != 0 {
		t.Errorf("level 2: spin acquires %d cells, want none:\n%s", n, on["spin"])
	}
	if !strings.Contains(on["spin"], "release") {
		t.Errorf("level 2: spin never releases the value's reference:\n%s", on["spin"])
	}
	if n := strings.Count(on["build"], "@brava_rt_acquire"); n != 1 {
		t.Errorf("level 2: build acquires %d cells, want one (the result):\n%s", n, on["build"])
	}
	if n := strings.Count(on["copies"], "@brava_rt_acquire"); n != 0 {
		t.Errorf("level 2: copies acquires %d cells, want none:\n%s", n, on["copies"])
	}
	// the copy `second: Note = first` and the template read retain the text
	// (a copy gives the reference one more holder); the result moves it
	if n := strings.Count(on["copies"], "retain"); n < 2 {
		t.Errorf("level 2: copies retains %d times, want at least 2 (the copy, the kept field):\n%s", n, on["copies"])
	}
	if strings.Contains(on["build"], "retain") && strings.Count(on["build"], "retain") > strings.Count(off["build"], "retain") {
		t.Errorf("level 2: build retains more than the by-reference form:\n%s", on["build"])
	}
	// the one read of `current.data` of grow is a move out of the block
	// (the result is owned, not a view of the block): the append finds the
	// list unshared and runs in place, where the by-reference form read a
	// view and appended a copy
	if strings.Count(on["grow"], "brava_store_unique") == 0 {
		t.Errorf("level 2: grow's append never tests for an unshared list: the data read was not a move:\n%s", on["grow"])
	}
	if n := strings.Count(off["grow"], "brava_store_unique"); n != 0 {
		t.Errorf("level 1: grow tests for an unshared list (%d), the test proves nothing:\n%s", n, off["grow"])
	}
	// two reads of the field: a view each, never a move
	if strings.Count(on["twice"], "brava_store_unique") != strings.Count(off["twice"], "brava_store_unique") {
		t.Errorf("level 2: twice moves one of two reads of the field:\n%s", on["twice"])
	}
}

// TestInlineRefWordZeroed: the reference word of a by-value variable is
// null from the entry, so a drop that runs before any definition (a
// landing) releases nothing, and every drop leaves it null.
func TestInlineRefWordZeroed(t *testing.T) {
	on := inlineFunctions(t, inlineRefSource, 2, "spin")
	ir := on["spin"]
	if i, j := strings.Index(ir, "store ptr null, ptr %"), strings.Index(ir, "@brava_held_release"); i < 0 {
		t.Errorf("no cleared reference word:\n%s", ir)
	} else if j >= 0 && !strings.Contains(ir[j:], "store ptr null, ptr %") {
		t.Errorf("a release of a block's reference without clearing it:\n%s", ir)
	}
}
