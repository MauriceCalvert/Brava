package lower

import (
	"regexp"
	"strings"
	"testing"

	"bravac/check"
	"bravac/diag"
	"bravac/parse"
)

// compileSteadySource lowers src as the program of a manifest that selects
// memory_discipline = Static(steady_state_function = steady).
func compileSteadySource(t *testing.T, src, steady string) string {
	t.Helper()
	f, pdiags := parse.Parse([]byte(src), "t.brava")
	if diag.HasErrors(pdiags) {
		t.Fatalf("parse errors:\n%s", diag.Report(pdiags, []byte(src)))
	}
	cr := check.NewCheckResult()
	cr.SteadyStateFunction = steady
	pkg, rdiags := check.ResolveWithLoader(parse.ProgramUnitPackage(f, "", ""), check.BuildUniverse(), cr, ioTestLoader(t))
	if diag.HasErrors(rdiags) {
		t.Fatalf("resolve errors:\n%s", diag.Report(rdiags, []byte(src)))
	}
	if cdiags := check.CheckWithOptions(parse.ProgramUnitPackage(f, "", ""), pkg, cr, false); diag.HasErrors(cdiags) {
		t.Fatalf("check errors:\n%s", diag.Report(cdiags, []byte(src)))
	}
	defer func() {
		if r := recover(); r != nil {
			t.Fatalf("lowering panicked: %v", r)
		}
	}()
	return Lower(parse.ProgramUnitPackage(f, "", "t"), cr)
}

const freezeProgram = `
type Count5 is 0..1000

function steady(n: Count5) return Count5 require none ensure none is
    return n
end steady

function other(n: Count5) return Count5 require none ensure none is
    return n
end other

function main() require none ensure none is
    first: Count5 = other(3)
    second: Count5 = steady(first)
end main
`

var (
	freezeEnterRe = regexp.MustCompile(`call [a-z0-9]+ @brava_rt_freeze_enter(?:\.nr)?\(\)`)
	freezeLeaveRe = regexp.MustCompile(`call [a-z0-9]+ @brava_rt_freeze_leave(?:\.nr)?\(\)`)
)

// R-14-NOALLOC-10: `main` brackets its call of the steady-state function with
// the freeze's enter and leave, and no other call. (The two are `.nr` calls
// when the runtime's facts say they raise nothing, plain calls otherwise.)
func TestFreezeBracketsTheSteadyStateCall(t *testing.T) {
	ir := compileSteadySource(t, freezeProgram, "steady")
	enter := freezeEnterRe.FindAllStringIndex(ir, -1)
	leave := freezeLeaveRe.FindAllStringIndex(ir, -1)
	if len(enter) != 1 || len(leave) != 1 {
		t.Fatalf("want one enter and one leave, got %d and %d", len(enter), len(leave))
	}
	if enter[0][0] > leave[0][0] {
		t.Fatalf("the leave comes before the enter")
	}
	between := ir[enter[0][0]:leave[0][0]]
	if !strings.Contains(between, "@brava_steady") {
		t.Errorf("the steady-state call is not between the freeze calls:\n%s", between)
	}
	if strings.Contains(between, "@brava_other") {
		t.Errorf("another call is inside the freeze:\n%s", between)
	}
}

// A program of the elastic mode has no freeze calls, nor has a program whose
// manifest names no steady-state function.
func TestFreezeAbsentWithoutStaticDiscipline(t *testing.T) {
	ir := compileSource(t, freezeProgram)
	if strings.Contains(ir, "brava_rt_freeze_enter") || strings.Contains(ir, "brava_rt_freeze_leave") {
		t.Errorf("an Unrestricted program calls the freeze")
	}
}

const boundedSteadyProgram = `
use Collections

type Small is 0..100
type Ring is BoundedList(Small, 4)
type Group is BoundedSet(Small, 4)
type Table is BoundedMap(Small, Small, 4)
type Name is BoundedString(8)

function with_last(ring: Ring) return Ring require count(ring) < 4 ensure none is
    return append(ring, 9)
end with_last

function counted(ring: Ring) return Small require count(ring) < 4 ensure none is
    grown: Ring = append(ring, 1)
    return Small(count(grown))
end counted

function steady(ring: Ring, seen: Group, table: Table, name: Name) require count(ring) < 3 and count(seen) < 3 and count(table) < 3 and count(name) < 6 ensure none is
    grown: Ring = append(ring, 3)
    shorter: Ring = remove(ring, 1)
    ended: Ring = with_last(grown)
    total: Small = counted(ring)
    added: Group = add(seen, 7)
    put_in: Table = put(table, 7, 8)
    longer: Name = name & "cd"
end steady

function main() require none ensure none is
    ring: Ring = List(2, 1)
    seen: Group = Set(1, 2)
    table: Table = Map(1 = 2)
    name: Name = "ab"
    steady(ring, seen, table, name)
end main
`

// R-14-NOALLOC-3, R-17-BOUNDED-2 (finding #2830): an update of a bounded
// value the caller still holds is built in the frame of the local that
// receives it. The steady-state function's IR holds no call that takes a
// value from the Store: no persistent update, no clone, no fresh sequence.
func TestBoundedUpdatesOfSharedValuesTakeNothingFromTheStore(t *testing.T) {
	ir := compileSteadySource(t, boundedSteadyProgram, "steady")
	// the text of the steady-state function and of the variants of the
	// functions it calls that its call sites reach (the result written into
	// the caller's slot, the owned parameter form)
	var body strings.Builder
	want := map[string]bool{"@brava_steady": true, "@brava_steady$own": true,
		"@brava_with_last.sret": true, "@brava_counted$own": true}
	for _, fn := range strings.Split(ir, "\ndefine ")[1:] {
		head := fn[:strings.Index(fn, "\n")]
		at := strings.Index(head, "@")
		name := head[at : at+strings.Index(head[at:], "(")]
		if want[name] {
			body.WriteString("define " + fn + "\n")
		}
	}
	if body.Len() == 0 {
		t.Fatalf("no function of the steady state found in the IR")
	}
	for _, bad := range []string{"_persistent", "seq_clone", "coll_clone", "seq_new_like", "heap_new", "store_alloc"} {
		if strings.Contains(body.String(), bad) {
			t.Errorf("the steady state calls %q, a value taken from the Store:\n%s", bad, body.String())
		}
	}
}

// steadyStoreCalls is the Store-taking runtime calls reachable from the
// function root of the IR ir: a call to a value built on the Store (a
// persistent update, a clone, a fresh sequence or object, a scratch block).
// The in-place variants of the update and ordering kernels are not among
// them: on a bounded value they work in its own block.
func steadyStoreCalls(ir, root string) []string {
	defs := map[string]string{}
	for _, fn := range strings.Split(ir, "\ndefine ")[1:] {
		head := fn[:strings.Index(fn, "\n")]
		at := strings.Index(head, "@")
		name := head[at : at+strings.Index(head[at:], "(")]
		end := strings.Index(fn, "\n}\n")
		if end < 0 {
			end = len(fn)
		}
		defs[name] = fn[:end]
	}
	callRe := regexp.MustCompile(`call [^@\n]*(@"[^"]+"|@[A-Za-z0-9_.$]+)\(`)
	bad := regexp.MustCompile(`_persistent|seq_clone|coll_clone|seq_new|set_new|coll_new|map_new|heap_new|store_alloc|seq_concat|seq_wide_buf|obj_new|seq_reserve_exact|set_add$`)
	seen := map[string]string{root: ""}
	queue := []string{root}
	var out []string
	for len(queue) > 0 {
		f := queue[0]
		queue = queue[1:]
		body, ok := defs[f]
		if !ok {
			continue
		}
		for _, m := range callRe.FindAllStringSubmatch(body, -1) {
			c := m[1]
			if _, dup := seen[c]; dup {
				continue
			}
			seen[c] = f
			if _, defined := defs[c]; defined {
				queue = append(queue, c)
			} else if bad.MatchString(c) {
				chain := c
				for p := f; p != ""; p = seen[p] {
					chain += " <- " + p
				}
				out = append(out, chain)
			}
		}
	}
	return out
}

const boundedGroupFieldProgram = `
use Collections

type Small is 0..100
type Ring is BoundedList(Small, 4)
type Group is BoundedSet(Small, 4)
type Table is BoundedMap(Small, Small, 4)
type Name is BoundedString(8)

group Holder is
    ring: Ring
    seen: Group
    table: Table
    name: Name
    size: Small
end Holder

function steady(held: Holder) require count(held.ring) <= 4 and count(held.seen) <= 4 and count(held.table) <= 4 and count(held.name) <= 8 ensure none is
    if count(held.ring) < 4 and count(held.seen) < 4 and count(held.table) < 4 and count(held.name) < 7
        grown: Ring = append(held.ring, 3)
        added: Group = add(held.seen, 7)
        put_in: Table = put(held.table, 7, 8)
        longer: Name = held.name & "cd"
        copied: Ring = held.ring
        rebuilt: Holder = Holder(from held, ring = append(held.ring, 4), size = 2)
        if count(grown) == 3 and count(added) == 3 and count(put_in) == 2 and count(longer) == 4 and count(copied) == 2 and count(rebuilt.ring) == 3
            held2: Holder = rebuilt
        end if
    end if
end steady

function main() require none ensure none is
    held: Holder = Holder(ring = List(2, 1), seen = Set(1, 2), table = Map(1 = 2), name = "ab", size = 1)
    steady(held)
end main
`

// R-14-NOALLOC-3, R-17-BOUNDED-2 (finding #2830): a bounded value held in a
// group field is read by a contract clause, copied into a local and updated
// without a value taken from the Store.
func TestBoundedGroupFieldsTakeNothingFromTheStore(t *testing.T) {
	ir := compileSteadySource(t, boundedGroupFieldProgram, "steady")
	if calls := steadyStoreCalls(ir, "@brava_steady"); len(calls) > 0 {
		t.Errorf("the steady state takes values from the Store:\n%s", strings.Join(calls, "\n"))
	}
}

const boundedCallResultProgram = `
use Collections

type Small is 0..100
type Ring is BoundedList(Small, 4)
type Group is BoundedSet(Small, 4)
type Table is BoundedMap(Small, Small, 4)
type Name is BoundedString(8)

group Holder is
    ring: Ring
    size: Small
end Holder

function ring_with(ring: Ring) return Ring require count(ring) < 4 ensure none is
    return append(ring, 3)
end ring_with

function ring_len(ring: Ring) return Small require none ensure none is
    return Small(count(ring))
end ring_len

function ring_pass(ring: Ring) return Ring require count(ring) < 4 ensure none is
    return ring_with(ring)
end ring_pass

function set_with(seen: Group) return Group require count(seen) < 4 ensure none is
    return add(seen, 7)
end set_with

function table_with(table: Table) return Table require count(table) < 4 ensure none is
    return put(table, 7, 8)
end table_with

function name_with(name: Name) return Name require count(name) < 6 ensure none is
    return name & "cd"
end name_with

function steady(ring: Ring, seen: Group, table: Table, name: Name) require count(ring) < 3 and count(seen) < 3 and count(table) < 3 and count(name) < 6 ensure none is
    total: Small = count(ring_with(ring))
    other: Small = ring_len(ring_with(ring))
    passed: Ring = ring_pass(ring)
    held: Holder = Holder(ring = ring_with(ring), size = 1)
    mutable acc: Ring = ring
    acc = ring_with(acc)
    members: Group = set_with(seen)
    entries: Table = table_with(table)
    letters: Name = name_with(name)
    if total > 0 and other > 0 and count(passed) > 0 and count(held.ring) > 0 and count(acc) > 0 and count(members) > 0 and count(entries) > 0 and count(letters) > 0
        total = 1
    end if
end steady

function main() require none ensure none is
    ring: Ring = List(2, 1)
    seen: Group = Set(1, 2)
    table: Table = Map(1 = 2)
    name: Name = "ab"
    steady(ring, seen, table, name)
end main
`

// R-14-NOALLOC-3, R-17-BOUNDED-2 (finding #2830): the result of a function
// returning a bounded value is written into a block of the caller's frame
// wherever it goes: an operand, an argument, a field of a group, the
// function's own result (`return f(x)`), a Set, a Map or a String.
func TestBoundedCallResultsTakeNothingFromTheStore(t *testing.T) {
	ir := compileSteadySource(t, boundedCallResultProgram, "steady")
	if calls := steadyStoreCalls(ir, "@brava_steady"); len(calls) > 0 {
		t.Errorf("the steady state takes values from the Store:\n%s", strings.Join(calls, "\n"))
	}
}

// The same fields without a contract clause: the copy of a field into a
// local, an update of a field's value and a group rebuilt with one new field
// take nothing from the Store (the clause is the part that did not lower).
func TestBoundedGroupFieldCopiesTakeNothingFromTheStore(t *testing.T) {
	src := strings.Replace(boundedGroupFieldProgram,
		"require count(held.ring) <= 4 and count(held.seen) <= 4 and count(held.table) <= 4 and count(held.name) <= 8 ensure none is",
		"require none ensure none is", 1)
	ir := compileSteadySource(t, src, "steady")
	if calls := steadyStoreCalls(ir, "@brava_steady"); len(calls) > 0 {
		t.Errorf("the steady state takes values from the Store:\n%s", strings.Join(calls, "\n"))
	}
}

const boundedOperandProgram = `
use Collections

type Small is 0..100
type Ring is BoundedList(Small, 4)
type Group is BoundedSet(Small, 4)
type Table is BoundedMap(Small, Small, 4)
type Name is BoundedString(8)

function ring_len(ring: Ring) return Small require none ensure none is
    return Small(count(ring))
end ring_len

function steady(ring: Ring, seen: Group, table: Table, name: Name) require count(ring) == 2 and count(seen) == 2 and count(table) == 1 and count(name) == 2 ensure none is
    grown: Small = Small(count(append(ring, 3)))
    ended: Small = last(append(ring, 3))
    joined: Small = Small(count(ring & ring))
    members: Small = Small(count(add(seen, 9)))
    entries: Small = Small(count(put(table, 7, 8)))
    letters: Small = Small(count(name & "cd"))
    passed: Small = ring_len(append(ring, 3))
    if grown == 3 and ended == 3 and joined == 4 and members == 3 and entries == 2 and letters == 4 and passed == 3
        done: Small = 1
    end if
end steady

function main() require none ensure none is
    ring: Ring = List(2, 1)
    seen: Group = Set(1, 2)
    table: Table = Map(1 = 2)
    name: Name = "ab"
    steady(ring, seen, table, name)
end main
`

// R-14-NOALLOC-3, R-17-BOUNDED-2 (finding #2830): an update of a bounded
// value that one read takes (an operand, an argument of a function that only
// reads it) is built in a block of the frame, not as a value taken from the
// Store.
func TestBoundedOperandUpdatesTakeNothingFromTheStore(t *testing.T) {
	ir := compileSteadySource(t, boundedOperandProgram, "steady")
	if calls := steadyStoreCalls(ir, "@brava_steady"); len(calls) > 0 {
		t.Errorf("the steady state takes values from the Store:\n%s", strings.Join(calls, "\n"))
	}
}
