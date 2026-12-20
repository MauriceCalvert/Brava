package lower

import (
	"fmt"
	"strings"
	"testing"

	"bravac/lower/ir"
)

// W3 is falsifiable: each mutation of a correct emitted function (a
// deleted release, a duplicated release, a lost old value, an in-place
// update without the sole-holder test, a released borrow, a use after
// release) is rejected; the correct function is accepted.

func w3Fn(blocks ...string) *ir.Function {
	fn := &ir.Function{Name: "@f", Sig: ir.MustSignature("ptr @f(ptr %p)")}
	for _, b := range blocks {
		lines := strings.Split(strings.TrimSpace(b), "\n")
		bb := &ir.BasicBlock{Label: strings.TrimSuffix(strings.TrimSpace(lines[0]), ":")}
		for _, l := range lines[1:] {
			bb.Lines = append(bb.Lines, "  "+strings.TrimSpace(l))
		}
		fn.Blocks = append(fn.Blocks, bb)
	}
	return fn
}

var w3TestFacts = w3Facts{
	counted: map[string]bool{"%o.v0": true, "%o.v1": true, "%o.v2": true},
	borrow:  map[string]bool{"%o.v0": true},
	loans:   map[string]bool{},
}

// the shape of `xs: List = p; xs = append(xs, 1); return xs` after the
// D-RC-4 rewrite
const w3Entry = `entry:
  store ptr null, ptr %o.v0
  store ptr null, ptr %o.v1
  store ptr null, ptr %o.v2
  store ptr %p, ptr %o.v0
  %1 = load ptr, ptr %o.v0
  call void @brava_held_retain.1(ptr %1)
  store ptr %1, ptr %o.v1
  %2 = load ptr, ptr %o.v1
  %3 = call i1 @brava_store_unique(ptr %2)
  br i1 %3, label %in, label %cp`

const w3In = `in:
  call void @brava_rt_seq_append(ptr %2, i64 1)
  br label %jn`

const w3Cp = `cp:
  %4 = call ptr @brava_rt_seq_append_persistent(ptr %2, i64 1)
  call void @brava_held_release.1(ptr %2)
  store ptr %4, ptr %o.v1
  br label %jn`

const w3Jn = `jn:
  %5 = load ptr, ptr %o.v1
  ret ptr %5`

func TestW3AcceptsTheCorrectShape(t *testing.T) {
	if errs := oirW3(w3Fn(w3Entry, w3In, w3Cp, w3Jn), w3TestFacts); len(errs) > 0 {
		t.Fatalf("W3 rejects a correct function: %v", errs)
	}
}

func TestW3RejectsMutations(t *testing.T) {
	cases := []struct {
		name   string
		blocks []string
		want   string
	}{
		{"deleted release (the old value leaks)", []string{w3Entry, w3In, strings.Replace(w3Cp, "call void @brava_held_release.1(ptr %2)\n", "", 1), w3Jn}, "overwritten while it owns"},
		{"duplicated release", []string{w3Entry, w3In, strings.Replace(w3Cp, "call void @brava_held_release.1(ptr %2)", "call void @brava_held_release.1(ptr %2)\n  call void @brava_held_release.1(ptr %2)", 1), w3Jn}, "double release"},
		{"in place without the sole-holder test", []string{strings.Replace(w3Entry, "br i1 %3, label %in, label %cp", "br label %in", 1), w3In, w3Jn}, "in place without the sole holding"},
		{"a borrowed parameter released", []string{strings.Replace(w3Entry, "call void @brava_held_retain.1(ptr %1)\n  store ptr %1, ptr %o.v1", "call void @brava_held_release.1(ptr %1)\n  %9 = call ptr @g()\n  store ptr %9, ptr %o.v1", 1), w3In, w3Cp, w3Jn}, "borrowed parameter"},
		{"a borrow moved without a copy", []string{strings.Replace(w3Entry, "call void @brava_held_retain.1(ptr %1)\n", "", 1), w3In, w3Cp, w3Jn}, "without a copy"},
		{"the result also kept (a leak at the return)", []string{w3Entry, w3In, w3Cp, strings.Replace(w3Jn, "ret ptr %5", "call void @brava_held_retain.1(ptr %5)\n  ret ptr %5", 1)}, "at the exit"},
		{"use after release", []string{w3Entry, w3In, strings.Replace(w3Cp, "store ptr %4, ptr %o.v1", "call void @h(ptr %2)\n  store ptr %4, ptr %o.v1", 1), w3Jn}, "after the slot gave it up"},
	}
	for _, c := range cases {
		errs := oirW3(w3Fn(c.blocks...), w3TestFacts)
		if len(errs) == 0 {
			t.Errorf("%s: W3 accepts it", c.name)
			continue
		}
		if !strings.Contains(strings.Join(errs, "; "), c.want) {
			t.Errorf("%s: W3 rejects it for another reason: %v", c.name, errs)
		}
	}
}

// a slot holding NONE on one path and an owned reference on the other is
// owned after the merge (its release is a no-op on the NONE path); an
// element moved into a collection's cell is no longer the slot's
func TestW3NullMergeAndCellMove(t *testing.T) {
	ok := w3Fn(`entry:
  store ptr null, ptr %o.v1
  store ptr null, ptr %o.v2
  br i1 %c, label %a, label %b`, `a:
  %1 = call ptr @g()
  store ptr %1, ptr %o.v1
  br label %j`, `b:
  store ptr null, ptr %o.v1
  br label %j`, `j:
  %2 = load ptr, ptr %o.v1
  call void @brava_held_release.1(ptr %2)
  %3 = call ptr @g()
  store ptr %3, ptr %o.v2
  %4 = load ptr, ptr %o.v2
  %5 = ptrtoint ptr %4 to i64
  call void @brava_rt_seq_append(ptr %l, i64 %5)
  ret void`)
	facts := w3Facts{counted: map[string]bool{"%o.v1": true, "%o.v2": true}, borrow: map[string]bool{}, loans: map[string]bool{}}
	if errs := oirW3(ok, facts); len(errs) > 0 {
		t.Fatalf("W3 rejects a correct function: %v", errs)
	}
	// the appended cell kept as well: a release after the move is a double release
	bad := w3Fn(`entry:
  store ptr null, ptr %o.v1
  store ptr null, ptr %o.v2
  %3 = call ptr @g()
  store ptr %3, ptr %o.v2
  %4 = load ptr, ptr %o.v2
  %5 = ptrtoint ptr %4 to i64
  call void @brava_rt_seq_append(ptr %l, i64 %5)
  %6 = load ptr, ptr %o.v2
  call void @brava_held_release.1(ptr %6)
  ret void`)
	if errs := oirW3(bad, facts); len(errs) == 0 {
		t.Fatalf("W3 accepts a release of a reference moved into a cell")
	}
}

// a Map put moves its value cell (the third argument) into the entry's
// slot (r7c): the slot no longer owns it; a release after the move is a
// double release, and a value never put leaks
func TestW3MapPutCellMove(t *testing.T) {
	facts := w3Facts{counted: map[string]bool{"%o.v2": true}, borrow: map[string]bool{}, loans: map[string]bool{}}
	put := func(after string) *ir.Function {
		return w3Fn(`entry:
  store ptr null, ptr %o.v2
  %3 = call ptr @g()
  store ptr %3, ptr %o.v2
  %4 = load ptr, ptr %o.v2
  %5 = ptrtoint ptr %4 to i64
  call void @brava_rt_coll_put_unique(ptr %m, ptr %k, i64 %5)
  ` + after + `
  ret void`)
	}
	if errs := oirW3(put(""), facts); len(errs) > 0 {
		t.Fatalf("W3 rejects a correct Map put: %v", errs)
	}
	if errs := oirW3(put("%6 = load ptr, ptr %o.v2\n  call void @brava_held_release.1(ptr %6)"), facts); len(errs) == 0 {
		t.Fatalf("W3 accepts a release of a value moved into a Map entry")
	}
	leak := w3Fn(`entry:
  store ptr null, ptr %o.v2
  %3 = call ptr @g()
  store ptr %3, ptr %o.v2
  ret void`)
	if errs := oirW3(leak, facts); len(errs) == 0 {
		t.Fatalf("W3 accepts a value that is never put nor released")
	}
}

// finding #977: what a register holds is the path's. A fresh List made
// before a check's branch, filled after it and stored in a later block,
// in a loop: on the loop's second visit the fill is still of the fresh
// value, not of the slot the first visit's store gave it to.
func TestW3RegisterPerPath(t *testing.T) {
	facts := w3Facts{counted: map[string]bool{"%o.v1": true}, borrow: map[string]bool{}, loans: map[string]bool{}}
	ok := w3Fn(`entry:
  store ptr null, ptr %o.v1
  br label %head`, `head:
  br i1 %c, label %body, label %done`, `body:
  %1 = call ptr @brava_rt_seq_new_desc(i64 0)
  br i1 %k, label %fail, label %fill`, `fail:
  call void @brava_rt_panic(ptr null, i64 0)
  unreachable`, `fill:
  call void @brava_rt_seq_append(ptr %1, i64 1)
  br i1 %k, label %fail, label %fill2`, `fill2:
  call void @brava_rt_seq_append(ptr %1, i64 2)
  br i1 %k, label %fail, label %keep`, `keep:
  store ptr %1, ptr %o.v1
  %2 = load ptr, ptr %o.v1
  call void @brava_held_release.1(ptr %2)
  store ptr null, ptr %o.v1
  br label %head`, `done:
  ret void`)
	if errs := oirW3(ok, facts); len(errs) > 0 {
		t.Fatalf("W3 rejects a correct loop (a register read through a later store): %v", errs)
	}
	// the same with the fill after the store: an in-place update of the
	// slot's value without the sole-holder test
	bad := w3Fn(`entry:
  store ptr null, ptr %o.v1
  br label %head`, `head:
  br i1 %c, label %body, label %done`, `body:
  %1 = call ptr @brava_rt_seq_new_desc(i64 0)
  store ptr %1, ptr %o.v1
  br i1 %k, label %fail, label %fill`, `fail:
  call void @brava_rt_panic(ptr null, i64 0)
  unreachable`, `fill:
  call void @brava_rt_seq_append(ptr %1, i64 1)
  %2 = load ptr, ptr %o.v1
  call void @brava_held_release.1(ptr %2)
  store ptr null, ptr %o.v1
  br label %head`, `done:
  ret void`)
	if errs := oirW3(bad, facts); len(errs) == 0 {
		t.Fatalf("W3 accepts an in-place update of a stored value without the sole-holder test")
	}
}

// finding #1253: a register read from a slot after a loop whose header
// mints the slot's version is first seen at the version of the loop's
// first visit, then at the header's own; the slot is then given up, so
// no join renames the register, and both states enter a second loop long
// enough (a chain of diamonds) to hold both. Taken first-in first-out the
// two waves chased each other around it forever; in reverse postorder the
// first loop settles before the second is entered.
func TestW3TwoWavesReachAFixedPoint(t *testing.T) {
	facts := w3Facts{counted: map[string]bool{"%o.v1": true}, borrow: map[string]bool{}, loans: map[string]bool{}}
	blocks := []string{`entry:
  store ptr null, ptr %o.v1
  %p = call ptr @g()
  store ptr %p, ptr %o.v1
  br label %outer`, `outer:
  %c = call i1 @c()
  br i1 %c, label %obody, label %oexit`, `obody:
  %q = load ptr, ptr %o.v1
  call void @brava_held_release.1(ptr %q)
  %n = call ptr @g()
  store ptr %n, ptr %o.v1
  br label %ob1`, `ob1:
  br label %ob2`, `ob2:
  br label %ob3`, `ob3:
  br label %ob4`, `ob4:
  br label %ob5`, `ob5:
  br label %ob6`, `ob6:
  br label %outer`, `oexit:
  %r = load ptr, ptr %o.v1
  br label %x1`, `x1:
  call void @h(ptr %r)
  call void @brava_held_release.1(ptr %r)
  br label %head`, `head:
  %c2 = call i1 @c()
  br i1 %c2, label %d0, label %done`}
	const n = 12
	for i := 0; i < n; i++ {
		next := "head"
		if i+1 < n {
			next = fmt.Sprintf("d%d", i+1)
		}
		blocks = append(blocks,
			fmt.Sprintf("d%d:\n  br i1 %%c2, label %%l%d, label %%r%d", i, i, i),
			fmt.Sprintf("l%d:\n  br label %%ll%d", i, i),
			fmt.Sprintf("ll%d:\n  br label %%j%d", i, i),
			fmt.Sprintf("r%d:\n  br label %%j%d", i, i),
			fmt.Sprintf("j%d:\n  br label %%%s", i, next))
	}
	blocks = append(blocks, `done:
  ret void`)
	if errs := oirW3(w3Fn(blocks...), facts); len(errs) > 0 {
		t.Fatalf("W3 rejects a correct function: %v", errs)
	}
}

// Rule L (oir termUses, finding #2333): a `mutable` parameter's slot
// cleared as a call takes its reference moves that reference into the
// register that read it, which the owned call consumes; the panic exit
// accepts the loan given back null, a normal return does not, and a slot
// cleared with no register holding its reference is still a leak.
func TestW3LoanClearedByOwnedCall(t *testing.T) {
	facts := w3Facts{counted: map[string]bool{"%a.acc": true, "%o.v9": true}, borrow: map[string]bool{},
		loans: map[string]bool{"%a.acc": true}, ownCalls: map[string][]bool{"@brava_push$own": {true}}}
	call := func(rebind, exitLabel string) *ir.Function {
		return w3Fn(`entry:
  store ptr null, ptr %o.v9
  %14 = load ptr, ptr %a.acc
  store ptr null, ptr %a.acc
  %16 = call ptr @brava_push$own(ptr %14)
  %p6w.1 = load i64, ptr @brava_rt_pword, typedalign 8
  %p6z.1 = icmp ne i64 %p6w.1, 0
  br i1 %p6z.1, label %`+exitLabel+`, label %c1`, `c1:
  store ptr %16, ptr %o.v9
  %17 = load ptr, ptr %o.v9
  `+rebind+`
  ret void`, exitLabel+`:
  store i64 1, ptr @brava_rt_pword, typedalign 8
  ret void`)
	}
	if errs := oirW3(call("store ptr %17, ptr %a.acc", "p6.exit"), facts); len(errs) > 0 {
		t.Fatalf("W3 rejects a loan taken by an owned call and given back null at the panic exit: %v", errs)
	}
	if errs := oirW3(call("call void @brava_held_release.1(ptr %17)", "p6.exit"), facts); len(errs) == 0 {
		t.Fatalf("W3 accepts a loan not given back at a normal return")
	}
	if errs := oirW3(call("store ptr %17, ptr %a.acc", "p6.other"), facts); len(errs) == 0 {
		t.Fatalf("W3 accepts a loan given back null at a return that is not the panic exit")
	}
	leak := w3Fn(`entry:
  store ptr null, ptr %a.acc
  %1 = call ptr @g()
  store ptr %1, ptr %a.acc
  ret void`)
	if errs := oirW3(leak, facts); len(errs) == 0 {
		t.Fatalf("W3 accepts a loan's reference cleared with nothing holding it")
	}
}
