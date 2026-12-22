package lower

import (
	"strings"
	"testing"

	"bravac/check"
)

// Sub-step 7.6 of value-representation plan step 7 (inline_value_union.go):
// a data union built and read in one function lives in a frame block, level 3
// of the knob. The runtime side is the fixture
// 00_general/R-00-REPR-2/run_by_value_unions.

const inlineUnionSource = `type Small is 0..1000

type Shape is
    (Circle(radius: Small),
     Rect(width: Small, height: Small),
     Label(text: String),
     Empty)

type Pair is
    (Both(first: Small, second: Small),
     Nothing)

type Wrapped is
    (Boxed(inner: Pair),
     Plain(count: Small))

function area(shape: Shape) return Small require none ensure none is
    case shape is
        when Circle
            return Small(shape.radius * 3)
        when Rect
            return Small(shape.width * shape.height)
        when Label
            return Small(count(shape.text))
        when Empty
            return Small(1)
    end case
end area

function local_area(n: Small) return Small require none ensure none is
    shape: Shape = Rect(width = n, height = Small(2))
    case shape is
        when Circle
            return Small(shape.radius * 3)
        when Rect
            return Small(shape.width * shape.height)
        when Label
            return Small(count(shape.text))
        when Empty
            return Small(1)
    end case
end local_area

function label_area(n: Small) return Small require none ensure none is
    shape: Shape = Label(text = "ab")
    case shape is
        when Circle
            return Small(0)
        when Rect
            return Small(0)
        when Label
            return Small(count(shape.text) + n)
        when Empty
            return Small(0)
    end case
end label_area

function boxed_area(n: Small) return Small require none ensure none is
    shape: Shape = Rect(width = n, height = Small(2))
    return area(shape)
end boxed_area

function member_union(n: Small) return Small require none ensure none is
    wrapped: Wrapped = Plain(count = n)
    case wrapped is
        when Boxed
            return Small(0)
        when Plain
            return wrapped.count
    end case
end member_union

function main() require none ensure none is
    _ = local_area(Small(3))
    _ = label_area(Small(3))
    _ = boxed_area(Small(3))
    _ = member_union(Small(3))
end main
`

// TestInlineUnionByValue: with the knob at 3 a union built and read in one
// function takes no cell from the Store; a union that holds a String
// releases it where the value dies; handed to another function it is passed as
// its block (the callee's variant); below 3 the cell is acquired as it was.
func TestInlineUnionByValue(t *testing.T) {
	names := []string{"local_area", "label_area", "boxed_area", "member_union"}
	off := inlineFunctions(t, inlineUnionSource, 2, names...)
	on := inlineFunctions(t, inlineUnionSource, 3, names...)
	for _, n := range []string{"local_area", "label_area", "boxed_area"} {
		if strings.Count(off[n], "@brava_rt_acquire") == 0 {
			t.Errorf("level 2: %s acquires nothing, the test proves nothing:\n%s", n, off[n])
		}
	}
	if n := strings.Count(on["local_area"], "@brava_rt_acquire"); n != 0 {
		t.Errorf("level 3: local_area acquires %d cells, want none:\n%s", n, on["local_area"])
	}
	if n := strings.Count(on["label_area"], "@brava_rt_acquire"); n == 0 {
		// the String literal is static: no acquisition is expected either
		if !strings.Contains(on["label_area"], "iu_") {
			t.Errorf("level 3: label_area has no by-value union block:\n%s", on["label_area"])
		}
	}
	if !strings.Contains(on["label_area"], "release") {
		t.Errorf("level 3: label_area never releases the String the block holds:\n%s", on["label_area"])
	}
	// the call reads the block in place, through the callee's variant
	// (stage 3, TestInlineUnionParams): no box
	if !strings.Contains(on["boxed_area"], "area.vp") || strings.Contains(on["boxed_area"], "iu_box") || strings.Contains(on["boxed_area"], "@brava_rt_acquire") {
		t.Errorf("level 3: boxed_area is not passed to area.vp as its block:\n%s", on["boxed_area"])
	}
	// a union with a member union field stays as it was
	if n, m := strings.Count(on["member_union"], "@brava_rt_acquire"), strings.Count(off["member_union"], "@brava_rt_acquire"); n > m {
		t.Errorf("level 3: member_union acquires more than the by-reference form (%d > %d):\n%s", n, m, on["member_union"])
	}
}

// unionProbeType is the union type of that name among the layouts.
func unionProbeType(t *testing.T, l *lowerer, name string) *check.TypeInfo {
	t.Helper()
	for ti := range l.unionLayouts {
		if check.DisplayName(l.cr, ti) == name {
			return ti
		}
	}
	t.Fatalf("no union %s among the layouts", name)
	return nil
}

// TestInlineUnionKnobLevels: level 3 admits a data union, no lower level does.
func TestInlineUnionKnobLevels(t *testing.T) {
	for level, want := range map[int]bool{0: false, 1: false, 2: false, 3: true} {
		inlineFunctionsWith(t, inlineUnionSource, level, nil, func(l *lowerer) {
			_, ok := l.byValueUnion(unionProbeType(t, l, "Shape"))
			if ok != want {
				t.Errorf("level %d: byValueUnion(Shape) = %v, want %v", level, ok, want)
			}
			// a union with a member that is a union field is a pointer in
			// the cell: Wrapped is by value (its field is a plain pointer)
			if _, ok := l.byValueUnion(unionProbeType(t, l, "Wrapped")); ok != want {
				t.Errorf("level %d: byValueUnion(Wrapped) = %v, want %v", level, ok, want)
			}
		})
	}
}

// TestInlineUnionBlockSize: the block holds the largest member's cell, aligned
// as the most aligned member's, and every member's references are found.
func TestInlineUnionBlockSize(t *testing.T) {
	inlineFunctionsWith(t, inlineUnionSource, 3, nil, func(l *lowerer) {
		info, ok := l.byValueUnion(unionProbeType(t, l, "Shape"))
		if !ok || info.un == nil {
			t.Fatalf("Shape is not held by value")
		}
		un := info.un
		if len(un.members) != 4 {
			t.Fatalf("Shape has %d members, want 4", len(un.members))
		}
		for i, vl := range un.members {
			sz, _ := llvmSizeAlign(variantStructBody(vl))
			if un.sizes[i] != sz || un.size < sz {
				t.Errorf("member %s: size %d, block %d", vl.variantName, sz, un.size)
			}
		}
		if got := len(un.refs[2]); got != 1 { // Label(text: String)
			t.Errorf("Label holds %d references, want 1", got)
		}
		if got := len(un.refs[0]) + len(un.refs[1]) + len(un.refs[3]); got != 0 {
			t.Errorf("Circle, Rect and Empty hold %d references, want none", got)
		}
		if un.none < len(un.members) {
			t.Errorf("none tag %d collides with a member", un.none)
		}
	})
}

const inlineUnionResultSource = `type Small is 0..1000

type Shape is
    (Circle(radius: Small),
     Label(text: String),
     Empty)

function make(n: Small) return Shape require none ensure none is
    if n == 0
        return Empty
    end if
    if n < 4
        return Circle(radius = n)
    end if
    return Label(text = "lbl")
end make

function pass_on(n: Small) return Shape require none ensure none is
    shape: Shape = make(n)
    return shape
end pass_on

function size_of(n: Small) return Small require none ensure none is
    shape: Shape = pass_on(n)
    case shape is
        when Circle
            return shape.radius
        when Label
            return Small(count(shape.text))
        when Empty
            return Small(0)
    end case
end size_of

function main() require none ensure none is
    _ = size_of(Small(3))
end main
`

// TestInlineUnionResults (sub-step 7.6, stage 2): a function whose result is a
// union held by value has a result-slot variant, `<name>.sret`, that writes the
// value into the caller's block; a call that defines a by-value union local
// takes it, and neither the caller nor the variant acquires a cell. Below level
// 3 there is no variant, as it was.
func TestInlineUnionResults(t *testing.T) {
	for _, level := range []int{0, 2} {
		variant := map[string]string{}
		inlineFunctionsWith(t, inlineUnionResultSource, level, nil, func(l *lowerer) {
			for _, n := range []string{"make", "pass_on"} {
				variant[n] = sretIR(t, l, n)
			}
		})
		for n, ir := range variant {
			if ir != "" {
				t.Errorf("level %d: %s has a result-slot variant:\n%s", level, n, ir)
			}
		}
	}
	names := []string{"make", "pass_on", "size_of"}
	variant := map[string]string{}
	plain := inlineFunctionsWith(t, inlineUnionResultSource, 3, names, func(l *lowerer) {
		for _, n := range names {
			variant[n] = sretIR(t, l, n)
		}
	})
	for _, n := range []string{"make", "pass_on"} {
		if variant[n] == "" {
			t.Fatalf("level 3: %s has no result-slot variant", n)
		}
		if k := strings.Count(variant[n], "@brava_rt_acquire"); k != 0 {
			t.Errorf("level 3: %s.sret acquires %d cells, want none:\n%s", n, k, variant[n])
		}
		if !strings.Contains(variant[n], "llvm.memcpy") {
			t.Errorf("level 3: %s.sret copies nothing into the caller's block:\n%s", n, variant[n])
		}
	}
	if k := strings.Count(plain["size_of"], "@brava_rt_acquire"); k != 0 {
		t.Errorf("level 3: size_of acquires %d cells, want none:\n%s", k, plain["size_of"])
	}
	if !strings.Contains(plain["size_of"], "pass_on.sret") {
		t.Errorf("level 3: size_of does not call pass_on's result-slot variant:\n%s", plain["size_of"])
	}
	if !strings.Contains(variant["pass_on"], "make.sret") {
		t.Errorf("level 3: pass_on does not call make's result-slot variant:\n%s", variant["pass_on"])
	}
	// the plain symbol, which every function value and other unit reaches,
	// still returns a heap cell
	if k := strings.Count(plain["make"], "@brava_rt_acquire"); k == 0 {
		t.Errorf("level 3: the plain make acquires nothing:\n%s", plain["make"])
	}
}

const inlineUnionParamSource = `type Small is 0..1000

type Shape is
    (Circle(radius: Small),
     Label(text: String),
     Empty)

function weight(shape: Shape) return Small require none ensure none is
    case shape is
        when Circle
            return shape.radius
        when Label
            return Small(count(shape.text))
        when Empty
            return Small(0)
    end case
end weight

function keep(shape: Shape) return Shape require none ensure none is
    return shape
end keep

function user(n: Small) return Small require none ensure none is
    shape: Shape = Label(text = "lbl")
    return Small(weight(shape) + weight(keep(shape)) + n)
end user

function main() require none ensure none is
    _ = user(Small(3))
end main
`

// TestInlineUnionParams (sub-step 7.6, stage 3): a union parameter has a
// by-value-parameter variant, `<name>.vp`, that reads the caller's block in
// place; a call by name passes the block's address (no cell, no box); a function
// that returns what it was given copies it once at the entry. Below level 3 the
// union has no variant.
func TestInlineUnionParams(t *testing.T) {
	for _, level := range []int{0, 2} {
		got := inlineFunctionsWith(t, inlineUnionParamSource, level, []string{"user"}, func(l *lowerer) {
			for _, fn := range l.b.Mod.Funcs {
				if strings.Contains(fn.Name, ".vp") {
					t.Errorf("level %d: %s is emitted", level, fn.Name)
				}
			}
		})
		if !strings.Contains(got["user"], "@brava_rt_acquire") {
			t.Errorf("level %d: user acquires nothing, the test proves nothing:\n%s", level, got["user"])
		}
	}
	acq := func(ir string) int { return strings.Count(ir, "@brava_rt_acquire") }
	names := []string{"weight.vp", "keep.vp", "user"}
	got := inlineFunctions(t, inlineUnionParamSource, 3, names...)
	if n := acq(got["weight.vp"]); n != 0 {
		t.Errorf("level 3: weight.vp acquires %d cells, want none:\n%s", n, got["weight.vp"])
	}
	if !strings.Contains(got["user"], "weight.vp") {
		t.Errorf("level 3: user does not call weight's variant:\n%s", got["user"])
	}
	if !strings.Contains(got["user"], "keep(") && !strings.Contains(got["user"], "@brava_keep") {
		t.Errorf("level 3: user does not call keep:\n%s", got["user"])
	}
	// keep hands its parameter on: one copy of the caller's bytes at the entry
	if n := acq(got["keep.vp"]); n == 0 {
		t.Errorf("level 3: keep.vp takes no copy of the value it returns:\n%s", got["keep.vp"])
	}
	if !strings.Contains(got["keep.vp"], "iu_box") {
		t.Errorf("level 3: keep.vp's copy is not a tag-switched box:\n%s", got["keep.vp"])
	}
}

const inlineResultSource = `type Small is 0..1000

function parse(n: Small) return Result(Small, String) require none ensure none is
    if n == 0
        return Err(error = "zero")
    end if
    return Ok(value = Small(n * 2))
end parse

function pass_on(n: Small) return Result(Small, String) require none ensure none is
    held: Result(Small, String) = parse(n)
    return held
end pass_on

function size_of(n: Small) return Small require none ensure none is
    held: Result(Small, String) = pass_on(n)
    case held is
        when Ok
            return held.value
        when Err
            return Small(count(held.error))
    end case
end size_of

function main() require none ensure none is
    _ = size_of(Small(3))
end main
`

// TestInlineResultByValue (sub-step 7.6, stage 4): an instance of the built-in
// Result is a two-member union, held by value at level 3 as a data union is: its
// functions have a result-slot variant, a call that defines a Result local takes
// it, and neither the callers nor the variants acquire a cell. Below level 3
// there is no variant, as it was.
func TestInlineResultByValue(t *testing.T) {
	for _, level := range []int{0, 2} {
		variant := ""
		inlineFunctionsWith(t, inlineResultSource, level, nil, func(l *lowerer) { variant = sretIR(t, l, "parse") })
		if variant != "" {
			t.Errorf("level %d: parse has a result-slot variant:\n%s", level, variant)
		}
	}
	names := []string{"parse", "pass_on", "size_of"}
	variant := map[string]string{}
	plain := inlineFunctionsWith(t, inlineResultSource, 3, names, func(l *lowerer) {
		for _, n := range names {
			variant[n] = sretIR(t, l, n)
		}
	})
	for _, n := range []string{"parse", "pass_on"} {
		if variant[n] == "" {
			t.Fatalf("level 3: %s has no result-slot variant", n)
		}
		if k := strings.Count(variant[n], "@brava_rt_acquire"); k != 0 {
			t.Errorf("level 3: %s.sret acquires %d cells, want none:\n%s", n, k, variant[n])
		}
	}
	if k := strings.Count(plain["size_of"], "@brava_rt_acquire"); k != 0 {
		t.Errorf("level 3: size_of acquires %d cells, want none:\n%s", k, plain["size_of"])
	}
	if !strings.Contains(plain["size_of"], "pass_on.sret") || !strings.Contains(variant["pass_on"], "parse.sret") {
		t.Errorf("level 3: the callers do not call the result-slot variants:\n%s\n%s", plain["size_of"], variant["pass_on"])
	}
	if k := strings.Count(plain["parse"], "@brava_rt_acquire"); k == 0 {
		t.Errorf("level 3: the plain parse acquires nothing:\n%s", plain["parse"])
	}
}

const inlineMemberUnionSource = `type Level is 0..1000
type Score is 0..500

type Number is Level | Score

function level_of(n: Level) return Level require none ensure none is
    item: Number = n
    case item is
        when Level
            return item
        when Score
            return Level(0)
    end case
end level_of

function score_of(n: Score) return Score require none ensure none is
    item: Number = n
    case item is
        when Level
            return Score(0)
        when Score
            return item
    end case
end score_of

function main() require none ensure none is
    _ = level_of(Level(3))
    _ = score_of(Score(3))
end main
`

// TestInlineMemberUnionByValue (sub-step 7.6, stage 4): a union of existing
// types (`Level | Score`) is held by value at level 3 as a data union is: the
// member is written into the frame block with its tag and read from the
// block's payload word, so a function that builds one and reads it takes no
// cell from the Store; below 3 the variant box is acquired as it was.
func TestInlineMemberUnionByValue(t *testing.T) {
	names := []string{"level_of", "score_of"}
	off := inlineFunctions(t, inlineMemberUnionSource, 2, names...)
	on := inlineFunctions(t, inlineMemberUnionSource, 3, names...)
	for _, n := range names {
		if strings.Count(off[n], "@brava_rt_acquire") == 0 {
			t.Errorf("level 2: %s acquires nothing, the test proves nothing:\n%s", n, off[n])
		}
		if k := strings.Count(on[n], "@brava_rt_acquire"); k != 0 {
			t.Errorf("level 3: %s acquires %d cells, want none:\n%s", n, k, on[n])
		}
	}
}

const inlineOptionalSource = `use Memory

type Small is 0..1000

type Point is group
    first: Small
    second: Small
end Point

type Named is group
    name: String
    size: Small
end Named

function local_opt(flag: Boolean) return Small require none ensure none is
    mutable maybe: @Point = NONE
    if flag
        maybe = Point(first = Small(3), second = Small(4))
    end if
    if maybe?
        return maybe.second
    end if
    return Small(0)
end local_opt

function named_opt(flag: Boolean) return Small require none ensure none is
    mutable maybe: @Named = NONE
    if flag
        maybe = Named(name = "ab", size = Small(4))
    end if
    if maybe?
        return maybe.size
    end if
    return Small(0)
end named_opt

function kept(flag: Boolean) return @Point require none ensure none is
    mutable maybe: @Point = NONE
    if flag
        maybe = Point(first = Small(3), second = Small(4))
    end if
    return maybe
end kept

function main() require none ensure none is
    _ = local_opt(TRUE)
    _ = named_opt(TRUE)
    _ = kept(TRUE)
end main
`

// TestInlineOptionalByValue (sub-step 7.6, stage 4): a local `@T` of a type held
// by value is the block of T and a slot that is its address or null; one that
// is built, tested and read in a function takes no cell, one that is returned
// takes a cell only when it holds a value (the box is conditional); below level
// 3 the cell is acquired as it was.
func TestInlineOptionalByValue(t *testing.T) {
	names := []string{"local_opt", "named_opt", "kept"}
	off := inlineFunctions(t, inlineOptionalSource, 2, names...)
	on := inlineFunctions(t, inlineOptionalSource, 3, names...)
	for _, n := range names {
		if strings.Count(off[n], "@brava_rt_acquire") == 0 {
			t.Errorf("level 2: %s acquires nothing, the test proves nothing:\n%s", n, off[n])
		}
	}
	for _, n := range []string{"local_opt", "named_opt"} {
		if k := strings.Count(on[n], "@brava_rt_acquire"); k != 0 {
			t.Errorf("level 3: %s acquires %d cells, want none:\n%s", n, k, on[n])
		}
	}
	if !strings.Contains(on["kept"], "io_box") {
		t.Errorf("level 3: kept does not box its optional conditionally:\n%s", on["kept"])
	}
}

const inlineOptionalCallsSource = `use Memory

type Small is 0..1000

type Point is group
    first: Small
    second: Small
end Point

function find_point(flag: Boolean) return @Point require none ensure none is
    if flag
        return Point(first = Small(3), second = Small(4))
    end if
    return NONE
end find_point

function sum_point(item: @Point) return Small require none ensure none is
    if item?
        return Small(item.first + item.second)
    end if
    return Small(0)
end sum_point

function keep_point(item: @Point) return @Point require none ensure none is
    return item
end keep_point

function use_calls(flag: Boolean) return Small require none ensure none is
    found: @Point = find_point(flag)
    return sum_point(found)
end use_calls

function main() require none ensure none is
    _ = use_calls(TRUE)
    _ = keep_point(find_point(TRUE))
end main
`

// TestInlineOptionalCallsByValue (sub-step 7.6, stage 4): a function whose
// result is an `@T` of a type held by value has a result-slot variant that
// returns the block or null, and a function that takes one a by-value-parameter
// variant that is passed the block or null: a caller that finds a point and
// sums it takes no cell; below level 3 it does.
func TestInlineOptionalCallsByValue(t *testing.T) {
	names := []string{"use_calls", "find_point", "keep_point"}
	off := inlineFunctions(t, inlineOptionalCallsSource, 2, names...)
	on := inlineFunctions(t, inlineOptionalCallsSource, 3, names...)
	if strings.Contains(off["use_calls"], ".sret") || strings.Contains(off["use_calls"], ".vp") {
		t.Errorf("level 2: use_calls calls a variant, the test proves nothing:\n%s", off["use_calls"])
	}
	if !strings.Contains(on["use_calls"], "find_point.sret") || !strings.Contains(on["use_calls"], "sum_point.vp") {
		t.Errorf("level 3: use_calls does not call the result-slot and by-value-parameter variants:\n%s", on["use_calls"])
	}
	if k := strings.Count(on["use_calls"], "@brava_rt_acquire"); k != 0 {
		t.Errorf("level 3: use_calls acquires %d cells, want none:\n%s", k, on["use_calls"])
	}
}
