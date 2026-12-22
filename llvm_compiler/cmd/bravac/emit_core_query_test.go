package main

import (
	"path/filepath"
	"strings"
	"testing"
)

// emitCoreSource runs `--emit-core` on the program src against the shipped standard source.
func emitCoreSource(t *testing.T, src string) error {
	t.Helper()
	dir := t.TempDir()
	std, err := filepath.Abs(filepath.Join("..", "..", "..", "standard_source"))
	if err != nil {
		t.Fatal(err)
	}
	file := filepath.Join(dir, "q.brava")
	writeFile(t, file, src)
	return run([]string{"--emit-core", "--stdlib", std, "--out", dir, file})
}

// A Query function over a value of a user class that implements Iterable reads the list of what
// the class's iterator generator yields: translated.
func TestEmitCoreTranslatesQueryOverIterableClass(t *testing.T) {
	err := emitCoreSource(t, `use Collections
use Query
use Memory

class Bag is Iterable
public
    constructor Bag(n: Count) require none is
        top = n
    end Bag
    function iterator(b: Bag) yield Boolean require none ensure none is
        yield TRUE
        yield FALSE
    end iterator
private
    top: Count
end Bag

function main() require none ensure none is
    items: Bag = Bag(Count(1))
    assert count(items) == 2
end main
`)
	if err != nil {
		t.Fatalf("want a translation, got %v", err)
	}
}

// A Query function over a Set reads its elements as the List of them in ascending order, and
// List.sort, is_empty and index_of are generated functions: all translate.
func TestEmitCoreTranslatesQueryOverSetAndListOps(t *testing.T) {
	err := emitCoreSource(t, `use Collections
use Query
use Memory

type Small is 0..100

function main() require none ensure none is
    ss: Set(Small) = Set(Small(3), Small(1), Small(2))
    assert min(ss) == 1
    assert max(ss) == 3
    mutable zs: List(Small) = List(Small(3), Small(1), Small(2), Small(1))
    zs = sort(zs)
    assert zs[1] == 1
    assert zs[4] == 3
    assert not is_empty(zs)
end main
`)
	if err != nil {
		t.Fatalf("want a translation, got %v", err)
	}
}

// succ, pred, ordinal, val and try_val of an enumeration and of an integer range are translated.
func TestEmitCoreTranslatesDiscreteSteps(t *testing.T) {
	err := emitCoreSource(t, `use Memory
use Discrete
use Io

type Suit is (Clubs, Diamonds, Hearts, Spades)
type Level is 10..19
type Tally is 0..255

function main() require none ensure none is
    nxt: Suit = Discrete.succ(Clubs)
    low: Level = Discrete.pred(Level(12))
    val3: Suit = Discrete.val(Suit, 3)
    miss: @Level = Discrete.try_val(Level, 9)
    fourth: Level = Discrete.val(Level, 4)
    Io.print_line(f"{image(nxt)} {Tally(ordinal(low))} {image(val3)} {Tally(ordinal(fourth))}")
    if not miss?
        Io.print_line("ok")
    end if
end main
`)
	if err != nil {
		t.Fatalf("want a translation, got %v", err)
	}
}

// The Query functions over a built-in collection, with an argument that reads the element
// (`it`, a bare field) and no other variable, are translated: the argument is the closure of a
// generated function over the element.
func TestEmitCoreTranslatesQueryElementArguments(t *testing.T) {
	err := emitCoreSource(t, `use Collections
use Query
use Io

type Small is 0..255

function is_pick(x: Small) return Boolean require none ensure none is
    return x == 7
end is_pick

function main() require none ensure none is
    items: List(Small) = List(1, 7, 3)
    picked: List(Small) = items.where(is_pick(it))
    big: List(Small) = items.where(it > 2)
    Io.print_line(f"{count(picked)} {count(big)} {items.any(is_pick(it))} {items.all(it > 0)} {items.min()} {items.max()}")
end main
`)
	if err != nil {
		t.Fatalf("want a translation, got %v", err)
	}
}

// A Query argument that reads variables of its own function is translated by specialising the
// callee instance: the variables are leading parameters of it (dsl.go).
func TestEmitCoreTranslatesQueryArgumentReadingAVariable(t *testing.T) {
	err := emitCoreSource(t, `use Collections
use Query
use Io

type Small is 0..255

function main() require none ensure none is
    items: List(Small) = List(1, 7, 3)
    floor: Small = 2
    big: List(Small) = items.where(it > floor)
    Io.print_line(f"{count(big)} {items.any(it > floor)}")
    for v in items.where(it > floor)
        Io.print_line(f"{v}")
    end for
end main
`)
	if err != nil {
		t.Fatalf("want a translation, got %v", err)
	}
}

// Two Query arguments of one call that both read variables are rejected: the instance is
// specialised to one argument.
func TestEmitCoreRejectsTwoQueryArgumentsReadingVariables(t *testing.T) {
	err := emitCoreSource(t, `use Collections
use Query
use Io

type Small is 0..255

function main() require none ensure none is
    items: List(Small) = List(1, 7, 3)
    shift: Small = 2
    scale: Small = 3
    index: Map(Small, Small) = items.to_collection(it + shift, it * scale)
    Io.print_line(f"{count(index)}")
end main
`)
	if err == nil || !strings.Contains(err.Error(), "several Query arguments that read variables") {
		t.Fatalf("want the rejection of two Query arguments reading variables, got %v", err)
	}
}

// An f-string of a class value is rejected: a class has no default text; the checker
// requires the class to declare Formattable (R-03-FSTR-2).
func TestEmitCoreRejectsClassFString(t *testing.T) {
	err := emitCoreSource(t, `use Io

type Dim is 0..1000

class Box is
public
    constructor Box(w: Dim)
        require none
    is
        width = w
    end Box
private
    width: Dim
end Box

function main() require none ensure none is
    crate: Box = Box(3)
    Io.print_line(f"{crate}")
end main
`)
	if err == nil || !strings.Contains(err.Error(), "does not declare Formattable") {
		t.Fatalf("want the class f-string rejection, got %v", err)
	}
}

// An f-string of a class that declares `to_string` inserts that function's text.
func TestEmitCoreTranslatesClassFStringWithToString(t *testing.T) {
	err := emitCoreSource(t, `use Io

type Dim is 0..1000

class Box is Formattable
public
    constructor Box(w: Dim)
        require none
    is
        width = w
    end Box

    function to_string(crate: Box) return String require none ensure none is
        return "box"
    end to_string
private
    width: Dim
end Box

function main() require none ensure none is
    crate: Box = Box(3)
    Io.print_line(f"{crate}")
end main
`)
	if err != nil {
		t.Fatalf("want a translation, got %v", err)
	}
}

// The package-qualified calls of Core collection functions and the variable of `for n in T'range`
// are typed and translated (the checker leaves the former untyped).
func TestEmitCoreTranslatesQualifiedCollectionCallsAndRangeLoopVariable(t *testing.T) {
	err := emitCoreSource(t, `use Collections
use Io

NUM = 5
type NumT is 1 .. NUM

function main() require none ensure none is
    xs: Collections.List(NumT) = List(1, 2, 3)
    ys: List(NumT) = Collections.append(xs, 4)
    Io.print_line(f"{Collections.count(ys)} {Collections.contains(ys, 4)} {contains(ys, 1)}")
    for position in NumT'range
        Io.print_line(f"n={position}")
    end for
end main
`)
	if err != nil {
		t.Fatalf("want a translation, got %v", err)
	}
}

// `List(T).fill(n, v)` and `Map(K, V).fill(v)` of an enumeration or an integer range are
// translated, the collection type being the binding's declared type.
func TestEmitCoreTranslatesFill(t *testing.T) {
	err := emitCoreSource(t, `use Collections
use Io

type Day is Comparable (Mon, Tue, Wed)
type Small is 0..5

function main() require none ensure none is
    zeroes: List(Small) = List(Small).fill(4, 0)
    schedule: Map(Day, String) = Map(Day, String).fill("unset")
    digits: Map(Small, Small) = Map(Small, Small).fill(3)
    Io.print_line(f"{count(zeroes)} {schedule[Tue]} {digits[5]}")
end main
`)
	if err != nil {
		t.Fatalf("want a translation, got %v", err)
	}
}

func TestEmitCoreTranslatesHtmlformat(t *testing.T) {
	root, err := filepath.Abs("../../..")
	if err != nil {
		t.Fatal(err)
	}
	example := filepath.Join(root, "examples", "htmlformat")
	args := []string{
		"--emit-core", "--stdlib", filepath.Join(root, "standard_source"),
		"--stdlib-path", example, "--out", t.TempDir(), filepath.Join(example, "htmlformat.brava"),
	}
	if err := run(args); err != nil {
		t.Fatalf("want htmlformat to emit Core: %v", err)
	}
}
