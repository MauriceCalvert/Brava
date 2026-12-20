package core

import (
	"encoding/json"
	"strings"
	"testing"

	"bravac/diag"
)

// A class whose field is of its own type has the `named` core type of a recursive group, and a
// recursive union too; both check and run in the Lean core.
func TestTranslateRecursiveClassAndUnion(t *testing.T) {
	out, ds := translateSrc(t, `use Memory
type Small is 0..1_000
class Node is
public
    constructor Node(a: Small) require none is
        item = a
        link = NONE
    end Node
private
    item: Small
    link: @Node
end Node

type Tree is (
    Leaf(value: Small),
    Branch(kids: List(Tree)))

function main() is
    value_n: Node = Node(3)
    leaf: Tree = Leaf(5)
    kids: List(Tree) = List(leaf, leaf)
    top: Tree = Branch(kids)
    nested: Tree = Branch(List(leaf, Leaf(2), Branch(List(leaf))))
    case nested is
        when Leaf
            assert FALSE
        when Branch
            assert count(nested.kids) == 3
    end case
    case top is
        when Leaf
            assert FALSE
        when Branch
            assert count(top.kids) == 2
    end case
end main
`)
	if diag.HasErrors(ds) {
		t.Fatal(diag.Report(ds, nil))
	}
	runLean(t, out, "check: accepted")
	runLean(t, out, "returned")
}

// A `when` naming several variants of a union is one arm of the core `case` per variant.
func TestTranslateUnionArmOfSeveralVariants(t *testing.T) {
	out, ds := translateSrc(t, `type Small is 0..100
type Shape is (
    Dot,
    Line(length: Small),
    Box(width: Small, height: Small))

function weight(shape: Shape) return Small require none ensure none is
    case shape is
        when Dot | Line
            return 1
        when Box
            return shape.width
    end case
end weight

function main() is
    total: Small = weight(Dot) + weight(Line(5)) + weight(Box(7, 2))
    assert total == 9
end main
`)
	if diag.HasErrors(ds) {
		t.Fatal(diag.Report(ds, nil))
	}
	runLean(t, out, "check: accepted")
	runLean(t, out, "returned")
}

// A Map literal whose values are List and Set literals takes its types from the declared type,
// and the generated empty collections of `List(Nest)` and `List(Set(Small))` are two functions.
func TestTranslateNestedCollectionLiterals(t *testing.T) {
	out, ds := translateSrc(t, `type Small is 0..100
group Outer is Equatable
    by_name: Map(String, List(Set(Small)))
    sets: List(Set(Small))
end Outer
group Wrap is Equatable
    outers: List(Outer)
end Wrap
function main() is
    one: Outer = Outer(by_name = Map("k" = List(Set(1, 2))), sets = List(Set(3)))
    wrap: Wrap = Wrap(outers = List(one, one))
    index: Map(Small, Set(Small)) = Map(1 = Set(1, 2), 2 = Set(3))
    assert count(wrap.outers) == 2 and count(index) == 2
end main
`)
	if diag.HasErrors(ds) {
		t.Fatal(diag.Report(ds, nil))
	}
	runLean(t, out, "check: accepted")
	runLean(t, out, "returned")
}

// A call that lends a `mutable` argument and answers a value, at the head of a declaration, a
// binding and a `return`, runs through the value-returning copy of its callee (loan.go): the
// lent variable takes the callee's final value, the value is the result; the program checks and
// runs in the Lean core.
func TestTranslateLoanCallValue(t *testing.T) {
	out, ds := translateSrc(t, `type Small is 0..100

function bump(mutable n: Small) return Small require n < 100 ensure none is
    n = n + 1
    return n
end bump

function twice(mutable n: Small) return Small require n < 90 ensure none is
    first: Small = bump(mutable n)
    second: Small = bump(mutable n)
    return second + first
end twice

function main() is
    mutable counter: Small = 1
    got: Small = bump(mutable counter)
    assert got == 2 and counter == 2
    mutable other: Small = 0
    other = bump(mutable counter)
    assert other == 3 and counter == 3
    total: Small = twice(mutable counter)
    assert total == 9 and counter == 5
end main
`)
	if diag.HasErrors(ds) {
		t.Fatal(diag.Report(ds, nil))
	}
	if !strings.Contains(out, `bump'loan`) {
		t.Errorf("want the value-returning copy bump'loan in\n%s", out)
	}
	runLean(t, out, "check: accepted")
	runLean(t, out, "returned")
}

func TestTranslateLoanCallValueKeepsEntryRequirement(t *testing.T) {
	out, ds := translateSrc(t, `type Small is 0..100
type Piece is 0..3

function replace(mutable n: Small, parts: List(Small)) return Piece
    require count(parts) <= 3
    ensure none
is
    size: Piece = Piece(count(parts))
    n = Small(size)
    return size
end replace

function main() is
    mutable counter: Small = 42
    parts: List(Small) = List(9, 8, 7)
    size: Piece = replace(mutable counter, parts)
    assert size == 3 and counter == 3
end main
`)
	if diag.HasErrors(ds) {
		t.Fatal(diag.Report(ds, nil))
	}
	var prog struct {
		Fns []struct {
			Name    string
			Require []json.RawMessage
		}
	}
	if err := json.Unmarshal([]byte(out), &prog); err != nil {
		t.Fatal(err)
	}
	for _, f := range prog.Fns {
		if f.Name == "replace'loan" {
			if len(f.Require) != 1 || !strings.Contains(string(f.Require[0]), `"parts"`) {
				t.Fatalf("want the count requirement on the loan entry, got %s", f.Require)
			}
			runLean(t, out, "returned")
			return
		}
	}
	t.Fatal("expected replace'loan in the translated program")
}
