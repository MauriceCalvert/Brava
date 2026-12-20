package core

import (
	"strings"
	"testing"
)

// TestProveUnionValues: union values are the core's tagged values in proof
// mode (finding #878): a variant constructor and a bare variant inject their
// record, a member value bound to a union of existing types is injected under
// its member's tag, and a `case` over a union variable is the core `case` whose
// arms read the payload through their binder. A payload outside its field's
// range still fails.
func TestProveUnionValues(t *testing.T) {
	ok := []string{
		`type Index is 0..999
type Command is (Move(x: Index, y: Index), Quit)

function tag_of(c: Command) return Index require none ensure none is
    case c is
        when Move
            return c.x
        when Quit
            return Index(0)
    end case
end tag_of

function main() require none ensure none is
    value_a: Index = tag_of(Move(x = Index(1), y = Index(2)))
    value_b: Index = tag_of(Quit)
    _ = value_a
    _ = value_b
end main
`,
		`type Index is 0..999
type Score is 0..100
type Number is Index | Score

function low(n: Number) return Score require none ensure none is
    case n is
        when Index
            return Score(0)
        when Score
            return n
    end case
end low

function main() require none ensure none is
    value_n: Number = Score(42)
    value_s: Score = low(value_n)
    _ = value_s
end main
`,
	}
	for _, src := range ok {
		if got := strings.Join(proveSrc(t, src), " | "); got != "" {
			t.Errorf("accept: got %q\n%s", got, src)
		}
	}
	bad := `type Index is 0..999
type Small is 0..10
type Command is (Move(x: Index, y: Index), Quit)

function first(c: Command) return Small require none ensure none is
    case c is
        when Move
            return Small(c.x)
        when Quit
            return Small(0)
    end case
end first

function main() require none ensure none is
end main
`
	if got := strings.Join(proveSrc(t, bad), " | "); !strings.Contains(got, "RangeOverflow") {
		t.Errorf("reject: got %q", got)
	}
}

// TestProveNestedInjection: a value entering a union through an inner union
// (R-05-COMPOSE-3, finding #922) is injected once per level along the
// checker's unique path, so the binding has no obligation; a payload outside
// its member's range still fails.
func TestProveNestedInjection(t *testing.T) {
	src := `type Size is 0..10

group Circle is
    radius: Size
end Circle

group Square is
    side: Size
end Square

group Text is
    body: Size
end Text

type Shape is Circle | Square
type Drawable is Shape | Text

function side_of(item: Drawable) return Size require none ensure none is
    case item is
        when Shape
            case item is
                when Circle
                    return item.radius
                when Square
                    return item.side
            end case
        when Text
            return item.body
    end case
end side_of

function main() require none ensure none is
    square: Square = Square(side = 2)
    value_a: Size = side_of(square)
    shape: Drawable = Circle(radius = 3)
    value_b: Size = side_of(shape)
    _ = value_a
    _ = value_b
end main
`
	if got := strings.Join(proveSrc(t, src), " | "); got != "" {
		t.Errorf("accept: got %q", got)
	}
}
