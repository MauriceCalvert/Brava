package main

import (
	"testing"
)

// A Query step in method form with an element-bound expression (`xs.where(it > 1)`) is translated:
// the argument is a function of the element (dsl.go).
func TestEmitCoreTranslatesElementBoundQueryStep(t *testing.T) {
	err := emitCoreSource(t, `use Collections
use Query

type Small is 0..100

function main() require none ensure none is
    xs: List(Small) = List(1, 2, 3)
    ys: List(Small) = xs.where(it > 1)
    assert count(ys) == 2
end main
`)
	if err != nil {
		t.Fatalf("want a translation, got %v", err)
	}
}

// A query chain that names its element with `from(e)` is translated: the binder names the
// element in the arguments that follow (dsl.go).
func TestEmitCoreTranslatesQueryFromBinder(t *testing.T) {
	err := emitCoreSource(t, `use Collections
use Query
use Io

type Small is 0..100

function main() require none ensure none is
    xs: List(Small) = List(1, 2, 3)
    total: Small = 0
    for value in xs.from(e).where(e > 1)
        total = total + value
    end for
    Io.print_line(f"{total}")
end main
`)
	if err != nil {
		t.Fatalf("want a translation, got %v", err)
	}
}
