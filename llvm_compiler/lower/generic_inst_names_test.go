package lower

import (
	"regexp"
	"strings"
	"testing"
)

// TestGenericInstanceNamesClassArguments: a generic function instantiated
// over instances of generic classes has one instance per argument. The
// instances' TypeInfos have no Symbol, so they were all named "class";
// keep(Bag(Small)) and keep(Pile(Small)) were one function, whose release
// of its argument walked a Pile as a Bag (finding #2263).
func TestGenericInstanceNamesClassArguments(t *testing.T) {
	src := `
type Small is 0..1000
type Word is 0..100000

class Bag(T) is
public
    constructor Bag(value: T) require none is
        item = value
    end Bag
private
    item: T
end Bag

class Pile(T) is
public
    constructor Pile(value: T) require none is
        inner = Bag(value)
    end Pile
private
    inner: Bag(T)
end Pile

function keep(x: T) return T require none ensure none is
    return x
end keep

function main() require none ensure none is
    small_bag: Bag(Small) = Bag(Small(1))
    word_bag: Bag(Word) = Bag(Word(2))
    pile: Pile(Small) = Pile(Small(3))
    kept_small: Bag(Small) = keep(small_bag)
    kept_word: Bag(Word) = keep(word_bag)
    kept_pile: Pile(Small) = keep(pile)
end main
`
	ir := compileSource(t, src)
	for _, want := range []string{"keep__T_Bag_Small(", "keep__T_Bag_Word(", "keep__T_Pile_Small("} {
		if !regexp.MustCompile(`(?m)^define [^\n]*ptr @brava_` + regexp.QuoteMeta(want)).MatchString(ir) {
			t.Errorf("IR has no instance %s", want)
		}
	}
	if strings.Contains(ir, "keep__T_class") {
		t.Errorf("a generic class instance argument is named by its kind word:\n%s", ir)
	}
}
