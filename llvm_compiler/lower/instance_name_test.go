package lower

import (
	"testing"

	"bravac/check"
)

// Finding #3261: the name a generic instance gives a type argument is the
// type's own, whichever variable, parameter or field happens to be declared
// with the type's TypeInfo. `gathered` and the parameter of `total` hold the
// one type List(Index); it is named List_Index, and not gathered_Index.
const instanceNameSource = `use Collections

type Index is 0..999

function build(start: Index) return List(Index) require none ensure none is
    mutable gathered: List(Index) = List()
    gathered = append(gathered, start)
    done: List(Index) = gathered
    return done
end build

function total(items: List(Index)) return Index require none ensure none is
    return Index(count(items))
end total

function main() require none ensure none is
    _ = total(build(Index(1)))
end main
`

func TestInstanceTypeNameIgnoresBindings(t *testing.T) {
	names := map[string]string{}
	inlineFunctionsWith(t, instanceNameSource, 0, nil, func(l *lowerer) {
		for _, sym := range l.cr.Symbols {
			if sym == nil || sym.Type == nil {
				continue
			}
			switch {
			case sym.Kind == check.SymVariable && sym.Name == "gathered":
				names["the variable gathered"] = l.instanceTypeName(sym.Type)
			case sym.Kind == check.SymFunction && sym.Name == "total" && len(sym.Type.Params) == 1:
				names["the parameter of total"] = l.instanceTypeName(sym.Type.Params[0])
			}
		}
	})
	if len(names) != 2 {
		t.Fatalf("found %v, want the variable and the parameter", names)
	}
	for what, name := range names {
		if name != "List_Index" {
			t.Errorf("%s: the type is named %q, want List_Index", what, name)
		}
	}
}
