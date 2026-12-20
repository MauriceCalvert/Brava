package core

import (
	"strings"
	"testing"
)

// TestProveQuantifierAtom (finding #1361, R-09-QUANT-4): a quantifier with a
// total body is the call atom of a pure Boolean function of its collection and
// free variables, so a contract naming the quantifier is discharged by a body
// that returns or tests the same quantifier, and by nothing else.
func TestProveQuantifierAtom(t *testing.T) {
	pre := "use Query\n\ntype Val is 0..100\n\n"
	cases := []struct {
		name, src, want string
	}{
		{"return same", pre + `function all_small(xs: List(Val)) return Boolean
    require none
    ensure all_small'result implies (all x in xs: x < Val(50))
is
    return all x in xs: x < Val(50)
end all_small

function main() require none ensure none is
    res: Boolean = all_small(List(Val(1)))
end main
`, ""},
		{"some, free variable", pre + `function has_big(xs: List(Val), limit: Val) return Boolean
    require none
    ensure has_big'result implies (some x in xs: x > limit)
is
    return some x in xs: x > limit
end has_big

function main() require none ensure none is
    res: Boolean = has_big(List(Val(1)), Val(3))
end main
`, ""},
		{"different body", pre + `function all_small(xs: List(Val)) return Boolean
    require none
    ensure all_small'result implies (all x in xs: x < Val(50))
is
    return all x in xs: x < Val(60)
end all_small

function main() require none ensure none is
    res: Boolean = all_small(List(Val(1)))
end main
`, "unproven"},
		{"all is not some", pre + `function all_small(xs: List(Val)) return Boolean
    require none
    ensure all_small'result implies (all x in xs: x < Val(50))
is
    return some x in xs: x < Val(50)
end all_small

function main() require none ensure none is
    res: Boolean = all_small(List(Val(1)))
end main
`, "unproven"},
		{"different collection", pre + `function all_small(xs: List(Val), ys: List(Val)) return Boolean
    require none
    ensure all_small'result implies (all x in xs: x < Val(50))
is
    return all x in ys: x < Val(50)
end all_small

function main() require none ensure none is
    res: Boolean = all_small(List(Val(1)), List(Val(2)))
end main
`, "unproven"},
		{"ensure kept from require", pre + `function keep(xs: List(Val)) return Count
    require all x in xs: x < Val(50)
    ensure all x in xs: x < Val(50)
is
    return count(xs)
end keep

function main() require none ensure none is
    items: List(Val) = List(Val(1), Val(2))
    if all x in items: x < Val(50)
        total: Count = keep(items)
    end if
end main
`, ""},
		{"ensure not kept without require", pre + `function keep(xs: List(Val)) return Count
    require none
    ensure all x in xs: x < Val(50)
is
    return count(xs)
end keep

function main() require none ensure none is
    items: List(Val) = List(Val(1), Val(2))
    total: Count = keep(items)
end main
`, "unproven"},
		{"require not discharged", pre + `function needs(xs: List(Val)) return Count
    require all x in xs: x < Val(50)
    ensure none
is
    return count(xs)
end needs

function main() require none ensure none is
    items: List(Val) = List(Val(1), Val(2))
    total: Count = needs(items)
end main
`, "unproven"},
		{"require passed on", pre + `function needs(xs: List(Val)) return Count
    require all x in xs: x < Val(50)
    ensure none
is
    return count(xs)
end needs

function wrap(xs: List(Val)) return Count
    require all x in xs: x < Val(50)
    ensure none
is
    return needs(xs)
end wrap

function main() require none ensure none is
    items: List(Val) = List(Val(1), Val(2))
    if all x in items: x < Val(50)
        total: Count = wrap(items)
    end if
end main
`, ""},
		{"body that can raise stays opaque", pre + `function risky(xs: List(Val)) return Boolean
    require none
    ensure risky'result implies (all x in xs: x + Val(1) < Val(50))
is
    return all x in xs: x + Val(1) < Val(50)
end risky

function main() require none ensure none is
    res: Boolean = risky(List(Val(1)))
end main
`, "unproven"},
	}
	for _, c := range cases {
		got := strings.Join(proveSrc(t, c.src), " | ")
		if (c.want == "") != (got == "") {
			t.Errorf("%s: got %q, want %q", c.name, got, c.want)
		}
	}
}
