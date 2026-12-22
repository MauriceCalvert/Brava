package lower

import (
	"strings"
	"testing"
)

// Finding #1090: a Set, a Map and a group of literal data are static
// constants: emitted as immortal globals, read without building anything.
func TestStaticSetMapGroupConstants(t *testing.T) {
	out := compileSource(t, `use Io
type Small is 0..255
group Dim is
    width: Small
    label: String
    tags: List(Small)
    scale: Small = 2
end Dim
PRIMES: Set(Small) = Set(7, 3, 5)
AGES: Map(String, Small) = Map("bob" = 40, "al" = 30)
UNIT: Dim = Dim(width = 1, label = "unit", tags = List(7))
function main() require none ensure none is
    age: Small = AGES["al"]
    Io.print_line(f"{count(PRIMES)} {age} {UNIT.width}")
end main
`)
	// the cell: the pointers first, then scale (i16, default 2) and width (i8, 1)
	for _, want := range []string{"[3 x i64] [i64 3, i64 5, i64 7]", "%Dim { ptr getelementptr", "i16 2, i8 1 }"} {
		if !strings.Contains(out, want) {
			t.Errorf("missing static data %q in:\n%s", want, out)
		}
	}
	main := out[strings.Index(out, "@brava_main"):]
	for _, bad := range []string{"@brava_rt_coll_put", "@brava_rt_acquire", "@brava_rt_set_add_inplace"} {
		if strings.Contains(main, bad) {
			t.Errorf("main builds a constant (%s):\n%s", bad, main)
		}
	}
}
