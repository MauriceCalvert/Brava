package lower

import (
	"strings"
	"testing"
)

// takeKeptSrc updates a class through a `mutable` parameter, changing one
// field (count) and leaving the other (items, a List) out of the template:
// rule T's take and rebuild (take.go) keep items in the cell.
const takeKeptSrc = `
type Num is 0..1000

class Cell is
public
    constructor Cell(items_value: List(Num)) require none is
        count = 0
        items = items_value
    end Cell
    constructor Cell(from old: Cell, count_value: Num) require none is
        count = count_value
    end Cell
    function bump(mutable c: Cell) require none ensure none is
        c = Cell(from c, Num(c.count + 1))
    end bump
    function value(c: Cell) return Num require none ensure none is
        return c.count
    end value
private
    count: Num
    items: List(Num)
end Cell

function main() require none ensure none is
    mutable cc: Cell = Cell(List(1, 2, 3))
    bump(mutable cc)
end main
`

// TestTakeLeavesUnchangedFieldInCell: on the sole holder's path an update
// leaves the field it does not change where it is: the take neither loads
// nor clears items, and the rebuild into the reused cell writes count
// alone. The copy path still copies items into a new object.
func TestTakeLeavesUnchangedFieldInCell(t *testing.T) {
	ir := compileSource(t, takeKeptSrc)
	fn := irFunctionBody(ir, "define internal i1 @brava_bump.leaf(")
	if fn == "" {
		fn = irFunctionBody(ir, "@brava_bump(")
	}
	if fn == "" {
		t.Fatalf("no bump in the IR:\n%s", ir)
	}
	items := "getelementptr inbounds %Cell, ptr %"
	blocks := irBlocks(fn)
	sole, reuse, alloc := blocks["o.take.sole"], blocks["o.reuse.cell"]+blocks["o.reuse.done"], blocks["o.reuse.alloc"]
	if sole == "" || reuse == "" || alloc == "" {
		t.Fatalf("no take and rebuild in bump:\n%s", fn)
	}
	if n := strings.Count(sole, ", i32 0, i32 0"); n != 0 || !strings.Contains(sole, items) {
		t.Errorf("the sole path touches items (%d GEPs of field 0), or reads no field:\n%s", n, sole)
	}
	if n := strings.Count(reuse, ", i32 0, i32 0\n"); n != 0 {
		t.Errorf("the rebuild into the reused cell writes items:\n%s", reuse)
	}
	if !strings.Contains(alloc+blocks["p6.c"], ", i32 0, i32 0") { // (after the allocation's status test)
		t.Errorf("a new object does not get items:\n%s", alloc)
	}
}

// irFunctionBody is the text of the function whose define line contains
// head, through its closing brace ("" when there is none).
func irFunctionBody(ir, head string) string {
	i := strings.Index(ir, head)
	if i < 0 {
		return ""
	}
	if j := strings.LastIndex(ir[:i], "\n"); j >= 0 {
		i = j + 1
	}
	end := strings.Index(ir[i:], "\n}")
	if end < 0 {
		return ""
	}
	return ir[i : i+end+2]
}

// irBlocks splits a function's text into its blocks by label, each with a
// trailing newline per line; a label met twice (fresh labels carry a
// number) is keyed without the number.
func irBlocks(fn string) map[string]string {
	out := map[string]string{}
	cur := ""
	for _, ln := range strings.Split(fn, "\n") {
		if strings.HasSuffix(ln, ":") && !strings.HasPrefix(ln, " ") {
			cur = strings.TrimRight(strings.TrimSuffix(ln, ":"), "0123456789")
			continue
		}
		if cur != "" {
			out[cur] += ln + "\n"
		}
	}
	return out
}
