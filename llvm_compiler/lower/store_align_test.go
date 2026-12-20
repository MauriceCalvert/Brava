package lower

import (
	"strings"
	"testing"

	"bravac/check"
	"bravac/diag"
	"bravac/parse"
)

// The aligned acquire of value-representation plan step 6 (design 3.2): a
// cell whose layout asks for more than 16 bytes is acquired through
// brava_rt_acquire_aligned with that alignment; every other through the
// plain acquire, at no cost. No layout asks for more than 16 before step 7,
// so the testing knob Options.TestCellAlign raises the request.

const storeAlignSource = `type Index is 0..999

type Point is group
    across: Index
    down: Index
end Point

type Command is (Move(x: Index, y: Index), Quit)

function make_point(across: Index) return Point require none ensure none is
    return Point(across = across, down = Index(2))
end make_point

function take(c: Command) require none ensure none is
    _ = c
end take

function main() require none ensure none is
    spot: Point = make_point(Index(1))
    take(Move(x = spot.across, y = spot.down))
end main
`

func lowerStoreAlign(t *testing.T, opts Options) string {
	t.Helper()
	f, pdiags := parse.Parse([]byte(storeAlignSource), "t.brava")
	if diag.HasErrors(pdiags) {
		t.Fatalf("parse errors:\n%s", diag.Report(pdiags, []byte(storeAlignSource)))
	}
	cr := check.NewCheckResult()
	pkg, rdiags := check.ResolveWithLoader(parse.ProgramUnitPackage(f, "", ""), check.BuildUniverse(), cr, ioTestLoader(t))
	if diag.HasErrors(rdiags) {
		t.Fatalf("resolve errors:\n%s", diag.Report(rdiags, []byte(storeAlignSource)))
	}
	if cd := check.CheckWithOptions(parse.ProgramUnitPackage(f, "", ""), pkg, cr, false); diag.HasErrors(cd) {
		t.Fatalf("check errors:\n%s", diag.Report(cd, []byte(storeAlignSource)))
	}
	out, errs := LowerWithOptions(parse.ProgramUnitPackage(f, "", "t"), cr, nil, "", opts)
	if len(errs) != 0 {
		t.Fatalf("lowering errors: %q", errs)
	}
	return out
}

// TestStoreAlignPlainCells: with no layout above 16, every cell is the
// plain acquire and the aligned door is not even declared.
func TestStoreAlignPlainCells(t *testing.T) {
	ir := lowerStoreAlign(t, Options{})
	if strings.Contains(ir, "brava_rt_acquire_aligned") {
		t.Fatalf("a cell of alignment at most 16 went through the aligned acquire:\n%s", ir)
	}
	if !strings.Contains(ir, "call ptr @brava_rt_acquire(") {
		t.Fatalf("no plain acquire of the group and variant cells")
	}
}

// TestStoreAlignRaisedCells: a cell asking for 64 bytes is acquired on that
// boundary, by the aligned door declared fresh (noalias, as acquire), for
// the group's cell and the variant's alike.
func TestStoreAlignRaisedCells(t *testing.T) {
	ir := lowerStoreAlign(t, Options{TestCellAlign: 64})
	if strings.Contains(ir, "call ptr @brava_rt_acquire(") {
		t.Fatalf("a cell asked for 64 bytes went through the plain acquire")
	}
	if n := strings.Count(ir, "call ptr @brava_rt_acquire_aligned("); n < 2 {
		t.Fatalf("want the group's and the variant's cells acquired aligned, got %d calls:\n%s", n, ir)
	}
	for _, line := range strings.Split(ir, "\n") {
		if strings.Contains(line, "call ptr @brava_rt_acquire_aligned(") && !strings.HasSuffix(strings.TrimSpace(line), ", i64 64)") {
			t.Fatalf("an aligned acquire without its alignment: %s", line)
		}
	}
	if !strings.Contains(ir, "declare noalias ptr @brava_rt_acquire_aligned(") {
		t.Fatalf("the aligned acquire is not declared fresh storage")
	}
}

// TestStoreAlignRefused: an alignment that is not a power of two, or above
// the target's line, is a layout defect the lowerer fails loudly on.
func TestStoreAlignRefused(t *testing.T) {
	for _, a := range []int{48, 128} {
		func() {
			defer func() {
				if recover() == nil {
					t.Errorf("alignment %d: no panic", a)
				}
			}()
			l := &lowerer{}
			l.emitAcquireAligned("%r", "@d", "8", a)
		}()
	}
}
