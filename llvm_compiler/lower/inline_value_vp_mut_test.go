package lower

import (
	"strings"
	"testing"
)

// Sub-step 7.7 of value-representation plan step 7 (inline_value_vp_mut.go,
// design 15): a by-value variable lent to a `mutable` parameter is passed as
// its block's address, to the callee's by-value-parameter variant that writes
// it in place. The runtime side is the fixture
// 00_general/R-00-REPR-2/run_by_value_mutable_params.

const inlineMutableSource = `type Small is 0..1000

group Pt is
    left: Small
    right: Small
end Pt

group Slot is
    tag: Small
    place: Pt
end Slot

function nudge(mutable spot: Pt) require none ensure none is
    spot = Pt(from spot, left = Small(spot.left + 1))
end nudge

function pin(mutable slots: List(Slot), mutable spot: Pt) require none ensure none is
    slots = append(slots, Slot(tag = Small(1), place = spot))
    spot = Pt(left = Small(0), right = Small(0))
end pin

function lend() return Small require none ensure none is
    mutable spot: Pt = Pt(left = Small(1), right = Small(2))
    nudge(mutable spot)
    nudge(mutable spot)
    return spot.left
end lend

function keep_plain() return Small require none ensure none is
    mutable slots: List(Slot) = List()
    mutable spot: Pt = Pt(left = Small(1), right = Small(2))
    pin(mutable slots, mutable spot)
    return Small(count(slots) + spot.left)
end keep_plain
`

func hasFunction(l *lowerer, suffix string) bool {
	for _, fn := range l.b.Mod.Funcs {
		if strings.HasSuffix(fn.Sig.Name, suffix) || strings.HasSuffix(fn.Name, suffix) {
			return true
		}
	}
	return false
}

func TestInlineMutableParamsByValue(t *testing.T) {
	names := []string{"lend", "keep_plain"}
	off := inlineFunctions(t, inlineMutableSource, 0, names...)
	var nudgeVP, pinVP bool
	on := inlineFunctionsWith(t, inlineMutableSource, 1, names, func(l *lowerer) {
		nudgeVP, pinVP = hasFunction(l, "nudge.vp"), hasFunction(l, "pin.vp")
	})
	if strings.Contains(off["lend"], ".vp") {
		t.Errorf("level 0: lend calls a variant:\n%s", off["lend"])
	}
	if n := strings.Count(on["lend"], "nudge.vp"); n != 2 {
		t.Errorf("level 1: lend calls nudge.vp %d times, want 2:\n%s", n, on["lend"])
	}
	if n := strings.Count(on["lend"], "@brava_rt_acquire"); n != 0 {
		t.Errorf("level 1: lend acquires %d cells, want none:\n%s", n, on["lend"])
	}
	if !nudgeVP {
		t.Errorf("level 1: no nudge.vp variant was emitted")
	}
	// pin moves its parameter into a new group: it cannot keep it as a block,
	// so the variant loses it (the fixpoint) and the call stays plain
	if pinVP {
		t.Errorf("level 1: pin has a by-value variant")
	}
	if strings.Contains(on["keep_plain"], "pin.vp") {
		t.Errorf("level 1: keep_plain calls a variant pin does not have:\n%s", on["keep_plain"])
	}
}
