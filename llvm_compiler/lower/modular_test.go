package lower

import (
	"strings"
	"testing"
)

// Modular scales (design §7.7, #2635 item 4): a move on a circle and a
// difference of two points have no remainder and no call, and the 2^n
// period is the bare `and`.
const modularCostProgram = `unit Degree as "°"
scale Slot unit 1 modulo 1024
scale Compass unit Degree modulo 360 * Degree
type SlotIndex is 0..1023 scale Slot
type Whole  is 0..359 scale Compass
type Offset is 0..100 unit Degree
type Step   is -1024..1024 unit 1

function next(ring: SlotIndex, by: Step) return SlotIndex require none ensure none is
    return ring + by
end next

function turn(course: Whole, by: Offset) return Whole require none ensure none is
    return course + by
end turn

function gap(from_slot: SlotIndex, to_slot: SlotIndex) return Step require none ensure none is
    return nearest(from_slot, to = to_slot)
end gap

function main() require none ensure none is
end main
`

func TestModularCost(t *testing.T) {
	fns := irFunctions(compileSource(t, modularCostProgram))
	for _, name := range []string{"brava_next", "brava_turn", "brava_gap"} {
		body, ok := fns[name]
		if !ok {
			t.Fatalf("no function %s", name)
		}
		for _, bad := range []string{"srem", "sdiv", "urem"} {
			if strings.Contains(body, bad) {
				t.Errorf("%s contains %q:\n%s", name, bad, body)
			}
		}
	}
	if !strings.Contains(fns["brava_next"], "and i64") {
		t.Errorf("a 2^n period is one `and`:\n%s", fns["brava_next"])
	}
	if !strings.Contains(fns["brava_turn"], "select") {
		t.Errorf("a period of 360 with an amount inside it is a compare and a select:\n%s", fns["brava_turn"])
	}
}
