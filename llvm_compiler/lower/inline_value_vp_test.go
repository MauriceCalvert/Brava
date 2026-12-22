package lower

import (
	"strings"
	"testing"
)

// Sub-step 7.5 of value-representation plan step 7 (inline_value_vp.go): a
// function with a parameter of a group held by value has a variant
// `<name>.vp` taking a payload pointer for it, and a caller whose argument
// is a by-value variable passes the block itself. The runtime side is the
// fixture 00_general/R-00-REPR-2/run_by_value_params.

const inlineVPSource = `type Index is 0..999

type Point is group
    left: Index
    right: Index
end Point

type Packet is group
    count: Index
    data: List(Index)
end Packet

function sum_point(item: Point) return Index require none ensure none is
    return Index(item.left + item.right)
end sum_point

function read_packet(item: Packet) return Index require none ensure none is
    return Index(item.count)
end read_packet

function twice(item: Point) return Index require none ensure none is
    return Index(item.sum_point() + item.sum_point())
end twice

function keeps(item: Point) return Point require none ensure none is
    return item
end keeps

function make_point(start: Index) return Point require none ensure none is
    return Point(left = start, right = Index(start + 1))
end make_point

function make_packet(start: Index) return Packet require none ensure none is
    return Packet(count = start, data = List(start))
end make_packet

function caller(limit: Index) return Index require none ensure none is
    mutable total: Index = Index(0)
    for step in 1..limit
        item: Point = make_point(step)
        total = Index(total + sum_point(item) + twice(item))
    end for
    return total
end caller

function caller_packet(limit: Index) return Index require none ensure none is
    pkt: Packet = make_packet(limit)
    return Index(read_packet(pkt) + read_packet(pkt))
end caller_packet

function main() require none ensure none is
    _ = caller(Index(3))
    _ = caller_packet(Index(3))
    _ = keeps(make_point(Index(1)))
end main
`

func inlineVPIR(t *testing.T, level int) map[string]string {
	names := []string{"sum_point", "sum_point.vp", "twice", "twice.vp", "keeps", "caller", "caller_packet"}
	if level >= 2 {
		names = append(names, "read_packet.vp")
	}
	return inlineFunctionsWith(t, inlineVPSource, level, names, nil)
}

// TestInlineParamsByValue: with the knob on, a by-value argument costs no
// acquisition when the callee only reads it (a read-only callee, k = 0 and
// k = 1), a callee that hands its parameter on through a call the variant
// cannot serve boxes it exactly once, at the entry, and a callee that
// returns it is called by the plain symbol (the parameter is owned). Knob
// off: no variant, the IR as it was.
func TestInlineParamsByValue(t *testing.T) {
	acq := func(s string) int { return strings.Count(s, "@brava_rt_acquire") }
	inlineFunctionsWith(t, inlineVPSource, 0, []string{"caller"}, func(l *lowerer) {
		for _, fn := range l.b.Mod.Funcs {
			if strings.Contains(fn.Name, ".vp") {
				t.Errorf("level 0: a by-value-parameter variant %s", fn.Name)
			}
		}
	})
	for _, level := range []int{1, 2} {
		got := inlineVPIR(t, level)
		if n := acq(got["sum_point.vp"]); n != 0 {
			t.Errorf("level %d: sum_point.vp acquires %d cells, want none:\n%s", level, n, got["sum_point.vp"])
		}
		if n := acq(got["caller"]); n != 0 {
			t.Errorf("level %d: caller acquires %d cells, want none (the loop's local is a block, the call takes it):\n%s", level, n, got["caller"])
		}
		if !strings.Contains(got["caller"], "sum_point.vp") || !strings.Contains(got["caller"], "twice.vp") {
			t.Errorf("level %d: caller does not call the variants:\n%s", level, got["caller"])
		}
		if n := acq(got["twice.vp"]); n != 1 {
			t.Errorf("level %d: twice.vp acquires %d cells, want one (its parameter used by two calls through methods is boxed at the entry):\n%s", level, n, got["twice.vp"])
		}
		if strings.Contains(got["caller"], "keeps.vp") {
			t.Errorf("level %d: caller calls a variant of keeps, which owns its parameter", level)
		}
	}
	got := inlineVPIR(t, 2)
	if n := acq(got["read_packet.vp"]); n != 0 {
		t.Errorf("level 2: read_packet.vp acquires %d cells, want none:\n%s", n, got["read_packet.vp"])
	}
	if n := acq(got["caller_packet"]); n != 0 {
		t.Errorf("level 2: caller_packet acquires %d cells for its reads of a by-value Packet, want none:\n%s", n, got["caller_packet"])
	}
	if !strings.Contains(got["caller_packet"], "read_packet.vp") {
		t.Errorf("level 2: caller_packet does not call the variant:\n%s", got["caller_packet"])
	}
}
