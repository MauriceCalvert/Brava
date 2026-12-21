package lower

import (
	"strings"
	"testing"
)

// Sub-step 7.4 of value-representation plan step 7 (oir_inline_value.go,
// bounded_inline.go sretEligible): a function whose result is a group held
// by value has a result-slot variant, `<name>.sret`, that writes the layout
// bytes into the block its caller keeps the result in, and the caller
// adopts the block as the by-value variable. The runtime side is the
// fixture 00_general/R-00-REPR-2/run_by_value_results.

const inlineRetSource = `type Index is 0..999

type Point is group
    left: Index
    right: Index
end Point

type Packet is group
    count: Index
    data: List(Index)
end Packet

function make_point(start: Index) return Point require none ensure none is
    return Point(left = start, right = Index(start + 1))
end make_point

function make_packet(start: Index) return Packet require none ensure none is
    mutable current: Packet = Packet(count = Index(0), data = List())
    for step in 1..start
        current = Packet(from current, count = Index(current.count + 1), data = append(current.data, step))
    end for
    return current
end make_packet

function chain(depth: Index) return Packet require none ensure none is
    if depth == 0
        return Packet(count = Index(0), data = List())
    end if
    previous: Packet = chain(Index(depth - 1))
    return Packet(from previous, count = Index(previous.count + 1))
end chain

function use_points(limit: Index) return Index require none ensure none is
    mutable total: Index = Index(0)
    for step in 1..limit
        item: Point = make_point(step)
        total = Index(total + item.left + item.right)
    end for
    return total
end use_points

function use_packets(limit: Index) return Index require none ensure none is
    mutable total: Index = Index(0)
    for step in 1..limit
        item: Packet = make_packet(step)
        total = Index(total + item.count)
    end for
    return total
end use_packets

function fed(limit: Index) return Index require none ensure none is
    return make_point(limit).left
end fed

function main() require none ensure none is
    _ = use_points(Index(3))
    _ = use_packets(Index(3))
    _ = chain(Index(3))
    _ = fed(Index(3))
end main
`

// sretIR is the IR of the result-slot variant of the function named name.
func sretIR(t *testing.T, l *lowerer, name string) string {
	t.Helper()
	for _, fn := range l.b.Mod.Funcs {
		n := strings.TrimSuffix(fn.Name, "\"")
		if strings.HasSuffix(n, name+".sret") {
			var sb strings.Builder
			for _, b := range fn.Blocks {
				sb.WriteString(b.Label + ":\n" + strings.Join(b.Lines, "\n") + "\n")
			}
			return sb.String()
		}
	}
	return ""
}

func inlineRetIR(t *testing.T, level int) (plain map[string]string, variant map[string]string) {
	plain, variant = map[string]string{}, map[string]string{}
	names := []string{"make_point", "make_packet", "chain", "use_points", "use_packets", "fed"}
	got := inlineFunctionsWith(t, inlineRetSource, level, names, func(l *lowerer) {
		for _, n := range names {
			variant[n] = sretIR(t, l, n)
		}
	})
	for n, ir := range got {
		plain[n] = ir
	}
	return plain, variant
}

// TestInlineResultsByValue: with the knob on, a call that defines a local
// of a group result takes the result-slot variant and the local's block is
// the result: neither the caller nor the variant acquires a cell; the plain
// symbol, which every function value, callback and other unit reaches, still
// does. Knob below the group's level, or off: no variant, as it was.
func TestInlineResultsByValue(t *testing.T) {
	_, off := inlineRetIR(t, 0)
	for n, ir := range off {
		if ir != "" {
			t.Errorf("level 0: %s has a result-slot variant:\n%s", n, ir)
		}
	}
	plain1, v1 := inlineRetIR(t, 1)
	if v1["make_point"] == "" {
		t.Fatalf("level 1: make_point has no result-slot variant")
	}
	if v1["make_packet"] != "" {
		t.Errorf("level 1: make_packet (one reference) has a variant")
	}
	if n := strings.Count(v1["make_point"], "@brava_rt_acquire"); n != 0 {
		t.Errorf("level 1: the variant of make_point acquires %d cells:\n%s", n, v1["make_point"])
	}
	if n := strings.Count(plain1["make_point"], "@brava_rt_acquire"); n != 1 {
		t.Errorf("level 1: the plain make_point acquires %d cells, want its result's:\n%s", n, plain1["make_point"])
	}
	if n := strings.Count(plain1["use_points"], "@brava_rt_acquire"); n != 0 {
		t.Errorf("level 1: use_points acquires %d cells, want none:\n%s", n, plain1["use_points"])
	}
	if !strings.Contains(plain1["use_points"], "make_point.sret") {
		t.Errorf("level 1: use_points does not call the variant:\n%s", plain1["use_points"])
	}
	if strings.Contains(plain1["use_packets"], "make_packet.sret") {
		t.Errorf("level 1: use_packets calls a variant of make_packet")
	}
	plain2, v2 := inlineRetIR(t, 2)
	if n := strings.Count(plain2["use_packets"], "@brava_rt_acquire"); n != 0 {
		t.Errorf("level 2: use_packets acquires %d cells, want none:\n%s", n, plain2["use_packets"])
	}
	if !strings.Contains(plain2["use_packets"], "make_packet.sret") {
		t.Errorf("level 2: use_packets does not call the variant:\n%s", plain2["use_packets"])
	}
	// the variant returns the loop's value by a copy of its block: the
	// Store is touched by the list's growth only, never by the result
	if p, v := strings.Count(plain2["make_packet"], "@brava_rt_acquire"), strings.Count(v2["make_packet"], "@brava_rt_acquire"); p != v+1 {
		t.Errorf("level 2: make_packet acquires %d cells, its variant %d, want one fewer (the result's):\n%s", p, v, v2["make_packet"])
	}
	if !strings.Contains(v2["make_packet"], "llvm.memcpy") {
		t.Errorf("level 2: the variant of make_packet does not copy its block into the caller's:\n%s", v2["make_packet"])
	}
	// the recursive call of chain writes into the block its own local keeps
	if !strings.Contains(v2["chain"], "chain.sret") {
		t.Errorf("level 2: chain's variant does not call itself by its variant:\n%s", v2["chain"])
	}
	// a result that is only read in a field and fed to nothing else: no cell
	if n := strings.Count(plain2["fed"], "@brava_rt_acquire"); n != 0 {
		t.Errorf("level 2: fed acquires %d cells, want none:\n%s", n, plain2["fed"])
	}
}
