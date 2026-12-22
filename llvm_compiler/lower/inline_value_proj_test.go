package lower

import (
	"strings"
	"testing"
)

// Finding #3340: a group whose one reference is of its own type (a node of a
// list: `next: @Link`) is not held by value. Held by value, a function stepping
// to the next node (`return item.next`) wrote the node's bytes into the
// caller's block, retained what they hold and released the original, and the
// caller copied the block into its variable: a loop down a list copied every
// node it passed. A node stays a cell, and walking is a retain and a release.
// A group with a reference of another type is held by value as before.

const inlineProjectionSource = `use Memory

type Small is 0..1000

type Link is group
    value: Small
    next: @Link = NONE
end Link

type Packet is group
    count: Small
    data: List(Small)
end Packet

function next_of(item: @Link) return @Link require none ensure none is
    if not item?
        panic "next_of on none"
    end if
    return item.next
end next_of

function make_chain(length: Small) return @Link require none ensure none is
    if length == 0
        return NONE
    end if
    return Link(value = length, next = make_chain(Small(length - 1)))
end make_chain

function shorter(left: @Link, right: @Link) return Boolean require none ensure none is
    left_tail: @Link = left
    right_tail: @Link = right
    while right_tail?
        if not left_tail?
            return TRUE
        end if
        left_tail = next_of(left_tail)
        right_tail = next_of(right_tail)
    end while
    return FALSE
end shorter

function make_packet(start: Small) return Packet require none ensure none is
    return Packet(count = start, data = List())
end make_packet

function main() require none ensure none is
    chain: @Link = make_chain(Small(5))
    _ = shorter(chain, chain)
    packet: Packet = make_packet(Small(1))
    _ = packet
end main
`

func TestLinkedNodeStaysACell(t *testing.T) {
	var variants []string
	var packetVariant bool
	copies := map[string]int{}
	inlineFunctionsWith(t, inlineProjectionSource, 3, nil, func(l *lowerer) {
		packetVariant = hasFunction(l, "make_packet.sret")
		for _, fn := range l.b.Mod.Funcs {
			if strings.Contains(fn.Sig.Name, "Link") || strings.Contains(fn.Sig.Name, "next_of") ||
				strings.Contains(fn.Sig.Name, "make_chain") || strings.Contains(fn.Sig.Name, "shorter") {
				if strings.HasSuffix(fn.Sig.Name, ".sret") || strings.HasSuffix(fn.Sig.Name, ".vp") || strings.Contains(fn.Sig.Name, ".vp.") {
					variants = append(variants, fn.Sig.Name)
				}
			}
			for _, b := range fn.Blocks {
				for _, line := range b.Lines {
					if strings.Contains(line, "llvm.memcpy") && strings.Contains(fn.Sig.Name, "shorter") {
						copies[fn.Sig.Name]++
					}
				}
			}
		}
	})
	for _, name := range variants {
		t.Errorf("level 3: %s exists, a linked node is held by reference", name)
	}
	for name, n := range copies {
		t.Errorf("level 3: %s copies a node %d times, want none", name, n)
	}
	if !packetVariant {
		t.Errorf("level 3: make_packet has no result-slot variant, a group with a reference of another type is held by value")
	}
}
