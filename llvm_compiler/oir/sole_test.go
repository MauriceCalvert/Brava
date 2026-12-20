package oir

import (
	"strings"
	"testing"
)

// takesRebind: x = lit; x2 = call(consume x) taking x on its panic edge
// too (Instr.Takes, a rebinding's sole parameter, finding #2285); the
// handler reads x when handlerReads; x <- x2; return x.
func takesRebind(handlerReads bool) *Func {
	b := newFB("takes")
	b.f.Results = []Kind{kStr}
	x := b.v("x", kStr)
	y := b.v("y", kStr)
	r := b.v("r", Raw)
	pv := b.v("pv", kPR)
	b.add(&Instr{Op: IConst, T: []int{x}, What: "a"})
	handler := b.f.NewBlock("handler")
	join := b.f.NewBlock("join")
	call := &Instr{Op: IOp, Class: CCall, What: "call:f", T: []int{y}, Args: []Arg{{x, Consume}}, Takes: true, Sole: 1}
	call.Raise, call.PV, call.PB = true, pv, handler
	b.add(call)
	b.add(&Instr{Op: IMove, T: []int{x}, Args: []Arg{{y, Consume}}})
	b.term(Term{Tag: TGoto, To: []int{join}})
	b.at(handler)
	b.add(&Instr{Op: IDrop, Args: []Arg{{pv, Consume}}})
	if handlerReads {
		b.add(op("count", []int{r}, Arg{x, Val}))
	} else {
		b.add(&Instr{Op: IConst, T: []int{x}, What: "b"})
	}
	b.term(Term{Tag: TGoto, To: []int{join}})
	b.at(join)
	b.term(Term{Tag: TRet, Xs: []int{x}})
	return b.f
}

func countOps(f *Func, op Opcode) int {
	n := 0
	for _, b := range f.Blocks {
		for _, in := range b.Instrs {
			if in.Op == op {
				n++
			}
		}
	}
	return n
}

// TestSoleTakesCopiesWhenHandlerReads: a value the call takes on its
// panic edge while the handler still reads it is copied before the call
// (the transfer is of a copy); a value the handler rebinds is moved.
func TestSoleTakesCopiesWhenHandlerReads(t *testing.T) {
	f := complete(t, takesRebind(true))
	if countOps(f, ICopy) != 1 {
		t.Errorf("want one copy before the call (the handler reads x):\n%s", f.Dump())
	}
	g := complete(t, takesRebind(false))
	if countOps(g, ICopy) != 0 {
		t.Errorf("want the value moved into the call (x is dead on its panic edge):\n%s", g.Dump())
	}
}

// TestHoistOwnedScalarReads: a scalar field read of an owned parameter
// moves to the entry, so the parameter's last use (and its drop) is its
// counted field's read; a read of a parameter the body rebinds, a
// counted read and a raising read stay.
func TestHoistOwnedScalarReads(t *testing.T) {
	b := newFB("at_put")
	p := b.v("vec", kStr)
	q := b.v("other", kStr)
	b.f.Params = []Param{{V: p, Kind: kStr, Own: true}, {V: q, Kind: kStr}}
	b.f.Results = []Kind{kStr}
	items := b.v("items", kStr)
	first := b.v("first", Raw)
	other := b.v("other_first", Raw)
	out := b.v("out", kStr)
	next := b.f.NewBlock("next")
	b.add(&Instr{Op: IOp, Class: CGet, What: "field:storage", T: []int{items}, Args: []Arg{{p, Val}}})
	b.term(Term{Tag: TGoto, To: []int{next}})
	b.at(next)
	b.add(op("store-element", []int{items}, Arg{items, Consume}))
	b.add(&Instr{Op: IOp, Class: CGet, What: "field:first_index", T: []int{first}, Args: []Arg{{p, Val}}})
	b.add(&Instr{Op: IOp, Class: CGet, What: "field:first_index", T: []int{other}, Args: []Arg{{q, Val}}})
	b.add(&Instr{Op: IOp, Class: CNew, What: "new:Vector", T: []int{out}, Args: []Arg{{items, Consume}, {first, Val}, {other, Val}}})
	b.term(Term{Tag: TRet, Xs: []int{out}})
	f := b.f
	HoistOwnedScalarReads(f)
	if in := f.Blocks[0].Instrs[0]; in.What != "field:first_index" || in.Args[0].V != p {
		t.Fatalf("the owned parameter's scalar read is not first in the entry:\n%s", f.Dump())
	}
	if len(f.Blocks[0].Instrs) != 2 || len(f.Blocks[next].Instrs) != 3 {
		t.Fatalf("only the owned parameter's scalar read moves:\n%s", f.Dump())
	}
	complete(t, f)
	// the parameter is dropped in the entry, before the store
	entry := f.Dump()
	if i, j := strings.Index(entry, "drop consume %0.vec"), strings.Index(entry, "store-element"); i < 0 || j < 0 || i > j {
		t.Errorf("the parameter is not dropped before the store:\n%s", entry)
	}
}
