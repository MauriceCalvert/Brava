package oir

// Rule U: the sole holder, a forward fact (docs/implement/ir_codegen_review.md
// 5.8). A variable holds the sole reference of its List from the element
// store that defined it until a use that may share it: an element store's
// result is the operand updated in place (its holder was sole) or a fresh
// copy, count 1 either way. A later element store of the variable is then
// in place with no count test and no copy path (Instr.Unique, the flag the
// loop rule hoistUnique sets after its run-time make-unique).
//
// The fact is a must-fact over the normal and panic edges: it holds at a
// store when it holds on every path to it. It passes through a move (the
// source dies) and through a read that cannot keep the reference: a
// projection (get:*), a check, an operator, the measure of a length. Any
// other use ends it: a copy (two holders), a call (it may keep what it is
// given), a loan, a capture, a store of the List somewhere. A function
// that hands the List to a nested function hands it through a call.
//
// RuleU runs on the completed function (after Insert): its copies are then
// explicit and every Consume is the operand's last use.

// RuleU marks the element stores of f whose operand is a sole holder.
func RuleU(f *Func) {
	if f == nil {
		return
	}
	nb := len(f.Blocks)
	gen := func(in *Instr) (int, bool) {
		if in.Op == IOp && in.Class == CUpdate && in.What == "store-element" && len(in.T) == 1 && f.Vars[in.T[0]].Kind.Ref {
			return in.T[0], true
		}
		return -1, false
	}
	any := false
	for _, bb := range f.Blocks {
		for _, in := range bb.Instrs {
			if _, ok := gen(in); ok {
				any = true
			}
		}
	}
	if !any {
		return
	}
	type set = map[int]bool
	copySet := func(s set) set {
		c := make(set, len(s))
		for k := range s {
			c[k] = true
		}
		return c
	}
	// step applies in to the sole holders s
	step := func(s set, in *Instr) {
		switch in.Op {
		case IMove:
			src, dst := in.Args[0].V, in.T[0]
			sole := s[src]
			delete(s, src)
			delete(s, dst)
			if sole {
				s[dst] = true
			}
			return
		case ICopy:
			delete(s, in.Args[0].V)
			delete(s, in.T[0])
			return
		case IDrop:
			delete(s, in.Args[0].V)
			return
		case IConst:
			for _, t := range in.T {
				delete(s, t)
			}
			return
		}
		// a read that cannot keep the reference: a check, or a projection
		// or operator whose results are all plain words
		read := in.Class == CCheck
		if in.Class == CGet || in.Class == CPrim {
			read = true
			for _, t := range in.T {
				if f.Vars[t].Kind.Ref {
					read = false
				}
			}
		}
		for _, a := range in.Args {
			if a.M != Val || !read {
				delete(s, a.V)
			}
		}
		for _, t := range in.T {
			delete(s, t)
		}
		if t, ok := gen(in); ok {
			s[t] = true
		}
	}
	entry := make([]set, nb)
	entry[0] = set{}
	meet := func(to int, s set) bool {
		if to < 0 || to >= nb {
			return false
		}
		if entry[to] == nil {
			entry[to] = copySet(s)
			return true
		}
		ch := false
		for k := range entry[to] {
			if !s[k] {
				delete(entry[to], k)
				ch = true
			}
		}
		return ch
	}
	rpo := blockOrder(f)
	for changed := true; changed; {
		changed = false
		for _, bi := range rpo {
			if entry[bi] == nil {
				continue
			}
			s := copySet(entry[bi])
			for _, in := range f.Blocks[bi].Instrs {
				if in.Raise {
					// the edge leaves before the instruction's results: what
					// it consumes is gone on it too
					e := copySet(s)
					for _, a := range in.Args {
						if a.M != Val {
							delete(e, a.V)
						}
					}
					if meet(in.PB, e) {
						changed = true
					}
				}
				step(s, in)
			}
			bb := f.Blocks[bi]
			if bb.Term.Tag == TSwitch || bb.Term.Tag == TCbr {
				delete(s, bb.Term.X)
			}
			for _, sc := range bb.Succs() {
				if meet(sc, s) {
					changed = true
				}
			}
		}
	}
	for _, bi := range rpo {
		if entry[bi] == nil {
			continue
		}
		s := copySet(entry[bi])
		for _, in := range f.Blocks[bi].Instrs {
			if in.Op == IOp && in.Class == CUpdate && in.What == "store-element" && len(in.Args) > 0 &&
				in.Args[0].M == Consume && s[in.Args[0].V] {
				in.Unique = true
			}
			step(s, in)
		}
	}
}
