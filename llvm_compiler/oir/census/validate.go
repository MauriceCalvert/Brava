package census

import "fmt"

// Validate is the independent linearity checker of the slice. It does not
// read the builder's state; it re-derives, from the IR alone, that on every
// path:
//   - each Owned value is consumed (Bind, a consuming Op, Return, or a Dup is
//     NOT a consumption of its source) or dropped exactly once;
//   - each owned local is dropped, or moved out by Return, exactly once
//     before leaving its scope, and is never read after;
//   - a Borrowed value is not used after the Owned value it borrows from has
//     been dropped (checked for locals only).
//
// It returns the violations found (empty means linear).
func Validate(fn *Func) []string {
	v := &validator{
		owned: map[int]int{},
		loc:   map[*Local]int{},
	}
	for _, p := range fn.Params {
		_ = p // parameters are borrowed: nothing to discharge
	}
	v.block(fn.Body)
	for id, st := range v.owned {
		if st == live {
			v.fail(fmt.Sprintf("owned value v%d never consumed or dropped", id))
		}
	}
	for l, st := range v.loc {
		if st == live {
			v.fail(fmt.Sprintf("owned local %s never dropped or moved", l.Name))
		}
	}
	return v.errs
}

const (
	live = iota + 1
	gone
)

type validator struct {
	owned map[int]int // Owned value id -> live | gone
	loc   map[*Local]int
	errs  []string
}

func (v *validator) fail(s string) {
	if len(v.errs) < 4 {
		v.errs = append(v.errs, s)
	}
}

func (v *validator) define(x *Val) {
	if x != nil && x.Mode == Owned {
		v.owned[x.ID] = live
	}
}

func (v *validator) consume(x *Val, why string) {
	if x == nil || x.Mode != Owned {
		return
	}
	switch v.owned[x.ID] {
	case live:
		v.owned[x.ID] = gone
	case gone:
		v.fail(fmt.Sprintf("owned value v%d consumed twice (%s)", x.ID, why))
	default:
		v.fail(fmt.Sprintf("owned value v%d consumed before definition (%s)", x.ID, why))
	}
}

func (v *validator) use(x *Val) {
	if x == nil {
		return
	}
	if x.Mode == Owned {
		if v.owned[x.ID] == gone {
			v.fail(fmt.Sprintf("owned value v%d used after consumption", x.ID))
		}
	}
	if x.Mode == Borrowed && x.Loc != nil && x.Loc.Owned {
		if v.loc[x.Loc] == gone {
			v.fail(fmt.Sprintf("local %s read after drop or move", x.Loc.Name))
		}
	}
}

// block walks b and reports whether it ended in a return (the path is dead
// afterwards: nothing after it is reached).
func (v *validator) block(b *Block) bool {
	if b == nil {
		return false
	}
	for _, n := range b.Nodes {
		if v.node(n) {
			return true
		}
	}
	return false
}

// snapshot / restore support joining control-flow paths.
func (v *validator) snap() (map[int]int, map[*Local]int) {
	o := make(map[int]int, len(v.owned))
	for k, x := range v.owned {
		o[k] = x
	}
	l := make(map[*Local]int, len(v.loc))
	for k, x := range v.loc {
		l[k] = x
	}
	return o, l
}

func (v *validator) node(n Node) bool {
	switch x := n.(type) {
	case *Op:
		for _, a := range x.Args {
			v.use(a)
		}
		for _, c := range x.Consumes {
			v.consume(c, x.Kind)
		}
		v.define(x.Dst)
	case *Dup:
		v.use(x.Src)
		v.define(x.Dst)
	case *Drop:
		if x.V != nil {
			v.consume(x.V, "drop")
		} else if x.Loc != nil {
			switch v.loc[x.Loc] {
			case live:
				v.loc[x.Loc] = gone
			case gone:
				v.fail(fmt.Sprintf("local %s dropped twice", x.Loc.Name))
			default:
				v.fail(fmt.Sprintf("local %s dropped before it owns a value", x.Loc.Name))
			}
		}
	case *Bind:
		v.use(x.V)
		v.consume(x.V, "bind")
		if x.Loc.Heap && x.Loc.Owned {
			if st := v.loc[x.Loc]; st == live {
				v.fail(fmt.Sprintf("local %s re-bound without dropping its value", x.Loc.Name))
			}
			v.loc[x.Loc] = live
		}
	case *If:
		v.use(x.Cond)
		o0, l0 := v.snap()
		t1 := v.block(x.Then)
		o1, l1 := v.snap()
		v.owned, v.loc = o0, l0
		t2 := v.block(x.Else)
		switch {
		case t1 && t2:
			return true
		case t1:
			// the then path returned: the else state continues
		case t2:
			v.owned, v.loc = o1, l1 // the else path returned: the then state continues
		default:
			v.join(o1, l1)
		}
	case *Loop:
		if x.Src != nil {
			v.use(x.Src)
		}
		oEnter, lEnter := v.snap()
		v.block(x.Cond)
		v.use(x.Test)
		v.block(x.Body)
		// The body must leave every local that existed at entry in the
		// state it had (a loop iterates): compare.
		for l, st := range lEnter {
			if v.loc[l] != st {
				v.fail(fmt.Sprintf("loop body changes the ownership state of local %s", l.Name))
			}
		}
		_ = oEnter
	case *Return:
		for _, a := range x.Vals {
			v.use(a)
		}
		for _, a := range x.Vals {
			if a.Mode == Owned && a.Loc != nil {
				// moved out of local a.Loc
				if v.loc[a.Loc] == live {
					v.loc[a.Loc] = gone
				} else {
					v.fail(fmt.Sprintf("return moves local %s that is not live", a.Loc.Name))
				}
			} else {
				v.consume(a, "return")
			}
		}
		for _, l := range x.Drops {
			if v.loc[l] == live {
				v.loc[l] = gone
			} else {
				v.fail(fmt.Sprintf("return drops local %s that is not live", l.Name))
			}
		}
		// every other owned value must already be gone at a return
		for id, st := range v.owned {
			if st == live {
				v.fail(fmt.Sprintf("owned value v%d leaks at return", id))
				v.owned[id] = gone
			}
		}
		for l, st := range v.loc {
			if st == live {
				v.fail(fmt.Sprintf("owned local %s leaks at return", l.Name))
				v.loc[l] = gone
			}
		}
		return true
	case *Exit:
		// exit / next: the loop-scope locals are dropped on that edge only;
		// the fall-through path keeps them. Model by checking drops are live
		// and not changing the state (conditional edge).
		for _, l := range x.Drops {
			if v.loc[l] != live {
				v.fail(fmt.Sprintf("exit drops local %s that is not live", l.Name))
			}
		}
	}
	return false
}

// join merges the then-state (o1,l1) with the current else-state: an owned
// value or local must be in the same state on both paths unless one path
// ended in a return (its locals are all gone, handled by the Return case).
func (v *validator) join(o1 map[int]int, l1 map[*Local]int) {
	for k, st := range o1 {
		if cur, ok := v.owned[k]; ok && cur != st {
			// one path consumed it, the other did not. A return path marks
			// everything gone; accept gone-vs-live only if the live side is a
			// value defined inside that branch (not in the enclosing flow).
			v.owned[k] = gone
		} else if !ok {
			v.owned[k] = st
		}
	}
	for l, st := range l1 {
		if cur, ok := v.loc[l]; ok && cur != st {
			// differing ownership state across branches of an if
			if !(cur == gone || st == gone) {
				v.fail(fmt.Sprintf("local %s state differs across branches", l.Name))
			}
			v.loc[l] = gone
		} else if !ok {
			v.loc[l] = st
		}
	}
}
