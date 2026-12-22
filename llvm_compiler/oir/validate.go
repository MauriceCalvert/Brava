package oir

import (
	"fmt"
	"strings"
)

// Validate is the independent ownership checker of a function's OIR
// (docs/implement/rc_migration_plan.md 2.6, W4 of docs/spec/design/rc_reliability.md 3). It is the Go port
// of the proved Lean validator (lean/featherweight/Counted/Validate.lean:
// the abstract kinds, the transfer `xfer`, `checkTerm`, `fits`, the
// untrusted inference of block entry states by meet), extended to the
// forms the Lean fragment does not have:
//
//   - IOp generalises Lean's call, new, get and update: its Val operands are
//     borrowed (live, not lent in the same instruction), its Consume
//     operands are taken (owned; a scalar is read), its Loan operands are
//     owned (or scalars) and appear in no other operand; its results are
//     defined owned;
//   - a panic edge on any instruction (Lean: on a call), from the state
//     before the instruction with the panic record bound;
//   - TSwitch (a multi-way cbr on a borrowed read);
//   - Linear (Releasable) descriptors: never copied;
//   - scalar loans (`mutable` on a value type, R-00-MUTABLE-13);
//   - rule L (docs/implement/ir_codegen_review.md 5.5): at the panic exit
//     a loan is given back droppable, owned or dead (moved, the emitter's
//     slot null), not necessarily owned. Where paths that hold the loan and
//     paths that gave it away meet, its state is aGiven: nothing may read,
//     move, drop or redefine it, and only a panic exit accepts it; a normal
//     return still requires the loan owned.
//
// It shares no code with the builder or Insert. A nil result means the
// function is accepted; otherwise the first violation of each block.
func Validate(u *Unit, f *Func) []Violation {
	v := &validator{u: u, f: f, n: len(f.Vars)}
	return append(keptAgree(f), v.run()...)
}

// keptAgree checks that a take and every rebuild of its token name the
// same kept fields (Instr.Kept): the take leaves exactly the fields in the
// cell that the rebuild does not write.
func keptAgree(f *Func) []Violation {
	kept := map[int]string{}
	for _, bb := range f.Blocks {
		for _, in := range bb.Instrs {
			if in.Class == CGet && in.What == "take-apart" && len(in.T) > 0 {
				kept[in.T[len(in.T)-1]] = strings.Join(in.Kept, ",")
			}
		}
	}
	var out []Violation
	for bi, bb := range f.Blocks {
		for ii, in := range bb.Instrs {
			if in.Class != CNew || in.What != "reuse" || len(in.Args) == 0 {
				continue
			}
			if k, ok := kept[in.Args[0].V]; !ok && len(in.Kept) > 0 || ok && k != strings.Join(in.Kept, ",") {
				out = append(out, Violation{bi, ii, "a rebuild's kept fields differ from its take's"})
			}
		}
	}
	return out
}

// Violation locates a rejection like Lean's `whyNot`: Instr is the index in
// the block, len(Instrs) for the terminator; Block -1 for the function's
// parameters or entry state.
type Violation struct {
	Block, Instr int
	Msg          string
}

func (x Violation) String() string {
	return fmt.Sprintf("block %d, instruction %d: %s", x.Block, x.Instr, x.Msg)
}

// ak is an abstract kind (Lean's AK).
type ak struct {
	s byte // aDead, aRaw, aOwn, aBor, aGiven
	d int
}

const (
	aDead byte = iota
	aRaw
	aOwn
	aBor
	aGiven // a loan owned on some paths and dead on others (rule L): droppable only
)

func (a ak) String() string {
	switch a.s {
	case aRaw:
		return "raw"
	case aOwn:
		return fmt.Sprintf("own%d", a.d)
	case aBor:
		return fmt.Sprintf("bor%d", a.d)
	case aGiven:
		return fmt.Sprintf("given%d", a.d)
	}
	return "dead"
}

type astate []ak

func (s astate) clone() astate { return append(astate(nil), s...) }

type validator struct {
	u   *Unit
	f   *Func
	n   int
	ann []astate // block entry states (nil: no edge reaches the block)
	// the last panic edge compared in this block (its target and panic
	// variable) and the variables the instructions since have touched:
	// the next edge to the same target compares only those (the state is
	// unchanged elsewhere, and the target's entry only loses facts)
	pe pending
	// loan: the variables of the `mutable` parameters of a counted kind
	// (rule L: aGiven is theirs alone)
	loan map[int]bool
}

type pending struct {
	valid   bool
	pb, pv  int
	touched []int
}

func (p *pending) reset() { p.valid, p.touched = false, p.touched[:0] }

// touch records the variables in may change (its results and operands).
func (p *pending) touch(in *Instr) {
	if !p.valid {
		return
	}
	p.touched = append(p.touched, in.T...)
	for _, a := range in.Args {
		p.touched = append(p.touched, a.V)
	}
}

func kindAK(k Kind) ak {
	if k.Ref {
		return ak{aOwn, k.D}
	}
	return ak{s: aRaw}
}

func (v *validator) look(a astate, x int) ak {
	if x < 0 || x >= v.n {
		return ak{}
	}
	return a[x]
}

// def defines t with kind k: in range and not owning (Lean's aDef).
func (v *validator) def(a astate, t int, k ak) error {
	if t < 0 || t >= v.n {
		return fmt.Errorf("defines %d, not a variable", t)
	}
	if a[t].s == aOwn || a[t].s == aGiven {
		return fmt.Errorf("defines %s while it still owns a reference (a leak)", v.f.vname(t))
	}
	a[t] = k
	return nil
}

// take consumes x's reference (Lean's aTake).
func (v *validator) take(a astate, x int, what string) error {
	if k := v.look(a, x); k.s != aOwn {
		return fmt.Errorf("%s of %s, which owns nothing (%s)", what, v.f.vname(x), k)
	}
	a[x] = ak{}
	return nil
}

func (v *validator) live(a astate, x int, what string) error {
	if s := v.look(a, x).s; s == aDead || s == aGiven {
		return fmt.Errorf("%s reads %s, which is dead (consumed, dropped or undefined)", what, v.f.vname(x))
	}
	return nil
}

// fits is Lean's `fits`: the edge state x fits the entry y when equal, or a
// scalar or a borrow is forgotten.
func fitsK(x, y ak) bool {
	return x == y || (y.s == aDead && (x.s == aRaw || x.s == aBor))
}

// fitsAt is fitsK for variable i: a loan, owned or dead, also fits the
// entry aGiven (rule L).
func (v *validator) fitsAt(i int, x, y ak) bool {
	if fitsK(x, y) {
		return true
	}
	return v.loan[i] && y.s == aGiven && (x.s == aOwn || x.s == aDead || x.s == aGiven)
}

// meetAt is the entry state of variable i where the states x (so far) and
// y (a new edge) meet: equal, or dead; a loan owned on one path and dead
// (or given) on another is aGiven (rule L).
func (v *validator) meetAt(i int, x, y ak) ak {
	if x == y {
		return x
	}
	if v.loan[i] {
		ok := func(k ak) bool { return k.s == aOwn || k.s == aDead || k.s == aGiven }
		if ok(x) && ok(y) {
			d := x.d
			if x.s != aOwn && x.s != aGiven {
				d = y.d
			}
			return ak{aGiven, d}
		}
	}
	return ak{}
}

func (v *validator) fits(a, b astate) (int, bool) {
	for i := 0; i < v.n; i++ {
		if !v.fitsAt(i, a[i], b[i]) {
			return i, false
		}
	}
	return -1, true
}

func (v *validator) edgeTo(a astate, b int) error {
	if b < 0 || b >= len(v.f.Blocks) {
		return fmt.Errorf("edge to b%d, not a block", b)
	}
	if i, ok := v.fits(a, v.annOf(b)); !ok {
		return fmt.Errorf("edge to b%d: %s is %s here but %s there", b, v.f.vname(i), a[i], v.annOf(b)[i])
	}
	return nil
}

func (v *validator) annOf(b int) astate {
	if v.ann[b] == nil {
		return make(astate, v.n)
	}
	return v.ann[b]
}

// panicState is the state on in's panic edge: the state before in, with
// the panic record bound (nothing is consumed on a panic).
func (v *validator) panicState(a astate, in *Instr) (astate, error) {
	p := a.clone()
	if err := v.def(p, in.PV, kindAK(v.f.PanicKind)); err != nil {
		return nil, fmt.Errorf("panic edge: %v", err)
	}
	return p, nil
}

// xfer applies in to a (in place). With edges, the panic edge is checked
// against its target's entry state.
func (v *validator) xfer(a astate, in *Instr, edges bool) error {
	switch in.Op {
	case IConst:
		if len(in.T) != 1 {
			return fmt.Errorf("const defines %d variables", len(in.T))
		}
		return v.def(a, in.T[0], kindAK(v.f.Vars[in.T[0]].Kind))
	case ICopy:
		if len(in.T) != 1 || len(in.Args) != 1 {
			return fmt.Errorf("malformed copy")
		}
		x := in.Args[0].V
		k := v.look(a, x)
		switch k.s {
		case aDead, aGiven:
			return fmt.Errorf("copy of %s, which is dead", v.f.vname(x))
		case aOwn, aBor:
			if v.u != nil && k.d < len(v.u.Descs) && v.u.Descs[k.d].Linear {
				return fmt.Errorf("copy of the Releasable %s (a linear value is never shared)", v.f.vname(x))
			}
			if v.token(k) {
				return fmt.Errorf("copy of the token %s (a cell has one holder)", v.f.vname(x))
			}
			return v.def(a, in.T[0], ak{aOwn, k.d})
		}
		return v.def(a, in.T[0], ak{s: aRaw})
	case IMove:
		if len(in.T) != 1 || len(in.Args) != 1 {
			return fmt.Errorf("malformed move")
		}
		x := in.Args[0].V
		k := v.look(a, x)
		if err := v.take(a, x, "move"); err != nil {
			return err
		}
		return v.def(a, in.T[0], k)
	case IDrop:
		if len(in.Args) != 1 {
			return fmt.Errorf("malformed drop")
		}
		return v.take(a, in.Args[0].V, "drop")
	case IOp:
		return v.op(a, in, edges)
	}
	return fmt.Errorf("unknown opcode %d", in.Op)
}

// token reports whether k is a take's token (rule T, take.go): a cell its
// take holds alone, which a rebuild or its drop consumes and nothing copies,
// reads or passes on.
func (v *validator) token(k ak) bool {
	return v.u != nil && k.s != aRaw && k.d < len(v.u.Descs) && v.u.Descs[k.d].Name == TokenDesc
}

// tokens checks the token discipline of rule T: a take defines one token
// as its last result, from one class object it consumes; a token is used
// only as the first operand of a rebuild (`new:reuse`), consumed.
func (v *validator) tokens(a astate, in *Instr) error {
	for i, x := range in.Args {
		if !v.token(v.look(a, x.V)) && !v.token(kindAK(v.f.Vars[x.V].Kind)) {
			continue
		}
		if !(in.Class == CNew && in.What == "reuse" && i == 0 && x.M == Consume) {
			return fmt.Errorf("uses the token %s outside a rebuild (%s:%s)", v.f.vname(x.V), in.Class, in.What)
		}
	}
	if in.Class == CNew && in.What == "reuse" {
		if len(in.Args) == 0 || !v.token(kindAK(v.f.Vars[in.Args[0].V].Kind)) || len(in.Fields) != len(in.Args)-1 || len(in.T) != 1 {
			return fmt.Errorf("malformed rebuild")
		}
	}
	if in.Class == CGet && in.What == "take-apart" {
		if len(in.Args) != 1 || in.Args[0].M != Consume || len(in.T) != len(in.Fields)+1 || !v.token(kindAK(v.f.Vars[in.T[len(in.T)-1]].Kind)) {
			return fmt.Errorf("malformed take")
		}
	}
	for i, t := range in.T {
		if v.token(kindAK(v.f.Vars[t].Kind)) && !(in.Class == CGet && in.What == "take-apart" && i == len(in.T)-1) {
			return fmt.Errorf("defines the token %s outside a take", v.f.vname(t))
		}
	}
	return nil
}

func (v *validator) op(a astate, in *Instr, edges bool) error {
	if err := v.tokens(a, in); err != nil {
		return err
	}
	// operands: an operand that is consumed or lent is no other operand
	// of the instruction (plan 2.6 check 4)
	for i, x := range in.Args {
		if x.M == Val || (x.M == Consume && v.look(a, x.V).s == aRaw) {
			continue // a scalar operand is read, however it is passed
		}
		for j, y := range in.Args {
			if i != j && y.V == x.V {
				return fmt.Errorf("%s %s is also operand %d of the same instruction", x.M, v.f.vname(x.V), j+1)
			}
		}
	}
	for _, x := range in.Args {
		k := v.look(a, x.V)
		switch x.M {
		case Val:
			if k.s == aDead || k.s == aGiven {
				return fmt.Errorf("reads %s, which is dead (consumed, dropped or undefined)", v.f.vname(x.V))
			}
		case Consume:
			if k.s == aBor {
				return fmt.Errorf("consumes the borrowed %s (a copy is missing)", v.f.vname(x.V))
			}
			if k.s == aDead || k.s == aGiven {
				return fmt.Errorf("consumes %s, which is dead (consumed, dropped or undefined)", v.f.vname(x.V))
			}
		case Loan:
			if k.s != aOwn && k.s != aRaw {
				return fmt.Errorf("lends %s, which owns nothing (%s)", v.f.vname(x.V), k)
			}
		}
	}
	if in.Raise && edges {
		undo := v.takes(a, in)
		err := v.panicEdge(a, in)
		undo()
		if err != nil {
			return err
		}
	}
	for _, x := range in.Args {
		if x.M == Consume && a[x.V].s == aOwn {
			a[x.V] = ak{}
		}
	}
	for _, t := range in.T {
		if err := v.def(a, t, kindAK(v.f.Vars[t].Kind)); err != nil {
			return err
		}
	}
	return nil
}

// takes applies to a what in's panic edge has taken (Instr.Takes: its
// Consume operands of a reference kind) and returns the undo; the edge is
// then compared in full.
func (v *validator) takes(a astate, in *Instr) func() {
	if !in.Takes || !in.Raise {
		return func() {}
	}
	v.pe.reset()
	type was struct {
		i int
		k ak
	}
	var saved []was
	for _, x := range in.Args {
		if x.M != Consume || x.V < 0 || x.V >= v.n {
			continue
		}
		k := a[x.V]
		if k.s == aOwn {
			saved = append(saved, was{x.V, k})
			a[x.V] = ak{}
		}
	}
	return func() {
		for _, w := range saved {
			a[w.i] = w.k
		}
	}
}

// vals consumes xs against the kinds ks (Lean's aVals).
func (v *validator) vals(a astate, xs []int, ks []Kind, what string) error {
	if len(xs) != len(ks) {
		return fmt.Errorf("%s of %d values, %d expected", what, len(xs), len(ks))
	}
	for i, x := range xs {
		want := kindAK(ks[i])
		if got := v.look(a, x); got != want {
			return fmt.Errorf("%s: %s is %s, %s expected", what, v.f.vname(x), got, want)
		}
		if ks[i].Ref {
			a[x] = ak{}
		}
	}
	return nil
}

// exit gives the loans back and requires nothing else owned (Lean's
// aLoans and aNoOwn).
func (v *validator) exit(a astate, what string) error {
	for _, q := range v.f.Params {
		if !q.Loan {
			continue
		}
		k := v.look(a, q.V)
		if q.Kind.Ref {
			// rule L: at the panic exit a loan is given back droppable
			given := what == "panic" && v.loan[q.V] && (k.s == aDead || k == (ak{aGiven, q.Kind.D}))
			if k != (ak{aOwn, q.Kind.D}) && !given {
				return fmt.Errorf("%s: the loan %s is %s, not given back", what, v.f.vname(q.V), k)
			}
			a[q.V] = ak{}
		} else if k.s != aRaw {
			return fmt.Errorf("%s: the scalar loan %s is %s", what, v.f.vname(q.V), k)
		}
	}
	for x := 0; x < v.n; x++ {
		if a[x].s == aOwn {
			return fmt.Errorf("%s leaves %s owned (a leak)", what, v.f.vname(x))
		}
	}
	return nil
}

func (v *validator) term(a astate, t *Term) error {
	switch t.Tag {
	case TGoto:
		if len(t.To) != 1 {
			return fmt.Errorf("malformed goto")
		}
		return v.edgeTo(a, t.To[0])
	case TCbr:
		if v.look(a, t.X).s != aRaw {
			return fmt.Errorf("cbr on %s, not a scalar", v.f.vname(t.X))
		}
		if len(t.To) != 2 {
			return fmt.Errorf("malformed cbr")
		}
		for _, b := range t.To {
			if err := v.edgeTo(a, b); err != nil {
				return err
			}
		}
		return nil
	case TSwitch:
		if err := v.live(a, t.X, "switch"); err != nil {
			return err
		}
		if len(t.To) == 0 {
			return fmt.Errorf("switch without targets")
		}
		for _, b := range t.To {
			if err := v.edgeTo(a, b); err != nil {
				return err
			}
		}
		return nil
	case TRet:
		if err := v.vals(a, t.Xs, v.f.Results, "ret"); err != nil {
			return err
		}
		return v.exit(a, "ret")
	case TPanic:
		if err := v.vals(a, []int{t.X}, []Kind{v.f.PanicKind}, "panic"); err != nil {
			return err
		}
		return v.exit(a, "panic")
	}
	return fmt.Errorf("unknown terminator %d", t.Tag)
}

func (v *validator) entry() (astate, error) {
	a := make(astate, v.n)
	seen := map[int]bool{}
	v.loan = map[int]bool{}
	for _, q := range v.f.Params {
		if q.V < 0 || q.V >= v.n || seen[q.V] {
			return nil, fmt.Errorf("parameter variable %d repeated or out of range", q.V)
		}
		seen[q.V] = true
		if q.Loan && q.Kind.Ref && (v.u == nil || q.Kind.D >= len(v.u.Descs) || !v.u.Descs[q.Kind.D].Linear) {
			v.loan[q.V] = true
		}
		switch {
		case !q.Kind.Ref:
			a[q.V] = ak{s: aRaw}
		case q.Loan || q.Own:
			a[q.V] = ak{aOwn, q.Kind.D}
		default:
			a[q.V] = ak{aBor, q.Kind.D}
		}
	}
	return a, nil
}

// infer computes the block entry states: the meet over the incoming edges,
// iterated to a fixed point (Lean's `infer`, untrusted: the check below
// re-verifies every edge against the states it produced).
func (v *validator) infer(entry astate) {
	nb := len(v.f.Blocks)
	v.ann = make([]astate, nb)
	v.ann[0] = entry.clone()
	work := []int{0}
	queued := make([]bool, nb)
	queued[0] = true
	join := func(b int, s astate) {
		if b < 0 || b >= nb {
			return
		}
		if v.ann[b] == nil {
			v.ann[b] = s.clone()
		} else {
			changed := false
			for i := range s {
				if v.ann[b][i] != s[i] && (v.ann[b][i].s != aDead || v.loan[i]) {
					if m := v.meetAt(i, v.ann[b][i], s[i]); m != v.ann[b][i] {
						v.ann[b][i] = m
						changed = true
					}
				}
			}
			if !changed {
				return
			}
		}
		if !queued[b] {
			queued[b] = true
			work = append(work, b)
		}
	}
	for len(work) > 0 {
		b := work[0]
		work = work[1:]
		queued[b] = false
		a := v.ann[b].clone()
		blk := v.f.Blocks[b]
		ok := true
		v.pe.reset()
		for _, in := range blk.Instrs {
			undo := v.takes(a, in)
			if in.Raise && in.PV >= 0 && in.PV < v.n && a[in.PV].s != aOwn {
				// the state before in with the panic record bound, joined
				// in place (panicState's, without a copy per instruction)
				pk := kindAK(v.f.PanicKind)
				b := in.PB
				if b >= 0 && b < nb {
					if v.ann[b] == nil {
						p := a.clone()
						p[in.PV] = pk
						v.ann[b] = p
						if !queued[b] {
							queued[b] = true
							work = append(work, b)
						}
					} else {
						changed := false
						meet := func(i int) {
							if i < 0 || i >= v.n {
								return
							}
							x := a[i]
							if i == in.PV {
								x = pk
							}
							if v.ann[b][i] != x && (v.ann[b][i].s != aDead || v.loan[i]) {
								if m := v.meetAt(i, v.ann[b][i], x); m != v.ann[b][i] {
									v.ann[b][i] = m
									changed = true
								}
							}
						}
						if v.pe.valid && v.pe.pb == b {
							// joined from this block already: only what
							// changed since (the target only loses facts)
							for _, i := range append(v.pe.touched, v.pe.pv, in.PV) {
								meet(i)
							}
						} else {
							for i := range a {
								meet(i)
							}
						}
						if changed && !queued[b] {
							queued[b] = true
							work = append(work, b)
						}
					}
					v.pe.valid, v.pe.pb, v.pe.pv, v.pe.touched = true, b, in.PV, v.pe.touched[:0]
				}
			}
			undo()
			if err := v.xfer(a, in, false); err != nil {
				ok = false
				break
			}
			v.pe.touch(in)
		}
		if ok {
			for _, s := range blk.Succs() {
				join(s, a)
			}
		}
	}
}

func (v *validator) run() []Violation {
	f := v.f
	if len(f.Blocks) == 0 {
		return []Violation{{-1, 0, "no blocks"}}
	}
	entry, err := v.entry()
	if err != nil {
		return []Violation{{-1, 0, "parameters: " + err.Error()}}
	}
	v.infer(entry)
	if _, ok := v.fits(entry, v.annOf(0)); !ok {
		return []Violation{{-1, 0, "entry state"}}
	}
	var out []Violation
	for bi, blk := range f.Blocks {
		a := v.annOf(bi).clone()
		failed := false
		v.pe.reset()
		for k, in := range blk.Instrs {
			if err := v.xfer(a, in, true); err != nil {
				out = append(out, Violation{bi, k, err.Error()})
				failed = true
				break
			}
			v.pe.touch(in)
		}
		if failed {
			continue
		}
		if err := v.term(a, &blk.Term); err != nil {
			out = append(out, Violation{bi, len(blk.Instrs), err.Error()})
		}
	}
	return out
}

// panicEdge checks in's panic edge (panicState's state against the
// target's entry, edgeTo) without building the state: the state before
// in with the panic record bound.
func (v *validator) panicEdge(a astate, in *Instr) error {
	if in.PV < 0 || in.PV >= v.n {
		return fmt.Errorf("panic edge: defines %d, not a variable", in.PV)
	}
	if a[in.PV].s == aOwn {
		return fmt.Errorf("panic edge: defines %s while it still owns a reference (a leak)", v.f.vname(in.PV))
	}
	b := in.PB
	if b < 0 || b >= len(v.f.Blocks) {
		return fmt.Errorf("panic edge to b%d, not a block", b)
	}
	pk := kindAK(v.f.PanicKind)
	ann := v.annOf(b)
	check := func(i int) error {
		if i < 0 || i >= v.n {
			return nil
		}
		x := a[i]
		if i == in.PV {
			x = pk
		}
		if !v.fitsAt(i, x, ann[i]) {
			return fmt.Errorf("panic edge to b%d: %s is %s here but %s there", b, v.f.vname(i), x, ann[i])
		}
		return nil
	}
	if v.pe.valid && v.pe.pb == b {
		// the previous edge to b fitted: only what changed since
		for _, i := range append(v.pe.touched, v.pe.pv, in.PV) {
			if err := check(i); err != nil {
				return err
			}
		}
	} else {
		for i := 0; i < v.n; i++ {
			if err := check(i); err != nil {
				return err
			}
		}
	}
	v.pe.valid, v.pe.pb, v.pe.pv, v.pe.touched = true, b, in.PV, v.pe.touched[:0]
	return nil
}
