package oir

import (
	"slices"
	"sort"
	"strings"

	"bravac/check"
	"bravac/parse"
)

// Rule T: read, then rebuild or drop: take the object apart
// (docs/implement/ir_codegen_review.md 5.7, finding #2294; T4 is #2293).
//
// Let x be a variable of a class type that holds its own reference (state
// O: a named local, an owned parameter, or a `mutable` parameter under rule
// L). ReadsOnly(x) holds at a point when on every path from there the uses
// of x are field reads, up to one end of x: x's death, an overwrite of x,
// or x as the `from` operand of a template constructor of its own class
// whose body only assigns parameters to fields (a "simple" constructor,
// which the rebuild writes inline). A path to a handler that reads x, or to
// a normal return that gives a `mutable` x back, is no end: x is still
// needed there (T1's condition; rule L makes the panic exit an end, the
// loan given back null).
//
// At the first read where ReadsOnly(x) holds the builder inserts
//
//	%f1, …, %fk, %tok = op get:take-apart consume %x
//
// one result per field read later or kept by the end; each later read of
// field f becomes a move from %f (Insert makes it a copy where %f is read
// again). A template end becomes `%y = op new:reuse consume %tok, …`, its
// fields the constructor's arguments and the taken values of the fields
// the constructor leaves out (T2). While the token is held, a plain simple
// constructor of the same class, reached on every path from the take,
// builds into it (T4, drop-guided reuse: `return C(a, b)` while an owned
// parameter of class C dies, #2293). A token no rebuild takes dies, and its
// drop frees the cell alone.
//
// The take is placed only where it buys something: a rebuild into the
// token, or a counted field (which leaves the take with its count, so an
// update of it at its last use is in place; a read would leave it shared
// with the cell until the object's drop). An object whose fields read are
// all scalars keeps today's reads.
//
// Soundness (5.11): the take consumes x, so x is in state M from the take
// to its end, and no use of x is on any path in between but the reads the
// take replaced (ReadsOnly). Fields of an object are immutable (§7.4.1), so
// a read moved to the take reads the same value. A handler reachable in
// between does not read x (T1); the panic exit gives a loan back null (rule
// L). On the sole holder's path the take moves each field's count into its
// result and keeps the cell, which no other holder sees (its count was 1);
// otherwise it copies the fields and gives x's count back, and the token is
// null, so the rebuild allocates. Either way every result is an ordinary
// owned value for Insert, whose landings drop them (and the token: a free)
// on every panic edge (T3). The rebuild writes every field of the cell, so
// no stale field survives into the new object.

// takeKind is the descriptor of a take's token.
func (b *fbuild) takeKind() Kind { return RefTo(b.bl.U.Desc(TokenDesc, false)) }

// classField is one field of a class: its name and its type in the
// instance being built.
type classField struct {
	name string
	ti   *check.TypeInfo
}

// simpleCtor describes a call of a simple constructor: the class's fields
// and, for each, the call operand that fills it (-1: none, the template's).
type simpleCtor struct {
	fields []classField
	arg    []int // per field, the call operand (a variable) or -1
}

// ruleT applies rule T to the function just built.
func (b *fbuild) ruleT() {
	if b.bl.NoTake || b.bl.TakeOK == nil || b.f == nil {
		return
	}
	f := b.f
	// the candidates: the variables of a class some plain field read reads
	cands := map[int]*check.TypeInfo{}
	var order []int
	for _, bb := range f.Blocks {
		for _, in := range bb.Instrs {
			x, ti := b.plainRead(in)
			if x < 0 {
				continue
			}
			if _, seen := cands[x]; seen {
				continue
			}
			if !b.takeCandidate(x) || !b.bl.TakeOK(ti) {
				cands[x] = nil
				continue
			}
			cands[x] = ti
			order = append(order, x)
		}
	}
	sort.Ints(order)
	for _, x := range order {
		if cands[x] != nil {
			b.takeVar(x, cands[x])
		}
	}
	b.keepUnchanged()
}

// plainRead reports, for a plain field read `%r = op get:field:f %x` of an
// object of a class (no narrowed or optional object, no refined read),
// x and the class; -1 otherwise.
func (b *fbuild) plainRead(in *Instr) (int, *check.TypeInfo) {
	if in.Op != IOp || in.Class != CGet || !strings.HasPrefix(in.What, "field:") || len(in.Args) != 1 ||
		in.Args[0].M != Val || len(in.T) != 1 {
		return -1, nil
	}
	m, ok := in.Src.(*parse.MemberExpr)
	if !ok || b.cr.NarrowedMembers[m] != nil || m.Member.Name != in.What[len("field:"):] {
		return -1, nil
	}
	ti := b.typeOf(m.Object)
	if ti == nil || ti.Kind != check.TkClass || len(ti.Fields) == 0 {
		return -1, nil
	}
	return in.Args[0].V, ti
}

// takeCandidate reports whether x holds its own reference of a counted,
// not Releasable value: a named local, an owned parameter or a `mutable`
// one.
func (b *fbuild) takeCandidate(x int) bool {
	f := b.f
	if x < 0 || x >= len(f.Vars) || !f.Vars[x].Kind.Ref || b.bl.U.Linear(f.Vars[x].Kind) || f.Vars[x].Bounded || b.bounded[x] {
		return false
	}
	for _, p := range f.Params {
		if p.V == x {
			return !p.TypeArg && (p.Own || p.Loan)
		}
	}
	return f.Vars[x].Name != ""
}

// ctorFor is the simple constructor a call builds with, nil when the call
// is none: a constructor of a class, of no `require`, whose body assigns
// each field it assigns one of its parameters (the template's `from`
// excluded), every argument and parameter of the type of its field, so
// that the construction is its fields' values and nothing else.
func (b *fbuild) ctorFor(in *Instr) (*simpleCtor, bool) {
	if in.Op != IOp || in.Class != CCall || len(in.T) != 1 || in.Inline != nil {
		return nil, false
	}
	call, ok := in.Src.(*parse.CallExpr)
	if !ok {
		return nil, false
	}
	fd := b.calleeDecl(call)
	if fd == nil || fd.Ctor == nil || fd.Body == nil || len(fd.Locals) > 0 || fd.IntrinsicName != "" || fd.IsExternal {
		return nil, false
	}
	for _, r := range append(append([]parse.Expr(nil), fd.Requires...), fd.Ensures...) {
		if !noneClause(r) {
			return nil, false // (a contract the inline construction would skip)
		}
	}
	if len(call.Args) != len(fd.Params) || len(in.Pos) != len(call.Args) {
		return nil, false
	}
	ti := b.typeOf(call)
	if ti == nil || ti.Kind != check.TkClass || len(ti.Fields) == 0 {
		return nil, false
	}
	ft := b.calleeType(call)
	if ft == nil || ft.Kind != check.TkFunc || len(ft.Params) != len(fd.Params) {
		return nil, false
	}
	params := map[string]int{}
	for i, p := range fd.Params {
		if p.Default != nil || p.Mutable || p.TypeParam != nil {
			return nil, false
		}
		if p.From != (fd.Ctor.Template && i == 0) {
			return nil, false
		}
		if !p.From {
			params[p.Name.Name] = i
		}
	}
	assigned := map[string]int{}
	stmts := fd.Body.Stmts
	if len(stmts) == 0 {
		return nil, false
	}
	if _, ok := stmts[len(stmts)-1].(*parse.ReturnStmt); !ok {
		return nil, false
	}
	for _, s := range stmts[:len(stmts)-1] {
		d, ok := s.(*parse.TypedVarDecl)
		if !ok || !d.CtorField {
			return nil, false
		}
		id, ok := d.Init.(*parse.IdentExpr)
		if !ok {
			return nil, false
		}
		p, ok := params[id.Name.Name]
		if !ok {
			return nil, false
		}
		if _, twice := assigned[d.Name.Name]; twice {
			return nil, false
		}
		assigned[d.Name.Name] = p
	}
	sc := &simpleCtor{}
	for _, fl := range ti.Fields {
		fty := b.inst(fl.Type)
		if _, ok := b.bl.rp.kind(fty, b.scope()); fty == nil || !ok {
			return nil, false
		}
		sc.fields = append(sc.fields, classField{fl.Name, fty})
		p, ok := assigned[fl.Name]
		if !ok {
			if !fd.Ctor.Template {
				return nil, false
			}
			sc.arg = append(sc.arg, -1)
			continue
		}
		// the argument, the parameter and the field of one type: no
		// conversion and no check between them (the constructor's own
		// binding of the field checks nothing then)
		pt := b.inst(ft.Params[p])
		at := b.typeOf(call.Args[p].Value)
		if !b.sameType(fty, pt) || !b.sameType(pt, at) || call.Args[p].Mutable || call.Args[p].KeyExpr != nil {
			return nil, false
		}
		v := in.Pos[p]
		if k, ok := b.bl.rp.kind(fty, b.scope()); v < 0 || !ok || b.f.Vars[v].Kind != k {
			return nil, false
		}
		sc.arg = append(sc.arg, v)
		delete(assigned, fl.Name)
	}
	if len(assigned) > 0 {
		return nil, false // a field the class does not list
	}
	return sc, fd.Ctor.Template
}

func noneClause(e parse.Expr) bool {
	switch c := e.(type) {
	case *parse.NoneLit:
		return true
	case *parse.IdentExpr:
		return c.Name.Name == "none"
	}
	return false
}

// sameType: one type (an instance and its re-instantiation are distinct
// TypeInfos of one type).
func (b *fbuild) sameType(x, y *check.TypeInfo) bool {
	if x == nil || y == nil {
		return false
	}
	if x == y {
		return true
	}
	return x.Kind == y.Kind && check.DisplayName(b.cr, x) == check.DisplayName(b.cr, y)
}

// The backward fact of x at a point: what the paths from it do with x.
const (
	tNone = iota // no use of x before its end or death
	tRO          // field reads of x, then its end or death
	tBad         // another use: x keeps its value
)

// takeAction is what the transformation does at an instruction.
type takeAction struct {
	take    int // the take instruction's id the read or end belongs to (-1: none)
	newTake bool
	end     *simpleCtor
	t4      int // a plain constructor rebuilt into the token of take t4 (-1: none)
}

type takeSt struct{ tk, tok int } // tk: the take x is in (-1 none, -2 conflict); tok: the token held on every path (-1 none)

// takeVar applies rule T to x, of class ti.
func (b *fbuild) takeVar(x int, ti *check.TypeInfo) {
	f := b.f
	nb := len(f.Blocks)
	xk := f.Vars[x].Kind
	isLoan := false
	for _, p := range f.Params {
		if p.V == x && p.Loan {
			isLoan = true
		}
	}
	// the template ends of x and the plain constructors of x's class
	ends := map[*Instr]*simpleCtor{}
	plains := map[*Instr]*simpleCtor{}
	for _, bb := range f.Blocks {
		for _, in := range bb.Instrs {
			sc, tmpl := b.ctorFor(in)
			if sc == nil || f.Vars[in.T[0]].Kind != xk || !b.sameType(b.typeOf(in.Src.(*parse.CallExpr)), ti) {
				continue // (one class: the cell's size and descriptor are its)
			}
			if !tmpl {
				plains[in] = sc
				continue
			}
			n := 0
			for _, a := range in.Args {
				if a.V == x {
					n++
					if a.M != Val {
						n = 99
					}
				}
			}
			if in.Pos[0] == x && n == 1 {
				ends[in] = sc
			}
		}
	}
	isRead := func(in *Instr) bool {
		y, _ := b.plainRead(in)
		return y == x
	}
	uses := func(in *Instr) bool {
		for _, a := range in.Args {
			if a.V == x {
				return true
			}
		}
		return false
	}
	defines := func(in *Instr) bool {
		for _, t := range in.T {
			if t == x {
				return true
			}
		}
		return false
	}
	// backward: sIn[bi], the fact at the entry of each block
	sIn := make([]uint8, nb)
	var before map[*Instr]uint8
	join := func(p, q uint8) uint8 {
		if p > q {
			return p
		}
		return q
	}
	pass := func(record bool) bool {
		changed := false
		for bi := nb - 1; bi >= 0; bi-- {
			bb := f.Blocks[bi]
			s := uint8(tNone)
			for _, sc := range bb.Succs() {
				if sc >= 0 && sc < nb {
					s = join(s, sIn[sc])
				}
			}
			switch bb.Term.Tag {
			case TRet:
				if isLoan {
					s = tBad
				}
				for _, v := range bb.Term.Xs {
					if v == x {
						s = tBad
					}
				}
			case TSwitch, TCbr:
				if bb.Term.X == x {
					s = tBad
				}
			}
			for i := len(bb.Instrs) - 1; i >= 0; i-- {
				in := bb.Instrs[i]
				switch {
				case ends[in] != nil && s == tNone:
					s = tNone
				case isRead(in):
					if s != tBad {
						s = tRO
					}
				case uses(in):
					s = tBad
				case defines(in):
					s = tNone
				}
				if in.Raise && in.PB >= 0 && in.PB < nb && sIn[in.PB] != tNone {
					s = tBad // a handler that reads x, or returns with it
				}
				if record {
					before[in] = s
				}
			}
			if s != sIn[bi] {
				sIn[bi] = s
				changed = true
			}
		}
		return changed
	}
	for pass(false) {
	}
	before = map[*Instr]uint8{}
	pass(true)

	// forward: the takes, in reverse postorder, to a fixed point of the
	// block entry states
	entry := make([]*takeSt, nb)
	entry[0] = &takeSt{-1, -1}
	takeAt := map[*Instr]int{} // a take point: its id
	ids := 0
	idOf := func(in *Instr) int {
		if id, ok := takeAt[in]; ok {
			return id
		}
		takeAt[in] = ids
		ids++
		return takeAt[in]
	}
	acts := map[*Instr]*takeAction{}
	conflict := false
	meet := func(to int, st takeSt) bool {
		if to < 0 || to >= nb {
			return false
		}
		if entry[to] == nil {
			c := st
			entry[to] = &c
			return true
		}
		e := entry[to]
		ch := false
		if e.tk != st.tk && e.tk != -2 {
			e.tk = -2
			ch = true
		}
		if e.tok != st.tok && e.tok != -1 {
			e.tok = -1
			ch = true
		}
		return ch
	}
	step := func(in *Instr, st *takeSt, record bool) {
		act := &takeAction{take: -1, t4: -1}
		switch {
		case isRead(in) && before[in] == tRO:
			switch st.tk {
			case -2:
				conflict = true
			case -1:
				st.tk = idOf(in)
				st.tok = st.tk
				act.newTake = true
			}
			act.take = st.tk
		case ends[in] != nil && before[in] == tNone && !isRead(in):
			if st.tk == -2 {
				conflict = true
				break
			}
			if st.tk == -1 {
				st.tk = idOf(in)
				st.tok = st.tk
				act.newTake = true
			}
			if st.tok != st.tk {
				conflict = true // the token went to another rebuild
				break
			}
			act.take = st.tk
			act.end = ends[in]
			st.tk, st.tok = -1, -1
		case plains[in] != nil && st.tok >= 0:
			act.t4 = st.tok
			st.tok = -1
		}
		if defines(in) {
			st.tk = -1
		}
		if record && (act.take >= 0 || act.t4 >= 0) {
			acts[in] = act
		}
	}
	rpo := blockOrder(f)
	for changed := true; changed; {
		changed = false
		for _, bi := range rpo {
			if entry[bi] == nil {
				continue
			}
			st := *entry[bi]
			for _, in := range f.Blocks[bi].Instrs {
				if in.Raise && meet(in.PB, st) {
					changed = true
				}
				step(in, &st, false)
			}
			for _, sc := range f.Blocks[bi].Succs() {
				if meet(sc, st) {
					changed = true
				}
			}
		}
	}
	for _, bi := range rpo {
		if entry[bi] == nil {
			continue
		}
		st := *entry[bi]
		for _, in := range f.Blocks[bi].Instrs {
			step(in, &st, true)
		}
	}
	if conflict || len(acts) == 0 {
		return
	}
	// each take: where it goes, the fields it gives, whether it buys
	// anything (a rebuild into its token, or a counted field moved on)
	type takePlan struct {
		at      *Instr
		reads   []*Instr
		need    map[string]Kind
		buys    bool
		results map[string]int
		tok     int
	}
	plans := map[int]*takePlan{}
	plan := func(id int) *takePlan {
		if p := plans[id]; p != nil {
			return p
		}
		p := &takePlan{need: map[string]Kind{}}
		plans[id] = p
		return p
	}
	for in, id := range takeAt {
		plan(id).at = in
	}
	for in, act := range acts {
		if act.take >= 0 {
			p := plan(act.take)
			if act.end != nil {
				p.buys = true
				for j, fl := range act.end.fields {
					if act.end.arg[j] < 0 {
						k, _ := b.bl.rp.kind(fl.ti, b.scope()) // (ctorFor: every field has one)
						p.need[fl.name] = k
					}
				}
			} else {
				p.reads = append(p.reads, in)
				name := in.What[len("field:"):]
				p.need[name] = f.Vars[in.T[0]].Kind
				if f.Vars[in.T[0]].Kind.Ref {
					// a counted field: on the sole path it arrives with
					// count 1, so an update of it at its last use (an
					// owning call, or one the emitter writes in place, as
					// `merge(items, …)`, which the OIR shows borrowing) is
					// in place; read, it stays shared with the cell
					p.buys = true
				}
			}
		}
		if act.t4 >= 0 {
			plan(act.t4).buys = true
		}
	}
	for id, p := range plans {
		if !p.buys || p.at == nil {
			delete(plans, id)
		}
	}
	if len(plans) == 0 {
		return
	}
	// the edits
	tokK := b.takeKind()
	for _, p := range plans {
		p.results = map[string]int{}
		var names []string
		for n := range p.need {
			names = append(names, n)
		}
		sort.Strings(names)
		var ts []int
		for _, n := range names {
			v := f.NewVar(n, p.need[n])
			p.results[n] = v
			ts = append(ts, v)
		}
		p.tok = f.NewVar("token", tokK)
		ts = append(ts, p.tok)
		take := &Instr{Op: IOp, Class: CGet, What: "take-apart", T: ts, Args: []Arg{{x, Consume}}, Src: p.at.Src,
			Inline: p.at.Inline, ScopeCopy: p.at.ScopeCopy, Fields: names}
		insertBefore(f, p.at, take)
	}
	rebuild := func(in *Instr, sc *simpleCtor, tok int, taken map[string]int) {
		args := []Arg{{tok, Consume}}
		var names []string
		for j, fl := range sc.fields {
			v := sc.arg[j]
			if v < 0 {
				v = taken[fl.name]
			}
			m := Val
			if f.Vars[v].Kind.Ref {
				m = Consume
			}
			args = append(args, Arg{v, m})
			names = append(names, fl.name)
		}
		in.Class, in.What, in.Args, in.Fields = CNew, "reuse", args, names
		in.Takes, in.Sole, in.Pos, in.Unique = false, 0, nil, false
	}
	for in, act := range acts {
		if act.take >= 0 {
			p := plans[act.take]
			if p == nil {
				continue
			}
			if act.end != nil {
				rebuild(in, act.end, p.tok, p.results)
				continue
			}
			r := p.results[in.What[len("field:"):]]
			if f.Vars[r].Kind.Ref {
				*in = Instr{Op: IMove, T: in.T, Args: []Arg{{r, Consume}}, Src: in.Src, Inline: in.Inline, ScopeCopy: in.ScopeCopy}
			} else {
				*in = Instr{Op: ICopy, T: in.T, Args: []Arg{{r, Val}}, Src: in.Src, Inline: in.Inline, ScopeCopy: in.ScopeCopy}
			}
		}
		if act.t4 >= 0 {
			if p := plans[act.t4]; p != nil {
				sc := b.plainCtorOf(in)
				if sc != nil {
					rebuild(in, sc, p.tok, nil)
				}
			}
		}
	}
}

// keepUnchanged marks on each take and its rebuilds the fields every
// rebuild puts back unchanged: the field's taken result, or a copy of it,
// is used nowhere but as that field's operand of the token's rebuilds. On
// the sole holder's path such a field stays in the cell, untouched, and no
// rebuild writes it: an unchanged field is neither loaded, cleared nor
// written back, and its value is not checked again (it is a value of the
// field's own type). The value a rebuild would write is the cell's own,
// so a plain constructor's rebuild (T4) keeps it as a template's does.
func (b *fbuild) keepUnchanged() {
	u := takeUses(b.f)
	for _, take := range u.takes {
		tok := take.T[len(take.T)-1]
		rebuilds := u.rebuilds[tok]
		if len(rebuilds) == 0 {
			continue
		}
		var kept []string
		for i, n := range take.Fields {
			if u.unchanged(take.T[i], n, rebuilds) {
				kept = append(kept, n)
			}
		}
		take.Kept = kept
		for _, rb := range rebuilds {
			rb.Kept = kept
		}
	}
}

// takeUse is one use of a variable: the instruction (nil: a terminator)
// and the operand's index.
type takeUse struct {
	in *Instr
	k  int
}

// takeUseMap is a function's takes, their tokens' rebuilds, and every
// variable's uses and definitions.
type takeUseMap struct {
	takes    []*Instr
	rebuilds map[int][]*Instr
	uses     map[int][]takeUse
	defs     map[int]int
}

func takeUses(f *Func) *takeUseMap {
	u := &takeUseMap{rebuilds: map[int][]*Instr{}, uses: map[int][]takeUse{}, defs: map[int]int{}}
	for _, bb := range f.Blocks {
		for _, in := range bb.Instrs {
			for k, a := range in.Args {
				u.uses[a.V] = append(u.uses[a.V], takeUse{in, k})
			}
			for _, t := range in.T {
				u.defs[t]++
			}
			switch {
			case in.Class == CGet && in.What == "take-apart" && len(in.T) == len(in.Fields)+1:
				u.takes = append(u.takes, in)
			case in.Class == CNew && in.What == "reuse" && len(in.Args) > 0:
				u.rebuilds[in.Args[0].V] = append(u.rebuilds[in.Args[0].V], in)
			}
		}
		for _, x := range append(append([]int(nil), bb.Term.Xs...), bb.Term.X) {
			u.uses[x] = append(u.uses[x], takeUse{nil, -1})
		}
	}
	return u
}

// fills reports whether v's uses are all field n's operand of one of the
// rebuilds.
func (u *takeUseMap) fills(v int, n string, rebuilds []*Instr) bool {
	for _, x := range u.uses[v] {
		if x.in == nil || x.k == 0 || !slices.Contains(rebuilds, x.in) || x.in.Fields[x.k-1] != n {
			return false
		}
	}
	return true
}

// unchanged reports whether the take's result r of field n goes, itself or
// through copies of it used nowhere else, into field n of every rebuild
// and nowhere else.
func (u *takeUseMap) unchanged(r int, n string, rebuilds []*Instr) bool {
	via := map[int]bool{r: true}
	for _, x := range u.uses[r] {
		switch {
		case x.in != nil && slices.Contains(rebuilds, x.in):
			if x.k == 0 || x.in.Fields[x.k-1] != n {
				return false
			}
		case x.in != nil && (x.in.Op == ICopy || x.in.Op == IMove) && len(x.in.T) == 1 &&
			u.defs[x.in.T[0]] == 1 && u.fills(x.in.T[0], n, rebuilds):
			via[x.in.T[0]] = true
		default:
			return false
		}
	}
	for _, rb := range rebuilds {
		k := slices.Index(rb.Fields, n)
		if k < 0 || !via[rb.Args[k+1].V] {
			return false
		}
	}
	return true
}

// plainCtorOf is ctorFor's description of a plain constructor call.
func (b *fbuild) plainCtorOf(in *Instr) *simpleCtor {
	sc, tmpl := b.ctorFor(in)
	if tmpl {
		return nil
	}
	return sc
}

// insertBefore puts in right before at in its block.
func insertBefore(f *Func, at, in *Instr) {
	for _, bb := range f.Blocks {
		for i, x := range bb.Instrs {
			if x == at {
				bb.Instrs = append(bb.Instrs[:i], append([]*Instr{in}, bb.Instrs[i:]...)...)
				return
			}
		}
	}
}

// blockOrder is f's blocks in reverse postorder over normal and panic
// edges from the entry.
func blockOrder(f *Func) []int {
	nb := len(f.Blocks)
	seen := make([]bool, nb)
	var post []int
	var visit func(bi int)
	visit = func(bi int) {
		if bi < 0 || bi >= nb || seen[bi] {
			return
		}
		seen[bi] = true
		bb := f.Blocks[bi]
		for _, in := range bb.Instrs {
			if in.Raise {
				visit(in.PB)
			}
		}
		for _, s := range bb.Succs() {
			visit(s)
		}
		post = append(post, bi)
	}
	visit(0)
	for i, j := 0, len(post)-1; i < j; i, j = i+1, j-1 {
		post[i], post[j] = post[j], post[i]
	}
	return post
}
