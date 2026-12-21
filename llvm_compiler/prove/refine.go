package prove

import "math/big"

// Binding is one visible binding: its declared type and what is known of it.
type Binding struct {
	X  string
	Ty *Ty
	V  *AVal
}

// AState holds the visible bindings, innermost LAST (Proof.lean keeps them
// innermost first; `outer n` is then a prefix here). States are immutable:
// every update copies.
type AState []Binding

func (st AState) lookup(x string) (Binding, bool) {
	for i := len(st) - 1; i >= 0; i-- {
		if st[i].X == x {
			return st[i], true
		}
	}
	return Binding{}, false
}

func (st AState) get(x string) *AVal {
	if b, ok := st.lookup(x); ok {
		return b.V
	}
	return aTop
}

func (st AState) tyOf(x string) (*Ty, bool) {
	b, ok := st.lookup(x)
	return b.Ty, ok
}

// set updates every binding named x (Proof.lean `AState.set` maps the whole
// list, shadowed bindings included).
func (st AState) set(x string, v *AVal) AState {
	out := make(AState, len(st))
	for i, b := range st {
		if b.X == x {
			b.V = v
		}
		out[i] = b
	}
	return out
}

func (st AState) push(x string, t *Ty, v *AVal) AState {
	out := make(AState, len(st), len(st)+1)
	copy(out, st)
	return append(out, Binding{x, t, v})
}

// outer keeps the outer n bindings.
func (st AState) outer(n int) AState {
	if n >= len(st) {
		return st
	}
	return st[:n:n]
}

func (a AState) join(b AState) AState {
	n := len(a)
	if len(b) < n {
		n = len(b)
	}
	// Proof.lean zips innermost first; the states joined always have the same
	// shape, so aligning on the outermost binding is the same pairing.
	out := make(AState, n)
	for i := 0; i < n; i++ {
		out[i] = Binding{a[i].X, a[i].Ty, a[i].V.join(b[i].V)}
	}
	return out
}

// joinOpt joins two optional states (nil = no state: unreachable).
// refineAlts: Lean `refineAlts` (finding #1328), the states reached where c, read through
// expandC1 at each operand of not/and/or, is b, one per way or/and can take that value,
// none joined with another.
func refineAlts(p *Program, st AState, c *Expr, b bool) []AState {
	if c.K == EPrim {
		if isPrim(c, "not", 1) {
			return refineAlts(p, st, c.Args[0], !b)
		}
		if len(c.Args) == 2 && (c.Op.Op == "and" || c.Op.Op == "or") {
			l, r := c.Args[0], c.Args[1]
			// the operand reading `first` takes: and/true and or/false run both operands
			// in turn; and/false and or/true stop at the first operand or run both
			seq := func(sts []AState, e *Expr, v bool) []AState {
				var out []AState
				for _, s := range sts {
					out = append(out, refineAlts(p, s, e, v)...)
				}
				return out
			}
			switch {
			case c.Op.Op == "and" && b:
				return seq(refineAlts(p, st, l, true), r, true)
			case c.Op.Op == "and":
				return append(refineAlts(p, st, l, false), seq(refineAlts(p, st, l, true), r, false)...)
			case c.Op.Op == "or" && b:
				return append(refineAlts(p, st, l, true), seq(refineAlts(p, st, l, false), r, true)...)
			default:
				return seq(refineAlts(p, st, l, false), r, false)
			}
		}
	}
	if s, ok := refine(st, expandC1(p, c), b); ok {
		return []AState{s}
	}
	return nil
}

func joinOpt(a, b AState, aok, bok bool) (AState, bool) {
	switch {
	case !aok:
		return b, bok
	case !bok:
		return a, aok
	}
	return a.join(b), true
}

func contains(xs []string, x string) bool {
	for _, y := range xs {
		if y == x {
			return true
		}
	}
	return false
}

// havoc forgets what is known of xs: back to their declared ranges.
func (st AState) havoc(xs []string) AState {
	out := make(AState, len(st))
	for i, b := range st {
		if contains(xs, b.X) {
			b.V = topOf(b.Ty)
		}
		out[i] = b
	}
	return out
}

// forget forgets everything known of xs (top: not even the declared range).
func (st AState) forget(xs []string) AState {
	out := make(AState, len(st))
	for i, b := range st {
		if contains(xs, b.X) {
			b.V = aTop
		}
		out[i] = b
	}
	return out
}

func (a *AVal) known() (bool, bool) {
	if a.K == ABool {
		return a.B, true
	}
	return false, false
}

// itv is the integer view of an abstract value.
func (a *AVal) itv() Itv {
	if a.K == ANum {
		return a.I
	}
	return itvTop
}

// keys of a float known by its keys; nothing for anything else.
func (a *AVal) keys() Itv {
	if a.K == AFlt {
		return Itv{a.Lo, a.Hi}
	}
	return itvTop
}

func isPrim(e *Expr, op string, n int) bool {
	return e.K == EPrim && e.Op.Op == op && len(e.Args) == n
}

// rangeCountLength is the length of the range start..end as peval sees it:
// the interval of end - start + 1, exact when the two differ by a constant,
// and never below zero.
func rangeCountLength(st AState, start, end *Expr) Itv {
	length := peval(st, end).itv().sub(peval(st, start).itv()).add(ptI(1))
	if lo, lok := linOf(nil, start); lok {
		if hi, hok := linOf(nil, end); hok {
			delta := hi.sub(lo).norm()
			if len(delta.Ts) == 0 {
				length = pt(add(delta.C, bi(1)))
			}
		}
	}
	if length.Lo == nil || length.Lo.Sign() < 0 {
		length.Lo = bi(0)
	}
	if length.Hi != nil {
		length.Hi = maxI(bi(0), length.Hi)
	}
	return length
}

// pevalFloatArith evaluates two floats known by their keys under + - * /:
// a condition over `x * 1e-300` or `x / u` is decided by the keys. It
// returns nil when e is not such an expression.
func pevalFloatArith(st AState, e *Expr) *AVal {
	switch e.Op.Op {
	case "add", "sub", "mul", "quot":
		if len(e.Args) == 2 {
			if a, b := peval(st, e.Args[0]), peval(st, e.Args[1]); a.K == AFlt && b.K == AFlt {
				return fltArith(e.Op.Op, a, b)
			}
		}
	}
	return nil
}

// peval is the pure part of abstract evaluation, used by path conditions.
func peval(st AState, e *Expr) *AVal {
	e = asInline(e)
	switch e.K {
	case EVal:
		return avalOf(e.V)
	case EVar:
		return st.get(e.X)
	case EOpaque:
		// proof mode: a constant is its initialiser, a conversion that
		// succeeds is its operand (in the same format)
		if (e.Inline || e.Conv && e.Scale == 0 && e.Ty != nil && e.Ty.K != TFloat) && len(e.Args) == 1 {
			return peval(st, e.Args[0])
		}
		// a typed opaque value (the result of a call of a function value, a
		// library operation) is in its declared type, as aexpr evaluates it
		// (finding #837: the increment `total + f(x)` of a counted loop)
		if e.Typed && e.Ty != nil && e.Ob == "" && !e.Conv && !e.Inline {
			return topOf(e.Ty)
		}
	case EPrim:
		if r := pevalFloatArith(st, e); r != nil {
			return r
		}
		switch {
		case isPrim(e, "add", 2):
			return anum(peval(st, e.Args[0]).itv().add(peval(st, e.Args[1]).itv()))
		case isPrim(e, "sub", 2):
			return anum(peval(st, e.Args[0]).itv().sub(peval(st, e.Args[1]).itv()))
		case isPrim(e, "mul", 2):
			return anum(peval(st, e.Args[0]).itv().mul(peval(st, e.Args[1]).itv()))
		case isPrim(e, "neg", 1):
			return anum(peval(st, e.Args[0]).itv().neg())
		case isPrim(e, "ipow", 2):
			// an evaluation that succeeds has a non-negative exponent (Lean
			// `peval`, finding #991)
			ei := peval(st, e.Args[1]).itv()
			m := bi(0)
			if ei.Lo != nil && ei.Lo.Sign() > 0 {
				m = ei.Lo
			}
			return anum(ipowItv(peval(st, e.Args[0]).itv(), m, ei.Hi))
		case isPrim(e, "quot", 2) && e.Args[1].K == EVal && e.Args[1].V.K == VInt:
			// the Euclidean quotient by a positive literal (Lean `peval`,
			// finding #996)
			c := e.Args[1].V.N
			if c.Sign() <= 0 {
				return aTop
			}
			ai := peval(st, e.Args[0]).itv()
			if ai.Lo == nil || ai.Hi == nil {
				return aTop
			}
			return anum(rng(ediv(ai.Lo, c), ediv(ai.Hi, c)))
		case isPrim(e, "rem", 2):
			// the Euclidean remainder of two integers known exactly (Lean
			// `peval`, finding #996)
			ai, bi_ := peval(st, e.Args[0]).itv(), peval(st, e.Args[1]).itv()
			if ai.Lo != nil && ai.Hi != nil && bi_.Lo != nil && bi_.Hi != nil &&
				ai.Lo.Cmp(ai.Hi) == 0 && bi_.Lo.Cmp(bi_.Hi) == 0 && bi_.Lo.Sign() != 0 {
				r := new(big.Int).Mod(ai.Lo, bi_.Lo) // Euclidean: 0 <= r < |b|
				return anum(rng(r, r))
			}
			return aTop
		case isPrim(e, "count", 1), isPrim(e, "checkedAtCount", 2):
			a := peval(st, e.Args[len(e.Args)-1])
			if a.K == AColl || a.K == ADict {
				return anum(a.I)
			}
			return anum(itvLen)
		case isPrim(e, "mapAt", 2):
			if a := peval(st, e.Args[0]); a.K == ADict {
				return a.Val
			}
		case isPrim(e, "index", 2):
			if a := peval(st, e.Args[0]); a.K == AColl {
				return a.Elem
			}
		case isPrim(e, "atRangeCount", 3):
			return anum(rangeCountLength(st, e.Args[1], e.Args[2]))
		case isPrim(e, "not", 1):
			// `not` of a Boolean known exactly (Lean `peval`, finding #1329)
			if a := peval(st, e.Args[0]); a.K == ABool {
				return abool(!a.B)
			}
			return aTop
		case isPrim(e, "and", 2), isPrim(e, "or", 2):
			// `and` / `or` over Booleans known exactly; an operand known as FALSE (TRUE for
			// `or`) decides either way, since the operator stops at the first operand that
			// does (R-09-SHORT-1; Lean `peval`, finding #1329)
			a, b := peval(st, e.Args[0]), peval(st, e.Args[1])
			dec := e.Op.Op == "or" // the value that decides the operator
			if (a.K == ABool && a.B == dec) || (b.K == ABool && b.B == dec) {
				return abool(dec)
			}
			if a.K == ABool && b.K == ABool {
				return abool(!dec)
			}
			return aTop
		}
	case EField:
		// a field of a record: what the record's abstraction knows of it
		// (fields are immutable, R-07-IMMUT-1; Lean `peval`, #803)
		if r := peval(st, e.E); r.K == ARecord {
			if v, ok := fieldLookup(r.Fields, e.X); ok {
				return v
			}
		}
		return aTop
	}
	return aTop
}

// narrowTo narrows the integer known of a variable, a number field of a
// record variable, or a variable's collection length, to i; ok is false when
// that is empty (infeasible).
func narrowTo(st AState, e *Expr, i Itv) (AState, bool) {
	// e * k or k * e, k a positive literal: e lies in i divided by k, its
	// ends rounded inward (Lean `narrowTo`, finding #996)
	if isPrim(e, "mul", 2) {
		isInt := func(x *Expr) bool { return x.K == EVal && x.V.K == VInt }
		if k := e.Args[1]; isInt(k) {
			if k.V.N.Sign() > 0 {
				return narrowTo1(st, e.Args[0], i.divBy(k.V.N))
			}
			return narrowTo1(st, e, i)
		}
		if k := e.Args[0]; isInt(k) && k.V.N.Sign() > 0 {
			return narrowTo1(st, e.Args[1], i.divBy(k.V.N))
		}
	}
	return narrowTo1(st, e, i)
}

// narrowTo1: narrowTo without the product rule (Lean `narrowTo1`).
func narrowTo1(st AState, e *Expr, i Itv) (AState, bool) {
	switch {
	case e.K == EVar:
		v := st.get(e.X)
		if v.K == ANum {
			k := v.I.meet(i)
			if k.isEmpty() {
				return nil, false
			}
			return st.set(e.X, anum(k)), true
		}
		if v.K == AOfTy && v.Ty != nil && v.Ty.K == TIntegral {
			k := itvTop.meet(i)
			if k.isEmpty() {
				return nil, false
			}
			return st.set(e.X, anum(k)), true
		}
		return st, true
	case isPrim(e, "count", 1) && e.Args[0].K == EVar:
		x := e.Args[0].X
		v := st.get(x)
		switch v.K {
		case AColl:
			k := v.I.meet(i)
			if k.isEmpty() {
				return nil, false
			}
			return st.set(x, acoll(k, v.Elem)), true
		case ADict:
			k := v.I.meet(i)
			if k.isEmpty() {
				return nil, false
			}
			return st.set(x, adictK(k, v.Key, v.Val, v.Keys)), true
		}
		return st, true
	case isPrim(e, "count", 1) && e.Args[0].K == EField:
		if peval(st, e).itv().meet(i).isEmpty() {
			return nil, false
		}
		var path []string
		root := e.Args[0]
		for root.K == EField {
			path = append(path, root.X)
			root = root.E
		}
		if root.K == EVar {
			v, feasible := narrowCollectionPath(st.get(root.X), path, i)
			if !feasible {
				return nil, false
			}
			return st.set(root.X, v), true
		}
		return st, true
	case e.K == EField && e.E.K == EVar:
		// a number field of a record variable (Lean `narrowTo`, #803)
		x := e.E.X
		v := st.get(x)
		if v.K == ARecord {
			if fv, ok := fieldLookup(v.Fields, e.X); ok && fv.K == ANum {
				k := fv.I.meet(i)
				if k.isEmpty() {
					return nil, false
				}
				return st.set(x, &AVal{K: ARecord, Fields: setFieldAV(v.Fields, e.X, anum(k))}), true
			}
		}
		return st, true
	}
	if peval(st, e).itv().meet(i).isEmpty() {
		return nil, false
	}
	return st, true
}

// narrowCollectionPath rebuilds the record along a field path, innermost field first.
func narrowCollectionPath(v *AVal, path []string, i Itv) (*AVal, bool) {
	if len(path) == 0 {
		if v.K != AColl && v.K != ADict {
			return v, true
		}
		k := v.I.meet(i)
		if k.isEmpty() {
			return nil, false
		}
		narrowed := *v
		narrowed.I = k
		return &narrowed, true
	}
	if v.K != ARecord {
		return v, true
	}
	f := path[len(path)-1]
	field, ok := fieldLookup(v.Fields, f)
	if !ok {
		return v, true
	}
	updated, feasible := narrowCollectionPath(field, path[:len(path)-1], i)
	if !feasible {
		return nil, false
	}
	return &AVal{K: ARecord, Fields: setFieldAV(v.Fields, f, updated)}, true
}

// divBy: the integers x with k * x in i, k > 0 (Lean `Itv.divBy`).
func (i Itv) divBy(k *big.Int) Itv {
	var out Itv
	if i.Lo != nil {
		// ceil(lo / k) = -floor(-lo / k)
		q := new(big.Int)
		q.Div(new(big.Int).Neg(i.Lo), k) // Euclidean division, floor for k > 0
		out.Lo = q.Neg(q)
	}
	if i.Hi != nil {
		out.Hi = new(big.Int).Div(i.Hi, k)
	}
	return out
}

func keyLo(l, a *big.Int) *big.Int {
	if a != nil {
		return maxI(l, a)
	}
	return l
}

func keyHi(h, b *big.Int) *big.Int {
	if b != nil {
		return minI(h, b)
	}
	return h
}

// narrowKey narrows the keys of a float variable to i.
func narrowKey(st AState, e *Expr, i Itv) (AState, bool) {
	if e.K != EVar {
		// a float expression whose keys miss i cannot satisfy it: the
		// assumption is infeasible (`out * 1e-300 <= inp` over ranges that
		// keep the left below the right is proven, not unknown)
		if v := peval(st, e); v.K == AFlt {
			if hi, lo := keyHi(v.Hi, i.Hi), keyLo(v.Lo, i.Lo); hi.Cmp(lo) < 0 {
				return nil, false
			}
		}
		return st, true
	}
	v := st.get(e.X)
	if v.K != AFlt {
		return st, true
	}
	lo, hi := keyLo(v.Lo, i.Lo), keyHi(v.Hi, i.Hi)
	if hi.Cmp(lo) < 0 {
		return nil, false
	}
	return st.set(e.X, aflt(v.Single, lo, hi)), true
}

// pinned: is e known to be exactly k?
func pinned(st AState, e *Expr, k *big.Int) bool {
	i := peval(st, e).itv()
	return i.Lo != nil && i.Hi != nil && i.Lo.Cmp(k) == 0 && i.Hi.Cmp(k) == 0
}

// exclude narrows a variable known to differ from the single value i.
func exclude(st AState, e *Expr, i Itv) (AState, bool) {
	if i.Lo == nil || i.Hi == nil {
		return st, true
	}
	k := i.Lo
	if e.K == EVar {
		if k.Cmp(i.Hi) != 0 {
			return st, true
		}
		v := st.get(e.X)
		if v.K != ANum {
			return st, true
		}
		j := v.I
		if j.Lo != nil && j.Lo.Cmp(k) == 0 {
			j = Itv{add(k, bi(1)), j.Hi}
		}
		if j.Hi != nil && j.Hi.Cmp(k) == 0 {
			j = Itv{j.Lo, sub(k, bi(1))}
		}
		if j.isEmpty() {
			return nil, false
		}
		return st.set(e.X, anum(j)), true
	}
	if isPrim(e, "count", 1) && e.Args[0].K == EVar {
		// count(x) <> k: the length of a variable's collection excludes an
		// end of its interval (Lean `exclude`, finding #907 item 5)
		if k.Cmp(i.Hi) != 0 {
			return st, true
		}
		x := e.Args[0].X
		v := st.get(x)
		adjust := func(j Itv) Itv {
			if j.Lo != nil && j.Lo.Cmp(k) == 0 {
				j = Itv{add(k, bi(1)), j.Hi}
			}
			if j.Hi != nil && j.Hi.Cmp(k) == 0 {
				j = Itv{j.Lo, sub(k, bi(1))}
			}
			return j
		}
		switch v.K {
		case AColl:
			j := adjust(v.I)
			if j.isEmpty() {
				return nil, false
			}
			return st.set(x, acoll(j, v.Elem)), true
		case ADict:
			j := adjust(v.I)
			if j.isEmpty() {
				return nil, false
			}
			return st.set(x, adictK(j, v.Key, v.Val, v.Keys)), true
		}
		if pinned(st, e, k) {
			return nil, false
		}
		return st, true
	}
	if k.Cmp(i.Hi) == 0 && pinned(st, e, k) {
		return nil, false
	}
	return st, true
}

// refineNone: `l == r` is `same`, where one side is the literal NONE and
// the other a variable: the variable is NONE (same) or present (`x?`,
// R-08-CHECK-1); the path is infeasible if it is known to be the other
// (Proof.lean refineNone).
func refineNone(st AState, l, r *Expr, same bool) (AState, bool) {
	isNone := func(e *Expr) bool { return e.K == EVal && e.V != nil && e.V.K == VNone }
	switch {
	case l.K == EVar && isNone(r):
		return noneVar(st, l.X, same)
	case isNone(l) && r.K == EVar:
		return noneVar(st, r.X, same)
	}
	return st, true
}

func noneVar(st AState, x string, same bool) (AState, bool) {
	v := st.get(x)
	switch {
	case v.K == APresent && same:
		return nil, false
	case v.K == AOpt && same:
		return st.set(x, aopt(aBot)), true
	case v.K == AOpt && !same:
		if v.Elem.K == ABot {
			return nil, false
		}
		return st.set(x, apresent(v.Elem)), true
	}
	return st, true
}

// exact: the one value an abstract value admits, when known exactly: a
// Boolean (finding #460) or an enumeration literal (finding #971); Proof.lean
// AVal.exact.
func (a *AVal) exact() bool { return a.K == ABool || a.K == ALit }

// sameExact: two exactly known abstract values admit the same value.
func sameExact(a, c *AVal) bool {
	if a.K != c.K {
		return false
	}
	if a.K == ABool {
		return a.B == c.B
	}
	return a.Tag == c.Tag && a.Ord == c.Ord
}

// mkLits: Lean `mkLits`, an enumeration value known as the literals at ords, the single
// one (ALit), or none.
func mkLits(nm string, ords []int) (*AVal, bool) {
	switch len(ords) {
	case 0:
		return nil, false
	case 1:
		return alit(nm, ords[0]), true
	}
	return &AVal{K: ALits, Tag: nm, Ords: ords}, true
}

func containsOrd(os []int, c int) bool {
	for _, o := range os {
		if o == c {
			return true
		}
	}
	return false
}

// narrowExact: Lean `narrowExact`, what a variable (or a field of a record variable) known as
// cur is known as once it compared same (equal, or unequal) to the value known exactly as rav
// (findings #460, #971, #1329): equal, it is known as rav (none when cur excludes it); unequal to
// an enumeration literal, it is known as the literals of its enumeration (or of its ALits) but
// that one (none when none is left).
func narrowExact(rav *AVal, same bool, cur *AVal) (*AVal, bool) {
	if rav.K == ALit {
		nm, c := rav.Tag, rav.Ord
		if same {
			if cur.K == ALits && !(cur.Tag == nm && containsOrd(cur.Ords, c)) {
				return nil, false
			}
			return rav, true
		}
		var base []int
		switch {
		case cur.K == AOfTy && cur.Ty != nil && cur.Ty.K == TEnum && cur.Ty.Name == nm:
			base = append(base, cur.Ty.enumOrds()...)
		case cur.K == ALits && cur.Tag == nm:
			base = cur.Ords
		default:
			return cur, true
		}
		var out []int
		for _, o := range base {
			if o != c {
				out = append(out, o)
			}
		}
		return mkLits(nm, out)
	}
	if same {
		return rav, true
	}
	return cur, true
}

// updPath: Lean `updPath`, a variable, or a field of a record variable (fields are immutable,
// R-07-IMMUT-1), known as f of what the state knows of it (ok false: no value is possible);
// any other expression keeps the state.
func updPath(st AState, e *Expr, f func(*AVal) (*AVal, bool)) (AState, bool) {
	switch {
	case e.K == EVar:
		a, ok := f(st.get(e.X))
		if !ok {
			return nil, false
		}
		return st.set(e.X, a), true
	case e.K == EField && e.E.K == EVar:
		rv := st.get(e.E.X)
		if rv.K != ARecord {
			return st, true
		}
		cur := aTop
		if v, ok := fieldLookup(rv.Fields, e.X); ok {
			cur = v
		}
		a, ok := f(cur)
		if !ok {
			return nil, false
		}
		return st.set(e.E.X, &AVal{K: ARecord, Fields: setFieldAV(rv.Fields, e.X, a)}), true
	}
	return st, true
}

// refineBoolEq: `l == r` is `same`, for values known exactly (Booleans,
// enumeration literals): two known sides decide it, and a variable equal to a
// known side is known as it, or as its type's other literals (Lean `refineBoolEq`).
func refineBoolEq(st AState, l, r *Expr, same bool) (AState, bool) {
	pa, pc := peval(st, l), peval(st, r)
	ka, kc := pa.exact(), pc.exact()
	switch {
	case ka && kc:
		return st, sameExact(pa, pc) == same
	case !ka && kc:
		return updPath(st, l, func(cur *AVal) (*AVal, bool) { return narrowExact(pc, same, cur) })
	case ka && !kc:
		return updPath(st, r, func(cur *AVal) (*AVal, bool) { return narrowExact(pa, same, cur) })
	}
	return st, true
}

// ordLess: `l < r` (strict) or `l <= r` of two literals of one enumeration
// known exactly is decided by their ordinals (Lean `ordLess`, finding #995).
func ordLess(st AState, l, r *Expr, strict bool) bool {
	pa, pc := peval(st, l), peval(st, r)
	if pa.K != ALit || pc.K != ALit || pa.Tag != pc.Tag {
		return true
	}
	if strict {
		return pa.Ord < pc.Ord
	}
	return pa.Ord <= pc.Ord
}

func below(i Itv, strict bool) Itv {
	if i.Hi == nil {
		return itvTop
	}
	if strict {
		return Itv{nil, sub(i.Hi, bi(1))}
	}
	return Itv{nil, i.Hi}
}

func above(i Itv, strict bool) Itv {
	if i.Lo == nil {
		return itvTop
	}
	if strict {
		return Itv{add(i.Lo, bi(1)), nil}
	}
	return Itv{i.Lo, nil}
}

// narrowLess: `l < r` (strict) or `l <= r`.
func narrowLess(st AState, l, r *Expr, strict bool) (AState, bool) {
	if !ordLess(st, l, r, strict) {
		return nil, false
	}
	st, ok := narrowTo(st, l, below(peval(st, r).itv(), strict))
	if !ok {
		return nil, false
	}
	st, ok = narrowTo(st, r, above(peval(st, l).itv(), strict))
	if !ok {
		return nil, false
	}
	st, ok = narrowKey(st, l, below(peval(st, r).keys(), strict))
	if !ok {
		return nil, false
	}
	return narrowKey(st, r, above(peval(st, l).keys(), strict))
}

// refine assumes c evaluates to b; ok is false when that cannot happen.
func refine(st AState, c *Expr, b bool) (AState, bool) {
	c = asInline(c)
	switch c.K {
	case EVal:
		if c.V.K == VBool {
			return st, c.V.B == b
		}
		return st, true
	case EVar:
		v := st.get(c.X)
		if v.K == ABool {
			return st, v.B == b
		}
		return st.set(c.X, abool(b)), true
	case EField:
		// a Boolean field of a record variable as a condition (Lean `refine`,
		// finding #1329): known to be b on this path, infeasible if known !b
		if c.E.K == EVar {
			if rv := st.get(c.E.X); rv.K == ARecord {
				if fv, ok := fieldLookup(rv.Fields, c.X); ok && fv.K == ABool {
					return st, fv.B == b
				}
				return st.set(c.E.X, &AVal{K: ARecord, Fields: setFieldAV(rv.Fields, c.X, abool(b))}), true
			}
		}
	case EOpaque:
		// proof mode: a Boolean constant is its initialiser
		if e := c; e.Inline && len(e.Args) == 1 {
			return refine(st, e.Args[0], b)
		}
	case EPrim:
		if isPrim(c, "not", 1) {
			return refine(st, c.Args[0], !b)
		}
		if len(c.Args) != 2 {
			return st, true
		}
		l, r := c.Args[0], c.Args[1]
		switch c.Op.Op {
		case "and":
			if b {
				s1, ok := refine(st, l, true)
				if !ok {
					return nil, false
				}
				return refine(s1, r, true)
			}
			s1, ok1 := refine(st, l, false)
			s2, ok2 := refine(st, l, true)
			if ok2 {
				s2, ok2 = refine(s2, r, false)
			}
			return joinOpt(s1, s2, ok1, ok2)
		case "or":
			if b {
				s1, ok1 := refine(st, l, true)
				s2, ok2 := refine(st, l, false)
				if ok2 {
					s2, ok2 = refine(s2, r, true)
				}
				return joinOpt(s1, s2, ok1, ok2)
			}
			s1, ok := refine(st, l, false)
			if !ok {
				return nil, false
			}
			return refine(s1, r, false)
		case "lt":
			if b {
				return narrowLess(st, l, r, true)
			}
			return narrowLess(st, r, l, false)
		case "le":
			if b {
				return narrowLess(st, l, r, false)
			}
			return narrowLess(st, r, l, true)
		case "eq", "ne":
			if (c.Op.Op == "eq") == b {
				s, ok := refineBoolEq(st, l, r, true)
				if !ok {
					return nil, false
				}
				s, ok = refineNone(s, l, r, true)
				if !ok {
					return nil, false
				}
				s, ok = narrowTo(s, l, peval(s, r).itv())
				if !ok {
					return nil, false
				}
				return narrowTo(s, r, peval(s, l).itv())
			}
			s, ok := refineBoolEq(st, l, r, false)
			if !ok {
				return nil, false
			}
			s, ok = refineNone(s, l, r, false)
			if !ok {
				return nil, false
			}
			s, ok = exclude(s, l, peval(s, r).itv())
			if !ok {
				return nil, false
			}
			return exclude(s, r, peval(s, l).itv())
		}
	}
	return st, true
}

// proven: assuming c false is infeasible.
func proven(st AState, c *Expr) bool {
	_, ok := refine(st, c, false)
	return !ok
}

func assumeAll(st AState, cs []*Expr) (AState, bool) {
	for _, c := range cs {
		var ok bool
		st, ok = refine(st, c, true)
		if !ok {
			return nil, false
		}
	}
	return st, true
}
