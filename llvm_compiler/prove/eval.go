package prove

import (
	"math/big"
	"strings"
)

// Pure calls evaluated at analysis time (Lean `Proof.runRet`, `argEval`,
// `callVal`, `callVals`, `retKnown`; finding #814 (b)(ii), (b)(iii)).
//
// A call of a pure function on known values is run with the fuel and stack
// headroom evalFuel. The evaluator mirrors Lean `callFn` / `evalExpr` /
// `execBlock` / `execStmt` fuel for fuel on the forms it models (values,
// variables, integer and Boolean primitives, records, field reads, calls,
// declarations, assignments, `if`, `return`, a proof-mode conversion of an
// integer) and gives up on every other form, so a value it returns is the
// value Lean's run returns: a call atom then reads that value's number in
// every frame (Lean `EnsAtom.callVals_holds`).

// evalFuel is Lean `Proof.evalFuel`.
const evalFuel = 64

type evBind struct {
	name string
	ty   *Ty // nil: read-only
	v    *Val
}

type evalSt struct {
	p     *Program
	env   []evBind
	stack int
}

// evRet is a `return` in flight.
type evRet struct{ v *Val }

func (s *evalSt) lookup(x string) *evBind {
	for i := len(s.env) - 1; i >= 0; i-- {
		if s.env[i].name == x {
			return &s.env[i]
		}
	}
	return nil
}

// runRet: Lean `runRet`, the value a call of g on vs returns at analysis time.
func runRet(p *Program, g string, vs []*Val) (*Val, bool) {
	fn := p.fn(g)
	if fn == nil {
		return nil, false
	}
	s := &evalSt{p: p, stack: evalFuel}
	v, ok := s.callFn(evalFuel, fn, vs)
	if !ok || v == nil {
		return nil, false
	}
	return v, true
}

func (s *evalSt) callFn(n int, fn *Fn, vs []*Val) (*Val, bool) {
	if n == 0 || len(fn.Params) != len(vs) || s.stack == 0 {
		return nil, false
	}
	n--
	for _, q := range fn.Params {
		if q.Mutable {
			return nil, false
		}
	}
	saved, savedStack := s.env, s.stack
	s.env, s.stack = nil, s.stack-1
	defer func() { s.env, s.stack = saved, savedStack }()
	for i, q := range fn.Params {
		v, ok := conformV(q.Ty, vs[i])
		if !ok {
			return nil, false
		}
		s.env = append(s.env, evBind{q.Name, q.Ty, v}, evBind{q.Name + "'old", nil, v})
	}
	for _, c := range fn.Require {
		if b, ok := s.evalBool(n, c); !ok || !b {
			return nil, false
		}
	}
	r, done, ok := s.execBlock(n, fn.Body)
	if !ok || !done || fn.Result == nil {
		return nil, false
	}
	v, ok := conformV(fn.Result, r.v)
	if !ok {
		return nil, false
	}
	s.env = append(s.env, evBind{"result", nil, v})
	for _, c := range fn.Ensure {
		if b, ok := s.evalBool(n, c); !ok || !b {
			return nil, false
		}
	}
	return v, true
}

func (s *evalSt) evalBool(n int, e *Expr) (bool, bool) {
	v, ok := s.evalExpr(n, e)
	if !ok || v.K != VBool {
		return false, false
	}
	return v.B, true
}

// execBlock: done reports a `return`, with its value.
func (s *evalSt) execBlock(n int, ss []*Stmt) (evRet, bool, bool) {
	if n == 0 {
		return evRet{}, false, false
	}
	for _, st := range ss {
		n--
		r, done, ok := s.execStmt(n, st)
		if !ok || done {
			return r, done, ok
		}
		if n == 0 {
			// Lean execBlock 0 on the rest: fuel, even for no statement
			return evRet{}, false, false
		}
	}
	return evRet{}, false, true
}

func (s *evalSt) scoped(n int, ss []*Stmt) (evRet, bool, bool) {
	k := len(s.env)
	r, done, ok := s.execBlock(n, ss)
	s.env = s.env[:k]
	return r, done, ok
}

func (s *evalSt) execStmt(n int, st *Stmt) (evRet, bool, bool) {
	if n == 0 {
		return evRet{}, false, false
	}
	n--
	switch st.K {
	case SDecl:
		v, ok := s.evalExpr(n, st.E)
		if !ok {
			return evRet{}, false, false
		}
		if v, ok = conformV(st.Ty, v); !ok {
			return evRet{}, false, false
		}
		s.env = append(s.env, evBind{st.X, st.Ty, v})
	case SAssign:
		b := s.lookup(st.X)
		if b == nil || b.ty == nil {
			return evRet{}, false, false
		}
		v, ok := s.evalExpr(n, st.E)
		if !ok {
			return evRet{}, false, false
		}
		if v, ok = conformV(b.ty, v); !ok {
			return evRet{}, false, false
		}
		b.v = v
	case SCond:
		c, ok := s.evalBool(n, st.E)
		if !ok {
			return evRet{}, false, false
		}
		if c {
			return s.scoped(n, st.Then)
		}
		return s.scoped(n, st.Else)
	case SRet:
		if st.E == nil {
			return evRet{}, false, false
		}
		v, ok := s.evalExpr(n, st.E)
		if !ok {
			return evRet{}, false, false
		}
		return evRet{v}, true, true
	default:
		return evRet{}, false, false
	}
	return evRet{}, false, true
}

func (s *evalSt) evalArgs(n int, as []*Expr) ([]*Val, bool) {
	var out []*Val
	for {
		if n == 0 {
			return nil, false
		}
		if len(as) == 0 {
			return out, true
		}
		n--
		v, ok := s.evalExpr(n, as[0])
		if !ok {
			return nil, false
		}
		out = append(out, v)
		as = as[1:]
	}
}

func intV(n *big.Int) *Val { return &Val{K: VInt, N: n} }
func boolV(b bool) *Val    { return &Val{K: VBool, B: b} }

func (s *evalSt) evalExpr(n int, e *Expr) (*Val, bool) {
	if n == 0 || e == nil {
		return nil, false
	}
	n--
	switch e.K {
	case EVal:
		if e.V == nil {
			return nil, false
		}
		switch e.V.K {
		case VInt:
			if e.V.N == nil {
				return nil, false
			}
			return e.V, true
		case VBool:
			return e.V, true
		}
		return nil, false
	case EVar:
		b := s.lookup(e.X)
		if b == nil || b.v == nil {
			return nil, false
		}
		return b.v, true
	case EPrim:
		switch e.Op.Op {
		case "and", "or":
			if len(e.Args) != 2 {
				return nil, false
			}
			a, ok := s.evalBool(n, e.Args[0])
			if !ok {
				return nil, false
			}
			if a == (e.Op.Op == "or") {
				return boolV(a), true
			}
			b, ok := s.evalBool(n, e.Args[1])
			if !ok {
				return nil, false
			}
			return boolV(b), true
		}
		vs, ok := s.evalArgs(n, e.Args)
		if !ok {
			return nil, false
		}
		return evalPrimV(e.Op.Op, vs)
	case ERecord:
		var fs []NamedVal
		m := n
		for _, f := range e.Fields {
			if m == 0 {
				return nil, false
			}
			m--
			v, ok := s.evalExpr(m, f.E)
			if !ok {
				return nil, false
			}
			fs = append(fs, NamedVal{f.Name, v})
		}
		if m == 0 {
			return nil, false
		}
		return &Val{K: VRecord, Name: e.Name, Fields: fs}, true
	case EField:
		r, ok := s.evalExpr(n, e.E)
		if !ok || r.K != VRecord {
			return nil, false
		}
		for _, f := range r.Fields {
			if f.Name == e.X {
				return f.V, true
			}
		}
		return nil, false
	case ECall:
		fn := s.p.fn(e.X)
		if fn == nil {
			return nil, false
		}
		vs, ok := s.evalArgs(n, e.Args)
		if !ok {
			return nil, false
		}
		return s.callFn(n, fn, vs)
	case EOpaque:
		// proof mode: an explicit conversion of an integer to an integer type
		// is the binding of the value to it (R-02-CONV-2)
		if !e.Conv || e.Scale != 0 || len(e.Args) != 1 || e.Ty == nil || (e.Ty.K != TRange && e.Ty.K != TIntegral) {
			return nil, false
		}
		v, ok := s.evalExpr(n, e.Args[0])
		if !ok || v.K != VInt {
			return nil, false
		}
		return conformV(e.Ty, v)
	}
	return nil, false
}

func evalPrimV(op string, vs []*Val) (*Val, bool) {
	ints := func(k int) bool {
		if len(vs) != k {
			return false
		}
		for _, v := range vs {
			if v.K != VInt || v.N == nil {
				return false
			}
		}
		return true
	}
	switch op {
	case "add", "sub", "mul":
		if !ints(2) {
			return nil, false
		}
		r := new(big.Int)
		switch op {
		case "add":
			r.Add(vs[0].N, vs[1].N)
		case "sub":
			r.Sub(vs[0].N, vs[1].N)
		default:
			r.Mul(vs[0].N, vs[1].N)
		}
		return intV(r), true
	case "neg":
		if !ints(1) {
			return nil, false
		}
		return intV(new(big.Int).Neg(vs[0].N)), true
	case "ipow":
		// `a ** k`, k known at run time (Lean `evalPrim .ipow`): the exact
		// power; a negative exponent is a RangeOverflow, no value
		if !ints(2) || vs[1].N.Sign() < 0 {
			return nil, false
		}
		return intV(new(big.Int).Exp(vs[0].N, vs[1].N, nil)), true
	case "le", "lt":
		if !ints(2) {
			return nil, false
		}
		c := vs[0].N.Cmp(vs[1].N)
		if op == "le" {
			return boolV(c <= 0), true
		}
		return boolV(c < 0), true
	case "not":
		if len(vs) != 1 || vs[0].K != VBool {
			return nil, false
		}
		return boolV(!vs[0].B), true
	}
	return nil, false
}

// conformV: Lean `conform` on the values the evaluator models: an integer to
// a range (no excluded values) or Integral, a Boolean, a record of such.
func conformV(t *Ty, v *Val) (*Val, bool) {
	if t == nil || v == nil {
		return nil, false
	}
	switch t.K {
	case TRange:
		if v.K != VInt || v.N == nil || t.Except || t.Lo == nil || t.Hi == nil {
			return nil, false
		}
		if v.N.Cmp(t.Lo) < 0 || v.N.Cmp(t.Hi) > 0 {
			return nil, false
		}
		return v, true
	case TIntegral:
		if v.K != VInt || v.N == nil {
			return nil, false
		}
		return v, true
	case TBoolean:
		if v.K != VBool {
			return nil, false
		}
		return v, true
	case TRecord:
		if v.K != VRecord || v.Name != t.Name || len(v.Fields) != len(t.Fields) {
			return nil, false
		}
		fs := make([]NamedVal, len(v.Fields))
		for i, f := range t.Fields {
			if v.Fields[i].Name != f.Name {
				return nil, false
			}
			w, ok := conformV(f.Ty, v.Fields[i].V)
			if !ok {
				return nil, false
			}
			fs[i] = NamedVal{f.Name, w}
		}
		return &Val{K: VRecord, Name: v.Name, Fields: fs}, true
	}
	return nil, false
}

// argEval: Lean `argEval`, an argument key's value at analysis time.
func argEval(p *Program, sigma map[string]*Val, y string) (*Val, bool) {
	if path, ok := projectedArg(y); ok {
		v := sigma[path[0]]
		for _, field := range path[1:] {
			if v == nil || v.K != VRecord {
				return nil, false
			}
			var fieldValue *Val
			for _, candidate := range v.Fields {
				if candidate.Name == field {
					fieldValue = candidate.V
					break
				}
			}
			v = fieldValue
		}
		return v, v != nil
	}
	if !isKey(y) {
		v, ok := sigma[y]
		return v, ok
	}
	switch {
	case strings.HasPrefix(y, "#c:"):
		g := y[3:]
		if !p.pureSet()[g] {
			return nil, false
		}
		return runRet(p, g, nil)
	case strings.HasPrefix(y, "#i:"):
		n, ok := new(big.Int).SetString(y[3:], 10)
		if !ok {
			return nil, false
		}
		return intV(n), true
	}
	return nil, false
}

// valNum: Lean `valNum` (`RelEval.atomNum`).
func valNum(v *Val) (*big.Int, bool) {
	switch v.K {
	case VBool:
		if v.B {
			return bi(1), true
		}
		return bi(0), true
	case VInt:
		return v.N, v.N != nil
	case VDec:
		return v.N, v.N != nil
	case VLit:
		return bi(int64(v.Ord)), true
	}
	return nil, false
}

// callNum: Lean `callNum`, the number a call atom reads when evaluated.
func callNum(p *Program, sigma map[string]*Val, a atom) (*big.Int, bool) {
	if !a.isCallA() || !p.pureSet()[a.X] {
		return nil, false
	}
	steps := a.steps()
	var vs []*Val
	for _, y := range steps[1:] {
		v, ok := argEval(p, sigma, y)
		if !ok {
			return nil, false
		}
		vs = append(vs, v)
	}
	r, ok := runRet(p, a.X, vs)
	if !ok {
		return nil, false
	}
	return valNum(r)
}

// eqLin: Lean `eqLin`, the facts l = 0.
func eqLin(l Lin) Facts { return Facts{l, l.scale(bi(-1))} }

type atomNum struct {
	a atom
	m *big.Int
}

// callVals: Lean `callVals`: a = m for each evaluated call atom of fs, and
// a - b = m - k for each two.
func callVals(p *Program, sigma map[string]*Val, fs Facts) Facts {
	var ks []atomNum
	for _, f := range fs {
		for _, t := range f.Ts {
			if m, ok := callNum(p, sigma, t.A); ok {
				ks = append(ks, atomNum{t.A, new(big.Int).Set(m)})
			}
		}
	}
	var out Facts
	for _, k := range ks {
		out = append(out, eqLin(linAtom(k.a).sub(linConst(k.m)))...)
	}
	for _, k := range ks {
		for _, j := range ks {
			out = append(out, eqLin(linAtom(k.a).sub(linAtom(j.a)).sub(linConst(new(big.Int).Sub(k.m, j.m))))...)
		}
	}
	return out
}

// retKnown: Lean `retKnown`, the value `return e` binds to t when e is a pure
// call on keys that runRet evaluates.
func retKnown(p *Program, t *Ty, e *Expr) (*Val, bool) {
	if p == nil || e == nil || e.K != ECall || !p.pureSet()[e.X] {
		return nil, false
	}
	var vs []*Val
	for _, a := range e.Args {
		if a.K == ECall && !p.pureSet()[a.X] {
			return nil, false
		}
		k, ok := argKey(p, a)
		if !ok || !isKey(argBase(k)) {
			return nil, false
		}
		v, ok := argEval(p, nil, k)
		if !ok {
			return nil, false
		}
		vs = append(vs, v)
	}
	w, ok := runRet(p, e.X, vs)
	if !ok {
		return nil, false
	}
	return conformV(t, w)
}
