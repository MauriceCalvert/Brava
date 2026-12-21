package prove

import "strings"

// The purity rule of a call atom (findings #814, #819; Lean `PureSet.lean`,
// `PureCall.pure_det`): a call of a function of pureSet(p) on variable
// arguments, whose result type is numeric, is an atom of the linear facts
// (`callAtom`). A pure function's require, ensure and body read and write its
// own frame only: every call names a pure function, no gateway, no call
// through a function value, no loan call, try or owner-table statement.
// Proof-mode-only constructs (EOpaque, SOpaque) and functions with no body
// here (`is external`, a signature) are impure; another package's function
// carries its body (proven there, not here) and is pure by it, or, read from
// that package's interface file, carries the verdict its interface records
// (Fn.Pure). Every definition mirrors its Lean namesake.

func pureE(P map[string]bool, e *Expr) bool {
	if e == nil {
		return false
	}
	switch e.K {
	case EVal, EVar:
		return true
	case EPrim:
		return pureA(P, e.Args)
	case ERecord:
		for _, f := range e.Fields {
			if !pureE(P, f.E) {
				return false
			}
		}
		return true
	case EField, EInject:
		return pureE(P, e.E)
	case ECall:
		return P[e.X] && pureA(P, e.Args)
	case EOpaque:
		// the compile-time value of a constant (R-12-CONST-1) is Lean `.val v`
		if e.ConstVal && len(e.Args) == 0 {
			return true
		}
		// a constant read is as pure as its initialiser (Lean `pureE`)
		if e.Inline && pureA(P, e.Args) {
			return true
		}
		// the trusted-base power is as pure as `**` (R-17-MATH-15)
		if e.Why == libPowWhy && pureA(P, e.Args) {
			return true
		}
		// the operations on a circle are as pure as their operands (R-02-MOD-3)
		if isModularWhy(e.Why) && pureA(P, e.Args) {
			return true
		}
		// an opaque conversion is impure: the binding form of a conversion
		// is the core's `decl x T e` (core bindingConversion), which Lean
		// `pureS` admits
		return false
	}
	return false
}

func pureA(P map[string]bool, as []*Expr) bool {
	for _, a := range as {
		if !pureE(P, a) {
			return false
		}
	}
	return true
}

func pureS(P map[string]bool, s *Stmt) bool {
	switch s.K {
	case SDecl, SAssign, SRet, SPanic:
		return pureE(P, s.E)
	case SCond:
		return pureE(P, s.E) && pureB(P, s.Then) && pureB(P, s.Else)
	case SCase:
		if !pureE(P, s.E) {
			return false
		}
		for _, a := range s.Arms {
			if !pureB(P, a.Body) {
				return false
			}
		}
		return true
	case SWhile:
		return pureE(P, s.E) && pureA(P, s.Invs) && pureB(P, s.Body)
	case SExit, SNext:
		return true
	}
	return false
}

func pureB(P map[string]bool, b []*Stmt) bool {
	for _, s := range b {
		if !pureS(P, s) {
			return false
		}
	}
	return true
}

// pureStep keeps the names of P whose function (the first of that name) is
// pure over P (Lean `pureStep`).
func pureStep(p *Program, P []string) []string {
	set := map[string]bool{}
	for _, f := range P {
		set[f] = true
	}
	var out []string
	for _, f := range P {
		fn := p.fn(f)
		if fn != nil && (!fn.External || len(fn.Body) > 0 || fn.Pure) && pureA(set, fn.Require) && pureA(set, fn.Ensure) && pureB(set, fn.Body) &&
			!lentHandle(fn) {
			out = append(out, f)
		}
	}
	return out
}

func sameNames(a, b []string) bool {
	if len(a) != len(b) {
		return false
	}
	for i := range a {
		if a[i] != b[i] {
			return false
		}
	}
	return true
}

// pureSet: run the bounded purity iteration until its names stop changing,
// as in Lean `pureSet`.
func (p *Program) pureSet() map[string]bool {
	if p.pure != nil {
		return p.pure
	}
	P := make([]string, len(p.Fns))
	for i, f := range p.Fns {
		P[i] = f.Name
	}
	set := map[string]bool{}
	// Reserve one final step to check that the last bounded result is fixed.
	for k := 0; k <= len(p.Fns)+1; k++ {
		next := pureStep(p, P)
		if sameNames(next, P) {
			for _, f := range P {
				set[f] = true
			}
			break
		}
		P = next
	}
	p.pure = set
	return set
}

// resNum: f returns a number (its result type is numeric, Lean `resNum`).
func resNum(p *Program, f string) bool {
	fn := p.fn(f)
	return fn != nil && numRen(fn.Result)
}

// callAtom: the atom of a call f(y1, …, yn) of a pure function with a numeric
// result on variables: "f.#call.y1….yn" (Lean `callAtom`, `(f, callF :: ys)`).
func callAtom(p *Program, e *Expr) (atom, bool) {
	if p == nil || !resNum(p, e.X) {
		return atom{}, false
	}
	return callAtomAny(p, e)
}

// resBool: f returns a Boolean (Lean `resBool`).
func resBool(p *Program, f string) bool {
	fn := p.fn(f)
	return fn != nil && fn.Result != nil && fn.Result.K == TBoolean
}

// callAtomB: the atom of a Boolean call f(y1, …, yn) of a pure function on
// variables, valued 1 for TRUE and 0 for FALSE (Lean `callAtomB`, #819).
func callAtomB(p *Program, e *Expr) (atom, bool) {
	if p == nil || e.K != ECall || !resBool(p, e.X) {
		return atom{}, false
	}
	return callAtomAny(p, e)
}

// confId: binding a value to t returns it unchanged (Lean `Ty.confId`,
// `conform_id`): every scalar but a float (binding normalises -0.0), and a
// list or a record of such types.
func confId(t *Ty) bool {
	if t == nil {
		return false
	}
	switch t.K {
	case TRange, TIntegral, TDecimal, TBoolean, TEnum, TPosition:
		return true
	case TList:
		return confId(t.Elem)
	case TRecord:
		for _, f := range t.Fields {
			if !confId(f.Ty) {
				return false
			}
		}
		return true
	}
	return false
}

func callAtomAny(p *Program, e *Expr) (atom, bool) {
	if !p.pureSet()[e.X] {
		return atom{}, false
	}
	path := "." + callF
	for _, a := range e.Args {
		k, ok := argKey(p, a)
		if !ok {
			return atom{}, false
		}
		path += "." + k
	}
	return atom{X: e.X, Path: path}, true
}

// argKey: the key of a call atom's argument (Lean `argV`, `argPure`, #814): a
// variable its name (a name that is no key, Lean `isKey`), a nullary call g()
// of a pure function "#c:g", an integer literal n "#i:n". A key holds no path
// separator.
func argKey(p *Program, a *Expr) (string, bool) {
	var k string
	switch {
	case a.K == EVar && !isKey(a.X):
		k = a.X
	case a.K == EField:
		path, ok := scalarArgPath(a)
		if !ok {
			return "", false
		}
		k = "#p:" + strings.Join(path, ":")
	case a.K == ECall && len(a.Args) == 0 && p.pureSet()[a.X]:
		k = "#c:" + a.X
	case a.K == EVal && a.V.K == VInt && a.V.N != nil:
		k = "#i:" + a.V.N.String()
	default:
		return "", false
	}
	if strings.Contains(k, ".") {
		return "", false
	}
	return k, true
}

// scalarArgPath reads a variable followed by one or more projections.
func scalarArgPath(e *Expr) ([]string, bool) {
	if e == nil || e.X == "" || strings.ContainsAny(e.X, ".:") || isKey(e.X) {
		return nil, false
	}
	switch e.K {
	case EVar:
		return []string{e.X}, true
	case EField:
		path, ok := scalarArgPath(e.E)
		if !ok {
			return nil, false
		}
		return append(path, e.X), true
	}
	return nil, false
}

func projectedArg(key string) ([]string, bool) {
	const prefix = "#p:"
	if !strings.HasPrefix(key, prefix) {
		return nil, false
	}
	path := strings.Split(key[len(prefix):], ":")
	if len(path) < 2 {
		return nil, false
	}
	for _, part := range path {
		if part == "" || strings.Contains(part, ".") || isKey(part) {
			return nil, false
		}
	}
	return path, true
}

func argBase(key string) string {
	if path, ok := projectedArg(key); ok {
		return path[0]
	}
	return key
}

func renamedArg(key, name string) string {
	if path, ok := projectedArg(key); ok {
		path[0] = name
		return "#p:" + strings.Join(path, ":")
	}
	return name
}

// isKey: a call atom argument key that is no variable (Lean `isKey`).
func isKey(y string) bool { return strings.HasPrefix(y, "#") }

// PureSet: the names of the program's functions in its pure set (pureSet).
// The driver records it in a unit's interface (`proof_pure`,
// R-12-MULTIFILE-9), so a consumer that reads the interface in place of the
// source sees the same verdict.
func (p *Program) PureSet() map[string]bool {
	return p.pureSet()
}

// lentHandle: fn has a `mutable` parameter whose type carries a handle (Lean
// `pureStep`: such a function is never pure).
func lentHandle(fn *Fn) bool {
	for _, q := range fn.Params {
		if q.Mutable && tyHasHandle(q.Ty) {
			return true
		}
	}
	return false
}

// tyHasHandle is Lean `Ty.hasHandle`: a handle, or a record, union, optional
// or collection with a handle inside.
func tyHasHandle(t *Ty) bool {
	if t == nil {
		return false
	}
	switch t.K {
	case THandle:
		return true
	case TRecord, TUnion:
		for _, f := range t.Fields {
			if tyHasHandle(f.Ty) {
				return true
			}
		}
	case TOpt, TList, TSet, TIter:
		return tyHasHandle(t.Elem)
	case TMap:
		return tyHasHandle(t.Key) || tyHasHandle(t.Val)
	}
	return false
}
