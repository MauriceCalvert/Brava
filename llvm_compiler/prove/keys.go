package prove

// Map key membership (finding #878; Lean `AVal.dict`'s `keys`, `keysMeet`,
// `keepsKey`, `insKeys`): the keys a map certainly holds, as literal values.

// simpleEq: v and w are the same value, for the kinds a literal key has: the
// scalars and a list of such values, a String's literal among them (Lean `==`
// on `Val`, which is structural). Any other kind answers false, which only
// forgets a key.
func simpleEq(v, w *Val) bool {
	if v == nil || w == nil || v.K != w.K {
		return false
	}
	switch v.K {
	case VInt:
		return v.N != nil && w.N != nil && v.N.Cmp(w.N) == 0
	case VDec:
		return v.N != nil && w.N != nil && v.Places == w.Places && v.N.Cmp(w.N) == 0
	case VBool:
		return v.B == w.B
	case VLit:
		return v.Enum == w.Enum && v.Ord == w.Ord
	case VList:
		if len(v.Elems) != len(w.Elems) {
			return false
		}
		for i := range v.Elems {
			if !simpleEq(v.Elems[i], w.Elems[i]) {
				return false
			}
		}
		return true
	}
	return false
}

// cmpKey: Lean `cmpVal a b` for the kinds `simpleEq` covers: the sign of the
// comparison, and false when Lean's is `none` (two values of different kinds, or
// decimals of different places) or this port does not cover the kind. A List
// compares lexicographically, a prefix before its extensions (Lean `cmpList`,
// R-17-LIST-9).
func cmpKey(a, b *Val) (int, bool) {
	if a == nil || b == nil || a.K != b.K {
		return 0, false
	}
	switch a.K {
	case VInt:
		if a.N == nil || b.N == nil {
			return 0, false
		}
		return a.N.Cmp(b.N), true
	case VDec:
		if a.N == nil || b.N == nil || a.Places != b.Places {
			return 0, false
		}
		return a.N.Cmp(b.N), true
	case VBool:
		switch {
		case a.B == b.B:
			return 0, true
		case b.B:
			return -1, true
		}
		return 1, true
	case VLit:
		if a.Enum != b.Enum {
			return 0, false
		}
		switch {
		case a.Ord < b.Ord:
			return -1, true
		case a.Ord > b.Ord:
			return 1, true
		}
		return 0, true
	case VList:
		for i := 0; i < len(a.Elems) && i < len(b.Elems); i++ {
			c, ok := cmpKey(a.Elems[i], b.Elems[i])
			if !ok || c != 0 {
				return c, ok
			}
		}
		switch {
		case len(a.Elems) < len(b.Elems):
			return -1, true
		case len(a.Elems) > len(b.Elems):
			return 1, true
		}
		return 0, true
	}
	return 0, false
}

// orderedApart: Lean `cmpVal k k0` is `lt` or `gt`, for the kinds `cmpKey`
// covers (two values that differ); false otherwise.
func orderedApart(k, k0 *Val) bool {
	c, ok := cmpKey(k, k0)
	return ok && c != 0
}

func hasKey(ks []*Val, k *Val) bool {
	for _, x := range ks {
		if simpleEq(x, k) {
			return true
		}
	}
	return false
}

// keysMeet: the keys both maps certainly hold (Lean `keysMeet`).
func keysMeet(a, b []*Val) []*Val {
	var out []*Val
	for _, x := range a {
		if hasKey(b, x) {
			out = append(out, x)
		}
	}
	return out
}

// insKeys: the keys a map certainly holds after `insert` at key lit (nil: a
// key that is not a literal). A literal key is held; an earlier key stays
// held when it orders apart from the literal: `insertEntry` replaces only an
// entry whose key compares equal (Lean `insKeys`). An unknown key may
// replace any entry, so nothing is kept.
func insKeys(lit *Val, ks []*Val) []*Val {
	if lit == nil {
		return nil
	}
	out := []*Val{lit}
	for _, x := range ks {
		if orderedApart(lit, x) {
			out = append(out, x)
		}
	}
	return out
}

// litKey returns the literal second operand of a map operation or concatenation.
func litKey(e *Expr) *Val {
	if len(e.Args) >= 2 && e.Args[1].K == EVal {
		return e.Args[1].V
	}
	// a string literal key, marked as the text it is (`cpList`)
	if len(e.Args) >= 2 && e.Args[1].K == EPrim && e.Args[1].Op.Op == "cpList" && len(e.Args[1].Args) == 1 &&
		e.Args[1].Args[0].K == EVal {
		return e.Args[1].Args[0].V
	}
	return nil
}

// litConcatPrefix returns the raw List literal at the start of a concatenation.
func litConcatPrefix(e *Expr) *Val {
	if e.Op.Op == "concat" && len(e.Args) == 2 {
		a := e.Args[0]
		if a.K == EVal && a.V != nil && a.V.K == VList {
			return a.V
		}
	}
	return nil
}

// literalRangeList checks the actual literal values, so decimals and
// integers inside an excluded interval cannot inherit the other element type.
func literalRangeList(lit *Val, ty *Ty) bool {
	if lit == nil || lit.K != VList || ty == nil || ty.K != TRange || ty.Lo == nil || ty.Hi == nil {
		return false
	}
	bounds := rng(ty.Lo, ty.Hi)
	for _, v := range lit.Elems {
		if v == nil || v.K != VInt || v.N == nil || !bounds.has(v.N) || !missesAll(ty.Ex, pt(v.N)) {
			return false
		}
	}
	return true
}

// aprimK refines aprim using literal operands, as in Lean's aprimK.
func aprimK(op Prim, args []*AVal, positioned bool, lit, leading *Val) (*AVal, *Unproven) {
	n := len(args)
	switch {
	case op.Op == "mapAt" && n == 2 && args[0].K == ADict && lit != nil && hasKey(args[0].Keys, lit):
		return args[0].Val, nil
	case op.Op == "get" && n == 2 && args[0].K == ADict && lit != nil && hasKey(args[0].Keys, lit):
		return apresent(args[0].Val), nil
	case op.Op == "insert" && n == 3 && args[0].K == ADict:
		r, err := aprim(op, args, positioned)
		if err != nil {
			return nil, err
		}
		return adictK(r.I, r.Key, r.Val, insKeys(lit, args[0].Keys)), nil
	case op.Op == "concat" && n == 2 && args[0].K == AColl && args[1].K == AColl:
		left, right := args[0].Elem, args[1].Elem
		switch {
		case left.K == AOfTy && left.Ty != nil && left.Ty.K == TRange && lit != nil && lit.K == VList:
			if literalRangeList(lit, left.Ty) {
				return acoll(args[0].I.add(args[1].I), left), nil
			}
		case right.K == AOfTy && literalRangeList(leading, right.Ty):
			return acoll(args[0].I.add(args[1].I), right), nil
		}
	}
	return aprim(op, args, positioned)
}
