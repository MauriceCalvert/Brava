package check

import (
	"bytes"
	"math/big"
	"sort"
	"strings"

	"bravac/parse"
)

// The compile-time evaluator's Set and Map constructors and its named
// constants (finding #1090, piece 2): `Set(a, b, ...)` (R-07-COLL-4: the
// members ascending, a repeat added once), `Map(k = v, ...)` (the pairs
// ascending by key; a repeated key panics DuplicateKey, R-07-LIT-13), and
// a reference to another constant of the package, whose initialiser the
// evaluator folds once (CheckResult.cteFolded).

// cteKeyCmp orders two keys as the run-time sort does (a word signed, an
// enumeration by ordinal, a String byte by byte); false for a key kind
// with no such order here (a Boolean, a real, a group).
func cteKeyCmp(a, b cteValue) (int, bool) {
	if a.kind != b.kind {
		return 0, false
	}
	switch a.kind {
	case cvInt:
		return cteCmpInt(a, b), true
	case cvEnum:
		switch {
		case a.i < b.i:
			return -1, true
		case a.i > b.i:
			return 1, true
		}
		return 0, true
	case cvString:
		return bytes.Compare([]byte(a.s), []byte(b.s)), true
	case cvDec:
		// a delta, by its signed value (one scale: both are bound to the
		// key type)
		if a.dscale != b.dscale || a.dec == nil || b.dec == nil {
			return 0, false
		}
		return a.dec.Cmp(b.dec), true
	}
	return 0, false
}

// cteCollType is the instantiated collection type of the call x when it
// is one of kind kind (a bounded one too: cteStaticValue checks the capacity), nil otherwise.
func cteCollType(env *cteEnv, x *parse.CallExpr, kind TypeKind) *TypeInfo {
	ti := env.cr.TypeOf[x]
	if ti == nil || staticListElem(ti) == nil {
		// the literal's members are typed by its context (the declared
		// return, local or constant type, or the member type of the
		// constructor it stands in)
		if h := env.state.hints[x]; h != nil && h.Kind == kind {
			ti = h
		}
	}
	if ti == nil || ti.Kind != kind {
		return nil
	}
	return ti
}

func cteBuildSet(env *cteEnv, x *parse.CallExpr) (cteValue, *cteError, bool) {
	ti := cteCollType(env, x, TkSet)
	if ti == nil || staticListElem(ti) == nil {
		return cteValue{}, cteErr(cteUnsupported, "cte: Set of no known type"), true
	}
	elem := staticListElem(ti)
	var items []cteValue
	for _, a := range x.Args {
		if a.Name.Name != "" || a.KeyExpr != nil || a.Mutable || a.From {
			return cteValue{}, cteErr(cteUnsupported, "cte: Set argument form"), true
		}
		v, err := cteInterpret(env, a.Value)
		if err != nil {
			return cteValue{}, err, true
		}
		if v, err = cteBindCheck(v, elem); err != nil {
			return cteValue{}, err, true
		}
		dup := false
		for _, o := range items {
			c, ok := cteKeyCmp(o, v)
			if !ok {
				return cteValue{}, cteErr(cteUnsupported, "cte: Set member kind"), true
			}
			if c == 0 {
				dup = true
			}
		}
		if !dup {
			items = append(items, v)
		}
	}
	sort.SliceStable(items, func(i, j int) bool { c, _ := cteKeyCmp(items[i], items[j]); return c < 0 })
	if err := env.allocate(int64(len(items))); err != nil {
		return cteValue{}, err, true
	}
	return cteValue{kind: cvSet, items: items}, nil, true
}

func cteBuildMap(env *cteEnv, x *parse.CallExpr) (cteValue, *cteError, bool) {
	ti := cteCollType(env, x, TkCollection)
	if ti == nil {
		return cteValue{}, cteErr(cteUnsupported, "cte: Map of no known type"), true
	}
	kt, vt := ti.Key, ti.Value
	if kt == nil && len(ti.Params) >= 2 {
		kt, vt = ti.Params[0], ti.Params[1]
	}
	if kt == nil || vt == nil {
		return cteValue{}, cteErr(cteUnsupported, "cte: Map of no known type"), true
	}
	type pair struct{ k, v cteValue }
	var ps []pair
	for _, a := range x.Args {
		if a.Mutable || a.From {
			return cteValue{}, cteErr(cteUnsupported, "cte: Map argument form"), true
		}
		var k cteValue
		if a.KeyExpr != nil {
			kv, err := cteInterpret(env, a.KeyExpr)
			if err != nil {
				return cteValue{}, err, true
			}
			k = kv
		} else {
			kv, ok := cteKeyToken(a, kt)
			if !ok {
				return cteValue{}, cteErr(cteUnsupported, "cte: Map key token"), true
			}
			k = kv
		}
		var err *cteError
		if k, err = cteBindCheck(k, kt); err != nil {
			return cteValue{}, err, true
		}
		v, err := cteInterpret(env, a.Value)
		if err != nil {
			return cteValue{}, err, true
		}
		if v, err = cteBindCheck(v, vt); err != nil {
			return cteValue{}, err, true
		}
		for _, o := range ps {
			c, ok := cteKeyCmp(o.k, k)
			if !ok {
				return cteValue{}, cteErr(cteUnsupported, "cte: Map key kind"), true
			}
			if c == 0 {
				return cteValue{}, ctePanicErr("DuplicateKey", "Map literal repeats a key"), true
			}
		}
		ps = append(ps, pair{k, v})
	}
	if len(ps) > 0 {
		if _, ok := cteKeyCmp(ps[0].k, ps[0].k); !ok {
			return cteValue{}, cteErr(cteUnsupported, "cte: Map key kind"), true
		}
	}
	sort.SliceStable(ps, func(i, j int) bool { c, _ := cteKeyCmp(ps[i].k, ps[j].k); return c < 0 })
	out := cteValue{kind: cvMap}
	for _, p := range ps {
		out.items = append(out.items, p.k)
		out.vals = append(out.vals, p.v)
	}
	if err := env.allocate(int64(len(ps))); err != nil {
		return cteValue{}, err, true
	}
	return out, nil, true
}

// cteKeyToken is a Map literal's key token (`"a" = v`, `1 = v`,
// `Monday = v`) as a key of type kt, as the literal reads it: a String
// key its text, an integer key its value, an enumeration key its ordinal.
func cteKeyToken(a parse.Argument, kt *TypeInfo) (cteValue, bool) {
	key := a.Name.Name
	if key == "" && !a.KeyText {
		return cteValue{}, false
	}
	if IsText(kt) {
		if !a.KeyText {
			return cteValue{}, false
		}
		return cteString(key), true
	}
	if kt.Kind == TkEnum {
		for i, n := range kt.EnumNames {
			if n == key {
				return cteEnum("", key, int64(i)), true
			}
		}
		return cteValue{}, false
	}
	if _, _, ok := staticIntBounds(kt); ok {
		if n, ok := parseBigIntLiteral(strings.TrimSpace(key)); ok {
			return cteBigInt(n), true
		}
	}
	if kt.Kind == TkDecimal {
		// a delta key: the decimal text at most at the key type's places
		r, ok := new(big.Rat).SetString(strings.ReplaceAll(strings.TrimSpace(key), "_", ""))
		if !ok {
			return cteValue{}, false
		}
		scaled := new(big.Rat).Mul(r, new(big.Rat).SetInt(pow10Big(kt.DecScale)))
		if !scaled.IsInt() {
			return cteValue{}, false
		}
		return cteDec(new(big.Int).Set(scaled.Num()), kt.DecScale), true
	}
	return cteValue{}, false
}

// cteConstValue is the value of the package constant cd of the evaluated
// package: its folded value when foldConstInits has reached it, else its
// initialiser evaluated now (and kept). A failure is reported where cd is
// folded, so a read of it is only unsupported here.
func cteConstValue(env *cteEnv, cd *parse.ConstDecl) (cteValue, *cteError) {
	if cd == maxLengthDecl {
		return cteInt(1 << 32), nil // the universe's named number (R-07-COLL-6)
	}
	cr := env.cr
	if cr.Effects != nil {
		if o := cr.Effects.ConstCR[cd]; o != nil {
			cr = o // a constant of another package: that package's value
		}
	}
	if v, ok := cr.cteFolded[cd]; ok {
		return v, nil
	}
	if cd.Init == nil || cr.Symbols[cd] == nil || cr.TypeOf[cd.Init] == nil {
		return cteValue{}, cteErr(cteUnsupported, "cte: constant %q is not of this package", cd.Name.Name)
	}
	if cr.cteFolding[cd] {
		return cteValue{}, cteErr(cteUnsupported, "cte: constant %q is recursive", cd.Name.Name)
	}
	if cr.cteFolding == nil {
		cr.cteFolding = map[*parse.ConstDecl]bool{}
	}
	cr.cteFolding[cd] = true
	defer delete(cr.cteFolding, cd)
	cenv := &cteEnv{binds: map[string]cteValue{}, cr: cr, state: env.state}
	v, err := cteInterpret(cenv, cd.Init)
	if err == nil {
		v, err = cteBindCheck(v, cr.Symbols[cd].Type)
	}
	if err == nil {
		v, err = cteBuildParser(cenv, v, cr.Symbols[cd].Type)
	}
	if err != nil {
		return cteValue{}, cteErr(cteUnsupported, "cte: constant %q has no folded value: %s", cd.Name.Name, err.msg)
	}
	if cr.cteFolded == nil {
		cr.cteFolded = map[*parse.ConstDecl]cteValue{}
	}
	cr.cteFolded[cd] = v
	return v, nil
}
