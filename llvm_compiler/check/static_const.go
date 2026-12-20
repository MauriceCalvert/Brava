package check

import (
	"math"
	"math/big"
	"sort"
	"strings"
	"sync"
	"unicode/utf8"

	"bravac/parse"
	"bravac/scan"
)

// A package constant's value as static data (R-12-CONST-1, finding #1076):
// §12.9 evaluates a constant's initialiser at compile time, and the
// backend emits the value as static immortal data (the Store's uniform
// header with the immortal count, D-RC-1), read with no allocation and no
// count traffic.
//
// StaticConst is the exact half of that evaluation: it accepts an
// initialiser only where its value is known exactly without running
// anything — literals checked against their type's bounds, Boolean and
// enumeration literals, a conversion `T(literal)` to an integer type, a
// String literal without interpolation, `List(...)` of such elements and
// other such constants. Every value it accepts is the one the run-time
// evaluation computes (R-12-CONST-6: no arithmetic, no rounding, no
// panic). Anything else is not static data here and keeps its evaluation
// at the read (docs/spec/design/decisions.md r7l-a).

// StaticValue is one static value: a scalar word, a String literal, a
// List, Set or Map of static values, or a group of static fields
// (finding #1090).
type StaticValue struct {
	Type *TypeInfo
	// Word is a scalar's slot word: the integer, the ordinal, 0 or 1.
	Word int64
	// Real is an approximate real's value (IsReal: a `digits` type or
	// Hardware.Float32/Float64, held as a binary64 double; for a
	// binary32 type exactly a binary32 value; never NaN, infinite or
	// negative zero). Only the compile-time evaluator's results carry
	// one (cteStaticValue).
	Real   float64
	IsReal bool
	// Wide is a delta (exact decimal) value's scaled integer (value *
	// 10**DecScale, a signed 128-bit word); IsWide marks it. Only the
	// compile-time evaluator's results carry one (cteStaticValue).
	Wide   *big.Int
	IsWide bool
	// A range value `Range(T)` (R-09-RANGE-1, finding #1475): its two
	// bounds as the 64-bit reading of a T value (an integer, an
	// enumeration's ordinal, a code point), kept as given for an empty
	// range; IsRange marks it. Only the compile-time evaluator's results
	// carry one (cteStaticValue).
	RangeLo, RangeHi int64
	IsRange          bool
	// Lit is a String's literal (the lowerer reads its text as it reads
	// any String literal's).
	Lit *parse.StringLiteral
	// Text is a String's text when it is a Map literal's key token
	// (`Map("a" = 1)`: the parser keeps the key's text, not a literal);
	// IsText marks it (an empty key is legal).
	Text   string
	IsText bool
	// Items are a List's elements, in order; a Set's elements as written
	// (the lowerer orders them and drops repeats, as the literal does at
	// run time); a Map's keys and values alternating, as written.
	Items []*StaticValue
	// Fields are a group's field values in declaration order (the
	// layout's order), a default taken where the construction omits one.
	Fields []*StaticValue
	// An optional `@T` value (finding #1090): None is NONE; otherwise
	// Present is the T value it holds.
	None    bool
	Present *StaticValue
	// A function value (a class's callback field, finding #1474): the
	// function (its symbol carries the signature), and Adapt when it is
	// wrapped to take and give a Parse ParsedValue (map's operand). Only
	// the compile-time evaluator's results carry one (cteStaticValue).
	Func   *Symbol
	IsFunc bool
	Adapt  bool
	// Kernel marks a kernel's CPU runner (§17.48): the function is the
	// kernel itself, and the record is its runner (lower.kernelRunnerRecord).
	Kernel bool
	// Big is the exact value of an Integral named number past the signed
	// word (nil otherwise).
	Big *big.Int
}

// staticConstMemo caches StaticConst per CheckResult; nil marks "not
// static" and a missing key "not yet decided".
type staticConstMemo struct {
	done map[*parse.ConstDecl]*StaticValue
	busy map[*parse.ConstDecl]bool
}

// StaticConst is cd's value as static data, nil when the initialiser is
// not static data (above). cr is the CheckResult that checked cd.
func StaticConst(cr *CheckResult, cd *parse.ConstDecl) *StaticValue {
	if cr == nil || cd == nil || cd.Init == nil {
		return nil
	}
	staticMemoMu.Lock()
	defer staticMemoMu.Unlock()
	return staticConst(cr, cd)
}

// StaticConstOf is the static value of the package constant cd, wherever it
// is declared: the unit that declares it checked its initialiser, so its
// CheckResult (Effects.ConstCR) holds the folded value; cr itself when cd is
// its own or no owner is recorded.
func StaticConstOf(cr *CheckResult, cd *parse.ConstDecl) *StaticValue {
	if cr == nil || cd == nil {
		return nil
	}
	if cr.Effects != nil {
		if o := cr.Effects.ConstCR[cd]; o != nil {
			cr = o
		}
	}
	return StaticConst(cr, cd)
}

// staticMemoMu guards every CheckResult's memo (lowerings may share a
// used package's CheckResult).
var staticMemoMu sync.Mutex

func staticConst(cr *CheckResult, cd *parse.ConstDecl) *StaticValue {
	if cr == nil || cd == nil || cd.Init == nil {
		return nil
	}
	if cd == maxLengthDecl {
		// the universe's named number MAX_LENGTH = 2 ** 32 (R-07-COLL-6)
		return &StaticValue{Type: typeIntegral, Word: 1 << 32}
	}
	if cr.staticConsts == nil {
		cr.staticConsts = &staticConstMemo{done: map[*parse.ConstDecl]*StaticValue{}, busy: map[*parse.ConstDecl]bool{}}
	}
	m := cr.staticConsts
	if v, ok := m.done[cd]; ok {
		return v
	}
	if m.busy[cd] {
		return nil // a cycle (E_RECURSION's): not static data
	}
	sym := cr.Symbols[cd]
	if sym == nil || sym.Type == nil || sym.Type.Kind == TkBad {
		return nil
	}
	m.busy[cd] = true
	v := staticEval(cr, cd.Init, sym.Type, 0)
	if v == nil {
		// not literal data: the value the exact compile-time evaluator
		// folded (R-12-CONST-1, R-12-CONST-6, finding #1090)
		if fv, ok := cr.cteFolded[cd]; ok {
			v = cteStaticValue(fv, sym.Type, 0)
		}
	}
	delete(m.busy, cd)
	m.done[cd] = v
	return v
}

// staticEval is x's value as static data of type ti, nil when it is not.
func staticEval(cr *CheckResult, x parse.Expr, ti *TypeInfo, depth int) *StaticValue {
	if ti == nil || depth > 64 {
		return nil
	}
	if ti.Kind == TkRef {
		// an optional: NONE, or the value of its T
		if !staticOptType(ti) {
			return nil
		}
		if isNoneLit(x) {
			return &StaticValue{Type: ti, None: true}
		}
		inner := staticEval(cr, x, ti.Elem, depth+1)
		if inner == nil {
			return nil
		}
		return &StaticValue{Type: ti, Present: inner}
	}
	// a reference to another constant of the same type
	if sym := constRefSym(cr, x); sym != nil {
		if sym.Name == "TRUE" || sym.Name == "FALSE" {
			if ti.Kind != TkBoolean {
				return nil
			}
			if sym.Name == "TRUE" {
				return &StaticValue{Type: ti, Word: 1}
			}
			return &StaticValue{Type: ti, Word: 0}
		}
		if ti.Kind == TkEnum {
			if v := staticEnumLiteral(sym, ti); v != nil {
				return v
			}
		}
		cd, ok := sym.Decl.(*parse.ConstDecl)
		if !ok || sym.Type == nil || !SameStaticType(sym.Type, ti) {
			return nil
		}
		return staticConst(constCR(cr, sym), cd)
	}
	if lit, ok := x.(*parse.StringLiteral); ok && IsText(ti) {
		// a String literal (R-03-STRING-4 item 2, the literal forms)
		if lit.IsFmt && FmtInterpolates(lit) {
			return nil
		}
		if ti.BoundedCap != 0 {
			// a BoundedString is a BoundedList(CodePoint, N): the literal
			// is static data where its code points fit the capacity (over
			// it the run-time binding panics, R-17-BOUNDED-3)
			if lit.IsFmt || !staticFitsCap(ti, utf8.RuneCountInString(parse.StringLiteralBody(lit.Text))) {
				return nil
			}
		}
		if t := cr.TypeOf[lit]; t != nil && !IsText(t) {
			return nil // a glyph literal typed as a code point or a member
		}
		return &StaticValue{Type: ti, Lit: lit}
	}
	switch ti.Kind {
	case TkSet:
		return staticSetLiteral(cr, x, ti, depth)
	case TkCollection:
		return staticMapLiteral(cr, x, ti, depth)
	case TkGroup:
		return staticGroup(cr, x, ti, depth)
	case TkSequence:
		elem := staticListElem(ti)
		if elem == nil || !staticElemType(elem) {
			return nil
		}
		call, ok := x.(*parse.CallExpr)
		if !ok {
			return nil
		}
		id, ok := call.Func.(*parse.IdentExpr)
		if !ok || id.Name.Name != "List" {
			return nil
		}
		if s := cr.Refs[id]; s == nil || s.Kind != SymType {
			return nil
		}
		v := &StaticValue{Type: ti}
		for _, a := range call.Args {
			if a.Name.Name != "" || a.Mutable || a.From {
				return nil
			}
			it := staticEval(cr, a.Value, elem, depth+1)
			if it == nil {
				return nil
			}
			v.Items = append(v.Items, it)
		}
		if !staticFitsCap(ti, len(v.Items)) {
			return nil // over the capacity: the run-time binding panics (R-17-BOUNDED-3)
		}
		return v
	case TkBoolean:
		if b, ok := x.(*parse.BoolLit); ok {
			if b.Val {
				return &StaticValue{Type: ti, Word: 1}
			}
			return &StaticValue{Type: ti, Word: 0}
		}
		return nil
	case TkEnum:
		if m, ok := x.(*parse.MemberExpr); ok {
			if ts, ok := m.Object.(*parse.IdentExpr); ok {
				if s := cr.Refs[ts]; s != nil && s.Kind == SymType && s.Type != nil && SameStaticType(s.Type, ti) {
					for i, n := range ti.EnumNames {
						if n == m.Member.Name {
							return &StaticValue{Type: ti, Word: int64(i)}
						}
					}
				}
			}
		}
		return nil
	}
	lo, hi, ok := staticIntBounds(ti)
	if !ok {
		return nil
	}
	n, ok := staticIntLiteral(cr, x, ti)
	if !ok || n.Cmp(lo) < 0 || n.Cmp(hi) > 0 {
		return nil
	}
	return &StaticValue{Type: ti, Word: n.Int64()}
}

// staticCollCall is x as a call of the collection type name (`Set`,
// `Map`) with plain arguments, else nil.
func staticCollCall(cr *CheckResult, x parse.Expr, name string) *parse.CallExpr {
	call, ok := x.(*parse.CallExpr)
	if !ok {
		return nil
	}
	id, ok := call.Func.(*parse.IdentExpr)
	if !ok || id.Name.Name != name {
		return nil
	}
	if s := cr.Refs[id]; s == nil || s.Kind != SymType {
		return nil
	}
	for _, a := range call.Args {
		if a.Mutable || a.From {
			return nil
		}
	}
	return call
}

// staticKeyType: a Set element or Map key type whose static values are
// ordered exactly as the run-time sort orders them (sortKeyKind: a word
// compared signed, an ordinal, a String byte by byte).
func staticKeyType(ti *TypeInfo) bool {
	if ti == nil {
		return false
	}
	if IsText(ti) {
		return ti.BoundedCap == 0
	}
	switch ti.Kind {
	case TkEnum:
		return true
	case TkDecimal:
		// a delta: boxed in its slot (slotKey), ordered by its signed
		// 128-bit value (sortKeyKind 6)
		return true
	}
	_, _, ok := staticIntBounds(ti)
	return ok
}

// staticSetLiteral is the Set literal `Set(a, b, ...)` of static elements
// (R-07-COLL-4: the run-time literal drops repeats and orders them).
func staticSetLiteral(cr *CheckResult, x parse.Expr, ti *TypeInfo, depth int) *StaticValue {
	elem := staticListElem(ti)
	call := staticCollCall(cr, x, "Set")
	if call == nil || !staticKeyType(elem) {
		return nil
	}
	v := &StaticValue{Type: ti}
	for _, a := range call.Args {
		if a.Name.Name != "" || a.KeyExpr != nil {
			return nil
		}
		it := staticEval(cr, a.Value, elem, depth+1)
		if it == nil || !staticKeyed(it) {
			return nil
		}
		dup := false
		for _, o := range v.Items {
			if staticKeyCmp(o, it) == 0 {
				dup = true // the literal adds a member once (set_add_inplace)
			}
		}
		if !dup {
			v.Items = append(v.Items, it)
		}
	}
	sort.SliceStable(v.Items, func(i, j int) bool { return staticKeyCmp(v.Items[i], v.Items[j]) < 0 })
	if !staticFitsCap(ti, len(v.Items)) {
		return nil
	}
	return v
}

// staticFitsCap: n members (or pairs) fit the capacity of the bounded
// collection type ti (always for an unbounded one).
func staticFitsCap(ti *TypeInfo, n int) bool {
	return ti.BoundedCap == 0 || int64(n) <= ti.BoundedCap
}

// staticKeyToken is a Map literal's key token (`"a" = v`, `1 = v`,
// `Monday = v`) as a static key of type kt, as mapLiteralEntry stores it:
// a String key its text, an integer key its value (inside kt), an
// enumeration key its ordinal; nil for any other.
func staticKeyToken(a parse.Argument, kt *TypeInfo) *StaticValue {
	key := a.Name.Name
	if key == "" && !a.KeyText {
		return nil
	}
	if IsText(kt) {
		if !a.KeyText {
			return nil
		}
		return &StaticValue{Type: kt, Text: key, IsText: true}
	}
	switch kt.Kind {
	case TkEnum:
		for i, n := range kt.EnumNames {
			if n == key {
				return &StaticValue{Type: kt, Word: int64(i)}
			}
		}
		return nil
	}
	lo, hi, ok := staticIntBounds(kt)
	if !ok {
		return nil
	}
	n, ok := parseBigIntLiteral(key)
	if !ok || n.Cmp(lo) < 0 || n.Cmp(hi) > 0 {
		return nil
	}
	return &StaticValue{Type: kt, Word: n.Int64()}
}

// staticKeyed: a static key the run-time order reads (a word, or a String
// literal whose text is its source between the quotes).
func staticKeyed(sv *StaticValue) bool {
	if !IsText(sv.Type) {
		return sv.Lit == nil && sv.Items == nil && sv.Fields == nil
	}
	_, ok := staticText(sv)
	return ok
}

// staticText is the static String sv's text: its key token's, or its plain
// literal's.
func staticText(sv *StaticValue) (string, bool) {
	if sv.IsText {
		return sv.Text, true
	}
	return staticLitText(sv.Lit)
}

// staticLitText is the text of a plain String literal (`"a""b"` is a"b);
// false for a triple-quoted or format literal, whose text the lowering
// normalises.
func staticLitText(lit *parse.StringLiteral) (string, bool) {
	if lit == nil || lit.IsFmt || strings.HasPrefix(lit.Text, `"""`) || len(lit.Text) < 2 ||
		lit.Text[0] != '"' || lit.Text[len(lit.Text)-1] != '"' {
		return "", false
	}
	return strings.ReplaceAll(lit.Text[1:len(lit.Text)-1], `""`, `"`), true
}

// staticKeyCmp orders two static keys as the run-time sort does
// (R-07-COLL-4): words signed (an integer, an ordinal, a Boolean),
// Strings byte by byte, a shorter prefix first (string_lt).
func staticKeyCmp(a, b *StaticValue) int {
	if IsText(a.Type) {
		x, _ := staticText(a)
		y, _ := staticText(b)
		return strings.Compare(x, y)
	}
	if a.IsWide && b.IsWide {
		return a.Wide.Cmp(b.Wide)
	}
	switch {
	case a.Word < b.Word:
		return -1
	case a.Word > b.Word:
		return 1
	}
	return 0
}

// staticMapLiteral is the Map literal `Map(k = v, ...)` of static keys and
// values (R-07-LIT-13: distinct keys, else the literal panics
// DuplicateKey at run time and is no static value; the lowerer checks).
func staticMapLiteral(cr *CheckResult, x parse.Expr, ti *TypeInfo, depth int) *StaticValue {
	kt, vt := ti.Key, ti.Value
	if kt == nil && len(ti.Params) >= 2 {
		kt, vt = ti.Params[0], ti.Params[1]
	}
	call := staticCollCall(cr, x, "Map")
	if call == nil || !staticKeyType(kt) || vt == nil || !staticElemType(vt) {
		return nil
	}
	v := &StaticValue{Type: ti}
	for _, a := range call.Args {
		var k *StaticValue
		if a.KeyExpr != nil {
			k = staticEval(cr, a.KeyExpr, kt, depth+1)
		} else {
			k = staticKeyToken(a, kt)
		}
		val := staticEval(cr, a.Value, vt, depth+1)
		if k == nil || val == nil || !staticKeyed(k) {
			return nil
		}
		for i := 0; i < len(v.Items); i += 2 {
			if staticKeyCmp(v.Items[i], k) == 0 {
				return nil // a repeated key: the literal panics DuplicateKey
			}
		}
		v.Items = append(v.Items, k, val)
	}
	// the entries in ascending key order (R-07-COLL-4: the literal sorts
	// its pairs by key, emitAscendingOrder)
	n := len(v.Items) / 2
	idx := make([]int, n)
	for i := range idx {
		idx[i] = i
	}
	sort.SliceStable(idx, func(i, j int) bool { return staticKeyCmp(v.Items[2*idx[i]], v.Items[2*idx[j]]) < 0 })
	sorted := make([]*StaticValue, 0, len(v.Items))
	for _, i := range idx {
		sorted = append(sorted, v.Items[2*i], v.Items[2*i+1])
	}
	v.Items = sorted
	if !staticFitsCap(ti, n) {
		return nil
	}
	return v
}

// staticGroup is a construction `G(f = v, ...)` (or positional) of a
// non-generic group G whose fields are all static: given, or a default
// that is static (a field declared after the construction's own module is
// read in the CheckResult that checked it). A template form is not.
func staticGroup(cr *CheckResult, x parse.Expr, ti *TypeInfo, depth int) *StaticValue {
	call, ok := x.(*parse.CallExpr)
	if !ok || len(ti.Params) > 0 || ti.BoundedCap != 0 {
		return nil
	}
	id, ok := call.Func.(*parse.IdentExpr)
	if !ok {
		return nil
	}
	ts := cr.Refs[id]
	if ts == nil || ts.Kind != SymType || ts.Type != ti {
		return nil
	}
	gd, ok := ts.Decl.(*parse.GroupDecl)
	if !ok || len(gd.Params) > 0 || len(gd.Fields) != len(ti.Fields) {
		return nil
	}
	given := make([]parse.Expr, len(gd.Fields))
	for i, a := range call.Args {
		if a.Mutable || a.From || a.KeyExpr != nil {
			return nil
		}
		k := i
		if a.Name.Name != "" {
			k = -1
			for j, f := range gd.Fields {
				if f.Name.Name == a.Name.Name {
					k = j
				}
			}
		} else if i > 0 && call.Args[i-1].Name.Name != "" {
			return nil
		}
		if k < 0 || k >= len(given) || given[k] != nil {
			return nil
		}
		given[k] = a.Value
	}
	v := &StaticValue{Type: ti}
	for i, f := range gd.Fields {
		ft := ti.Fields[i].Type
		if ti.Fields[i].Name != f.Name.Name || ft == nil || !staticFieldType(ft) {
			return nil
		}
		e := given[i]
		if e == nil {
			e = f.Default
		}
		if e == nil {
			return nil
		}
		fv := staticEval(cr, e, ft, depth+1)
		if fv == nil {
			return nil
		}
		v.Fields = append(v.Fields, fv)
	}
	return v
}

// staticFieldType: a group field type whose static values StaticConst
// builds (a List element type: a scalar, a String, a List, a group), or a
// class field type: also a function value, a top-level function's constant
// closure record.
func staticFieldType(ti *TypeInfo) bool {
	return staticElemType(ti) || (ti != nil && ti.Kind == TkFunc)
}

// staticIntLiteral is x's exact integer when x is an integer literal, its
// negation, or a conversion `T(literal)` to the integer type ti.
func staticIntLiteral(cr *CheckResult, x parse.Expr, ti *TypeInfo) (*big.Int, bool) {
	switch c := x.(type) {
	case *parse.IntLiteral:
		return parseBigIntLiteral(c.Text)
	case *parse.UnaryExpr:
		if c.Op != scan.MINUS {
			return nil, false
		}
		lit, ok := c.X.(*parse.IntLiteral)
		if !ok {
			return nil, false
		}
		n, ok := parseBigIntLiteral(lit.Text)
		if !ok {
			return nil, false
		}
		return n.Neg(n), true
	case *parse.CallExpr:
		id, ok := c.Func.(*parse.IdentExpr)
		if !ok || len(c.Args) != 1 || c.Args[0].Name.Name != "" || c.Args[0].Mutable || c.Args[0].From {
			return nil, false
		}
		s := cr.Refs[id]
		if s == nil || s.Kind != SymType || s.Type == nil || !SameStaticType(s.Type, ti) {
			return nil, false
		}
		switch a := c.Args[0].Value.(type) {
		case *parse.IntLiteral, *parse.UnaryExpr:
			return staticIntLiteral(cr, a, ti)
		}
	}
	return nil, false
}

// parseBigIntLiteral is an integer literal's exact value (`720_074`,
// `0xFF`, `0b1010`, `0o17`).
func parseBigIntLiteral(text string) (*big.Int, bool) {
	clean := strings.ReplaceAll(text, "_", "")
	base := 10
	if len(clean) > 2 && clean[0] == '0' {
		switch clean[1] {
		case 'x', 'X':
			base, clean = 16, clean[2:]
		case 'b', 'B':
			base, clean = 2, clean[2:]
		case 'o', 'O':
			base, clean = 8, clean[2:]
		}
	}
	n, ok := new(big.Int).SetString(clean, base)
	return n, ok
}

// staticIntBounds are the bounds of an integer type whose slot word is
// its value (a Byte, a Count, a range of the 64-bit word); false for any
// other type.
func staticIntBounds(ti *TypeInfo) (*big.Int, *big.Int, bool) {
	switch ti.Kind {
	case TkByte:
		return big.NewInt(0), big.NewInt(255), true
	case TkCountable:
		return big.NewInt(0), big.NewInt(math.MaxInt64), true
	case TkRange:
		if IsRangeValue(ti) || !ti.BoundsExact || IsWide(ti) || ti.WideHigh != nil || ti.WordHigh != 0 || ti.Low > ti.High {
			return nil, nil, false
		}
		return big.NewInt(ti.Low), big.NewInt(ti.High), true
	}
	return nil, nil, false
}

// staticElemType: a List element type whose static values StaticConst
// builds.
func staticElemType(ti *TypeInfo) bool {
	if ti == nil {
		return false
	}
	if IsRangeValue(ti) {
		return staticRangeElem(ti.Elem)
	}
	if IsText(ti) {
		return true // a bounded String too: the layout of a bounded List(CodePoint)
	}
	switch ti.Kind {
	case TkBoolean, TkEnum:
		return true
	case TkReal:
		return IsApproximate(ti) || ti == typeReal // Real64 is the double itself
	case TkDecimal:
		return true // a delta: its scaled i128 (cteStaticValue checks the width)
	case TkSequence:
		return staticListElem(ti) != nil && staticElemType(staticListElem(ti))
	case TkRef:
		return staticOptType(ti)
	case TkSet:
		// a Set nested as a List element, a Map value or a group field is
		// the same seq global its own constant is (its slot is its address)
		return staticKeyType(staticListElem(ti))
	case TkCollection:
		kt, vt := ti.Key, ti.Value
		if kt == nil && len(ti.Params) >= 2 {
			kt, vt = ti.Params[0], ti.Params[1]
		}
		return staticKeyType(kt) && vt != nil && staticElemType(vt)
	case TkGroup:
		// a non-generic group of static fields (staticGroup decides)
		return len(ti.Params) == 0 && ti.BoundedCap == 0
	case TkClass:
		// a class instance of static fields (cteStaticValue decides)
		return !mentionsTypeParam(ti) && ti.BoundedCap == 0
	case TkFunc:
		// a top-level function's address, as a function constant is
		// (a grammar's rule functions, #2089; cteStaticValue decides)
		return true
	}
	_, _, ok := staticIntBounds(ti)
	return ok
}

// staticRangeElem: the element type of a range value that is static data,
// the bounds being the 64-bit reading of an integer, an enumeration's
// ordinal or a code point.
func staticRangeElem(el *TypeInfo) bool {
	if el == nil {
		return false
	}
	switch el.Kind {
	case TkByte, TkCountable, TkIntegral, TkRange, TkEnum, TkChar:
		return !IsRangeValue(el)
	}
	return false
}

// staticOptType: an optional `@T` whose T is a static element type that is
// not itself optional (R-08-MAP_OPT-1) and not a raw address.
func staticOptType(ti *TypeInfo) bool {
	return ti != nil && ti.Kind == TkRef && !ti.RawAddress && ti.Elem != nil && ti.Elem.Kind != TkRef && staticElemType(ti.Elem)
}

// SameStaticType: a and b are one type for a static value (the same
// declared type, or the same built-in scalar or List of such).
func SameStaticType(a, b *TypeInfo) bool {
	if a == b {
		return true
	}
	if a == nil || b == nil || a.Kind != b.Kind {
		return false
	}
	if IsText(a) && IsText(b) {
		return a.BoundedCap == b.BoundedCap
	}
	switch a.Kind {
	case TkBoolean, TkByte, TkCountable:
		return true
	case TkSequence:
		return a.BoundedCap == b.BoundedCap && SameStaticType(staticListElem(a), staticListElem(b))
	}
	return false // a declared range or enumeration: the one type only
}

// staticEnumLiteral is an enumeration literal sym of ti (`Monday` after
// its type is in scope).
func staticEnumLiteral(sym *Symbol, ti *TypeInfo) *StaticValue {
	td, ok := sym.Decl.(*parse.TypeDecl)
	if !ok {
		return nil
	}
	if _, isEnum := td.Body.(*parse.EnumType); !isEnum {
		return nil
	}
	if ts := sym.Type; ts == nil || !SameStaticType(ts, ti) {
		return nil
	}
	for i, n := range ti.EnumNames {
		if n == sym.Name {
			return &StaticValue{Type: ti, Word: int64(i)}
		}
	}
	return nil
}

// constRefSym is the constant x names (`NAME`, `Pkg.NAME`), nil for any
// other expression.
func constRefSym(cr *CheckResult, x parse.Expr) *Symbol {
	switch c := x.(type) {
	case *parse.IdentExpr:
		if s := cr.Refs[c]; s != nil && s.Kind == SymConstant {
			return s
		}
	case *parse.MemberExpr:
		id, ok := c.Object.(*parse.IdentExpr)
		if !ok {
			return nil
		}
		ps := cr.Refs[id]
		if ps == nil || (ps.Kind != SymPackage && ps.Kind != SymGateway) || ps.Members == nil {
			return nil
		}
		if ms := ps.Members.Symbols[c.Member.Name]; len(ms) == 1 && ms[0].Kind == SymConstant {
			return ms[0]
		}
	}
	return nil
}

// constCR is the CheckResult that checked the constant sym when it is
// cr (a constant of another package inside an initialiser is not static
// data here: nil).
func constCR(cr *CheckResult, sym *Symbol) *CheckResult {
	cd, ok := sym.Decl.(*parse.ConstDecl)
	if !ok || cd.Init == nil || cr.TypeOf[cd.Init] == nil || cr.Symbols[cd] == nil {
		return nil
	}
	return cr
}

// staticListElem is a List type's element type (Elem, or the type
// argument a declared `List(T)` carries).
func staticListElem(ti *TypeInfo) *TypeInfo {
	if ti.Elem != nil {
		return ti.Elem
	}
	if len(ti.Params) >= 1 {
		return ti.Params[0]
	}
	return nil
}
