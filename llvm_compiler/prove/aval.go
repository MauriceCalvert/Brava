package prove

import (
	"fmt"
	"math/big"
)

// AKind is the constructor of an abstract value (Proof.lean `AVal`).
type AKind int

const (
	ABot AKind = iota
	ANum
	ABool
	AColl
	ADict
	ARecord
	ATagged
	AOpt
	// APresent: an optional known present (never NONE), Elem its value: a
	// literal some, or x on a path where `x?` held (R-08-CHECK-1/-3;
	// Proof.lean AVal.present).
	APresent
	AFlt
	// ALit: an enumeration value known to be exactly the literal at position
	// Ord of enumeration Tag (Proof.lean AVal.lit, finding #971).
	ALit
	// ALits: an enumeration value known to be one of the literals at positions Ords of
	// enumeration Tag (Proof.lean AVal.lits, finding #1329); a single position is ALit.
	ALits
	// ATags: a union value whose member is one of Fields (Name the tag, V
	// what is known of its payload); a tag may be listed more than once
	// (Proof.lean AVal.tags, finding #894).
	ATags
	AOfTy
	ATop
)

type AField struct {
	Name string
	V    *AVal
}

// AVal is what the analysis knows about a value. Values are immutable.
type AVal struct {
	K      AKind
	I      Itv   // num; coll / dict length
	B      bool  // bool
	Elem   *AVal // coll elements; opt element; tagged payload
	Key    *AVal // dict
	Val    *AVal // dict
	Fields []AField
	Tag    string
	Single bool     // flt format
	Lo, Hi *big.Int // flt keys
	Ty     *Ty      // ofTy
	// Why (proof mode): for a top, the construct whose value is unknown; it
	// only enriches messages and never changes a verdict.
	Why string
	// Keys (dict): keys the map certainly holds (Lean `AVal.dict`'s `keys`,
	// finding #878): literal keys of a map literal or of an `insert`.
	Keys []*Val
	// Ord (lit): the literal's position in its enumeration (Tag).
	Ord int
	// Ords (lits): the positions the value may be at in its enumeration (Tag).
	Ords []int
}

var (
	aBot = &AVal{K: ABot}
	aTop = &AVal{K: ATop}
)

func anum(i Itv) *AVal                { return &AVal{K: ANum, I: i} }
func abool(b bool) *AVal              { return &AVal{K: ABool, B: b} }
func acoll(l Itv, e *AVal) *AVal      { return &AVal{K: AColl, I: l, Elem: e} }
func adict(l Itv, k, v *AVal) *AVal   { return &AVal{K: ADict, I: l, Key: k, Val: v} }
func aopt(e *AVal) *AVal              { return &AVal{K: AOpt, Elem: e} }
func apresent(e *AVal) *AVal          { return &AVal{K: APresent, Elem: e} }
func atagged(t string, p *AVal) *AVal { return &AVal{K: ATagged, Tag: t, Elem: p} }
func aofTy(t *Ty) *AVal               { return &AVal{K: AOfTy, Ty: t} }
func alit(e string, o int) *AVal      { return &AVal{K: ALit, Tag: e, Ord: o} }
func atags(ms []AField) *AVal         { return &AVal{K: ATags, Fields: ms} }
func aflt(single bool, lo, hi *big.Int) *AVal {
	return &AVal{K: AFlt, Single: single, Lo: lo, Hi: hi}
}
func atopWhy(why string) *AVal { return &AVal{K: ATop, Why: why} }

func adictK(l Itv, k, v *AVal, ks []*Val) *AVal {
	return &AVal{K: ADict, I: l, Key: k, Val: v, Keys: ks}
}

func (a *AVal) join(b *AVal) *AVal {
	switch {
	case a.K == ABot:
		return b
	case b.K == ABot:
		return a
	}
	if (a.K == AOpt && b.K == APresent) || (a.K == APresent && b.K == AOpt) {
		return aopt(a.Elem.join(b.Elem))
	}
	if a.K == AOfTy && (b.K == ATagged || b.K == ATags) {
		if members := opaqueUnionMembers(a.Ty); members != nil {
			a = atags(members)
		}
	}
	if b.K == AOfTy && (a.K == ATagged || a.K == ATags) {
		if members := opaqueUnionMembers(b.Ty); members != nil {
			b = atags(members)
		}
	}
	// union values of different members (finding #894): the members listed
	switch {
	case a.K == ATagged && b.K == ATagged && a.Tag != b.Tag:
		return atags([]AField{{a.Tag, a.Elem}, {b.Tag, b.Elem}})
	case a.K == ATags && b.K == ATags:
		return atags(append(append([]AField{}, a.Fields...), b.Fields...))
	case a.K == ATags && b.K == ATagged:
		return atags(append(append([]AField{}, a.Fields...), AField{b.Tag, b.Elem}))
	case a.K == ATagged && b.K == ATags:
		return atags(append([]AField{{a.Tag, a.Elem}}, b.Fields...))
	}
	if j, ok := joinMixedScalars(a, b); ok {
		return j
	}
	if a.K == b.K {
		switch a.K {
		case ANum:
			return anum(a.I.join(b.I))
		case AColl:
			return acoll(a.I.join(b.I), a.Elem.join(b.Elem))
		case ADict:
			return adictK(a.I.join(b.I), a.Key.join(b.Key), a.Val.join(b.Val), keysMeet(a.Keys, b.Keys))
		case ARecord:
			if fs, ok := joinFields(a.Fields, b.Fields); ok {
				return &AVal{K: ARecord, Fields: fs}
			}
			return aTop
		case ATagged:
			if a.Tag == b.Tag {
				return atagged(a.Tag, a.Elem.join(b.Elem))
			}
			return aTop
		case AOpt:
			return aopt(a.Elem.join(b.Elem))
		case APresent:
			return apresent(a.Elem.join(b.Elem))
		case AOfTy:
			if a.Ty.Eq(b.Ty) {
				return a
			}
			return aTop
		case ABool:
			if a.B == b.B {
				return a
			}
			return aTop
		case ALit:
			if a.Tag == b.Tag && a.Ord == b.Ord {
				return a
			}
			return aTop
		case AFlt:
			if a.Single == b.Single {
				return aflt(a.Single, minI(a.Lo, b.Lo), maxI(a.Hi, b.Hi))
			}
			return aTop
		case ATop:
			if a.Why != "" {
				return a
			}
			return b
		}
	}
	if a.K == ATop && a.Why != "" {
		return a
	}
	if b.K == ATop && b.Why != "" {
		return b
	}
	return aTop
}

// joinMixedScalars joins enumeration literals with each other or with their
// enumeration's type, and an open whole number with an interval; ok is false
// for any other pair, which AVal.join then handles.
func joinMixedScalars(a, b *AVal) (*AVal, bool) {
	// enumeration values (finding #1357): the literals of either side, so that a value known to
	// be one of them keeps its enumeration when later compared unequal
	if (a.K == ALit || a.K == ALits) && b.K == AOfTy {
		a, b = b, a
	}
	if a.K == AOfTy && a.Ty != nil && a.Ty.K == TEnum && (b.K == ALit || b.K == ALits) {
		// the enumeration's own type joined with literals of it is of the type (every position
		// valid), else nothing is known
		if a.Ty.Name == b.Tag {
			ok := true
			for _, o := range litOrds(b) {
				if o < 0 || o >= len(a.Ty.Lits) || a.Ty.Win != nil && (o < a.Ty.Win[0] || o > a.Ty.Win[1]) {
					ok = false
				}
			}
			if ok {
				return a, true
			}
		}
		return aTop, true
	}
	if (a.K == ALit || a.K == ALits) && (b.K == ALit || b.K == ALits) {
		if a.Tag != b.Tag {
			return aTop, true
		}
		if a.K == ALit && b.K == ALit && a.Ord == b.Ord {
			return a, true
		}
		return &AVal{K: ALits, Tag: a.Tag, Ords: ordsJoin(litOrds(a), litOrds(b))}, true
	}
	// a whole number of no known bound joined with an interval is the interval with
	// no bounds: the branches of a disjunctive clause stay an open number that the
	// next clause narrows (finding #2260; a top would lose it)
	if a.K == ANum && b.K == AOfTy {
		a, b = b, a
	}
	if a.K == AOfTy && b.K == ANum && a.Ty != nil && a.Ty.K == TIntegral {
		return anum(itvTop), true
	}
	return nil, false
}

// opaqueUnionMembers opens one layer of a recursive union. Its opaque payloads
// keep their closed types, so recursive members do not cause infinite expansion.
func opaqueUnionMembers(t *Ty) []AField {
	def := t.unfold()
	if def == nil || def.K != TUnion {
		return nil
	}
	members := make([]AField, len(def.Fields))
	for i, field := range def.Fields {
		members[i] = AField{field.Name, aofTy(field.Ty)}
	}
	return members
}

// litOrds: the positions a literal (ALit) or literals (ALits) value may be at.
func litOrds(a *AVal) []int {
	if a.K == ALit {
		return []int{a.Ord}
	}
	return a.Ords
}

// ordsJoin: Lean `ordsJoin`, the positions of os then those of ps not in os (each consed in front
// of the accumulator, so a repeated join of the same literals changes nothing).
func ordsJoin(os, ps []int) []int {
	acc := append([]int{}, os...)
	for _, x := range ps {
		if !containsOrd(acc, x) {
			acc = append([]int{x}, acc...)
		}
	}
	return acc
}

func joinFields(fa, fb []AField) ([]AField, bool) {
	if len(fa) != len(fb) {
		return nil, false
	}
	out := make([]AField, len(fa))
	for i := range fa {
		if fa[i].Name != fb[i].Name {
			return nil, false
		}
		out[i] = AField{fa[i].Name, fa[i].V.join(fb[i].V)}
	}
	return out, true
}

// topOf: everything a value of type t may be, its declared range
// (R-00-VERIFY-5).
func topOf(t *Ty) *AVal {
	if t == nil {
		return aTop
	}
	switch t.K {
	case TRange, TDecimal:
		if t.Except {
			// a range with holes is known by its type, which keeps them (Lean `topOf`)
			return aofTy(t)
		}
		return anum(rng(t.Lo, t.Hi))
	case TIntegral:
		// a whole number of no known bound, never a float: `ofTy Integral`, so facts over
		// it are kept (numAV, finding #906); a condition narrows it to an interval
		return aofTy(t)
	case TList, TSet:
		return acoll(itvLen, topOf(t.Elem))
	case TMap:
		return adict(itvLen, topOf(t.Key), topOf(t.Val))
	case TIter:
		// an iterator yields values of its element type; its length is meaningless
		return acoll(itvTop, topOf(t.Elem))
	case TRecord:
		fs := make([]AField, len(t.Fields))
		for i, f := range t.Fields {
			fs[i] = AField{f.Name, topOf(f.Ty)}
		}
		return &AVal{K: ARecord, Fields: fs}
	case TOpt:
		return aopt(topOf(t.Elem))
	case TPosition:
		return anum(rng(bi(1), maxLength))
	case TFloat:
		return aflt(singleOf(t.Digits), fltKey(t.FLo), fltKey(t.FHi))
	case TUnion:
		// any member, each payload in its declared type (finding #894)
		ms := make([]AField, len(t.Fields))
		for i, m := range t.Fields {
			ms[i] = AField{m.Name, topOf(m.Ty)}
		}
		return atags(ms)
	}
	return aofTy(t)
}

// tagsAt: what a union abstraction knows of the payload of member tag: the
// join of its entries for tag, nothing when it lists none (Lean tagsAt).
func tagsAt(tag string, ms []AField) *AVal {
	r := aBot
	for i := len(ms) - 1; i >= 0; i-- {
		if ms[i].Name == tag {
			r = ms[i].V.join(r)
		}
	}
	return r
}

// codePointTy is Lean `codePointTy`: `CodePoint`, `0..0x10FFFF except
// 0xD800..0xDFFF` (R-02-CODE-2), never a surrogate; an element of a String,
// which is a `List(CodePoint)` (R-03-STRING-1).
func codePointTy() *Ty {
	return &Ty{K: TRange, Name: "CodePoint", Lo: bi(0), Hi: bi(0x10FFFF), Except: true,
		Ex: [][2]*big.Int{{bi(0xD800), bi(0xDFFF)}}}
}

// avalOf: the abstraction of a literal value.
func avalOf(v *Val) *AVal {
	switch v.K {
	case VInt:
		return anum(pt(v.N))
	case VDec:
		return anum(pt(v.N))
	case VBool:
		return abool(v.B)
	case VRecord:
		fs := make([]AField, len(v.Fields))
		for i, f := range v.Fields {
			fs[i] = AField{f.Name, avalOf(f.V)}
		}
		return &AVal{K: ARecord, Fields: fs}
	case VTagged:
		return atagged(v.Tag, avalOf(v.Payload))
	case VNone:
		return aopt(aBot)
	case VSome:
		return apresent(avalOf(v.Payload))
	case VList, VSet:
		e := aBot
		for _, x := range v.Elems {
			e = avalOf(x).join(e)
		}
		return acoll(ptI(int64(len(v.Elems))), e)
	case VMap:
		k, w := aBot, aBot
		for _, en := range v.Entries {
			k = avalOf(en[0]).join(k)
			w = avalOf(en[1]).join(w)
		}
		ks := make([]*Val, len(v.Entries))
		for i, en := range v.Entries {
			ks[i] = en[0]
		}
		return adictK(ptI(int64(len(v.Entries))), k, w, ks)
	case VFlt:
		if fnan(v.Bits) {
			return aTop
		}
		k := fltKey(v.Bits)
		return aflt(v.Single, k, k)
	case VLit:
		// an enumeration literal is known exactly (finding #971)
		return alit(v.Enum, v.Ord)
	}
	return aTop
}

// checked: does binding a value to t involve a logic check, here or inside?
func checked(t *Ty) bool {
	if t == nil {
		return false
	}
	switch t.K {
	case TRange, TDecimal, TFloat:
		return true
	case TList, TSet, TOpt, TIter:
		return checked(t.Elem)
	case TMap:
		return checked(t.Key) || checked(t.Val)
	case TRecord, TUnion:
		for _, f := range t.Fields {
			if checked(f.Ty) {
				return true
			}
		}
		return false
	case TOpaque:
		return t.Checked
	case TNamed:
		// a member of a recursive group (#897): taken to hold one (Lean `Ty.checked`)
		return true
	case TEnum:
		// a subset of an enumeration: a binding is proven to stay in the window (#2780)
		return t.Win != nil
	}
	return false
}

// missesAll: the interval is bounded and lies wholly below or above each
// excluded interval (Lean `Itv.missesAll`).
func missesAll(ex [][2]*big.Int, i Itv) bool {
	for _, p := range ex {
		if i.Lo == nil || i.Hi == nil {
			return false
		}
		if !(i.Hi.Cmp(p[0]) < 0 || p[1].Cmp(i.Lo) < 0) {
			return false
		}
	}
	return true
}

// Unproven is an undischarged obligation (E_UNPROVEN).
type Unproven struct {
	Msg string
	// Ceiling marks E_FLOAT_CEILING rather than E_UNPROVEN.
	Ceiling bool
	At      string
}

func (u *Unproven) Error() string {
	if u.Ceiling {
		return "E_FLOAT_CEILING: " + u.Msg
	}
	return "E_UNPROVEN: " + u.Msg
}

func unproven(format string, args ...any) *Unproven {
	return &Unproven{Msg: fmt.Sprintf(format, args...)}
}

func whyNote(v *AVal) string {
	if v != nil && v.K == ATop && v.Why != "" {
		return " (the value comes from " + v.Why + ", which the analysis does not model)"
	}
	return ""
}

// bindTo is obligation 1: binding v to t stays in range at every depth.
// It returns what is known after the binding.
func bindTo(what string, t *Ty, v *AVal) (*AVal, *Unproven) {
	if v.K == ABot {
		return aBot, nil
	}
	if t == nil {
		return v, nil
	}
	switch {
	case (t.K == TRange || t.K == TDecimal) && v.K == ANum:
		// a range with excluded intervals: the value misses each of them (R-02-EXCEPT-1)
		if v.I.subset(rng(t.Lo, t.Hi)) && missesAll(t.Ex, v.I) {
			return v, nil
		}
		return nil, unproven("RangeOverflow at %s: computed %s against %s..%s", what, v.I, t.Lo, t.Hi)
	case t.K == TIntegral && v.K == ANum:
		return v, nil
	case (t.K == TList || t.K == TSet || t.K == TIter) && v.K == AColl:
		e, err := bindTo(what, t.Elem, v.Elem)
		if err != nil {
			return nil, err
		}
		return acoll(v.I, e), nil
	case t.K == TMap && v.K == ADict:
		k, err := bindTo(what, t.Key, v.Key)
		if err != nil {
			return nil, err
		}
		w, err := bindTo(what, t.Val, v.Val)
		if err != nil {
			return nil, err
		}
		// binding a key of a confId type returns it unchanged (Lean `conform_id`),
		// so the keys the map holds stay its keys
		var ks []*Val
		if confId(t.Key) {
			ks = v.Keys
		}
		return adictK(v.I, k, w, ks), nil
	case t.K == TRecord && v.K == ARecord:
		if len(t.Fields) != len(v.Fields) {
			return nil, unproven("%s: record fields do not match", what)
		}
		fs := make([]AField, len(v.Fields))
		for i, f := range t.Fields {
			if f.Name != v.Fields[i].Name {
				return nil, unproven("%s: record fields do not match", what)
			}
			b, err := bindTo(what+"."+f.Name, f.Ty, v.Fields[i].V)
			if err != nil {
				return nil, err
			}
			fs[i] = AField{f.Name, b}
		}
		return &AVal{K: ARecord, Fields: fs}, nil
	case t.K == TOpt && v.K == AOpt:
		e, err := bindTo(what, t.Elem, v.Elem)
		if err != nil {
			return nil, err
		}
		return aopt(e), nil
	case t.K == TOpt && v.K == APresent:
		e, err := bindTo(what, t.Elem, v.Elem)
		if err != nil {
			return nil, err
		}
		return apresent(e), nil
	case t.K == TUnion && v.K == ATagged:
		for _, m := range t.Fields {
			if m.Name == v.Tag {
				p, err := bindTo(what, m.Ty, v.Elem)
				if err != nil {
					return nil, err
				}
				return atagged(v.Tag, p), nil
			}
		}
		return nil, unproven("%s: union has no member %s", what, v.Tag)
	case t.K == TUnion && v.K == ATags:
		// each listed member is one of the union's, its payload bound to
		// the member's type (Lean bindTags, finding #894)
		ms := make([]AField, len(v.Fields))
		for i, e := range v.Fields {
			found := false
			for _, m := range t.Fields {
				if m.Name == e.Name {
					p, err := bindTo(what, m.Ty, e.V)
					if err != nil {
						return nil, err
					}
					ms[i] = AField{e.Name, p}
					found = true
					break
				}
			}
			if !found {
				return nil, unproven("%s: union has no member %s", what, e.Name)
			}
		}
		return atags(ms), nil
	case t.K == TNamed && (v.K == ARecord || v.K == ATagged || v.K == ATags):
		// a member of a recursive group (#897): a record or union value is
		// bound to the member's closed definition (Lean `bindTo` .named)
		u := t.unfold()
		if v.K == ARecord {
			if u == nil || u.K != TRecord {
				return nil, unproven("%s: a record is not a value of %s", what, t.Name)
			}
			return bindTo(what, u, v)
		}
		if u == nil || u.K != TUnion {
			return nil, unproven("%s: a union value is not a value of %s", what, t.Name)
		}
		return bindTo(what, u, v)
	case t.K == TFloat && v.K == AFlt:
		if singleOf(t.Digits) == v.Single && fltKey(t.FLo).Cmp(v.Lo) <= 0 && v.Hi.Cmp(fltKey(t.FHi)) <= 0 &&
			negInfMag.Cmp(v.Lo) < 0 && v.Hi.Cmp(infMag) < 0 {
			return v, nil
		}
		return nil, unproven("RangeOverflow at %s: a float in %s..%s against %s..%s", what, fmtKey(v.Lo), fmtKey(v.Hi), fmtFlt(t.FLo), fmtFlt(t.FHi))
	case t.K == TFloat && v.K == AOfTy && v.Ty.K == TFloat:
		if singleOf(v.Ty.Digits) == singleOf(t.Digits) && fltKey(t.FLo).Cmp(fltKey(v.Ty.FLo)) <= 0 && fltKey(v.Ty.FHi).Cmp(fltKey(t.FHi)) <= 0 {
			return aofTy(t), nil
		}
		return nil, unproven("RangeOverflow at %s: a float in %s..%s against %s..%s", what, fmtFlt(v.Ty.FLo), fmtFlt(v.Ty.FHi), fmtFlt(t.FLo), fmtFlt(t.FHi))
	case t.K == TEnum && t.Win != nil && (v.K == ALit || v.K == ALits):
		// literals of the enumeration bound to a subset: each lies in its window (#2780)
		for _, o := range litOrds(v) {
			if o < t.Win[0] || o > t.Win[1] {
				return nil, unproven("%s: %s is not in the subset %s", what, enumLitName(t, o), t.Name)
			}
		}
		return v, nil
	case v.K == AOfTy:
		if t.Eq(v.Ty) || !checked(t) {
			return aofTy(t), nil
		}
		return nil, unproven("%s: a value of %s is not known to fit %s", what, v.Ty, t)
	}
	if checked(t) {
		return nil, unproven("%s: nothing is known that keeps it in %s%s", what, t, whyNote(v))
	}
	if v.K == ATop {
		return topOf(t), nil
	}
	return v, nil
}

func enumLitName(t *Ty, o int) string {
	if o >= 0 && o < len(t.Lits) {
		return t.Lits[o]
	}
	return fmt.Sprint(o)
}

func (a *AVal) String() string {
	switch a.K {
	case ABot:
		return "⊥"
	case ANum:
		return a.I.String()
	case ABool:
		if a.B {
			return "TRUE"
		}
		return "FALSE"
	case AColl:
		return fmt.Sprintf("coll(len %s, %s)", a.I, a.Elem)
	case ADict:
		return fmt.Sprintf("map(len %s, %s -> %s)", a.I, a.Key, a.Val)
	case AOpt:
		return "@" + a.Elem.String()
	case APresent:
		return "@!" + a.Elem.String()
	case AFlt:
		return fmtKey(a.Lo) + ".." + fmtKey(a.Hi)
	case AOfTy:
		return "a " + a.Ty.String()
	case ARecord:
		return "record"
	case ATagged:
		return a.Tag + "(" + a.Elem.String() + ")"
	case ALit:
		return fmt.Sprintf("%s'val(%d)", a.Tag, a.Ord)
	case ALits:
		return fmt.Sprintf("%s'val%v", a.Tag, a.Ords)
	case ATags:
		out := ""
		for i, m := range a.Fields {
			if i > 0 {
				out += " | "
			}
			out += m.Name + "(" + m.V.String() + ")"
		}
		return out
	}
	return "⊤"
}
