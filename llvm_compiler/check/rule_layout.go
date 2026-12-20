package check

import (
	"fmt"
	"math/big"

	"bravac/parse"
)

// Layouts (§16.11, findings #438, #570). A layout pairs with a type of
// the same name in its unit (R-16-LAYOUT-1) and is checked statically
// (R-16-LAYOUT-4, E_LAYOUT): every domain field placed exactly once,
// every derived field naming a field of the right kind and preceding it,
// every width holding its domain after offset and scale, enumeration and
// tag codes distinct and fitting, scales exact, the bits covered on every
// path through presence and list extents, and sentinels outside the
// domain whose bits they share. No field of a type without a layout
// (`Instant`, R-17-CLOCK-17). The body syntax is provisional
// (R-16-LAYOUT-3); a line of no recognised shape is E_LAYOUT. A
// `Layout.decode` / `Layout.encode` call needs a type with an explicit
// or default layout (R-16-LAYOUT-7).

// forEachLayout visits every layout declaration of the unit with the
// scope its name resolves in.
func (c *checker) forEachLayout(fn func(d *parse.LayoutDecl, scope *Scope)) {
	var visit func(n parse.Node, scope *Scope)
	visit = func(n parse.Node, scope *Scope) {
		switch d := n.(type) {
		case *parse.PackageDecl:
			inner := scope
			if s := c.cr.Scopes[d]; s != nil {
				inner = s
			}
			for _, m := range d.Decls {
				visit(m, inner)
			}
		case *parse.GatewayDecl:
			inner := scope
			if s := c.cr.Scopes[d]; s != nil {
				inner = s
			}
			for _, m := range d.Decls {
				visit(m, inner)
			}
		case *parse.LayoutDecl:
			fn(d, scope)
		}
	}
	for _, d := range c.file.Decls {
		visit(d, c.scope)
	}
}

// bindLayouts records each layout on its type (TypeInfo.Layout), the
// first one winning; checkLayout reports a second one.
func (c *checker) bindLayouts() {
	c.forEachLayout(func(d *parse.LayoutDecl, scope *Scope) {
		sym := scope.Lookup(d.Name.Name)
		if sym == nil || sym.Kind != SymType || sym.Type == nil {
			return
		}
		if sym.Type.Layout == nil {
			sym.Type.Layout = d
		}
	})
}

func (c *checker) checkLayouts() {
	c.forEachLayout(func(d *parse.LayoutDecl, scope *Scope) {
		c.checkLayout(d, scope)
	})
	c.checkLayoutCalls()
	c.checkJsonCalls()
}

func (c *checker) layoutErr(d *parse.LayoutDecl, span parse.Span, format string, args ...any) {
	c.errorf(span, "E_LAYOUT", "layout %q: %s", d.Name.Name, fmt.Sprintf(format, args...))
}

func (c *checker) checkLayout(d *parse.LayoutDecl, scope *Scope) {
	sym := scope.Lookup(d.Name.Name)
	if sym == nil || sym.Kind != SymType || sym.Type == nil {
		c.errorf(d.Name.Span, "E_LAYOUT",
			"layout %q has no type of the same name in this unit: a layout is paired with the type it lays out (R-16-LAYOUT-1)",
			d.Name.Name)
		return
	}
	ti := sym.Type
	if ti.Layout != nil && ti.Layout != d {
		c.layoutErr(d, d.Name.Span, "%s already has a layout: a type has at most one layout (R-16-LAYOUT-1)", d.Name.Name)
		return
	}
	if bad := typeWithoutLayout(c, ti, map[*TypeInfo]bool{}); bad != "" {
		c.errorf(d.Name.Span, "E_LAYOUT",
			"layout %q lays out a type containing %s, which has no layout: an Instant has no epoch and no encoding (R-17-CLOCK-17, R-17-CLOCK-12)",
			d.Name.Name, bad)
		return
	}
	switch ti.Kind {
	case TkGroup, TkClass:
		c.checkFieldLayout(d, ti)
	case TkUnion:
		c.checkUnionLayout(d, ti)
	default:
		c.layoutErr(d, d.Name.Span, "%s is not a group, class or union: a layout places the fields of a composite type, and a range or enumeration takes its width on the line that places it (R-16-LAYOUT-3)", d.Name.Name)
	}
}

// checkFieldLayout checks the layout of a group or class.
func (c *checker) checkFieldLayout(d *parse.LayoutDecl, ti *TypeInfo) {
	fields := map[string]*TypeInfo{}
	var order []string
	for _, f := range ti.Fields {
		fields[f.Name] = f.Type
		order = append(order, f.Name)
	}
	placed := map[string]bool{}
	derived := map[string]map[LayoutLineKind]bool{}
	for _, line := range d.Lines {
		sp := ParseLayoutLine(line)
		if sp.Bad != "" {
			c.layoutErr(d, line.Span, "this line's word %q is not part of a layout encoding (R-16-LAYOUT-3)", sp.Bad)
			continue
		}
		switch sp.Kind {
		case LyCount, LySize, LyPresent, LyTag:
			ft, ok := fields[sp.Name]
			if !ok {
				c.layoutErr(d, sp.NameSpan, "derived field %s(%s) names no field of %s (R-16-LAYOUT-4)",
					derivedWord(sp.Kind), sp.Name, d.Name.Name)
				continue
			}
			if placed[sp.Name] {
				c.layoutErr(d, line.Span, "derived field %s(%s) follows the field it describes; it must precede it so decoding is single-pass (R-16-LAYOUT-4)",
					derivedWord(sp.Kind), sp.Name)
			}
			if derived[sp.Name] == nil {
				derived[sp.Name] = map[LayoutLineKind]bool{}
			}
			if derived[sp.Name][sp.Kind] {
				c.layoutErr(d, line.Span, "%s(%s) is given twice: the bits would overlap (R-16-LAYOUT-4)", derivedWord(sp.Kind), sp.Name)
			}
			derived[sp.Name][sp.Kind] = true
			c.checkDerivedLine(d, sp, ft)
		case LyField, LyBare:
			ft, ok := fields[sp.Name]
			if !ok {
				c.layoutErr(d, sp.NameSpan, "%q is not a field of %s (R-16-LAYOUT-4)", sp.Name, d.Name.Name)
				continue
			}
			if placed[sp.Name] {
				c.layoutErr(d, sp.NameSpan, "field %q is placed twice: every domain field is placed exactly once (R-16-LAYOUT-4)", sp.Name)
				continue
			}
			placed[sp.Name] = true
			c.checkFieldLine(d, sp, ft, derived[sp.Name])
		case LyConst, LyReserved, LyPeek:
			c.checkConstantLine(d, sp)
		case LyAlign:
		case LyVariant:
			c.layoutErr(d, line.Span, "`variant` places a union's variant body; it belongs to a union's own layout (R-16-LAYOUT-3)")
		default:
			c.layoutErr(d, line.Span, "this line is neither a domain field, a derived field nor a wire constant (R-16-LAYOUT-3)")
		}
	}
	for _, name := range order {
		if !placed[name] {
			c.layoutErr(d, d.Name.Span, "field %q is not placed: every domain field is placed exactly once (R-16-LAYOUT-4)", name)
		}
	}
}

func (c *checker) checkConstantLine(d *parse.LayoutDecl, sp LayoutLineSpec) {
	if sp.Width <= 0 || sp.Width > 64 {
		c.layoutErr(d, sp.Span, "a wire constant takes a width of 1 to 64 bits (R-16-LAYOUT-3)")
		return
	}
	if sp.Kind == LyReserved {
		return
	}
	if sp.Value == nil {
		c.layoutErr(d, sp.Span, "a wire constant gives its value: N bits = K (R-16-LAYOUT-3)")
	} else if !fitsUnsigned(sp.Value, sp.Width) {
		c.layoutErr(d, sp.Span, "the constant %s does not fit %d bits (R-16-LAYOUT-4)", sp.Value, sp.Width)
	}
}

func derivedWord(k LayoutLineKind) string {
	switch k {
	case LyCount:
		return "count"
	case LySize:
		return "size"
	case LyPresent:
		return "present"
	case LyTag:
		return "tag"
	}
	return "?"
}

// checkDerivedLine checks a derived wire field against its subject.
func (c *checker) checkDerivedLine(d *parse.LayoutDecl, sp LayoutLineSpec, ft *TypeInfo) {
	switch sp.Kind {
	case LyCount:
		if ft == nil || (ft.Kind != TkSequence && !IsText(ft)) {
			c.layoutErr(d, sp.Span, "count(%s) counts the elements of a List field; %s is not one (R-16-LAYOUT-3)", sp.Name, sp.Name)
			return
		}
		if !sp.Varint && (sp.Width <= 0 || sp.Width > 63) {
			c.layoutErr(d, sp.Span, "count(%s) takes a width of 1 to 63 bits or `varint` (R-16-LAYOUT-3)", sp.Name)
			return
		}
		if ft.BoundedCap > 0 && !sp.Varint && !fitsUnsigned(big.NewInt(ft.BoundedCap), sp.Width) {
			c.layoutErr(d, sp.Span, "count(%s): %d bits do not hold the capacity %d of its bounded type (R-16-LAYOUT-4)", sp.Name, sp.Width, ft.BoundedCap)
		}
	case LyPresent:
		if ft == nil || ft.Kind != TkRef {
			c.layoutErr(d, sp.Span, "present(%s) gives the presence of an @T field; %s is not one (R-16-LAYOUT-3)", sp.Name, sp.Name)
			return
		}
		if sp.Sentinel == nil && (sp.Width <= 0 || sp.Width > 63) {
			c.layoutErr(d, sp.Span, "present(%s) takes a width (`1 bit`) or a sentinel (`unless K`) (R-16-LAYOUT-3)", sp.Name)
		}
	case LyTag:
		if ft == nil || ft.Kind != TkUnion {
			c.layoutErr(d, sp.Span, "tag(%s) gives the tag of a union field; %s is not one (R-16-LAYOUT-3)", sp.Name, sp.Name)
			return
		}
		c.checkTagCodes(d, sp, ft)
	case LySize:
		if sp.Width <= 0 || sp.Width > 63 {
			c.layoutErr(d, sp.Span, "size(%s) takes a width of 1 to 63 bits (R-16-LAYOUT-3)", sp.Name)
		}
	}
}

// checkTagCodes checks a union tag line: codes name the variants, are
// distinct and fit the width (R-16-LAYOUT-4).
func (c *checker) checkTagCodes(d *parse.LayoutDecl, sp LayoutLineSpec, ut *TypeInfo) {
	if sp.Width <= 0 || sp.Width > 63 {
		c.layoutErr(d, sp.Span, "tag(%s) takes a width of 1 to 63 bits (R-16-LAYOUT-3)", sp.Name)
		return
	}
	var names []string
	for _, uc := range ut.Cases {
		names = append(names, uc.Name)
	}
	codes, ok := c.layoutCodes(d, sp, names, nil)
	if !ok {
		return
	}
	for i, v := range codes {
		if !fitsUnsigned(v, sp.Width) {
			c.layoutErr(d, sp.Span, "tag(%s): the code %s of %s does not fit %d bits (R-16-LAYOUT-4)", sp.Name, v, names[i], sp.Width)
		}
	}
}

// layoutCodes returns the code of each member: the listed codes when the
// line lists them (every member, each once, distinct), else defaults.
func (c *checker) layoutCodes(d *parse.LayoutDecl, sp LayoutLineSpec, names []string, defaults []*big.Int) ([]*big.Int, bool) {
	out, problems := LayoutCodesFor(sp, names, defaults)
	for _, p := range problems {
		c.layoutErr(d, p.Span, "%s (R-16-LAYOUT-4)", p.Msg)
	}
	return out, len(problems) == 0
}

// LayoutCodeProblem is one defect of a code list.
type LayoutCodeProblem struct {
	Span parse.Span
	Msg  string
}

// LayoutCodesFor resolves the code of each member (names, in ordinal
// order): the line's listed codes, which name every member once with
// distinct non-negative codes, or the defaults (declaration order when
// defaults is nil).
func LayoutCodesFor(sp LayoutLineSpec, names []string, defaults []*big.Int) ([]*big.Int, []LayoutCodeProblem) {
	out := make([]*big.Int, len(names))
	if len(sp.Codes) == 0 {
		for i := range names {
			if defaults != nil {
				out[i] = defaults[i]
			} else {
				out[i] = big.NewInt(int64(i))
			}
		}
		return out, nil
	}
	var probs []LayoutCodeProblem
	index := map[string]int{}
	for i, n := range names {
		index[n] = i
	}
	seen := map[string]string{}
	for _, cd := range sp.Codes {
		i, found := index[cd.Name]
		switch {
		case !found:
			probs = append(probs, LayoutCodeProblem{cd.Span, fmt.Sprintf("the code list names %s, which is not a member", cd.Name)})
		case out[i] != nil:
			probs = append(probs, LayoutCodeProblem{cd.Span, fmt.Sprintf("%s is given two codes", cd.Name)})
		case seen[cd.Value.String()] != "":
			probs = append(probs, LayoutCodeProblem{cd.Span, fmt.Sprintf("%s and %s share the code %s: codes are distinct", seen[cd.Value.String()], cd.Name, cd.Value)})
		case cd.Value.Sign() < 0:
			probs = append(probs, LayoutCodeProblem{cd.Span, fmt.Sprintf("the code of %s is negative", cd.Name)})
		default:
			seen[cd.Value.String()] = cd.Name
			out[i] = cd.Value
		}
	}
	for i, n := range names {
		if out[i] == nil && len(probs) == 0 {
			probs = append(probs, LayoutCodeProblem{sp.Span, fmt.Sprintf("the code list gives no code for %s: a code list covers every member", n)})
		}
	}
	return out, probs
}

// checkFieldLine checks the line that places a domain field.
func (c *checker) checkFieldLine(d *parse.LayoutDecl, sp LayoutLineSpec, ft *TypeInfo, derived map[LayoutLineKind]bool) {
	if ft == nil {
		return
	}
	switch ft.Kind {
	case TkRef:
		if sp.Kind == LyField && !derived[LyPresent] {
			c.layoutErr(d, sp.Span, "%s is optional (@T) and placed with a width, but no present(%s) line precedes it: its bits are undetermined when it is absent (R-16-LAYOUT-4)", sp.Name, sp.Name)
			return
		}
		pres := c.derivedLine(d, LyPresent, sp.Name)
		if pres != nil && pres.Sentinel != nil {
			if sp.Kind != LyField || sp.Width <= 0 {
				c.layoutErr(d, sp.Span, "present(%s) is a sentinel, so %s shares its bits: place it with a width (R-16-LAYOUT-4)", sp.Name, sp.Name)
				return
			}
			c.checkScalarLine(d, sp, ft.Elem, pres.Sentinel)
			return
		}
		if sp.Kind == LyField {
			c.checkScalarLine(d, sp, ft.Elem, nil)
		} else {
			c.checkHasLayout(d, sp, ft.Elem)
		}
	case TkSequence:
		extents := 0
		if derived[LyCount] || c.derivedLine(d, LyCount, sp.Name) != nil {
			extents++
		}
		if sp.Times >= 0 {
			extents++
		}
		if sp.ToEnd {
			extents++
		}
		if sp.Until != nil {
			extents++
		}
		if extents > 1 {
			c.layoutErr(d, sp.Span, "%s's extent is given more than once (count, times, to end, until): the bits would overlap (R-16-LAYOUT-4)", sp.Name)
		}
		if IsText(ft) && sp.Kind == LyField {
			c.layoutErr(d, sp.Span, "a String field is placed bare: its layout is UTF-8 (R-16-LAYOUT-7)")
			return
		}
		if sp.Kind == LyBare {
			c.checkHasLayout(d, sp, ft)
			return
		}
		if extents == 0 {
			c.layoutErr(d, sp.Span, "the extent of %s is not determined: give count(%s), `N times`, `to end` or `until K`, or place it bare for its default layout (R-16-LAYOUT-4)", sp.Name, sp.Name)
		}
		if !sp.Each && sp.Width >= 0 {
			c.layoutErr(d, sp.Span, "a List field's width is per element: write `%d bits each` (R-16-LAYOUT-3)", sp.Width)
			return
		}
		if sp.Each {
			c.checkScalarLine(d, sp, seqElementType(ft), sp.Until)
		} else {
			c.checkHasLayout(d, sp, seqElementType(ft))
		}
	case TkGroup, TkClass, TkUnion:
		if sp.Kind == LyField {
			c.layoutErr(d, sp.Span, "%s is a %s and is placed bare: it uses its type's own layout (R-16-LAYOUT-3)", sp.Name, kindWord(ft))
			return
		}
		c.checkHasLayout(d, sp, ft)
	default:
		if sp.Kind == LyBare {
			c.checkHasLayout(d, sp, ft)
			return
		}
		c.checkScalarLine(d, sp, ft, nil)
	}
}

func kindWord(t *TypeInfo) string {
	switch t.Kind {
	case TkGroup:
		return "group"
	case TkClass:
		return "class"
	case TkUnion:
		return "union"
	}
	return "type"
}

// derivedLine returns the layout's derived line of the kind for name,
// or nil.
func (c *checker) derivedLine(d *parse.LayoutDecl, kind LayoutLineKind, name string) *LayoutLineSpec {
	for _, line := range d.Lines {
		sp := ParseLayoutLine(line)
		if sp.Kind == kind && sp.Name == name {
			return &sp
		}
	}
	return nil
}

func (c *checker) checkHasLayout(d *parse.LayoutDecl, sp LayoutLineSpec, ft *TypeInfo) {
	if what := LayoutMissing(ft); what != "" {
		c.layoutErr(d, sp.Span, "%s is placed bare, but its type contains %s, which has no default layout (R-16-LAYOUT-7)", sp.Name, what)
	}
}

// LayoutDomain is the set of stored values a scalar line encodes: the
// interval Lo..Hi, or the Codes of an enumeration.
type LayoutDomain struct {
	Lo, Hi *big.Int
	Codes  []*big.Int
}

func (dm LayoutDomain) contains(v *big.Int) bool {
	if dm.Codes != nil {
		for _, c := range dm.Codes {
			if c.Cmp(v) == 0 {
				return true
			}
		}
		return false
	}
	return v.Cmp(dm.Lo) >= 0 && v.Cmp(dm.Hi) <= 0
}

// checkScalarLine checks a scalar field (or List element) encoding: a
// width, codes, offset, scale and sentinel (R-16-LAYOUT-4).
func (c *checker) checkScalarLine(d *parse.LayoutDecl, sp LayoutLineSpec, ft *TypeInfo, sentinel *big.Int) {
	if ft == nil {
		return
	}
	if sp.Ieee || ft.Kind == TkReal {
		if sentinel != nil {
			c.layoutErr(d, sp.Span, "%s: an ieee field takes no sentinel; use present(%s) with its own bits (R-16-LAYOUT-4)", sp.Name, sp.Name)
			return
		}
		c.checkIeeeLine(d, sp, ft)
		return
	}
	if sp.Varint {
		if ft.Kind != TkRange && ft.Kind != TkByte {
			c.layoutErr(d, sp.Span, "%s: varint encodes a non-negative integer range (R-16-LAYOUT-3)", sp.Name)
		} else if ft.Low < 0 {
			c.layoutErr(d, sp.Span, "%s: varint encodes a non-negative integer range; this one admits negatives (R-16-LAYOUT-3)", sp.Name)
		}
		return
	}
	if sp.Width <= 0 {
		c.layoutErr(d, sp.Span, "%s takes a width (`N bits`) (R-16-LAYOUT-3)", sp.Name)
		return
	}
	if sp.Width > 128 {
		c.layoutErr(d, sp.Span, "%s: a field is at most 128 bits wide, the widest integer storage (R-02-INT_RANGE-3) (R-16-LAYOUT-3)", sp.Name)
		return
	}
	dm, ok := c.layoutStoredDomain(d, sp, ft)
	if !ok {
		return
	}
	var min, max big.Int
	if sp.Signed {
		min.Lsh(big.NewInt(1), uint(sp.Width-1))
		min.Neg(&min)
		max.Lsh(big.NewInt(1), uint(sp.Width-1))
		max.Sub(&max, big.NewInt(1))
	} else {
		max.Lsh(big.NewInt(1), uint(sp.Width))
		max.Sub(&max, big.NewInt(1))
	}
	if dm.Codes != nil {
		for _, v := range dm.Codes {
			if v.Cmp(&min) < 0 || v.Cmp(&max) > 0 {
				c.layoutErr(d, sp.Span, "%s takes %d bits, which do not hold the code %s (R-16-LAYOUT-4)", sp.Name, sp.Width, v)
				return
			}
		}
	} else if dm.Lo.Cmp(&min) < 0 || dm.Hi.Cmp(&max) > 0 {
		c.layoutErr(d, sp.Span, "field %q takes %d bits, which do not hold its domain (stored %s..%s; %d bits hold %s..%s) (R-16-LAYOUT-4)",
			sp.Name, sp.Width, dm.Lo, dm.Hi, sp.Width, &min, &max)
		return
	}
	if sentinel != nil {
		if sentinel.Cmp(&min) < 0 || sentinel.Cmp(&max) > 0 {
			c.layoutErr(d, sp.Span, "the sentinel %s does not fit the %d bits of %s it shares (R-16-LAYOUT-4)", sentinel, sp.Width, sp.Name)
			return
		}
		if dm.contains(sentinel) {
			c.layoutErr(d, sp.Span, "the sentinel %s lies inside the encoded domain of %s, so a present value would read as absent (R-16-LAYOUT-4)", sentinel, sp.Name)
		}
	}
}

// layoutStoredDomain computes the stored values of a scalar line.
func (c *checker) layoutStoredDomain(d *parse.LayoutDecl, sp LayoutLineSpec, ft *TypeInfo) (LayoutDomain, bool) {
	dm, msg := LayoutStoredDomain(sp, ft)
	if msg != "" {
		c.layoutErr(d, sp.Span, "%s", msg)
		return LayoutDomain{}, false
	}
	return dm, true
}

// LayoutStoredDomain computes the stored values of a scalar line, or a
// message naming the defect.
func LayoutStoredDomain(sp LayoutLineSpec, ft *TypeInfo) (LayoutDomain, string) {
	if sp.Scale != nil && ft.Kind != TkDecimal {
		return LayoutDomain{}, fmt.Sprintf("%s: a scale (`in U`) applies to a delta type (R-16-LAYOUT-3)", sp.Name)
	}
	if ft.Kind == TkEnum {
		if sp.Offset != nil {
			return LayoutDomain{}, fmt.Sprintf("%s: an enumeration takes codes, not an offset (R-16-LAYOUT-3)", sp.Name)
		}
		names, defaults := EnumLayoutMembers(ft)
		codes, probs := LayoutCodesFor(sp, names, defaults)
		if len(probs) > 0 {
			return LayoutDomain{}, probs[0].Msg + " (R-16-LAYOUT-4)"
		}
		return LayoutDomain{Codes: codes}, ""
	}
	if len(sp.Codes) > 0 {
		return LayoutDomain{}, fmt.Sprintf("%s: a code list applies to an enumeration (R-16-LAYOUT-3)", sp.Name)
	}
	var lo, hi *big.Int
	if ft.Kind == TkDecimal {
		if sp.Scale == nil {
			return LayoutDomain{}, fmt.Sprintf("%s is a delta type: give its scale (`in U`) (R-16-LAYOUT-3)", sp.Name)
		}
		mult, exact := LayoutScaleMultiple(sp.Scale, ft.DecScale)
		if !exact {
			return LayoutDomain{}, fmt.Sprintf("%s: the scale %s is not an exact multiple of its delta 10**-%d (R-16-LAYOUT-4)", sp.Name, sp.Scale.RatString(), ft.DecScale)
		}
		if !ft.HasRealBounds {
			return LayoutDomain{}, fmt.Sprintf("%s's delta type has no bounds a width can hold (R-16-LAYOUT-4)", sp.Name)
		}
		dlo, dhi := ft.DecimalUnits()
		lo = ceilDiv(dlo, mult)
		hi = floorDiv(dhi, mult)
	} else {
		var ok bool
		lo, hi, ok = LayoutScalarBounds(ft)
		if !ok {
			return LayoutDomain{}, fmt.Sprintf("%s's type has no finite domain a width can hold (R-16-LAYOUT-4)", sp.Name)
		}
	}
	if sp.Offset != nil {
		lo = new(big.Int).Sub(lo, sp.Offset)
		hi = new(big.Int).Sub(hi, sp.Offset)
	}
	return LayoutDomain{Lo: lo, Hi: hi}, ""
}

// LayoutScalarBounds is the value interval of a range-like scalar type.
func LayoutScalarBounds(ft *TypeInfo) (*big.Int, *big.Int, bool) {
	switch ft.Kind {
	case TkBoolean:
		return big.NewInt(0), big.NewInt(1), true
	case TkByte:
		return big.NewInt(0), big.NewInt(255), true
	case TkChar:
		if ft.CharSubset {
			return big.NewInt(ft.Low), big.NewInt(ft.High), true
		}
		return big.NewInt(0), big.NewInt(0x10FFFF), true
	case TkRange:
		return big.NewInt(ft.Low), big.NewInt(ft.High), true
	case TkIntegral, TkCountable:
		if ft.WideLow != nil && ft.WideHigh != nil {
			return new(big.Int).Set(ft.WideLow), new(big.Int).Set(ft.WideHigh), true
		}
		if ft.WordHigh != 0 {
			return new(big.Int).SetUint64(ft.WordLow), new(big.Int).SetUint64(ft.WordHigh), true
		}
		if ft.HwBits > 0 && ft.HwBits <= 64 {
			if ft.HwSigned {
				lo := new(big.Int).Lsh(big.NewInt(1), uint(ft.HwBits-1))
				hi := new(big.Int).Sub(lo, big.NewInt(1))
				return lo.Neg(lo), hi, true
			}
			hi := new(big.Int).Lsh(big.NewInt(1), uint(ft.HwBits))
			return big.NewInt(0), hi.Sub(hi, big.NewInt(1)), true
		}
	}
	return nil, nil, false
}

// EnumLayoutMembers returns an enumeration's members in ordinal order
// and their default codes (R-16-LAYOUT-7): declaration order, a `code`
// enumeration's member numbers, a subset counted from its first member.
func EnumLayoutMembers(ft *TypeInfo) ([]string, []*big.Int) {
	names := ft.EnumNames
	lo := 0
	if ft.EnumSubset && ft.High >= ft.Low && int(ft.High) < len(names) {
		lo = int(ft.Low)
		names = names[ft.Low : ft.High+1]
	}
	codes := make([]*big.Int, len(names))
	for i := range names {
		if ft.EnumCodes != nil && lo+i < len(ft.EnumCodes) {
			codes[i] = big.NewInt(ft.EnumCodes[lo+i])
		} else {
			codes[i] = big.NewInt(int64(i))
		}
	}
	return names, codes
}

// LayoutScaleMultiple returns U / 10**-k, the stored unit counted in the
// delta's steps, and whether it is a whole number (R-16-LAYOUT-4).
func LayoutScaleMultiple(u *big.Rat, k int) (*big.Int, bool) {
	p := new(big.Int).Exp(big.NewInt(10), big.NewInt(int64(k)), nil)
	m := new(big.Rat).Mul(u, new(big.Rat).SetInt(p))
	if !m.IsInt() || m.Sign() <= 0 {
		return nil, false
	}
	return new(big.Int).Set(m.Num()), true
}

// DecimalUnits is the declared bounds of a delta type in its i128 storage
// domain (units of 10**-DecScale), read from the exact literal bounds when
// the resolver kept them and from the binary64 reading otherwise.
func (ti *TypeInfo) DecimalUnits() (lo, hi *big.Int) {
	return ti.decimalUnit(ti.ExactLow, ti.RealLow), ti.decimalUnit(ti.ExactHigh, ti.RealHigh)
}

func (ti *TypeInfo) decimalUnit(exact *big.Rat, f float64) *big.Int {
	if exact == nil {
		return decimalBoundScaled(f, ti.DecScale)
	}
	return ratUnits(exact, ti.DecScale)
}

// ratUnits is r in units of 10**-k, rounded to nearest.
func ratUnits(r *big.Rat, k int) *big.Int {
	p := new(big.Int).Exp(big.NewInt(10), big.NewInt(int64(k)), nil)
	s := new(big.Rat).Mul(r, new(big.Rat).SetInt(p))
	twice := new(big.Int).Mul(s.Num(), big.NewInt(2))
	twice.Add(twice, s.Denom())
	return floorDiv(twice, new(big.Int).Mul(s.Denom(), big.NewInt(2)))
}

// decimalBoundScaled is a delta bound in its i128 storage domain.
func decimalBoundScaled(f float64, k int) *big.Int {
	r := new(big.Rat).SetFloat64(f)
	if r == nil {
		return big.NewInt(0)
	}
	p := new(big.Int).Exp(big.NewInt(10), big.NewInt(int64(k)), nil)
	r.Mul(r, new(big.Rat).SetInt(p))
	// Round to nearest: the declared bound is a decimal of k places.
	twice := new(big.Int).Mul(r.Num(), big.NewInt(2))
	twice.Add(twice, r.Denom())
	return floorDiv(twice, new(big.Int).Mul(r.Denom(), big.NewInt(2)))
}

// floorDiv is a / b rounded down, b > 0 (big.Int.Div is Euclidean).
func floorDiv(a, b *big.Int) *big.Int {
	return new(big.Int).Div(a, b)
}

// ceilDiv is a / b rounded up, b > 0.
func ceilDiv(a, b *big.Int) *big.Int {
	q, m := new(big.Int).DivMod(a, b, new(big.Int))
	if m.Sign() != 0 {
		q.Add(q, big.NewInt(1))
	}
	return q
}

func fitsUnsigned(v *big.Int, width int64) bool {
	if v.Sign() < 0 {
		return false
	}
	return int64(v.BitLen()) <= width
}

// checkUnionLayout checks a union's own layout: one tag line naming the
// union, then `variant` (R-16-LAYOUT-3).
func (c *checker) checkUnionLayout(d *parse.LayoutDecl, ut *TypeInfo) {
	tags, variants, sizes := 0, 0, 0
	for _, line := range d.Lines {
		sp := ParseLayoutLine(line)
		if sp.Bad != "" {
			c.layoutErr(d, line.Span, "this line's word %q is not part of a layout encoding (R-16-LAYOUT-3)", sp.Bad)
			continue
		}
		switch sp.Kind {
		case LyTag:
			if sp.Name != d.Name.Name {
				c.layoutErr(d, sp.NameSpan, "in a union's own layout the tag is tag(%s) (R-16-LAYOUT-3)", d.Name.Name)
				continue
			}
			if variants > 0 {
				c.layoutErr(d, line.Span, "tag(%s) follows the variant body; it must precede it so decoding is single-pass (R-16-LAYOUT-4)", d.Name.Name)
			}
			tags++
			c.checkTagCodes(d, sp, ut)
		case LySize:
			// size(U): the extent of the variant body (finding #630).
			switch {
			case sp.Name != d.Name.Name:
				c.layoutErr(d, sp.NameSpan, "in a union's own layout the size is size(%s), the extent of its variant body (R-16-LAYOUT-3)", d.Name.Name)
			case sizes > 0:
				c.layoutErr(d, line.Span, "size(%s) is given more than once (R-16-LAYOUT-4)", d.Name.Name)
			case variants > 0:
				c.layoutErr(d, line.Span, "size(%s) follows the variant body; it must precede it so decoding is single-pass (R-16-LAYOUT-4)", d.Name.Name)
			case sp.Width <= 0 || sp.Width > 64:
				c.layoutErr(d, line.Span, "size(%s) takes a width of 1 to 64 bits (R-16-LAYOUT-3)", d.Name.Name)
			}
			sizes++
		case LyVariant:
			variants++
		case LyConst, LyReserved, LyPeek:
			c.checkConstantLine(d, sp)
		case LyAlign:
		default:
			c.layoutErr(d, line.Span, "a union's own layout holds its tag, its size, wire constants and `variant` (R-16-LAYOUT-3)")
		}
	}
	if tags != 1 {
		c.layoutErr(d, d.Name.Span, "a union's layout gives its tag exactly once (tag(%s): N bits) (R-16-LAYOUT-4)", d.Name.Name)
	}
	if variants != 1 {
		c.layoutErr(d, d.Name.Span, "a union's layout places its variant body exactly once (`variant`) (R-16-LAYOUT-4)")
	}
	for _, uc := range ut.Cases {
		for _, f := range uc.Fields {
			if what := LayoutMissing(f.Type); what != "" {
				c.layoutErr(d, d.Name.Span, "variant %s's field %s contains %s, which has no default layout (R-16-LAYOUT-7)", uc.Name, f.Name, what)
			}
		}
	}
}

// typeWithoutLayout names a type that has no layout inside ti (Instant,
// R-17-CLOCK-17), or "".
func typeWithoutLayout(c *checker, ti *TypeInfo, seen map[*TypeInfo]bool) string {
	if ti == nil || seen[ti] {
		return ""
	}
	seen[ti] = true
	if c.isTimeType(ti, "Instant") {
		return "Instant"
	}
	for _, f := range ti.Fields {
		if n := typeWithoutLayout(c, f.Type, seen); n != "" {
			return n
		}
	}
	for _, uc := range ti.Cases {
		for _, f := range uc.Fields {
			if n := typeWithoutLayout(c, f.Type, seen); n != "" {
				return n
			}
		}
	}
	if ti.Elem != nil {
		return typeWithoutLayout(c, ti.Elem, seen)
	}
	return ""
}

// LayoutMissing names the part of ti that has neither an explicit nor a
// default layout (R-16-LAYOUT-7: a real type, Set, Map, a class without
// a layout, a function value, a channel, an unbounded Integral), or "".
// A CodePoint's default layout is its code in 21 bits (R-02-CODE-1).
func LayoutMissing(ti *TypeInfo) string {
	return layoutMissing(ti, map[*TypeInfo]bool{})
}

func layoutMissing(ti *TypeInfo, seen map[*TypeInfo]bool) string {
	if ti == nil || seen[ti] {
		return ""
	}
	seen[ti] = true
	if IsText(ti) {
		return "" // a String's default layout is UTF-8 (R-16-LAYOUT-7)
	}
	switch ti.Kind {
	case TkBoolean, TkByte, TkEnum, TkRange, TkChar:
		return ""
	case TkIntegral, TkCountable:
		if _, _, ok := LayoutScalarBounds(ti); ok {
			return ""
		}
		return "Integral"
	case TkReal:
		if _, ok := IeeeLayoutWidth(ti); ok {
			return ""
		}
		return "a real type"
	case TkDecimal:
		if _, _, ok := LayoutDecimalBounds(ti); ok {
			return ""
		}
		return "a delta type"
	case TkSet:
		return "a Set"
	case TkCollection:
		return "a Map"
	case TkFunc:
		return "a function value"
	case TkChannel:
		return "a channel"
	case TkClass:
		if ti.Layout == nil {
			return "a class"
		}
		return layoutMissingExplicit(ti, seen)
	case TkSequence:
		return layoutMissing(seqElementType(ti), seen)
	case TkRef:
		return layoutMissing(ti.Elem, seen)
	case TkGroup:
		if ti.Layout != nil {
			return layoutMissingExplicit(ti, seen)
		}
		for _, f := range ti.Fields {
			if w := layoutMissing(f.Type, seen); w != "" {
				return w
			}
		}
	case TkUnion:
		for _, uc := range ti.Cases {
			for _, f := range uc.Fields {
				if w := layoutMissing(f.Type, seen); w != "" {
					return w
				}
			}
		}
	default:
		return "a type with no layout"
	}
	return ""
}

// layoutMissingExplicit checks the fields an explicit layout places
// bare (their type's own layout); fields placed with an encoding are
// covered by the layout's own checks.
func layoutMissingExplicit(ti *TypeInfo, seen map[*TypeInfo]bool) string {
	bare := map[string]bool{}
	for _, line := range ti.Layout.Lines {
		if sp := ParseLayoutLine(line); sp.Kind == LyBare {
			bare[sp.Name] = true
		}
	}
	for _, f := range ti.Fields {
		if bare[f.Name] {
			if w := layoutMissing(f.Type, seen); w != "" {
				return w
			}
		}
	}
	return ""
}

// LayoutEncodeIsPartial reports whether encode of ti can fail, so it
// returns Result(List(Byte), LayoutEncodeError) (R-16-LAYOUT-6): a list
// counted by a fixed-width field (unless a bounded type's capacity fits
// it), a fixed repetition, a size field, a list ended by a terminator
// value or by the message end, or a scale coarser than its delta.
func LayoutEncodeIsPartial(ti *TypeInfo) bool {
	return layoutPartial(ti, map[*TypeInfo]bool{})
}

func layoutPartial(ti *TypeInfo, seen map[*TypeInfo]bool) bool {
	if ti == nil || seen[ti] {
		return false
	}
	seen[ti] = true
	switch ti.Kind {
	case TkSequence:
		return layoutPartial(seqElementType(ti), seen)
	case TkRef:
		return layoutPartial(ti.Elem, seen)
	case TkGroup, TkClass:
		if ti.Layout == nil {
			for _, f := range ti.Fields {
				if layoutPartial(f.Type, seen) {
					return true
				}
			}
			return false
		}
		fields := map[string]*TypeInfo{}
		for _, f := range ti.Fields {
			fields[f.Name] = f.Type
		}
		for _, line := range ti.Layout.Lines {
			sp := ParseLayoutLine(line)
			ft := fields[sp.Name]
			switch sp.Kind {
			case LyCount:
				if !sp.Varint && !(ft != nil && ft.BoundedCap > 0 && fitsUnsigned(big.NewInt(ft.BoundedCap), sp.Width)) {
					return true
				}
			case LySize:
				return true
			case LyField:
				if sp.Times >= 0 || sp.Until != nil || sp.ToEnd {
					return true
				}
				inner := ft
				if inner != nil && inner.Kind == TkRef {
					inner = inner.Elem
				}
				if inner != nil && inner.Kind == TkSequence {
					inner = seqElementType(inner)
				}
				if sp.Scale != nil && inner != nil && inner.Kind == TkDecimal {
					if m, ok := LayoutScaleMultiple(sp.Scale, inner.DecScale); ok && m.Cmp(big.NewInt(1)) != 0 {
						return true
					}
				}
			case LyBare:
				if ft != nil && layoutPartial(ft, seen) {
					return true
				}
			}
		}
	case TkUnion:
		if ti.Layout != nil {
			for _, line := range ti.Layout.Lines {
				if ParseLayoutLine(line).Kind == LySize {
					return true // size(U) can exceed its width
				}
			}
		}
		for _, uc := range ti.Cases {
			for _, f := range uc.Fields {
				if layoutPartial(f.Type, seen) {
					return true
				}
			}
		}
	}
	return false
}

// LayoutByteFormPartialToEnd reports a top-level `to end` List field of
// ti's explicit layout, with no size(...) line, whose `W bits each`
// elements do not fill whole bytes (W mod 8 <> 0). In the byte form
// (Layout.decode over List(Byte), Layout.encode) the message ends on a
// byte boundary, so such a list cannot round-trip (R-16-LAYOUT-13,
// finding #630): it returns the field name and W, or "".
func LayoutByteFormPartialToEnd(ti *TypeInfo) (string, int64) {
	if ti == nil || (ti.Kind != TkGroup && ti.Kind != TkClass) || ti.Layout == nil {
		return "", 0
	}
	sized := map[string]bool{}
	var specs []LayoutLineSpec
	for _, line := range ti.Layout.Lines {
		sp := ParseLayoutLine(line)
		if sp.Kind == LySize {
			sized[sp.Name] = true
		}
		specs = append(specs, sp)
	}
	for _, sp := range specs {
		if sp.Kind == LyField && sp.ToEnd && sp.Each && sp.Width > 0 && sp.Width%8 != 0 && !sized[sp.Name] {
			return sp.Name, sp.Width
		}
	}
	return "", 0
}

// LayoutCallOp finds compiler-provided layout operations, including the
// wire metadata queries used by remote links.
func LayoutCallOp(cr *CheckResult, x *parse.CallExpr) string {
	lookup := func(pkg, name string) string {
		if pkg == "Layout" && (name == "decode" || name == "encode" || name == "encode_checked") {
			return name
		}
		if pkg == "LinkProtocol" && (name == "fingerprint_of" || name == "maximum_size_of") {
			return name
		}
		return ""
	}
	switch f := x.Func.(type) {
	case *parse.MemberExpr:
		obj, ok := f.Object.(*parse.IdentExpr)
		if !ok {
			return ""
		}
		sym := cr.Refs[obj]
		if sym == nil || sym.Kind != SymPackage {
			return ""
		}
		return lookup(sym.Name, f.Member.Name)
	case *parse.IdentExpr:
		sym := cr.Overload[x]
		if sym == nil {
			sym = cr.Refs[f]
		}
		if sym == nil || sym.Kind != SymFunction {
			return ""
		}
		fd, ok := sym.Decl.(*parse.FunctionDecl)
		if !ok || fd.Body != nil || fd.IntrinsicName != "" {
			return ""
		}
		if sym.Scope != nil {
			if pd, ok := sym.Scope.Owner.(*parse.PackageDecl); ok {
				name := lookup(declName(pd), f.Name.Name)
				if fd.IsExternal && (name == "encode" || name == "decode") {
					return ""
				}
				if name != "" {
					return name
				}
			}
		}
		if sym.File != nil {
			for _, decl := range sym.File.Decls {
				if pd, ok := decl.(*parse.PackageDecl); ok && declName(pd) == "LinkProtocol" {
					return lookup("LinkProtocol", f.Name.Name)
				}
			}
		}
	}
	return ""
}

// LayoutCallType is the domain type a Layout call decodes or encodes.
func LayoutCallType(cr *CheckResult, x *parse.CallExpr, op string) *TypeInfo {
	if len(x.Args) == 0 {
		return nil
	}
	if op != "encode" && op != "encode_checked" {
		switch w := x.Args[0].Value.(type) {
		case *parse.IdentExpr:
			if sym := cr.Refs[w]; sym != nil && (sym.Kind == SymType || sym.Kind == SymTypeParam) {
				return sym.Type
			}
		case *parse.MemberExpr:
			// `Layout.decode(Wire.Frame, bytes)`: a type of a used package.
			if obj, ok := w.Object.(*parse.IdentExpr); ok {
				if pkg := cr.Refs[obj]; pkg != nil && pkg.Kind == SymPackage && pkg.Members != nil {
					if sym := pkg.Members.Lookup(w.Member.Name); sym != nil && sym.Kind == SymType {
						return sym.Type
					}
				}
			}
		}
		return nil
	}
	return cr.TypeOf[x.Args[0].Value]
}

// layoutCallResult types a Layout.decode / Layout.encode call: decode
// gives Result(T, LayoutDecodeError); encode gives List(Byte), or
// Result(List(Byte), LayoutEncodeError) when it can fail (R-16-LAYOUT-6).
// nil leaves the declared signature's type.
func (c *checker) layoutCallResult(x *parse.CallExpr) *TypeInfo {
	op := LayoutCallOp(c.cr, x)
	if op != "encode" && op != "decode" {
		return nil
	}
	t := LayoutCallType(c.cr, x, op)
	if t == nil || t.Kind == TkBad {
		return nil
	}
	resultBase := c.scope.Lookup("Result")
	if resultBase == nil || resultBase.Type == nil {
		return nil
	}
	errName := "LayoutDecodeError"
	if op == "encode" {
		if t.Kind == TkTypeParam || !LayoutEncodeIsPartial(t) {
			return nil
		}
		errName = "LayoutEncodeError"
	}
	errT := c.layoutPackageType(x, errName)
	if errT == nil {
		return nil
	}
	if op == "decode" {
		return instantiate(c.cr, resultBase.Type, []*TypeInfo{t, errT})
	}
	declared := c.layoutPackageType(x, "encode")
	if declared == nil || declared.Kind != TkFunc || len(declared.Returns) != 1 ||
		declared.Returns[0] == nil || declared.Returns[0].Kind != TkSequence {
		return nil
	}
	return instantiate(c.cr, resultBase.Type, []*TypeInfo{declared.Returns[0], errT})
}

// layoutPackageType finds a type of the Layout package the call reaches.
func (c *checker) layoutPackageType(x *parse.CallExpr, name string) *TypeInfo {
	var members *Scope
	switch f := x.Func.(type) {
	case *parse.MemberExpr:
		if obj, ok := f.Object.(*parse.IdentExpr); ok {
			if sym := c.cr.Refs[obj]; sym != nil {
				members = sym.Members
			}
		}
	case *parse.IdentExpr:
		if sym := c.cr.Refs[f]; sym != nil {
			members = sym.Scope
		}
	}
	if members == nil {
		return nil
	}
	if s := members.Lookup(name); s != nil && (s.Kind == SymType || s.Kind == SymFunction) {
		return s.Type
	}
	return nil
}

// checkLayoutCalls rejects a Layout.decode / Layout.encode of a type with
// no layout (R-16-LAYOUT-7, E_LAYOUT).
func (c *checker) checkLayoutCalls() {
	remoteArms := map[parse.Expr]bool{}
	for _, d := range c.file.Decls {
		parse.Walk(d, func(n parse.Node) {
			if sel, ok := n.(*parse.SelectStmt); ok {
				for _, arm := range sel.Branches {
					remoteArms[arm.Recv] = true
				}
				return
			}
			if t, ok := n.(*parse.ParamType); ok {
				c.checkRemoteLinkType(t)
				return
			}
			x, ok := n.(*parse.CallExpr)
			if !ok {
				return
			}
			name := calleeName(x.Func)
			if len(x.Args) == 1 && (name == "receive" || name == "take_ready_remote") && !remoteArms[x] &&
				RemoteLinkType(c.cr, c.scope, c.cr.TypeOf[x.Args[0].Value]) == "RemoteReceiver" {
				c.errorf(x.Span, "E_TYPE", "receive on a RemoteReceiver requires a deadline outside select (R-17-LINK-5)")
			}
			op := LayoutCallOp(c.cr, x)
			if op == "" {
				return
			}
			t := LayoutCallType(c.cr, x, op)
			if t == nil || t.Kind == TkBad || t.Kind == TkTypeParam {
				return
			}
			if op == "fingerprint_of" || op == "maximum_size_of" {
				if reason := c.WireEncodableReason(t); reason != "" {
					c.errorf(parse.NodeSpan(x), "E_TYPE", "%s %s (R-17-LINK-1)", DisplayName(c.cr, t), reason)
				}
				return
			}
			if what := LayoutMissing(t); what != "" {
				c.errorf(parse.NodeSpan(x), "E_LAYOUT",
					"Layout.%s of a type containing %s, which has no default layout: give the type an explicit layout (R-16-LAYOUT-7)", op, what)
			}
			if name, w := LayoutByteFormPartialToEnd(t); name != "" {
				c.errorf(parse.NodeSpan(x), "E_LAYOUT",
					"Layout.%s works on whole bytes, and %s is a `to end` list of %d-bit elements, which do not fill whole bytes: padding and a zero element would read alike; give the list a size(...) or a count, or use Hardware.Raw, whose length is exact (R-16-LAYOUT-13)", op, name, w)
			}
		})
	}
}

func (c *checker) checkRemoteLinkType(t *parse.ParamType) {
	ti := c.cr.TypeOf[t]
	name := RemoteLinkType(c.cr, c.scope, ti)
	if name == "" {
		return
	}
	for i, elem := range ti.Params {
		if i >= len(t.Args) || elem == nil || elem.Kind == TkBad || mentionsTypeParam(elem) {
			continue
		}
		if reason := c.WireEncodableReason(elem); reason != "" {
			c.errorf(parse.NodeSpan(t.Args[i]), "E_TYPE", "%s %s (R-17-LINK-1)", DisplayName(c.cr, elem), reason)
		}
	}
}

// RemoteLinkType identifies the actual Concurrent class, including when
// an application declares another class of the same name.
func RemoteLinkType(cr *CheckResult, scope *Scope, ti *TypeInfo) string {
	if ti == nil || ti.Kind != TkClass || scope == nil {
		return ""
	}
	base := cr.GenericBase(ti)
	if base == nil {
		return ""
	}
	pkg := scope.Lookup("Concurrent")
	if pkg == nil || pkg.Kind != SymPackage || pkg.Members == nil {
		return ""
	}
	for _, name := range []string{"Link", "RemoteSender", "RemoteReceiver"} {
		for _, sym := range pkg.Members.Symbols[name] {
			if sym.Kind == SymType && sym.Type == base {
				return name
			}
		}
	}
	return ""
}
