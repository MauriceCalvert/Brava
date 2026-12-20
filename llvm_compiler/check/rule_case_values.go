package check

import (
	"fmt"
	"math/big"
	"sort"
	"strings"

	"bravac/parse"
	"bravac/scan"
)

// Value dispatch over a discrete subject (§10.2, finding #921): an
// integer range, `Byte`, an exact intermediate (`Integral`), an
// enumeration or a subset of one, `CodePoint` or a glyph subset of it.
//
// The subject's values form a domain, a set of numbers: the declared
// range of an integer type (for an `Integral` subject, the interval its
// operands' declared ranges give, R-02-INT_RANGE-3), the 0-based
// ordinals of an enumeration's members (a subset's window minus its
// `except` holes), the scalars of `CodePoint` (a glyph subset's run
// minus its holes). Each choice denotes a part of it:
//
//   - every choice is static (R-10-CASE-7, E_CASE_CHOICE_NOT_STATIC);
//   - a value is a member, a range `a..b` has members as bounds and is
//     not empty (R-10-CASE-5, E_CASE_CHOICE_NOT_MEMBER);
//   - no value is covered twice, and `when others` covers at least one
//     value (R-10-CASE-6, E_CASE_CHOICE_OVERLAP);
//   - without `when others`, the choices cover the whole domain
//     (R-10-CASE-1, E_CASE_NONEXHAUSTIVE); an `Integral` subject whose
//     values the declared ranges do not bound needs `when others`.

// caseRun is a closed run lo..hi of a domain.
type caseRun struct{ lo, hi *big.Int }

// caseRuns is a sorted list of disjoint, non-adjacent runs.
type caseRuns []caseRun

func bigRun(lo, hi int64) caseRun { return caseRun{big.NewInt(lo), big.NewInt(hi)} }

// contains reports whether v lies in one of the runs.
func (rs caseRuns) contains(v *big.Int) bool {
	for _, r := range rs {
		if v.Cmp(r.lo) >= 0 && v.Cmp(r.hi) <= 0 {
			return true
		}
	}
	return false
}

// intersect returns the part of r inside the runs.
func (rs caseRuns) intersect(r caseRun) caseRuns {
	var out caseRuns
	for _, d := range rs {
		lo, hi := d.lo, d.hi
		if r.lo.Cmp(lo) > 0 {
			lo = r.lo
		}
		if r.hi.Cmp(hi) < 0 {
			hi = r.hi
		}
		if lo.Cmp(hi) <= 0 {
			out = append(out, caseRun{lo, hi})
		}
	}
	return out
}

// overlap returns the first value of r already in the runs, if any.
func (rs caseRuns) overlap(r caseRun) (*big.Int, bool) {
	for _, d := range rs {
		if r.lo.Cmp(d.hi) <= 0 && r.hi.Cmp(d.lo) >= 0 {
			if r.lo.Cmp(d.lo) > 0 {
				return r.lo, true
			}
			return d.lo, true
		}
	}
	return nil, false
}

// add merges r into the runs.
func (rs caseRuns) add(r caseRun) caseRuns {
	out := append(append(caseRuns{}, rs...), r)
	sort.Slice(out, func(i, j int) bool { return out[i].lo.Cmp(out[j].lo) < 0 })
	merged := caseRuns{out[0]}
	one := big.NewInt(1)
	for _, x := range out[1:] {
		last := &merged[len(merged)-1]
		if x.lo.Cmp(new(big.Int).Add(last.hi, one)) <= 0 {
			if x.hi.Cmp(last.hi) > 0 {
				last.hi = x.hi
			}
			continue
		}
		merged = append(merged, x)
	}
	return merged
}

// minus returns the runs of rs not in covered.
func (rs caseRuns) minus(covered caseRuns) caseRuns {
	out := rs
	one := big.NewInt(1)
	for _, c := range covered {
		var next caseRuns
		for _, d := range out {
			if c.hi.Cmp(d.lo) < 0 || c.lo.Cmp(d.hi) > 0 {
				next = append(next, d)
				continue
			}
			if c.lo.Cmp(d.lo) > 0 {
				next = append(next, caseRun{d.lo, new(big.Int).Sub(c.lo, one)})
			}
			if c.hi.Cmp(d.hi) < 0 {
				next = append(next, caseRun{new(big.Int).Add(c.hi, one), d.hi})
			}
		}
		out = next
	}
	return out
}

// withHoles returns lo..hi minus the sorted hole values.
func withHoles(lo, hi int64, holes []int64) caseRuns {
	rs := caseRuns{bigRun(lo, hi)}
	for _, h := range holes {
		rs = rs.minus(caseRuns{bigRun(h, h)})
	}
	return rs
}

// discreteCase describes the subject of a value dispatch.
type discreteCase struct {
	ti *TypeInfo
	// domain is the subject's values; nil when they are not bounded
	// (an `Integral` subject the declared ranges do not bound).
	domain caseRuns
	// value evaluates one (non-range) choice to its number.
	value func(e parse.Expr) (*big.Int, bool)
	// show renders a number of the domain for a diagnostic.
	show func(v *big.Int) string
	// what names the subject's type.
	what string
	// enum is set for an enumeration subject (`when others` forbidden).
	enum bool
}

// discreteCaseOf classifies a case subject; nil for a subject that is
// not a value dispatch over a discrete type (a union, the try union, a
// String, ...).
func (c *checker) discreteCaseOf(subject parse.Expr) *discreteCase {
	ti := c.cr.TypeOf[subject]
	if ti == nil {
		return nil
	}
	name := DisplayName(c.cr, ti)
	switch {
	case ti.Kind == TkEnum:
		dc := &discreteCase{ti: ti, enum: true, what: "enumeration " + name}
		if ti.EnumSubset {
			dc.domain = withHoles(ti.Low, ti.High, ti.CharHoles)
			dc.enum = len(ti.EnumCodes) == 0
		} else if n := len(ti.EnumNames); n > 0 {
			dc.domain = caseRuns{bigRun(0, int64(n-1))}
		} else {
			return nil
		}
		if len(ti.EnumCodes) > 0 {
			dc.enum = false // a `code` enumeration may close with `when others` (R-02-CODE-5)
		}
		dc.value = func(e parse.Expr) (*big.Int, bool) {
			ord, ok := c.caseEnumOrdinal(e, ti, 0)
			return big.NewInt(ord), ok
		}
		dc.show = func(v *big.Int) string {
			if v.IsInt64() && v.Int64() >= 0 && int(v.Int64()) < len(ti.EnumNames) {
				return ti.EnumNames[v.Int64()]
			}
			return v.String()
		}
		return dc
	case ti.Kind == TkChar:
		dc := &discreteCase{ti: ti, what: name}
		if dc.what == "" {
			dc.what = "CodePoint"
		}
		if ti.CharSubset {
			dc.domain = withHoles(ti.Low, ti.High, ti.CharHoles)
		} else {
			dc.domain = caseRuns{bigRun(0, 0xD7FF), bigRun(0xE000, 0x10_FFFF)}
		}
		dc.value = func(e parse.Expr) (*big.Int, bool) {
			v, ok := c.caseCodePoint(e, 0)
			return big.NewInt(v), ok
		}
		dc.show = func(v *big.Int) string {
			if v.IsInt64() {
				n := v.Int64()
				if r := rune(n); n > 0x20 && isGlyphCodePoint(r) && r != '"' {
					return fmt.Sprintf("%q", string(r))
				}
				return fmt.Sprintf("CodePoint'code(%#x)", n)
			}
			return v.String()
		}
		return dc
	case ti.Kind == TkBoolean, IsText(ti), ti.Kind == TkDecimal, ti.Kind == TkReal:
		return nil
	}
	if !isIntegerTarget(ti) {
		return nil
	}
	dc := &discreteCase{ti: ti, what: name}
	_, arith := subject.(*parse.BinaryExpr)
	if _, neg := subject.(*parse.UnaryExpr); neg {
		arith = true
	}
	if arith {
		// An arithmetic subject is an exact intermediate: its values are
		// the interval of its operands' declared ranges (R-02-INT_RANGE-3).
		if lo, hi, ok := c.staticInterval(subject, 0); ok {
			dc.domain = caseRuns{caseRun{lo, hi}}
		}
		dc.what = "the subject's values"
	} else if IsIntegralCourier(ti) {
		// An `Integral` parameter: no declared range bounds it.
	} else if lo, hi, ok := staticBounds(ti); ok {
		dc.domain = caseRuns{caseRun{lo, hi}}
	} else if ti.Kind == TkRange && ti.BoundsExact {
		dc.domain = caseRuns{bigRun(ti.Low, ti.High)}
	} else if lo, hi, ok := c.staticInterval(subject, 0); ok {
		dc.domain = caseRuns{caseRun{lo, hi}}
	}
	if dc.what == "" || dc.what == "<bad>" {
		dc.what = "the subject's type"
	}
	if dc.domain != nil && (ti.Kind == TkIntegral || ti.Kind == TkCountable || !ti.Named) && !IsWord(ti) && !IsWide(ti) {
		dc.what = "the subject's values"
	}
	dc.value = func(e parse.Expr) (*big.Int, bool) { return c.staticIntValue(e, 0) }
	dc.show = func(v *big.Int) string { return v.String() }
	return dc
}

// caseEnumOrdinal maps a choice of an enumeration case to the 0-based
// ordinal of the member it names: a literal (`Monday`, `Day.Monday`), a
// glyph (`"A"`, `Base("A")`), a code member (`T'code(n)`), or a
// constant of the type whose value is one.
func (c *checker) caseEnumOrdinal(e parse.Expr, ti *TypeInfo, depth int) (int64, bool) {
	if depth > 16 {
		return 0, false
	}
	byName := func(name string) (int64, bool) {
		for i, n := range ti.EnumNames {
			if n == name {
				return int64(i), true
			}
		}
		return 0, false
	}
	byGlyph := func(g rune) (int64, bool) {
		s := string(g)
		for i, eg := range ti.EnumGlyphs {
			if eg == s {
				return int64(i), true
			}
		}
		if ord, ok := byName(`"` + s + `"`); ok {
			return ord, true
		}
		for i, code := range ti.EnumCodes {
			if code == int64(g) {
				return int64(i), true
			}
		}
		return -1, true // a glyph, but of no member
	}
	switch x := e.(type) {
	case *parse.IdentExpr:
		sym := c.cr.Refs[x]
		if sym != nil && sym.Kind == SymConstant {
			if cd, ok := sym.Decl.(*parse.ConstDecl); ok && cd.Init != nil {
				return c.caseEnumOrdinal(cd.Init, ti, depth+1)
			}
		}
		if ord, ok := byName(x.Name.Name); ok {
			return ord, true
		}
		if sym != nil && (sym.Kind == SymVariable || sym.Kind == SymParameter) {
			return 0, false // a run-time value
		}
		return -1, true
	case *parse.MemberExpr:
		if ord, ok := byName(x.Member.Name); ok && c.qualifierNamesType(x.Object, ti) {
			return ord, true
		}
		return -1, true
	case *parse.StringLiteral:
		if g, ok := parse.SingleGlyph(x); ok {
			return byGlyph(g)
		}
		return -1, true
	case *parse.CallExpr:
		if a := CodeAttrCall(x); a != nil {
			n, ok := parse.StaticInt(x.Args[0].Value)
			if !ok || len(x.Args) != 1 {
				return 0, false
			}
			for i, code := range ti.EnumCodes {
				if code == n {
					return int64(i), true
				}
			}
			return -1, true
		}
		if len(x.Args) == 1 {
			if s, ok := x.Args[0].Value.(*parse.StringLiteral); ok {
				if g, ok := parse.SingleGlyph(s); ok {
					return byGlyph(g)
				}
			}
		}
	}
	return 0, false
}

// qualifierNamesType reports whether q, the qualifier of a `when T.M`
// choice, denotes ti (or its parent, for a subset). A qualifier the
// checker cannot resolve to a type is not judged.
func (c *checker) qualifierNamesType(q parse.Expr, ti *TypeInfo) bool {
	var sym *Symbol
	switch x := q.(type) {
	case *parse.IdentExpr:
		sym = c.cr.Refs[x]
	case *parse.MemberExpr:
		if id, ok := x.Object.(*parse.IdentExpr); ok {
			if pkg := c.cr.Refs[id]; pkg != nil && pkg.Kind == SymPackage && pkg.Members != nil {
				sym = pkg.Members.Lookup(x.Member.Name)
			}
		}
	}
	if sym == nil || sym.Kind != SymType || sym.Type == nil {
		return true
	}
	t := sym.Type
	if t == ti || t == ti.Parent {
		return true
	}
	// A subset shares its parent's member list.
	return t.Kind == TkEnum && len(t.EnumNames) == len(ti.EnumNames) && len(t.EnumNames) > 0 &&
		&t.EnumNames[0] == &ti.EnumNames[0]
}

// caseCodePoint evaluates a choice of a CodePoint case to its scalar: a
// glyph literal, a named member (`Tab`, `CodePoint.Space`),
// `CodePoint'code(n)`, `CodePoint("a")`, or a constant whose value is one.
// A glyph-like choice that is no scalar yields -1.
func (c *checker) caseCodePoint(e parse.Expr, depth int) (int64, bool) {
	if depth > 16 {
		return 0, false
	}
	switch x := e.(type) {
	case *parse.StringLiteral:
		if g, ok := parse.SingleGlyph(x); ok {
			return int64(g), true
		}
		return -1, true
	case *parse.IdentExpr:
		sym := c.cr.Refs[x]
		if sym != nil && sym.Kind == SymConstant {
			if cd, ok := sym.Decl.(*parse.ConstDecl); ok && cd.Init != nil {
				return c.caseCodePoint(cd.Init, depth+1)
			}
			if IsCodePointMember(sym) {
				if v, ok := CodePointMemberCode(sym.Name); ok {
					return v, true
				}
			}
		}
	case *parse.MemberExpr:
		if v, ok := CodePointMemberCode(x.Member.Name); ok {
			if id, isID := x.Object.(*parse.IdentExpr); isID && id.Name.Name == "CodePoint" {
				return v, true
			}
		}
	case *parse.CallExpr:
		if a := CodeAttrCall(x); a != nil {
			if n, ok := parse.StaticInt(x.Args[0].Value); ok && len(x.Args) == 1 {
				return n, true
			}
			return 0, false
		}
		if t := c.conversionTarget(x); t != nil && t.Kind == TkChar && len(x.Args) == 1 {
			return c.caseCodePoint(x.Args[0].Value, depth+1)
		}
	}
	return 0, false
}

// ruleCaseValues checks a value dispatch over a discrete subject. It
// returns false when the subject is not one (the caller's union and
// try-union checks then apply).
func (c *checker) ruleCaseValues(s *parse.CaseStmt) bool {
	dc := c.discreteCaseOf(s.Subject)
	if dc == nil {
		return false
	}
	var covered caseRuns
	var othersSpan *parse.Span
	open := false // a choice could not be judged: coverage is not decided
	for _, w := range s.Whens {
		if w.Pattern.Others {
			if dc.enum {
				c.errorf(w.Span, "E_CASE_OTHERS_FORBIDDEN", // the `when others` arm (#620)
					"`when others` is forbidden on enum case dispatch; cover every variant explicitly")
				return true
			}
			sp := w.Span
			othersSpan = &sp
			continue
		}
		values := w.Pattern.Values
		if w.Pattern.TypeName != nil && len(values) == 0 {
			if nt, ok := w.Pattern.TypeName.(*parse.NamedType); ok && len(nt.Name) > 0 {
				values = []parse.Expr{&parse.IdentExpr{Span: nt.Span, Name: nt.Name[len(nt.Name)-1]}}
			}
		}
		for _, v := range values {
			run, ok, static := c.caseChoiceRun(dc, v)
			if !static {
				open = true
			}
			if !ok {
				continue
			}
			if at, dup := covered.overlap(run); dup {
				c.errorf(parse.NodeSpan(v), "E_CASE_CHOICE_OVERLAP",
					"`when %s` covers %s, which an earlier choice already covers: each value is covered by one choice (R-10-CASE-6)",
					choiceText(v), dc.show(at))
			}
			covered = covered.add(run)
		}
	}
	if open || dc.domain == nil && othersSpan != nil {
		return true
	}
	if dc.domain == nil {
		c.errorf(s.Span, "E_CASE_NONEXHAUSTIVE",
			"case is not exhaustive: the subject's values are not bounded by declared ranges, so no list of choices covers them; add `when others` or bind the subject to a named range type (R-10-CASE-1)")
		return true
	}
	gaps := dc.domain.minus(covered)
	if othersSpan != nil {
		if len(gaps) == 0 {
			c.errorf(*othersSpan, "E_CASE_CHOICE_OVERLAP",
				"`when others` covers no value: the choices already cover every value of %s (R-10-CASE-6)", dc.what)
		}
		return true
	}
	if len(gaps) > 0 {
		g := gaps[0]
		gap := dc.show(g.lo)
		if g.lo.Cmp(g.hi) != 0 {
			gap += ".." + dc.show(g.hi)
		}
		if dc.enum {
			c.errorf(s.Span, "E_CASE_NONEXHAUSTIVE",
				"case is not exhaustive: enum variant %s not covered", gap)
			return true
		}
		c.errorf(s.Span, "E_CASE_NONEXHAUSTIVE",
			"case is not exhaustive: %s of %s not covered; add the choices or `when others` (R-10-CASE-1)",
			gap, dc.what)
	}
	return true
}

// caseChoiceRun evaluates one choice to the run of the domain it
// covers, reporting a choice that is not static, names no member or is
// empty. ok is false when the choice was reported; static is false when
// it is not a compile-time value, so coverage cannot be decided.
func (c *checker) caseChoiceRun(dc *discreteCase, v parse.Expr) (run caseRun, ok, static bool) {
	notMember := func(e parse.Expr, why string) (caseRun, bool, bool) {
		c.errorf(parse.NodeSpan(e), "E_CASE_CHOICE_NOT_MEMBER",
			"`when %s` can never match: %s (R-10-CASE-5)", choiceText(e), why)
		return caseRun{}, false, true
	}
	member := func(e parse.Expr) (*big.Int, bool, bool) {
		x, ok := dc.value(e)
		if !ok {
			c.errorf(parse.NodeSpan(e), "E_CASE_CHOICE_NOT_STATIC",
				"`when %s`: a case choice is a compile-time value (a literal, a constant, a member), so that coverage and overlap are decided at compile time (R-10-CASE-7)",
				choiceText(e))
			return nil, false, false
		}
		if x.Sign() < 0 && (dc.ti.Kind == TkEnum || dc.ti.Kind == TkChar) || !dc.domain.contains(x) && dc.domain != nil {
			return x, false, true
		}
		return x, true, true
	}
	if rng, ok := v.(*parse.RangeExpr); ok {
		lo, loIn, ok1 := member(rng.Low)
		hi, hiIn, ok2 := member(rng.High)
		if !ok1 || !ok2 {
			return caseRun{}, false, false
		}
		if lo.Cmp(hi) > 0 {
			return notMember(v, "the range is empty (a range always ascends, R-09-RANGE-5)")
		}
		if !loIn || !hiIn {
			bad, badExpr := lo, rng.Low
			if loIn {
				bad, badExpr = hi, rng.High
			}
			return notMember(v, c.notMemberWhy(dc, bad, badExpr))
		}
		return caseRun{lo, hi}, true, true
	}
	x, in, isStatic := member(v)
	if !isStatic {
		return caseRun{}, false, false
	}
	if !in {
		return notMember(v, c.notMemberWhy(dc, x, v))
	}
	return caseRun{x, x}, true, true
}

// notMemberWhy phrases why value x (written e) is no member of the
// subject's type.
func (c *checker) notMemberWhy(dc *discreteCase, x *big.Int, e parse.Expr) string {
	text := choiceText(e)
	switch dc.ti.Kind {
	case TkEnum:
		return fmt.Sprintf("%s is not a member of the %s", text, dc.what)
	case TkChar:
		return fmt.Sprintf("%s is not a member of %s", text, dc.what)
	}
	var parts []string
	for _, r := range dc.domain {
		parts = append(parts, r.lo.String()+".."+r.hi.String())
	}
	return fmt.Sprintf("%s lies outside %s (%s)", x.String(), dc.what, strings.Join(parts, ", "))
}

// choiceText renders a case choice for a diagnostic.
func choiceText(e parse.Expr) string {
	switch x := e.(type) {
	case *parse.IdentExpr:
		return x.Name.Name
	case *parse.MemberExpr:
		return choiceText(x.Object) + "." + x.Member.Name
	case *parse.IntLiteral:
		return x.Text
	case *parse.StringLiteral:
		return x.Text
	case *parse.UnaryExpr:
		if x.Op == scan.MINUS {
			return "-" + choiceText(x.X)
		}
	case *parse.RangeExpr:
		return choiceText(x.Low) + ".." + choiceText(x.High)
	case *parse.AttrExpr:
		return choiceText(x.X) + "'" + x.Attr.Name
	case *parse.CallExpr:
		var args []string
		for _, a := range x.Args {
			args = append(args, choiceText(a.Value))
		}
		return choiceText(x.Func) + "(" + strings.Join(args, ", ") + ")"
	}
	return "..."
}

// GlyphChoiceValue returns the run-time value of a glyph choice of a case
// over ti (R-10-CASE-4): the code point of a one-glyph literal (`"a"`,
// `CodePoint("a")`) on CodePoint or a glyph subset of it, the 0-based
// ordinal of the member whose glyph it is (`"A"`, `Base("A")`) on a glyph
// or code enumeration. ok is false for any other choice. The lowerer
// compares the subject with it, never with a String.
func GlyphChoiceValue(cr *CheckResult, ti *TypeInfo, e parse.Expr) (int64, bool) {
	if ti == nil {
		return 0, false
	}
	var g rune
	ok := false
	switch x := e.(type) {
	case *parse.StringLiteral:
		g, ok = parse.SingleGlyph(x)
	case *parse.CallExpr:
		id, isID := x.Func.(*parse.IdentExpr)
		if !isID || len(x.Args) != 1 {
			return 0, false
		}
		if sym := cr.Refs[id]; sym == nil || sym.Kind != SymType {
			return 0, false
		}
		if s, isStr := x.Args[0].Value.(*parse.StringLiteral); isStr {
			g, ok = parse.SingleGlyph(s)
		}
	}
	if !ok {
		return 0, false
	}
	switch ti.Kind {
	case TkChar:
		return int64(g), true
	case TkEnum:
		s := string(g)
		for i, eg := range ti.EnumGlyphs {
			if eg == s {
				return int64(i), true
			}
		}
		for i, n := range ti.EnumNames {
			if n == `"`+s+`"` {
				return int64(i), true
			}
		}
		for i, code := range ti.EnumCodes {
			if code == int64(g) {
				return int64(i), true
			}
		}
	}
	return 0, false
}
