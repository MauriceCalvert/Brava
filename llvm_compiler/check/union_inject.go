package check

import (
	"fmt"
	"strings"

	"bravac/parse"
)

// Injection into a union of existing types (§5.1, §5.6). A value enters
// a union through the single member its type is assignable to
// (R-05-INJECT-1); through an inner union when that path is unique
// (R-05-COMPOSE-3). Zero candidates, or several, is E_UNION_INJECTION.
// The chosen path is recorded in CheckResult.UnionInjections so the
// lowerer tags the value once per level.

// InjectStep is one level of an injection path: the value enters Union
// as its member number Tag (0-based, declaration order).
type InjectStep struct {
	Union      *TypeInfo
	Tag        int
	UnionName  string
	MemberName string
}

// maxUnionNesting bounds the search through nested unions.
const maxUnionNesting = 8

// checkUnionInjection is the binding check for a slot typed by a union of
// existing types. It reports E_UNION_INJECTION when the value has no
// member to enter through, or several, and records the unique path.
// It reports whether it judged the binding (true), so the caller skips
// the scalar family check.
func (c *checker) checkUnionInjection(e parse.Expr, to *TypeInfo, what string) bool {
	c.recordWideBind(e, to)
	c.recordPromoteCheck(e, to)
	c.recordElementChecks(e, to)
	c.recordRangeBind(e, to) // finding #1075
	if e != nil && to != nil && to.Kind == TkRef && to.Elem != nil && to.Elem.IsMemberUnion() {
		// A present value bound to an `@U` slot enters U as it would a U
		// slot (finding #672: `return Small(7)` from an `@Either` function
		// returned the bare scalar, and a `case` on it matched no arm).
		// An optional value (`@U`, NONE) is already in the slot's form.
		if from := c.cr.TypeOf[e]; from == nil || from.Kind == TkRef {
			return false
		}
		to = to.Elem
	}
	if e == nil || !to.IsMemberUnion() {
		return false
	}
	from := c.cr.TypeOf[e]
	if !c.injectionKnown(e, from) {
		return true
	}
	if from == to || (from.Kind == TkUnion && c.sameNominal(from, to)) {
		return true
	}
	paths := c.injectionPaths(e, from, to, 0)
	switch len(paths) {
	case 1:
		if c.cr.UnionInjections == nil {
			c.cr.UnionInjections = make(map[parse.Expr][]InjectStep)
		}
		c.cr.UnionInjections[e] = paths[0]
		last := paths[0][len(paths[0])-1]
		c.notePromoteCheck(e, from, last.Union.Cases[last.Tag].Type)
	case 0:
		c.errorf(parse.NodeSpan(e), "E_UNION_INJECTION",
			"%s expects %s, but a %s value fits none of its members (%s) (R-05-INJECT-1)",
			what, c.typeName(to), c.injectDesc(e, from), c.memberList(to))
	default:
		var alts []string
		for _, p := range paths {
			alts = append(alts, c.pathText(p))
		}
		hint := ""
		if c.isUniversalNumeric(e) {
			hint = "; name the member, e.g. `" + paths[0][len(paths[0])-1].MemberName + "(...)`"
		}
		c.errorf(parse.NodeSpan(e), "E_UNION_INJECTION",
			"%s expects %s, and a %s value enters it through %d members (%s): its tag would be ambiguous%s (R-05-INJECT-1, R-05-COMPOSE-3)",
			what, c.typeName(to), c.injectDesc(e, from), len(paths), strings.Join(alts, ", "), hint)
	}
	return true
}

// injectionKnown reports whether from is typed precisely enough to judge
// which members it fits; other values are left to the rules that model
// them.
func (c *checker) injectionKnown(e parse.Expr, from *TypeInfo) bool {
	if from == nil {
		return false
	}
	if _, ok := e.(*parse.NoneLit); ok {
		return false
	}
	switch from.Kind {
	case TkBad, TkTypeParam, TkContract, TkFunc, TkPackage:
		return false
	case TkGroup, TkClass, TkUnion, TkEnum:
		return true
	}
	return bindFamily(from) != ""
}

// injectionPaths lists every way a value of type from enters to: directly
// as a member, or through a member that is itself a union.
func (c *checker) injectionPaths(e parse.Expr, from, to *TypeInfo, depth int) [][]InjectStep {
	var out [][]InjectStep
	toName := c.typeName(to)
	for i, uc := range to.Cases {
		if !uc.Member || uc.Type == nil || uc.Type.Kind == TkBad {
			continue
		}
		step := InjectStep{Union: to, Tag: i, UnionName: toName, MemberName: uc.Name}
		if c.injectFits(e, from, uc.Type) {
			out = append(out, []InjectStep{step})
		}
		if uc.Type.IsMemberUnion() && uc.Type != from && depth < maxUnionNesting {
			for _, p := range c.injectionPaths(e, from, uc.Type, depth+1) {
				out = append(out, append([]InjectStep{step}, p...))
			}
		}
	}
	return out
}

// injectFits reports whether a value e of type from is assignable to the
// member type m without conversion. A bare integer literal fits only the
// integer members, a bare real literal only the real ones (§5.1: "Tally
// is Measure's only integer member").
func (c *checker) injectFits(e parse.Expr, from, m *TypeInfo) bool {
	if from == m {
		return true
	}
	if from.Kind == m.Kind && c.sameNominal(from, m) {
		return true
	}
	ff, mf := bindFamily(from), bindFamily(m)
	if ff == "" || mf == "" {
		return false
	}
	if c.isUniversalNumeric(e) {
		switch ff {
		case "integer", "Byte":
			return mf == "integer" || mf == "Byte"
		case "digits", "delta":
			return mf == "digits" || mf == "delta"
		}
		return false
	}
	switch ff {
	case "enumeration":
		// Two enumerations are distinct types; a subset is its parent's
		// value space (R-02-SUBSET-2).
		return mf == "enumeration" && m.EnumSubset == false && from.EnumSubset &&
			len(from.EnumNames) > 0 && len(m.EnumNames) > 0 &&
			&from.EnumNames[0] == &m.EnumNames[0]
	case "integer", "digits", "delta", "Byte":
		if ff != mf && !(ff == "Byte" && mf == "integer") && !(ff == "integer" && mf == "Byte") {
			return false
		}
		return c.bindCompatible(e, from, m)
	}
	return ff == mf
}

// injectDesc names the value being injected for a diagnostic.
func (c *checker) injectDesc(e parse.Expr, from *TypeInfo) string {
	switch e.(type) {
	case *parse.IntLiteral:
		return "bare integer literal"
	case *parse.RealLiteral:
		return "bare real literal"
	}
	return c.typeName(from)
}

// memberList renders the members of a union for a diagnostic.
func (c *checker) memberList(u *TypeInfo) string {
	var names []string
	for _, uc := range u.Cases {
		names = append(names, uc.Name)
	}
	return strings.Join(names, " | ")
}

// pathText renders an injection path, outermost first.
func (c *checker) pathText(p []InjectStep) string {
	var parts []string
	for _, s := range p {
		parts = append(parts, s.MemberName)
	}
	if len(parts) == 1 {
		return parts[0]
	}
	return fmt.Sprintf("through %s", strings.Join(parts, " → "))
}

// checkArgInjections checks each argument of call bound to a parameter
// typed by a union of existing types (R-05-INJECT-1).
//
// A bounded collection is distinct from its counterpart
// (R-17-BOUNDED-2, finding #554): an argument to a function of the
// program binds as a declaration's initialiser does. The library's
// operations of the counterpart (Collections, Query, …) accept the
// bounded value.
func (c *checker) checkArgInjections(call *parse.CallExpr, cand *Symbol) {
	program := c.programFunction(cand)
	params := callParamTypes(call, cand)
	var subst map[string]*TypeInfo
	for i, pt := range params {
		if pt == nil {
			continue
		}
		if _, arith := IsIntArith(call.Args[i].Value); arith && pt.Kind == TkTypeParam {
			// Word arithmetic bound to a placeholder binds to the type the
			// arguments fix it to (`append(xs, pattern - base)`, finding #953).
			if subst == nil {
				subst = map[string]*TypeInfo{}
				for j, p := range params {
					unifyTypeParams(p, c.cr.TypeOf[call.Args[j].Value], subst)
				}
			}
			c.recordWordArithBind(call.Args[i].Value, c.substituteInstance(pt, subst))
		}
		what := fmt.Sprintf("argument %d", i+1)
		c.checkStaticRange(call.Args[i].Value, pt, what+" of "+lit(cand.Name)) // #785
		if c.checkUnionInjection(call.Args[i].Value, pt, what) || !program {
			continue
		}
		a := call.Args[i].Value
		c.checkBoundedBinding(a, c.cr.TypeOf[a], pt, what+" of "+lit(cand.Name))
	}
}

// programFunction reports whether cand is a function the program
// declares, not one of the shipped library's.
func (c *checker) programFunction(cand *Symbol) bool {
	if cand == nil {
		return false
	}
	if _, ok := cand.Decl.(*parse.FunctionDecl); !ok {
		return false
	}
	if cand.File == nil || cand.File.Name == "" {
		return c.isOwnPackageScope(cand.Scope) && !c.fileInLibrary(c.file)
	}
	return !c.fileInLibrary(cand.File)
}

// fileInLibrary reports whether f is a shipped library source: the
// standard library or the compiler's runtime package.
func (c *checker) fileInLibrary(f *parse.File) bool {
	if f == nil || f.Name == "" {
		return false
	}
	path := strings.ToLower(strings.ReplaceAll(f.Name, "\\", "/"))
	return strings.Contains(path, "/standard_source/") || strings.Contains(path, "/llvm_compiler/runtime/")
}

// pushCaseNarrow re-types the subject of a case over a union of existing
// types inside a `when M` arm naming member M (R-05-NARROW-2): reads of
// the subject in the arm have M's type. It returns the restore.
func (c *checker) pushCaseNarrow(subject parse.Expr, pattern parse.WhenPattern) func() {
	id, ok := subject.(*parse.IdentExpr)
	if !ok || pattern.Others || len(pattern.Values) != 1 {
		return func() {}
	}
	sym := c.cr.Refs[id]
	if sym == nil {
		return func() {}
	}
	if ts, ok := sym.Decl.(*parse.TryStmt); ok && sym.Name == ts.PanicVar.Name && sym.Type == nil {
		return c.pushPayloadNarrow(sym, pattern.Values[0])
	}
	var member *TypeInfo
	if ut := c.cr.TypeOf[subject]; ut.IsMemberUnion() {
		member = c.unionMemberNamed(ut, pattern.Values[0])
	}
	if member == nil {
		return func() {}
	}
	if c.caseNarrow == nil {
		c.caseNarrow = make(map[*Symbol]*TypeInfo)
	}
	prev, had := c.caseNarrow[sym]
	c.caseNarrow[sym] = member
	return func() {
		if had {
			c.caseNarrow[sym] = prev
		} else {
			delete(c.caseNarrow, sym)
		}
	}
}

// pushPayloadNarrow records, for a `when G` arm of a case over a
// handler's payload (`when panic(payload)`, a value of the try union,
// which has no type of its own), that the payload is the group or class
// G there: a field read `payload.f` has f's type in G (R-15-TRY-4). The
// payload binding itself keeps its handler typing. It returns the
// restore.
func (c *checker) pushPayloadNarrow(sym *Symbol, v parse.Expr) func() {
	ts := qualifierTypeSym(c.cr, v)
	if ts == nil || ts.Type == nil || ts.Type.Kind != TkGroup && ts.Type.Kind != TkClass {
		return func() {}
	}
	if c.payloadNarrow == nil {
		c.payloadNarrow = make(map[*Symbol]*TypeInfo)
	}
	prev, had := c.payloadNarrow[sym]
	c.payloadNarrow[sym] = ts.Type
	return func() {
		if had {
			c.payloadNarrow[sym] = prev
		} else {
			delete(c.payloadNarrow, sym)
		}
	}
}

// suspendCaseNarrow lifts the case narrowing of an assignment target for
// the duration of its typing, returning the restore.
func (c *checker) suspendCaseNarrow(lhs parse.Expr) func() {
	id, ok := lhs.(*parse.IdentExpr)
	if !ok {
		return func() {}
	}
	sym := c.cr.Refs[id]
	t, had := c.caseNarrow[sym]
	if sym == nil || !had {
		return func() {}
	}
	delete(c.caseNarrow, sym)
	return func() { c.caseNarrow[sym] = t }
}

// unionMemberNamed returns the member type a `when` choice names in the
// union of existing types u, or nil.
func (c *checker) unionMemberNamed(u *TypeInfo, v parse.Expr) *TypeInfo {
	name := ""
	switch x := v.(type) {
	case *parse.IdentExpr:
		name = x.Name.Name
	case *parse.MemberExpr:
		name = x.Member.Name
	default:
		return nil
	}
	for _, uc := range u.Cases {
		if uc.Name == name && uc.Type != nil && uc.Type.Kind != TkBad {
			return uc.Type
		}
	}
	return nil
}

// qualifierTypeSym resolves the qualifier of a variant `U.V` — a type
// name `U` or a package-qualified `Pkg.U` — to its type symbol, nil when
// it names no type.
func qualifierTypeSym(cr *CheckResult, q parse.Expr) *Symbol {
	var sym *Symbol
	switch x := q.(type) {
	case *parse.IdentExpr:
		sym = cr.Refs[x]
	case *parse.MemberExpr:
		if id, ok := x.Object.(*parse.IdentExpr); ok {
			if pkg := cr.Refs[id]; pkg != nil && pkg.Kind == SymPackage && pkg.Members != nil {
				sym = pkg.Members.Lookup(x.Member.Name)
			}
		}
	}
	if sym == nil || sym.Kind != SymType {
		return nil
	}
	return sym
}

// InlineVariantName returns the declared tag spelling for a bare or
// type-qualified inline union variant literal, or empty for another operand.
func InlineVariantName(cr *CheckResult, e parse.Expr) string {
	var sym *Symbol
	var name string
	switch x := e.(type) {
	case *parse.IdentExpr:
		sym = cr.Refs[x]
		if sym == nil || sym.Kind != SymConstant {
			return ""
		}
		name = sym.Name
	case *parse.MemberExpr:
		sym = qualifierTypeSym(cr, x.Object)
		if sym == nil {
			return ""
		}
		name = x.Member.Name
	default:
		return ""
	}
	decl, ok := sym.Decl.(*parse.TypeDecl)
	if !ok {
		return ""
	}
	union, ok := decl.Body.(*parse.UnionTypeBody)
	if !ok || !union.VariantList {
		return ""
	}
	for _, member := range union.Members {
		if member.Name.Name == name {
			return name
		}
	}
	return ""
}

// expandInlineVariantTemplate reuses named construction for one override of
// an immutable inline variant whose payload is known in the current case arm.
// Copying its scalar fields reads the same stable local and has no effects.
func (c *checker) expandInlineVariantTemplate(call *parse.CallExpr) {
	if len(call.Args) != 2 || !call.Args[0].From {
		return
	}
	callee, bare := call.Func.(*parse.IdentExpr)
	template, localRead := call.Args[0].Value.(*parse.IdentExpr)
	override := call.Args[1]
	if !bare || !localRead || override.Name.Name == "" || override.Mutable || override.From || override.KeyExpr != nil {
		return
	}
	sym := c.cr.Refs[template]
	union := c.variantValueUnion(call)
	if union == nil || sym == nil || sym.Mutable || sym.Type != union ||
		(sym.Kind != SymVariable && sym.Kind != SymParameter) {
		return
	}
	name := callee.Name.Name
	if active := c.variantArm[sym]; len(active) != 1 || active[0] != name {
		return
	}
	for _, arm := range union.Cases {
		if arm.Name != name {
			continue
		}
		foundOverride := false
		for _, f := range arm.Fields {
			foundOverride = foundOverride || f.Name == override.Name.Name
			if f.Type == nil {
				return
			}
			switch f.Type.Kind {
			case TkRange, TkByte, TkBoolean:
			default:
				return
			}
		}
		if !foundOverride {
			return
		}
		args := []parse.Argument{override}
		for _, f := range arm.Fields {
			if f.Name == override.Name.Name {
				continue
			}
			member := parse.Ident{Name: f.Name, Span: template.Span}
			projection := &parse.MemberExpr{Object: template, Member: member, Span: template.Span}
			c.checkExpr(projection)
			args = append(args, parse.Argument{Name: member, Value: projection, Span: template.Span})
		}
		call.Args = args
		return
	}
}

// variantValueUnion types a variant of a variant list — `Quit`,
// `Move(dx = 1)`, `Command.Quit`, `Command.Move(dx = 1)` — as its union,
// so the value can enter an enclosing union of existing types
// (R-05-COMPOSE-3). nil when e is not such a variant.
func (c *checker) variantValueUnion(e parse.Expr) *TypeInfo {
	if call, ok := e.(*parse.CallExpr); ok {
		e = call.Func
	}
	var decl *parse.TypeDecl
	var name string
	switch x := e.(type) {
	case *parse.IdentExpr:
		sym := c.cr.Refs[x]
		if sym == nil || sym.Kind != SymConstant {
			return nil
		}
		decl, _ = sym.Decl.(*parse.TypeDecl)
		name = x.Name.Name
		// A variant of a used package's union named bare
		// (`DeviceTree(compatible = ...)` of SystemManifest's DeviceClass):
		// its union is declared in another unit, so its type is the type
		// symbol its name resolves to, as for a package-qualified one.
		if decl != nil && c.cr.Symbols[decl] == nil && c.scope != nil {
			if ts := c.scope.Lookup(decl.Name.Name); ts != nil && ts.Kind == SymType && ts.Decl == decl && ts.Type != nil && ts.Type.Kind == TkUnion {
				if ub, ok := decl.Body.(*parse.UnionTypeBody); ok && ub.VariantList {
					for _, m := range ub.Members {
						if m.Name.Name == name {
							return ts.Type
						}
					}
				}
			}
			return nil
		}
	case *parse.MemberExpr:
		sym := qualifierTypeSym(c.cr, x.Object)
		if sym == nil {
			return nil
		}
		name = x.Member.Name
		decl, _ = sym.Decl.(*parse.TypeDecl)
		// A package-qualified union (`Xml.Node.CdataNode(...)`, finding
		// #535) is declared in another unit: its type is the symbol's own.
		if decl != nil && c.cr.Symbols[decl] == nil && sym.Type != nil && sym.Type.Kind == TkUnion {
			if ub, ok := decl.Body.(*parse.UnionTypeBody); ok && ub.VariantList {
				for _, m := range ub.Members {
					if m.Name.Name == name {
						return sym.Type
					}
				}
			}
			return nil
		}
	default:
		return nil
	}
	if decl == nil {
		return nil
	}
	ub, ok := decl.Body.(*parse.UnionTypeBody)
	if !ok || !ub.VariantList {
		return nil
	}
	for _, m := range ub.Members {
		if m.Name.Name == name {
			if sym := c.cr.Symbols[decl]; sym != nil && sym.Type != nil && sym.Type.Kind == TkUnion {
				return sym.Type
			}
		}
	}
	return nil
}

// recordWideBind records in CheckResult.WideBinds a binding of the
// integer value e to a slot of type to when exactly one of the two is a
// wide range (finding #514): their storages differ. Integer arithmetic
// on a word type is recorded at every binding by recordWordArithBind.
func (c *checker) recordWideBind(e parse.Expr, to *TypeInfo) {
	if e == nil || to == nil {
		return
	}
	from := c.cr.TypeOf[e]
	c.recordCodePointText(e, from, to)
	if IsWide(to) == IsWide(from) {
		return
	}
	other := from
	if IsWide(from) {
		other = to
	}
	if !isIntegerStorage(other) && !isIntLiteral(e) && other != typeIntegral {
		return
	}
	if c.cr.WideBinds == nil {
		c.cr.WideBinds = make(map[parse.Expr]*TypeInfo)
	}
	c.cr.WideBinds[e] = to
}

// recordWordArithBind records in CheckResult.WideBinds integer arithmetic
// on a word type bound to a slot of the integer type to (finding #953):
// its exact value (R-02-ARITH-5) may leave the word — `pattern - base`
// is negative when base > pattern — so it is checked against the slot
// it is bound to, not against the word. A wide slot is recordWideBind's.
func (c *checker) recordWordArithBind(e parse.Expr, to *TypeInfo) {
	if _, arith := IsIntArith(e); !arith || !IsWord(c.cr.TypeOf[e]) || IsWide(to) || !isIntegerStorage(to) {
		return
	}
	if c.cr.WideBinds == nil {
		c.cr.WideBinds = make(map[parse.Expr]*TypeInfo)
	}
	c.cr.WideBinds[e] = to
}

// recordPromoteCheck records in CheckResult.PromoteChecks a value of a
// non-optional type bound to an `@T` slot of a bounded T (R-08-PROMOTE-1):
// the promotion binds the value to T, so it is range-checked as a T
// binding is (R-02-ARITH-4, finding #771).
func (c *checker) recordPromoteCheck(e parse.Expr, to *TypeInfo) {
	if e == nil || to == nil || to.Kind != TkRef || to.Elem == nil {
		return
	}
	if _, ok := e.(*parse.NoneLit); ok {
		return
	}
	from := c.cr.TypeOf[e]
	if from == nil || from.Kind == TkRef {
		return
	}
	c.notePromoteCheck(e, from, to.Elem)
}

// recordElementChecks records in CheckResult.PromoteChecks each element
// of a `List(...)` / `Set(...)` construction e bound to a collection of a
// bounded (or optional bounded) element type: each element is bound to
// the element type (R-02-ARITH-4, finding #771).
func (c *checker) recordElementChecks(e parse.Expr, to *TypeInfo) {
	if e == nil || to == nil {
		return
	}
	if to.Kind == TkRef && to.Elem != nil {
		to = to.Elem
	}
	if to.Kind != TkSequence && to.Kind != TkSet {
		return
	}
	call, ok := e.(*parse.CallExpr)
	el := seqElementType(to)
	if !ok || el == nil {
		return
	}
	if sym := c.callTargetSym(call); sym == nil || sym.Kind != SymType {
		return
	}
	for _, a := range call.Args {
		if a.Name.Name != "" || a.From {
			continue
		}
		c.recordPromoteCheck(a.Value, el)
		c.recordRangeBind(a.Value, el) // finding #1075
		if el.Kind != TkRef {
			if from := c.cr.TypeOf[a.Value]; from != nil && from.Kind != TkRef {
				c.notePromoteCheck(a.Value, from, el)
			}
		}
		c.recordElementChecks(a.Value, el)
	}
}

// notePromoteCheck records that e, of type from, is bound to the wrapped
// type t, when t is a bounded integer or delta type from may exceed.
func (c *checker) notePromoteCheck(e parse.Expr, from, t *TypeInfo) {
	if t == nil || from == nil || from == t {
		return
	}
	switch t.Kind {
	case TkRange, TkByte, TkDecimal:
	default:
		return
	}
	switch from.Kind {
	case TkRange, TkByte, TkDecimal, TkIntegral, TkCountable:
	default:
		return
	}
	if c.cr.PromoteChecks == nil {
		c.cr.PromoteChecks = make(map[parse.Expr]*TypeInfo)
	}
	c.cr.PromoteChecks[e] = t
}

// recordCodePointText records in CheckResult.CodePointText a List of a
// CodePoint subset bound to a String slot (R-02-SUBSET-3, finding #568).
func (c *checker) recordCodePointText(e parse.Expr, from, to *TypeInfo) {
	if to.Kind == TkRef && to.Elem != nil {
		to = to.Elem
	}
	// A String and a List(CodePoint) are one type (R-03-STRING-1,
	// finding #1283): no conversion between them. Only a List of a
	// CodePoint subset meets a String through one.
	if from != nil && IsText(from) && IsCodePointList(to) && !IsText(to) {
		if c.cr.TextCodePoints == nil {
			c.cr.TextCodePoints = make(map[parse.Expr]bool)
		}
		c.cr.TextCodePoints[e] = true
		return
	}
	c.recordSubsetWiden(e, from, to)
	if !IsText(to) || IsText(from) || !IsCodePointList(from) && !c.isCodePointListLiteral(e) {
		return
	}
	if c.cr.CodePointText == nil {
		c.cr.CodePointText = make(map[parse.Expr]bool)
	}
	c.cr.CodePointText[e] = true
}

// recordSubsetWiden records in CheckResult.SubsetWidens a List of a glyph
// subset of CodePoint bound to a List of a wider subset (R-02-SUBSET-3)
// when the two are stored in slots of different widths (SlotTag): the
// lowerer then converts the value as it binds. A String slot is
// recordCodePointText's.
func (c *checker) recordSubsetWiden(e parse.Expr, from, to *TypeInfo) {
	if from == nil || to == nil || IsText(to) {
		return
	}
	f, t := AsList(from), AsList(to)
	if f == nil || t == nil || f.Kind != TkSequence || t.Kind != TkSequence {
		return
	}
	fe, te := seqElementType(f), seqElementType(t)
	if fe == nil || te == nil || fe == te || fe.Kind != TkChar || !fe.CharSubset || !isEnumSubsetOf(fe, te) {
		return
	}
	if SlotTag(fe) == SlotTag(te) {
		return
	}
	if c.cr.SubsetWidens == nil {
		c.cr.SubsetWidens = make(map[parse.Expr]*TypeInfo)
	}
	c.cr.SubsetWidens[e] = t
}

// isCodePointListLiteral reports whether e is a `List(...)` literal of
// code points (`List(Digit("1"), Digit("2"))`), which a String context
// types as the String it is.
func (c *checker) isCodePointListLiteral(e parse.Expr) bool {
	call, ok := e.(*parse.CallExpr)
	if !ok || len(call.Args) == 0 {
		return false
	}
	if id, ok := call.Func.(*parse.IdentExpr); !ok || id.Name.Name != "List" {
		return false
	}
	for _, a := range call.Args {
		if ti := c.cr.TypeOf[a.Value]; ti == nil || ti.Kind != TkChar {
			return false
		}
	}
	return true
}

// IsCodePointList reports whether ti is a List whose elements are code
// points — CodePoint or a subset of it (`List(Digit)`), which is a String
// (R-02-SUBSET-3) but is stored one code point per element.
func IsCodePointList(ti *TypeInfo) bool {
	if ti == nil || ti.Kind != TkSequence {
		return false
	}
	el := seqElementType(ti)
	return el != nil && el.Kind == TkChar
}

// isIntegerStorage reports whether ti is an integer type stored in at
// most 64 bits: a range, Byte, Integral, a word range, a Hardware integer.
func isIntegerStorage(ti *TypeInfo) bool {
	if ti == nil {
		return false
	}
	switch ti.Kind {
	case TkRange, TkByte, TkIntegral, TkCountable:
		return true
	}
	return false
}

func isIntLiteral(e parse.Expr) bool {
	_, ok := e.(*parse.IntLiteral)
	return ok
}
