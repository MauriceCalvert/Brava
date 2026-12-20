package core

import (
	"fmt"
	"slices"

	"bravac/check"
	"bravac/parse"
)

// Union values in proof mode (finding #878): a value of a union is the core's
// tagged value (rationale 27 section 3: one tag per value, fixed at
// injection), so the analysis knows which member it holds and what its payload
// is (Proof.lean `AVal.tagged`, `bindTo` of a union, `binderVal`).
//
//   - A variant constructor `Move(x = 1, y = 2)` of a variant-list union
//     (R-05-DEF-2, R-05-BARE-1) is `inject "Move" (Move record of its fields)`;
//     a bare variant without fields (`Quit`) is `inject "Quit" (Quit record)`.
//   - A value of a member type bound to a union of existing types
//     (`n: Number = Index(42)`, R-05-SYNTAX-1, R-05-INJECT-1) is
//     `inject "Index" e`, at the bindings exprAs types (declarations,
//     assignments, returns, arguments, group fields).
//   - `case u is when Move ... when others ...` over a union variable whose
//     arms do not assign it (R-05-DISPATCH-1) is the core `case` with one
//     `tag` arm per member; a payload read in an arm (`u.x`, or `u` itself where
//     the checker narrows it to the member type, R-05-NARROW-1) reads the
//     arm's binder.

// unionOf: the union type and the case of a variant named by id, when id names
// a variant of a variant-list union (a constant the resolver registers for each
// variant, pointing at the union's type declaration).
func (t *translator) variantOf(id *parse.IdentExpr, ut *check.TypeInfo) (*check.UnionCase, bool) {
	sym := t.cr.Refs[id]
	if sym == nil || sym.Kind != check.SymConstant {
		return nil, false
	}
	if sym.Decl == nil && !t.proof && (id.Name.Name == "Ok" || id.Name.Name == "Err") &&
		ut != nil && (ut.Kind == check.TkContract || ut.Kind == check.TkUnion) && !hasTypeParam(ut, map[*check.TypeInfo]bool{}) {
		// the prelude's `Result(T, E)` variants (run mode)
		for i := range ut.Cases {
			if uc := &ut.Cases[i]; uc.Name == id.Name.Name {
				return uc, true
			}
		}
		return nil, false
	}
	if !t.proof {
		if uc, ok := sinkOutcomeVariant(sym); ok && (ut == nil || ut == sym.Type) {
			return uc, true
		}
	}
	td, ok := sym.Decl.(*parse.TypeDecl)
	if !ok {
		return nil, false
	}
	if ut == nil {
		// a constructor call of another unit's union, which the checker leaves
		// untyped: the variant's own union
		ut = t.declType(td)
	}
	if ub, ok := td.Body.(*parse.UnionTypeBody); !ok || !ub.VariantList {
		return nil, false
	}
	if ut == nil || ut.Kind != check.TkUnion || hasTypeParam(ut, map[*check.TypeInfo]bool{}) {
		return nil, false
	}
	for i := range ut.Cases {
		if uc := &ut.Cases[i]; uc.Name == id.Name.Name && !uc.Member && uc.Type == nil {
			return uc, true
		}
	}
	return nil, false
}

// sinkOutcomeVariant resolves a nullary variant declared by the Panic universe.
func sinkOutcomeVariant(sym *check.Symbol) (*check.UnionCase, bool) {
	if sym == nil || sym.Kind != check.SymConstant || sym.Decl != nil {
		return nil, false
	}
	if !check.IsSinkOutcome(sym.Type) {
		return nil, false
	}
	for i := range sym.Type.Cases {
		if uc := &sym.Type.Cases[i]; uc.Name == sym.Name {
			return uc, true
		}
	}
	return nil, false
}

// unionExpr: the proof-mode translation of a variant constructor, a bare
// variant, or a read of a union variable narrowed by a `case` arm.
func (t *translator) unionExpr(e parse.Expr) (T, bool) {
	hint := t.hintUnion
	t.hintUnion = nil
	switch x := e.(type) {
	case *parse.CallExpr:
		var uc *check.UnionCase
		var ok bool
		switch f := x.Func.(type) {
		case *parse.IdentExpr:
			uc, ok = t.variantOf(f, t.hinted(t.typeOf(x), hint))
		case *parse.MemberExpr:
			// `Note.Text(body = "hi")`: a variant named through its union
			ut := t.typeOf(x)
			if ut == nil {
				// a constructor call the checker leaves untyped: the variant's own union
				if sym := t.typeSymOf(f.Object); sym != nil {
					ut = sym.Type
				}
			}
			if ut != nil {
				uc, ok = t.qualifiedVariantIn(f, ut)
				}
				if obj, isID := f.Object.(*parse.IdentExpr); !ok && isID && !t.proof && obj.Name.Name == "Result" &&
					(f.Member.Name == "Ok" || f.Member.Name == "Err") {
					// `Result.Ok(value = x)` of the prelude's `Result(T, E)`: the variant of the
					// instance the binding names
					if rt := t.hinted(t.typeOf(x), hint); rt != nil && (rt.Kind == check.TkContract || rt.Kind == check.TkUnion) &&
						!hasTypeParam(rt, map[*check.TypeInfo]bool{}) {
						for i := range rt.Cases {
							if rt.Cases[i].Name == f.Member.Name {
								uc, ok = &rt.Cases[i], true
							}
						}
					}
			}
		}
		if !ok || len(uc.Fields) == 0 {
			return nil, false
		}
		vals := map[string]parse.Expr{}
		for i, a := range x.Args {
			switch {
			case a.Mutable || a.KeyExpr != nil:
				return nil, false
			case a.Name.Name != "":
				vals[a.Name.Name] = a.Value
			case i < len(uc.Fields):
				vals[uc.Fields[i].Name] = a.Value
			default:
				return nil, false
			}
		}
		names := make([]string, len(uc.Fields))
		es := make([]T, len(uc.Fields))
		for i, f := range uc.Fields {
			v, ok := vals[f.Name]
			if !ok {
				return nil, false
			}
			names[i] = f.Name
			es[i] = t.exprAs(v, f.Type)
		}
		return eInject(uc.Name, eRecord(uc.Name, names, es)), true
	case *parse.IdentExpr:
		if b, ok := t.unionNarrow[x.Name.Name]; ok {
			if sym := t.cr.Refs[x]; sym != nil && (sym.Kind == check.SymVariable || sym.Kind == check.SymParameter) {
				if ti := t.cr.TypeOf[x]; ti != nil && ti.Kind != check.TkBad && ti != t.unionSubj[b] {
					// narrowed to the arm's member type (R-05-NARROW-1)
					return eVar(b), true
				}
			}
			return nil, false
		}
		uc, ok := t.variantOf(x, t.hinted(t.typeOf(x), hint))
		if !ok || len(uc.Fields) != 0 {
			return nil, false
		}
		return eInject(uc.Name, eRecord(uc.Name, nil, nil)), true
	case *parse.MemberExpr:
		id, ok := x.Object.(*parse.IdentExpr)
		if !ok {
			if uc, ok := t.qualifiedVariant(x); ok && len(uc.Fields) == 0 {
				return eInject(uc.Name, eRecord(uc.Name, nil, nil)), true
			}
			return nil, false
		}
		if r, ok := t.qualifiedEnumLit(x, id); ok {
			return r, true
		}
		if uc, ok := t.qualifiedVariant(x); ok && len(uc.Fields) == 0 {
			// `Spacing.Skip`: a bare variant named through its union
			return eInject(uc.Name, eRecord(uc.Name, nil, nil)), true
		}
		b, ok := t.unionNarrow[id.Name.Name]
		if !ok {
			return nil, false
		}
		if sym := t.cr.Refs[id]; sym == nil || (sym.Kind != check.SymVariable && sym.Kind != check.SymParameter) {
			return nil, false
		}
		if bt := t.unionArmTy[b]; bt != nil {
			if bt.Type != nil && bt.Type.Kind == check.TkGroup {
				// a group member: the binder is its record
				return eField(eVar(b), x.Member.Name), true
			}
			for _, f := range bt.Fields {
				if f.Name == x.Member.Name {
					return eField(eVar(b), f.Name), true
				}
			}
		}
	}
	return nil, false
}

// memberInjection: e, of a member type of the union ut of existing types,
// bound where a ut value is expected, is injected under that member's tag.
func (t *translator) memberInjection(e parse.Expr, ut *check.TypeInfo) (T, bool) {
	if ut == nil || ut.Kind != check.TkUnion || !ut.IsMemberUnion() || hasTypeParam(ut, map[*check.TypeInfo]bool{}) {
		return nil, false
	}
	if !t.proof && isNumLit(e) {
		// a numeric literal bound to a union takes the one member type that holds it
		return t.literalInjection(e, ut)
	}
	et := t.typeOf(e)
	if et == nil || et == ut {
		return nil, false
	}
	for _, uc := range ut.Cases {
		if uc.Member && uc.Type != nil && uc.Type == et {
			return eInject(uc.Name, t.exprAs(e, uc.Type)), true
		}
	}
	return t.nestedInjection(e, ut, et)
}

// nestedInjection: e enters ut through an inner union, along the unique path
// the checker recorded (R-05-COMPOSE-3, finding #922): `show(square)` with
// `Drawable is Shape | Text` and `Shape is Circle | Square` is
// `inject "Shape" (inject "Square" square)`, one tag per level, as the
// lowerer tags the value. Each step is a union of existing types whose member
// is the next step's union; the last step's member is e's own type.
func (t *translator) nestedInjection(e parse.Expr, ut, et *check.TypeInfo) (T, bool) {
	path := t.cr.UnionInjections[e]
	if len(path) < 2 || path[0].Union != ut {
		return nil, false
	}
	for i, s := range path {
		u := s.Union
		if u == nil || u.Kind != check.TkUnion || !u.IsMemberUnion() || hasTypeParam(u, map[*check.TypeInfo]bool{}) ||
			s.Tag < 0 || s.Tag >= len(u.Cases) || !u.Cases[s.Tag].Member || u.Cases[s.Tag].Type == nil {
			return nil, false
		}
		if i+1 < len(path) && u.Cases[s.Tag].Type != path[i+1].Union {
			return nil, false
		}
	}
	last := path[len(path)-1]
	if last.Union.Cases[last.Tag].Type != et {
		return nil, false
	}
	r := t.exprAs(e, et)
	for i := len(path) - 1; i >= 0; i-- {
		r = eInject(path[i].Union.Cases[path[i].Tag].Name, r)
	}
	return r, true
}

// unionCase lowers `case u` to a core tag arm for each member. A direct
// same-variant write can keep a mutable copy of the payload in run mode.
func (t *translator) unionCase(x *parse.CaseStmt) ([]T, bool) {
	id, ok := x.Subject.(*parse.IdentExpr)
	if !ok {
		return nil, false
	}
	if sym := t.cr.Refs[id]; sym == nil || (sym.Kind != check.SymVariable && sym.Kind != check.SymParameter) {
		return nil, false
	}
	ut := t.typeOf(x.Subject)
	if ut == nil || hasTypeParam(ut, map[*check.TypeInfo]bool{}) || len(ut.Cases) == 0 ||
		(ut.Kind != check.TkUnion && !(!t.proof && ut.Kind == check.TkContract)) {
		return nil, false
	}
	name := id.Name.Name
	armWrites := make(map[int][]*parse.NameBindStmt)
	// the member each `when` names
	arm := make([]int, len(ut.Cases))
	for i := range arm {
		arm[i] = -1
	}
	others := -1
	multi := map[int]bool{}
	for wi, w := range x.Whens {
		if w.Pattern.Others {
			if slices.Contains(assignedVars(w.Body), local(name)) {
				return nil, false
			}
			others = wi
			continue
		}
		var names []string
		switch {
		case w.Pattern.TypeName != nil:
			nt, ok := w.Pattern.TypeName.(*parse.NamedType)
			if !ok || len(nt.Name) == 0 {
				return nil, false
			}
			names = append(names, nt.Name[len(nt.Name)-1].Name)
		default:
			for _, v := range w.Pattern.Values {
				switch vx := v.(type) {
				case *parse.IdentExpr:
					names = append(names, vx.Name.Name)
				case *parse.MemberExpr:
					if t.proof || t.typeSymOf(vx.Object) == nil {
						return nil, false
					}
					names = append(names, vx.Member.Name)
				default:
					return nil, false
				}
			}
		}
		if len(names) != 1 && (t.proof || len(names) == 0) {
			// several members in one arm: the narrowed type is no single member's
			return nil, false
		}
		if len(names) > 1 {
			multi[wi] = true // run mode: the arm binds no narrowed member
		}
		for _, nm := range names {
			k := -1
			for ci, uc := range ut.Cases {
				if uc.Name == nm {
					k = ci
				}
			}
			if k < 0 || arm[k] >= 0 {
				return nil, false
			}
			arm[k] = wi
			if slices.Contains(assignedVars(w.Body), local(name)) {
				if t.proof || multi[wi] || w.Body == nil {
					return nil, false
				}
				writes, ok := t.directVariantWrites(w.Body, id, ut, nm)
				if !ok {
					return nil, false
				}
				armWrites[wi] = writes
			}
		}
	}
	var pats []T
	var bodies [][]T
	for ci, uc := range ut.Cases {
		wi := arm[ci]
		if wi < 0 {
			wi = others
		}
		if wi < 0 {
			return nil, false // not exhaustive: the checker rejects it, keep the general path
		}
		t.fresh++
		b := fmt.Sprintf("member__%d", t.fresh)
		var bt *check.UnionCase
		if wi == arm[ci] && !multi[wi] {
			bt = &ut.Cases[ci]
		}
		if t.unionNarrow == nil {
			t.unionNarrow = map[string]string{}
		}
		if t.unionArmTy == nil {
			t.unionArmTy = map[string]*check.UnionCase{}
			t.unionSubj = map[string]*check.TypeInfo{}
		}
		saved, had := t.unionNarrow[name]
		payload := b
		var init []T
		writes := armWrites[wi]
		if len(writes) != 0 {
			payload = fmt.Sprintf("member_value__%d", t.fresh)
			init = []T{sDecl(payload, t.unionPayloadTy(*bt, x), eVar(b))}
			if t.unionWrites == nil {
				t.unionWrites = make(map[*parse.NameBindStmt]string)
			}
			for _, stmt := range writes {
				t.unionWrites[stmt] = payload
			}
		}
		if bt != nil {
			t.unionNarrow[name] = payload
			t.unionArmTy[payload] = bt
			t.unionSubj[payload] = ut
		} else {
			delete(t.unionNarrow, name)
		}
		body := append(init, t.body(x.Whens[wi].Body)...)
		for _, stmt := range writes {
			delete(t.unionWrites, stmt)
		}
		if had {
			t.unionNarrow[name] = saved
		} else {
			delete(t.unionNarrow, name)
		}
		pats = append(pats, patTag(uc.Name, b))
		bodies = append(bodies, body)
	}
	return []T{sCase(t.expr(x.Subject), pats, bodies)}, true
}

// directVariantWrites accepts only direct writes of the arm's own named
// constructor. Loan write-back and control-flow-dependent writes need a new
// narrowing decision before a payload read.
func (t *translator) directVariantWrites(body *parse.Block, subject *parse.IdentExpr, ut *check.TypeInfo, tag string) ([]*parse.NameBindStmt, bool) {
	var writes []*parse.NameBindStmt
	for _, stmt := range body.Stmts {
		if !slices.Contains(assignedVars(stmt), local(subject.Name.Name)) {
			continue
		}
		bind, ok := stmt.(*parse.NameBindStmt)
		if !ok || slices.Contains(assignedVars(bind.RHS), local(subject.Name.Name)) {
			return nil, false
		}
		target, ok := bind.LHS.(*parse.IdentExpr)
		if !ok || t.cr.Refs[target] != t.cr.Refs[subject] {
			return nil, false
		}
		constructor := bind.RHS
		if call, ok := constructor.(*parse.CallExpr); ok {
			constructor = call.Func
		}
		var variant *check.UnionCase
		switch c := constructor.(type) {
		case *parse.IdentExpr:
			variant, _ = t.variantOf(c, ut)
		case *parse.MemberExpr:
			variant, _ = t.qualifiedVariantIn(c, ut)
		}
		if variant == nil || variant.Name != tag {
			return nil, false
		}
		writes = append(writes, bind)
	}
	return writes, true
}

// qualifiedVariant: `U.V`, a variant V of the variant-list union U named
// through U (the expression's type is U).
func (t *translator) qualifiedVariant(x *parse.MemberExpr) (*check.UnionCase, bool) {
	ut := t.typeOf(x)
	if ut == nil {
		return nil, false
	}
	return t.qualifiedVariantIn(x, ut)
}

// typeSymOf: the type symbol an expression names, `Type` or `Pkg.Type`, or nil.
func (t *translator) typeSymOf(e parse.Expr) *check.Symbol {
	switch x := e.(type) {
	case *parse.IdentExpr:
		if sym := t.cr.Refs[x]; sym != nil && sym.Kind == check.SymType {
			return sym
		}
	case *parse.MemberExpr:
		if id, ok := x.Object.(*parse.IdentExpr); ok {
			if ps := t.cr.Refs[id]; ps != nil && ps.Kind == check.SymPackage && ps.Members != nil {
				if ms := ps.Members.Symbols[x.Member.Name]; len(ms) == 1 && ms[0] != nil && ms[0].Kind == check.SymType {
					return ms[0]
				}
			}
		}
	}
	return nil
}

func (t *translator) qualifiedVariantIn(x *parse.MemberExpr, ut *check.TypeInfo) (*check.UnionCase, bool) {
	if ut.Kind != check.TkUnion || hasTypeParam(ut, map[*check.TypeInfo]bool{}) {
		return nil, false
	}
	if !t.proof {
		if id, ok := x.Object.(*parse.IdentExpr); ok {
			if pkg := t.cr.Refs[id]; pkg != nil && pkg.Kind == check.SymPackage && pkg.Name == "Panic" && pkg.Members != nil {
				if ms := pkg.Members.Symbols[x.Member.Name]; len(ms) == 1 && ms[0] != nil && ms[0].Type == ut {
					return sinkOutcomeVariant(ms[0])
				}
			}
		}
	}
	sym := t.typeSymOf(x.Object)
	if sym == nil || sym.Type != ut {
		return nil, false
	}
	for i := range ut.Cases {
		if uc := &ut.Cases[i]; uc.Name == x.Member.Name && !uc.Member && uc.Type == nil {
			return uc, true
		}
	}
	return nil, false
}

// qualifiedEnumLit: `Day.Mon`, a literal of an enumeration named through its
// type, is the literal value, as the bare `Mon` is (ident).
func (t *translator) qualifiedEnumLit(x *parse.MemberExpr, id *parse.IdentExpr) (T, bool) {
	sym := t.cr.Refs[id]
	if sym == nil || sym.Kind != check.SymType {
		return nil, false
	}
	ti := t.typeOf(x)
	if ti == nil || ti.Kind != check.TkEnum || ti.EnumSubset || sym.Type != ti {
		return nil, false
	}
	for k, n := range ti.EnumNames {
		if n == x.Member.Name {
			return eVal(valLit(t.nameOf(ti), k)), true
		}
	}
	return nil, false
}

// declType: the type a type declaration of this unit or of another loaded
// unit declares, or nil.
func (t *translator) declType(td *parse.TypeDecl) *check.TypeInfo {
	if sym := t.cr.Symbols[td]; sym != nil && sym.Type != nil {
		return sym.Type
	}
	if t.px == nil {
		return nil
	}
	seen := map[*check.CheckResult]bool{}
	for _, cr := range t.px.others {
		if cr == nil || seen[cr] {
			continue
		}
		seen[cr] = true
		if sym := cr.Symbols[td]; sym != nil && sym.Type != nil {
			return sym.Type
		}
	}
	return nil
}

// literalInjection: (run mode) the literal e bound to the member union ut is
// injected under the tag of the single member type that accepts it: an integer
// literal an integer-like member whose bounds hold it, a real literal a float
// or decimal member. Any other count of candidates is outside the translation.
func (t *translator) literalInjection(e parse.Expr, ut *check.TypeInfo) (T, bool) {
	var hit *check.UnionCase
	n := 0
	for i := range ut.Cases {
		uc := &ut.Cases[i]
		if !uc.Member || uc.Type == nil {
			continue
		}
		if t.literalFits(e, uc.Type) {
			hit = uc
			n++
		}
	}
	if n != 1 {
		t.unsupported(e, "a numeric literal bound to a union whose members do not single out one type for it")
		return bad, true
	}
	return eInject(hit.Name, t.exprAs(e, hit.Type)), true
}

func (t *translator) literalFits(e parse.Expr, mt *check.TypeInfo) bool {
	r, ok := t.numRat(e, 0)
	if !ok {
		return false
	}
	intLit := false
	switch x := e.(type) {
	case *parse.IntLiteral:
		intLit = true
	case *parse.UnaryExpr:
		_, intLit = x.X.(*parse.IntLiteral)
	}
	switch mt.Kind {
	case check.TkRange, check.TkByte, check.TkIntegral, check.TkCountable:
		if !r.IsInt() || !intLit {
			return false
		}
		lo, hi, ok := intTypeBounds(mt)
		return ok && r.Num().Cmp(lo) >= 0 && r.Num().Cmp(hi) <= 0
	case check.TkReal, check.TkDecimal:
		if intLit {
			return false
		}
		_, ok := numLitRat(r, mt)
		return ok
	}
	return false
}

// hinted: the type of a variant expression, or the union the context binds it to
// (run mode: the checker leaves `Err("x")` untyped).
func (t *translator) hinted(ti, hint *check.TypeInfo) *check.TypeInfo {
	if t.proof || hint == nil {
		return ti
	}
	if t.subst != nil {
		hint = check.SubstituteInstance(t.cr, hint, t.subst)
	}
	if ti != nil && ti.Kind != check.TkBad {
		// a variant constructor the checker typed with the open parameters of a generic
		// function (`Err(...)` as `Result(T, E)`) takes the instance the binding names
		if hasTypeParam(ti, map[*check.TypeInfo]bool{}) && hint.Kind == ti.Kind && !hasTypeParam(hint, map[*check.TypeInfo]bool{}) {
			return hint
		}
		return ti
	}
	return hint
}
