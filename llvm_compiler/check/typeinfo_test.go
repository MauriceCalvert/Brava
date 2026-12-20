package check

// Unit tests for substituteType / substituteFields / cloneTypeInfo branches
// that are not exercised by any valid Brava source file (nil inputs, TkRef
// substitution, missing type-param, Cases path in cloneTypeInfo).

import "testing"

// substituteType — nil input returns nil.
func TestSubstituteTypeNil(t *testing.T) {
	got := substituteType(nil, map[string]*TypeInfo{"T": {Kind: TkIntegral}})
	if got != nil {
		t.Fatalf("want nil, got %v", got)
	}
}

// substituteType — TkRef: Elem is substituted recursively.
func TestSubstituteTypeRef(t *testing.T) {
	inner := &TypeInfo{Kind: TkTypeParam, ParamName: "T"}
	ref := &TypeInfo{Kind: TkRef, Elem: inner}
	subst := map[string]*TypeInfo{"T": {Kind: TkIntegral}}
	got := substituteType(ref, subst)
	if got.Kind != TkRef {
		t.Fatalf("want TkRef, got %v", got.Kind)
	}
	if got.Elem == nil || got.Elem.Kind != TkIntegral {
		t.Fatalf("want TkIntegral elem, got %v", got.Elem)
	}
}

// substituteType — TkTypeParam not in subst returns original.
func TestSubstituteTypeParamNotFound(t *testing.T) {
	param := &TypeInfo{Kind: TkTypeParam, ParamName: "T"}
	got := substituteType(param, map[string]*TypeInfo{"U": {Kind: TkIntegral}})
	if got != param {
		t.Fatal("want original param when not in subst")
	}
}

// substituteType — primitive type passes through unchanged.
func TestSubstituteTypePassthrough(t *testing.T) {
	ti := &TypeInfo{Kind: TkIntegral}
	got := substituteType(ti, map[string]*TypeInfo{"T": {Kind: TkByte}})
	if got != ti {
		t.Fatal("want integer type unchanged")
	}
}

// cloneTypeInfo — union with Cases: cases are deep-copied.
func TestCloneTypeInfoWithCases(t *testing.T) {
	ti := &TypeInfo{
		Kind: TkUnion,
		Cases: []UnionCase{
			{Name: "Ok", Fields: []Field{{Name: "v", Type: &TypeInfo{Kind: TkIntegral}}}},
		},
	}
	clone := cloneTypeInfo(ti)
	if len(clone.Cases) != 1 {
		t.Fatalf("want 1 case, got %d", len(clone.Cases))
	}
	if clone.Cases[0].Fields[0].Type.Kind != TkIntegral {
		t.Fatal("wrong field type in cloned case")
	}
	// Mutate clone; original must be unaffected.
	clone.Cases[0].Name = "Changed"
	if ti.Cases[0].Name != "Ok" {
		t.Fatal("original mutated through clone")
	}
}

// substituteFields — union Cases path: case fields are substituted.
func TestSubstituteFieldsWithCases(t *testing.T) {
	param := &TypeInfo{Kind: TkTypeParam, ParamName: "T"}
	ti := &TypeInfo{
		Kind: TkUnion,
		Cases: []UnionCase{
			{Name: "Ok", Fields: []Field{{Name: "v", Type: param}}},
		},
	}
	substituteFields(ti, map[string]*TypeInfo{"T": {Kind: TkIntegral}})
	if ti.Cases[0].Fields[0].Type.Kind != TkIntegral {
		t.Fatal("case field not substituted")
	}
}

// Post-2026-05 finding #68: a `digits N a..b` declaration resolves to
// a TkReal TypeInfo; IsApproximate reports true and IsExact reports
// false. (Renamed from TestApproximateFlagSetOnApproxDecl when the
// Approximate bool was dropped in favour of the Kind switch.)
func TestApproxDeclResolvesToTkReal(t *testing.T) {
	f, cr, diags := parseAndResolve(t, "type Coord is digits 6 -1e9..1e9\n")
	if len(diags) != 0 {
		t.Fatalf("resolve diags: %v", diags)
	}
	sym := cr.Symbols[f.Decls[0]]
	if sym == nil || sym.Type == nil {
		t.Fatalf("Coord not bound: %+v", sym)
	}
	if !IsApproximate(sym.Type) {
		t.Fatalf("IsApproximate(Coord) = false, want true: %+v", sym.Type)
	}
	if IsExact(sym.Type) {
		t.Fatalf("IsExact(Coord) = true, want false (mutually exclusive)")
	}
}

// Post-2026-05 finding #68: a `delta D a..b` declaration resolves to
// a TkDecimal TypeInfo; IsExact reports true and IsApproximate reports
// false. (Renamed from TestExactFlagSetOnDigitsDecl when the Exact
// bool was dropped in favour of the Kind switch.)
func TestDeltaDeclResolvesToTkDecimal(t *testing.T) {
	f, cr, diags := parseAndResolve(t, "type Currency is delta 0.01 0.0..1_000_000.0\n")
	if len(diags) != 0 {
		t.Fatalf("resolve diags: %v", diags)
	}
	sym := cr.Symbols[f.Decls[0]]
	if sym == nil || sym.Type == nil {
		t.Fatalf("Currency not bound: %+v", sym)
	}
	if !IsExact(sym.Type) {
		t.Fatalf("IsExact(Currency) = false, want true: %+v", sym.Type)
	}
	if IsApproximate(sym.Type) {
		t.Fatalf("IsApproximate(Currency) = true, want false")
	}
}

// 06f stage 2 — TkTypeParam carries a ParamName structural field
// alongside the legacy Name. Stage 7 will retire Name; ParamName is
// the carrier going forward.
func TestParamNameSetOnTypeParam(t *testing.T) {
	src := `group Box(T) is
    value: T
end Box
`
	f, cr, diags := parseAndResolve(t, src)
	if len(diags) != 0 {
		t.Fatalf("resolve diags: %v", diags)
	}
	sym := cr.Symbols[f.Decls[0]]
	if sym == nil || sym.Type == nil {
		t.Fatalf("Box not bound")
	}
	if len(sym.Type.Fields) == 0 {
		t.Fatalf("Box has no fields")
	}
	tp := sym.Type.Fields[0].Type
	if tp == nil || tp.Kind != TkTypeParam {
		t.Fatalf("field 0 type = %+v, want TkTypeParam", tp)
	}
	if tp.ParamName != "T" {
		t.Fatalf("ParamName = %q, want %q", tp.ParamName, "T")
	}
}
