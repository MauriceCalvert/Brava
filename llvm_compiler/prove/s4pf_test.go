package prove

import "testing"

// TestBinderValNamed (#993, task PF): a `case` arm over a recursive group's
// union member binds its payload as over the member's definition (Lean
// binderVal .named): a value known only by the member's type has a payload of
// the member's closed type, a tagged value its own payload.
func TestBinderValNamed(t *testing.T) {
	h := rangeTy("Height", 0, 10)
	open := &Ty{K: TNamed, Name: "Expr"}
	def := &Ty{K: TUnion, Name: "Expr", Fields: []NamedTy{
		{Name: "Lit", Ty: &Ty{K: TRecord, Name: "Lit", Fields: []NamedTy{{Name: "value", Ty: h}}}},
		{Name: "Neg", Ty: &Ty{K: TRecord, Name: "Neg", Fields: []NamedTy{{Name: "arg", Ty: &Ty{K: TOpt, Elem: open}}}}},
	}}
	named := &Ty{K: TNamed, Name: "Expr", Group: []NamedTy{{Name: "Expr", Ty: def}}}
	b, ok := binderVal(named, aofTy(named), Pat{K: PTag, Tag: "Lit", Binder: "l"})
	if !ok || b.X != "l" || b.Ty.K != TRecord || b.V.K != ARecord {
		t.Fatalf("Lit over a value of the member: got %+v %v", b, ok)
	}
	if _, ok := binderVal(named, aofTy(named), Pat{K: PTag, Tag: "Pos", Binder: "q"}); ok {
		t.Fatalf("a member the definition lacks binds nothing")
	}
	b, ok = binderVal(named, atagged("Neg", aTop), Pat{K: PTag, Tag: "Neg", Binder: "g"})
	if !ok || b.Ty.K != TRecord {
		t.Fatalf("Neg: got %+v %v", b, ok)
	}
}
