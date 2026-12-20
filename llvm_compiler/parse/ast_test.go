package parse

import (
	"reflect"
	"testing"

	"bravac/diag"
	"bravac/scan"
)

// allDeclNodes returns one instance of every concrete Decl node, with a
// span set so we can verify the marker interfaces and span accessors.
func allDeclNodes() []Decl {
	s := Span{Start: 1, End: 2}
	return []Decl{
		&UseDecl{Span: s},
		&TypeDecl{Span: s},
		&SubtypeDecl{Span: s},
		&GroupDecl{Span: s},
		&ClassDecl{Span: s},
		&ContractDecl{Span: s},
		&PackageDecl{Span: s},
		&GatewayDecl{Span: s},
		&FunctionDecl{Span: s},
		&YieldFunctionDecl{Span: s},
		&ExternalFunction{Span: s},
		&CallbackDecl{Span: s},
		&TypedVarDecl{Span: s},
		&MutableVarDecl{Span: s},
		&ConstDecl{Span: s},
		&BadDecl{Span: s},
	}
}

func allStmtNodes() []Stmt {
	s := Span{Start: 3, End: 4}
	return []Stmt{
		&NameBindStmt{Span: s},
		&CompoundAssignStmt{Span: s},
		&DestructureStmt{Span: s},
		&IfStmt{Span: s},
		&CaseStmt{Span: s},
		&LoopStmt{Span: s},
		&WhileStmt{Span: s},
		&ForStmt{Span: s},
		&ReturnStmt{Span: s},
		&YieldStmt{Span: s},
		&YieldFromStmt{Span: s},
		&PanicStmt{Span: s},
		&AssertStmt{Span: s},
		&ExitWhenStmt{Span: s},
		&NextWhenStmt{Span: s},
		&TryStmt{Span: s},
		&WithStmt{Span: s},
		&SpawnStmt{Span: s},
		&SelectStmt{Span: s},
		&RespondStmt{Span: s},
		&ExprStmt{Span: s},
		&NestedFuncStmt{Span: s},
	}
}

func allExprNodes() []Expr {
	s := Span{Start: 5, End: 6}
	return []Expr{
		&IntLiteral{Span: s},
		&RealLiteral{Span: s},
		&CharLiteral{Span: s},
		&StringLiteral{Span: s},
		&BoolLit{Span: s},
		&NoneLit{Span: s},
		&IdentExpr{Span: s},
		&BinaryExpr{Span: s},
		&UnaryExpr{Span: s},
		&ConcatExpr{Span: s},
		&RangeExpr{Span: s},
		&CallExpr{Span: s},
		&MemberExpr{Span: s},
		&IndexExpr{Span: s},
		&SafeNavExpr{Span: s},
		&ExistenceExpr{Span: s},
		&AttrExpr{Span: s},
		&BadExpr{Span: s},
	}
}

func allTypeNodes() []TypeExpr {
	s := Span{Start: 7, End: 8}
	return []TypeExpr{
		&NamedType{Span: s},
		&RefType{Span: s},
		&ParamType{Span: s},
		&FuncType{Span: s},
		&ConstrainedType{Span: s},
		&RangeType{Span: s},
		&ExactType{Span: s},
		&ApproxType{Span: s},
		&EnumType{Span: s},
		&UnionTypeBody{Span: s},
	}
}

func TestSpanAlias(t *testing.T) {
	// Span must be the same type as diag.Span (alias, not a new type).
	var a Span
	var b diag.Span
	a = b
	b = a
	_ = a
	_ = b
}

func TestNodeSpanAccessors(t *testing.T) {
	for _, n := range allDeclNodes() {
		if got := NodeSpan(n); got != (Span{Start: 1, End: 2}) {
			t.Errorf("decl %T: span %v", n, got)
		}
	}
	for _, n := range allStmtNodes() {
		if got := NodeSpan(n); got != (Span{Start: 3, End: 4}) {
			t.Errorf("stmt %T: span %v", n, got)
		}
	}
	for _, n := range allExprNodes() {
		if got := NodeSpan(n); got != (Span{Start: 5, End: 6}) {
			t.Errorf("expr %T: span %v", n, got)
		}
	}
	for _, n := range allTypeNodes() {
		if got := NodeSpan(n); got != (Span{Start: 7, End: 8}) {
			t.Errorf("type %T: span %v", n, got)
		}
	}
}

func TestMarkerInterfacesAreDistinct(t *testing.T) {
	// A Decl must not satisfy Stmt or Expr (the marker methods are
	// unexported and disjoint by category). The exception is the
	// var-decl pair (TypedVarDecl, MutableVarDecl), which can appear
	// in both decl-lists and stmt-lists and so embeds both markers.
	declT := reflect.TypeOf((*Decl)(nil)).Elem()
	stmtT := reflect.TypeOf((*Stmt)(nil)).Elem()
	exprT := reflect.TypeOf((*Expr)(nil)).Elem()
	typeT := reflect.TypeOf((*TypeExpr)(nil)).Elem()

	dualOK := func(rt reflect.Type) bool {
		switch rt.String() {
		case "*parse.TypedVarDecl", "*parse.MutableVarDecl":
			return true
		}
		return false
	}

	for _, n := range allDeclNodes() {
		rt := reflect.TypeOf(n)
		if rt.Implements(stmtT) && !dualOK(rt) {
			t.Errorf("%v implements Stmt but is a Decl", rt)
		}
		if rt.Implements(exprT) {
			t.Errorf("%v implements Expr but is a Decl", rt)
		}
		if rt.Implements(typeT) {
			t.Errorf("%v implements TypeExpr but is a Decl", rt)
		}
		if !rt.Implements(declT) {
			t.Errorf("%v does not implement Decl", rt)
		}
	}
	for _, n := range allStmtNodes() {
		rt := reflect.TypeOf(n)
		if rt.Implements(declT) && !dualOK(rt) {
			t.Errorf("%v implements Decl but is a Stmt", rt)
		}
		if rt.Implements(exprT) {
			t.Errorf("%v implements Expr but is a Stmt", rt)
		}
	}
	for _, n := range allExprNodes() {
		rt := reflect.TypeOf(n)
		if rt.Implements(declT) {
			t.Errorf("%v implements Decl but is a Expr", rt)
		}
		if rt.Implements(stmtT) {
			t.Errorf("%v implements Stmt but is a Expr", rt)
		}
	}
	for _, n := range allTypeNodes() {
		rt := reflect.TypeOf(n)
		if rt.Implements(declT) {
			t.Errorf("%v implements Decl but is a TypeExpr", rt)
		}
		if rt.Implements(stmtT) {
			t.Errorf("%v implements Stmt but is a TypeExpr", rt)
		}
		if rt.Implements(exprT) {
			t.Errorf("%v implements Expr but is a TypeExpr", rt)
		}
	}
}

func TestEmptyFileSpan(t *testing.T) {
	f := &File{}
	if f.nodeSpan() != (Span{}) {
		t.Errorf("empty file: %v", f.nodeSpan())
	}
}

func TestFileSpanFromDecls(t *testing.T) {
	f := &File{Decls: []Node{
		&UseDecl{Span: Span{Start: 0, End: 10}},
		&TypeDecl{Span: Span{Start: 12, End: 30}},
	}}
	want := Span{Start: 0, End: 30}
	if got := f.nodeSpan(); got != want {
		t.Errorf("file span %v want %v", got, want)
	}
}

func TestNodeFieldUsesScanTokenKind(t *testing.T) {
	// BinaryExpr.Op and CompoundAssignStmt.Op are scan.TokenKind. This
	// test exists so a wholesale type rename in scan would break here
	// rather than silently elsewhere.
	var b BinaryExpr
	b.Op = scan.PLUS
	if b.Op != scan.PLUS {
		t.Errorf("BinaryExpr.Op")
	}
	var c CompoundAssignStmt
	c.Op = scan.PLUS_EQ
	if c.Op != scan.PLUS_EQ {
		t.Errorf("CompoundAssignStmt.Op")
	}
}

func TestCallbackKindConstants(t *testing.T) {
	// Three distinct values, contiguous from zero.
	if CallbackPush != 0 || CallbackPull != 1 || CallbackRequestResponse != 2 {
		t.Errorf("CallbackKind values: %d %d %d",
			CallbackPush, CallbackPull, CallbackRequestResponse)
	}
}

// TestMarkerMethodsAreCallable calls each marker once. The marker methods
// are provided by embedded marker structs (declMark, stmtMark, exprMark,
// typeMark) so one call per category exercises all concrete nodes.
func TestMarkerMethodsAreCallable(t *testing.T) {
	(&UseDecl{}).declNode()
	(&NameBindStmt{}).stmtNode()
	(&IntLiteral{}).exprNode()
	(&NamedType{}).typeNode()
}
