package parse

import "bravac/scan"

// desugarKeyProjections derives a class's comparison operators from its
// key projections (§6.4.2). A class listing Equatable gets
//
//	function "=="(a: C, b: C) return Boolean is
//	    return equality_key(a) == equality_key(b)
//	end "=="
//
// (R-06-HASH-3), and a class listing Comparable gets "<" from
// `order_key` the same way (R-06-HASH-4). A class listing both that
// gives only `order_key` takes its equality from that key. The lowerer
// derives `<>`, `>`, `<=` and `>=` from these two. The derived
// functions carry KeyDerived; a class that also writes a comparison
// operator by hand keeps it, and the checker rejects it
// (R-06-HASH-5, E_HANDWRITTEN_OPERATOR). External classes carry
// built-in comparisons and are left alone.
func desugarKeyProjections(cd *ClassDecl) {
	if cd.External {
		return
	}
	var eqListed, ordListed bool
	for _, te := range cd.Impls {
		switch keyContractName(te) {
		case "Equatable":
			eqListed = true
		case "Comparable":
			ordListed = true
		}
	}
	ek := classFunc(cd, "equality_key")
	ok := classFunc(cd, "order_key")
	if eqListed && classFunc(cd, "==") == nil {
		key := ek
		if key == nil && ordListed {
			key = ok
		}
		if key != nil {
			cd.Public = append(cd.Public, keyOperator(cd, "==", scan.EQEQ, key))
		}
	}
	if ordListed && ok != nil && classFunc(cd, "<") == nil {
		cd.Public = append(cd.Public, keyOperator(cd, "<", scan.LT, ok))
	}
}

func keyContractName(te TypeExpr) string {
	switch t := te.(type) {
	case *NamedType:
		if len(t.Name) > 0 {
			return t.Name[len(t.Name)-1].Name
		}
	case *ParamType:
		return keyContractName(t.Base)
	}
	return ""
}

func classFunc(cd *ClassDecl, name string) *FunctionDecl {
	for _, zone := range [][]Node{cd.Public, cd.Private} {
		for _, m := range zone {
			if fd, ok := m.(*FunctionDecl); ok && fd.Name.Name == name {
				return fd
			}
		}
	}
	return nil
}

// keyOperator builds `function "op"(a: C, b: C) return Boolean is
// return key(a) op key(b) end`, anchored at the key function's name.
func keyOperator(cd *ClassDecl, op string, tok scan.TokenKind, key *FunctionDecl) *FunctionDecl {
	span := key.Name.Span
	call := func(param string) Expr {
		return &CallExpr{
			Span: span,
			Func: &IdentExpr{Span: span, Name: Ident{Name: key.Name.Name, Span: span}},
			Args: []Argument{{Span: span, Value: &IdentExpr{Span: span, Name: Ident{Name: param, Span: span}}}},
		}
	}
	param := func(name string) Parameter {
		return Parameter{Span: span, Name: Ident{Name: name, Span: span}, Typ: classSelfType(cd, span)}
	}
	return &FunctionDecl{
		Span:     span,
		Name:     Ident{Name: op, Span: span},
		Params:   []Parameter{param("a"), param("b")},
		Returns:  []TypeExpr{&NamedType{Span: span, Name: []Ident{{Name: "Boolean", Span: span}}}},
		Requires: []Expr{&NoneLit{Span: span}},
		Ensures:  []Expr{&NoneLit{Span: span}},
		Body: &Block{Span: span, Stmts: []Stmt{&ReturnStmt{Span: span, Values: []Expr{
			&BinaryExpr{Span: span, Op: tok, Left: call("a"), Right: call("b")},
		}}}},
		KeyDerived: true,
	}
}
