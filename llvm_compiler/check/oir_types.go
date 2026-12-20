package check

import "bravac/parse"

// recordInstTypes records the instantiated types of fd's generic calls and
// instance field reads (recordInstType), once its body is typed.
func (c *checker) recordInstTypes(fd *parse.FunctionDecl) {
	if fd.Body == nil {
		return
	}
	parse.Walk(fd.Body, func(n parse.Node) {
		switch x := n.(type) {
		case *parse.CallExpr:
			c.recordIteratorType(x)
			c.recordInstType(x, c.cr.TypeOf[x])
		case *parse.MemberExpr:
			c.recordInstType(x, c.cr.TypeOf[x])
		case *parse.IndexExpr:
			c.recordInstType(x, c.cr.TypeOf[x])
		}
	})
}

// recordInstType records in cr.InstTypes the type of a generic call or of
// a field read of a generic instance that the checker types by a type
// parameter (or leaves untyped), with the parameters bound by the types
// the receiver and arguments carry: a method-form call `v.f(args)` (v
// parameter 1) or a package-qualified `P.f(args)` of a generic function,
// and a field of an instance (`p.first` of a Pair(Small)). Only a result
// every viable declaration agrees on, with no type parameter left, is
// recorded. The ownership IR reads it; TypeOf, which the lowerer reads, is
// unchanged.
func (c *checker) recordInstType(e parse.Expr, t *TypeInfo) {
	if t != nil && t.Kind != TkBad && !mentionsTypeParam(t) {
		return
	}
	var out *TypeInfo
	switch x := e.(type) {
	case *parse.CallExpr:
		out = c.methodFormInstResult(x)
		if out == nil && c.taskOp(x) == "join" && len(x.Args) == 1 {
			// joining a task of no result (`Task()`, §13.2.2: the handle
			// join accepted, its T unwritten): the call returns nothing
			if h := c.cr.TypeOf[x.Args[0].Value]; h != nil && h.Kind == TkClass && len(h.Params) == 0 {
				out = typeUnit
			}
		}
	case *parse.MemberExpr:
		out = c.instanceFieldType(x)
	case *parse.IndexExpr:
		out = c.indexElemType(x)
	}
	if out == nil || out.Kind == TkBad || mentionsTypeParam(out) || !concreteInst(out, 0) {
		return
	}
	if c.cr.InstTypes == nil {
		c.cr.InstTypes = map[parse.Expr]*TypeInfo{}
	}
	c.cr.InstTypes[e] = out
}

// concreteInst reports a type naming no type parameter at any depth.
func concreteInst(t *TypeInfo, depth int) bool {
	if t == nil || depth > 8 {
		return t != nil
	}
	switch t.Kind {
	case TkTypeParam, TkBad:
		return false
	case TkRef:
		return concreteInst(t.Elem, depth+1)
	case TkSequence, TkSet, TkChannel:
		if el := seqElementType(t); el != nil {
			return concreteInst(el, depth+1)
		}
	case TkCollection:
		k, v := mapKeyValue(t)
		return (k == nil || concreteInst(k, depth+1)) && (v == nil || concreteInst(v, depth+1))
	}
	for _, p := range t.Params {
		if !concreteInst(p, depth+1) {
			return false
		}
	}
	return true
}

// methodFormInstResult is the instantiated result of a call `v.f(args)`
// (v the first parameter) or `P.f(args)` of a generic function: each
// candidate declaration of f's arity binds its type parameters from the
// receiver's and the arguments' types; nil unless every candidate that
// binds a concrete result binds the same one.
func (c *checker) methodFormInstResult(call *parse.CallExpr) *TypeInfo {
	m, ok := call.Func.(*parse.MemberExpr)
	if !ok || c.scope == nil {
		return nil
	}
	var cands []*Symbol
	var recv parse.Expr
	if id, ok := m.Object.(*parse.IdentExpr); ok {
		if s := c.cr.Refs[id]; s != nil && s.Kind == SymPackage {
			if s.Members != nil {
				cands = s.Members.Symbols[m.Member.Name]
			}
		} else if s != nil && s.Kind == SymType {
			return nil
		}
	}
	if cands == nil {
		recv = m.Object
		cands = c.scope.LookupAll(m.Member.Name)
	}
	var out *TypeInfo
	for _, cand := range dedupByDecl(cands) {
		if cand == nil || cand.Kind != SymFunction || cand.Type == nil || cand.Type.Kind != TkFunc || len(cand.Type.Returns) != 1 {
			continue
		}
		fd, ok := cand.Decl.(*parse.FunctionDecl)
		if !ok || fd == nil {
			continue
		}
		off := 0
		if recv != nil {
			off = 1
		}
		if len(fd.Params) != len(call.Args)+off || len(cand.Type.Params) != len(fd.Params) {
			continue
		}
		subst := map[string]*TypeInfo{}
		if recv != nil {
			unifyTypeParams(libraryCollectionViewDeep(cand.Type.Params[0], 0), libraryCollectionViewDeep(c.instArgType(recv), 0), subst)
		}
		for i, a := range call.Args {
			if a.Name.Name != "" || a.Value == nil {
				continue
			}
			unifyTypeParams(libraryCollectionViewDeep(cand.Type.Params[i+off], 0), libraryCollectionViewDeep(c.instArgType(a.Value), 0), subst)
		}
		r := c.substituteInstance(libraryCollectionViewDeep(cand.Type.Returns[0], 0), subst)
		if r == nil || mentionsTypeParam(r) || r.Kind == TkBad {
			continue
		}
		if fd.Yields {
			r = &TypeInfo{Kind: TkSequence, Elem: r} // a generator's call: the List of what it yields
		}
		if out != nil && out != r && DisplayName(c.cr, out) != DisplayName(c.cr, r) {
			return nil
		}
		out = r
	}
	return out
}

// instanceFieldType is the type of the field read x of a generic
// instance (`p.first` of a Pair(Small)) over the instance's type
// arguments.
func (c *checker) instanceFieldType(x *parse.MemberExpr) *TypeInfo {
	ot := c.cr.TypeOf[x.Object]
	if it := c.cr.InstTypes[x.Object]; it != nil {
		ot = it
	} else if om, ok := x.Object.(*parse.MemberExpr); ok && mentionsTypeParam(ot) {
		if it := c.instanceFieldType(om); it != nil && !mentionsTypeParam(it) {
			ot = it // a field of a field (`o.field_a.first`)
		}
	}
	if id, ok := x.Object.(*parse.IdentExpr); ok && (ot == nil || len(ot.Params) == 0) {
		if s := c.cr.Refs[id]; s != nil && s.Type != nil && len(s.Type.Params) > 0 {
			ot = s.Type // the variable's declared instance
		}
	}
	if ot == nil || (ot.Kind != TkGroup && ot.Kind != TkClass) || len(ot.Params) == 0 {
		return nil
	}
	var ft *TypeInfo
	for _, f := range ot.Fields {
		if f.Name == x.Member.Name {
			ft = f.Type
		}
	}
	if ft == nil {
		return nil
	}
	if !mentionsTypeParam(ft) {
		return ft // an instance whose fields are already its arguments'
	}
	base := c.cr.GenericBase(ot)
	if base == nil {
		return nil
	}
	var params []parse.TypeParam
	switch d := c.cr.DeclForType(base).(type) {
	case *parse.GroupDecl:
		params = d.Params
	case *parse.ClassDecl:
		params = d.Params
	}
	if len(params) != len(ot.Params) {
		return nil
	}
	subst := map[string]*TypeInfo{}
	for i, p := range params {
		subst[p.Name.Name] = ot.Params[i]
	}
	return c.substituteInstance(ft, subst)
}

// instArgType is the type of the operand e for recordInstType: its
// recorded instantiated type, else the checker's, else (an index read the
// checker left untyped) its collection's element.
func (c *checker) instArgType(e parse.Expr) *TypeInfo {
	if it := c.cr.InstTypes[e]; it != nil {
		return it
	}
	if call, ok := e.(*parse.CallExpr); ok {
		if fd := c.calleeDecl(call); fd != nil && fd.Yields {
			return c.iterableType(e) // a generator's call: the List of what it yields
		}
	}
	t := c.cr.TypeOf[e]
	if (t == nil || t.Kind == TkBad || mentionsTypeParam(t)) && e != nil {
		switch x := e.(type) {
		case *parse.IndexExpr:
			if it := c.indexElemType(x); it != nil {
				return it
			}
		case *parse.MemberExpr:
			if it := c.instanceFieldType(x); it != nil && !mentionsTypeParam(it) {
				return it
			}
		}
	}
	return t
}

// indexElemType is the type of the plain index read `xs[i]` of a List
// (its element) or `m[k]` of a Map (its value).
func (c *checker) indexElemType(x *parse.IndexExpr) *TypeInfo {
	if x.Via != "" {
		return nil
	}
	at := LibraryCollectionView(c.instArgType(x.Array))
	if at == nil {
		return nil
	}
	switch at.Kind {
	case TkSequence:
		return seqElementType(at)
	case TkCollection:
		_, v := mapKeyValue(at)
		return v
	}
	return nil
}

// recordIteratorType types `xs.iterator()` / `iterator(xs)` of a List, Set
// or Map, an Iterable(T) value or a generator's call, which the checker
// leaves untyped, for the ownership IR (ExprTypes): the compiler-provided
// iterator, the Iterator contract over the element (a Map's: its key and
// value types; R-17-LIST-10, R-17-SET-7, R-17-MAP-9, §6.4.1).
func (c *checker) recordIteratorType(call *parse.CallExpr) {
	if c.cr.IteratorContract == nil || c.cr.Overload[call] != nil || c.cr.MethodOverload[call] != nil {
		return
	}
	if t := c.cr.TypeOf[call]; t != nil && t.Kind != TkBad {
		return
	}
	var src parse.Expr
	switch f := call.Func.(type) {
	case *parse.IdentExpr:
		if f.Name.Name != "iterator" || len(call.Args) != 1 {
			return
		}
		if s := c.cr.Refs[f]; s != nil && s.Decl != nil {
			return // a user's own `iterator`
		}
		src = call.Args[0].Value
	case *parse.MemberExpr:
		if f.Member.Name != "iterator" || len(call.Args) != 0 {
			return
		}
		src = f.Object
	default:
		return
	}
	st := LibraryCollectionView(c.instArgType(src))
	if st == nil {
		return
	}
	var args []*TypeInfo
	switch st.Kind {
	case TkSequence, TkSet:
		args = []*TypeInfo{seqElementType(st)}
	case TkCollection:
		k, v := mapKeyValue(st)
		args = []*TypeInfo{k, v}
	case TkContract:
		if !IsIterableContract(c.cr, st) || len(st.Params) != 1 {
			return
		}
		args = []*TypeInfo{st.Params[0]}
	default:
		return
	}
	for _, a := range args {
		if a == nil || a.Kind == TkBad || mentionsTypeParam(a) {
			return
		}
	}
	if c.cr.ExprTypes == nil {
		c.cr.ExprTypes = make(map[parse.Expr]*TypeInfo)
	}
	c.cr.ExprTypes[call] = instantiate(c.cr, c.cr.IteratorContract, args)
}
