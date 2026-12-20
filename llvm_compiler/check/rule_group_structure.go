package check

import (
	"sort"
	"strings"

	"bravac/parse"
)

// checkSelfContainment enforces R-04-NEST-3 (finding #433): a group or
// class may contain itself — directly or through other groups, classes or
// union variants — only through an `@` field or a collection element
// type. Any other containment cycle denotes an infinite value:
// E_SELF_CONTAINMENT, reported once per cycle at its first declaration
// in source order.
//
// An edge A → B means A holds a B by value: a field (or class member, or
// union variant field) whose type names B directly. `@B`, `List(B)`,
// `Set(B)`, `Map(K, B)` and other parameterised types do not contribute
// (a generic container is not followed into its arguments).
func (c *checker) checkSelfContainment() {
	type node struct {
		span  parse.Span
		name  string
		edges []string
		order int
	}
	nodes := map[string]*node{}
	add := func(name string, span parse.Span) *node {
		n := &node{span: span, name: name, order: len(nodes)}
		nodes[name] = n
		return n
	}
	held := func(te parse.TypeExpr) string {
		nt, ok := te.(*parse.NamedType)
		if !ok || len(nt.Name) == 0 {
			return ""
		}
		return nt.Name[len(nt.Name)-1].Name
	}
	var visit func(d parse.Node)
	visit = func(d parse.Node) {
		switch x := d.(type) {
		case *parse.PackageDecl:
			for _, m := range x.Decls {
				visit(m)
			}
		case *parse.GroupDecl:
			n := add(x.Name.Name, x.Name.Span)
			for _, f := range x.Fields {
				if h := held(f.Typ); h != "" {
					n.edges = append(n.edges, h)
				}
			}
		case *parse.ClassDecl:
			n := add(x.Name.Name, x.Name.Span)
			for _, m := range x.Private {
				var te parse.TypeExpr
				switch v := m.(type) {
				case *parse.TypedVarDecl:
					te = v.Typ
				case *parse.MutableVarDecl:
					te = v.Typ
				}
				if h := held(te); h != "" {
					n.edges = append(n.edges, h)
				}
			}
		case *parse.TypeDecl:
			u, ok := x.Body.(*parse.UnionTypeBody)
			if !ok {
				return
			}
			n := add(x.Name.Name, x.Name.Span)
			for _, m := range u.Members {
				if m.Fields == nil {
					n.edges = append(n.edges, m.Name.Name)
					continue
				}
				for _, f := range m.Fields {
					if h := held(f.Typ); h != "" {
						n.edges = append(n.edges, h)
					}
				}
			}
		}
	}
	for _, d := range c.file.Decls {
		visit(d)
	}
	ordered := make([]*node, 0, len(nodes))
	for _, n := range nodes {
		ordered = append(ordered, n)
	}
	sort.Slice(ordered, func(i, j int) bool { return ordered[i].order < ordered[j].order })

	reported := map[string]bool{}
	for _, start := range ordered {
		if reported[start.name] {
			continue
		}
		// Is start on a cycle? DFS from its successors back to it.
		seen := map[string]bool{}
		var path []string
		var dfs func(name string) bool
		dfs = func(name string) bool {
			if name == start.name {
				return true
			}
			if seen[name] {
				return false
			}
			seen[name] = true
			n := nodes[name]
			if n == nil {
				return false
			}
			path = append(path, name)
			for _, e := range n.edges {
				if dfs(e) {
					return true
				}
			}
			path = path[:len(path)-1]
			return false
		}
		cyclic := false
		for _, e := range start.edges {
			path = path[:0]
			if dfs(e) {
				cyclic = true
				break
			}
		}
		if !cyclic {
			continue
		}
		cycle := append([]string{start.name}, path...)
		for _, name := range cycle {
			reported[name] = true
		}
		via := ""
		for _, name := range cycle[1:] {
			via += " → " + name
		}
		c.errorf(start.span, "E_SELF_CONTAINMENT",
			"%s contains itself by value (%s%s → %s), which denotes an infinite value; hold it through an @ field or a collection (R-04-NEST-3)",
			start.name, start.name, via, start.name)
	}
}

// checkKeyConsistency enforces R-06-HASH-6 (findings #433, #1306, #1300):
// a type used as a Set element or Map key must order consistently with
// its equality and must not drop state a program can observe. The
// recursive decision: a group needs a complete `Comparable` field list
// and consistent field types; a class needs one key projection that
// exposes every field a function of the class reads, and a consistent
// projection result; a collection is consistent when its element types
// are.
func (c *checker) checkKeyConsistency() {
	groups := map[string]*parse.GroupDecl{}
	classes := map[string]*parse.ClassDecl{}
	var collect func(d parse.Node)
	collect = func(d parse.Node) {
		switch x := d.(type) {
		case *parse.PackageDecl:
			for _, m := range x.Decls {
				collect(m)
			}
		case *parse.ClassDecl:
			if !x.External {
				classes[x.Name.Name] = x
			}
		case *parse.GroupDecl:
			groups[x.Name.Name] = x
		}
	}
	for _, d := range c.file.Decls {
		collect(d)
	}
	if len(groups) == 0 && len(classes) == 0 {
		return
	}
	memo := map[string]string{}
	visiting := map[string]bool{}
	var reason func(te parse.TypeExpr) string
	var named func(name string) string
	reason = func(te parse.TypeExpr) string {
		switch t := te.(type) {
		case *parse.NamedType:
			if len(t.Name) > 0 {
				return named(t.Name[len(t.Name)-1].Name)
			}
		case *parse.ParamType:
			for _, a := range t.Args {
				if r := reason(a); r != "" {
					return r
				}
			}
		case *parse.RefType:
			return reason(t.Elem)
		}
		return ""
	}
	named = func(name string) string {
		if r, ok := memo[name]; ok {
			return r
		}
		if visiting[name] {
			return ""
		}
		visiting[name] = true
		defer delete(visiting, name)
		r := ""
		if g := groups[name]; g != nil {
			r = groupKeyReason(g, reason)
		} else if cd := classes[name]; cd != nil {
			r = classKeyReason(cd, reason)
		}
		memo[name] = r
		return r
	}
	parse.Walk(c.file, func(n parse.Node) {
		pt, ok := n.(*parse.ParamType)
		if !ok || len(pt.Args) == 0 {
			return
		}
		switch contractName(pt.Base) {
		case "Set", "Map":
		default:
			return
		}
		if r := reason(pt.Args[0]); r != "" {
			c.errorf(pt.Span, "E_KEY_INCONSISTENT",
				"%s cannot be a Set element or Map key: %s (R-06-HASH-6)",
				contractName(pt.Args[0]), r)
		}
	})
}

// groupKeyReason is why a group is not a consistent key: a `Comparable`
// field list omitting a field `==` compares, or a field of inconsistent
// key type. "" when consistent.
func groupKeyReason(x *parse.GroupDecl, fieldReason func(parse.TypeExpr) string) string {
	if x.Derives != nil {
		var eq, ord []parse.Ident
		hasOrd := false
		for _, it := range x.Derives.Contracts {
			switch contractName(it.Contract) {
			case "Equatable":
				eq = it.Fields
			case "Comparable":
				hasOrd, ord = true, it.Fields
			}
		}
		if hasOrd && len(ord) > 0 {
			inOrd := map[string]bool{}
			for _, f := range ord {
				inOrd[f.Name] = true
			}
			compared := eq
			if len(compared) == 0 {
				for _, f := range x.Fields {
					compared = append(compared, f.Name)
				}
			}
			for _, f := range compared {
				if !inOrd[f.Name] {
					return "its Comparable field list omits " + f.Name + ", which == compares, so ordering and equality disagree"
				}
			}
		}
	}
	for _, f := range x.Fields {
		if r := fieldReason(f.Typ); r != "" {
			return "its field " + f.Name.Name + " is not a consistent key (" + r + ")"
		}
	}
	return ""
}

// classKeyReason is why a class is not a consistent key: two different
// projections, a projection that drops a field a function of the class
// reads (finding #1300), or an inconsistent projection result.
func classKeyReason(cd *parse.ClassDecl, resultReason func(parse.TypeExpr) string) string {
	eqf, ordf := classMethod(cd, "equality_key"), classMethod(cd, "order_key")
	if eqf != nil && ordf != nil {
		return "its equality_key and order_key are different projections, so ordering and equality may disagree; give the class one key (order_key serves both)"
	}
	proj := eqf
	if proj == nil {
		proj = ordf
	}
	if proj == nil {
		return ""
	}
	if dropped := droppedFields(cd, proj); len(dropped) > 0 {
		return "its " + proj.Name.Name + " drops state a function of the class reads (" +
			strings.Join(dropped, ", ") + "), so equal values can differ observably; project every such field unchanged (a group of the fields)"
	}
	if len(proj.Returns) == 1 {
		if r := resultReason(proj.Returns[0]); r != "" {
			return "its " + proj.Name.Name + " result is not a consistent key (" + r + ")"
		}
	}
	return ""
}

// droppedFields lists the fields of cd that a function of the class
// other than the key projections reads but that the projection proj does
// not expose unchanged. The analysis is bounded (finding #1300): a
// projection that is not a single `return expr`, or that passes its
// parameter whole to a call, is not analysed and drops nothing. A field
// is exposed when `p.f` is, through parentheses, constructor or type
// conversion calls (a capitalised bare callee) and their arguments, an
// operand of the returned value; any other use (`Math.quotient(p.f, 16)`,
// arithmetic, a deeper member) is lossy.
func droppedFields(cd *parse.ClassDecl, proj *parse.FunctionDecl) []string {
	if proj.Body == nil || len(proj.Body.Stmts) != 1 || len(proj.Params) != 1 {
		return nil
	}
	ret, ok := proj.Body.Stmts[0].(*parse.ReturnStmt)
	if !ok || len(ret.Values) != 1 {
		return nil
	}
	param := proj.Params[0].Name.Name
	exposed := map[string]bool{}
	opaque := false
	var walk func(e parse.Expr, transparent bool)
	walk = func(e parse.Expr, transparent bool) {
		switch x := e.(type) {
		case *parse.MemberExpr:
			if id, ok := x.Object.(*parse.IdentExpr); ok && id.Name.Name == param {
				if transparent {
					exposed[x.Member.Name] = true
				}
				return
			}
			walk(x.Object, false)
		case *parse.IdentExpr:
			if x.Name.Name == param {
				opaque = true // the parameter passed whole: not analysed
			}
		case *parse.CallExpr:
			t := false
			if id, ok := x.Func.(*parse.IdentExpr); ok && id.Name.Name != "" &&
				id.Name.Name[0] >= 'A' && id.Name.Name[0] <= 'Z' {
				t = transparent
			} else {
				walk(x.Func, false)
			}
			for _, a := range x.Args {
				walk(a.Value, t)
			}
		case *parse.BinaryExpr:
			walk(x.Left, false)
			walk(x.Right, false)
		case *parse.UnaryExpr:
			walk(x.X, false)
		default:
			parse.Walk(e, func(n parse.Node) {
				if id, ok := n.(*parse.IdentExpr); ok && id.Name.Name == param {
					opaque = true
				}
			})
		}
	}
	walk(ret.Values[0], true)
	if opaque {
		return nil
	}
	var fields []string
	isField := map[string]bool{}
	for _, zone := range [][]parse.Node{cd.Private, cd.Public} {
		for _, m := range zone {
			if v, ok := m.(*parse.TypedVarDecl); ok {
				fields = append(fields, v.Name.Name)
				isField[v.Name.Name] = true
			}
		}
	}
	read := map[string]bool{}
	for _, zone := range [][]parse.Node{cd.Private, cd.Public} {
		for _, m := range zone {
			fd, ok := m.(*parse.FunctionDecl)
			if !ok || fd == proj || fd.Name.Name == "equality_key" || fd.Name.Name == "order_key" {
				continue
			}
			parse.Walk(fd, func(n parse.Node) {
				if me, ok := n.(*parse.MemberExpr); ok && isField[me.Member.Name] {
					read[me.Member.Name] = true
				}
			})
		}
	}
	var dropped []string
	for _, f := range fields {
		if read[f] && !exposed[f] {
			dropped = append(dropped, f)
		}
	}
	return dropped
}

// contractName is the last name segment of a named type expression.
func contractName(te parse.TypeExpr) string {
	switch t := te.(type) {
	case *parse.NamedType:
		if len(t.Name) > 0 {
			return t.Name[len(t.Name)-1].Name
		}
	case *parse.ParamType:
		return contractName(t.Base)
	}
	return ""
}

// checkGroupInvariants enforces R-04-INV-4 (finding #1341): the `invariant` clauses of a group
// are stated as contract clauses of the functions that take or return it
// (parse.expandGroupInvariants), which a generic group's type arguments leave open; a generic
// group with an invariant clause is E_GROUP_INVARIANT.
func (c *checker) checkGroupInvariants() {
	var visit func(d parse.Node)
	visit = func(d parse.Node) {
		switch x := d.(type) {
		case *parse.PackageDecl:
			for _, m := range x.Decls {
				visit(m)
			}
		case *parse.GroupDecl:
			if len(x.Params) > 0 && len(x.Invariants) > 0 {
				c.errorf(x.Name.Span, "E_GROUP_INVARIANT",
					"group %s is generic and declares an invariant clause: an invariant belongs to a group without type parameters (R-04-INV-4)",
					x.Name.Name)
			}
		}
	}
	for _, d := range c.file.Decls {
		visit(d)
	}
}
