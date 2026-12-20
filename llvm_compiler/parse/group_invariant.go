package parse

import (
	"strconv"

	"bravac/scan"
)

// Group invariants (R-04-INV-1 .. R-04-INV-6, finding #1341).
//
// `invariant <expr>` on a non-generic group declares a condition over the group's fields.
// expandGroupInvariants states it as ordinary contract clauses, so the checker, the prover and
// the run-time contract checks need no further notion of it:
//
//   - a generated Boolean predicate `invariant_of_<g>(f1: T1, ..., fn: Tn)` (g the group's name in lowercase words) whose body is
//     `return <invariant>`; its parameters are the group's fields, so the clause is written over
//     the bare field names, exactly as the author wrote it (R-04-INV-2);
//   - a generated predicate `group_invariant_of_<g>(v: G)` whose body is
//     `return invariant_of_<g>(v.f1, ..., v.fn)`;
//   - every function of the same declaration list gets, for each parameter `p: G`,
//     the clause `require group_invariant_of_g(p)`, and, when it has a body and is no generator,
//     for each `mutable` parameter and for each result of type G the matching `ensure`
//     (R-04-INV-3, R-04-INV-5). The groups of other packages are handled by the resolver
//     (check/group_invariant_scope.go), which knows the `use` clauses. The prover reads the predicate
//     call as the condition over the field paths (R-11-RET-8, R-11-RET-9), so a function may
//     rely on the invariant of its parameters and has to preserve it in its results; a caller
//     knows the call atom of a variable the result of a call was bound to (R-04-INV-7).

// invariantPredName is the name of the generated predicate of group g.
func invariantPredName(g string) string { return "invariant_of_" + snakeCase(g) }

// GroupInvariantName is the name of the generated predicate of a whole value of group g
// (`group_invariant_of_g(v: G)`, R-04-INV-2): the form the contract clauses call, so that the
// invariant of a variable is one call atom of the prover (R-04-INV-7).
func GroupInvariantName(g string) string { return "group_invariant_of_" + snakeCase(g) }

func groupInvariantName(g string) string { return GroupInvariantName(g) }

// snakeCase spells a MixedCase type name as a lowercase function-name word:
// `StationState` becomes `station_state`.
func snakeCase(g string) string {
	var out []rune
	for i, r := range g {
		if r >= 'A' && r <= 'Z' {
			if i > 0 && (g[i-1] < 'A' || g[i-1] > 'Z') && g[i-1] != '_' {
				out = append(out, '_')
			}
			r += 'a' - 'A'
		}
		out = append(out, r)
	}
	return string(out)
}

// expandGroupInvariants adds the predicate of every group with invariant clauses after the
// group, and the implied `require`/`ensure` clauses to the functions of the list. vis is the
// parallel visibility table of a package body (nil for a program unit); the predicate takes
// the visibility of its group.
func expandGroupInvariants(decls []Node, vis []Visibility) ([]Node, []Visibility) {
	groups := map[string]*GroupDecl{}
	for _, d := range decls {
		if g, ok := d.(*GroupDecl); ok && len(g.Invariants) > 0 && len(g.Params) == 0 {
			groups[g.Name.Name] = g
		}
	}
	if len(groups) == 0 {
		return decls, vis
	}
	if vis != nil && len(vis) != len(decls) {
		return decls, vis
	}
	var out []Node
	var outVis []Visibility
	for i, d := range decls {
		out = append(out, d)
		if vis != nil {
			outVis = append(outVis, vis[i])
		}
		switch x := d.(type) {
		case *GroupDecl:
			if groups[x.Name.Name] == x {
				out = append(out, invariantPredicate(x), groupInvariantPredicate(x))
				if vis != nil {
					outVis = append(outVis, vis[i], vis[i])
				}
			}
		case *FunctionDecl:
			addInvariantClauses(x, ownGroups(groups))
		}
	}
	return out, outVis
}

// invariantPredicate is `function invariant_of_g(fields...) return Boolean` over the clauses.
func invariantPredicate(g *GroupDecl) *FunctionDecl {
	sp := g.Name.Span
	var params []Parameter
	for _, f := range g.Fields {
		params = append(params, Parameter{Span: f.Span, Name: f.Name, Typ: f.Typ})
	}
	cond := g.Invariants[0]
	for _, e := range g.Invariants[1:] {
		cond = &BinaryExpr{Span: sp, Op: scan.KW_AND, Left: parenthesised(cond), Right: parenthesised(e)}
	}
	return &FunctionDecl{
		Span:        sp,
		Name:        Ident{Name: invariantPredName(g.Name.Name), Span: sp},
		Params:      params,
		Returns:     []TypeExpr{&NamedType{Span: sp, Name: []Ident{{Name: "Boolean", Span: sp}}}},
		Requires:    []Expr{&NoneLit{Span: sp}},
		Ensures:     []Expr{&NoneLit{Span: sp}},
		Body:        &Block{Span: sp, Stmts: []Stmt{&ReturnStmt{Span: sp, Values: []Expr{cond}}}},
		InvariantOf: g.Name.Name,
	}
}

// groupInvariantPredicate is `function group_invariant_of_g(v: G) return Boolean`, the
// invariant of a whole value.
func groupInvariantPredicate(g *GroupDecl) *FunctionDecl {
	sp := g.Name.Span
	v := Ident{Name: "v", Span: sp}
	return &FunctionDecl{
		Span:        sp,
		Name:        Ident{Name: groupInvariantName(g.Name.Name), Span: sp},
		Params:      []Parameter{{Span: sp, Name: v, Typ: &NamedType{Span: sp, Name: []Ident{g.Name}}}},
		Returns:     []TypeExpr{&NamedType{Span: sp, Name: []Ident{{Name: "Boolean", Span: sp}}}},
		Requires:    []Expr{&NoneLit{Span: sp}},
		Ensures:     []Expr{&NoneLit{Span: sp}},
		Body:        &Block{Span: sp, Stmts: []Stmt{&ReturnStmt{Span: sp, Values: []Expr{fieldCall(g, func() Expr { return &IdentExpr{Span: sp, Name: v} })}}}},
		InvariantOf: g.Name.Name,
	}
}

// parenthesised marks a binary expression as written in parentheses, so that joining two
// clauses with `and` is not read as a mixed-operator expression (R-01-OP_BOOL-2).
func parenthesised(e Expr) Expr {
	if b, ok := e.(*BinaryExpr); ok {
		c := *b
		c.Parenthesised = true
		return &c
	}
	return e
}

// invariantCall is `group_invariant_of_g(p)` for the value `arg` of group g, written
// `P.group_invariant_of_g(p)` when the group is another package's and qual names that package.
func invariantCall(g *GroupDecl, qual []Ident, arg func() Expr) Expr {
	sp := g.Name.Span
	name := Ident{Name: groupInvariantName(g.Name.Name), Span: sp}
	var fn Expr = &IdentExpr{Span: sp, Name: name}
	if len(qual) > 0 {
		var obj Expr = &IdentExpr{Span: sp, Name: qual[0]}
		for _, q := range qual[1:] {
			obj = &MemberExpr{Span: sp, Object: obj, Member: q}
		}
		fn = &MemberExpr{Span: sp, Object: obj, Member: name}
	}
	return &CallExpr{Span: sp, Func: fn, Args: []Argument{{Span: sp, Value: arg()}}}
}

// fieldCall is `invariant_of_g(p.f1, ..., p.fn)` for the value `arg` of group g.
func fieldCall(g *GroupDecl, arg func() Expr) Expr {
	sp := g.Name.Span
	var args []Argument
	for _, f := range g.Fields {
		args = append(args, Argument{Span: sp,
			Value: &MemberExpr{Span: sp, Object: arg(), Member: Ident{Name: f.Name.Name, Span: sp}}})
	}
	return &CallExpr{Span: sp, Func: &IdentExpr{Span: sp, Name: Ident{Name: invariantPredName(g.Name.Name), Span: sp}}, Args: args}
}

// groupOf names the invariant group a type expression is, or nil.
func groupOf(t TypeExpr, groups map[string]*GroupDecl) *GroupDecl {
	if n, ok := t.(*NamedType); ok && len(n.Name) == 1 && n.Value == nil {
		return groups[n.Name[0].Name]
	}
	return nil
}

// withoutNone drops the empty-contract clause `none` before a real clause joins it.
func withoutNone(cs []Expr) []Expr {
	var out []Expr
	for _, c := range cs {
		if _, ok := c.(*NoneLit); !ok {
			out = append(out, c)
		}
	}
	return out
}

// expandPackageGroupInvariants gives the functions of every file of a merged package the clauses
// of the groups the other files of the package declare (R-04-INV-5, finding #1343 item 4): each
// file's own groups were handled when the file was parsed. A function that already carries the
// clause of a parameter is left alone, so a repeated merge adds nothing.
func expandPackageGroupInvariants(files []*File) {
	if len(files) < 2 {
		return
	}
	owner := map[string]*File{}
	groups := map[string]*GroupDecl{}
	for _, f := range files {
		pd := filePackageDecl(f)
		if pd == nil {
			continue
		}
		for _, d := range pd.Decls {
			if g, ok := d.(*GroupDecl); ok && len(g.Invariants) > 0 && len(g.Params) == 0 {
				groups[g.Name.Name] = g
				owner[g.Name.Name] = f
			}
		}
	}
	if len(groups) == 0 {
		return
	}
	for _, f := range files {
		pd := filePackageDecl(f)
		if pd == nil {
			continue
		}
		foreign := map[string]*GroupDecl{}
		for n, g := range groups {
			if owner[n] != f {
				foreign[n] = g
			}
		}
		if len(foreign) == 0 {
			continue
		}
		for _, d := range pd.Decls {
			if fn, ok := d.(*FunctionDecl); ok {
				addInvariantClauses(fn, ownGroups(foreign))
			}
		}
	}
}

// argKey spells the argument of a generated invariant call: `p` or `f'result`.
func argKey(e Expr) string {
	switch x := e.(type) {
	case *IdentExpr:
		return x.Name.Name
	case *AttrExpr:
		return argKey(x.X) + "'" + x.Attr.Name
	case *CallExpr: // f'result(i)
		if len(x.Args) == 1 {
			if n, ok := x.Args[0].Value.(*IntLiteral); ok {
				return argKey(x.Func) + "(" + n.Text + ")"
			}
		}
	}
	return ""
}

// hasInvariantCall reports whether cs already holds `group_invariant_of_g(arg)`.
func hasInvariantCall(cs []Expr, g *GroupDecl, arg Expr) bool {
	for _, c := range cs {
		call, ok := c.(*CallExpr)
		if !ok || len(call.Args) != 1 {
			continue
		}
		name := ""
		switch f := call.Func.(type) {
		case *IdentExpr:
			name = f.Name.Name
		case *MemberExpr:
			name = f.Member.Name
		}
		if name == groupInvariantName(g.Name.Name) && argKey(call.Args[0].Value) == argKey(arg) {
			return true
		}
	}
	return false
}

// GroupFinder names the group with invariant clauses that a parameter or result type expression
// denotes, and the package path its generated predicate is written through (nil when the predicate
// is a bare name). It returns nil for every other type.
type GroupFinder func(t TypeExpr) (g *GroupDecl, qual []Ident)

// AddInvariantClauses states the invariant clauses of R-04-INV-3 on fn for the groups find knows
// (R-04-INV-5). The resolver calls it for the groups of imported packages, which the parser cannot
// see; the clause a function already carries is not added again.
func AddInvariantClauses(fn *FunctionDecl, find GroupFinder) { addInvariantClauses(fn, find) }

// ownGroups is the GroupFinder of the groups of one declaration list.
func ownGroups(groups map[string]*GroupDecl) GroupFinder {
	return func(t TypeExpr) (*GroupDecl, []Ident) { return groupOf(t, groups), nil }
}

// addInvariantClauses gives fn the clauses of R-04-INV-3 and R-04-INV-5:
//
//   - every function (a bodyless one and a generator included) takes `require
//     group_invariant_of_g(p)` for a parameter `p: G`, so a call proves the invariant of its
//     argument; a body relies on it;
//   - a `mutable` parameter and the result(s) of a function with a body carry the matching `ensure`
//     (`f'result`, or `f'result(i)` for the i-th of several results). A function without a body has
//     no body to prove it, and a generator has no single return to check it at (R-11-ENSURE-7), so
//     neither assumes the invariant of a result: a caller proves it where it passes the value on.
func addInvariantClauses(fn *FunctionDecl, find GroupFinder) {
	if fn.InvariantOf != "" || fn.Interface {
		return
	}
	var reqs, enss []Expr
	for _, q := range fn.Params {
		g, qual := find(q.Typ)
		if g == nil {
			continue
		}
		name := q.Name
		arg := func() Expr { return &IdentExpr{Span: name.Span, Name: name} }
		if hasInvariantCall(fn.Requires, g, arg()) {
			continue
		}
		reqs = append(reqs, invariantCall(g, qual, arg))
		if q.Mutable && fn.Body != nil && !fn.Yields {
			enss = append(enss, invariantCall(g, qual, arg))
		}
	}
	if fn.Body != nil && !fn.Yields {
		fname := fn.Name
		for i, rt := range fn.Returns {
			g, qual := find(rt)
			if g == nil {
				continue
			}
			idx := i + 1
			single := len(fn.Returns) == 1
			arg := func() Expr {
				var e Expr = &AttrExpr{Span: fname.Span, X: &IdentExpr{Span: fname.Span, Name: fname},
					Attr: Ident{Name: "result", Span: fname.Span}}
				if !single {
					e = &CallExpr{Span: fname.Span, Func: e,
						Args: []Argument{{Span: fname.Span, Value: &IntLiteral{Span: fname.Span, Text: strconv.Itoa(idx)}}}}
				}
				return e
			}
			if !hasInvariantCall(fn.Ensures, g, arg()) {
				enss = append(enss, invariantCall(g, qual, arg))
			}
		}
	}
	if len(reqs) > 0 {
		fn.Requires = append(reqs, withoutNone(fn.Requires)...)
	}
	if len(enss) > 0 {
		fn.Ensures = append(enss, withoutNone(fn.Ensures)...)
	}
}
