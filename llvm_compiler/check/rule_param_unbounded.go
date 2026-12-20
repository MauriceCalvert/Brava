package check

import (
	"fmt"
	"strings"

	"bravac/diag"
	"bravac/parse"
)

// R-04-PARAM-4, E_INSTANTIATION_UNBOUNDED: a parameterised group, class or
// function whose instantiation requires an instantiation of itself with a
// type argument that strictly contains its own type parameter has no
// finite set of instances, so monomorphisation (R-04-PARAM-1) cannot
// compile it (`Wrapper(T)` holding `@Wrapper(Wrapper(T))`; `f(x: T)`
// calling `f(List(T))`).
//
// The test is the standard expanding-cycle test (ECMA-335 II.9.2, Go's
// "instantiation cycle"). A node is a type parameter of a declaration
// (`Wrapper.T`, `depth.T`). Each instantiation a declaration makes of a
// generic declaration of the unit, `D(A1, …, An)`, gives, for each of the
// declaration's own type parameters P met in Ai, an edge P → D.param(i):
// a copying edge when Ai is P itself (or `@P`: an optional of an optional
// is the optional, R-08-MAP_OPT-3), an expanding edge when Ai strictly
// contains P (`List(P)`, `Wrapper(P)`). The program is rejected when an
// expanding edge lies on a cycle, at the instantiation that makes it.
//
// The instantiations are those a group's fields, a class's fields and
// constructors and functions, and a function's signature and body write
// as types, and — once the checker has typed the bodies — the calls of
// the unit's generic functions, their type arguments unified from the
// arguments' types. A function of a class is a declaration of its own,
// instantiated where it is called, not with every instance of the class:
// `split(s: List(T), …) return List(List(T))` in `class List(T)` makes a
// List(List(T)) for each List(T) it is called on, and no more. A
// function nested in another counts as part of it. The analysis is
// bounded to the unit's own declarations: an imported generic cannot
// instantiate a declaration of its consumer back (packages are acyclic,
// R-12-USE-1). A call argument is read by the type the checker gave it:
// where that type leaves a part open (a `List(x)` built in the argument
// itself is a List of no element type), the open part adds no edge, and
// such a cycle is found only when the argument is written through a
// declared binding (`wider: Box(List(T)) = …`).
//
// The type part runs before resolution (checkUnboundedTypeInstantiation),
// because resolving an instance of an unbounded type expands it without
// end; the call part runs after the checker has typed the bodies
// (checker.checkUnboundedInstantiation), before the prover and the
// lowerer, which instantiate per call.

// instNode is one type parameter of one declaration of the graph.
type instNode struct {
	decl  int
	param string
}

// instEdge is one instantiation P → D.param: grows when the type
// argument strictly contains P.
type instEdge struct {
	from, to instNode
	grows    bool
	span     parse.Span
	what     string // the instantiation as written or inferred, for the diagnostic
}

type instGraph struct {
	names   []string
	params  [][]string // a group's or class's declared parameters; nil for a function
	byType  map[string]int
	byFunc  map[*parse.FunctionDecl]int
	funcs   []*parse.FunctionDecl
	edges   []instEdge
	members [][]parse.Node // a group's or class's non-function members to walk
}

func (g *instGraph) add(name string, params []string) int {
	g.names = append(g.names, name)
	g.params = append(g.params, params)
	g.funcs = append(g.funcs, nil)
	g.members = append(g.members, nil)
	return len(g.names) - 1
}

// buildInstGraph collects the unit's groups, classes and functions and the
// instantiations their type expressions write.
func buildInstGraph(f *parse.File) *instGraph {
	g := &instGraph{byType: map[string]int{}, byFunc: map[*parse.FunctionDecl]int{}}
	addFunc := func(fd *parse.FunctionDecl) {
		i := g.add(fd.Name.Name, nil)
		g.funcs[i] = fd
		g.byFunc[fd] = i
	}
	var collect func(d parse.Node)
	collect = func(d parse.Node) {
		switch x := d.(type) {
		case *parse.PackageDecl:
			for _, m := range x.Decls {
				collect(m)
			}
		case *parse.GroupDecl:
			if len(x.Params) == 0 {
				return
			}
			i := g.add(x.Name.Name, typeParamNames(x.Params))
			g.byType[x.Name.Name] = i
			for _, fl := range x.Fields {
				if fl.Typ != nil {
					g.members[i] = append(g.members[i], fl.Typ)
				}
			}
		case *parse.ClassDecl:
			owner := -1
			if len(x.Params) > 0 {
				owner = g.add(x.Name.Name, typeParamNames(x.Params))
				g.byType[x.Name.Name] = owner
			}
			for _, zone := range [][]parse.Node{x.Private, x.Public} {
				for _, m := range zone {
					if fd, ok := m.(*parse.FunctionDecl); ok {
						addFunc(fd)
					} else if owner >= 0 && m != nil {
						g.members[owner] = append(g.members[owner], m)
					}
				}
			}
		case *parse.FunctionDecl:
			addFunc(x)
		}
	}
	for _, d := range f.Decls {
		collect(d)
	}
	for i := range g.names {
		if fd := g.funcs[i]; fd != nil {
			g.typeEdges(i, fd)
			continue
		}
		for _, m := range g.members[i] {
			g.typeEdges(i, m)
		}
	}
	return g
}

func typeParamNames(ps []parse.TypeParam) []string {
	out := make([]string, len(ps))
	for i, p := range ps {
		out[i] = p.Name.Name
	}
	return out
}

// typeEdges adds the edges of every instantiation of a generic group or
// class of the unit written as a type inside root, which belongs to the
// declaration from.
func (g *instGraph) typeEdges(from int, root parse.Node) {
	parse.Walk(root, func(n parse.Node) {
		pt, ok := n.(*parse.ParamType)
		if !ok {
			return
		}
		nt, ok := pt.Base.(*parse.NamedType)
		if !ok || len(nt.Name) != 1 {
			return
		}
		to, ok := g.byType[nt.Name[0].Name]
		if !ok || len(g.params[to]) != len(pt.Args) {
			return
		}
		for i, a := range pt.Args {
			for _, p := range syntaxTypeParams(a) {
				g.edges = append(g.edges, instEdge{
					from:  instNode{from, p},
					to:    instNode{to, g.params[to][i]},
					grows: !syntaxIsParam(a, p),
					span:  pt.Span,
					what:  renderInstType(pt),
				})
			}
		}
	})
}

// syntaxTypeParams lists the type parameters a type expression mentions.
func syntaxTypeParams(te parse.TypeExpr) []string {
	var out []string
	seen := map[string]bool{}
	note := func(s string) {
		if isTypeParamName(s) && !seen[s] {
			seen[s] = true
			out = append(out, s)
		}
	}
	parse.Walk(te, func(n parse.Node) {
		switch x := n.(type) {
		case *parse.NamedType:
			if len(x.Name) == 1 {
				note(x.Name[0].Name)
			}
		case *parse.ConstrainedType:
			note(x.Name.Name)
		}
	})
	return out
}

// syntaxIsParam: te is the type parameter p itself, or an optional of it
// (`@P` copies: an optional of an optional is the optional).
func syntaxIsParam(te parse.TypeExpr, p string) bool {
	for {
		r, ok := te.(*parse.RefType)
		if !ok {
			break
		}
		te = r.Elem
	}
	switch x := te.(type) {
	case *parse.NamedType:
		return len(x.Name) == 1 && x.Name[0].Name == p
	case *parse.ConstrainedType:
		return x.Name.Name == p
	}
	return false
}

func renderInstType(te parse.TypeExpr) string {
	switch x := te.(type) {
	case *parse.NamedType:
		parts := make([]string, len(x.Name))
		for i, id := range x.Name {
			parts[i] = id.Name
		}
		if len(parts) == 0 {
			return "…"
		}
		return strings.Join(parts, ".")
	case *parse.ConstrainedType:
		return x.Name.Name
	case *parse.RefType:
		return "@" + renderInstType(x.Elem)
	case *parse.ParamType:
		args := make([]string, len(x.Args))
		for i, a := range x.Args {
			args[i] = renderInstType(a)
		}
		return renderInstType(x.Base) + "(" + strings.Join(args, ", ") + ")"
	}
	return "…"
}

// callEdges adds, for each function of the unit, the edges of the calls
// it makes of the unit's generic functions, their type arguments unified
// from the arguments' types (CallTypeArgs's unification). render names a
// type argument for the diagnostic.
func (g *instGraph) callEdges(cr *CheckResult, render func(*TypeInfo) string) {
	for i, fd := range g.funcs {
		if fd == nil {
			continue
		}
		parse.Walk(fd, func(n parse.Node) {
			call, ok := n.(*parse.CallExpr)
			if !ok {
				return
			}
			var sym *Symbol
			var recv parse.Expr
			switch fn := call.Func.(type) {
			case *parse.IdentExpr:
				if sym = cr.Overload[call]; sym == nil {
					sym = cr.Refs[fn]
				}
			case *parse.MemberExpr:
				if sym = cr.MethodOverload[call]; sym != nil {
					recv = fn.Object
				}
			}
			if sym == nil || sym.Type == nil || sym.Type.Kind != TkFunc {
				return
			}
			callee, ok := sym.Decl.(*parse.FunctionDecl)
			if !ok {
				return
			}
			to, ok := g.byFunc[callee]
			if !ok {
				return
			}
			params := sym.Type.Params
			args := make([]parse.Expr, len(params))
			next := 0
			if recv != nil && len(args) > 0 {
				args[0] = recv
				next = 1
			}
			for _, a := range call.Args {
				j := next
				if a.Name.Name != "" {
					j = -1
					for k, p := range callee.Params {
						if p.Name.Name == a.Name.Name {
							j = k
						}
					}
				} else {
					next++
				}
				if j >= 0 && j < len(args) {
					args[j] = a.Value
				}
			}
			subst := map[string]*TypeInfo{}
			for j, pt := range params {
				if args[j] == nil {
					continue
				}
				if at := cr.TypeOf[args[j]]; at != nil {
					unifyTypeParamsAny(collectionViewKV(pt), at, subst)
				}
			}
			for name, ti := range subst {
				var occ []string
				collectTypeParams(ti, map[*TypeInfo]bool{}, &occ)
				seen := map[string]bool{}
				for _, p := range occ {
					if seen[p] {
						continue
					}
					seen[p] = true
					g.edges = append(g.edges, instEdge{
						from:  instNode{i, p},
						to:    instNode{to, name},
						grows: !typeIsParam(ti, p),
						span:  call.Span,
						what:  fmt.Sprintf("%s(%s = %s)", callee.Name.Name, name, render(ti)),
					})
				}
			}
		})
	}
}

// typeIsParam is syntaxIsParam over a type.
func typeIsParam(ti *TypeInfo, p string) bool {
	for ti != nil && ti.Kind == TkRef {
		ti = ti.Elem
	}
	return ti != nil && ti.Kind == TkTypeParam && ti.ParamName == p
}

// unbounded reports, once per strongly connected component of the graph,
// the first expanding edge (in the order the edges were met) whose ends
// lie on one cycle.
func (g *instGraph) unbounded(file string) []diag.Diagnostic {
	adj := map[instNode][]instNode{}
	var nodes []instNode
	known := map[instNode]bool{}
	note := func(n instNode) {
		if !known[n] {
			known[n] = true
			nodes = append(nodes, n)
		}
	}
	for _, e := range g.edges {
		note(e.from)
		note(e.to)
		adj[e.from] = append(adj[e.from], e.to)
	}
	// Tarjan's strongly connected components.
	index := map[instNode]int{}
	low := map[instNode]int{}
	onStack := map[instNode]bool{}
	comp := map[instNode]int{}
	var stack []instNode
	counter, ncomp := 0, 0
	var strong func(v instNode)
	strong = func(v instNode) {
		index[v], low[v] = counter, counter
		counter++
		stack = append(stack, v)
		onStack[v] = true
		for _, w := range adj[v] {
			if _, seen := index[w]; !seen {
				strong(w)
				if low[w] < low[v] {
					low[v] = low[w]
				}
			} else if onStack[w] && index[w] < low[v] {
				low[v] = index[w]
			}
		}
		if low[v] == index[v] {
			for {
				w := stack[len(stack)-1]
				stack = stack[:len(stack)-1]
				onStack[w] = false
				comp[w] = ncomp
				if w == v {
					break
				}
			}
			ncomp++
		}
	}
	for _, n := range nodes {
		if _, seen := index[n]; !seen {
			strong(n)
		}
	}
	var out []diag.Diagnostic
	reported := map[int]bool{}
	for _, e := range g.edges {
		if !e.grows || comp[e.from] != comp[e.to] || reported[comp[e.from]] {
			continue
		}
		reported[comp[e.from]] = true
		out = append(out, diag.Diagnostic{
			File:     file,
			Span:     e.span,
			Severity: diag.Error,
			Code:     "E_INSTANTIATION_UNBOUNDED",
			Message: fmt.Sprintf("%s has no finite set of instances: %s requires %s, whose type argument strictly contains %s, and that instance requires a larger one again, without end; monomorphisation needs a finite set (R-04-PARAM-4)",
				g.names[e.to.decl], g.names[e.from.decl], e.what, e.from.param),
		})
	}
	return out
}

// checkUnboundedTypeInstantiation is R-04-PARAM-4 over the types the unit
// writes, run before resolution: resolving an instance of an unbounded
// type would expand it without end.
func checkUnboundedTypeInstantiation(f *parse.File) []diag.Diagnostic {
	return buildInstGraph(f).unbounded(f.Name)
}

// checkUnboundedInstantiation is R-04-PARAM-4 with the calls of the unit's
// generic functions, whose type arguments the checker has inferred.
func (c *checker) checkUnboundedInstantiation() {
	g := buildInstGraph(c.file)
	g.callEdges(c.cr, c.bindTypeName)
	c.diags = append(c.diags, g.unbounded(c.file.Name)...)
}
