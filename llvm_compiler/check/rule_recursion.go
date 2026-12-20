package check

import (
	"fmt"
	"strings"

	"bravac/parse"
)

// checkConstRecursion enforces R-12-CONST-3 / R-12-CONST-4 (§12.9):
// package-level constants whose initialiser expressions form a
// dependency cycle — either directly (`A: T = B`, `B: T = A`) or
// transitively through pure-function-call bodies — are rejected
// with E_RECURSION.
//
// The pass collects every package-level (and program-unit top-level)
// ConstDecl reachable from this checker invocation, including
// ConstDecls in imported packages reached via Scope.Imports. For each
// node, an outgoing edge is added for every IdentExpr / MemberExpr in
// the init expression tree that resolves to another ConstDecl, plus
// every CallExpr that targets a directly-named FunctionDecl whose
// body further references ConstDecls (transitive walk capped by
// recursionDepthLimit to avoid infinite descent through deeply nested
// helper chains).
//
// Cycle detection is Tarjan's strongly-connected-components algorithm
// adapted to compute SCCs and self-loops; any ConstDecl in a non-
// trivial SCC (size >= 2) OR participating in a self-loop is reported
// as a member of an initialisation cycle. The diagnostic names the
// cycle members in source order so the user can see the offending
// edges:
//
//	E_RECURSION: package-level constant %q participates in
//	  initialisation cycle: %s
//
// where the second %s is `A -> B -> A` for a two-const cycle.
//
// Brief 52 sub-task: closes finding-equivalent gap on the dormant
// E_RECURSION diagnostic (master_drain_close.md §Stage 4 dormant
// diagnostics). R-12-CONST-5 (compile-time step limit) is OUT of
// scope — the CTE evaluator itself doesn't exist; reclassified to a
// new finding under the single-deferral allowance.
func (c *checker) checkConstRecursion() {
	g := newConstGraph()
	c.collectConstNodes(g)
	if len(g.nodes) == 0 {
		return
	}
	for _, n := range g.nodes {
		c.addEdgesForInit(g, n, n.cd.Init, 0, map[*parse.FunctionDecl]bool{})
	}
	cycles := g.findCycles()
	for _, cycle := range cycles {
		c.emitCycleDiagnostic(cycle)
	}
}

// recursionDepthLimit caps how many nested pure-function-call levels
// the dependency walker descends through. 16 is generous for shallow
// pure-helper chains common in package-level initialisers while
// preventing runaway expansion on accidentally recursive helpers
// (which would otherwise be caught by R-12-REC-* function recursion
// rules — a separate cluster, future brief).
const recursionDepthLimit = 16

// constNode is one entry in the constant-dependency graph. Edges are
// kept as []*constNode rather than indices so callers can identify
// the constant cheaply when emitting diagnostics. fqn is the
// "<pkg>::<name>" key used to deduplicate across packages.
type constNode struct {
	cd   *parse.ConstDecl
	fqn  string
	pkg  string
	name string
	out  []*constNode
}

// constGraph is the dependency graph plus the FQN → node index used
// to deduplicate as edges are added.
type constGraph struct {
	nodes []*constNode
	byFQN map[string]*constNode
	byCD  map[*parse.ConstDecl]*constNode
}

func newConstGraph() *constGraph {
	return &constGraph{
		byFQN: map[string]*constNode{},
		byCD:  map[*parse.ConstDecl]*constNode{},
	}
}

// addNode returns the existing node for cd, or creates one. Idempotent
// across both the FQN and the *ConstDecl pointer keys so a cross-
// package ConstDecl reached twice (once as a direct dependency, once
// as an enumeration target) is represented exactly once.
func (g *constGraph) addNode(cd *parse.ConstDecl, pkg string) *constNode {
	if n, ok := g.byCD[cd]; ok {
		return n
	}
	name := ""
	if cd != nil {
		name = cd.Name.Name
	}
	fqn := pkg + "::" + name
	if n, ok := g.byFQN[fqn]; ok {
		g.byCD[cd] = n
		return n
	}
	n := &constNode{cd: cd, fqn: fqn, pkg: pkg, name: name}
	g.byCD[cd] = n
	g.byFQN[fqn] = n
	g.nodes = append(g.nodes, n)
	return n
}

// addEdge appends `to` to `from.out` unless it's already there.
func (g *constGraph) addEdge(from, to *constNode) {
	for _, e := range from.out {
		if e == to {
			return
		}
	}
	from.out = append(from.out, to)
}

// collectConstNodes seeds the graph with every package-level (and
// program-unit top-level) ConstDecl reachable from the current
// compilation. Walks the synthesised file's top-level decls plus the
// package scope's imports, so cross-package ConstDecls participate in
// cycle detection.
func (c *checker) collectConstNodes(g *constGraph) {
	c.collectFromFile(g, c.file, c.scope)
	c.collectFromImports(g)
}

// collectFromFile adds every package-level ConstDecl in f to g. The
// package qualifier is read from the enclosing PackageDecl, falling
// back to the package scope owner's name for program-unit inputs.
func (c *checker) collectFromFile(g *constGraph, f *parse.File, scope *Scope) {
	pkgName := packageNameFromScope(scope)
	for _, d := range f.Decls {
		switch n := d.(type) {
		case *parse.PackageDecl:
			pn := packageNameFromDecl(n)
			if pn != "" {
				pkgName = pn
			}
			for _, m := range n.Decls {
				if cd, ok := m.(*parse.ConstDecl); ok {
					g.addNode(cd, pkgName)
				}
			}
		case *parse.ConstDecl:
			g.addNode(n, pkgName)
		}
	}
}

// collectFromImports walks every imported package scope and adds its
// ConstDecls (any symbol whose Decl is *parse.ConstDecl) to the
// graph. Imports may transitively expose further packages; the
// resolver pre-builds a flat list, so a single pass over the
// package-scope Imports field is sufficient. Universe constants
// (Symbols with Decl==nil) are skipped — they have no initialiser
// expression and cannot participate in a cycle.
func (c *checker) collectFromImports(g *constGraph) {
	if c.scope == nil {
		return
	}
	seen := map[*Scope]bool{}
	c.collectImportsFromScope(g, c.scope, seen)
}

func (c *checker) collectImportsFromScope(g *constGraph, s *Scope, seen map[*Scope]bool) {
	if s == nil || seen[s] {
		return
	}
	seen[s] = true
	for _, imp := range s.Imports {
		if imp == nil || seen[imp] {
			continue
		}
		seen[imp] = true
		pkgName := packageNameFromScope(imp)
		for _, syms := range imp.Symbols {
			for _, sym := range syms {
				if sym == nil {
					continue
				}
				if cd, ok := sym.Decl.(*parse.ConstDecl); ok {
					g.addNode(cd, pkgName)
				}
			}
		}
		// Recurse into the imported package's own imports — chains of
		// re-exports are rare in Brava but the walker should be
		// uniform.
		c.collectImportsFromScope(g, imp, seen)
	}
	if s.Parent != nil {
		c.collectImportsFromScope(g, s.Parent, seen)
	}
}

// packageNameFromScope returns the package name associated with a
// scope. For ScopePackage owners with a *parse.PackageDecl Owner, the
// dotted name's tail; otherwise an empty string (program-unit input).
func packageNameFromScope(s *Scope) string {
	if s == nil {
		return ""
	}
	for cur := s; cur != nil; cur = cur.Parent {
		if cur.Kind != ScopePackage {
			continue
		}
		switch o := cur.Owner.(type) {
		case *parse.PackageDecl:
			return packageNameFromDecl(o)
		case *parse.File:
			if o == nil {
				continue
			}
			for _, d := range o.Decls {
				if pd, ok := d.(*parse.PackageDecl); ok {
					return packageNameFromDecl(pd)
				}
			}
		}
	}
	return ""
}

// packageNameFromDecl returns the dotted package name's tail.
func packageNameFromDecl(pd *parse.PackageDecl) string {
	if pd == nil || len(pd.Name) == 0 {
		return ""
	}
	return pd.Name[len(pd.Name)-1].Name
}

// addEdgesForInit walks the init expression e and adds an outgoing
// edge from `from` to every ConstDecl reached via IdentExpr or
// MemberExpr resolution. CallExpr to a pure FunctionDecl recurses
// into the callee's body, capped at recursionDepthLimit. The
// `visiting` map breaks function-recursion-via-helper cycles in the
// dependency walker itself (orthogonal to the const-cycle graph it
// builds).
func (c *checker) addEdgesForInit(g *constGraph, from *constNode, e parse.Expr, depth int, visiting map[*parse.FunctionDecl]bool) {
	if e == nil || depth > recursionDepthLimit {
		return
	}
	switch x := e.(type) {
	case *parse.IdentExpr:
		c.maybeAddIdentEdge(g, from, x)
	case *parse.MemberExpr:
		c.maybeAddMemberEdge(g, from, x)
		c.addEdgesForInit(g, from, x.Object, depth, visiting)
	case *parse.CallExpr:
		// Add the callee identifier's binding edge if the callee
		// itself is a ConstDecl (rare — fn pointer style — but
		// covered for uniformity).
		c.addEdgesForInit(g, from, x.Func, depth, visiting)
		for _, a := range x.Args {
			c.addEdgesForInit(g, from, a.Value, depth, visiting)
		}
		// Descend into the called function's body so that
		// `C: T = compute(A)` registers C → A even when A is read
		// inside compute. R-12-CONST-3 spec note explicitly covers
		// "transitively through pure function calls".
		if fd := resolveCallToFunctionDecl(c.cr, x); fd != nil && !visiting[fd] {
			visiting[fd] = true
			c.walkFunctionBodyForEdges(g, from, fd, depth+1, visiting)
			delete(visiting, fd)
		}
	case *parse.BinaryExpr:
		c.addEdgesForInit(g, from, x.Left, depth, visiting)
		c.addEdgesForInit(g, from, x.Right, depth, visiting)
	case *parse.UnaryExpr:
		c.addEdgesForInit(g, from, x.X, depth, visiting)
	case *parse.ConcatExpr:
		c.addEdgesForInit(g, from, x.Left, depth, visiting)
		c.addEdgesForInit(g, from, x.Right, depth, visiting)
	case *parse.RangeExpr:
		c.addEdgesForInit(g, from, x.Low, depth, visiting)
		c.addEdgesForInit(g, from, x.High, depth, visiting)
	case *parse.IndexExpr:
		c.addEdgesForInit(g, from, x.Array, depth, visiting)
		c.addEdgesForInit(g, from, x.Index, depth, visiting)
	case *parse.SafeNavExpr:
		c.addEdgesForInit(g, from, x.Object, depth, visiting)
	case *parse.ExistenceExpr:
		c.addEdgesForInit(g, from, x.X, depth, visiting)
	case *parse.AttrExpr:
		c.addEdgesForInit(g, from, x.X, depth, visiting)
	case *parse.StringLiteral:
		for _, p := range x.Parts {
			if p.IsExpr {
				c.addEdgesForInit(g, from, p.Expr, depth, visiting)
			}
		}
	}
}

// maybeAddIdentEdge inspects an IdentExpr. If it resolves to a
// ConstDecl already in the graph (or that can be added by FQN), add
// an edge from `from` to its node.
func (c *checker) maybeAddIdentEdge(g *constGraph, from *constNode, id *parse.IdentExpr) {
	sym, ok := c.cr.Refs[id]
	if !ok || sym == nil {
		return
	}
	cd, ok := sym.Decl.(*parse.ConstDecl)
	if !ok {
		return
	}
	pkg := packageNameFromScope(sym.Scope)
	to := g.addNode(cd, pkg)
	g.addEdge(from, to)
}

// maybeAddMemberEdge inspects a MemberExpr (`Pkg.Const` shape). When
// the Object is an IdentExpr resolving to a SymPackage with a
// populated Members scope, look up the member; if it's a ConstDecl,
// add an edge.
func (c *checker) maybeAddMemberEdge(g *constGraph, from *constNode, m *parse.MemberExpr) {
	objId, ok := m.Object.(*parse.IdentExpr)
	if !ok {
		return
	}
	pkgSym, ok := c.cr.Refs[objId]
	if !ok || pkgSym == nil || pkgSym.Members == nil {
		return
	}
	memSyms := pkgSym.Members.Symbols[m.Member.Name]
	if len(memSyms) == 0 || memSyms[0] == nil {
		return
	}
	cd, ok := memSyms[0].Decl.(*parse.ConstDecl)
	if !ok {
		return
	}
	to := g.addNode(cd, pkgSym.Name)
	g.addEdge(from, to)
}

// walkFunctionBodyForEdges scans fd's body and registers edges from
// `from` to every ConstDecl referenced by an IdentExpr or MemberExpr
// in the body. CallExprs encountered inside the body recurse the
// same way, depth-bounded.
func (c *checker) walkFunctionBodyForEdges(g *constGraph, from *constNode, fd *parse.FunctionDecl, depth int, visiting map[*parse.FunctionDecl]bool) {
	if fd == nil || fd.Body == nil || depth > recursionDepthLimit {
		return
	}
	w := astWalker{
		exprPred: func(e parse.Expr) bool {
			switch x := e.(type) {
			case *parse.IdentExpr:
				c.maybeAddIdentEdge(g, from, x)
			case *parse.MemberExpr:
				c.maybeAddMemberEdge(g, from, x)
			case *parse.CallExpr:
				if inner := resolveCallToFunctionDecl(c.cr, x); inner != nil && !visiting[inner] {
					visiting[inner] = true
					c.walkFunctionBodyForEdges(g, from, inner, depth+1, visiting)
					delete(visiting, inner)
				}
			}
			return false
		},
	}
	w.walkBlock(fd.Body)
}

// findCycles runs Tarjan's SCC algorithm over the graph and returns
// every non-trivial SCC plus every self-loop. Each cycle is returned
// as the slice of constNode pointers participating in it, in
// arbitrary-but-deterministic order (Tarjan stack order).
func (g *constGraph) findCycles() [][]*constNode {
	t := &tarjan{
		index:   map[*constNode]int{},
		lowlink: map[*constNode]int{},
		onStack: map[*constNode]bool{},
	}
	for _, n := range g.nodes {
		if _, seen := t.index[n]; !seen {
			t.strongconnect(n)
		}
	}
	var cycles [][]*constNode
	for _, scc := range t.sccs {
		// Non-trivial SCC: more than one node OR a single node with a
		// self-loop edge.
		if len(scc) > 1 {
			cycles = append(cycles, scc)
			continue
		}
		n := scc[0]
		for _, e := range n.out {
			if e == n {
				cycles = append(cycles, scc)
				break
			}
		}
	}
	return cycles
}

// tarjan holds the per-run state for Tarjan's SCC algorithm.
type tarjan struct {
	idx     int
	stack   []*constNode
	index   map[*constNode]int
	lowlink map[*constNode]int
	onStack map[*constNode]bool
	sccs    [][]*constNode
}

func (t *tarjan) strongconnect(v *constNode) {
	t.index[v] = t.idx
	t.lowlink[v] = t.idx
	t.idx++
	t.stack = append(t.stack, v)
	t.onStack[v] = true
	for _, w := range v.out {
		if _, seen := t.index[w]; !seen {
			t.strongconnect(w)
			if t.lowlink[w] < t.lowlink[v] {
				t.lowlink[v] = t.lowlink[w]
			}
		} else if t.onStack[w] {
			if t.index[w] < t.lowlink[v] {
				t.lowlink[v] = t.index[w]
			}
		}
	}
	if t.lowlink[v] == t.index[v] {
		var scc []*constNode
		for {
			n := len(t.stack) - 1
			w := t.stack[n]
			t.stack = t.stack[:n]
			t.onStack[w] = false
			scc = append(scc, w)
			if w == v {
				break
			}
		}
		t.sccs = append(t.sccs, scc)
	}
}

// emitCycleDiagnostic fires E_RECURSION on each ConstDecl in the
// cycle. Only ConstDecls owned by the current file (matching the
// checker's c.file pointer) attach to the diagnostic stream — cross-
// package members are validated when their own package is the unit
// under check, so emitting at every member from every checker
// invocation would multiply-report the same cycle.
//
// The message names the cycle path in the order discovered so the
// user can trace the offending edges.
func (c *checker) emitCycleDiagnostic(cycle []*constNode) {
	// Render the cycle path as `A -> B -> A` (closing back to the
	// first element). Order is Tarjan stack order, which is reverse
	// of source order but stable.
	names := make([]string, 0, len(cycle)+1)
	for i := len(cycle) - 1; i >= 0; i-- {
		names = append(names, displayName(cycle[i]))
	}
	if len(names) > 0 {
		names = append(names, names[0])
	}
	path := strings.Join(names, " -> ")
	for _, n := range cycle {
		if n.cd == nil {
			continue
		}
		if !c.ownsConstDecl(n.cd) {
			continue
		}
		c.errorf(parse.NodeSpan(n.cd), "E_RECURSION",
			"package-level constant %q participates in initialisation cycle: %s",
			n.name, path)
	}
}

// ownsConstDecl reports whether cd was declared in the file the
// current checker invocation is processing. Used to suppress
// duplicate diagnostics on cross-package members of a cycle.
func (c *checker) ownsConstDecl(cd *parse.ConstDecl) bool {
	if c.file == nil || cd == nil {
		return false
	}
	for _, d := range c.file.Decls {
		switch n := d.(type) {
		case *parse.ConstDecl:
			if n == cd {
				return true
			}
		case *parse.PackageDecl:
			for _, m := range n.Decls {
				if m == cd {
					return true
				}
			}
		}
	}
	return false
}

// displayName returns a user-facing identifier for n. For
// program-unit-level constants the bare name is enough; for package
// members the qualified `Pkg.Name` form makes cross-package cycles
// readable.
func displayName(n *constNode) string {
	if n == nil {
		return "<nil>"
	}
	if n.pkg == "" {
		return n.name
	}
	return fmt.Sprintf("%s.%s", n.pkg, n.name)
}
