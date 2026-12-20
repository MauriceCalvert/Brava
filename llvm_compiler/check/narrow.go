package check

import (
	"fmt"

	"bravac/parse"
	"bravac/scan"
)

// narrowState tracks per-block reference-narrowing layers. A `@T`
// identifier guarded by `?` (forward) or by an `if not ref?` block
// that exits unconditionally (early-exit) is observed as `T` in the
// affected scope. Layers form a stack: lookups search top-down, so an
// inner narrowing shadows an outer one and ordinary scope-exit pops
// the inner layer back off.
type narrowState struct {
	layers []map[*Symbol]*TypeInfo
	// paths parallels layers: the guarded access paths (`node.left`,
	// keyed by refPathKey) each layer narrows (R-08-CHECK-2..-6).
	paths []map[string]bool
}

// narrowedExprType returns the narrowed type of an ident expression if
// any layer has one for its symbol, otherwise the recorded TypeOf.
func (c *checker) narrowedExprType(e parse.Expr) *TypeInfo {
	if id, ok := e.(*parse.IdentExpr); ok {
		if sym, ok := c.cr.Refs[id]; ok && sym != nil {
			if t, ok := c.narrowedTypeOf(sym); ok {
				return t
			}
		}
	}
	return c.cr.TypeOf[e]
}

// narrowedTypeOf returns sym's narrowed type if any layer has one.
func (c *checker) narrowedTypeOf(sym *Symbol) (*TypeInfo, bool) {
	for i := len(c.narrow.layers) - 1; i >= 0; i-- {
		if t, ok := c.narrow.layers[i][sym]; ok {
			return t, true
		}
	}
	return nil, false
}

// narrowSym records a narrowed type for sym in the top layer.
func (c *checker) narrowSym(sym *Symbol, t *TypeInfo) {
	if len(c.narrow.layers) == 0 {
		return
	}
	top := c.narrow.layers[len(c.narrow.layers)-1]
	if top == nil {
		top = make(map[*Symbol]*TypeInfo)
		c.narrow.layers[len(c.narrow.layers)-1] = top
	}
	top[sym] = t
}

// narrowPath records the access path key as guarded in the top layer.
func (c *checker) narrowPath(key string) {
	n := len(c.narrow.paths)
	if n == 0 {
		return
	}
	if c.narrow.paths[n-1] == nil {
		c.narrow.paths[n-1] = map[string]bool{}
	}
	c.narrow.paths[n-1][key] = true
}

// refPathKey returns the key of a guardable access path: an identifier,
// or a chain of field reads rooted at one (`order.customer.name`).
func (c *checker) refPathKey(e parse.Expr) (string, bool) {
	switch x := e.(type) {
	case *parse.IdentExpr:
		sym := c.cr.Refs[x]
		if sym == nil {
			return "", false
		}
		return fmt.Sprintf("%p", sym), true
	case *parse.MemberExpr:
		k, ok := c.refPathKey(x.Object)
		if !ok {
			return "", false
		}
		return k + "." + x.Member.Name, true
	}
	return "", false
}

// isGuarded reports whether the `@T` access path e is narrowed to T at
// this point of the walk: an identifier narrowed by a guard, or a field
// path a guard named.
func (c *checker) isGuarded(e parse.Expr) bool {
	if t := c.narrowedExprType(e); t != nil && t.Kind != TkRef {
		if _, isID := e.(*parse.IdentExpr); isID {
			return true
		}
	}
	k, ok := c.refPathKey(e)
	if !ok {
		return false
	}
	for i := len(c.narrow.paths) - 1; i >= 0; i-- {
		if c.narrow.paths[i][k] {
			return true
		}
	}
	return false
}

// narrowedRead types a read of a `@T` variable that a `?` guard has
// narrowed to T (R-08-CHECK-2..-6) during the type pass: the read is a
// T value, recorded in NarrowedReads so the lowerer reads the payload of
// the `@T` storage. An operand that reads the optional itself (the
// operand of a further `x?` or `x?.f` test, an assignment target, a
// `mutable` argument; markOptionalOperand) keeps `@T`, as does `@Byte`,
// the raw-address optional of the foreign-function interface.
func (c *checker) narrowedRead(id *parse.IdentExpr) (*TypeInfo, bool) {
	if c.optionalOperands[id] {
		return nil, false
	}
	sym := c.cr.Refs[id]
	if sym == nil || sym.Type == nil || sym.Type.Kind != TkRef || sym.Type.Elem == nil {
		return nil, false
	}
	if sym.Kind != SymVariable && sym.Kind != SymParameter {
		return nil, false
	}
	t, ok := c.narrowedTypeOf(sym)
	if !ok || t != sym.Type.Elem || sym.Type.RawAddress {
		return nil, false
	}
	if c.cr.NarrowedReads == nil {
		c.cr.NarrowedReads = map[*parse.IdentExpr]*TypeInfo{}
	}
	c.cr.NarrowedReads[id] = t
	return t, true
}

// markOptionalOperand marks an identifier operand that reads a `@T` as
// the optional it is, even where a guard narrows it (narrowedRead).
func (c *checker) markOptionalOperand(e parse.Expr) {
	id, ok := e.(*parse.IdentExpr)
	if !ok {
		return
	}
	if c.optionalOperands == nil {
		c.optionalOperands = map[*parse.IdentExpr]bool{}
	}
	c.optionalOperands[id] = true
}

// checkRightOperand types the right operand of a binary expression under
// the narrowing its left operand implies, as ruleExpr walks it
// (R-08-CHECK-6): in `a and b` the guards of a narrow b; in `a or b`, b
// runs only when a is false.
func (c *checker) checkRightOperand(x *parse.BinaryExpr) *TypeInfo {
	var guards []parse.Expr
	switch x.Op {
	case scan.KW_AND:
		guards = positiveGuards(x.Left)
	case scan.KW_OR:
		guards = negativeGuards(x.Left)
	default:
		return c.checkExpr(x.Right)
	}
	c.pushNarrowLayer()
	c.applyGuards(guards)
	t := c.checkExpr(x.Right)
	c.popNarrowLayer()
	return t
}

// checkGuardedBlock types b in a fresh narrowing layer with guards
// applied, the type-pass twin of ruleGuardedBlock.
func (c *checker) checkGuardedBlock(guards []parse.Expr, b *parse.Block) {
	if b == nil {
		return
	}
	c.pushNarrowLayer()
	c.applyGuards(guards)
	c.recordNarrowRegions(guards, b.Span.Start, b.Span.End, false)
	c.checkBlock(b)
	c.popNarrowLayer()
}

// recordNarrowRegions notes, for the language server, where each guard
// operand that is a `@T` variable narrows it.
func (c *checker) recordNarrowRegions(guards []parse.Expr, start, end int, toBlockEnd bool) {
	if c.cr.NarrowedRegions == nil {
		return
	}
	for _, g := range guards {
		id, ok := g.(*parse.IdentExpr)
		if !ok {
			continue
		}
		sym := c.cr.Refs[id]
		if sym == nil || sym.Type == nil || sym.Type.Kind != TkRef || sym.Type.Elem == nil {
			continue
		}
		c.cr.NarrowedRegions[g] = NarrowRegion{Sym: sym, Type: sym.Type.Elem, Start: start, End: end, ToBlockEnd: toBlockEnd}
	}
}

// checkIfStmtNarrowing types an if statement's conditions and branches
// under the narrowing ruleIfStmtWithNarrowing applies (R-08-CHECK-2..-6),
// so a guarded read types as the T it is.
func (c *checker) checkIfStmtNarrowing(st *parse.IfStmt) {
	c.checkExpr(st.Cond)
	c.checkGuardedBlock(positiveGuards(st.Cond), st.Then)
	var falsified []parse.Expr
	falsified = append(falsified, negativeGuards(st.Cond)...)
	for _, e := range st.Elsifs {
		c.pushNarrowLayer()
		c.applyGuards(falsified)
		c.checkExpr(e.Cond)
		c.checkGuardedBlock(positiveGuards(e.Cond), e.Body)
		c.popNarrowLayer()
		falsified = append(falsified, negativeGuards(e.Cond)...)
	}
	c.checkGuardedBlock(falsified, st.Else)
	if st.Else == nil && len(st.Elsifs) == 0 && endsInTerminator(st.Then) {
		c.applyGuards(negativeGuards(st.Cond))
		c.recordNarrowRegions(negativeGuards(st.Cond), st.Span.End, st.Span.End, true)
	}
}

// narrowAfterLeave: the rest of the block after `exit when cond` /
// `next when cond` runs only when cond is false, so `exit when not x?`
// narrows x there (R-08-CHECK-4), in the type pass as the rule pass
// (rules_stmt.go) does: a read of x is a T (finding #2259: it stayed `@T`,
// and its present value lost its type's range).
func (c *checker) narrowAfterLeave(cond parse.Expr, end int) {
	guards := negativeGuards(cond)
	c.applyGuards(guards)
	c.recordNarrowRegions(guards, end, end, true)
}

// applyGuard narrows the access path x after a successful `x?`.
func (c *checker) applyGuard(x parse.Expr) {
	if id, ok := x.(*parse.IdentExpr); ok {
		if sym := c.cr.Refs[id]; sym != nil && sym.Type != nil {
			t := sym.Type
			if nt, ok := c.narrowedTypeOf(sym); ok {
				t = nt
			}
			if t.Kind == TkRef && t.Elem != nil {
				c.narrowSym(sym, t.Elem)
			}
		}
	}
	if k, ok := c.refPathKey(x); ok {
		c.narrowPath(k)
	}
}

// positiveGuards returns the operands `x` of the `x?` tests that hold
// whenever cond is true: cond itself, or the conjuncts of an `and`
// chain (R-08-CHECK-6).
func positiveGuards(cond parse.Expr) []parse.Expr {
	switch x := cond.(type) {
	case *parse.ExistenceExpr:
		return []parse.Expr{x.X}
	case *parse.BinaryExpr:
		if x.Op == scan.KW_AND {
			return append(positiveGuards(x.Left), positiveGuards(x.Right)...)
		}
	}
	return nil
}

// negativeGuards returns the operands `x` of the `x?` tests that hold
// whenever cond is false: `not x?`, or the disjuncts of an `or` chain of
// them (`not a? or not b?`).
func negativeGuards(cond parse.Expr) []parse.Expr {
	switch x := cond.(type) {
	case *parse.UnaryExpr:
		if x.Op == scan.KW_NOT {
			if ex, ok := x.X.(*parse.ExistenceExpr); ok {
				return []parse.Expr{ex.X}
			}
		}
	case *parse.BinaryExpr:
		if x.Op == scan.KW_OR {
			return append(negativeGuards(x.Left), negativeGuards(x.Right)...)
		}
	}
	return nil
}

// applyGuards narrows every path in xs in the top layer.
func (c *checker) applyGuards(xs []parse.Expr) {
	for _, x := range xs {
		c.applyGuard(x)
	}
}

// popNarrowLayer drops the most recent narrowing layer.
func (c *checker) popNarrowLayer() {
	n := len(c.narrow.layers)
	if n == 0 {
		return
	}
	c.narrow.layers = c.narrow.layers[:n-1]
	if m := len(c.narrow.paths); m > 0 {
		c.narrow.paths = c.narrow.paths[:m-1]
	}
}

// pushNarrowLayer starts a fresh narrowing layer.
func (c *checker) pushNarrowLayer() {
	c.narrow.layers = append(c.narrow.layers, map[*Symbol]*TypeInfo{})
	c.narrow.paths = append(c.narrow.paths, nil)
}

// endsInTerminator reports whether the last statement of b is a
// control-flow terminator (return / panic / unconditional exit when /
// infinite loop). The check is intentionally shallow — nested ifs do
// not count.
func endsInTerminator(b *parse.Block) bool {
	if b == nil || len(b.Stmts) == 0 {
		return false
	}
	last := b.Stmts[len(b.Stmts)-1]
	switch s := last.(type) {
	case *parse.ReturnStmt:
		return true
	case *parse.PanicStmt:
		return true
	case *parse.ExitWhenStmt:
		return s.Cond == nil
	case *parse.NextWhenStmt:
		return s.Cond == nil // an unconditional `next` leaves the iteration
	case *parse.LoopStmt:
		return !blockHasExit(s.Body)
	}
	return false
}

// blockHasExit reports whether b contains any `exit when` statement
// (conditional or unconditional). Used to decide whether a `loop ...
// end loop` is an infinite terminator.
func blockHasExit(b *parse.Block) bool {
	if b == nil {
		return false
	}
	for _, s := range b.Stmts {
		if stmtHasExit(s) {
			return true
		}
	}
	return false
}

// stmtHasExit recurses into nested blocks to find an exit-when.
func stmtHasExit(s parse.Stmt) bool {
	switch st := s.(type) {
	case *parse.ExitWhenStmt:
		return true
	case *parse.IfStmt:
		if blockHasExit(st.Then) || blockHasExit(st.Else) {
			return true
		}
		for _, e := range st.Elsifs {
			if blockHasExit(e.Body) {
				return true
			}
		}
	case *parse.WhileStmt:
		return blockHasExit(st.Body)
	case *parse.ForStmt:
		return blockHasExit(st.Body)
	case *parse.LoopStmt:
		return blockHasExit(st.Body)
	case *parse.TryStmt:
		return blockHasExit(st.Body) || blockHasExit(st.Handler)
	case *parse.WithStmt:
		if blockHasExit(st.FailBody()) {
			return true
		}
		if st.Handler != nil {
			return blockHasExit(st.Body) || blockHasExit(st.Handler)
		}
		return blockHasExit(st.Body)
	case *parse.CaseStmt:
		for _, w := range st.Whens {
			if blockHasExit(w.Body) {
				return true
			}
		}
	}
	return false
}

// ruleIfStmtWithNarrowing dispatches the rule walk over an if and its
// branches. A branch whose condition holds only when `x?` does (`x?`,
// an `and` chain of guards, R-08-CHECK-6) sees x narrowed; an `else`
// after `if not x?` sees x narrowed; and an `if not x?` whose body ends
// in a terminator narrows x in the rest of the enclosing block
// (R-08-CHECK-4). The condition expression is walked first so its own
// rules still fire.
func (c *checker) ruleIfStmtWithNarrowing(st *parse.IfStmt) {
	c.ruleRefOperand(st.Cond, "a condition") // R-08-CHECK-2 (#536)
	c.ruleExpr(st.Cond)
	c.ruleGuardedBlock(positiveGuards(st.Cond), st.Then)
	// Each later branch runs only when every earlier condition is false.
	var falsified []parse.Expr
	falsified = append(falsified, negativeGuards(st.Cond)...)
	for _, e := range st.Elsifs {
		c.pushNarrowLayer()
		c.applyGuards(falsified)
		c.ruleExpr(e.Cond)
		c.ruleGuardedBlock(positiveGuards(e.Cond), e.Body)
		c.popNarrowLayer()
		falsified = append(falsified, negativeGuards(e.Cond)...)
	}
	c.ruleGuardedBlock(falsified, st.Else)
	if st.Else == nil && len(st.Elsifs) == 0 && endsInTerminator(st.Then) {
		c.applyGuards(negativeGuards(st.Cond))
	}
}

// ruleGuardedBlock walks b in a fresh narrowing layer with guards applied.
func (c *checker) ruleGuardedBlock(guards []parse.Expr, b *parse.Block) {
	if b == nil {
		return
	}
	c.pushNarrowLayer()
	c.applyGuards(guards)
	c.ruleBlock(b)
	c.popNarrowLayer()
}

// rebindNarrowing applies an assignment `lhs = rhs` to the presence facts
// (R-08-CHECK-7, finding #1304): the facts about the fields of lhs end, and
// those about lhs itself end unless lhs is a name and rhs is proven present.
func (c *checker) rebindNarrowing(lhs, rhs parse.Expr) {
	id, isID := lhs.(*parse.IdentExpr)
	rt := c.narrowedExprType(rhs)
	present := isID && !isNoneLit(rhs) && rt != nil && rt.Kind != TkBad && (rt.Kind != TkRef || c.isGuarded(rhs))
	if present {
		// A union binding keeps a variant narrowing only when the assigned
		// value is a constructor of the narrowed variant (R-05-NARROW-3).
		if sym := c.cr.Refs[id]; sym != nil && c.variantArm[sym] != nil {
			if !c.constructsVariant(rhs, c.variantArm[sym]) {
				delete(c.variantArm, sym)
			}
		}
	}
	if present {
		c.invalidateNarrowingFields(lhs)
		return
	}
	c.invalidateNarrowing(lhs)
}

// invalidateNarrowing ends every presence fact about the access path e
// and the fields beneath it (R-08-CHECK-7, #1304), in every layer: an
// assignment in a branch leaves the join without the fact.
func (c *checker) invalidateNarrowing(e parse.Expr) {
	if id, ok := e.(*parse.IdentExpr); ok {
		if sym := c.cr.Refs[id]; sym != nil {
			for _, l := range c.narrow.layers {
				delete(l, sym)
			}
			delete(c.variantArm, sym)
		}
	}
	c.invalidateNarrowingFields(e)
	if k, ok := c.refPathKey(e); ok {
		for _, m := range c.narrow.paths {
			delete(m, k)
		}
	}
}

// invalidateNarrowingFields ends the facts about the fields beneath e.
func (c *checker) invalidateNarrowingFields(e parse.Expr) {
	k, ok := c.refPathKey(e)
	if !ok {
		return
	}
	for _, m := range c.narrow.paths {
		for key := range m {
			if len(key) > len(k) && key[:len(k)+1] == k+"." {
				delete(m, key)
			}
		}
	}
}

// constructsVariant reports whether e is a constructor (or the bare name,
// for a variant without fields) of the variant type vt.
func (c *checker) constructsVariant(e parse.Expr, names []string) bool {
	if call, ok := e.(*parse.CallExpr); ok {
		e = call.Func
	}
	if name := lastNameOf(e); name != "" {
		for _, n := range names {
			if name == n {
				return true
			}
		}
	}
	return false
}

// whenVariantNames returns the names a `when` pattern lists, or nil.
func whenVariantNames(p parse.WhenPattern) []string {
	if p.Others {
		return nil
	}
	if p.TypeName != nil {
		if nt, ok := p.TypeName.(*parse.NamedType); ok && len(nt.Name) > 0 {
			return []string{nt.Name[len(nt.Name)-1].Name}
		}
		return nil
	}
	var out []string
	for _, v := range p.Values {
		name := lastNameOf(v)
		if name == "" {
			return nil
		}
		out = append(out, name)
	}
	return out
}

// lastNameOf returns the final name of a (possibly qualified) name
// expression, or "".
func lastNameOf(e parse.Expr) string {
	switch x := e.(type) {
	case *parse.IdentExpr:
		return x.Name.Name
	case *parse.MemberExpr:
		return x.Member.Name
	}
	return ""
}

// pushVariantArm records that the arm for pattern narrows the subject
// symbol to the listed variants of its union (R-05-NARROW-3), returning
// the restore.
func (c *checker) pushVariantArm(sym *Symbol, p parse.WhenPattern) func() {
	names := whenVariantNames(p)
	if sym == nil || len(names) == 0 {
		return func() {}
	}
	if c.variantArm == nil {
		c.variantArm = map[*Symbol][]string{}
	}
	prev, had := c.variantArm[sym]
	c.variantArm[sym] = names
	return func() {
		if had {
			c.variantArm[sym] = prev
		} else {
			delete(c.variantArm, sym)
		}
	}
}

// ruleUnionProjection checks a field read `x.f` on a union of variants
// (R-05-NARROW-3): the field belongs to a variant, so the read needs the
// `when` narrowing of x to a variant carrying it, still in force.
func (c *checker) ruleUnionProjection(m *parse.MemberExpr, ut *TypeInfo) {
	has := false
	for _, uc := range ut.Cases {
		for _, f := range uc.Fields {
			if f.Name == m.Member.Name {
				has = true
			}
		}
	}
	id, isID := m.Object.(*parse.IdentExpr)
	if !has || !isID {
		return
	}
	if names := c.variantArm[c.cr.Refs[id]]; len(names) > 0 {
		all := true
		for _, n := range names {
			carries := false
			for _, uc := range ut.Cases {
				if uc.Name != n {
					continue
				}
				for _, f := range uc.Fields {
					if f.Name == m.Member.Name {
						carries = true
					}
				}
			}
			all = all && carries
		}
		if all {
			return
		}
	}
	c.errorf(parse.NodeSpan(m), "E_UNION_OP_INCOMPLETE",
		"field %q belongs to a variant of the union; narrow %s with `when` first (R-05-NARROW-3)",
		m.Member.Name, id.Name.Name)
}
