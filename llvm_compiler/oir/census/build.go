package census

import (
	"fmt"

	"bravac/check"
	"bravac/parse"
)

// refusal aborts the build of a function the slice does not model.
type refusal string

type builder struct {
	cr     *check.CheckResult
	m      *Metrics
	nextID int
	locals map[*check.Symbol]*Local
	params []*Local
	scopes []*scope // innermost last
	loops  []int    // scope depth of each enclosing loop's body scope
	temps  []*Val   // Owned temporaries of the current statement, unconsumed
	cur    *Block
}

type scope struct {
	block *Block
	saved []*Val // the enclosing statement's pending temporaries
}

func (b *builder) refuse(why string) { panic(refusal(why)) }

func (b *builder) val(m Mode) *Val {
	b.nextID++
	if m != Scalar {
		b.m.Heap++
	}
	return &Val{ID: b.nextID, Mode: m}
}

func (b *builder) emit(n Node) { b.cur.Nodes = append(b.cur.Nodes, n) }

func heapTyped(ti *check.TypeInfo) bool {
	if ti == nil {
		return true
	}
	switch ti.Kind {
	case check.TkUnit, check.TkBoolean, check.TkIntegral, check.TkCountable, check.TkReal,
		check.TkChar, check.TkByte, check.TkEnum:
		return false
	case check.TkRange, check.TkDecimal:
		return check.IsWide(ti)
	}
	return true
}

func (b *builder) function(fd *parse.FunctionDecl) (fn *Func, reason string) {
	defer func() {
		if r := recover(); r != nil {
			if rs, ok := r.(refusal); ok {
				fn, reason = nil, string(rs)
				return
			}
			panic(r)
		}
	}()
	if fd.Yields {
		b.refuse("generator")
	}
	b.locals = map[*check.Symbol]*Local{}
	fn = &Func{Name: fd.Name.Name, Body: &Block{}}
	b.cur = fn.Body
	b.scopes = []*scope{{block: fn.Body}}
	for i := range fd.Params {
		p := fd.Params[i]
		loc := &Local{ID: i + 1, Name: p.Name.Name, Heap: true, Owned: false}
		fn.Params = append(fn.Params, loc)
		b.params = append(b.params, loc)
		if sym := b.paramSym(fd, p.Name.Name); sym != nil {
			b.locals[sym] = loc
			loc.Heap = heapTyped(sym.Type)
		}
	}
	for _, l := range fd.Locals {
		switch d := l.(type) {
		case *parse.TypedVarDecl:
			b.declare(d.Name.Name, d.Init, b.cr.Symbols[d])
		case *parse.MutableVarDecl:
			b.declare(d.Name.Name, d.Init, b.cr.Symbols[d])
		}
	}
	b.block(fd.Body)
	b.exitScope(fn.Body, nil) // fall-off-the-end drops
	return fn, ""
}

func (b *builder) paramSym(fd *parse.FunctionDecl, name string) *check.Symbol {
	if sc := b.cr.Scopes[fd]; sc != nil {
		if s := sc.Lookup(name); s != nil {
			return s
		}
	}
	return nil
}

// declare binds a new local from init.
func (b *builder) declare(name string, init parse.Expr, sym *check.Symbol) {
	loc := &Local{Name: name, Owned: true, Depth: len(b.scopes)}
	if sym != nil {
		b.locals[sym] = loc
		loc.Heap = heapTyped(sym.Type)
	} else {
		loc.Heap = true
	}
	sc := b.scopes[len(b.scopes)-1]
	sc.block.Locals = append(sc.block.Locals, loc)
	if init != nil {
		v := b.expr(init)
		b.bindOwned(loc, v)
	}
	b.endStmt()
}

// bindOwned makes loc own v: an Owned value moves in, a Borrowed one is
// dup'd first, a scalar just binds.
func (b *builder) bindOwned(loc *Local, v *Val) {
	switch v.Mode {
	case Owned:
		b.consumeTemp(v)
	case Borrowed:
		d := b.val(Owned)
		b.emit(&Dup{Src: v, Dst: d})
		v = d
	}
	b.emit(&Bind{Loc: loc, V: v})
}

func (b *builder) consumeTemp(v *Val) {
	for i, t := range b.temps {
		if t == v {
			b.temps = append(b.temps[:i], b.temps[i+1:]...)
			return
		}
	}
}

// endStmt drops the unconsumed Owned temporaries of the finished statement.
func (b *builder) endStmt() {
	for _, t := range b.temps {
		b.emit(&Drop{V: t})
	}
	b.temps = nil
}

func (b *builder) push() *Block {
	nb := &Block{}
	b.scopes = append(b.scopes, &scope{block: nb, saved: b.temps})
	b.temps = nil
	b.cur = nb
	return nb
}

// pop closes the innermost scope into the enclosing block, dropping its
// owned locals at the end (the fall-through path).
func (b *builder) pop(nb *Block, parent *Block) {
	b.exitScope(nb, nil)
	b.temps = b.scopes[len(b.scopes)-1].saved
	b.scopes = b.scopes[:len(b.scopes)-1]
	b.cur = parent
}

// exitScope appends Drops for the owned heap locals of blk that were not
// moved out.
func (b *builder) exitScope(blk *Block, _ []*Local) {
	for i := len(blk.Locals) - 1; i >= 0; i-- {
		l := blk.Locals[i]
		if l.Heap && l.Owned && !l.Moved {
			b.emit(&Drop{Loc: l})
		}
	}
}

// ownedLocalsFrom lists the owned heap locals of scopes at depth >= from,
// innermost first.
func (b *builder) ownedLocalsFrom(from int) []*Local {
	var out []*Local
	for d := len(b.scopes) - 1; d >= from; d-- {
		blk := b.scopes[d].block
		for i := len(blk.Locals) - 1; i >= 0; i-- {
			l := blk.Locals[i]
			if l.Heap && l.Owned && !l.Moved {
				out = append(out, l)
			}
		}
	}
	return out
}

func (b *builder) block(blk *parse.Block) {
	if blk == nil {
		return
	}
	for _, s := range blk.Stmts {
		b.stmt(s)
	}
}

func (b *builder) stmt(s parse.Stmt) {
	switch st := s.(type) {
	case *parse.TypedVarDecl:
		b.declare(st.Name.Name, st.Init, b.cr.Symbols[st])
	case *parse.MutableVarDecl:
		b.declare(st.Name.Name, st.Init, b.cr.Symbols[st])
	case *parse.NameBindStmt:
		b.nameBind(st)
	case *parse.CompoundAssignStmt:
		b.expr(st.RHS)
		b.expr(st.LHS)
		b.emit(&Op{Kind: "compound", Panics: true})
		b.endStmt()
	case *parse.DestructureStmt:
		if ti := b.cr.TypeOf[st.RHS]; heapTyped(ti) {
			b.refuse("destructure-heap")
		}
		b.expr(st.RHS)
		b.endStmt()
	case *parse.ExprStmt:
		b.expr(st.Expr)
		b.endStmt()
	case *parse.IfStmt:
		b.ifStmt(st)
	case *parse.WhileStmt:
		b.whileStmt(st)
	case *parse.LoopStmt:
		b.loopStmt(st)
	case *parse.ForStmt:
		b.forStmt(st)
	case *parse.ReturnStmt:
		b.returnStmt(st)
	case *parse.ExitWhenStmt:
		b.exitStmt(st.Cond, false)
	case *parse.NextWhenStmt:
		b.exitStmt(st.Cond, true)
	case *parse.PanicStmt:
		b.expr(st.Value)
		b.emit(&Op{Kind: "panic", Panics: true})
		b.endStmt()
	case *parse.AssertStmt:
		b.expr(st.Cond)
		b.emit(&Op{Kind: "assert", Panics: true})
		b.endStmt()
	case *parse.CaseStmt:
		b.caseStmt(st, 0)
	case *parse.TryStmt:
		b.refuse("try")
	case *parse.WithStmt:
		b.refuse("with")
	case *parse.SpawnStmt, *parse.SelectStmt, *parse.RespondStmt:
		b.refuse("channel-or-task-stmt")
	case *parse.NestedFuncStmt:
		b.refuse("nested-function")
	case *parse.YieldStmt, *parse.YieldFromStmt:
		b.refuse("generator")
	default:
		b.refuse(fmt.Sprintf("stmt-%T", s))
	}
}

func (b *builder) nameBind(st *parse.NameBindStmt) {
	switch lhs := st.LHS.(type) {
	case *parse.IdentExpr:
		loc := b.lookupLocal(lhs.Name.Name)
		if loc == nil {
			// first binding of an implicitly declared local
			b.declareFirst(lhs, st.RHS)
			return
		}
		v := b.expr(st.RHS)
		if !loc.Heap && v.Mode != Scalar {
			loc.Heap = true
		}
		if loc.Owned {
			if v.Mode == Borrowed {
				d := b.val(Owned) // take the new value before releasing the old one
				b.emit(&Dup{Src: v, Dst: d})
				v = d
			}
			if loc.Heap && !loc.Moved {
				b.emit(&Drop{Loc: loc}) // the old value
			}
			b.bindOwned(loc, v)
		} else {
			b.emit(&Op{Kind: "assign-param", Panics: false})
		}
		b.endStmt()
	case *parse.MemberExpr, *parse.IndexExpr:
		b.expr(lhs)
		v := b.expr(st.RHS)
		if v.Mode == Borrowed {
			d := b.val(Owned)
			b.emit(&Dup{Src: v, Dst: d})
			v = d
		}
		b.emit(&Op{Kind: "store", Args: []*Val{v}, Consumes: []*Val{v}, Panics: true})
		b.consumeTemp(v)
		b.endStmt()
	default:
		b.refuse("assign-target")
	}
}

func (b *builder) declareFirst(id *parse.IdentExpr, rhs parse.Expr) {
	sym := b.cr.Refs[id]
	loc := &Local{Name: id.Name.Name, Owned: true, Depth: len(b.scopes)}
	if sym != nil {
		b.locals[sym] = loc
		loc.Heap = heapTyped(sym.Type)
	} else {
		loc.Heap = true
	}
	sc := b.scopes[len(b.scopes)-1]
	sc.block.Locals = append(sc.block.Locals, loc)
	v := b.expr(rhs)
	b.bindOwned(loc, v)
	b.endStmt()
}

func (b *builder) ifStmt(st *parse.IfStmt) {
	cond := b.expr(st.Cond)
	b.endStmt()
	parent := b.cur
	node := &If{Cond: cond}
	thenB := b.push()
	b.block(st.Then)
	b.pop(thenB, parent)
	node.Then = thenB
	// elsif chain becomes nested ifs in the else block
	elseB := b.push()
	if len(st.Elsifs) > 0 {
		rest := &parse.IfStmt{Cond: st.Elsifs[0].Cond, Then: st.Elsifs[0].Body, Elsifs: st.Elsifs[1:], Else: st.Else}
		b.ifStmt(rest)
	} else if st.Else != nil {
		b.block(st.Else)
	}
	b.pop(elseB, parent)
	node.Else = elseB
	b.emit(node)
}

func (b *builder) loopBody(body *parse.Block, n *Loop) {
	parent := b.cur
	nb := b.push()
	b.loops = append(b.loops, len(b.scopes)-1)
	b.block(body)
	b.loops = b.loops[:len(b.loops)-1]
	b.pop(nb, parent)
	n.Body = nb
}

func (b *builder) loopStmt(st *parse.LoopStmt) {
	n := &Loop{Kind: "loop"}
	b.loopBody(st.Body, n)
	b.emit(n)
}

func (b *builder) whileStmt(st *parse.WhileStmt) {
	n := &Loop{Kind: "while"}
	parent := b.cur
	cb := &Block{}
	b.cur = cb
	n.Test = b.expr(st.Cond)
	b.endStmt()
	b.cur = parent
	n.Cond = cb
	b.loopBody(st.Body, n)
	b.emit(n)
}

func (b *builder) forStmt(st *parse.ForStmt) {
	ti := b.cr.TypeOf[st.Iter]
	if ti == nil {
		b.refuse("for-untyped")
	}
	switch check.AsList(ti).Kind { // a String is a List(CodePoint)
	case check.TkSequence, check.TkSet, check.TkCollection, check.TkRange, check.TkIntegral, check.TkCountable:
	default:
		b.refuse("for-over-" + fmt.Sprint(ti.Kind))
	}
	if call, ok := st.Iter.(*parse.CallExpr); ok {
		if fd := b.calleeDecl(call); fd != nil && fd.Yields {
			b.refuse("for-over-generator")
		}
	}
	n := &Loop{Kind: "for"}
	if _, isRange := st.Iter.(*parse.RangeExpr); !isRange {
		src := b.expr(st.Iter)
		if src.Mode == Owned {
			// the iterator holds the source; the temporary lives to the end of
			// the statement (after the loop): keep it in temps.
		}
		n.Src = src
	} else {
		b.expr(st.Iter)
	}
	parent := b.cur
	nb := b.push()
	// loop variables are borrowed elements; kept values are dup'd at use.
	b.loops = append(b.loops, len(b.scopes)-1)
	b.block(st.Body)
	b.loops = b.loops[:len(b.loops)-1]
	b.pop(nb, parent)
	n.Body = nb
	b.emit(n)
	b.endStmt() // drops the iterated temporary after the loop
}

func (b *builder) returnStmt(st *parse.ReturnStmt) {
	r := &Return{}
	var vals []*Val
	for _, e := range st.Values {
		v := b.expr(e)
		switch v.Mode {
		case Owned:
			b.consumeTemp(v)
		case Borrowed:
			if v.Loc != nil && v.Loc.Owned && !v.Loc.Moved {
				// move out of an owned local: no dup, no drop of that local
				r.Moved = append(r.Moved, v.Loc)
				v2 := b.val(Owned)
				v2.Loc = v.Loc
				v = v2
			} else {
				d := b.val(Owned)
				b.emit(&Dup{Src: v, Dst: d})
				v = d
			}
		}
		vals = append(vals, v)
	}
	r.Vals = vals
	b.endStmt() // drops remaining temporaries before leaving
	moved := map[*Local]bool{}
	for _, l := range r.Moved {
		moved[l] = true
	}
	for _, l := range b.ownedLocalsFrom(0) {
		if !moved[l] {
			r.Drops = append(r.Drops, l)
		}
	}
	b.emit(r)
}

func (b *builder) exitStmt(cond parse.Expr, next bool) {
	e := &Exit{Next: next}
	if cond != nil {
		e.Cond = b.expr(cond)
		b.endStmt()
	}
	if len(b.loops) > 0 {
		e.Drops = b.ownedLocalsFrom(b.loops[len(b.loops)-1])
	}
	b.emit(e)
}

// ---- expressions ---------------------------------------------------------

func (b *builder) expr(e parse.Expr) *Val {
	if e == nil {
		return b.val(Scalar)
	}
	ti := b.cr.TypeOf[e]
	heap := heapTyped(ti)
	switch x := e.(type) {
	case *parse.IntLiteral, *parse.RealLiteral, *parse.CharLiteral, *parse.BoolLit, *parse.NoneLit:
		return b.val(Scalar)
	case *parse.StringLiteral:
		if !x.IsFmt {
			return b.val(Borrowed) // immortal
		}
		var parts []*Val
		for _, p := range x.Parts {
			if p.IsExpr {
				parts = append(parts, b.expr(p.Expr))
			}
		}
		d := b.val(Owned)
		b.emit(&Op{Kind: "fmt", Dst: d, Args: parts, Panics: true})
		b.temps = append(b.temps, d)
		return d
	case *parse.IdentExpr:
		sym := b.cr.Refs[x]
		if sym == nil {
			return b.val(Scalar) // DSL / keyword
		}
		if sym.Kind == check.SymFunction {
			b.refuse("function-as-value")
		}
		if !heap {
			return b.val(Scalar)
		}
		v := b.val(Borrowed)
		v.Loc = b.lookupLocal(x.Name.Name)
		return v
	case *parse.BinaryExpr:
		l, r := b.expr(x.Left), b.expr(x.Right)
		if heap && ti != nil && ti.Kind != check.TkBad { // an untyped operator result (xor, ...) is a scalar
			d := b.val(Owned)
			b.emit(&Op{Kind: "binary", Dst: d, Args: []*Val{l, r}, Panics: true})
			b.temps = append(b.temps, d)
			return d
		}
		b.emit(&Op{Kind: "binary", Args: []*Val{l, r}, Panics: true})
		return b.val(Scalar)
	case *parse.UnaryExpr:
		b.expr(x.X)
		b.emit(&Op{Kind: "unary", Panics: true})
		return b.val(Scalar)
	case *parse.ConcatExpr:
		l, r := b.expr(x.Left), b.expr(x.Right)
		d := b.val(Owned)
		b.emit(&Op{Kind: "concat", Dst: d, Args: []*Val{l, r}, Panics: true})
		b.temps = append(b.temps, d)
		return d
	case *parse.RangeExpr:
		b.expr(x.Low)
		b.expr(x.High)
		return b.val(Scalar)
	case *parse.MemberExpr:
		o := b.expr(x.Object)
		if !heap {
			b.emit(&Op{Kind: "field", Args: []*Val{o}})
			return b.val(Scalar)
		}
		v := b.val(Borrowed)
		b.emit(&Op{Kind: "field", Dst: v, Args: []*Val{o}})
		return v
	case *parse.IndexExpr:
		a, i := b.expr(x.Array), b.expr(x.Index)
		if !heap {
			b.emit(&Op{Kind: "index", Args: []*Val{a, i}, Panics: true})
			return b.val(Scalar)
		}
		if _, slice := x.Index.(*parse.RangeExpr); slice {
			d := b.val(Owned) // slice: fresh collection
			b.emit(&Op{Kind: "slice", Dst: d, Args: []*Val{a, i}, Panics: true})
			b.temps = append(b.temps, d)
			return d
		}
		v := b.val(Borrowed)
		b.emit(&Op{Kind: "index", Dst: v, Args: []*Val{a, i}, Panics: true})
		return v
	case *parse.SafeNavExpr:
		o := b.expr(x.Object)
		b.emit(&Op{Kind: "safe-nav", Args: []*Val{o}})
		if heap {
			return b.val(Borrowed)
		}
		return b.val(Scalar)
	case *parse.ExistenceExpr:
		b.expr(x.X)
		return b.val(Scalar)
	case *parse.AttrExpr:
		o := b.expr(x.X)
		if heap {
			d := b.val(Owned)
			b.emit(&Op{Kind: "attr", Dst: d, Args: []*Val{o}})
			b.temps = append(b.temps, d)
			return d
		}
		return b.val(Scalar)
	case *parse.CallExpr:
		return b.call(x, heap)
	default:
		b.refuse(fmt.Sprintf("expr-%T", e))
	}
	return nil
}

func isQueryDSL(name string) bool {
	switch name {
	case "where", "select", "order_by", "order_by_descending", "then_by",
		"group_by", "min_by", "max_by", "any", "all", "take_while",
		"skip_while", "distinct_by", "flat_map":
		return true
	}
	return false
}

func (b *builder) calleeSym(x *parse.CallExpr) *check.Symbol {
	if s := b.cr.Overload[x]; s != nil {
		return s
	}
	if s := b.cr.MethodOverload[x]; s != nil {
		return s
	}
	switch f := x.Func.(type) {
	case *parse.IdentExpr:
		return b.cr.Refs[f]
	case *parse.MemberExpr:
		if id, ok := f.Object.(*parse.IdentExpr); ok {
			if ps := b.cr.Refs[id]; ps != nil && ps.Members != nil {
				return ps.Members.Lookup(f.Member.Name)
			}
		}
	}
	return nil
}

func (b *builder) calleeDecl(x *parse.CallExpr) *parse.FunctionDecl {
	if s := b.calleeSym(x); s != nil {
		fd, _ := s.Decl.(*parse.FunctionDecl)
		return fd
	}
	return nil
}

func (b *builder) call(x *parse.CallExpr, heap bool) *Val {
	var recv *Val
	switch f := x.Func.(type) {
	case *parse.CallExpr:
		b.refuse("curried-call")
	case *parse.MemberExpr:
		if isQueryDSL(f.Member.Name) {
			b.refuse("query-dsl")
		}
		if id, ok := f.Object.(*parse.IdentExpr); ok {
			if ps := b.cr.Refs[id]; ps == nil || ps.Kind != check.SymPackage {
				recv = b.expr(f.Object)
			}
		} else {
			recv = b.expr(f.Object)
		}
	case *parse.IdentExpr:
		if isQueryDSL(f.Name.Name) {
			b.refuse("query-dsl")
		}
		if s := b.cr.Refs[f]; s != nil {
			switch s.Kind {
			case check.SymVariable, check.SymParameter, check.SymConstant, check.SymField:
				b.refuse("indirect-call")
			}
		}
	}
	sym := b.calleeSym(x)
	ctor := x.CtorClass != ""
	if sym != nil && (sym.Kind == check.SymType || sym.Kind == check.SymContract) {
		ctor = true
	}
	var args []*Val
	var consumes []*Val
	if recv != nil {
		args = append(args, recv)
	}
	for _, a := range x.Args {
		v := b.expr(a.Value)
		if ctor && v.Mode == Borrowed {
			d := b.val(Owned) // a constructor consumes its arguments
			b.emit(&Dup{Src: v, Dst: d})
			v = d
		}
		if ctor && v.Mode == Owned {
			consumes = append(consumes, v)
			b.consumeTemp(v)
		}
		args = append(args, v)
	}
	if sym == nil {
		if ti := b.cr.TypeOf[x]; ti == nil || ti.Kind == check.TkBad {
			b.refuse("callee-unresolved")
		}
	}
	if heap {
		d := b.val(Owned) // results are owned (D-RC-7)
		b.emit(&Op{Kind: "call", Dst: d, Args: args, Consumes: consumes, Panics: true})
		b.temps = append(b.temps, d)
		return d
	}
	b.emit(&Op{Kind: "call", Args: args, Consumes: consumes, Panics: true})
	return b.val(Scalar)
}

// caseStmt lowers `case` to a chain of If nodes, one per `when` arm; a union
// arm binds a payload that borrows from the subject.
func (b *builder) caseStmt(st *parse.CaseStmt, i int) {
	if i == 0 {
		b.expr(st.Subject)
		b.endStmt()
	}
	if i >= len(st.Whens) {
		return
	}
	w := st.Whens[i]
	for _, v := range w.Pattern.Values {
		b.expr(v)
	}
	b.endStmt()
	cond := b.val(Scalar)
	parent := b.cur
	node := &If{Cond: cond}
	thenB := b.push()
	b.block(w.Body)
	b.pop(thenB, parent)
	node.Then = thenB
	elseB := b.push()
	b.caseStmt(st, i+1)
	b.pop(elseB, parent)
	node.Else = elseB
	b.emit(node)
}

// lookupLocal resolves a name through the scope stack, innermost first, then
// the parameters. (Resolving by name avoids depending on the checker's symbol
// identity for locals declared in nested blocks.)
func (b *builder) lookupLocal(name string) *Local {
	for d := len(b.scopes) - 1; d >= 0; d-- {
		ls := b.scopes[d].block.Locals
		for i := len(ls) - 1; i >= 0; i-- {
			if ls[i].Name == name {
				return ls[i]
			}
		}
	}
	for _, p := range b.params {
		if p.Name == name {
			return p
		}
	}
	return nil
}
