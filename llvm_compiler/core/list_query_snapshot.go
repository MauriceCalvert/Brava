package core

import (
	"fmt"
	"math/big"

	"bravac/check"
	"bravac/parse"
	"bravac/scan"
)

// A total List query can take a snapshot at the binding. Its callbacks read
// only the current value and cannot panic, mutate, or observe the traversal.
type listQueryStep struct {
	input, output *check.TypeInfo
	filter        bool
	expr          T
}

type listQueryPlan struct {
	source parse.Expr
	elem   *check.TypeInfo
	alias  string
	steps  []listQueryStep
}

func (t *translator) snapshotListQuery(e parse.Expr, elem *check.TypeInfo) (T, bool) {
	if _, ok := e.(*parse.CallExpr); !ok || !t.hasLibPkg("Query") {
		return nil, false
	}
	p, ok := t.listQueryPlan(e)
	if !ok || len(p.steps) == 0 || !check.SameStaticType(p.elem, elem) {
		return nil, false
	}
	var value T
	if ti := t.typeOf(p.source); t.yieldIterableElem(ti) != nil {
		list := &check.TypeInfo{Kind: check.TkSequence, Elem: ti.Params[0]}
		value, ok = t.collectYieldIterable(p.source, list)
		if !ok {
			return nil, false
		}
	} else {
		value = t.expr(p.source)
	}
	for _, step := range p.steps {
		t.fresh++
		name := fmt.Sprintf("listQuery'%d", t.fresh)
		input, output := t.ty(step.input, e), t.ty(step.output, e)
		var emit []T
		if step.filter {
			appendItem := sAssign("r", ePrim("append", eVar("r"), eVar("item")))
			emit = []T{sCond(step.expr, []T{appendItem}, nil)}
		} else {
			emit = []T{sAssign("r", ePrim("append", eVar("r"), step.expr))}
		}
		body := []T{sDecl("r", tyList(output), eVal(valList(nil)))}
		body = append(body, t.eachOf("xs", input, "item", emit)...)
		body = append(body, sRet(eVar("r")))
		t.gen = append(t.gen, fn(name, []T{param("xs", tyList(input), false)}, tyList(output), nil, nil, body))
		value = eCall(name, []T{value})
	}
	return eInject("Values", value), true
}

func (t *translator) listQueryPlan(e parse.Expr) (listQueryPlan, bool) {
	c, isCall := e.(*parse.CallExpr)
	if isCall {
		if !t.standardQueryCall(c) {
			return listQueryPlan{}, false
		}
		if source, alias, ok := t.fromBinder(c); ok {
			p, valid := t.listQueryPlan(source)
			p.alias = alias
			return p, valid
		}
		if m, ok := c.Func.(*parse.MemberExpr); ok && len(c.Args) == 1 && positionalArgs(c) {
			var filter bool
			switch m.Member.Name {
			case "where":
				filter = true
			case "select":
			default:
				return listQueryPlan{}, false
			}
			p, ok := t.listQueryPlan(m.Object)
			if !ok {
				return listQueryPlan{}, false
			}
			step, ok := t.totalListQueryStep(p.elem, p.alias, c.Args[0].Value, filter)
			if !ok || t.holdsReleasable(step.output) {
				return listQueryPlan{}, false
			}
			p.steps = append(p.steps, step)
			p.elem = step.output
			return p, true
		}
		return listQueryPlan{}, false
	}
	id, ok := e.(*parse.IdentExpr)
	ti := t.typeOf(e)
	if !ok || ti == nil || t.rename[id.Name.Name] != "" {
		return listQueryPlan{}, false
	}
	// A List value and a local known to contain Values both have no pending work.
	if elem := t.yieldIterableElem(ti); elem != nil && t.iterableSnapshots[t.cr.Refs[id]] {
		return listQueryPlan{source: e, elem: elem}, true
	}
	if ti.Kind != check.TkSequence || check.IsBounded(ti) {
		return listQueryPlan{}, false
	}
	elem := typeArg(ti, ti.Elem, 0)
	return listQueryPlan{source: e, elem: elem}, elem != nil && !t.holdsReleasable(elem)
}

func (t *translator) rememberIterableSnapshot(decl parse.Node, sym *check.Symbol, value T) {
	delete(t.iterableSnapshots, sym)
	d, ok := decl.(*parse.TypedVarDecl)
	if !ok || d.CtorField || sym.Mutable || t.cr.ReassignedLocals[decl] {
		return
	}
	term, _ := value.(map[string]T)
	injection, _ := term["inject"].(map[string]T)
	if injection["tag"] != "Values" {
		return
	}
	if t.iterableSnapshots == nil {
		t.iterableSnapshots = make(map[*check.Symbol]bool)
	}
	t.iterableSnapshots[sym] = true
}

func (t *translator) standardQueryCall(c *parse.CallExpr) bool {
	for _, sym := range []*check.Symbol{t.cr.MethodOverload[c], t.cr.Overload[c], t.cr.ForeignMethods[c], t.cr.CoreMethodOverload[c]} {
		if sym != nil && sym.Decl != nil && !check.InCorePackage(sym, "Query") {
			return false
		}
	}
	return true
}

func (t *translator) totalListQueryStep(elem *check.TypeInfo, alias string, e parse.Expr, filter bool) (listQueryStep, bool) {
	dsl, aliases := t.dsl, t.dslAlias
	t.dsl = &dslElement{name: "item", ty: elem}
	t.dslAlias = map[string]bool{alias: alias != ""}
	defer func() { t.dsl, t.dslAlias = dsl, aliases }()

	step := listQueryStep{input: elem, output: elem, filter: filter}
	if typ := t.totalQueryReadType(e); typ != nil {
		if filter && typ.Kind != check.TkBoolean {
			return step, false
		}
		if !filter {
			step.output = typ
		}
		step.expr = t.expr(e)
		return step, true
	}
	if !filter {
		return step, false
	}
	b, ok := e.(*parse.BinaryExpr)
	if !ok {
		return step, false
	}
	left, lt := t.totalListQueryOperand(b.Left)
	right, rt := t.totalListQueryOperand(b.Right)
	if !isIntLike(lt) || !check.SameStaticType(lt, rt) {
		return step, false
	}
	switch b.Op {
	case scan.EQEQ:
		step.expr = ePrim("eq", left, right)
	case scan.SLASHEQ:
		step.expr = ePrim("ne", left, right)
	case scan.LT:
		step.expr = ePrim("lt", left, right)
	case scan.LTEQ:
		step.expr = ePrim("le", left, right)
	case scan.GT:
		step.expr = ePrim("lt", right, left)
	case scan.GTEQ:
		step.expr = ePrim("le", right, left)
	}
	return step, step.expr != nil
}

// totalQueryReadType permits reads of the current element or direct group
// fields. In particular a member method or a computed property is excluded.
func (t *translator) totalQueryReadType(e parse.Expr) *check.TypeInfo {
	switch x := e.(type) {
	case *parse.IdentExpr:
		if t.dsl.ty.Kind == check.TkGroup || t.dslName(x.Name.Name) {
			return t.dslTypeOf(e)
		}
	case *parse.MemberExpr:
		if t.dsl.ty.Kind == check.TkGroup {
			return t.dslTypeOf(e)
		}
	}
	return nil
}

func (t *translator) totalListQueryOperand(e parse.Expr) (T, *check.TypeInfo) {
	if typ := t.totalQueryReadType(e); isIntLike(typ) {
		return t.expr(e), typ
	}
	typ := t.typeOf(e)
	if !isIntLike(typ) {
		return nil, nil
	}
	// The only call in a total predicate is a checked literal conversion.
	arg, ok := t.bindingConversion(e, typ)
	if !ok {
		return nil, nil
	}
	n, ok := intLit(arg)
	if !ok {
		return nil, nil
	}
	lo, hi, bounded := check.ExactBounds(typ)
	if typ.Kind == check.TkRange && typ.BoundsExact {
		lo, hi, bounded = big.NewInt(typ.Low), big.NewInt(typ.High), true
	}
	if !bounded || n.Cmp(lo) < 0 || n.Cmp(hi) > 0 {
		return nil, nil
	}
	return eVal(valInt(n)), typ
}
