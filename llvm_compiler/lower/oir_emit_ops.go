package lower

import (
	"bravac/lower/facts"
	"fmt"
	"math"
	"math/big"
	"os"
	"strconv"
	"strings"
	"unicode/utf8"

	"bravac/check"
	"bravac/lower/ir"
	"bravac/oir"
	"bravac/parse"
	"bravac/scan"
)

// The OIR emitter's operations (oir_emit.go): one method per class of
// instruction, each reading its operands from their variables and writing
// its results to theirs.

func (e *oirEmitter) op(b *oir.Block, ii int, in *oir.Instr) {
	e.op1(b, ii, in)
	// a literal, or literal arithmetic, bound to a digits 1..6 slot: its
	// binary64 value rounded to binary32 where it is produced (SingleLits,
	// lowerExprV; the rounding is idempotent on a binary32 value)
	if x, ok := in.Src.(parse.Expr); ok && len(in.T) == 1 && e.l.cr.SingleLits[x] && e.ll[in.T[0]] == "double" {
		v := e.load(in.T[0])
		e.store(in.T[0], value{reg: e.l.roundSingle(v.reg), ty: "double"})
	}
}

func (e *oirEmitter) op1(b *oir.Block, ii int, in *oir.Instr) {
	switch in.Class {
	case oir.CCheck:
		e.check(in)
	case oir.CRecv:
		if in.What == "select-wait" {
			e.selectWait(in)
			return
		}
		if in.What == "receive" && e.selectReceive(in) {
			return
		}
		if in.What == "payload-exists" {
			// `e?`: the panic's state holds a payload (the lowering's
			// test of the value it binds), read from the handler's saved
			// state (p6TryEnter / p6WithEnter: a panic the handler itself
			// raised and recovered since has replaced the live one)
			r := e.p6SavedPayload(in)
			c := e.reg()
			e.emit("%s = icmp ne ptr %s, null", c, r)
			e.store(in.T[0], value{reg: c, ty: "i1"})
			return
		}
		if (in.What == "payload" || in.What == "payload-arm") && e.l.p6() && e.ti[in.T[0]] != nil {
			// the payload the raise left in the panic's state: the
			// binder takes a reference of its own (the state keeps its
			// one, R-15-SINK-20: the record is the task's); an arm's
			// read takes it from the handler's saved state
			r := ""
			if in.What == "payload-arm" {
				r = e.p6SavedPayload(in)
			} else {
				r = e.reg()
				e.l.emitRTCallAssign(r, "ptr @brava_rt_panic_get_value()")
			}
			t := in.T[0]
			x := value{reg: r, ty: "ptr"}
			if e.ll[t] != "ptr" {
				x = e.l.payloadFromBits(r, e.ll[t])
				if x.ty != e.ll[t] {
					e.refuse("p6-payload-%s", e.ll[t])
				}
			} else {
				e.dup(x, e.ti[t])
			}
			e.store(t, x)
			return
		}
		if in.What == "info" && e.l.p6() && e.ti[in.T[0]] != nil {
			st, ok := in.Src.(*parse.TryStmt)
			if !ok {
				e.refuse("p6-info-src")
			}
			e.store(in.T[0], value{reg: e.l.handlerInfo(st), ty: "ptr"})
			return
		}
		if !e.panicRec[in.T[0]] {
			e.refuse("recv-%s", in.What)
		}
		if ps := e.panicStmt[in.T[0]]; ps != nil && e.l.p6() {
			// propagation by return: the panic statement raises at its
			// record; the record then goes to its handler or the exit
			e.raiseStmt(ps)
		}
	case oir.CPrim:
		e.prim(in)
	case oir.CCall:
		if in.What == "release" && len(in.T) == 0 && len(in.Args) == 1 {
			if _, ok := in.Src.(*parse.WithStmt); ok && e.l.p6() {
				e.p6ReleaseVar(in.Args[0].V)
				return
			}
		}
		if in.What == "drop-release" && len(in.T) == 0 && len(in.Args) == 1 {
			// the release a Releasable's drop on a normal path became
			// (Insert's releases, #1069)
			switch {
			case e.borrowed[in.Args[0].V]:
				// a view (a Releasable read as a field): its drop
				// releases nothing
			default:
				// (under longjmp a panic of the release leaves by longjmp,
				// as every raise of the frame)
				e.p6ReleaseVar(in.Args[0].V)
			}
			return
		}
		if e.releasingMapOp(in) {
			return
		}
		e.call(b, ii, in)
		if call, ok := in.Src.(*parse.CallExpr); ok && len(in.T) == 1 && e.ll[in.T[0]] == "double" {
			if at := e.l.cr.ApproxResults[call]; at != nil {
				// a Math call typed by its argument's digits type keeps
				// that type's range (R-17-MATH-1, lowerExprV's check)
				e.l.emitApproxResultChecks(e.load(in.T[0]).reg, at)
			}
		}
	case oir.CCallInd:
		e.callInd(in)
	case oir.CNew:
		if in.What == "inject" {
			e.inject(in)
			return
		}
		if in.What == "yield-accumulator" {
			e.yieldAccumulator(in)
			return
		}
		if in.What == "gen-stream" {
			e.genStream(in)
			return
		}
		if in.What == "reuse" {
			e.rebuild(in) // rule T (take.go)
			return
		}
		e.construct(in)
	case oir.CUpdate:
		if in.What == "yield" || in.What == "yield-from" {
			e.yield(in)
			return
		}
		if in.What == "store-element" {
			e.storeElement(b, ii, in)
			return
		}
		if in.What == "make-unique" {
			e.makeUnique(b, ii, in)
			return
		}
		if strings.HasPrefix(in.What, "store-field:") && rawRecord(e.ti[in.Args[0].V]) != nil {
			e.storeRecordField(in)
			return
		}
		e.copyWithChanges(b, ii, in)
	case oir.CGet:
		e.get(in)
	case oir.CIter:
		e.iterOp(in)
	default:
		e.refuse("class-%s", in.Class)
	}
}

// ---- checks ----------------------------------------------------------------

func (e *oirEmitter) check(in *oir.Instr) {
	switch in.What {
	case "case-unmatched":
		e.branchPanic(facts.CheckAssert, "false", "AssertError: no matching union variant")
	case "option-present":
		// a narrowed read the debug build cannot take apart on its own
		// load (a Releasable or generic payload): its presence, tested
		// where the read is evaluated
		if x := e.load(in.Args[0].V); x.ty == "ptr" || isInlineOpt(x.ty) {
			e.checkPointerPresence(x)
		}
	case "bounded":
		// a counterpart operation's result against the bounded type's
		// capacity (R-17-BOUNDED-3, lowerExprV's emitBoundedCheck)
		x, ok := in.Src.(parse.Expr)
		bt := e.l.cr.BoundedChecks[x]
		if !ok || bt == nil || len(in.Args) != 1 || e.ll[in.Args[0].V] != "ptr" {
			e.refuse("bounded-check")
		}
		e.l.emitBoundedCheck(e.load(in.Args[0].V), bt)
	case "promote":
		// the old path's PromoteChecks (lowerExprV): the value against
		// the type it is bound to before it is wrapped
		x, ok := in.Src.(parse.Expr)
		t := e.l.cr.PromoteChecks[x]
		if !ok || t == nil || len(in.Args) != 1 {
			e.refuse("promote-check")
		}
		if v := e.load(in.Args[0].V); isIntType(v.ty) {
			e.l.emitNarrowCheckFrom(t, v, x)
		}
	case "range":
		// a binding's range check: emitted by the copy that follows
		// (narrow), on this instruction's panic edge (p6RangeSite)
	case "try-enter":
		e.p6TryEnter(in)
	case "with-enter":
		e.p6WithEnter(in)
	case "invariant":
		if e.l.contractChecks {
			condition := e.load(in.Args[0].V)
			e.branchPanic(facts.CheckInvariant, asI1(e.l.b, condition), "AssertError: loop invariant violated in "+e.fd.Name.Name)
		}
	case "assert":
		c := e.load(in.Args[0].V)
		e.branchPanic(facts.CheckAssert, asI1(e.l.b, c), "AssertError")
	case "yield-first", "yield-last":
		found := e.load(in.Args[0].V)
		e.branchPanic(facts.CheckRequire, asI1(e.l.b, found), "AssertError: require precondition violated in "+strings.TrimPrefix(in.What, "yield-"))
	case "require":
		x, ok := in.Src.(parse.Expr)
		if !ok {
			e.refuse("require-src")
		}
		var temps []clauseTemp
		e.clauseTemps = &temps
		c, _ := e.clause(x)
		e.clauseTemps = nil
		e.dropClauseTemps(temps)
		e.branchPanic(facts.CheckRequire, asI1(e.l.b, c), "AssertError: require precondition violated in "+e.fd.Name.Name)
	case "ensure":
		// checked at each normal return, `f'result` the value returned;
		// a clause naming `p'old` reads the entry snapshot (CheckOld)
		x, ok := in.Src.(parse.Expr)
		if !ok {
			e.refuse("ensure-src")
		}
		if !e.l.contractChecks {
			usesOld := false
			parse.Walk(x, func(n parse.Node) {
				if a, ok := n.(*parse.AttrExpr); ok && a.Attr.Name == "old" {
					usesOld = true
				}
			})
			if usesOld {
				return
			}
		}
		switch {
		case len(in.Rets) > 0:
			// the instruction's own results: the values returned before
			// they are reboxed to the result slot's representation. The
			// check sits before that rebox, so the terminator's values
			// (a rebox of a group parameter is a copy made after the
			// check) are not yet written (#1339); a return inside a
			// `with` or `try` body has them here too (#1297)
			e.results = in.Rets
		case e.curBlock != nil && e.curBlock.Term.Tag == oir.TRet:
			e.results = e.curBlock.Term.Xs
		default:
			e.refuse("ensure-not-at-return")
		}
		var temps []clauseTemp
		e.clauseTemps = &temps
		c, _ := e.clause(x)
		e.clauseTemps = nil
		e.dropClauseTemps(temps)
		e.results = nil
		e.branchPanic(facts.CheckEnsure, asI1(e.l.b, c), "AssertError: ensure postcondition violated in "+e.fd.Name.Name)
	default:
		if name, ok := strings.CutPrefix(in.What, "yield-require:"); ok {
			c := e.load(in.Args[0].V)
			e.branchPanic(facts.CheckRequire, asI1(e.l.b, c), "AssertError: require precondition violated in "+name)
			return
		}
		e.refuse("check-%s", in.What)
	}
}

// clauseTemp is an object a contract clause made and owns (a computed
// package constant's value): dropped once the clause is evaluated.
type clauseTemp struct {
	v  value
	ti *check.TypeInfo
}

func (e *oirEmitter) dropClauseTemps(ts []clauseTemp) {
	for _, t := range ts {
		e.drop(t.v, t.ti)
	}
}

// branchPanic is a check of kind: it continues when cond holds, else
// panics msg.
func (e *oirEmitter) branchPanic(kind facts.CheckKind, cond, msg string) {
	okL := e.l.b.FreshLabel("o.ok")
	failL := e.l.b.FreshLabel("o.fail")
	e.l.checkBranch(kind, cond, true, okL, failL, panicWith(msg))
	e.l.b.StartBlock(okL)
}

// clause evaluates a contract clause (pure, R-11-REQUIRE-2): the OIR's
// one check instruction reads the variables it names; its own
// temporaries are scalars, computed here from the clause's operators.
func (e *oirEmitter) clause(x parse.Expr) (value, *check.TypeInfo) {
	if n, ok := check.ErasedQuantity(x); ok {
		return e.clause(n) // `n * U` is n (R-02-UNIT-11)
	}
	if cv := check.ExactConversionOf(e.l.cr, x); cv != nil && cv.Kind == check.ExactBind {
		v, _ := e.clause(cv.X)
		return e.l.exactBindV(v, cv), cv.Target // `x to U` (R-02-UNIT-10)
	}
	v, ti := e.clauseValue(x)
	if ti == nil || ti.Kind != check.TkRef || ti.RawAddress {
		return v, ti
	}
	narrowed := false
	switch x := x.(type) {
	case *parse.IdentExpr:
		narrowed = e.l.cr.NarrowedReads[x] != nil
	case *parse.MemberExpr:
		narrowed = e.l.cr.NarrowedMembers[x] != nil
	}
	if !narrowed {
		return v, ti
	}
	if v.ty != "ptr" && !isInlineOpt(v.ty) {
		e.refuse("clause-option-representation")
	}
	if e.l.debugMode {
		defer e.clauseCallCleanup()()
		e.branchPanic(facts.CheckAssert, e.optionPresent(v).reg, "AssertError: read of an absent Option")
	}
	return e.unwrapOpt(v), ti.Elem
}

func (e *oirEmitter) clauseValue(x parse.Expr) (value, *check.TypeInfo) {
	if e.l.isStaticBeyondI64(x) {
		// a static value past the word (`-(2 ** 99)`): its exact immediate
		if k, ok := e.l.staticI128(x); ok {
			return value{reg: k, ty: "i128"}, wideTI
		}
		e.refuse("clause-static")
	}
	switch c := x.(type) {
	case *parse.IdentExpr:
		if e.qElem != nil && e.qElem.kv {
			if v, ti, ok := e.qElem.kvRead(c.Name.Name, e.l.cr.Refs[c] == nil); ok {
				return v, ti
			}
		}
		if e.qElem != nil && c.Name.Name == e.qElem.name {
			return e.qElem.v, e.qElem.ti // a query step's element (`it`)
		}
		if e.qElem != nil && e.l.cr.Refs[c] == nil {
			// a field of the step's element named bare (`where(score >
			// 50)`, R-09-QUERY-2): read from the element
			if v, ti, ok := e.clauseField(e.qElem.v, e.qElem.ti, c.Name.Name); ok {
				return v, ti
			}
		}
		if e.qElem != nil && c.Name.Name != "it" {
			// the binder of a scan this one is nested in
			// (`xs.from(x).all(ys.from(y).any(y >= x))`)
			for i := len(e.qOuter) - 1; i >= 0; i-- {
				o := e.qOuter[i]
				if o.kv {
					if v, ti, ok := o.kvRead(c.Name.Name, false); ok {
						return v, ti
					}
				} else if o.name == c.Name.Name {
					return o.v, o.ti
				}
			}
		}
		for _, a := range e.qArgs {
			// a local the query step's element-bound argument reads (the
			// builder's clauseReads)
			if a.M == oir.Val && e.f.Vars[a.V].Name == c.Name.Name && e.slot[a.V] != "" {
				return e.plain(a.V)
			}
		}
		for _, p := range e.f.Params {
			if e.f.Vars[p.V].Name == c.Name.Name && e.slot[p.V] != "" {
				// A loan slot points directly to the caller's place.
				// It holds the current value after a replacement too.
				if !p.Loan && e.results != nil && e.reassigned(c.Name.Name) {
					e.refuse("clause-reassigned-param") // its current value is a local's
				}
				return e.load(p.V), e.ti[p.V]
			}
		}
		// a package constant: its static value (the compile-time
		// evaluator's, R-12-CONST-11); static data is immortal, so a clause
		// owns nothing of it
		if sym := e.l.cr.Refs[c]; sym != nil && sym.Kind == check.SymConstant {
			if cd, ok := sym.Decl.(*parse.ConstDecl); ok && cd.Init != nil {
				if sv := check.StaticConstOf(e.l.cr, cd); sv != nil && sv.Big == nil {
					ti := e.exprTI(c)
					if ti == nil {
						ti = sym.Type
					}
					if ti == nil || plainIntegral(ti) {
						ti = integralTI
					}
					switch {
					case staticHeapKind(sv.Type):
						if v := e.l.staticListRead(sv); v.ty == e.llOf(ti) {
							return v, ti
						}
					case staticAggregate(sv):
						return e.l.staticAggregateValue(sv), sv.Type
					case !sv.IsRange && !sv.IsReal && !sv.IsWide && sv.Type.Kind != check.TkRef:
						if ll := e.llOf(ti); ll == "i64" || ll == "i1" {
							return value{reg: fmt.Sprint(sv.Word), ty: ll}, ti
						}
					}
				}
			}
		}
		if sym := e.l.cr.Refs[c]; sym != nil && sym.Kind == check.SymConstant && sym.Type != nil && sym.Type.Kind == check.TkEnum {
			// an enumeration member (`it > Monday`): its ordinal, a
			// static word (lowerIdent's)
			if td, ok := sym.Decl.(*parse.TypeDecl); ok {
				if et, ok := td.Body.(*parse.EnumType); ok {
					for i, v := range et.Variants {
						if v.Name == sym.Name {
							return value{reg: strconv.Itoa(i), ty: ir.LLVMType(sym.Type)}, sym.Type
						}
					}
				}
			}
		}
		e.refuse("clause-ident")
	case *parse.IntLiteral:
		if !intLiteralFitsWord(c.Text) {
			e.refuse("int-literal-range")
		}
		return value{reg: normaliseIntLiteral(c.Text), ty: "i64"}, integralTI
	case *parse.RealLiteral:
		ti := e.exprTI(c)
		if ti == nil {
			ti = realTI // a contextless literal in a clause: binary64
		}
		if e.llOf(ti) != "double" {
			e.refuse("clause-real-typed")
		}
		return realImmediate(c.Text, e.l.cr.IsSingleRealLiteral(c)), ti
	case *parse.AttrExpr:
		if c.Attr.Name == "old" {
			if id, ok := c.X.(*parse.IdentExpr); ok {
				if v, ok := e.f.OldValues[id.Name.Name]; ok {
					return e.load(v), e.ti[v]
				}
			}
			e.refuse("clause-old-snapshot")
		}
		if c.Attr.Name == "result" && len(e.results) == 1 && e.slot[e.results[0]] != "" {
			v := e.results[0]
			x := e.fit(e.load(v), e.ti[v], e.retTI, ir.LLVMType(e.retTI))
			return x, e.retTI
		}
		if check.RangeValueElem(e.l.cr, c.X) != nil {
			switch c.Attr.Name {
			case "first", "last", "count":
				v, ti := e.clause(c.X)
				if e.isRangeVal(ti) && ir.IsRangeRep(v.ty) {
					p := e.rangePartsV(v, ti)
					defer e.clauseCallCleanup()()
					if c.Attr.Name == "count" {
						return e.l.rangeCount(p), integralTI
					}
					e.checkRangeEndpoint(p)
					end := p.lo
					if c.Attr.Name == "last" {
						end = p.hi
					}
					return e.l.rangeElemValue(p, end), ti.Elem
				}
			}
		}
		if e.typeReceiver(c) {
			// a type's attribute (`N'last`): its static value
			// (lowerAttrExpr's fold, staticAttr)
			n := len(e.l.b.Block.Lines)
			v := e.l.lowerAttrExpr(c)
			if len(e.l.b.Block.Lines) == n && v.reg != "" && !strings.HasPrefix(v.reg, "%") && (v.ty == "i64" || v.ty == "double") {
				ti := e.exprTI(c)
				if ti == nil || plainIntegral(ti) || e.llOf(ti) != v.ty {
					ti = integralTI
					if v.ty == "double" {
						ti = realTI
					}
				}
				return v, ti
			}
		}
	case *parse.ExistenceExpr:
		v, ti := e.clause(c.X)
		if ti == nil || ti.Kind != check.TkRef || (v.ty != "ptr" && !isInlineOpt(v.ty)) {
			e.refuse("clause-exists-representation")
		}
		return e.optionPresent(v), boolTI
	case *parse.BoolLit:
		if c.Val {
			return vTrue, boolTI
		}
		return vFalse, boolTI
	case *parse.RangeExpr:
		rt := e.rangeValTI(c)
		if e.isRangeVal(rt) {
			lo, _ := e.clause(c.Low)
			hi, _ := e.clause(c.High)
			return e.rangeOf(lo, hi, rt.Elem), rt
		}
	case *parse.IndexExpr:
		if c.Via != "at" {
			if v, ti, ok := e.clauseCollectionView(c); ok {
				return v, ti
			}
		}
		// A clause borrows from the List it has already evaluated. The
		// store's slot tag selects the width and its length guards the load.
		if c.Via != "" {
			break
		}
		xs, xt := e.clause(c.Array)
		iv, it := e.clause(c.Index)
		if xt == nil || xs.ty != "ptr" || it == nil {
			break
		}
		xt = check.AsList(xt)
		if xt.Kind == check.TkCollection {
			kt, vt := collKeyType(xt), collValueType(xt)
			if kt == nil || vt == nil || !packPartLL(e.llOf(vt)) ||
				!(isIntType(iv.ty) || iv.ty == "ptr" && e.llOf(kt) == "ptr") {
				break
			}
			defer e.clauseCallCleanup()()
			e.checkDebugScalarValue(iv, it, kt)
			key := e.fit(iv, it, kt, e.llOf(kt))
			return e.l.mapSubscriptV(xt, xs.reg, key, c.Index, vt), vt
		}
		if xt.Kind != check.TkSequence || !isIntType(iv.ty) {
			break
		}
		et := setElemType(xt)
		ell := e.llOf(et)
		if et == nil || !packPartLL(ell) {
			break
		}
		defer e.clauseCallCleanup()()
		if iv.ty == "i128" {
			iv = e.wordPosition(iv)
		} else if iv.ty != "i64" {
			iv = value{reg: e.l.widenIntTypedI64(iv, it), ty: "i64"}
		}
		idx := e.reg()
		e.emit("%s = sub i64 %s, 1", idx, iv.reg)
		raw := e.l.emitSeqSlotCheckedK(xs.reg, idx, listSlotTag(xt), false).load()
		if plainIntegral(et) {
			et = integralTI
		}
		return slotDecode(e.l.b, raw, ell), et
	case *parse.StringLiteral:
		// a String literal (a static constant, owning nothing): compared
		// by content where an operator reads it (binaryV); a one-glyph
		// literal of a code point or a glyph enumeration is not carried
		if c.IsFmt {
			e.refuse("clause-fstring")
		}
		if ti := e.exprTI(c); ti != nil && !check.IsCodePointList(ti) {
			e.refuse("clause-glyph-literal")
		}
		return e.l.lowerString(c), stringTI
	case *parse.UnaryExpr:
		v, ti := e.clause(c.X)
		return e.unaryV(c, v, ti), e.unaryTI(c, ti)
	case *parse.ConcatExpr:
		// `t & "!"`: a String concatenation in a clause: a new String, the
		// clause's temporary (clauseTemps), dropped once it is evaluated
		a, at := e.clause(c.Left)
		b, bt := e.clause(c.Right)
		if at == nil || bt == nil || (!check.IsCodePointList(check.AsList(at)) && at.Kind != check.TkChar) || (!check.IsCodePointList(check.AsList(bt)) && bt.Kind != check.TkChar) {
			e.refuse("clause-concat")
		}
		if e.clauseTemps == nil {
			e.refuse("clause-concat-owner") // (a contract clause owns nothing)
		}
		r := e.concatV(a, b, at, bt)
		*e.clauseTemps = append(*e.clauseTemps, clauseTemp{r, stringTI})
		return r, stringTI
	case *parse.BinaryExpr:
		if c.Op == scan.KW_AND || c.Op == scan.KW_OR {
			l := e.l
			a, _ := e.clause(c.Left)
			ac := asI1(l.b, a)
			from := l.b.Block.Label
			rhsL, endL := l.b.FreshLabel("o.sc"), l.b.FreshLabel("o.sce")
			if c.Op == scan.KW_AND {
				e.emit("br i1 %s, label %%%s, label %%%s", ac, rhsL, endL)
			} else {
				e.emit("br i1 %s, label %%%s, label %%%s", ac, endL, rhsL)
			}
			l.b.StartBlock(rhsL)
			n := 0
			if e.clauseTemps != nil {
				n = len(*e.clauseTemps)
			}
			bv, _ := e.clause(c.Right)
			bc := asI1(l.b, bv)
			if e.clauseTemps != nil && len(*e.clauseTemps) > n {
				// the right side's temporaries die on its own path (it
				// does not dominate the join)
				e.dropClauseTemps((*e.clauseTemps)[n:])
				*e.clauseTemps = (*e.clauseTemps)[:n]
			}
			rhsEnd := l.b.Block.Label
			e.emit("br label %%%s", endL)
			l.b.StartBlock(endL)
			r := e.reg()
			e.emit("%s = phi i1 [%s, %%%s], [%s, %%%s]", r, ac, from, bc, rhsEnd)
			return value{reg: r, ty: "i1"}, boolTI
		}
		if e.clauseWide(c) {
			// integer arithmetic past the word or of words (`f'result(2) *
			// 2 ** 64 + f'result(1) == a + b`): both sides exact at 128
			// bits, as lowerWide evaluates them
			if isIntCompare(c.Op) {
				la, lb := e.clauseI128(c.Left), e.clauseI128(c.Right)
				r := e.reg()
				e.emit("%s = icmp %s i128 %s, %s", r, intComparePred(c.Op), la, lb)
				return value{reg: r, ty: "i1"}, boolTI
			}
			return value{reg: e.clauseI128(c), ty: "i128"}, wideTI
		}
		a, at := e.clause(c.Left)
		bv, bt := e.clause(c.Right)
		// a contextless real literal takes the other operand's binary64
		// type; beside anything else (a binary32 or delta value, another
		// contextless literal) its reading is not stated: refused
		binary64 := func(t *check.TypeInfo) bool {
			return t != nil && t != realTI && t.Kind == check.TkReal && !check.IsSingle(t) && e.llOf(t) == "double"
		}
		if (at == realTI && !binary64(bt)) || (bt == realTI && !binary64(at)) {
			e.refuse("clause-real-context")
		}
		if at == realTI {
			at = bt
		}
		if bt == realTI {
			bt = at
		}
		if isIntCompare(c.Op) && (check.IsWord(at) || check.IsWord(bt)) && isIntType(a.ty) && isIntType(bv.ty) &&
			(a.ty != "i128" || !check.IsWideUnsigned(at)) && (bv.ty != "i128" || !check.IsWideUnsigned(bt)) {
			// a comparison of an unsigned 64-bit word read in the clause
			// (an element binder's `e > half` over a List(Word64), which
			// the AST's word reading does not see): each side exact at
			// 128 bits, a word zero-extended, then compared signed
			wide := func(v value, t *check.TypeInfo) string {
				if v.ty == "i128" {
					return v.reg // (a word literal past the signed word, exact: Word64(0xF000_…))
				}
				r := e.reg()
				op := "sext"
				if check.IsWord(t) {
					op = "zext"
				}
				e.emit("%s = %s %s %s to i128", r, op, v.ty, v.reg)
				return r
			}
			la, lb := wide(a, at), wide(bv, bt)
			r := e.reg()
			e.emit("%s = icmp %s i128 %s, %s", r, intComparePred(c.Op), la, lb)
			return value{reg: r, ty: "i1"}, boolTI
		}
		rt := e.binaryTI(c)
		if rt == integralTI && e.l.cr.ExprTypes[c] == nil && e.l.cr.TypeOf[c] == nil && binary64(at) && binary64(bt) {
			// real arithmetic in a clause the checker left untyped
			// (`exponent * ln(base)`): its operands' binary64 type
			rt = at
		}
		if rt == integralTI && e.l.cr.ExprTypes[c] == nil && e.l.cr.TypeOf[c] == nil && (c.Op == scan.PLUS || c.Op == scan.MINUS) &&
			at != nil && at.Kind == check.TkDecimal && at == bt {
			// a sum of two values of one delta type in a clause the
			// checker left untyped (`old.balance + amount`): that type
			rt = at
		}
		return e.binaryV(c, a, bv, at, bt), rt
	case *parse.CallExpr:
		// `f'result(n)`: the n-th result at a return of several values
		if ax, ok := c.Func.(*parse.AttrExpr); ok && ax.Attr.Name == "result" && len(c.Args) == 1 && e.results != nil {
			if lit, ok := c.Args[0].Value.(*parse.IntLiteral); ok {
				sym := e.l.cr.Symbols[e.fd]
				if n, err := strconv.Atoi(normaliseIntLiteral(lit.Text)); err == nil && n >= 1 && n <= len(e.results) &&
					sym != nil && sym.Type != nil && len(sym.Type.Returns) == len(e.results) {
					v, rt := e.results[n-1], sym.Type.Returns[n-1]
					if e.slot[v] == "" {
						e.refuse("clause-result-slot")
					}
					return e.fit(e.load(v), e.ti[v], rt, ir.LLVMType(rt)), rt
				}
			}
		}
		if id, ok := c.Func.(*parse.IdentExpr); ok && id.Name.Name == "count" && len(c.Args) == 1 && e.collBuiltin(c) {
			if n, ok := e.clauseAtCount(c.Args[0].Value); ok {
				return n, integralTI
			}
			v, ti := e.clause(c.Args[0].Value)
			return e.countV(v, ti), integralTI
		}
		if m, ok := c.Func.(*parse.MemberExpr); ok && m.Member.Name == "contains" && len(c.Args) == 1 &&
			c.Args[0].Name.Name == "" && !c.Args[0].Mutable && !c.Args[0].From && e.l.cr.ForeignMethods[c] == nil {
			qualified := true
			for _, sym := range []*check.Symbol{e.l.calleeSymOf(c), e.l.cr.MethodOverload[c], e.l.cr.CoreMethodOverload[c], e.l.cr.Overload[c]} {
				qualified = qualified && (sym == nil || sym.Decl == nil || check.InCorePackage(sym, "Collections", "Query"))
			}
			if at, ok := m.Object.(*parse.IndexExpr); qualified && ok && at.Via == "at" {
				if v, ok := e.clauseAtContains(at, c.Args[0].Value); ok {
					return v, boolTI
				}
			}
		}
		if m, ok := c.Func.(*parse.MemberExpr); ok && len(c.Args) == 0 &&
			e.l.cr.MethodOverload[c] == nil && e.l.cr.CoreMethodOverload[c] == nil &&
			e.l.cr.Overload[c] == nil && e.l.cr.ForeignMethods[c] == nil {
			switch m.Member.Name {
			case "count":
				if n, ok := e.clauseAtCount(m.Object); ok {
					return n, integralTI
				}
			case "first":
				if at, ok := m.Object.(*parse.IndexExpr); ok && at.Via == "at" {
					if v, ti, ok := e.clauseAtFirst(at); ok {
						return v, ti
					}
				}
			case "last":
				if at, ok := m.Object.(*parse.IndexExpr); ok && at.Via == "at" {
					if v, ok := e.clauseAtRangeMeasure(at, true); ok {
						return v, clauseAtElementType(check.AsList(e.exprTI(at.Array)))
					}
					if v, ok := e.clauseAtCollectionMeasure(at, true); ok {
						return v, clauseAtElementType(check.AsList(e.exprTI(at.Array)))
					}
				}
			}
		}
		if id, ok := c.Func.(*parse.IdentExpr); ok && id.Name.Name == "count" && len(c.Args) == 1 && c.Args[0].Name.Name == "" {
			// `count(s)` of a collection in a generic body's clause
			// (`require count(s) >= 1` of a List(T) parameter, the
			// instance's List): Core's measure, its seq's length (a
			// result `List(List(T))` of the library's own declarations is
			// the class view of the built-in List: libView)
			if sym := e.l.calleeSymOf(c); sym == nil || sym.Decl == nil || isCoreFunc(sym) {
				// (the List of a generic body is the library's group, so
				// its collection view is read: libView)
				if v, ti := e.clause(c.Args[0].Value); v.ty == "ptr" {
					if lv := libView(ti); lv != nil && isCollKind(lv.Kind) {
						return e.countV(v, lv), integralTI
					}
				}
			}
		}
		if id, ok := c.Func.(*parse.IdentExpr); ok && id.Name.Name == "length" && len(c.Args) == 1 {
			// `length(xs)` of a List (the universe's measure, §17.1): its
			// count, as on the old path
			if sym := e.l.calleeSymOf(c); sym == nil || sym.Decl == nil {
				if at := e.exprTI(c.Args[0].Value); at != nil && at.Kind == check.TkSequence {
					v, ti := e.clause(c.Args[0].Value)
					if ti != nil && ti.Kind == check.TkSequence {
						return e.countV(v, ti), integralTI
					}
				}
			}
		}
		if id, ok := c.Func.(*parse.IdentExpr); ok && id.Name.Name == "say" && len(c.Args) == 1 && c.Args[0].Name.Name == "" {
			// the debugging builtin `say(x)` in a clause (lowerSayCall):
			// x's value, its image written to stderr; a user function
			// named say is not this
			if sym := e.l.cr.Refs[id]; sym != nil && sym.Decl == nil {
				v, ti := e.clause(c.Args[0].Value)
				s := e.l.formatValue(c.Args[0].Value, ti, v)
				e.l.emitRTCall("void @brava_rt_print_error_line(ptr %s)", s.reg)
				e.l.dropString(s.reg) // (the image is the call's own)
				return v, ti
			}
		}
		if op, ok := mathIntegerOp(c, e.l); ok {
			// Math.quotient / Math.remainder of words in a clause
			// (`require Math.remainder(width, 8) == 0`): the divisor
			// checked, the result Euclidean, as the call's instruction
			// (wordQuotientV; #1270)
			l := e.l
			for _, a := range c.Args {
				if a.Name.Name != "" || l.isWordExpr(a.Value) || l.isWideTyped(a.Value) || l.isWideInt(a.Value) {
					e.refuse("clause-math-wide")
				}
			}
			a, _ := e.clause(c.Args[0].Value)
			d, _ := e.clause(c.Args[1].Value)
			if a.ty != "i64" || d.ty != "i64" {
				e.refuse("clause-math-%s", a.ty)
			}
			v := l.wordQuotientV(c, op, a, d)
			if v.ty == "i128" {
				return v, wideTI
			}
			ti := e.exprTI(c)
			if ti == nil || e.llOf(ti) != v.ty {
				ti = integralTI
			}
			return v, ti
		}
		if v, ti, ok := e.clauseQuant(c); ok {
			return v, ti
		}
		if v, ti, ok := e.clauseConvert(c); ok {
			return v, ti
		}
		if v, ti, ok := e.clauseCall(c); ok {
			return v, ti
		}
		if v, ti, ok := e.clauseGroup(c, true); ok {
			return v, ti
		}
		if v, ti, ok := e.clauseCollectionLiteral(c, nil); ok {
			return v, ti
		}
		e.refuse("clause-call-%s", calleeNameOf(c))
	case *parse.MemberExpr:
		if v, ok := e.f.OldFields[c]; ok {
			return e.load(v), e.ti[v]
		}
		// `p.f`: a field of an object the clause reads, borrowed for the
		// clause (a clause owns nothing, R-11-REQUIRE-2): the slot's
		// value, when the field has its own slot type
		if id, ok := c.Object.(*parse.IdentExpr); ok && e.qElem != nil && e.qElem.kv && id.Name.Name == "it" &&
			(c.Member.Name == "key" || c.Member.Name == "value") {
			// `it.key` / `it.value` of a Map entry (R-17-MAP-9)
			if c.Member.Name == "key" {
				return e.qElem.k, e.qElem.kt
			}
			return e.qElem.val, e.qElem.vt
		}
		if id, ok := c.Object.(*parse.IdentExpr); ok {
			if sym := e.l.cr.Refs[id]; sym != nil && sym.Kind != check.SymVariable && sym.Kind != check.SymParameter {
				break // a package's or a type's member
			}
		}
		ov, oti := e.clause(c.Object)
		if v, ti, ok := e.clauseField(ov, oti, c.Member.Name); ok {
			return v, ti
		}
	}
	e.refuse("clause-%s", nodeName(x))
	return value{}, nil
}

func (e *oirEmitter) clauseAtCount(source parse.Expr) (value, bool) {
	at, ok := source.(*parse.IndexExpr)
	if !ok || at.Via != "at" {
		return value{}, false
	}
	if n, ok := e.clauseAtRangeMeasure(at, false); ok {
		return n, true
	}
	if n, ok := e.clauseAtCollectionMeasure(at, false); ok {
		return n, true
	}
	if v, ti, ok := e.clauseCollectionView(at); ok {
		return e.countV(v, ti), true
	}
	return value{}, false
}

func (e *oirEmitter) clauseAtContains(at *parse.IndexExpr, search parse.Expr) (value, bool) {
	view, selector := check.AsList(e.exprTI(at.Array)), check.AsList(e.exprTI(at.Index))
	if view == nil || selector == nil || check.IsBounded(view) || check.IsBounded(selector) ||
		view.Kind != check.TkSequence && view.Kind != check.TkCollection ||
		selector.Kind != check.TkSequence && selector.Kind != check.TkSet || check.IsText(selector) {
		return value{}, false
	}
	elem, key := clauseAtElementType(view), setElemType(selector)
	hint := clauseAtKeyType(view)
	if key == nil {
		key = hint
	}
	if elem == nil || key == nil || hint == nil || !isIntType(e.llOf(elem)) || !isIntType(e.llOf(key)) ||
		!isIntType(e.llOf(hint)) || check.IsWide(elem) || check.IsWord(elem) || check.IsWide(hint) {
		return value{}, false
	}
	xs, _ := e.clause(at.Array)
	indices, selector := e.clauseAtIndices(at.Index, hint)
	needle, needleType := e.clause(search)
	defer e.clauseCallCleanup()()
	e.checkDebugScalarValue(needle, needleType, elem)
	needle = e.fit(needle, needleType, elem, e.llOf(elem))
	n := e.countV(indices, selector)
	b := e.l.b
	entry := b.Block.Label
	loop, step, done := b.FreshLabel("at_contains"), b.FreshLabel("at_contains_next"), b.FreshLabel("at_contains_done")
	more := e.reg()
	e.emit("%s = icmp ne i64 %s, 0", more, n.reg)
	e.emit("br i1 %s, label %%%s, label %%%s", more, loop, done)
	b.StartBlock(loop)
	i, next := e.reg(), e.reg()
	e.emit("%s = phi i64 [0, %%%s], [%s, %%%s]", i, entry, next, step)
	selected := e.clauseSelectorSlot(indices, i, selector, key)
	item := e.clauseAtElement(at, xs, selected, view, key)
	match := e.reg()
	e.emit("%s = icmp eq %s %s, %s", match, item.ty, item.reg, needle.reg)
	hit := b.Block.Label
	e.emit("br i1 %s, label %%%s, label %%%s", match, done, step)
	b.StartBlock(step)
	e.emit("%s = add i64 %s, 1", next, i)
	more = e.reg()
	e.emit("%s = icmp ult i64 %s, %s", more, next, n.reg)
	e.emit("br i1 %s, label %%%s, label %%%s", more, loop, done)
	b.StartBlock(done)
	result := e.reg()
	e.emit("%s = phi i1 [false, %%%s], [true, %%%s], [false, %%%s]", result, entry, hit, step)
	return value{reg: result, ty: "i1"}, true
}

func (e *oirEmitter) clauseAtCollectionMeasure(at *parse.IndexExpr, last bool) (value, bool) {
	view, selector := check.AsList(e.exprTI(at.Array)), check.AsList(e.exprTI(at.Index))
	if view == nil || selector == nil || check.IsBounded(selector) ||
		view.Kind != check.TkSequence && view.Kind != check.TkCollection ||
		selector.Kind != check.TkSequence && selector.Kind != check.TkSet {
		return value{}, false
	}
	key := setElemType(selector)
	var hint *check.TypeInfo
	if key == nil {
		hint = clauseAtKeyType(view)
		key = hint
	}
	if key == nil || !packPartLL(e.llOf(key)) || view.Kind == check.TkSequence && !isIntType(e.llOf(key)) {
		return value{}, false
	}
	if view.Kind == check.TkCollection {
		kt := collKeyType(view)
		if kt == nil || check.IsWide(kt) || !isIntType(e.llOf(kt)) && !(seqByContent(key) && seqByContent(kt)) {
			return value{}, false
		}
	}
	if last && !e.clauseAtElementSupported(view) {
		return value{}, false
	}
	xs, _ := e.clause(at.Array)
	indices, selector := e.clauseAtIndices(at.Index, hint)
	defer e.clauseCallCleanup()()
	n := e.countV(indices, selector)
	l := e.l
	entry := l.b.Block.Label
	loop, step, done := l.b.FreshLabel("at_count"), l.b.FreshLabel("at_next"), l.b.FreshLabel("at_done")
	more := e.reg()
	e.emit("%s = icmp ne i64 %s, 0", more, n.reg)
	e.emit("br i1 %s, label %%%s, label %%%s", more, loop, done)
	l.b.StartBlock(loop)
	index, next := e.reg(), e.reg()
	e.emit("%s = phi i64 [0, %%%s], [%s, %%%s]", index, entry, next, step)
	selected := e.clauseSelectorSlot(indices, index, selector, key)
	if view.Kind == check.TkCollection {
		kt := collKeyType(view)
		e.checkDebugScalarValue(selected, key, kt)
		selected = e.fit(selected, key, kt, e.llOf(kt))
		ptr, contains, _, eq := l.mapKeyLookup(view, selected)
		l.ensureExtern(contains)
		present := e.reg()
		l.emitRTCallAssign(present, "i1 %s(ptr %s, ptr %s%s)", contains, xs.reg, ptr, eq)
		e.branchPanic(facts.CheckIndex, present, "IndexOutOfRange: m[k]")
	} else {
		e.clauseAtListSlot(xs, selected, view, key)
	}
	e.emit("br label %%%s", step)
	l.b.StartBlock(step)
	e.emit("%s = add i64 %s, 1", next, index)
	more = e.reg()
	e.emit("%s = icmp ult i64 %s, %s", more, next, n.reg)
	e.emit("br i1 %s, label %%%s, label %%%s", more, loop, done)
	l.b.StartBlock(done)
	if last {
		nonempty := e.reg()
		e.emit("%s = icmp ne i64 %s, 0", nonempty, n.reg)
		e.branchPanic(facts.CheckRequire, nonempty, "AssertError: require precondition violated in last")
		idx := e.reg()
		e.emit("%s = sub i64 %s, 1", idx, n.reg)
		return e.clauseAtElement(at, xs, e.clauseSelectorSlot(indices, idx, selector, key), view, key), true
	}
	return n, true
}

func (e *oirEmitter) clauseAtFirst(at *parse.IndexExpr) (value, *check.TypeInfo, bool) {
	view := check.AsList(e.exprTI(at.Array))
	selector := check.AsList(e.exprTI(at.Index))
	if _, literal := at.Index.(*parse.RangeExpr); literal {
		selector = e.rangeValTI(at.Index)
	}
	if view == nil || selector == nil || view.Kind != check.TkSequence && view.Kind != check.TkCollection {
		return value{}, nil, false
	}
	selectorRange := e.isRangeVal(selector)
	if !selectorRange && (check.IsBounded(selector) || selector.Kind != check.TkSequence && selector.Kind != check.TkSet) {
		return value{}, nil, false
	}
	positionType := setElemType(selector)
	if selectorRange {
		positionType = selector.Elem
	}
	var selectorHint *check.TypeInfo
	if positionType == nil && (selector.Kind == check.TkSequence || selector.Kind == check.TkSet) {
		if literal, ok := at.Index.(*parse.CallExpr); ok {
			if name, ok := literal.Func.(*parse.IdentExpr); ok && (name.Name.Name == "List" || name.Name.Name == "Set") {
				selectorHint = clauseAtKeyType(view)
				positionType = selectorHint
			}
		}
	}
	if positionType == nil || !selectorRange && !packPartLL(e.llOf(positionType)) {
		return value{}, nil, false
	}
	var element, key *check.TypeInfo
	if view.Kind == check.TkSequence {
		element = setElemType(view)
		if !isIntType(e.llOf(positionType)) {
			return value{}, nil, false
		}
	} else {
		element, key = collValueType(view), collKeyType(view)
		if key == nil || check.IsWide(key) || !isIntType(e.llOf(key)) &&
			!(seqByContent(key) && seqByContent(positionType)) {
			return value{}, nil, false
		}
	}
	if element == nil || !packPartLL(e.llOf(element)) {
		return value{}, nil, false
	}
	xs, _ := e.clause(at.Array)
	indices, selector := e.clauseAtIndices(at.Index, selectorHint)
	defer e.clauseCallCleanup()()
	const empty = "AssertError: require precondition violated in first"
	var start value
	if selectorRange {
		p := e.rangePartsV(indices, selector)
		e.branchPanic(facts.CheckRequire, e.l.rangeNonEmpty(p), empty)
		start = e.l.rangeElemValue(p, p.lo)
	} else {
		n := e.countV(indices, selector)
		nonempty := e.reg()
		e.emit("%s = icmp ne i64 %s, 0", nonempty, n.reg)
		e.branchPanic(facts.CheckRequire, nonempty, empty)
		start = e.clauseSelectorSlot(indices, "0", selector, positionType)
	}
	return e.clauseAtElement(at, xs, start, view, positionType), element, true
}

func (e *oirEmitter) clauseAtElementSupported(view *check.TypeInfo) bool {
	element := clauseAtElementType(view)
	return element != nil && packPartLL(e.llOf(element))
}

func clauseAtElementType(view *check.TypeInfo) *check.TypeInfo {
	if view.Kind == check.TkCollection {
		return collValueType(view)
	}
	return setElemType(view)
}

func (e *oirEmitter) clauseAtElement(at *parse.IndexExpr, xs, selected value, view, positionType *check.TypeInfo) value {
	if view.Kind == check.TkCollection {
		key := collKeyType(view)
		e.checkDebugScalarValue(selected, positionType, key)
		selected = e.fit(selected, positionType, key, e.llOf(key))
		return e.l.mapSubscriptV(view, xs.reg, selected, at.Index, collValueType(view))
	}
	raw := e.clauseAtListSlot(xs, selected, view, positionType).load()
	return slotDecode(e.l.b, raw, e.llOf(setElemType(view)))
}

func (e *oirEmitter) clauseSelectorSlot(indices value, index string, selector, elem *check.TypeInfo) value {
	tag := check.SlotTagWord
	if selector.Kind == check.TkSequence {
		tag = listSlotTag(selector)
	}
	raw := e.l.emitSeqSlotCheckedK(indices.reg, index, tag, false).load()
	return slotDecode(e.l.b, raw, e.llOf(elem))
}

func (e *oirEmitter) clauseAtListSlot(xs, start value, view, positionType *check.TypeInfo) slotRef {
	var position string
	if start.ty == "i128" {
		position = e.wordPosition(start).reg
	} else {
		position = e.l.widenIntTypedI64(start, positionType)
	}
	index := e.reg()
	e.emit("%s = sub i64 %s, 1", index, position)
	return e.l.emitSeqSlotCheckedK(xs.reg, index, listSlotTag(view), false)
}

func clauseAtKeyType(view *check.TypeInfo) *check.TypeInfo {
	if view.Kind == check.TkCollection {
		return collKeyType(view)
	}
	return integralTI
}

func (e *oirEmitter) clauseAtIndices(index parse.Expr, hint *check.TypeInfo) (value, *check.TypeInfo) {
	if literal, ok := index.(*parse.CallExpr); ok && hint != nil {
		if v, ti, ok := e.clauseCollectionLiteral(literal, hint); ok {
			return v, ti
		}
	}
	return e.clause(index)
}

// At over a range visits exactly the positions in the range. The two
// extremes bound every read of a nonempty view, and an empty view reads
// no positions. Counting it needs neither a slice nor an index list.
func (e *oirEmitter) clauseAtRangeMeasure(at *parse.IndexExpr, last bool) (value, bool) {
	xt := check.AsList(e.exprTI(at.Array))
	rt := e.exprTI(at.Index)
	if _, literal := at.Index.(*parse.RangeExpr); literal {
		rt = e.rangeValTI(at.Index)
	}
	if xt == nil || xt.Kind != check.TkSequence && xt.Kind != check.TkCollection || !e.isRangeVal(rt) {
		return value{}, false
	}
	if xt.Kind == check.TkCollection {
		kt := collKeyType(xt)
		if kt == nil || !isIntType(e.llOf(kt)) || check.IsWord(kt) || check.IsWide(kt) {
			return value{}, false
		}
		if _, holed := memberRuns(rt.Elem); holed {
			return value{}, false
		}
	}
	if last && !e.clauseAtElementSupported(xt) {
		return value{}, false
	}
	xs, _ := e.clause(at.Array)
	bounds, rt := e.clause(at.Index)
	defer e.clauseCallCleanup()()
	p := e.rangePartsV(bounds, rt)
	if xt.Kind == check.TkCollection {
		e.clauseCheckMapRange(xs, xt, p)
	} else {
		e.clauseCheckListRange(xs, xt, p)
	}
	if last {
		e.branchPanic(facts.CheckRequire, e.l.rangeNonEmpty(p), "AssertError: require precondition violated in last")
		return e.clauseAtElement(at, xs, e.l.rangeElemValue(p, p.hi), xt, p.elem), true
	}
	return e.l.rangeCount(p), true
}

func (e *oirEmitter) clauseCheckListRange(xs value, xt *check.TypeInfo, p rangeParts) {
	n := e.countV(xs, xt)
	size := coerce(e.l.b, n, p.bty)
	nonempty := e.l.rangeNonEmpty(p)
	first, last, inside, empty, valid := e.reg(), e.reg(), e.reg(), e.reg(), e.reg()
	cmp := "s"
	if p.unsigned {
		cmp = "u"
	}
	e.emit("%s = icmp %sge %s %s, 1", first, cmp, p.bty, p.lo)
	e.emit("%s = icmp %sle %s %s, %s", last, cmp, p.bty, p.hi, size)
	e.emit("%s = and i1 %s, %s", inside, first, last)
	e.emit("%s = xor i1 %s, true", empty, nonempty)
	e.emit("%s = or i1 %s, %s", valid, inside, empty)
	e.branchPanic(facts.CheckIndex, valid, "IndexOutOfRange")
}

// Counting a Map at view checks membership for every requested key.
// A Map slice has different semantics and only visits present entries.
func (e *oirEmitter) clauseCheckMapRange(xs value, mt *check.TypeInfo, p rangeParts) {
	l := e.l
	kt := collKeyType(mt)
	l.checkRangeParts(facts.CheckUnbacked, p, kt) // (the proof raises no obligation for a Map's key range)
	entry := l.b.Block.Label
	loop, step, done := l.b.FreshLabel("map_at_key"), l.b.FreshLabel("map_at_next"), l.b.FreshLabel("map_at_done")
	nonempty := l.rangeNonEmpty(p)
	e.emit("br i1 %s, label %%%s, label %%%s", nonempty, loop, done)
	l.b.StartBlock(loop)
	cur, next := e.reg(), e.reg()
	e.emit("%s = phi %s [%s, %%%s], [%s, %%%s]", cur, p.bty, p.lo, entry, next, step)
	key := e.fit(l.rangeElemValue(p, cur), p.elem, kt, e.llOf(kt))
	ptr, contains, _, eq := l.mapKeyLookup(mt, key)
	l.ensureExtern(contains)
	present := e.reg()
	l.emitRTCallAssign(present, "i1 %s(ptr %s, ptr %s%s)", contains, xs.reg, ptr, eq)
	e.branchPanic(facts.CheckIndex, present, "IndexOutOfRange: m[k]")
	last := e.reg()
	e.emit("%s = icmp eq %s %s, %s", last, p.bty, cur, p.hi)
	e.emit("br i1 %s, label %%%s, label %%%s", last, done, step)
	l.b.StartBlock(step)
	e.emit("%s = add %s %s, 1", next, p.bty, cur)
	e.emit("br label %%%s", loop)
	l.b.StartBlock(done)
}

// clauseCollectionView covers an eager slice or gather, plus an at view
// when the enclosing count consumes it. It uses the same checked kernels
// as a source bracket read.
func (e *oirEmitter) clauseCollectionView(c *parse.IndexExpr) (value, *check.TypeInfo, bool) {
	if e.clauseTemps == nil {
		return value{}, nil, false
	}
	xt := check.AsList(e.exprTI(c.Array))
	if xt == nil || !isCollKind(xt.Kind) {
		return value{}, nil, false
	}
	rt := xt
	var read func() value
	rg, slice := c.Index.(*parse.RangeExpr)
	it := check.AsList(e.exprTI(c.Index))
	switch {
	case slice && c.Via != "at":
		read = func() value {
			xs, _ := e.clause(c.Array)
			lo, lt := e.clause(rg.Low)
			hi, ht := e.clause(rg.High)
			defer e.clauseCallCleanup()()
			if isIntType(lo.ty) && isIntType(hi.ty) && (xt.Kind == check.TkSequence || !check.IsWide(collKeyType(xt))) {
				widen := func(bound value, ti *check.TypeInfo) value {
					if bound.ty == "i128" {
						return value{reg: e.l.boundWord64(bound, rangeElemUnsigned(ti)), ty: "i64"}
					}
					return value{reg: e.l.widenIntTypedI64(bound, ti), ty: "i64"}
				}
				lo, hi = widen(lo, lt), widen(hi, ht)
			}
			if lo.ty != hi.ty || (lo.ty != "i64" && !(lo.ty == "ptr" && xt.Kind != check.TkSequence)) {
				e.refuse("clause-slice-bounds")
			}
			return e.l.rangeSliceV(xt, xs.reg, lo, hi)
		}
	case it != nil && (it.Kind == check.TkSequence || it.Kind == check.TkSet) &&
		(xt.Kind == check.TkSequence || xt.Kind == check.TkCollection):
		// A List-valued key in brackets is a single key. An explicit
		// at view always reads its argument as a sequence of keys.
		if xt.Kind == check.TkCollection && c.Via != "at" {
			if key := check.AsList(collKeyType(xt)); key != nil && key.Kind == it.Kind &&
				sameElemType(e.l, setElemType(key), setElemType(it)) {
				return value{}, nil, false
			}
		}
		elem := setElemType(xt)
		if xt.Kind == check.TkCollection {
			elem = collValueType(xt)
		}
		if elem == nil || !packPartLL(e.llOf(elem)) {
			return value{}, nil, false
		}
		rt = &check.TypeInfo{Kind: check.TkSequence, Elem: elem, Params: []*check.TypeInfo{elem}}
		read = func() value {
			xs, _ := e.clause(c.Array)
			var hint *check.TypeInfo
			if c.Via == "at" && setElemType(it) == nil {
				hint = clauseAtKeyType(xt)
			}
			indices, _ := e.clauseAtIndices(c.Index, hint)
			defer e.clauseCallCleanup()()
			return e.l.gatherV(xt, xs.reg, indices)
		}
	default:
		return value{}, nil, false
	}
	v := read()
	*e.clauseTemps = append(*e.clauseTemps, clauseTemp{v, rt})
	return v, rt, true
}

// clauseCallCleanup adds the currently owned clause temporaries to the
// exceptional edge of the operation that is about to be emitted.
func (e *oirEmitter) clauseCallCleanup() func() {
	var held []clauseTemp
	if e.clauseTemps != nil {
		held = append(held, *e.clauseTemps...)
	}
	own := e.qOwn
	if (len(held) > 0 || own != nil) && len(e.p6Sites) > 0 {
		e.p6Own(func() {
			e.dropClauseTemps(held)
			if own != nil {
				own()
			}
		})
		return e.p6OwnEnd
	}
	return func() {}
}

// ---- primitive operations ----------------------------------------------------

func (e *oirEmitter) checkedYieldValue(v int, et *check.TypeInfo) value {
	src := e.load(v)
	e.checkDebugScalarBinding(v, src, et)
	ev := e.fit(src, e.ti[v], et, e.llOf(et))
	if ev.ty == "i64" && e.ti[v] != et {
		e.l.emitNarrowCheck(et, ev)
	}
	return ev
}

func (e *oirEmitter) prim(in *oir.Instr) {
	if e.loopPrim(in) {
		return
	}
	switch in.What {
	case "yield-count":
		count := e.load(in.Args[0].V)
		fits, next := e.reg(), e.reg()
		e.emit("%s = icmp ne i64 %s, 9223372036854775807", fits, count.reg)
		e.branchPanic(facts.CheckRange, fits, "RangeOverflow")
		e.emit("%s = add i64 %s, 1", next, count.reg)
		e.store(in.T[0], value{reg: next, ty: "i64"})
	case "yield-match":
		item, needle := e.load(in.Args[0].V), e.load(in.Args[1].V)
		match := e.reg()
		e.emit("%s = icmp eq %s %s, %s", match, item.ty, item.reg, needle.reg)
		e.store(in.T[0], value{reg: match, ty: "i1"})
	case "yield-binding":
		x := e.checkedYieldValue(in.Args[0].V, in.BindType)
		if x.ty == "ptr" {
			e.dup(x, in.BindType)
		}
		e.store(in.T[0], x)
	case "old":
		a := in.Args[0].V
		snapshot := e.load(a)
		if snapshot.ty == "ptr" {
			ti := check.AsList(e.ti[a])
			switch {
			case e.linear[a]:
				e.refuse("clause-old-layout")
			case ti.Kind == check.TkSequence || ti.Kind == check.TkSet || ti.Kind == check.TkCollection && !e.l.collPartsHold(ti):
				// A mutable loan may change its store in place. The old
				// value needs a separate store and must not add a holder
				// to the loan. Counted parts take a reference each, so
				// the copy and the loan release them independently.
				snapshot = e.l.emitCollCloneTI(snapshot, ti)
				if ti.Kind != check.TkCollection && e.l.collPartsHold(ti) {
					e.l.ensureExtern("@brava_rt_seq_dup_all")
					e.emit("call void @brava_rt_seq_dup_all(ptr %s)", snapshot.reg)
				}
			case check.DebugUnionOwner(e.ti[a]) || check.DebugPointerOption(e.ti[a]) && !check.DebugCollectionOwner(e.ti[a].Elem):
				// A boxed union or optional record is replaced through a
				// loan, never changed in place: the snapshot holds it.
				e.dup(snapshot, e.ti[a])
			default:
				e.refuse("clause-old-layout")
			}
		}
		e.store(in.T[0], snapshot)
	case "preempt":
		e.l.preemptPoint()
	case "debug-return":
		// Give a return without scalar results a source stop before its
		// postconditions. The volatile loan read survives code generation.
		e.load(in.Args[0].V)
	case "reraise":
		e.p6Reraise(in)
	case "with-ok", "with-value", "with-error":
		e.withFail(in)
	case "forget":
		// a released binding: its value ended with the release
	case "with-suppress":
		e.p6Suppress(in)
	case "keep":
		// a binding holding a channel end kept to its block's end
		// (R-13-CLIFE-1): its liveness is the point; no code
	case "parser-build":
		// Parse's prebuilt (prebuildParser): it borrows the parser and
		// returns the BuiltParser owned (D-RC-12; its constructor takes
		// its own reference to the parser)
		if len(in.Args) != 1 || len(in.T) != 1 || e.ll[in.Args[0].V] != "ptr" || e.ll[in.T[0]] != "ptr" {
			e.refuse("parser-build-form")
		}
		e.store(in.T[0], e.l.prebuildParser(e.load(in.Args[0].V), in.Src.(parse.Expr)))
	case "range", "attr:range":
		// an iterator reads a range's bounds' variables, or its List's
		// count, taken here where the List is read (the List may be
		// dropped before the loop starts); a range read as a value is
		// also built (oir_range.go)
		if len(in.T) == 1 {
			t := in.T[0]
			if xs, ok := e.posRange[t]; ok {
				x, xt := e.plain(xs)
				if e.posCount == nil {
					e.posCount = map[int]value{}
				}
				e.posCount[t] = e.countV(x, xt)
			}
			if e.ti[t] != nil && e.isRangeVal(e.ti[t]) {
				elem := e.ti[t].Elem
				switch {
				case in.What == "range":
					bd, ok := e.rng[t]
					if !ok {
						e.refuse("range-value-form")
					}
					lo, _ := e.plain(bd[0])
					hi, _ := e.plain(bd[1])
					if !isIntType(lo.ty) || !isIntType(hi.ty) {
						e.refuse("range-value-bounds")
					}
					if (lo.ty == "i128" || hi.ty == "i128") && ir.RangeRep(elem) != ir.RangeRepWide && e.caseArmRange(in.Src) {
						// a `case` arm's range past the word of its element
						// (a Word64 subject's upper half): the arm is
						// matched from its bounds (caseMatch reads e.rng),
						// the range value itself is never read
						break
					}
					e.store(t, e.rangeOf(lo, hi, elem)) // (a 128-bit bound only for a 128-bit element)
				default:
					if runs := e.typeHoles[t]; len(runs) > 0 {
						// a type with holes: typeRng walks member positions;
						// its range value is its first and last members
						e.store(t, e.rangeOf(value{reg: fmt.Sprint(runs[0].lo), ty: "i64"}, value{reg: fmt.Sprint(runs[len(runs)-1].hi), ty: "i64"}, elem))
					} else if b, ok := e.typeRng[t]; ok {
						e.store(t, e.rangeOf(value{reg: fmt.Sprint(b[0]), ty: "i64"}, value{reg: fmt.Sprint(b[1]), ty: "i64"}, elem))
					} else if b, ok := e.typeRngWide[t]; ok && ir.RangeRep(elem) != ir.RangeRepWide && b[0].Sign() >= 0 && b[1].BitLen() <= 64 {
						// a word type's range (`Bits.Word64'range`): its
						// bounds' bits on the word, read unsigned (static:
						// no check)
						lo := new(big.Int).SetUint64(b[0].Uint64())
						hi := int64(b[1].Uint64())
						e.store(t, e.rangeOf(value{reg: lo.String(), ty: "i64"}, value{reg: fmt.Sprint(hi), ty: "i64"}, elem))
					} else if b, ok := e.typeRngWide[t]; ok {
						e.store(t, e.rangeOf(value{reg: b[0].String(), ty: "i128"}, value{reg: b[1].String(), ty: "i128"}, elem))
					} else if n, ok := e.posCount[t]; ok {
						e.store(t, e.rangeOf(value{reg: "1", ty: "i64"}, value{reg: coerce(e.l.b, n, "i64"), ty: "i64"}, elem))
					} else {
						e.refuse("range-value-form")
					}
				}
			}
		}
	case "binary":
		x := in.Src.(*parse.BinaryExpr)
		if cv := check.ExactConversionOf(e.l.cr, x); cv != nil {
			// `x to U` of an exact x (R-02-UNIT-10): its operand only
			av, _ := e.plain(in.Args[0].V)
			e.store(in.T[0], e.l.exactConversionValue(av, cv))
			return
		}
		if c, ok := e.wideConst[x]; ok {
			e.store(in.T[0], value{reg: c, ty: "i128"}) // a static value, exact
			return
		}
		a, b := in.Args[0].V, in.Args[1].V
		if len(in.Args) != 2 {
			e.refuse("binary-args")
		}
		if role := e.wide[x]; role != wideNone {
			e.store(in.T[0], e.wideBinary(x, role, a, b))
			return
		}
		if rng, isRng := x.Right.(*parse.RangeExpr); isRng && x.Op == scan.KW_IN && e.ti[b] == nil && !e.l.isWideRangeExpr(rng) {
			if bd, ok := e.rng[b]; ok {
				// `x in lo..hi` of a literal range whose members are no
				// range value's (a digits or delta range): the old path's
				// test of the operands (lowerInLiteralRange) on the OIR's
				// values
				av, _ := e.plain(a)
				lo, _ := e.plain(bd[0])
				hi, _ := e.plain(bd[1])
				v, ok := e.oldCore(nil, map[parse.Expr]value{x.Left: av, rng.Low: lo, rng.High: hi}, func() (value, bool) {
					return e.l.lowerInLiteralRange(x.Left, rng), true
				})
				if !ok || v.ty != "i1" {
					e.refuse("in-literal-range")
				}
				e.store(in.T[0], v)
				return
			}
		}
		av, at := e.plain(a)
		bv, bt := e.plain(b)
		if in.Dbl {
			e.store(in.T[0], e.doublingV(x, av, bv))
			return
		}
		if op, ok := classArithOps[x.Op]; ok && at != nil && (at.Kind == check.TkGroup || at.Kind == check.TkClass) {
			// a class's or group's operator function (R-01-OP_OVERLOAD-1):
			// called with both operands borrowed, its result owned
			// (D-RC-12), by the old path's own match (dispatchClassArith)
			v, ok := e.l.dispatchClassArith(av, bv, at, bt, op)
			if !ok || v.ty != e.ll[in.T[0]] {
				e.refuse("binary-object-arith")
			}
			e.store(in.T[0], v)
			return
		}
		e.store(in.T[0], e.binaryV(x, av, bv, at, bt))
	case "unary":
		x := in.Src.(*parse.UnaryExpr)
		av, at := e.plain(in.Args[0].V)
		e.store(in.T[0], e.unaryV(x, av, at))
	case "concat":
		av, at := e.plain(in.Args[0].V)
		bv, bt := e.plain(in.Args[1].V)
		if check.IsParserClass(e.ti[in.T[0]]) {
			// a Parser sequence (lowerParserSequence): Parse's
			// sequence_of borrows both parsers and returns the sequence
			// owned (its node takes its own reference to each)
			if av.ty != "ptr" || bv.ty != "ptr" {
				e.refuse("parser-sequence-operands")
			}
			e.store(in.T[0], e.l.parserSequenceV(av, bv))
			return
		}
		if e.concatInPlace(in, av, bv, at, bt) {
			return
		}
		e.store(in.T[0], e.concatV(av, bv, at, bt))
	case "constant:NONE":
		if e.ti[in.T[0]].Kind == check.TkUnion {
			e.nullaryVariant(in, "NONE", e.ti[in.T[0]])
			return
		}
		e.storeNone(in.T[0])
	case "attr:first", "attr:last", "attr:count", "attr:bits", "attr:digits", "attr:ordinal", "attr:name", "attr:code", "attr:symbol":
		e.staticAttr(in)
	case "modular":
		e.modular(in)
	case "glyph-list":
		// one ordinal per glyph (lowerGlyphListLiteral), a new List, owned
		v, ok := e.l.lowerGlyphListLiteral(in.Src.(*parse.StringLiteral), e.ti[in.T[0]])
		if !ok {
			e.refuse("glyph-list-form")
		}
		e.store(in.T[0], v)
	case "own":
		// a `mutable` binding's own value (R-00-MUTABLE-18; oir build.go
		// own): the operand consumed, kept when the count says it is the
		// value's only reference, else a copy, the operand's reference
		// given back (D-RC-4). A value with no in-place update (a class
		// object, a String, a frame block) is moved as it is.
		src, t := in.Args[0].V, in.T[0]
		x := e.fit(e.load(src), e.ti[src], e.ti[t], e.ll[t])
		if e.ll[t] != "ptr" || e.ti[t] == nil || !isCollKind(e.ti[t].Kind) || check.IsBounded(e.ti[t]) {
			e.store(t, x)
			return
		}
		l := e.l
		l.ensureStoreHelpers()
		u := e.reg()
		e.emit("%s = call i1 @brava_store_unique(ptr %s)", u, x.reg)
		soleL, cpL, jn := l.b.FreshLabel("o.own.sole"), l.b.FreshLabel("o.own.copy"), l.b.FreshLabel("o.own.done")
		e.emit("br i1 %s, label %%%s, label %%%s", u, soleL, cpL)
		l.b.StartBlock(soleL)
		e.store(t, x)
		e.emit("br label %%%s", jn)
		l.b.StartBlock(cpL)
		c := l.emitCollCloneTI(x, e.ti[t])
		e.drop(x, e.ti[t])
		e.store(t, c)
		e.emit("br label %%%s", jn)
		l.b.StartBlock(jn)
	case "collect":
		// a range value's members or a String's code points collected
		// into a new List (bindIterable's materialisation, FX13 #1232),
		// owned; the source only read; a bounded slot's capacity checked
		// with the List dropped on that raise
		x := in.Src.(parse.Expr)
		dst := e.l.cr.CollectBinds[x]
		src, t := in.Args[0].V, in.T[0]
		switch {
		case e.rangeSource(src):
			e.reboxRange(src, t)
		case e.ti[t] != nil && e.ti[t].Kind == check.TkSet && e.ti[src] != nil && e.ll[src] == "ptr" &&
			(e.ti[src].Kind == check.TkSequence || e.ti[src].Kind == check.TkClass):
			// a stream (`tinies.distinct()`) or an Iterable object bound to
			// a Set: its elements ascending and distinct, the Set taking
			// its own references (bindCollect's seqToSet); the source only
			// read, an object's materialised stream dropped once read
			el := setElemType(e.ti[t])
			if el == nil || mentionsTypeParam(el) {
				e.refuse("collect-set-elem")
			}
			seq := e.load(src)
			owned := false
			if e.ti[src].Kind == check.TkClass {
				r, ok := e.oldCore(nil, map[parse.Expr]value{x: seq}, func() (value, bool) {
					s, ok := e.l.materialiseIterableClass(x)
					return value{reg: s, ty: "ptr"}, ok
				})
				if !ok {
					e.refuse("collect-class-iterator")
				}
				seq, owned = r, true
			}
			set := e.l.seqToSet(seq.reg, el)
			if owned {
				se := e.l.userIteratorElem(x)
				if se == nil {
					se = el
				}
				e.drop(seq, &check.TypeInfo{Kind: check.TkSequence, Elem: se, Params: []*check.TypeInfo{se}})
			}
			e.store(t, value{reg: set, ty: "ptr"})
		case e.ti[src] != nil && e.ti[src].Kind == check.TkSequence && e.ll[src] == "ptr" && e.ti[t] != nil && e.ti[t].Kind == check.TkSequence &&
			sameElemType(e.l, setElemType(e.ti[src]), setElemType(e.ti[t])) && (dst == nil || !check.IsBounded(dst)):
			// a List the checker typed as the library's List(T) class (an
			// Iterable it collects): a List of the slot's own element type
			// already, the same value (collections are values: the slot
			// holds a reference of its own)
			x := e.load(src)
			e.dup(x, e.ti[src])
			e.store(t, x)
		case e.ti[src] != nil && e.ti[src].Kind == check.TkCollection && e.ll[src] == "ptr" && e.l.cr.MapEntries[x] != nil:
			// a Map's entries: a fresh KeyValue(K, V) each, ascending by
			// key, each holding its own reference to a counted key or
			// value (materialiseMapEntries, R-17-MAP-9, #1026); the Map
			// only read
			m := e.load(src)
			kv := e.l.cr.MapEntries[x]
			r, ok := e.oldCore(nil, map[parse.Expr]value{x: m}, func() (value, bool) {
				return value{reg: e.l.materialiseMapEntries(x, libView(e.ti[src]), kv), ty: "ptr"}, true
			})
			if !ok {
				e.refuse("collect-map-entries")
			}
			e.store(t, r)
		case e.ti[src] != nil && e.ti[src].Kind == check.TkClass && e.ll[src] == "ptr":
			// an object of a class implementing Iterable: its `iterator`
			// yield function's stream, a new List, owned (the object
			// borrowed, materialiseIterableClass; the call may raise)
			o := e.load(src)
			r, ok := e.oldCore(nil, map[parse.Expr]value{x: o}, func() (value, bool) {
				seq, ok := e.l.materialiseIterableClass(x)
				return value{reg: seq, ty: "ptr"}, ok
			})
			if !ok {
				e.refuse("collect-class-iterator")
			}
			e.store(t, r)
		case e.ti[src] != nil && e.ti[src].Kind == check.TkSequence && e.ll[src] == "ptr" && e.ti[t] != nil && e.ti[t].Kind == check.TkSequence &&
			e.wordElems(setElemType(e.ti[src])) && e.wordElems(setElemType(e.ti[t])):
			// a List of word elements of another type (`ns: List(Score) =
			// sort(List(7, 2, 3))`): a new List of the slot's element
			// type, each element bound to it (RangeOverflow), the source
			// only read; a raise gives the partial List back
			e.store(t, e.recheckedList(e.load(src), e.ti[t]))
		case e.ti[src] != nil && e.ti[src].Kind == check.TkSequence && e.ll[src] == "ptr" && e.ti[t] != nil && e.ti[t].Kind == check.TkSequence &&
			!check.IsBounded(e.ti[t]) && sameElemType(e.l, check.AsList(setElemType(e.ti[src])), check.AsList(setElemType(e.ti[t]))):
			// a List whose elements are the slot's (a List(String) and a
			// List(List(CodePoint)): a String is a List(CodePoint)): the
			// value itself, with a reference of its own
			x := e.load(src)
			e.dup(x, e.ti[src])
			e.store(t, x)
		default:
			if os.Getenv("OIR_WHY") != "" {
				fmt.Fprintf(os.Stderr, "oir-why: collect %s <- %s (%s) elems %s <- %s"+"\n", check.DisplayName(e.l.cr, e.ti[t]), check.DisplayName(e.l.cr, e.ti[src]), nodeName(x), check.DisplayName(e.l.cr, setElemType(e.ti[t])), check.DisplayName(e.l.cr, setElemType(e.ti[src])))
			}
			e.refuse("collect-source-%s", typeName(e.ti[src]))
		}
		if dst != nil && check.IsBounded(dst) {
			r := e.load(t)
			e.p6Own(func() { e.drop(r, e.ti[t]) })
			e.l.emitBoundedCheck(r, dst)
			e.p6OwnEnd()
		}
	case "seq-of":
		// the new List of a non-List operand's elements (oirSeqOf), owned;
		// the operand is only read
		if len(in.Args) != 1 || len(in.T) != 1 || e.ll[in.T[0]] != "ptr" {
			e.refuse("seq-of-form")
		}
		if e.rangeSource(in.Args[0].V) {
			e.reboxRange(in.Args[0].V, in.T[0])
			return
		}
		src, ok := in.Src.(parse.Expr)
		if !ok || e.ll[in.Args[0].V] != "ptr" {
			e.refuse("seq-of-source")
		}
		e.store(in.T[0], e.l.seqOfV(src, e.load(in.Args[0].V)))
	case "text-codepoints":
		// the List of a String's code points (materialiseCodePoints): the
		// String itself, a List(CodePoint) (R-03-STRING-4), with a
		// reference of its own; the String is only read
		if len(in.Args) != 1 || len(in.T) != 1 || e.ll[in.Args[0].V] != "ptr" || e.ll[in.T[0]] != "ptr" {
			e.refuse("text-codepoints-form")
		}
		e.store(in.T[0], value{reg: e.l.stringCodePointSeq(e.load(in.Args[0].V).reg), ty: "ptr"})
	case "codepoint-text":
		// the String of a List's code points (codePointListText); the
		// List is only read (its owner drops it). A List of a subset in
		// narrower slots is copied into a String's (seq_widen, which may
		// raise AllocationFailure before it holds anything)
		if len(in.Args) != 1 || len(in.T) != 1 || e.ll[in.Args[0].V] != "ptr" || e.ll[in.T[0]] != "ptr" {
			e.refuse("codepoint-text-form")
		}
		e.store(in.T[0], e.l.codePointListText(e.load(in.Args[0].V)))
	case "subset-widen":
		// a List of a glyph subset bound to a List of a wider subset
		// (R-02-SUBSET-3), the destination the checker recorded
		// (CheckResult.SubsetWidens): converted when the slot widths differ
		src, ok := in.Src.(parse.Expr)
		if !ok || len(in.Args) != 1 || len(in.T) != 1 || e.ll[in.Args[0].V] != "ptr" || e.ll[in.T[0]] != "ptr" {
			e.refuse("subset-widen-form")
		}
		dst := e.l.cr.SubsetWidens[src]
		if dst == nil {
			e.refuse("subset-widen-dest")
		}
		e.store(in.T[0], e.l.widenListSlots(e.load(in.Args[0].V), dst))
	case "range-list":
		// a query's range source: a new List of its members, owned
		e.reboxRange(in.Args[0].V, in.T[0])
	case "ret-make":
		e.retMake(in)
	case "rebox":
		// one representation on both sides, owning nothing (typeNones):
		// the same value
		src, t := in.Args[0].V, in.T[0]
		if e.ti[t] != nil && e.ti[t].Kind == check.TkSequence && e.rangeSource(src) {
			e.reboxRange(src, t)
			return
		}
		if e.ll[src] != e.ll[t] || e.countedTI(e.ti[src]) || e.countedTI(e.ti[t]) {
			e.refuse("rebox-rep")
		}
		e.store(t, e.load(src))
	case "exists":
		// `x?` (§8.3): an inline option's flag, a pointer's non-null
		a := in.Args[0].V
		if e.ti[a] == nil || e.ti[a].Kind != check.TkRef {
			// a handler's PanicInfo binder (`when panic(e, info) ... if
			// info?`, R-15-INFO-1): the runtime's record, its pointer
			// non-null where present (the old path's test)
			gl, ok := e.l.layoutForTypeInfo(e.ti[a])
			if !ok || !gl.runtimeRecord || e.ll[a] != "ptr" {
				e.refuse("exists-%s", typeName(e.ti[a]))
			}
		}
		e.store(in.T[0], e.optionPresent(e.load(a)))
	case "format":
		e.format(in)
	case "compound":
		e.compound(in)
	case "convert":
		e.convert(in)
	case "case-match":
		e.caseMatch(in)
	default:
		if text, ok := e.stringOpsConstant(in.Src); ok && len(in.T) == 1 && e.ll[in.T[0]] == "ptr" {
			e.store(in.T[0], e.l.staticString(text)) // a static String (immortal)
			return
		}
		if len(in.T) == 1 && e.staticAt[in.T[0]] != nil {
			v := e.l.staticListRead(e.staticAt[in.T[0]]) // static data: allocates nothing
			if e.ll[in.T[0]] != "ptr" {
				e.refuse("static-const-type-%s", e.ll[in.T[0]])
			}
			e.store(in.T[0], v)
			return
		}
		if len(in.T) == 1 && e.platformRead(in.T[0], in.Src) {
			return
		}
		if name, ok := strings.CutPrefix(in.What, "constant:"); ok && e.ti[in.T[0]] != nil && e.ti[in.T[0]].Kind == check.TkUnion {
			e.nullaryVariant(in, name, e.ti[in.T[0]])
			return
		}
		e.refuse("prim-%s", in.What)
	}
}

// caseMatch is one `when` of a case over a discrete subject (R-10-CASE-1):
// the subject equals one of the arm's values or lies in one of its
// ranges.
func (e *oirEmitter) caseMatch(in *oir.Instr) {
	subj := in.Args[0].V
	if e.p6Payload[subj] != nil {
		e.p6PanicMatch(in)
		return
	}
	if cs := e.unionCases(in); cs != nil {
		// a union subject: its tag against each variant the arm names
		w := e.whenOf(in.Src)
		sp := e.load(subj)
		ut := e.ti[subj]
		if pu := e.presentUnion(subj); pu != nil {
			ut = pu
		}
		if e.l.debugMode && e.presentUnion(subj) != nil && sp.ty == "ptr" && !e.l.ordinalUnion(ut) {
			// an `@U` its `?` guard narrowed to present: a debug build
			// tests the box before it reads the tag (an ordinal union
			// keeps its tag in the word and has no box to test)
			if !in.Raise {
				e.refuse("case-option-check-edge")
			}
			e.checkPointerPresence(sp)
		}
		if cs := e.caseStmtOf(in.Src); cs != nil {
			// a subject narrowed by an enclosing arm to a member that is
			// itself a union (`when Shape` of a `Shape | Text`): the
			// member's own box, the payload of the enclosing one
			// (narrowCaseArm's rebinding of the subject)
			if nt := e.l.cr.TypeOf[cs.Subject]; nt != nil && nt != ut && nt.Kind == check.TkUnion {
				sp = e.narrowBox(in, sp, ut, nt)
				ut = nt
			}
		}
		var tag string
		if e.l.ordinalUnion(ut) {
			// An ordinal union stores its tag in the pointer word itself.
			tag = coerce(e.l.b, sp, "i64")
		} else {
			tag = e.l.unionTag(ut, sp.reg)
		}
		acc := ""
		for _, v := range w.Pattern.Values {
			t, _ := e.l.patternVariantTag(v, cs)
			c := e.reg()
			e.emit("%s = icmp eq i64 %s, %d", c, tag, t)
			if acc != "" {
				o := e.reg()
				e.emit("%s = or i1 %s, %s", o, acc, c)
				c = o
			}
			acc = c
		}
		if acc == "" {
			e.refuse("case-empty")
		}
		e.store(in.T[0], value{reg: acc, ty: "i1"})
		return
	}
	sv, st := e.plain(subj)
	if sv.ty == "ptr" && check.IsCodePointList(check.AsList(st)) {
		// a String subject (R-10-CASE-1): each value compared by content
		// (List equality, as `==`), both borrowed
		acc := ""
		for _, a := range in.Args[1:] {
			if _, ok := e.rng[a.V]; ok {
				e.refuse("case-string-range")
			}
			v, vt := e.plain(a.V)
			if v.ty != "ptr" || !check.IsCodePointList(check.AsList(vt)) {
				e.refuse("case-value-type")
			}
			c := e.stringCompare(scan.EQEQ, sv.reg, v.reg).reg
			if acc != "" {
				o := e.reg()
				e.emit("%s = or i1 %s, %s", o, acc, c)
				c = o
			}
			acc = c
		}
		if acc == "" {
			e.refuse("case-empty")
		}
		e.store(in.T[0], value{reg: acc, ty: "i1"})
		return
	}
	if !isIntType(sv.ty) && sv.ty != "i1" {
		e.refuse("case-subject-%s", sv.ty)
	}
	// a choice whose representation differs from the subject's (an arm
	// value past the subject's word, a 128-bit subject against a word
	// constant): both compared at 136 bits, each extended by its own
	// reading (a word, a sub-word value or an unsigned 128-bit value
	// unsigned), the order signed there (#1247, #722)
	wideCase := false
	for _, a := range in.Args[1:] {
		parts := []int{a.V}
		if r, ok := e.rng[a.V]; ok {
			parts = []int{r[0], r[1]}
		}
		for _, p := range parts {
			if pv, _ := e.plain(p); isIntType(pv.ty) && pv.ty != "i1" && sv.ty != "i1" && (pv.ty == "i128") != (sv.ty == "i128") {
				wideCase = true
			}
		}
	}
	if sv.ty == "i128" {
		wideCase = true
	}
	if wideCase {
		lift := func(v value, ti *check.TypeInfo) value {
			if ti != nil && ti.Kind == check.TkRef {
				ti = ti.Elem
			}
			u := check.IsWord(ti) || unsignedNarrow(ti) || check.IsWideUnsigned(ti)
			if v.ty != "i128" {
				v = value{reg: e.l.liftI128(v, u), ty: "i128"}
			}
			return value{reg: e.l.ext136(v.reg, u), ty: "i136"}
		}
		subj := lift(sv, st)
		acc := ""
		for _, a := range in.Args[1:] {
			var c string
			if r, ok := e.rng[a.V]; ok {
				lo, lt := e.plain(r[0])
				hi, ht := e.plain(r[1])
				if !isIntType(lo.ty) || !isIntType(hi.ty) {
					e.refuse("case-range-type")
				}
				lo, hi = lift(lo, lt), lift(hi, ht)
				c1, c2 := e.reg(), e.reg()
				e.emit("%s = icmp sge i136 %s, %s", c1, subj.reg, lo.reg)
				e.emit("%s = icmp sle i136 %s, %s", c2, subj.reg, hi.reg)
				c = e.reg()
				e.emit("%s = and i1 %s, %s", c, c1, c2)
			} else {
				v, vt := e.plain(a.V)
				if !isIntType(v.ty) || v.ty == "i1" {
					e.refuse("case-value-type-%s-%s", v.ty, sv.ty)
				}
				v = lift(v, vt)
				c = e.reg()
				e.emit("%s = icmp eq i136 %s, %s", c, subj.reg, v.reg)
			}
			if acc != "" {
				o := e.reg()
				e.emit("%s = or i1 %s, %s", o, acc, c)
				c = o
			}
			acc = c
		}
		if acc == "" {
			e.refuse("case-empty")
		}
		e.store(in.T[0], value{reg: acc, ty: "i1"})
		return
	}
	// an unsigned word subject (Word64) is compared by its bits: equal
	// bits are equal values, a range arm orders unsigned (R-10-CASE-1;
	// an arm value past the signed word is a 128-bit constant, refused
	// by the type test below)
	// as a sub-word value (a Byte, an enumeration ordinal), never
	// negative (compareOp, FX6)
	ge, le := "sge", "sle"
	if check.IsWord(st) || (sv.ty != "i64" && sv.ty != "i128") {
		ge, le = "uge", "ule"
	}
	acc := ""
	for _, a := range in.Args[1:] {
		var c string
		if r, ok := e.rng[a.V]; ok {
			lo, _ := e.plain(r[0])
			hi, _ := e.plain(r[1])
			if lo.ty != sv.ty || hi.ty != sv.ty {
				e.refuse("case-range-type")
			}
			c1, c2 := e.reg(), e.reg()
			e.emit("%s = icmp %s %s %s, %s", c1, ge, sv.ty, sv.reg, lo.reg)
			e.emit("%s = icmp %s %s %s, %s", c2, le, sv.ty, sv.reg, hi.reg)
			c = e.reg()
			e.emit("%s = and i1 %s, %s", c, c1, c2)
		} else {
			v, vt := e.plain(a.V)
			subj := sv
			if v.ty != sv.ty && isIntType(v.ty) && isIntType(sv.ty) && v.ty != "i1" && sv.ty != "i1" &&
				(v.ty == "i8" || sv.ty == "i8") && unsignedNarrow(st) && unsignedNarrow(vt) {
				// an enumeration ordinal or a Byte stored narrow against
				// the same value on the word (a glyph member's literal):
				// both unsigned, compared on the word
				v, subj = value{reg: coerce(e.l.b, v, "i64"), ty: "i64"}, value{reg: coerce(e.l.b, sv, "i64"), ty: "i64"}
			}
			if v.ty != subj.ty {
				e.refuse("case-value-type-%s-%s", v.ty, sv.ty)
			}
			c = e.reg()
			e.emit("%s = icmp eq %s %s, %s", c, subj.ty, subj.reg, v.reg)
		}
		if acc == "" {
			acc = c
			continue
		}
		o := e.reg()
		e.emit("%s = or i1 %s, %s", o, acc, c)
		acc = o
	}
	if acc == "" {
		e.refuse("case-empty")
	}
	e.store(in.T[0], value{reg: acc, ty: "i1"})
}

// convert is `T(x)` to an integer type on the word, as the old path
// converts (call_convert.go lowerTypeConversion): the source checked
// against T's bounds.
func (e *oirEmitter) convert(in *oir.Instr) {
	call := in.Src.(*parse.CallExpr)
	l := e.l
	a := in.Args[0].V
	ax := call.Args[0].Value
	ti := e.ti[in.T[0]]
	if r, ok := e.hwStaticConversion(ax, ti, e.ll[in.T[0]]); ok {
		// a static integer to a Hardware scalar, folded exactly
		e.store(in.T[0], r)
		return
	}
	if st, dt := e.ti[a], ti; (st != nil && st.Kind == check.TkDecimal) || dt.Kind == check.TkDecimal {
		// a conversion with a delta side (lowerDeltaConversion: scaled,
		// rounded half-to-even on a demotion, range-checked); of a
		// literal, its exact value scaled at compile time
		// (tryDeltaLiteralConvert)
		if dt.Kind == check.TkDecimal {
			if v, ok := l.tryDeltaLiteralConvert(ax, dt); ok {
				e.store(in.T[0], v)
				return
			}
		}
		src, srcTI := e.plain(a)
		if src.ty == "i8" || src.ty == "i32" || src.ty == "i1" {
			// a Byte or other narrow source widens by its own type
			src = value{reg: l.widenIntTypedI64(src, srcTI), ty: "i64"}
		}
		if src.ty != "i64" && src.ty != "i128" && src.ty != "double" {
			e.refuse("convert-delta-from-%s", src.ty)
		}
		if srcTI != nil && srcTI.Kind != check.TkDecimal && (l.isWordExpr(ax) || l.isWideTyped(ax) || l.isWideInt(ax)) &&
			!(check.IsWord(srcTI) && src.ty == "i64") && !(check.IsWide(srcTI) && src.ty == "i128") {
			// (a word or 128-bit source is read by its own type:
			// lowerDeltaConversion zero-extends a word, checks an
			// unsigned 128-bit value past the signed word; an operand
			// whose representation is not its type's is not carried)
			e.refuse("convert-delta-from-%s", src.ty)
		}
		v, ok := l.lowerDeltaConversion(src, srcTI, dt)
		if !ok || v.ty != e.ll[in.T[0]] {
			e.refuse("convert-delta")
		}
		e.store(in.T[0], v)
		return
	}
	if at := e.ti[a]; ti.Kind == check.TkChar && at != nil && at.Kind == check.TkEnum && (at.EnumGlyphs != nil || at.EnumCodes != nil) {
		// `CodePoint(b)` of a glyph or code enumeration's value is the
		// member's glyph or number (R-02-GLYPH-6): the old path's value
		// core on the OIR's operand, a scalar
		v, _ := e.plain(a)
		r, ok := e.oldCore(call, map[parse.Expr]value{ax: v}, func() (value, bool) { return l.lowerGlyphToCodePoint(ax, at), true })
		if !ok || r.ty != e.ll[in.T[0]] {
			e.refuse("convert-glyph")
		}
		e.store(in.T[0], r)
		return
	}
	if lo, hi, ok := l.wideConversion(call, ti); ok {
		// checked at 128 bits (wideConversion's value core): the operand's
		// exact value, its arithmetic kept at 128 bits by wideNodes
		v := l.wideConversionV(e.wideOperand(a), ax, ti, lo, hi)
		if v.ty != e.ll[in.T[0]] {
			e.refuse("convert-wide-%s", v.ty)
		}
		e.store(in.T[0], v)
		return
	}
	if ti.Kind == check.TkBoolean {
		// `Boolean(x)` (R-02-CONV-2, #427): a Boolean as it is, an
		// integer checked against 0..1 (RangeOverflow), then its bit
		v, _ := e.plain(a)
		switch v.ty {
		case "i1":
		case "i8", "i64":
			if l.isWordExpr(ax) || l.isWideTyped(ax) || l.isWideInt(ax) {
				e.refuse("convert-boolean-wide")
			}
			w := coerce(l.b, v, "i64")
			l.emitBoundCheck(w, 0, 1, "RangeOverflow")
			r := e.reg()
			e.emit("%s = trunc i64 %s to i1", r, w)
			v = value{reg: r, ty: "i1"}
		default:
			e.refuse("convert-boolean-from-%s", v.ty)
		}
		e.store(in.T[0], v)
		return
	}
	if e.ll[a] == "i1" && ti.Kind != check.TkReal && e.ll[in.T[0]] == "i128" && ti.Kind != check.TkDecimal {
		// a 128-bit integer type of a Boolean (R-02-CONV-2): FALSE is 0,
		// TRUE is 1, checked against the type's exact bounds
		v, _ := e.plain(a)
		w := e.reg()
		e.emit("%s = zext i1 %s to i128", w, v.reg)
		if lo, hi, ok := boundsI128(ti); ok && (lo.Sign() > 0 || hi.Sign() < 1) {
			l.emitI136BoundCheck(w, false, lo, hi, "RangeOverflow")
		}
		e.store(in.T[0], value{reg: w, ty: "i128"})
		return
	}
	if e.ll[a] == "i1" && ti.Kind != check.TkReal && (e.ll[in.T[0]] == "i64" || e.ll[in.T[0]] == "i8") {
		// an integer type of a Boolean (R-02-CONV-2): FALSE is 0, TRUE
		// is 1, checked against the type's bounds
		v, _ := e.plain(a)
		w := e.reg()
		e.emit("%s = zext i1 %s to i64", w, v.reg)
		if lo, hi, ok := boundsOf(ti); ok {
			l.emitBoundCheck(w, lo, hi, "RangeOverflow")
		}
		r := value{reg: w, ty: "i64"}
		if e.ll[in.T[0]] == "i8" {
			t := e.reg()
			e.emit("%s = trunc i64 %s to i8", t, w)
			r = value{reg: t, ty: "i8"}
		}
		e.store(in.T[0], r)
		return
	}
	if ti.Kind == check.TkReal && (e.ll[a] == "i128" || e.ll[a] == "i64") && !hwScalarConversion(e.ti[a], e.ll[a]) && e.ti[a] != nil && e.ti[a].Kind != check.TkDecimal {
		// a word or 128-bit integer to a real (`N(count(s))` in Query's
		// average over a digits type, its count carried at 128 bits):
		// the integer by its reading (an unsigned word or 128-bit value
		// unsigned), rounded to the nearest binary64 as the checker's
		// exactness rule (R-02-CONV-7) allows, then checked against the
		// type's declared range
		v, vt := e.plain(a)
		op := "sitofp"
		if (v.ty == "i64" && (l.isWordExpr(ax) || check.IsWord(vt))) || (v.ty == "i128" && (check.IsWideUnsigned(vt) || l.exprReadsUnsigned(ax))) {
			op = "uitofp"
		}
		r := e.reg()
		e.emit("%s = %s %s %s to double", r, op, v.ty, v.reg)
		l.emitFloatBoundCheckNamed(r, ti, "RangeOverflow")
		e.store(in.T[0], l.singleResult(value{reg: r, ty: "double"}, ti))
		return
	}
	if l.isWordExpr(ax) || l.isWideTyped(ax) || l.isWideInt(ax) || (e.ll[a] != "i64" && e.ll[a] != "i8" && e.ll[a] != "double" && e.ti[a].Kind != check.TkRef) {
		e.refuse("convert-wide")
	}
	if ti.Kind == check.TkReal {
		// to a real (lowerTypeConversion): an integer converted exactly
		// (E_CONVERSION_INEXACT otherwise), checked against the type's
		// declared range; a digits 1..6 result rounded to binary32
		v, _ := e.plain(a)
		switch v.ty {
		case "double":
		case "i64":
			r := e.reg()
			e.emit("%s = sitofp i64 %s to double", r, v.reg)
			v = value{reg: r, ty: "double"}
		default:
			e.refuse("convert-real-from-%s", v.ty)
		}
		l.emitFloatBoundCheckNamed(v.reg, ti, "RangeOverflow")
		e.store(in.T[0], l.singleResult(v, ti))
		return
	}
	v, vt := e.plain(a)
	if v.ty == "i8" && vt != nil && (vt.Kind == check.TkEnum || vt.Kind == check.TkByte) &&
		(ti.Kind == check.TkEnum || ti.Kind == check.TkByte || ti.Kind == check.TkChar) && !call.Args[0].Mutable {
		// a narrow scalar (an enumeration's ordinal, a Byte) to an
		// enumeration, its subset, a Byte or a code point
		// (lowerTypeConversion's value core: the window checked, a glyph
		// mapped), on the OIR's scalar operand
		r, ok := e.oldCore(call, map[parse.Expr]value{ax: v}, func() (value, bool) { return l.lowerTypeConversion(call, ti), true })
		if !ok || r.ty != e.ll[in.T[0]] {
			e.refuse("convert-narrow-%s", r.ty)
		}
		e.store(in.T[0], r)
		return
	}
	if hwScalarConversion(ti, e.ll[in.T[0]]) || (vt != nil && hwScalarConversion(vt, v.ty) && (v.ty != "i64" || hwU64(vt))) {
		// a conversion to or from a Hardware fixed-width integer or
		// Pointer (§17.21) of another width: lowerTypeConversion's value
		// core (checked against the target's bounds, then brought to its
		// width) on the OIR's scalar operand
		if !isIntType(v.ty) && v.ty != "ptr" {
			e.refuse("convert-hw-from-%s", v.ty)
		}
		r, ok := e.oldCore(call, map[parse.Expr]value{ax: v}, func() (value, bool) { return l.lowerTypeConversion(call, ti), true })
		if !ok || r.ty != e.ll[in.T[0]] {
			e.refuse("convert-hw-%s", r.ty)
		}
		e.store(in.T[0], r)
		return
	}
	if v.ty != "i64" {
		if os.Getenv("OIR_WHY") != "" {
			fmt.Fprintf(os.Stderr, "oir-why: convert to %s kind %d ll %s from %v\n", check.DisplayName(l.cr, ti), ti.Kind, e.ll[in.T[0]], vt)
		}
		e.refuse("convert-%s", v.ty)
	}
	if lo, hi, ok := boundsOf(ti); ok && !l.provenWithin(ax, big.NewInt(lo), big.NewInt(hi)) {
		l.emitBoundCheck(v.reg, lo, hi, "RangeOverflow")
	}
	if e.ll[in.T[0]] == "i8" {
		r := e.reg()
		e.emit("%s = trunc i64 %s to i8", r, v.reg)
		v = value{reg: r, ty: "i8"}
	}
	e.store(in.T[0], v)
}

// toStringOverride: `to_string(x)` resolved to a declared function (a
// user's or the prelude's overload, R-11-OVERLOAD-1), a call like any
// other rather than the universe's formatting.
func (e *oirEmitter) toStringOverride(call *parse.CallExpr) bool {
	if calleeNameOf(call) != "to_string" {
		return false
	}
	if _, bare := call.Func.(*parse.IdentExpr); bare && len(call.Args) == 1 {
		return e.l.toStringOverrides(call) // (the old path's decision)
	}
	sym := e.l.calleeSymOf(call)
	return sym != nil && sym.Decl != nil
}

// hwScalarConversion reports a Hardware scalar type (§17.21: a
// fixed-width integer or Pointer, carried in ll) a conversion reaches by
// lowerTypeConversion: a narrow or pointer representation.
// hwU64 reports an unsigned 64-bit Hardware word (Hardware.Uint64): its
// bits on the word, read unsigned, which no operator of the emitter reads.
func hwU64(ti *check.TypeInfo) bool {
	if ti != nil && ti.Kind == check.TkRef {
		ti = ti.Elem
	}
	return ti != nil && ti.HwBits == 64 && !ti.HwSigned && !check.IsWord(ti)
}

// hwStaticConversion folds the conversion of a static integer (a literal,
// or an untyped package constant such as 0xFFFF_FFFF_FFFF_FFFF, whose
// value lies past the signed word and so is carried at 128 bits) to a
// Hardware fixed-width integer or Pointer (§17.21): its exact value,
// inside the target's bounds, written as the immediate of the target's
// width (two's complement; a Pointer through inttoptr). A value outside
// the bounds is not folded: the general path handles it.
func (e *oirEmitter) hwStaticConversion(x parse.Expr, ti *check.TypeInfo, ll string) (value, bool) {
	if !hwScalarConversion(ti, ll) {
		return value{}, false
	}
	v, ok := e.l.foldStaticInt(x, 0)
	if !ok {
		return value{}, false
	}
	bits, signed := ti.HwBits, ti.HwSigned
	if ll == "ptr" {
		bits, signed = 64, false
	}
	if bits <= 0 || bits > 64 {
		return value{}, false
	}
	one := big.NewInt(1)
	span := new(big.Int).Lsh(one, uint(bits))
	lo, hi := new(big.Int), new(big.Int).Sub(span, one)
	if signed {
		half := new(big.Int).Lsh(one, uint(bits-1))
		lo.Neg(half)
		hi.Sub(half, one)
	}
	if v.Cmp(lo) < 0 || v.Cmp(hi) > 0 {
		return value{}, false
	}
	// the immediate at the storage width (a narrow Hardware integer may
	// be stored in a wider slot): the value's bit pattern at that width,
	// read as LLVM's signed immediate
	width := map[string]uint{"i8": 8, "i16": 16, "i32": 32, "i64": 64, "ptr": 64}[ll]
	store := new(big.Int).Lsh(one, width)
	imm := new(big.Int).Set(v)
	if imm.Sign() < 0 {
		imm.Add(imm, store)
	}
	if imm.Cmp(new(big.Int).Rsh(store, 1)) >= 0 {
		imm.Sub(imm, store)
	}
	if ll == "ptr" {
		r := e.reg()
		e.emit("%s = inttoptr i64 %s to ptr", r, imm.String())
		return value{reg: r, ty: "ptr"}, true
	}
	return value{reg: imm.String(), ty: ll}, true
}

func hwScalarConversion(ti *check.TypeInfo, ll string) bool {
	if ti == nil || ti.HardwareName == "" {
		return false
	}
	switch ll {
	case "i8", "i16", "i32", "i64", "ptr":
		return true
	}
	return false
}

func (e *oirEmitter) binaryTI(x *parse.BinaryExpr) *check.TypeInfo {
	switch x.Op {
	case scan.EQEQ, scan.SLASHEQ, scan.LT, scan.GT, scan.LTEQ, scan.GTEQ, scan.KW_XOR, scan.KW_AND, scan.KW_OR:
		return boolTI
	}
	if ti := e.exprTI(x); ti != nil {
		return ti
	}
	return integralTI
}

func (e *oirEmitter) unaryTI(x *parse.UnaryExpr, ti *check.TypeInfo) *check.TypeInfo {
	if x.Op == scan.KW_NOT {
		return boolTI
	}
	return integralTI
}

// binaryV is a binary operator on the values a and b of types lt and rt,
// as the old path computes it (expr_binary.go lowerBinary): a String
// comparison by content, a Boolean equality or xor, an integer comparison
// or exact integer arithmetic on the word, overflow-checked where the
// checker's interval of the expression is unknown.
func (e *oirEmitter) binaryV(x *parse.BinaryExpr, a, b value, lt, rt *check.TypeInfo) value {
	l := e.l
	if x.Op == scan.STARSTAR && hwU64(lt) && a.ty == "i64" && isIntType(b.ty) {
		base := l.liftI128(a, true)
		exponent := l.liftI128(b, check.IsWord(rt) || hwU64(rt) || unsignedNarrow(rt))
		return l.readHardwarePower(l.emitIntPow(base, exponent), lt, "i64")
	}
	if hwU64(lt) || hwU64(rt) {
		// Hardware.Uint64 (§17.21): its bits on the word, read unsigned.
		// Its comparisons are by value, unsigned; `+`, `-` and `*` are
		// modular (R-17-HW-3: two's complement mod 2^64, no overflow
		// flag, never a panic). Any other operator is not carried.
		if !hwU64(lt) || !hwU64(rt) || a.ty != "i64" || b.ty != "i64" {
			e.refuse("binary-hw-unsigned64-mixed")
		}
		cmp := map[scan.TokenKind]string{scan.EQEQ: "eq", scan.SLASHEQ: "ne", scan.LT: "ult", scan.LTEQ: "ule", scan.GT: "ugt", scan.GTEQ: "uge"}
		if c, ok := cmp[x.Op]; ok {
			r := e.reg()
			e.emit("%s = icmp %s i64 %s, %s", r, c, a.reg, b.reg)
			return value{reg: r, ty: "i1"}
		}
		arith := map[scan.TokenKind]string{scan.PLUS: "add", scan.MINUS: "sub", scan.STAR: "mul"}
		if op, ok := arith[x.Op]; ok {
			r := e.reg()
			e.emit("%s = %s i64 %s, %s", r, op, a.reg, b.reg)
			return value{reg: r, ty: "i64"}
		}
		e.refuse("binary-hw-unsigned64-%v", x.Op)
	}
	if x.Op == scan.KW_IN && e.isRangeVal(rt) && ir.IsRangeRep(b.ty) {
		// `v in r` of a range value: its inclusive bounds' test, an
		// empty range holding nothing (lowerInRangeValue, R-09-RANGE-5);
		// a word or an exact 128-bit operand of a 64-bit range is not
		// carried; a 128-bit range compares at 128 bits
		// (an operand of an unsigned range read on its word, as
		// lowerInRangeValue's boundWord; a mixed reading is not carried)
		p := e.rangePartsV(b, rt)
		if lit, ok := x.Left.(*parse.StringLiteral); ok && !lit.IsFmt && a.ty == "ptr" && rt.Elem != nil && rt.Elem.Kind == check.TkChar &&
			check.GlyphLiteralCode(lit) >= 0 {
			// a one-glyph literal tested against a range of code points
			// (`"b" in letters`, R-02-CODE-2): its code point
			a, lt = value{reg: fmt.Sprint(check.GlyphLiteralCode(lit)), ty: "i64"}, rt.Elem
		}
		if p.bty == "i64" && a.ty == "i128" && !check.IsWideUnsigned(lt) && !l.exprReadsUnsigned(x.Left) {
			// an exact 128-bit operand (wideNodes' `in`) against a 64-bit
			// range: the bounds widened by the range's reading, tested at
			// 128 bits (lowerInRangeValue's exact form)
			lo := l.liftI128(value{reg: p.lo, ty: "i64"}, p.unsigned)
			hi := l.liftI128(value{reg: p.hi, ty: "i64"}, p.unsigned)
			return l.emitInI128(a.reg, lo, hi)
		}
		if !isIntType(a.ty) || (check.IsWord(lt) || check.IsWideUnsigned(lt)) != p.unsigned && (check.IsWord(lt) || check.IsWideUnsigned(lt)) ||
			(p.bty == "i64" && (a.ty == "i128" || (l.inTestsExactly(x.Left) && !p.unsigned))) {
			e.refuse("in-range-operand-%s", a.ty)
		}
		v := l.boundWord(a)
		if p.bty == "i128" {
			v = a.reg
			if a.ty != "i128" {
				v = l.liftI128(value{reg: l.boundWord(a), ty: "i64"}, check.IsWord(lt))
			}
		}
		ge, le, r := l.rangeLE(p, p.lo, v), l.rangeLE(p, v, p.hi), e.reg()
		e.emit("%s = and i1 %s, %s", r, ge, le)
		return value{reg: r, ty: "i1"}
	}
	if x.Op == scan.KW_IN || x.Op == scan.KW_AND || x.Op == scan.KW_OR {
		e.refuse("binary-%v", x.Op)
	}
	if check.IsRangeValue(lt) || check.IsRangeValue(rt) {
		// two range values are equal when their bounds are (FX2,
		// R-06-BUILTIN-1; lowerBinary's emitRangeEq); no other operator
		if (x.Op != scan.EQEQ && x.Op != scan.SLASHEQ) || !e.isRangeVal(lt) || !e.isRangeVal(rt) || !ir.IsRangeRep(a.ty) || a.ty != b.ty {
			e.refuse("binary-range-%v", x.Op)
		}
		eq := l.emitRangeEq(a.ty, a.reg, b.reg)
		if x.Op == scan.EQEQ {
			return value{reg: eq, ty: "i1"}
		}
		r := e.reg()
		e.emit("%s = xor i1 %s, true", r, eq)
		return value{reg: r, ty: "i1"}
	}
	// (a WideBind of an expression not evaluated at 128 bits is computed
	// on the word and brought to the slot where it is bound: fitWide)
	// an integer literal inside the unsigned word (`w + 0x8000_0000_0000_0000`)
	// is its word's bit pattern on the word, as the old path lowers it
	// (normaliseIntLiteral); a word-typed operand still goes to 128 bits
	_, litL := x.Left.(*parse.IntLiteral)
	_, litR := x.Right.(*parse.IntLiteral)
	if litL {
		a = wordLiteralOperand(a, x.Left)
	}
	if litR {
		b = wordLiteralOperand(b, x.Right)
	}
	wordSigned := e.wordArithInWord(x)
	if isIntCompare(x.Op) && a.ty == "i64" && b.ty == "i64" && (l.isWordExpr(x.Left) || l.isWordExpr(x.Right)) &&
		!l.hasWideOperand(x) && !l.isWideInt(x.Left) && !l.isWideInt(x.Right) &&
		!l.exprReadsUnsigned(x.Left) && !l.exprReadsUnsigned(x.Right) {
		// a comparison with an unsigned word operand (a clause's
		// `e > half` of Word64 elements, which wideNodes does not see):
		// both exact at 128 bits, each by its reading (a literal is not
		// negative), as lowerWordCompare compares them (finding #506)
		wa := l.liftI128(a, l.isWordExpr(x.Left) || litL)
		wb := l.liftI128(b, l.isWordExpr(x.Right) || litR)
		r := e.reg()
		e.emit("%s = %s i128 %s, %s", r, intCompareOps[x.Op], wa, wb)
		return value{reg: r, ty: "i1"}
	}
	if l.hasWideOperand(x) || l.isWideInt(x) ||
		l.exprReadsUnsigned(x.Left) || l.exprReadsUnsigned(x.Right) ||
		(l.isWordExpr(x.Left) && !litL && !wordSigned) || (l.isWordExpr(x.Right) && !litR && !wordSigned) {
		if os.Getenv("OIR_WHY") != "" {
			fmt.Fprintf(os.Stderr, "oir-why: %s binary-wide at %v role %v wideint %v hwo %v wl %v wr %v\n", e.fd.Name.Name, parse.NodeSpan(x), e.wide[x], l.isWideInt(x), l.hasWideOperand(x), l.isWordExpr(x.Left), l.isWordExpr(x.Right))
		}
		e.refuse("binary-wide") // wideNodes marks every such expression it carries
	}
	if (a.ty == "i128" || b.ty == "i128") && isIntType(a.ty) && isIntType(b.ty) &&
		(lt == nil || lt.Kind != check.TkDecimal) && (rt == nil || rt.Kind != check.TkDecimal) {
		// a comparison with a wide operand: both at 128 bits, signed
		la, lb := l.liftI128(a, lt != nil && lt.Kind == check.TkByte), l.liftI128(b, rt != nil && rt.Kind == check.TkByte)
		if !isIntCompare(x.Op) {
			switch x.Op {
			case scan.PLUS, scan.MINUS, scan.STAR:
				// an exact intermediate (R-02-INT_RANGE-3) with a 128-bit
				// operand (an `Integral` parameter, a clause's `d.us * n`):
				// at 128 bits, checked (emitWideArith), the consumer
				// binding or comparing its exact value
				return value{reg: l.emitWideArith(x.Op, la, lb), ty: "i128"}
			}
			e.refuse("binary-wide-op")
		}
		r := e.reg()
		e.emit("%s = icmp %s i128 %s, %s", r, intComparePred(x.Op), la, lb)
		return value{reg: r, ty: "i1"}
	}
	cmp := false
	switch x.Op {
	case scan.EQEQ, scan.SLASHEQ, scan.LT, scan.GT, scan.LTEQ, scan.GTEQ:
		cmp = true
	}
	if lt == nil || rt == nil {
		e.refuse("binary-untyped")
	}
	lt, rt = check.AsList(lt), check.AsList(rt) // a String is a List(CodePoint)
	if lt.Kind == check.TkUnion && (x.Op == scan.EQEQ || x.Op == scan.SLASHEQ) {
		// a union's `==`: member and payload (R-05-CONTRACT-3, #277)
		if rt != lt {
			e.refuse("binary-union-mix")
		}
		eq, ok := l.lowerUnionEq(lt, a.reg, b.reg)
		if !ok {
			e.refuse("binary-union-eq")
		}
		if x.Op == scan.SLASHEQ {
			ne := e.reg()
			e.emit("%s = xor i1 %s, true", ne, eq)
			return value{reg: ne, ty: "i1"}
		}
		return value{reg: eq, ty: "i1"}
	}
	if cmp && (lt.Kind == check.TkSequence || lt.Kind == check.TkSet || lt.Kind == check.TkCollection) {
		// a List, Set or Map comparison: the old path's (collCompareV),
		// both operands borrowed
		if rt.Kind != lt.Kind || a.ty != "ptr" || b.ty != "ptr" {
			e.refuse("binary-collection-mix")
		}
		v, ok := l.collCompareV(x.Op, lt, lt, a, b)
		if !ok {
			e.refuse("binary-collection-%v", x.Op)
		}
		return v
	}
	if lt.Kind == check.TkGroup || lt.Kind == check.TkClass {
		if rt != lt && !e.sameObjectType(lt, rt) {
			e.refuse("binary-object-mix")
		}
		var v value
		var ok bool
		switch x.Op {
		case scan.EQEQ:
			v, ok = l.dispatchGroupEq(a, b, lt)
		case scan.SLASHEQ:
			v, ok = l.dispatchGroupNe(a, b, lt)
		case scan.LT:
			v, ok = l.dispatchGroupLt(a, b, lt)
		case scan.GT:
			v, ok = l.dispatchGroupGt(a, b, lt)
		case scan.LTEQ:
			v, ok = l.dispatchGroupLe(a, b, lt)
		case scan.GTEQ:
			v, ok = l.dispatchGroupGe(a, b, lt)
		}
		if !ok {
			e.refuse("binary-object-%v", x.Op)
		}
		return v
	}
	if a.ty == "i1" || b.ty == "i1" {
		if a.ty != b.ty {
			e.refuse("binary-bool-mix")
		}
		r := e.reg()
		switch x.Op {
		case scan.EQEQ:
			e.emit("%s = icmp eq i1 %s, %s", r, a.reg, b.reg)
		case scan.SLASHEQ, scan.KW_XOR:
			e.emit("%s = xor i1 %s, %s", r, a.reg, b.reg)
		default:
			e.refuse("binary-bool-%v", x.Op)
		}
		return value{reg: r, ty: "i1"}
	}
	isByte := func(t *check.TypeInfo) bool { return t != nil && t.Kind == check.TkByte }
	if cmp && x.Op != scan.KW_XOR && ((a.ty == "i8" && b.ty == "i64" && isByte(lt)) || (b.ty == "i8" && a.ty == "i64" && isByte(rt))) {
		// a Byte stored narrow compared with a word integer: both on the
		// word, the Byte zero-extended (§2.8: Byte arithmetic and
		// comparison run on the word)
		a, b = value{reg: coerce(l.b, a, "i64"), ty: "i64"}, value{reg: coerce(l.b, b, "i64"), ty: "i64"}
	}
	if cmp && a.ty == b.ty && isIntType(a.ty) && a.ty != "i128" {
		if lt.Kind == check.TkEnum && x.Op != scan.EQEQ && x.Op != scan.SLASHEQ && !lt.EnumComparable {
			e.refuse("binary-enum-order")
		}
		r := e.reg()
		e.emit("%s = %s %s %s, %s", r, compareOp(x.Op, a.ty), a.ty, a.reg, b.reg)
		return value{reg: r, ty: "i1"}
	}
	if a.ty == "i128" || b.ty == "i128" {
		return e.deltaBinary(x, a, b, lt, rt, cmp)
	}
	if a.ty == "double" || b.ty == "double" {
		if x.Op == scan.STARSTAR && a.ty == "double" && b.ty == "i64" {
			// a real base's integer exponent (R-00-REALPOW-1): the
			// exponent promoted, as lowerBinary's operand unification
			// does; the runtime's power is exact square-and-multiply for
			// an integral exponent
			b = value{reg: coerce(l.b, b, "double"), ty: "double"}
		}
		if a.ty != b.ty {
			e.refuse("binary-%s-%s", a.ty, b.ty)
		}
		if cmp {
			r := e.reg()
			e.emit("%s = %s double %s, %s", r, compareOp(x.Op, "double"), a.reg, b.reg)
			return value{reg: r, ty: "i1"}
		}
		bound := l.cr.TypeOf[x]
		if dst := e.approxBindings[x]; dst != nil {
			bound = dst
		}
		return l.realArithV(x, a, b, bound)
	}
	if a.ty != "i64" || b.ty != "i64" {
		e.refuse("binary-%s-%s", a.ty, b.ty)
	}
	exprTy := l.cr.TypeOf[x]
	switch x.Op {
	case scan.PLUS, scan.MINUS, scan.STAR:
		if exprTy != nil && (exprTy.Kind == check.TkIntegral || exprTy.Kind == check.TkCountable) {
			if !l.provenNoOverflow(x, exprTy.Kind == check.TkCountable) {
				return l.emitOverflowArith(x.Op, a.reg, b.reg, exprTy.Kind == check.TkCountable)
			}
		} else if exprTy == nil || exprTy.HwBits == 0 {
			if _, known := check.IntIntervalOf(l.cr, x); !known && !l.provenNoOverflow(x, false) {
				return l.emitOverflowArith(x.Op, a.reg, b.reg, false)
			}
		}
		r := e.reg()
		op := map[scan.TokenKind]string{scan.PLUS: "add", scan.MINUS: "sub", scan.STAR: "mul"}[x.Op]
		e.emit("%s = %s i64 %s, %s", r, op, a.reg, b.reg)
		if exprTy != nil && exprTy.Kind == check.TkRange && exprTy.HardwareName != "" &&
			exprTy.HwBits > 0 && exprTy.HwBits < 64 {
			// Hardware arithmetic wraps before any surrounding conversion.
			word := e.reg()
			ext := "zext"
			if exprTy.HwSigned {
				ext = "sext"
			}
			e.emit("%s = trunc i64 %s to i%d", word, r, exprTy.HwBits)
			r = e.reg()
			e.emit("%s = %s i%d %s to i64", r, ext, exprTy.HwBits, word)
		}
		return value{reg: r, ty: "i64"}
	case scan.STARSTAR:
		// the exact power of a signed base (lowerBinary's, FX14: the
		// runtime's int_power panicked on a negative base); the worst
		// case fits the word here
		b128, e128 := l.liftI128(a, false), l.liftI128(b, false)
		p := l.emitIntPow(b128, e128)
		if word := l.cr.TypeOf[x.Left]; check.IsFixedHardwareInteger(word) {
			return l.readHardwarePower(p, word, "i64")
		}
		r := e.reg()
		e.emit("%s = trunc i128 %s to i64", r, p)
		return value{reg: r, ty: "i64"}
	}
	e.refuse("binary-op-%v", x.Op)
	return value{}
}

func (e *oirEmitter) stringCompare(op scan.TokenKind, la, lb string) value {
	// a String is a List(CodePoint): List equality and order (seq_eq,
	// seq_lt; R-17-LIST-5/9)
	v, ok := e.l.collCompareV(op, stringTI, stringTI, value{reg: la, ty: "ptr"}, value{reg: lb, ty: "ptr"})
	if !ok {
		e.refuse("string-op")
	}
	return v
}

func (e *oirEmitter) unaryV(x *parse.UnaryExpr, v value, ti *check.TypeInfo) value {
	r := e.reg()
	switch {
	case x.Op == scan.KW_NOT && v.ty == "i1":
		e.emit("%s = xor i1 %s, true", r, v.reg)
		return value{reg: r, ty: "i1"}
	case x.Op == scan.MINUS && v.ty == "i128" && ti != nil && (ti.Kind == check.TkDecimal || !check.IsWord(ti)):
		// (a delta, or a 128-bit integer: exact at 128 bits, checked
		// where it is bound, as lowerUnary negates it)
		e.emit("%s = sub i128 0, %s", r, v.reg)
		return value{reg: r, ty: "i128"}
	case x.Op == scan.MINUS && v.ty == "double":
		e.emit("%s = fneg double %s", r, v.reg)
		e.l.approxNegBindCheck(x, r)
		return value{reg: r, ty: "double"}
	case x.Op == scan.MINUS && v.ty == "i64" && check.IsWord(ti) && e.l.isWideNeg(x):
		// `-a` of a word: its exact value at 128 bits (the word read
		// unsigned), checked against its type (lowerUnary's)
		w := e.reg()
		e.emit("%s = sub i128 0, %s", w, e.l.liftI128(v, true))
		return e.l.narrowWideTo(w, e.l.cr.TypeOf[x])
	case x.Op == scan.MINUS && v.ty == "i64" && !check.IsWord(ti):
		if e.l.isWideNeg(x) {
			// `-a` whose exact value may leave the signed word (`-a` of
			// the smallest 64-bit value): exact at 128 bits, checked
			// against its type (lowerUnary's, FX14)
			w := e.reg()
			e.emit("%s = sub i128 0, %s", w, e.l.liftI128(v, false))
			return e.l.narrowWideTo(w, e.l.cr.TypeOf[x])
		}
		e.emit("%s = sub i64 0, %s", r, v.reg)
		return value{reg: r, ty: "i64"}
	}
	e.refuse("unary-%v-%s", x.Op, v.ty)
	return value{}
}

// concatInPlace: `xs = xs & ys` or `xs = xs & e` on a List of word-slot
// elements, its result rebound to xs, which is dead after the join (D-RC-4,
// as `xs = append(xs, e)`): `isunique(xs) ? extend in place : copy`,
// decided at run time, so n joins cost O(n) in total (R-17-LIST-14, every
// element type of one word, CodePoint included). The OIR's shape: the
// join, the drops of xs and of the other operand's temporary, `own` of
// the result, its move into xs. One element joined at the front,
// `xs = e & xs` (R-17-LIST-11: prepend's), is the same rewrite with xs the
// right operand (prependInPlace, finding #2270).
func (e *oirEmitter) concatInPlace(in *oir.Instr, av, bv value, at, bt *check.TypeInfo) bool {
	b := e.curBlock
	if b == nil || len(in.Args) != 2 || len(in.T) != 1 {
		return false
	}
	ii := -1
	for i, x := range b.Instrs {
		if x == in {
			ii = i
			break
		}
	}
	if ii < 0 {
		return false
	}
	if av.ty != "ptr" {
		return e.prependInPlace(b, ii, in, av, bv, at, bt)
	}
	xs := in.Args[0].V
	lt := check.AsList(at)
	if lt == nil || lt.Kind != check.TkSequence || check.IsBounded(lt) || !wordSlotElem(listElem(lt)) {
		return false
	}
	rt := check.AsList(bt)
	isList := rt != nil && rt.Kind == check.TkSequence && bv.ty == "ptr"
	if !isList && (bv.ty == "ptr" || rt == nil || !wordSlotElem(rt)) {
		return false
	}
	if isList && !wordSlotElem(listElem(rt)) {
		return false
	}
	l := e.l
	if e.f.Vars[xs].Name == "" {
		// `c[k] = c[k] & e`: the element rebuilt from itself (rebind.go,
		// finding #2273)
		rb := e.elemRebindAfter(b, ii, xs, in.T[0])
		if rb == nil || in.Args[1].V == xs {
			return false
		}
		e.elemUpdate(in, xs, rb, lt, func(cur value, inPlace bool) value {
			if !inPlace {
				return e.concatV(cur, bv, at, bt)
			}
			if isList {
				l.emitRTCall("void @brava_rt_seq_extend(ptr %s, ptr %s)", cur.reg, bv.reg)
			} else {
				l.emitRTCall("void @brava_rt_seq_append(ptr %s, i64 %s)", cur.reg, slotEncode(l.b, bv))
			}
			return cur
		})
		return true
	}
	if !e.joinRebind(b, ii, in, xs, in.Args[1].V) {
		return false
	}
	l.ensureStoreHelpers()
	x := e.load(xs)
	u := e.reg()
	e.emit("%s = call i1 @brava_store_unique(ptr %s)", u, x.reg)
	inL, cpL, jn := l.b.FreshLabel("o.joininplace"), l.b.FreshLabel("o.joincopy"), l.b.FreshLabel("o.joined")
	e.emit("br i1 %s, label %%%s, label %%%s", u, inL, cpL)
	l.b.StartBlock(inL)
	if isList {
		l.emitRTCall("void @brava_rt_seq_extend(ptr %s, ptr %s)", x.reg, bv.reg)
	} else {
		l.emitRTCall("void @brava_rt_seq_append(ptr %s, i64 %s)", x.reg, slotEncode(l.b, bv))
	}
	e.emit("br label %%%s", jn)
	l.b.StartBlock(cpL)
	r := e.concatV(av, bv, at, bt)
	e.drop(x, lt)
	e.store(xs, r)
	e.emit("br label %%%s", jn)
	l.b.StartBlock(jn)
	return true
}

// prependInPlace is concatInPlace's `xs = e & xs`: one element of a word
// slot joined at the front of the List xs, the right operand, rebound to
// the join with xs dead after it: in place (seq_prepend_inplace, prepend's
// own kernel) when xs is its value's sole holder, else the copy
// (seq_insert_persistent, concatV's) replacing it (finding #2270).
func (e *oirEmitter) prependInPlace(b *oir.Block, ii int, in *oir.Instr, av, bv value, at, bt *check.TypeInfo) bool {
	xs := in.Args[1].V
	lt := check.AsList(bt)
	if bv.ty != "ptr" || lt == nil || lt.Kind != check.TkSequence || check.IsBounded(lt) ||
		!wordSlotElem(listElem(lt)) || at == nil || !wordSlotElem(at) {
		return false
	}
	l := e.l
	if e.f.Vars[xs].Name == "" {
		// `c[k] = e & c[k]`: the element rebuilt from itself (rebind.go,
		// finding #2273)
		rb := e.elemRebindAfter(b, ii, xs, in.T[0])
		if rb == nil {
			return false
		}
		e.elemUpdate(in, xs, rb, lt, func(cur value, inPlace bool) value {
			if !inPlace {
				return e.concatV(av, cur, at, bt)
			}
			l.ensureExtern("@brava_rt_seq_prepend_inplace")
			e.emit("call void @brava_rt_seq_prepend_inplace(ptr %s, i64 %s)", cur.reg, slotEncode(l.b, av))
			return cur
		})
		return true
	}
	if !e.joinRebind(b, ii, in, xs, in.Args[0].V) {
		return false
	}
	l.ensureStoreHelpers()
	x := e.load(xs)
	u := e.reg()
	e.emit("%s = call i1 @brava_store_unique(ptr %s)", u, x.reg)
	inL, cpL, jn := l.b.FreshLabel("o.joininplace"), l.b.FreshLabel("o.joincopy"), l.b.FreshLabel("o.joined")
	e.emit("br i1 %s, label %%%s, label %%%s", u, inL, cpL)
	l.b.StartBlock(inL)
	l.ensureExtern("@brava_rt_seq_prepend_inplace")
	e.emit("call void @brava_rt_seq_prepend_inplace(ptr %s, i64 %s)", x.reg, slotEncode(l.b, av))
	e.emit("br label %%%s", jn)
	l.b.StartBlock(cpL)
	r := e.concatV(av, x, at, bt)
	e.drop(x, lt)
	e.store(xs, r)
	e.emit("br label %%%s", jn)
	l.b.StartBlock(jn)
	return true
}

// joinRebind finds, after the join in (instruction ii of b), its
// rebinding to xs: the drop of xs's old value, a drop of the other
// operand's temporary, `own` of the result and its move into xs; it marks
// them emitted. False when the shape is another.
func (e *oirEmitter) joinRebind(b *oir.Block, ii int, in *oir.Instr, xs, other int) bool {
	var dropXs, own, mv *oir.Instr
	cur := in.T[0]
	for _, x := range b.Instrs[ii+1:] {
		switch {
		case x.Op == oir.IDrop && len(x.Args) == 1 && x.Args[0].V == xs && dropXs == nil:
			dropXs = x
		case x.Op == oir.IDrop && len(x.Args) == 1 && x.Args[0].V == other:
		case x.Op == oir.IOp && x.What == "own" && len(x.Args) == 1 && x.Args[0].V == cur && own == nil && len(x.T) == 1:
			own, cur = x, x.T[0]
		case x.Op == oir.IMove && len(x.T) == 1 && x.T[0] == xs && len(x.Args) == 1 && x.Args[0].V == cur:
			mv = x
		default:
			return false
		}
		if mv != nil {
			break
		}
	}
	if dropXs == nil || mv == nil {
		return false
	}
	e.skip[dropXs], e.skip[mv] = true, true
	if own != nil {
		e.skip[own] = true
	}
	return true
}

func (e *oirEmitter) concatV(a, b value, at, bt *check.TypeInfo) value {
	// a String is a List(CodePoint) (R-03-STRING-4): `&` is List
	// concatenation (R-17-LIST-6), a List and one element joining on
	// either side (R-17-LIST-11)
	at, bt = check.AsList(at), check.AsList(bt)
	isList := func(t *check.TypeInfo, v value) bool { return t != nil && t.Kind == check.TkSequence && v.ty == "ptr" }
	if isList(at, a) && isList(bt, b) {
		// a List `&` (lowerConcat): a new List, the operands borrowed,
		// each element taking its own reference
		if r, ok := e.l.emitTypedSeqPtr("seq_concat", listElem(at), "ptr "+a.reg, "ptr "+b.reg); ok {
			return value{reg: r, ty: "ptr"}
		}
		r := e.reg()
		e.l.emitRTCallAssign(r, "ptr @brava_rt_seq_concat(ptr %s, ptr %s)", a.reg, b.reg)
		return value{reg: r, ty: "ptr"}
	}
	// a List and one element of a word slot (a String and a CodePoint):
	// the persistent append or prepend, the List borrowed
	elem := func(t *check.TypeInfo, v value) bool { return t != nil && v.ty != "ptr" && wordSlotElem(t) }
	switch {
	case isList(at, a) && elem(bt, b) && wordSlotElem(listElem(at)):
		b = e.bindStoreValue(b, bt, listElem(at), e.llOf(listElem(at)))
		r := e.reg()
		e.l.emitRTCallAssign(r, "ptr @brava_rt_seq_append_persistent(ptr %s, i64 %s)", a.reg, slotEncode(e.l.b, b))
		return value{reg: r, ty: "ptr"}
	case elem(at, a) && isList(bt, b) && wordSlotElem(listElem(bt)):
		a = e.bindStoreValue(a, at, listElem(bt), e.llOf(listElem(bt)))
		r := e.reg()
		e.l.emitRTCallAssign(r, "ptr @brava_rt_seq_insert_persistent(ptr %s, i64 0, i64 %s)", b.reg, slotEncode(e.l.b, a))
		return value{reg: r, ty: "ptr"}
	case elem(at, a) && elem(bt, b) && at.Kind == check.TkChar && bt.Kind == check.TkChar:
		// two code points: the String of both
		r := e.reg()
		e.l.emitSeqNewDesc(r, e.l.collDescriptor(stringTI))
		e.l.emitRTCall("void @brava_rt_seq_append2(ptr %s, i64 %s, i64 %s)", r, slotEncode(e.l.b, a), slotEncode(e.l.b, b))
		return value{reg: r, ty: "ptr"}
	case isList(at, a) && bt != nil && bt.Kind != check.TkSequence:
		// a List and one element of any other type (a group, a class
		// object, an option): `a & e` is `append(a, e)` (finding #2262)
		return e.concatElem(a, b, at, bt, false)
	case isList(bt, b) && at != nil && at.Kind != check.TkSequence:
		// `e & b` is `prepend(b, e)`
		return e.concatElem(b, a, bt, at, true)
	}
	e.refuse("concat-%s-%s", typeName(at), typeName(bt))
	return value{}
}

// concatElem joins the element x (of type xt) to the List xs (of type lt)
// at its end, or at its front when front holds, as the persistent append
// and prepend do (R-17-LIST-11): the List borrowed, the element fitted to
// the List's element type and given a reference of its own for the new
// slot (D-RC-12), dropped again if the join raises (p6Own).
func (e *oirEmitter) concatElem(xs, x value, lt, xt *check.TypeInfo, front bool) value {
	et := setElemType(lt)
	if et == nil || e.llOf(et) == "" {
		e.refuse("concat-elem-%s", typeName(lt))
	}
	ev := e.bindStoreValue(x, xt, et, e.llOf(et))
	if ev.ty != e.llOf(et) {
		e.refuse("concat-elem-%s-%s", typeName(xt), typeName(et))
	}
	e.dup(ev, et)
	e.p6Own(func() { e.drop(ev, et) })
	defer e.p6OwnEnd()
	slot := slotEncode(e.l.b, ev)
	r := e.reg()
	if front {
		e.l.emitRTCallAssign(r, "ptr @brava_rt_seq_insert_persistent(ptr %s, i64 0, i64 %s)", xs.reg, slot)
	} else {
		e.l.emitRTCallAssign(r, "ptr @brava_rt_seq_append_persistent(ptr %s, i64 %s)", xs.reg, slot)
	}
	return value{reg: r, ty: "ptr"}
}

// format is an f-string: its literal segments and its interpolated
// values, each shown as f-strings show it (formatValue), concatenated.
func (e *oirEmitter) format(in *oir.Instr) {
	x := in.Src.(*parse.StringLiteral)
	l := e.l
	if !check.FmtInterpolates(x) {
		var sb strings.Builder
		for _, p := range x.Parts {
			sb.WriteString(p.Text)
		}
		e.store(in.T[0], l.staticString(sb.String()))
		return
	}
	// A single piece is formatted directly. Two String pieces use
	// seq_concat. Otherwise determine the exact capacity before making
	// the result. Integer pieces are measured without a String and
	// real pieces use the existing ASCII writer with frame scratch.
	// Other formatted pieces keep their owned Strings until copied.
	pieces := 0
	for _, p := range x.Parts {
		if p.IsExpr || p.Text != "" {
			pieces++
		}
	}
	type fpiece struct {
		reg      string // String pointer, integer, or ASCII buffer pointer
		isInt    bool
		asciiLen string // byte count returned by a numeric writer
		lit      int64  // literal length in code points (-1: read at run time)
	}
	var held []fpiece
	hasDirect := false
	owned := 0
	ai := 0
	for _, p := range x.Parts {
		if p.IsExpr {
			if ai >= len(in.Args) {
				e.refuse("format-args")
			}
			v := in.Args[ai].V
			ai++
			pv, ti := e.formatPrep(v, p.Expr)
			if reg, ok := e.l.intPieceReg(ti, pv); ok && pieces >= 2 {
				held = append(held, fpiece{reg: reg, isInt: true})
				hasDirect = true
				continue
			}
			if pieces >= 2 && pv.ty == "double" && ti != nil && ti.Kind == check.TkReal {
				// Real formatting shares the same Ryū ASCII kernel as
				// standalone String formatting and panic images.
				writer := "@brava_rt_real_write"
				if check.IsSingle(ti) {
					writer = "@brava_rt_real32_write"
				}
				scratch := e.p6EntryAlloca("[128 x i8]") // Runtime.RYU_SCRATCH
				n := e.reg()
				l.emitRTCallAssign(n, "i64 %s(double %s, ptr %s)", writer, pv.reg, scratch)
				held = append(held, fpiece{reg: scratch, asciiLen: n})
				hasDirect = true
				continue
			}
			if pieces >= 2 && pv.ty == "i128" && isExactReal(ti) && ti.DecScale == 0 &&
				ti.ExactLow != nil && ti.ExactHigh != nil {
				// A bound delta value fits the integer writer when its declared
				// limits fit i64. Exact arithmetic intermediates keep their width.
				if _, bound := p.Expr.(*parse.IdentExpr); bound {
					lo, hi := ti.DecimalUnits()
					if lo.IsInt64() && hi.IsInt64() {
						reg := e.reg()
						e.emit("%s = trunc i128 %s to i64", reg, pv.reg)
						held = append(held, fpiece{reg: reg, isInt: true}, fpiece{reg: l.staticString(".0").reg, lit: 2})
						hasDirect = true
						continue
					}
				}
			}
			if pieces >= 2 && pv.ty == "i128" && !isExactReal(ti) && (check.IsWideUnsigned(ti) || l.regUnsigned(pv.reg)) {
				scratch := e.p6EntryAlloca("[48 x i8]")
				reg, n := l.uwideWrite(pv.reg, scratch)
				held = append(held, fpiece{reg: reg, asciiLen: n})
				hasDirect = true
				continue
			}
			if pieces >= 2 && pv.ty == "i128" && check.IsWide(ti) && !check.IsWideUnsigned(ti) && !l.regUnsigned(pv.reg) {
				scratch := e.p6EntryAlloca("[48 x i8]")
				reg, n := l.wideWrite(pv.reg, scratch)
				held = append(held, fpiece{reg: reg, asciiLen: n})
				hasDirect = true
				continue
			}
			if pieces >= 2 && pv.ty == "i128" && isExactReal(ti) && ti.DecScale > 0 {
				scratch := e.p6EntryAlloca("[80 x i8]")
				reg, n := l.decWideWrite(pv.reg, int64(ti.DecScale), scratch)
				held = append(held, fpiece{reg: reg, asciiLen: n})
				hasDirect = true
				continue
			}
			reg := l.formatValue(p.Expr, ti, pv).reg
			held = append(held, fpiece{reg: reg, lit: -1})
			e.p6Own(func() { l.dropString(reg) })
			owned++
		} else if p.Text != "" {
			held = append(held, fpiece{reg: l.staticString(p.Text).reg, lit: int64(utf8.RuneCountInString(p.Text))})
		}
	}
	if ai != len(in.Args) {
		e.refuse("format-arity")
	}
	acc := ""
	if pieces > 2 || hasDirect {
		var constLen int64
		total := ""
		add := func(n string) {
			if total == "" {
				total = n
				return
			}
			sum := e.reg()
			e.emit("%s = add i64 %s, %s", sum, total, n)
			total = sum
		}
		for _, h := range held {
			switch {
			case h.isInt:
				n := e.reg()
				l.emitRTCallAssign(n, "i64 @brava_rt_int_text_length(i64 %s)", h.reg)
				add(n)
			case h.asciiLen != "":
				add(h.asciiLen)
			case h.lit >= 0:
				constLen += h.lit
			default:
				n := l.seqCount(h.reg)
				add(n)
			}
		}
		if total == "" {
			total = strconv.FormatInt(constLen, 10)
		} else if constLen > 0 {
			add(strconv.FormatInt(constLen, 10))
		}
		acc = e.reg()
		desc := fmt.Sprint(storeKindCollection)
		if d := l.collDescriptor(stringTI); d != "" {
			desc = "ptrtoint (ptr " + d + " to i64)"
		}
		l.emitRTCallAssign(acc, "ptr @brava_rt_seq_new_cap(i64 %s, i64 %s)", desc, total)
		accReg := acc
		e.p6Own(func() { l.dropString(accReg) })
		for _, h := range held {
			switch {
			case h.isInt:
				l.emitRTCall("void @brava_rt_seq_append_int(ptr %s, i64 %s)", acc, h.reg)
			case h.asciiLen != "":
				l.emitRTCall("void @brava_rt_seq_append_ascii(ptr %s, ptr %s, i64 %s)", acc, h.reg, h.asciiLen)
			default:
				l.emitRTCall("void @brava_rt_seq_extend(ptr %s, ptr %s)", acc, h.reg)
			}
		}
		for _, h := range held {
			if !h.isInt && h.asciiLen == "" && h.lit < 0 {
				l.dropString(h.reg)
			}
		}
		e.p6OwnEnd()
	} else {
		for _, h := range held {
			if acc == "" {
				acc = h.reg
			} else {
				acc = l.concatOwned(acc, h.reg)
			}
		}
	}
	for range owned {
		e.p6OwnEnd()
	}
	if acc == "" {
		acc = l.staticString("").reg
	}
	e.store(in.T[0], value{reg: acc, ty: "ptr"})
}

// intPieceReg reports whether an f-string piece of type ti held as pv is
// shown as a plain decimal integer (what toStringCall makes of an i64, i32
// or i8 register: not a code point, an enumeration, an unsigned word or a
// wide range), and its value as the i64 register int_to_string takes.
func (l *lowerer) intPieceReg(ti *check.TypeInfo, pv value) (string, bool) {
	if ti == nil {
		return "", false
	}
	switch ti.Kind {
	case check.TkRange, check.TkByte, check.TkIntegral, check.TkCountable:
	default:
		return "", false
	}
	if check.IsWord(ti) || check.IsWide(ti) {
		return "", false
	}
	switch pv.ty {
	case "i64":
		return pv.reg, true
	case "i8", "i32":
		ext := "zext"
		if signedNarrowType(ti) {
			ext = "sext"
		}
		w := l.b.FreshReg()
		l.b.Emit("%s = %s %s %s to i64", w, ext, pv.ty, pv.reg)
		return w, true
	}
	return "", false
}

// ---- integers at 128 bits (R-02-INT_RANGE-3, findings #453/#514) ------------

type wideRole int

const (
	wideNone   wideRole = iota
	wideInner           // an operand of 128-bit arithmetic: exact, unchecked
	wideKeep            // a 128-bit result kept as it is (a wide operand, or bound to a wide slot)
	wideNarrow          // a 128-bit result narrowed back to its type (narrowWideTo)
	wideCmp             // a comparison of two operands evaluated at 128 bits (lowerWordCompare)
)

// realTI is a binary64 real with no range of its own.
var realTI = &check.TypeInfo{Kind: check.TkReal}

// wideTI is the type of a 128-bit intermediate: the signed 128-bit word.
var wideTI = func() *check.TypeInfo {
	lo := new(big.Int).Neg(new(big.Int).Lsh(big.NewInt(1), 127))
	hi := new(big.Int).Sub(new(big.Int).Lsh(big.NewInt(1), 127), big.NewInt(1))
	return &check.TypeInfo{Kind: check.TkIntegral, HwBits: 128, HwSigned: true, WideLow: lo, WideHigh: hi}
}()

// uwideTI is the type of a static value past the signed 128-bit word,
// inside the unsigned one (#722): its i128 bits read unsigned.
var uwideTI = func() *check.TypeInfo {
	hi := new(big.Int).Sub(new(big.Int).Lsh(big.NewInt(1), 128), big.NewInt(1))
	return &check.TypeInfo{Kind: check.TkIntegral, HwBits: 128, HwSigned: false, WideLow: big.NewInt(0), WideHigh: hi}
}()

// wideNodes marks, as lowerBinary decides it, the integer expressions of
// the function evaluated at 128 bits: arithmetic with a wide operand,
// arithmetic bound to a wide slot, arithmetic whose worst case needs more
// than 64 bits, and a comparison with such an operand; lowerWide's
// recursion gives their operands the same evaluation (a static operand
// its exact immediate). A reading past the signed 128-bit word or of an
// unsigned 64-bit word (#722, #506) is not carried yet.
func (e *oirEmitter) wideNodes() {
	l := e.l
	e.wide = map[*parse.BinaryExpr]wideRole{}
	e.wideConst = map[*parse.BinaryExpr]string{}
	e.wideCalls = map[*parse.CallExpr]bool{}
	// uOK: an unsigned-reading node whose evaluation carries its reading
	// (a classified arithmetic node, wideBinary's mixed form)
	uOK := map[parse.Expr]bool{}
	var mark func(c parse.Expr)
	mark = func(c parse.Expr) {
		if l.exprReadsUnsigned(c) && !uOK[c] {
			// past the signed 128-bit word (#722): carried for a value of
			// an unsigned 128-bit type and for an arithmetic intermediate
			// (its variable is typed the unsigned 128-bit word, uwideTI:
			// its reading travels with that type); any other operand
			// reading unsigned only by its worst case is not
			if _, arith := check.IsIntArith(c); !arith && !check.IsWideUnsigned(l.cr.TypeOf[c]) {
				e.refuse("wide-unsigned")
			}
		}
		if _, ok := staticI128Imm(l, c); ok {
			// a static value, exact: every arithmetic node of it too (its
			// own instructions would compute it on the word)
			var static func(c parse.Expr)
			static = func(c parse.Expr) {
				bx, isBin := c.(*parse.BinaryExpr)
				if !isBin {
					return
				}
				k, ok := staticI128Imm(l, bx)
				if !ok {
					e.refuse("wide-static")
				}
				e.wideConst[bx] = k
				static(bx.Left)
				static(bx.Right)
			}
			static(c)
			return
		}
		b, ok := check.IsIntArith(c)
		if !ok {
			return
		}
		if _, known := check.IntIntervalOf(l.cr, c); !known && !l.hasWideOperand(c) {
			return // evaluated on its own (lowerExprV), then extended
		}
		if e.wide[b] == wideNone {
			e.wide[b] = wideInner
		}
		mark(b.Left)
		mark(b.Right)
	}
	convs := map[*parse.CallExpr]bool{}
	for _, b := range e.f.Blocks {
		for _, in := range b.Instrs {
			if c, ok := in.Src.(*parse.CallExpr); ok && in.What == "convert" && len(c.Args) == 1 {
				convs[c] = true
			}
		}
	}
	oir.Walk(e.fd, func(n parse.Node) bool {
		if c, ok := n.(*parse.CallExpr); ok && convs[c] {
			// a conversion checked at 128 bits (wideConversion): its
			// operand's arithmetic too (lowerTypeConversion's lowerWide)
			if ti := e.exprTI(c); ti != nil {
				if _, _, wide := l.wideConversion(c, ti); wide {
					// (an operand reading unsigned: mark judges it, a
					// value of an unsigned 128-bit type checked by its
					// reading, wideConversionV's emitI128BoundCheck)
					mark(c.Args[0].Value)
				}
			}
			return true
		}
		if sl, ok := n.(*parse.StringLiteral); ok {
			// an interpolation of integer arithmetic formats its exact
			// value (R-02-ARITH-5, #953: exactWordArith; FX14: a signed
			// range's too, as the old path's lowerWide), not the word's
			for _, p := range sl.Parts {
				x, isBin := p.Expr.(*parse.BinaryExpr)
				if !p.IsExpr || !isBin || e.wide[x] != wideNone {
					continue
				}
				if _, arith := check.IsIntArith(x); !l.isWideInt(x) && !(arith && (l.isWordExpr(x.Left) || l.isWordExpr(x.Right))) {
					continue // (word arithmetic is evaluated at 128 bits, below)
				}
				if iv, ok := check.IntIntervalOf(l.cr, x); ok && check.IsWord(l.cr.TypeOf[x]) && iv.Lo.Sign() >= 0 && iv.Hi.Cmp(maxU64) <= 0 {
					// it stays inside the word: evaluated at 128 bits (each
					// word operand read unsigned) and brought back to the
					// word, printed by the word's reading
					mark(x)
					e.wide[x] = wideNarrow
					continue
				}
				// (an intermediate reading unsigned is typed the unsigned
				// 128-bit word and printed by that reading, formatValue)
				mark(x)
				e.wide[x] = wideKeep
			}
			return true
		}
		if c, ok := n.(*parse.CallExpr); ok && l.wideQuotient(c) {
			// Math.quotient / remainder at 128 bits: its operands too
			// (lowerMathIntegerCall's lowerWide)
			// (an operand reading unsigned: its variable's type reads it,
			// wideOperand's load marks the register, wideQuotientV
			// evaluates at 136 bits by each reading)
			for _, o := range []parse.Expr{c.Args[0].Value, c.Args[1].Value} {
				if _, arith := check.IsIntArith(o); l.exprReadsUnsigned(o) && !arith && !check.IsWideUnsigned(l.cr.TypeOf[o]) {
					e.refuse("wide-unsigned")
				}
			}
			e.wideCalls[c] = true
			mark(c.Args[0].Value)
			mark(c.Args[1].Value)
			return true
		}
		x, ok := n.(*parse.BinaryExpr)
		if ok && x.Op == scan.KW_IN {
			// `v in r` whose v is integer arithmetic past the word (a word
			// difference, R-02-ARITH-5 #953): v is evaluated exactly at
			// 128 bits and tested there (lowerBinary's inTestsExactly)
			if lb, isBin := x.Left.(*parse.BinaryExpr); isBin && e.wide[lb] == wideNone && l.inTestsExactly(x.Left) {
				if _, arith := check.IsIntArith(lb); arith {
					mark(lb)
					e.wide[lb] = wideKeep
				}
			}
			return true
		}
		if !ok {
			return true
		}
		if _, c := e.wideConst[x]; c || e.wide[x] != wideNone {
			return true // an operand of an enclosing 128-bit evaluation
		}
		if l.isStaticBeyondI64(x) {
			mark(x) // a static value past the word: its exact immediate
			return true
		}
		role := wideNone
		switch {
		case isIntCompare(x.Op) && (l.exprReadsUnsigned(x.Left) || l.exprReadsUnsigned(x.Right)):
			// an unsigned 128-bit value compared (#722): both operands
			// at 136 bits, each by its reading (wideBinary); an operand
			// that reads unsigned only by its worst case (an intermediate
			// past the signed word) is not carried
			for _, o := range []parse.Expr{x.Left, x.Right} {
				if _, arith := check.IsIntArith(o); l.exprReadsUnsigned(o) && !arith && !check.IsWideUnsigned(l.cr.TypeOf[o]) {
					e.refuse("wide-unsigned")
				}
			}
			e.wide[x] = wideCmp
			mark(x.Left)
			mark(x.Right)
			return true
		case l.hasWideOperand(x):
			role = wideKeep
		case l.cr.WideBinds[x] != nil && (check.IsWide(l.cr.WideBinds[x]) || check.IsWord(l.cr.TypeOf[x])) && l.isWideInt(x):
			role = wideKeep
		case l.isWideInt(x):
			role = wideNarrow
		case isArithOp(x.Op) && (l.isWordExpr(x.Left) || l.isWordExpr(x.Right)) && !l.exprReadsUnsigned(x):
			// word arithmetic whose worst case stays in the signed word
			// (`a ** 0` of a Word64): at 128 bits, the word read
			// unsigned, brought back to its type (lowerWordArith)
			role = wideNarrow
		case isIntCompare(x.Op) && (l.isWideInt(x.Left) || l.isWideInt(x.Right) || l.isWordExpr(x.Left) || l.isWordExpr(x.Right)):
			e.wide[x] = wideCmp
			mark(x.Left)
			mark(x.Right)
			return true
		}
		if role == wideNone {
			return true
		}
		if l.exprReadsUnsigned(x) || l.exprReadsUnsigned(x.Left) || l.exprReadsUnsigned(x.Right) {
			// arithmetic over an unsigned 128-bit reading (#722): each
			// operand that reads unsigned must be a value of an unsigned
			// 128-bit type (its reading travels with its type), and a
			// result that reads unsigned must be bound where it is made
			// (wideNarrow) or be of such a type; an intermediate reading
			// unsigned by its worst case alone is not carried
			for _, o := range []parse.Expr{x.Left, x.Right} {
				if _, arith := check.IsIntArith(o); l.exprReadsUnsigned(o) && !arith && !check.IsWideUnsigned(l.cr.TypeOf[o]) {
					e.refuse("wide-unsigned")
				}
			}
			if x.Op != scan.PLUS && x.Op != scan.MINUS && x.Op != scan.STAR && x.Op != scan.STARSTAR {
				e.refuse("wide-unsigned")
			}
			uOK[x] = true
		}
		mark(x)
		e.wide[x] = role
		return true
	})
}

// sameElemType reports two element types that are one type (the same
// named type, or the same built-in kind with the same bounds).
func sameElemType(l *lowerer, a, b *check.TypeInfo) bool {
	if a == nil || b == nil {
		return false
	}
	return a == b || (a.Kind == b.Kind && check.DisplayName(l.cr, a) == check.DisplayName(l.cr, b) && ir.LLVMType(a) == ir.LLVMType(b))
}

// staticI128Imm is staticI128 without emitting anything (wideNodes runs
// before the function's code): a static value past the signed 128-bit
// word, inside the unsigned one, is its 128 bits as the signed immediate
// that holds them; its variable is typed the unsigned 128-bit word
// (uwideTI) and read by that type (#722).
func staticI128Imm(l *lowerer, x parse.Expr) (string, bool) {
	iv, ok := check.IntIntervalOf(l.cr, x)
	if !ok || iv.Runtime || iv.Lo.Cmp(iv.Hi) != 0 {
		return "", false
	}
	if iv.Lo.Sign() > 0 && iv.Lo.BitLen() == 128 {
		return new(big.Int).Sub(iv.Lo, twoP128).String(), true
	}
	return l.staticI128(x)
}

// readsWideUnsigned: the variable v holds an unsigned 128-bit value
// (check.IsWideUnsigned; an `@T` of one, unwrapped where it is read), its
// i128 read unsigned (wide_unsigned.go, #722).
func (e *oirEmitter) readsWideUnsigned(v int) bool {
	ti := e.ti[v]
	if ti != nil && ti.Kind == check.TkRef {
		ti = ti.Elem
	}
	return check.IsWideUnsigned(ti)
}

// wideOperand is the value of v at 128 bits: as it is when it is held
// there, else extended by its reading (lowerWide's liftI128).
func (e *oirEmitter) wideOperand(v int) string {
	x, ti := e.plain(v)
	if ti != nil && ti.Kind == check.TkDecimal {
		e.refuse("wide-delta")
	}
	if !isIntType(x.ty) {
		e.refuse("wide-operand-%s", x.ty)
	}
	return e.l.liftI128(x, check.IsWord(ti) || isHwUint64(ti)) // a word (#506) or a Hardware.Uint64 reads unsigned
}

// wideBinary is x evaluated at 128 bits (lowerWide, lowerBinary): `+ - *`
// overflow-checked at the edge of the 128-bit word; a narrowed result
// brought back to its type with a RangeOverflow check (narrowWideTo); a
// comparison of the two exact values.
func (e *oirEmitter) wideBinary(x *parse.BinaryExpr, role wideRole, a, b int) value {
	l := e.l
	av, bv := e.wideOperand(a), e.wideOperand(b)
	if role == wideCmp && (e.readsWideUnsigned(a) || e.readsWideUnsigned(b)) {
		// an unsigned 128-bit operand (#722): both at 136 bits, each
		// extended by its own reading, compared signed there
		_, at := e.plain(a)
		_, bt := e.plain(b)
		x1 := l.ext136(av, e.readsWideUnsigned(a) || check.IsWord(at) || unsignedNarrow(at))
		x2 := l.ext136(bv, e.readsWideUnsigned(b) || check.IsWord(bt) || unsignedNarrow(bt))
		r := e.reg()
		e.emit("%s = icmp %s i136 %s, %s", r, intComparePred(x.Op), x1, x2)
		return value{reg: r, ty: "i1"}
	}
	if role == wideCmp {
		r := e.reg()
		e.emit("%s = icmp %s i128 %s, %s", r, intComparePred(x.Op), av, bv)
		return value{reg: r, ty: "i1"}
	}
	if word := l.cr.TypeOf[x.Left]; x.Op == scan.STARSTAR && check.IsFixedHardwareInteger(word) {
		target := "i128"
		if role == wideNarrow {
			target = "i64"
		}
		return l.readHardwarePower(l.emitIntPow(av, bv), word, target)
	}
	if ua, ub, ur := e.readsWideUnsigned(a), e.readsWideUnsigned(b), l.exprReadsUnsigned(x); ua || ub || ur {
		// an unsigned 128-bit reading (#722): the old path's mixed
		// evaluation at 136 / 272 bits, each operand by its reading, the
		// result brought back to its own (RangeOverflow past it)
		_, at := e.plain(a)
		_, bt := e.plain(b)
		ua = ua || check.IsWord(at)
		ub = ub || check.IsWord(bt)
		r := l.emitWideArithMixed(x.Op, av, ua, bv, ub, ur)
		if role == wideNarrow {
			return l.narrowWideToProven(r, l.cr.TypeOf[x], x)
		}
		return value{reg: r, ty: "i128"}
	}
	var r string
	switch x.Op {
	case scan.PLUS, scan.MINUS, scan.STAR:
		r = l.emitWideArith(x.Op, av, bv)
	case scan.STARSTAR:
		// the exact power at 128 bits (lowerWide's emitIntPow: the
		// ceiling makes the exact value fit; a negative run-time
		// exponent raises RangeOverflow, R-00-REALPOW-1)
		r = l.emitIntPow(av, bv)
	default:
		e.refuse("wide-op-%v", x.Op)
	}
	if role == wideNarrow {
		return l.narrowWideToProven(r, l.cr.TypeOf[x], x)
	}
	return value{reg: r, ty: "i128"}
}

// clauseWide reports a clause's integer operation that binaryV does not
// carry on the word (a wide result or operand, a word operand).
func (e *oirEmitter) clauseWide(x *parse.BinaryExpr) bool {
	l := e.l
	if x.Op == scan.KW_IN || x.Op == scan.KW_AND || x.Op == scan.KW_OR {
		return false
	}
	if !l.hasWideOperand(x) && !l.isWideInt(x) && !l.isWordExpr(x.Left) && !l.isWordExpr(x.Right) &&
		!l.exprReadsUnsigned(x.Left) && !l.exprReadsUnsigned(x.Right) {
		return false
	}
	if l.exprReadsUnsigned(x) || l.exprReadsUnsigned(x.Left) || l.exprReadsUnsigned(x.Right) {
		e.refuse("wide-unsigned") // past the signed 128-bit word (#722)
	}
	if isIntCompare(x.Op) {
		return l.isIntegerExpr(x.Left) && l.isIntegerExpr(x.Right)
	}
	_, arith := check.IsIntArith(x)
	return arith
}

// clauseI128 is the clause operand x at 128 bits, lowerWide's
// evaluation: a static value as its exact immediate, integer `+ - *`
// recursively, any other operand at its own width extended by its
// reading (a word zero-extended).
func (e *oirEmitter) clauseI128(x parse.Expr) string {
	l := e.l
	if l.exprReadsUnsigned(x) {
		e.refuse("wide-unsigned")
	}
	if k, ok := l.staticI128(x); ok {
		return k
	}
	if b, ok := check.IsIntArith(x); ok {
		if _, known := check.IntIntervalOf(l.cr, x); known || l.hasWideOperand(x) {
			return l.emitWideArith(b.Op, e.clauseI128(b.Left), e.clauseI128(b.Right))
		}
	}
	v, ti := e.clause(x)
	if ti != nil && ti.Kind == check.TkDecimal || !isIntType(v.ty) {
		e.refuse("clause-wide-operand-%s", v.ty)
	}
	return l.liftI128(v, l.isWordExpr(x))
}

// callInd is a call through a function value (callThroughFnValue): its
// arguments fitted to the function type's ABI (an `Integral` is the
// 128-bit word, fnABIType, #721), borrowed; its result owned.
func (e *oirEmitter) callInd(in *oir.Instr) {
	l := e.l
	call := in.Src.(*parse.CallExpr)
	fv := in.Args[0].V
	ft := e.ti[fv]
	if ft == nil || ft.Kind != check.TkFunc || len(in.Pos) != len(ft.Params) || len(call.Args) != len(ft.Params) {
		e.refuse("call-ind-arity")
	}
	for _, a := range call.Args {
		if a.KeyExpr != nil || a.Name.Name != "" || a.From || a.Mutable {
			e.refuse("call-arg-form")
		}
	}
	var args []value
	for i, v := range in.Pos {
		pt := ft.Params[i]
		if v < 0 || e.llOf(pt) == "" {
			e.refuse("call-ind-param")
		}
		e.iterableArg(pt, v)
		arg := e.load(v)
		e.checkDebugScalarBinding(v, arg, pt)
		args = append(args, e.fit(arg, e.ti[v], pt, fnABIType(pt)))
	}
	retTy, _ := funcTypeLLVM(ft)
	clo := e.load(fv)
	r := l.callClosure(clo.reg, retTy, args)
	if len(in.T) == 0 {
		if retTy != "void" && len(ft.Returns) == 1 {
			e.drop(r, ft.Returns[0]) // a result no one reads
		}
		return
	}
	t := in.T[0]
	if r.ty != e.ll[t] {
		r = e.fit(r, ft.Returns[0], e.ti[t], e.ll[t]) // an `Integral` result at 128 bits
	}
	e.store(t, r)
}

// codeCall is `T'code(n)` (R-02-GLYPH, #431): a static member of a glyph
// type, or at run time the `@CodePoint` of n (lowerCodeCall's operation,
// codePointOfV).
func (e *oirEmitter) codeCall(in *oir.Instr, call *parse.CallExpr) {
	l := e.l
	res := l.cr.TypeOf[call]
	if res == nil || len(call.Args) != 1 || len(in.T) != 1 || len(in.Pos) != 1 {
		e.refuse("code-form")
	}
	if res.Kind != check.TkRef {
		n, ok := staticIntExpr(call.Args[0].Value)
		if !ok {
			e.refuse("code-static")
		}
		r := fmt.Sprintf("%d", n)
		if res.Kind == check.TkEnum {
			r = fmt.Sprintf("%d", check.CodeOrdinal(res, n))
		}
		if e.ll[in.T[0]] != ir.LLVMType(res) {
			e.refuse("code-type")
		}
		e.store(in.T[0], value{reg: r, ty: e.ll[in.T[0]]})
		return
	}
	n, nt := e.plain(in.Pos[0])
	if n.ty != "i64" || nt == nil || e.ll[in.T[0]] != ir.LLVMType(res) {
		e.refuse("code-arg")
	}
	e.store(in.T[0], l.codePointOfV(res, n.reg))
}

// formatPiece is the text of the value v of the expression x, as an
// f-string inserts it for `{x}` and `to_string(x)` returns it (R-03-FSTR-2):
// the old path's formatValue, a narrowed `@T` read as its payload.
func (e *oirEmitter) formatPiece(x parse.Expr, v int) value {
	pv, ti := e.formatPrep(v, x)
	return e.l.formatValue(x, ti, pv)
}

// formatPrep loads the value of an f-string piece and the type it is shown
// as (an optional read after its `?` guard is its payload), refusing the
// shapes the OIR path does not show.
func (e *oirEmitter) formatPrep(v int, x parse.Expr) (value, *check.TypeInfo) {
	ti := e.ti[v]
	if hwU64(ti) {
		e.refuse("format-hw-unsigned64")
	}
	pv := e.load(v)
	if ti != nil && ti.Kind == check.TkRef {
		id, ok := x.(*parse.IdentExpr)
		if !ok {
			e.refuse("format-optional")
		}
		if _, narrowed := e.l.cr.NarrowedReads[id]; !narrowed {
			e.refuse("format-optional")
		}
		pv, ti = e.unwrapOpt(pv), ti.Elem
	}
	switch pv.ty {
	case "i64", "i1", "i8", "i32", "double":
	case ir.RangeRep64, ir.RangeRepWide:
		if !e.isRangeVal(ti) {
			e.refuse("format-%s", typeName(ti))
		}
		return pv, ti // `lo..hi` (FX2: formatValue shows the bounds)
	case "i128":
		// (an unsigned 128-bit value prints by its reading: formatValue
		// reads its type, #722)
		if ti.Kind != check.TkDecimal && !check.IsWide(ti) {
			e.refuse("format-wide")
		}
	case "ptr":
		// (a String, a List of code points, R-02-SUBSET-3 and
		// R-03-STRING-4: its own text; the List only read)
		if ti.Kind != check.TkGroup && ti.Kind != check.TkClass && !check.IsCodePointList(check.AsList(ti)) {
			e.refuse("format-%s", typeName(ti))
		}
	default:
		e.refuse("format-%s", typeName(ti))
	}
	return pv, ti
}

// compound is `x op= e` (R-01-OP_COMPOUND-6, `x = x op (e)`): the
// operator's computation (compoundOp, stmt_support.go), the binding that
// follows checks the result.
func (e *oirEmitter) compound(in *oir.Instr) {
	st := in.Src.(*parse.CompoundAssignStmt)
	a, b := in.Args[0].V, in.Args[1].V
	av := e.load(a)
	bv, bt := e.plain(b)
	lt := e.ti[a]
	if st.Op == scan.AMP_EQ {
		e.store(in.T[0], e.concatV(av, bv, lt, bt))
		return
	}
	if av.ty == "double" && bv.ty == "double" {
		op := compoundFloatOp(st.Op)
		if op == "" || st.Op == scan.STARSTAR_EQ {
			e.refuse("compound-real-op")
		}
		r := e.reg()
		e.emit("%s = %s double %s, %s", r, op, av.reg, bv.reg)
		if check.IsSingle(lt) {
			r = e.l.roundSingle(r) // binary32 (finding #606)
		}
		if check.IsApproximate(lt) {
			e.l.emitApproxResultChecks(r, lt)
		}
		e.store(in.T[0], value{reg: r, ty: "double"})
		return
	}
	if av.ty != "i64" || bv.ty != "i64" || check.IsWord(lt) || check.IsWord(bt) {
		e.refuse("compound-%s", av.ty)
	}
	op := compoundArithOp(st.Op)
	if op == 0 || st.Op == scan.STARSTAR_EQ || st.Op == scan.SLASH_EQ {
		e.refuse("compound-op")
	}
	if lt.Kind == check.TkIntegral || lt.Kind == check.TkCountable {
		e.store(in.T[0], e.l.emitOverflowArith(op, av.reg, bv.reg, lt.Kind == check.TkCountable))
		return
	}
	if _, _, ok := boundsOf(lt); !ok {
		e.refuse("compound-unbounded")
	}
	r := e.reg()
	e.emit("%s = %s i64 %s, %s", r, compoundOp(st.Op), av.reg, bv.reg)
	e.store(in.T[0], value{reg: r, ty: "i64"})
}

// ---- calls -------------------------------------------------------------------

// calleeSymOf is the symbol a call invokes, when the checker resolved one.
func (l *lowerer) calleeSymOf(call *parse.CallExpr) *check.Symbol {
	if s := l.cr.Overload[call]; s != nil {
		return s
	}
	if s := l.cr.MethodOverload[call]; s != nil {
		return s
	}
	switch fn := call.Func.(type) {
	case *parse.IdentExpr:
		return l.cr.Refs[fn]
	case *parse.MemberExpr:
		if id, ok := fn.Object.(*parse.IdentExpr); ok {
			if ps := l.cr.Refs[id]; ps != nil && (ps.Kind == check.SymPackage || ps.Kind == check.SymGateway) && ps.Members != nil {
				if syms := ps.Members.Symbols[fn.Member.Name]; len(syms) == 1 {
					return syms[0]
				}
			}
		}
	}
	return nil
}

// emitForeignMethod emits the method-form call `v.f(args)` of a used
// package's function, the receiver first: the callee the OIR builder resolved
// from the checker's ForeignMethods / CoreMethodOverload (calleeSym), so the
// owned-parameter convention the OIR describes applies (R-17-PARSE-24).
func (e *oirEmitter) emitForeignMethod(in *oir.Instr, call *parse.CallExpr, fd *parse.FunctionDecl, ptypes []*check.TypeInfo, rt *check.TypeInfo, name string, fsym *check.Symbol) {
	e.emitCall(in, call, fd, ptypes, rt, name, fsym, append([]int{in.Args[0].V}, in.Pos...))
}

// emitGatewayExtern emits the call of a gateway's `is external` binding
// (gatewayExternCall) at the Brava widths; a binding of a runtime accessor of
// a layout the compiler builds is read inline, never called.
func (e *oirEmitter) emitGatewayExtern(in *oir.Instr, ps []*check.TypeInfo, rt *check.TypeInfo, callee string) {
	var args []string
	for i, v := range in.Pos {
		pt := ir.LLVMType(ps[i])
		x := e.fit(e.load(v), e.ti[v], ps[i], pt)
		args = append(args, pt+" "+x.reg)
	}
	rll := ir.LLVMType(rt)
	if rt.Kind == check.TkUnit || rll == "void" {
		if len(in.T) != 0 && !(len(in.T) == 1 && e.ti[in.T[0]] != nil && e.ti[in.T[0]].Kind == check.TkUnit) {
			e.refuse("gateway-results")
		}
		if e.inlineGatewayAccessor(callee, args) {
			return // (a layout the compiler builds: read inline, never a runtime call)
		}
		e.emit("call void %s(%s)", callee, strings.Join(args, ", "))
		return
	}
	if len(in.T) != 1 {
		e.refuse("gateway-results")
	}
	r := e.reg()
	e.emit("%s = call %s %s(%s)", r, rll, callee, strings.Join(args, ", "))
	e.store(in.T[0], e.fit(value{reg: r, ty: rll}, rt, e.ti[in.T[0]], e.ll[in.T[0]]))
}

// inlineGatewayAccessor emits the inline form of a gateway external bound to
// a runtime accessor of a layout the compiler builds (`net_bytes_set_length`,
// rt_accessors.go) in place of the runtime call; false when callee is none.
func (e *oirEmitter) inlineGatewayAccessor(callee string, args []string) bool {
	vals := make([]value, len(args))
	for i, a := range args {
		k := strings.LastIndexByte(a, ' ')
		vals[i] = value{reg: a[k+1:], ty: a[:k]}
	}
	_, ok := e.l.inlineAccessorCall(callee, vals)
	return ok
}

// gatewayExternCall is a call `Gw.f(...)` of a platform function of one of
// the unit's gateways (§16.2, an `is external` binding): called by the
// symbol its call sites use (gatewayCallee: the C symbol, its width shim
// or its ensure wrapper, declared with the gateway, emitGatewayExtern) at
// the Brava widths, as the old path calls it. Its parameters and result
// are words, Booleans, binary64 reals or raw addresses. The standard
// library also binds the runtime's borrowed sequences and owned results.
func (e *oirEmitter) gatewayExternCall(call *parse.CallExpr) (*parse.ExternalFunction, []*check.TypeInfo, *check.TypeInfo, string, bool) {
	l := e.l
	switch f := call.Func.(type) {
	case *parse.MemberExpr:
		if id, ok := f.Object.(*parse.IdentExpr); !ok || l.cr.Refs[id] == nil || l.cr.Refs[id].Kind != check.SymGateway {
			return nil, nil, nil, "", false
		}
	case *parse.IdentExpr:
		// inside the gateway, its own external called unqualified
	default:
		return nil, nil, nil, "", false
	}
	sym := l.calleeSymOf(call)
	if sym == nil {
		return nil, nil, nil, "", false
	}
	fn, ok := sym.Decl.(*parse.ExternalFunction)
	if fd, isFD := sym.Decl.(*parse.FunctionDecl); isFD && fd.IsExternal && fd.Body == nil {
		fn, ok = l.gatewayBinding[fd] // a member with a contract: its binding (R-16-CIF-3)
		ok = ok && fn != nil
	}
	if !ok || len(fn.Params) != len(call.Args) || len(fn.Returns) > 1 {
		return nil, nil, nil, "", false
	}
	// the unit's own binding, or a used package's (registerExternGateway),
	// typed by that package's check result
	fcr := l.gatewayCR(fn)
	if fcr.Symbols[fn] == nil {
		return nil, nil, nil, "", false
	}
	ent, ok := l.knownFuncs[fn.Name.Name]
	if !ok || ent.mangled != l.gatewayCallee(fn) || ent.gatewayIntrinsic || ent.intrinsicName != "" {
		return nil, nil, nil, "", false
	}
	// the short form binds the Brava runtime's own function (R-16-CIF-3,
	// extSym): it takes a List of code points (a String) as the address
	// of its seq, as every runtime function does, the Brava value
	// borrowed (D-RC-12)
	runtimeShort := fn.Sym == "" && fn.Lib == ""
	stdlibRuntime := fn.Lib == "" && l.cr.StandardLibrary && strings.HasPrefix(fn.Sym, "brava_rt_")
	plain := func(ti *check.TypeInfo) bool {
		if seq := check.AsList(ti); seq != nil {
			if runtimeShort && check.IsCodePointList(seq) {
				return true
			}
			if stdlibRuntime && !check.IsBounded(seq) {
				return true
			}
		}
		if ti != nil && stdlibRuntime && ti.HardwareName == "Pointer" {
			return true
		}
		if ti == nil || e.countedTI(ti) {
			return false
		}
		switch e.llOf(ti) {
		case "i1", "i8", "i64", "double":
			return true
		case "ptr":
			// a raw address in the runtime; a gateway callback value is
			// its thunk, the C function pointer (owning nothing)
			return l.cr.RuntimeUnit || (ti.Kind == check.TkChannel && ti.Callback != nil)
		}
		return false
	}
	var ps []*check.TypeInfo
	for i, a := range call.Args {
		pt := gatewayParamType(fcr, fn, fn.Params[i])
		if a.Name.Name != "" || a.Mutable || !plain(pt) {
			return nil, nil, nil, "", false
		}
		ps = append(ps, pt)
	}
	rt := gatewayReturnType(fcr, fn)
	if rt.Kind != check.TkUnit && !plain(rt) {
		return nil, nil, nil, "", false
	}
	return fn, ps, rt, ent.mangled, true
}

func calleeNameOf(call *parse.CallExpr) string {
	switch fn := call.Func.(type) {
	case *parse.IdentExpr:
		return fn.Name.Name
	case *parse.MemberExpr:
		return fn.Member.Name
	}
	return nodeName(call.Func)
}

// collBuiltin reports a call of a universe collection operation (`count`,
// `append`, … bound by the universe, declared in Collections as a typing
// surface only), not of a function of the program's own.
func (e *oirEmitter) collBuiltin(call *parse.CallExpr) bool {
	id, ok := call.Func.(*parse.IdentExpr)
	if n := calleeNameOf(call); (n == "to_text" || n == "from_text") && isDiscreteCallee(e.l, call) {
		return true // Discrete's glyph text operations (glyphTextCall)
	}
	if m, isM := call.Func.(*parse.MemberExpr); isM && m.Member.Name == "contains" && len(call.Args) == 1 &&
		e.l.cr.MethodOverload[call] == nil && e.l.cr.Overload[call] == nil && e.l.cr.ExprTypes[call] == boolTIOf(e.l.cr.ExprTypes[call]) {
		// `xs.contains(v)`: the universe's membership test in method form
		// (the checker types it as `contains(xs, v)`)
		return true
	}
	if m, isM := call.Func.(*parse.MemberExpr); isM && m.Member.Name == "is_empty" && len(call.Args) == 0 && e.l.cr.ExprTypes[call] != nil &&
		e.l.cr.MethodOverload[call] == nil && e.l.cr.Overload[call] == nil && e.l.cr.ExprTypes[call] == boolTIOf(e.l.cr.ExprTypes[call]) {
		// `m.is_empty()`: the universe's emptiness test in method form
		return true
	}
	if m, isM := call.Func.(*parse.MemberExpr); isM && m.Member.Name == "iterator" && len(call.Args) == 0 &&
		e.l.cr.MethodOverload[call] == nil && e.l.cr.Overload[call] == nil && e.l.isIteratorCell(e.l.cr.ExprTypes[call]) {
		// `xs.iterator()`: the compiler-provided iterator (iterator.go)
		return true
	}
	if m, isM := call.Func.(*parse.MemberExpr); isM && e.l.cr.MethodOverload[call] == nil && e.l.cr.Overload[call] == nil {
		// `xs.insert(i, v)` / `xs.append(v)` / `xs.prepend(v)` of a List:
		// the universe's operation in method form, the receiver its
		// first operand (collCall)
		if rt := check.AsList(e.l.cr.TypeOf[m.Object]); rt != nil && rt.Kind == check.TkSequence && rt.BoundedCap == 0 {
			switch m.Member.Name {
			case "insert":
				return len(call.Args) == 2
			case "append", "prepend":
				return len(call.Args) == 1
			}
		}
	}
	if _, isM := call.Func.(*parse.MemberExpr); isM && e.l.isFormatFixedCallee(call) {
		return true // `Format.fixed(...)`: as the bare `fixed(...)` (collCall)
	}
	if m, isM := call.Func.(*parse.MemberExpr); isM && e.pkgQualified(m) == "Collections" && qualifiedListUpdate[m.Member.Name] &&
		len(call.Args) == 2 && call.Args[0].Name.Name == "" && call.Args[1].Name.Name == "" {
		// `Collections.append(xs, v)`, `Collections.contains(xs, v)`: the
		// bare operation (R-12-PROVIDED-1)
		if at := libView(e.l.cr.TypeOf[call.Args[0].Value]); at != nil && at.Kind == check.TkSequence && !check.IsBounded(at) {
			return true
		}
	}
	if m, isM := call.Func.(*parse.MemberExpr); isM && e.pkgQualified(m) == "Collections" && qualifiedCombiner[m.Member.Name] &&
		len(call.Args) == 2 && call.Args[0].Name.Name == "" && call.Args[1].Name.Name == "" {
		// `Collections.intersect(sa, sb)`, `difference`, `merge`: the bare
		// Set, Map or List combination (R-12-PROVIDED-1, finding #1269)
		if at := libView(e.l.cr.TypeOf[call.Args[0].Value]); at != nil && !check.IsBounded(at) &&
			(at.Kind == check.TkSet || at.Kind == check.TkCollection || (at.Kind == check.TkSequence && m.Member.Name == "merge")) {
			return true
		}
	}
	if m, isM := call.Func.(*parse.MemberExpr); isM && e.pkgQualified(m) == "Collections" && mergeResolveCall(call) {
		// `Collections.merge(a, b, resolve = f)`: the bare Map merge with
		// its resolver (R-12-PROVIDED-1, R-17-MAP-12; finding #2291)
		if at := libView(e.l.cr.TypeOf[call.Args[0].Value]); at != nil && !check.IsBounded(at) && at.Kind == check.TkCollection {
			return true
		}
	}
	if m, isM := call.Func.(*parse.MemberExpr); isM && e.pkgQualified(m) == "Collections" && (m.Member.Name == "is_empty" || m.Member.Name == "count") &&
		len(call.Args) == 1 && call.Args[0].Name.Name == "" {
		// `Collections.is_empty(xs)`: the package-qualified spelling of
		// the measure (R-12-PROVIDED-1: `P.name` and the bare `name`
		// denote the one compiler-provided operation)
		if at := libView(e.l.cr.TypeOf[call.Args[0].Value]); at != nil && isCollKind(at.Kind) && !isYieldCall(e.l.cr, call.Args[0].Value) {
			return true
		}
	}
	if !ok {
		return false
	}
	if e.l.cr.PreludeCalls[call] {
		return true // the prelude's own form (the checker's PreludeCalls)
	}
	if n := id.Name.Name; (n == "is_empty" || n == "count") && len(call.Args) == 1 && call.Args[0].Name.Name == "" {
		// the measure of a List, Set or Map (a bounded one included):
		// its seq's length, whichever overload the checker picked (Query's
		// over an Iterable reads the same elements), as `xs.count()` does
		if at := libView(e.l.cr.TypeOf[call.Args[0].Value]); at != nil && isCollKind(at.Kind) && !isYieldCall(e.l.cr, call.Args[0].Value) {
			return true
		}
	}
	sym := e.l.calleeSymOf(call)
	if sym == nil || (sym.Decl == nil && builtinFnNames[id.Name.Name]) {
		return true
	}
	fd, ok := sym.Decl.(*parse.FunctionDecl)
	if !ok || fd.Name.Name != id.Name.Name {
		return false
	}
	if e.isContractFn(sym) {
		return false // a contract function in a generic instance: the concrete type's own (contractCallee)
	}
	// the universe's stub, or the collection class's body-less
	// declaration of the operation (Collections, a typing surface the
	// runtime serves)
	// (a declaration read from a unit's interface file is a bodied
	// function whose body is in that unit's object, fd.Interface: an
	// ordinary call)
	return universeStub(fd) || (fd.Body == nil && !fd.Interface && !fd.IsExternal && fd.IntrinsicName == "" && !fd.IsSeparate && externSymName(fd) == "")
}

// parseTyped emits a call of one of Parse's typed surfaces (map, find,
// find_after, find_all, parse, the function forms of replace_first and
// replace_all; parseTypedSurface) by lowerParseTypedCall's value core,
// parseTypedV, on the OIR's operands. Every operand is borrowed and the
// result is owned (D-RC-12): the ParsedValue body's result, converted to
// T, holds its own references (a find's value is moved out of the word
// List the body returns, which is freed). A function operand is wrapped
// in an adapter record a Parser keeps past the call, so it must own
// nothing the frame releases: only a top-level function, whose value is
// a private constant, is carried.
func (e *oirEmitter) parseTyped(in *oir.Instr, call *parse.CallExpr, name string, operands []parse.Expr) {
	l := e.l
	pos := in.Pos
	if len(operands) == len(call.Args)+1 {
		// the method form `p.map(f)`: the receiver is the builder's first
		// operand
		if len(in.Args) == 0 {
			e.refuse("parse-typed-receiver")
		}
		pos = append([]int{in.Args[0].V}, in.Pos...)
	}
	if len(pos) != len(operands) || len(in.T) != 1 || e.ti[in.T[0]] == nil {
		e.refuse("parse-typed-form")
	}
	ops := make([]value, len(pos))
	for i, v := range pos {
		ti := e.ti[v]
		switch {
		case ti == nil:
			e.refuse("parse-typed-operand")
		case ti.Kind == check.TkFunc:
			id, ok := operands[i].(*parse.IdentExpr)
			if !ok {
				e.refuse("parse-typed-function")
			}
			sym := l.cr.Refs[id]
			if sym == nil || sym.Kind != check.SymFunction || e.nestedFn(sym) != nil {
				e.refuse("parse-typed-function")
			}
			ops[i] = e.load(v)
		case i == 2 && name == "find_after":
			x, _ := e.plain(v)
			if x.ty != "i64" {
				e.refuse("parse-typed-start-%s", x.ty)
			}
			ops[i] = x
		default:
			x := e.load(v)
			if x.ty != "ptr" {
				e.refuse("parse-typed-operand-%s", x.ty)
			}
			ops[i] = x
		}
	}
	r := l.parseTypedV(call, name, operands, ops)
	if r.ty != e.ll[in.T[0]] {
		e.refuse("parse-typed-result-%s", r.ty)
	}
	e.store(in.T[0], r)
}

func (e *oirEmitter) call(b *oir.Block, ii int, in *oir.Instr) {
	call := in.Src.(*parse.CallExpr)
	l := e.l
	e.callBlock, e.callAt = b, ii // where the call is (rebindsTemplate)
	defer func() { e.callBlock = nil }()
	if ops := l.oirSeqCall[call]; ops != nil {
		// its non-List operands arrive materialised (prim:seq-of): the
		// call is lowered as on the Lists they are, their types read as
		// such for the call's lowering (instantiation, the operation's
		// form), then restored
		saved := map[parse.Expr]*check.TypeInfo{}
		for x := range ops {
			saved[x] = l.cr.TypeOf[x]
			l.cr.TypeOf[x] = l.seqOfList(x)
		}
		defer func() {
			for x, t := range saved {
				l.cr.TypeOf[x] = t
			}
		}()
	}
	if e.oirRangeQuery(in, call) || e.oirToSet(in, call) {
		return
	}
	if r, name := l.coreCallReceiver(call); r != nil {
		// a Core collection call on a String, a range value, an Iterable
		// class or (an element accessor) a Map: its receiver is not the
		// List the call reads; the old path materialises the List of its
		// elements or entries (lowerCoreCallOnNonSeq, #1175, FX8 #1026),
		// which the OIR does not carry yet (#1181). A yield stream is the
		// OIR's List already.
		if elem, src := l.nonSeqSource(call, r, name); elem != nil && src != srcYield && !e.nonSeqCarried(call, r, name) {
			e.refuse("core-call-non-seq")
		}
	}
	if name := e.chanCall(call); name != "" {
		e.chanOp(in, call, name)
		return
	}
	if name := e.taskCall(call); name != "" {
		e.taskOp(in, call, name)
		return
	}
	if l.panicRegister(call) {
		e.registerOp(in, call)
		return
	}
	if name := e.cancelCall(call); name != "" {
		e.cancelOp(in, name)
		return
	}
	if name, _ := l.wideBuiltinCall(call); name != "" && len(in.T) == 2 && len(in.Pos) == len(call.Args) {
		// Bits' exact wide-word primitives (R-17-BITS-3) inline, as the
		// old path's destructuring lowers them: no call, no pack
		args := make([]string, len(in.Pos))
		for i, p := range in.Pos {
			v := e.load(p)
			if !isIntType(v.ty) {
				e.refuse("wide-builtin-arg")
			}
			args[i] = coerce(l.b, v, "i64")
		}
		for i, r := range l.wideBuiltinRegs(name, args) {
			t := in.T[i]
			if !isIntType(e.ll[t]) {
				e.refuse("wide-builtin-result")
			}
			e.store(t, value{reg: coerce(l.b, value{reg: r, ty: "i64"}, e.ll[t]), ty: e.ll[t]})
		}
		return
	}
	if isDiscreteCountCall(l, call) {
		// count(T) of a discrete type: its members' number, static
		r, ok := l.lowerDiscreteCountCall(call)
		if !ok || len(in.T) != 1 {
			e.refuse("discrete-count")
		}
		e.store(in.T[0], e.fit(r, integralTI, e.ti[in.T[0]], e.ll[in.T[0]]))
		return
	}
	if e.glyphUse(in) {
		// Parse's glyph_set / glyph_boundary over the type's intervals
		// (lowerParseGlyphCall: no operand is lowered), owned
		if len(in.T) != 1 || e.ll[in.T[0]] != "ptr" {
			e.refuse("glyph-form")
		}
		if m, chained := call.Func.(*parse.MemberExpr); chained {
			// `p.member_of(Glyphs)`: the glyph parser, sequenced after the
			// borrowed receiver (sequence_of takes its own references),
			// then given back (also on a raise of the sequence)
			free := &parse.CallExpr{Span: call.Span, Func: &parse.IdentExpr{Span: m.Member.Span, Name: m.Member}, Args: call.Args}
			g, ok := l.lowerParseGlyphCall(free)
			if !ok {
				e.refuse("glyph-call")
			}
			p := e.load(in.Args[0].V)
			seq := l.parseHelper("Parser", "sequence_of")
			if seq.mangled == "" {
				e.refuse("glyph-sequence")
			}
			pt := e.ti[in.T[0]]
			e.p6Own(func() { e.drop(g, pt) })
			out := e.reg()
			e.emit("%s = call ptr %s(ptr %s, ptr %s)", out, seq.mangled, p.reg, g.reg)
			e.p6OwnEnd()
			e.drop(g, pt)
			e.store(in.T[0], value{reg: out, ty: "ptr"})
			return
		}
		r, ok := l.lowerParseGlyphCall(call)
		if !ok {
			e.refuse("glyph-call")
		}
		e.store(in.T[0], r)
		return
	}
	if op := e.queryStep(call); op != "" {
		e.queryOp(in, call, op)
		return
	}
	if e.freeReverse(call, in) {
		// `reverse(xs)`: the method form's new List (queryOp)
		mi := *in
		mi.Args, mi.Pos = []oir.Arg{{V: in.Pos[0], M: oir.Val}}, nil
		e.queryOp(&mi, call, "reverse")
		return
	}
	for _, a := range call.Args {
		if a.KeyExpr != nil || a.From {
			e.refuse("call-arg-form")
		}
		// a named argument (R-11-NAMED-1): the checker put the call's
		// arguments in parameter order; emitCall checks each name
	}
	if len(in.Pos) != len(call.Args) {
		e.refuse("call-pos")
	}
	for _, p := range in.Pos {
		if p < 0 {
			if os.Getenv("OIR_WHY") != "" {
				fmt.Fprintf(os.Stderr, "oir-why: element-bound %s mo=%v ov=%v co=%v\n", calleeNameOf(call), l.cr.MethodOverload[call] != nil, l.cr.Overload[call] != nil, l.cr.CoreMethodOverload[call] != nil)
				if s := l.cr.MethodOverload[call]; s != nil {
					fmt.Fprintf(os.Stderr, "oir-why:   mo %s core=%v\n", s.Name, isCoreFunc(s))
				}
			}
			e.refuse("call-element-bound")
		}
	}
	if tag := check.ResultCtorTag(l.cr, call); tag >= 0 {
		e.constructResult(in, tag)
		return
	}
	if _, _, ok := e.hwOp(call); ok {
		e.hwOpCall(in, call)
		return
	}
	if e.fillOf(call) != nil {
		e.fillCall(in, call)
		return
	}
	if m, ok := call.Func.(*parse.MemberExpr); ok && len(call.Args) == 0 && len(in.Args) == 1 &&
		(m.Member.Name == "first" || m.Member.Name == "last") &&
		l.cr.MethodOverload[call] == nil && l.cr.Overload[call] == nil && l.cr.ForeignMethods[call] == nil {
		if lt := e.ti[in.Args[0].V]; lt != nil && (lt.Kind == check.TkSequence || lt.Kind == check.TkSet) {
			// `xs.first()` / `xs.last()`: the universe's in method form
			// (collCall's method form; a Set's least / greatest element,
			// its seq being ascending)
			e.collCall(b, ii, in, call)
			return
		}
	}
	if op := check.KernelPrimitiveCall(l.cr, call); op != "" {
		e.kernelCall(in, call, op)
		return
	}
	if op := check.LayoutCallOp(l.cr, call); op == "encode" || op == "encode_checked" || op == "decode" {
		e.layoutCall(in, call, op)
		return
	} else if op == "fingerprint_of" || op == "maximum_size_of" {
		e.wireLayoutCall(in, call, op)
		return
	}
	if op := check.JsonCallOp(l.cr, call); op == "json_schema" || op == "from_tape" || op == "to_tape" {
		e.jsonCall(in, call, op)
		return
	}
	if op := check.HardwareRawOp(l.cr, call); op != "" {
		e.hwRawCall(in, call, op)
		return
	}
	if len(in.T) == 1 && e.bytesAt[in.T[0]] {
		// `s.bytes()`: the new List(Byte) of s's UTF-8 encoding, owned;
		// s borrowed (a consumed s given back)
		x := e.load(in.Args[0].V)
		r := e.reg()
		l.emitRTCallAssign(r, "ptr @brava_rt_string_to_bytes(ptr %s)", x.reg)
		if in.Args[0].M == oir.Consume {
			e.drop(x, e.ti[in.Args[0].V])
		}
		e.store(in.T[0], value{reg: r, ty: "ptr"})
		return
	}
	if isCodeCallee(call.Func) && len(call.Args) == 1 && e.discreteBuiltin(call) && len(in.Pos) == 1 && len(in.T) == 1 {
		// Discrete.code(v) (lowerOrdinalCall's code arm): a CodePoint's
		// scalar, or a code enumeration's member number (enumCodeV)
		arg := call.Args[0].Value
		ti := l.cr.TypeOf[arg]
		if ti == nil || ti.Kind == check.TkBad {
			ti = l.exprTypeInfo(arg)
		}
		v, _ := e.plain(in.Pos[0])
		if !isIntType(v.ty) || v.ty == "i128" {
			e.refuse("code-arg-%s", v.ty)
		}
		var r value
		switch {
		case ti != nil && ti.Kind == check.TkChar:
			r = value{reg: coerce(l.b, v, "i64"), ty: "i64"}
		case ti != nil && ti.Kind == check.TkEnum && len(ti.EnumCodes) > 0:
			r = l.enumCodeV(v, ti.EnumCodes)
		default:
			e.refuse("code-type")
		}
		e.store(in.T[0], e.fit(r, integralTI, e.ti[in.T[0]], e.ll[in.T[0]]))
		return
	}
	if isOrdinalCallee(call.Func) && len(call.Args) == 1 && !isCodeCallee(call.Func) && e.discreteBuiltin(call) {
		// Discrete.ordinal(v) (lowerOrdinalCall's value core, ordinalV)
		if len(in.Pos) != 1 || len(in.T) != 1 {
			e.refuse("ordinal-form")
		}
		arg := call.Args[0].Value
		ti := l.cr.TypeOf[arg]
		if ti == nil || ti.Kind == check.TkBad {
			ti = l.exprTypeInfo(arg)
		}
		v, _ := e.plain(in.Pos[0])
		if v.ty != "i64" && v.ty != "i8" && v.ty != "i32" {
			e.refuse("ordinal-arg-%s", v.ty)
		}
		r, ok := l.ordinalV(v, ti)
		if !ok {
			e.refuse("ordinal-type")
		}
		if r.ty != e.ll[in.T[0]] {
			r = e.fit(r, integralTI, e.ti[in.T[0]], e.ll[in.T[0]])
		}
		e.store(in.T[0], r)
		return
	}
	if arg := l.imageArg(call); arg != nil {
		// image(x) (lowerImageCall's value core, imageV)
		var v int
		switch {
		case len(call.Args) == 1 && call.Args[0].Value == arg && len(in.Pos) == 1:
			v = in.Pos[0]
		case len(call.Args) == 0 && len(in.Args) == 1:
			v = in.Args[0].V // the method form `x.image()`
		default:
			e.refuse("image-form")
		}
		if len(in.T) != 1 || e.ll[in.T[0]] != "ptr" {
			e.refuse("image-result")
		}
		x, _ := e.plain(v)
		if x.ty == "ptr" || strings.HasPrefix(x.ty, "{") {
			e.refuse("image-arg-%s", x.ty)
		}
		e.store(in.T[0], l.imageV(x, l.cr.TypeOf[arg], arg))
		return
	}
	if name, ti, ok := l.cyclicCallOperand(call); ok {
		// ahead / nearest / within / advance on a cyclic enumeration or a
		// type on a modular scale (lowerCyclicCall's value core, cyclicV)
		if len(in.Pos) != len(call.Args) || len(in.T) != 1 {
			e.refuse("cyclic-form")
		}
		ops := make([]value, len(in.Pos))
		for i, p := range in.Pos {
			if p < 0 {
				e.refuse("cyclic-operand")
			}
			v, _ := e.plain(p)
			if !isIntType(v.ty) || v.ty == "i128" {
				e.refuse("cyclic-arg-%s", v.ty)
			}
			ops[i] = v
		}
		r, ok := l.cyclicV(name, ti, ops)
		if !ok {
			e.refuse("cyclic-type")
		}
		if r.ty != e.ll[in.T[0]] {
			from := ti
			if name != "advance" {
				from = nil
			}
			r = e.fit(r, from, e.ti[in.T[0]], e.ll[in.T[0]])
		}
		e.store(in.T[0], r)
		return
	}
	if _, ti, isSucc, ok := l.succPredOperand(call); ok {
		// Discrete.succ / pred (lowerSuccPredCall's value core, succPredV)
		if len(in.Pos) != 1 || len(in.T) != 1 {
			e.refuse("succ-pred-form")
		}
		v, _ := e.plain(in.Pos[0])
		if v.ty != "i64" && v.ty != "i8" && v.ty != "i32" {
			e.refuse("succ-pred-arg-%s", v.ty)
		}
		r := l.succPredV(v, ti, isSucc)
		if r.ty != e.ll[in.T[0]] {
			r = e.fit(r, ti, e.ti[in.T[0]], e.ll[in.T[0]])
		}
		e.store(in.T[0], r)
		return
	}
	if e.witnessUse(in) {
		// Discrete.val(T, n) (lowerValCall's value core, valV)
		id, _ := call.Args[0].Value.(*parse.IdentExpr)
		sym := e.witness[in.Pos[0]]
		if id == nil || len(in.T) != 1 || (!isDiscreteParseCallee(l, call) && !l.valTypeOK(id, sym.Type)) {
			e.refuse("val-form")
		}
		n, _ := e.plain(in.Pos[1])
		var r value
		if isDiscreteParseCallee(l, call) {
			// Discrete.parse / try_parse (lowerParseCall's value core)
			if !l.parseWitnessOK(call.Args[0].Value) || n.ty != "ptr" {
				e.refuse("parse-form")
			}
			r = l.parseV(call.Args[0].Value, n, isTryParse(call), e.ti[in.T[0]])
			if isTryParse(call) {
				// its Result travels through a slot of the old path's
				// own: a counted slot to W3 (joinSlot)
				e.joinSlot(r)
			}
			if r.ty != e.ll[in.T[0]] {
				r = e.fit(r, nil, e.ti[in.T[0]], e.ll[in.T[0]])
			}
			e.store(in.T[0], r)
			return
		}
		if isTryValCallee(call.Func) {
			r = l.tryValV(id, sym.Type, n) // Discrete.try_val (lowerTryValCall's value core)
		} else {
			r = l.valV(id, sym.Type, n)
		}
		if r.ty != e.ll[in.T[0]] {
			r = e.fit(r, sym.Type, e.ti[in.T[0]], e.ll[in.T[0]])
		}
		e.store(in.T[0], r)
		return
	}
	if l.isMathRoundCallee(call) && e.exactRound(in, call) {
		return // `round(x to U, …)` (R-02-UNIT-10)
	}
	if l.isMathRoundCallee(call) {
		// Math.round(x, mode) / round(x, step, mode) (lowerMathRoundCall's
		// value core, roundV); round(x, to = T, mode) by roundToV, except
		// the fused `round(a * b, to = T, mode)` (one rounding of the
		// exact product, quotient or power), which is not carried
		if e.roundTo(in, call) {
			return
		}
		valE, stepE, modeE, ok := roundArgs(call)
		if !ok || len(in.T) != 1 {
			e.refuse("round-form")
		}
		at := func(x parse.Expr) int {
			for i, a := range call.Args {
				if a.Value == x {
					return in.Pos[i]
				}
			}
			e.refuse("round-arg")
			return -1
		}
		v, _ := e.plain(at(valE))
		var sv value
		if stepE != nil {
			sv, _ = e.plain(at(stepE))
		}
		mv := e.load(at(modeE))
		mode := l.widenIntTypedI64(mv, nil) // as lowerMathRoundCall
		r := l.roundV(v, l.exprTypeInfo(valE), stepE != nil, sv, mode)
		if r.ty != e.ll[in.T[0]] {
			r = e.fit(r, nil, e.ti[in.T[0]], e.ll[in.T[0]])
		}
		e.store(in.T[0], r)
		return
	}
	if e.methodMeasure(call) {
		if len(in.Args) != 1 || len(in.T) != 1 {
			e.refuse("measure-form")
		}
		x, xt := e.plain(in.Args[0].V)
		e.store(in.T[0], e.fit(e.countV(x, xt), integralTI, e.ti[in.T[0]], e.ll[in.T[0]]))
		return
	}
	// Io (§17.10)
	if name, ok := check.IoCallee(call, l.cr); ok && name == "read_char" && len(call.Args) == 0 && len(in.T) == 1 {
		// `Io.read_char()` (R-17-IO-4, finding #1145): the runtime's
		// code point, -1 at end of input made NONE (lowerReadChar's value
		// core); nothing counted
		r := l.lowerReadChar(call)
		if r.ty != e.ll[in.T[0]] {
			e.refuse("io-read-char-%s", r.ty)
		}
		e.store(in.T[0], r)
		return
	}
	if name, ok := check.IoCallee(call, l.cr); ok && name == "read_bytes" && len(in.Pos) == 1 && len(in.T) == 1 {
		arg, argType := e.plain(in.Pos[0])
		limit := l.widenIntTypedI64(arg, argType)
		r := e.reg()
		l.emitRTCallAssign(r, ioReadBytesCall, limit)
		e.store(in.T[0], value{reg: r, ty: "ptr"})
		return
	}
	if name, ok := check.IoCallee(call, l.cr); ok && ioRuntime[name].sig != "" {
		rt := ioRuntime[name]
		if !strings.Contains(rt.sig, "%s") && len(call.Args) == 0 && len(in.T) == 1 && rt.ret == e.ll[in.T[0]] {
			// an input helper (lowerIoCall's): its result fresh, owned
			r := e.reg()
			l.emitRTCallAssign(r, rt.sig)
			e.store(in.T[0], value{reg: r, ty: rt.ret})
			return
		}
		if !strings.Contains(rt.sig, "%s") || len(call.Args) != 1 || len(in.T) != 0 || rt.ret != "void" {
			e.refuse("io-%s", name)
		}
		x, xt := e.plain(in.Pos[0])
		if !check.IsCodePointList(check.AsList(xt)) {
			e.refuse("io-arg")
		}
		l.emitRTCall(rt.sig, x.reg)
		return
	}
	named := false
	for _, a := range call.Args {
		named = named || a.Name.Name != ""
	}
	if name, operands, ok := l.parseTypedSurface(call); ok {
		if named {
			e.refuse("call-arg-form")
		}
		e.parseTyped(in, call, name, operands)
		return
	}
	if id, ok := call.Func.(*parse.IdentExpr); ok && id.Name.Name == "say" && len(call.Args) == 1 && len(in.Pos) == 1 && in.Pos[0] >= 0 && !named {
		// the debugging builtin `say(x)` (lowerSayCall): x's image
		// written to stderr, and x itself, its own reference (the
		// argument is borrowed); a user function named say is not this
		if sym := l.cr.Refs[id]; sym != nil && sym.Decl == nil {
			x, xt := e.plain(in.Pos[0])
			s := l.formatValue(call.Args[0].Value, xt, x)
			l.emitRTCall("void @brava_rt_print_error_line(ptr %s)", s.reg)
			l.dropString(s.reg) // (the image is the call's own)
			if len(in.T) == 1 {
				if e.ll[in.T[0]] == "ptr" {
					e.dup(x, xt)
				}
				e.store(in.T[0], e.fit(x, xt, e.ti[in.T[0]], e.ll[in.T[0]]))
			}
			return
		}
	}
	if e.collBuiltin(call) && !e.toStringOverride(call) {
		if named && !l.isFormatFixedCallee(call) && !mergeResolveCall(call) && !fromTextCall(l, call) {
			// (Format.fixed's named form orders its arguments by name,
			// fixedArgIndex)
			e.refuse("call-arg-form")
		}
		e.collCall(b, ii, in, call)
		return
	}
	if named && (check.CodeAttrCall(call) != nil || mathIntegerCallee(call, l)) {
		e.refuse("call-arg-form")
	}
	if check.CodeAttrCall(call) != nil {
		e.codeCall(in, call)
		return
	}
	if a := check.TryAttrCall(call); a != nil {
		if in.NoCheck {
			e.loopTryPresent(in, call) // (oir/loops.go: the post-test decides it)
			return
		}
		e.tryAttr(in, call, a)
		return
	}
	if isFormatToString(l, call) {
		// `Format.to_string(x)`: the compiler-provided formatter's
		// package-qualified spelling (lowerToStringCall, FX14), what an
		// f-string inserts for `{x}`
		if len(in.Pos) != 1 || len(in.T) != 1 {
			e.refuse("format-to-string-form")
		}
		e.store(in.T[0], e.formatPiece(call.Args[0].Value, in.Pos[0]))
		return
	}
	if isStringFromCodePoint(call) {
		// `String.from_code_point(cp)` (lowerStringFromCodePoint)
		if len(in.Pos) != 1 || len(in.T) != 1 || e.ll[in.T[0]] != "ptr" {
			e.refuse("from-code-point-form")
		}
		cp, ct := e.plain(in.Pos[0])
		if cp.ty != "i64" || ct == nil {
			e.refuse("from-code-point-arg")
		}
		e.store(in.T[0], l.stringFromCodePointV(cp))
		return
	}
	if op, ok := mathIntegerOp(call, l); ok {
		// Math.quotient / Math.remainder on the word (lowerMathIntegerCall):
		// the divisor checked, the result Euclidean
		if e.wideCalls[call] {
			// at 128 bits, the divisor checked, the result Euclidean;
			// kept exact for a wide operand, else narrowed to its type
			if len(in.Pos) != 2 || len(in.T) != 1 {
				e.refuse("math-integer-form")
			}
			a, d := e.wideOperand(in.Pos[0]), e.wideOperand(in.Pos[1])
			l.emitDivZeroCheck(d, "i128")
			// (the operands' readings as lowerMathIntegerCall's: an
			// unsigned 128-bit one by its register's mark, a word
			// zero-extended by wideOperand)
			ua := l.regUnsigned(a) || l.isWordExpr(call.Args[0].Value)
			ub := l.regUnsigned(d) || l.isWordExpr(call.Args[1].Value)
			v := l.wideQuotientV(call, op, a, d, ua, ub)
			if v.ty != e.ll[in.T[0]] {
				ft := wideTI
				if v.ty != "i128" {
					ft = l.cr.TypeOf[call]
				}
				v = e.fit(v, ft, e.ti[in.T[0]], e.ll[in.T[0]])
			}
			e.store(in.T[0], v)
			return
		}
		if len(in.Pos) != 2 || len(in.T) != 1 {
			e.refuse("math-integer-form")
		}
		a, _ := e.plain(in.Pos[0])
		d, _ := e.plain(in.Pos[1])
		if a.ty != "i64" || d.ty != "i64" {
			e.refuse("math-integer-%s", a.ty)
		}
		// at 128 bits, the result a T (quotientAtT) or narrowed with a
		// check (lowerMathIntegerCall's wordQuotientV; FX14: the quotient
		// of the smallest 64-bit value by -1)
		v := l.wordQuotientV(call, op, a, d)
		if v.ty != e.ll[in.T[0]] {
			ft := l.cr.TypeOf[call]
			if v.ty == "i128" {
				ft = wideTI
			}
			v = e.fit(v, ft, e.ti[in.T[0]], e.ll[in.T[0]])
		}
		e.store(in.T[0], v)
		return
	}
	if mem, ok := call.Func.(*parse.MemberExpr); ok {
		if obj, ok := mem.Object.(*parse.IdentExpr); ok && (mem.Member.Name == "abs" || mem.Member.Name == "min" || mem.Member.Name == "max") {
			if ps := l.cr.Refs[obj]; ps != nil && ps.Kind == check.SymPackage && obj.Name.Name == "Math" {
				// `Math.abs(x)` / `Math.min(a, b)` / `Math.max(a, b)` over a
				// scalar (lowerMathAbsMinMax, §17.4, FX14): the universe's
				// value core on the operands, exact and checked
				scalar := len(in.Pos) == len(call.Args) && len(in.T) == 1
				for _, a := range call.Args {
					scalar = scalar && a.Name.Name == "" && scalarAbsMinMaxArg(l.cr.TypeOf[a.Value])
				}
				if scalar {
					var args []value
					for _, p := range in.Pos {
						v, vt := e.plain(p)
						if vt == nil || v.ty == "ptr" || strings.HasPrefix(v.ty, "{") {
							e.refuse("math-%s-arg-%s", mem.Member.Name, v.ty)
						}
						args = append(args, v)
					}
					r, ok := l.lowerScalarAbsMinMax(call, mem.Member.Name, args)
					if !ok {
						e.refuse("math-%s-kind", mem.Member.Name)
					}
					e.store(in.T[0], e.fit(r, l.cr.TypeOf[call], e.ti[in.T[0]], e.ll[in.T[0]]))
					return
				}
			}
		}
	}
	if fn, ok := l.mathSingleKernel(call); ok {
		// a Math call on binary32 operands: its binary32 kernel
		// (lowerMathSingleCall), its result checked by its type's rule
		if len(in.Pos) != len(call.Args) || len(in.T) != 1 || e.ll[in.T[0]] != "double" {
			e.refuse("math-single-form")
		}
		var args []string
		for _, v := range in.Pos {
			x, _ := e.plain(v)
			if x.ty != "double" {
				e.refuse("math-single-arg")
			}
			args = append(args, "double "+x.reg)
		}
		l.ensureExtern(fn)
		r := e.reg()
		e.emit("%s = call double %s(%s)", r, fn, strings.Join(args, ", "))
		l.emitApproxResultChecks(r, l.cr.TypeOf[call])
		e.store(in.T[0], value{reg: r, ty: "double"})
		return
	}
	if e.asWordCall(call) && len(in.T) == 1 && e.ll[in.T[0]] == "i64" && len(in.Pos) == 1 && len(call.Args) == 1 &&
		!e.countedTI(e.ti[in.Pos[0]]) {
		// a word that names its operand (Parse's thunk_word, R-19-RECUR-2):
		// the operand's address as an integer; an uncounted operand is only
		// read, so nothing is owned or released
		if x := e.load(in.Pos[0]); x.ty == "ptr" {
			r := e.reg()
			e.emit("%s = ptrtoint ptr %s to i64", r, x.reg)
			e.store(in.T[0], value{reg: r, ty: "i64"})
			return
		}
	}
	if e.asWordCall(call) && len(in.T) == 1 && e.ll[in.T[0]] == "ptr" {
		if len(in.Pos) != len(call.Args) {
			e.refuse("intrinsic-form")
		}
		// Parse's conversions (finding #527): the operand itself, a
		// Match, a List or a Parser as the word a ParsedValue or
		// another Parser(T) is. The result holds the operand's
		// object: a counted operand gives it a reference of its own
		// (the result's, owned; a ParsedValue's word carries it, the
		// moved value parse_typed.go converts); nothing is a null word.
		// A second operand only binds the result's type argument
		// (as_typed_like, as_source, as_built): borrowed, unread
		r := vNull
		if len(in.Pos) >= 1 {
			x := e.load(in.Pos[0])
			if x.ty != "ptr" {
				e.refuse("as-word-operand-%s", x.ty)
			}
			if e.countedTI(e.ti[in.T[0]]) && !e.countedTI(e.ti[in.Pos[0]]) {
				e.refuse("as-word-counted-from-word")
			}
			e.dup(x, e.ti[in.Pos[0]])
			r = x
		}
		e.store(in.T[0], r)
		return
	}
	if _, ent, ok := l.intrinsicCall(call); ok {
		switch ent.intrinsicName {
		case taskSlotGet, taskSlotSet:
			slot, ok := l.taskSlotID(call)
			if !ok {
				e.refuse("task-slot-owner")
			}
			if ent.intrinsicName == taskSlotGet {
				e.store(in.T[0], l.emitTaskSlotGet(slot))
			} else {
				l.emitTaskSlotSet(slot, e.load(in.Pos[1]))
			}
			return
		}
		// a function bound to an intrinsic (the predicate lowerCall
		// routes by): its emitter on the arguments as they are
		if len(in.Pos) != len(call.Args) || len(in.T) > 1 {
			e.refuse("intrinsic-form")
		}
		if len(in.T) == 1 && ((e.ll[in.T[0]] == "ptr" && !e.l.cr.RuntimeUnit) || e.countedTI(e.ti[in.T[0]])) {
			// who owns a reference an intrinsic makes is not stated; the
			// runtime's raw address (`@Byte`) owns nothing
			e.refuse("intrinsic-reference")
		}
		var args []value
		for _, v := range in.Pos {
			x := e.load(v)
			if t := e.ti[v]; t != nil && t.Kind == check.TkRef {
				x = e.unwrapOpt(x) // a narrowed `@T` reads as its T
			}
			args = append(args, x)
		}
		l.intrinsicArgs = ent.intrinsicArgs // (a runtime-only intrinsic's symbol, R-16-INTR-16)
		r := l.lowerIntrinsicCallTI(ent.intrinsicName, l.intrinsicRetType(call, args), l.bitsOperandTI(call), args)
		l.intrinsicArgs = nil
		if len(in.T) == 0 {
			return
		}
		if r.ty != e.ll[in.T[0]] {
			r = e.fit(r, e.exprTI(call), e.ti[in.T[0]], e.ll[in.T[0]])
		}
		e.store(in.T[0], r)
		return
	}
	if fd, ent, ok := l.externalCall(call); ok {
		// a runtime-served external of scalars and Strings (the predicate
		// lowerCall routes by): the call itself, nothing counted
		l.declareForeignFn(fd, ent)
		fsym := l.symOf(fd)
		var rt *check.TypeInfo = &check.TypeInfo{Kind: check.TkUnit}
		if len(fsym.Type.Returns) == 1 {
			rt = fsym.Type.Returns[0]
		}
		e.emitCall(in, call, fd, fsym.Type.Params, rt, ent.mangled, fsym, in.Pos)
		return
	}
	if fd, ent, ok := l.separateCall(call); ok {
		// an `is separate` slot: the bound provider's Brava function
		if _, own := l.cr.Symbols[fd]; !own {
			l.declareForeignFn(fd, ent)
		}
		fsym := l.symOf(fd)
		var rt *check.TypeInfo = &check.TypeInfo{Kind: check.TkUnit}
		switch len(fsym.Type.Returns) {
		case 0:
		case 1:
			rt = fsym.Type.Returns[0]
		default:
			rt = resultsType(fsym.Type.Returns)
		}
		e.emitCall(in, call, fd, fsym.Type.Params, rt, ent.mangled, fsym, in.Pos)
		return
	}
	if fd, ent, ok := l.externalListCall(call); ok && !e.l.cr.RuntimeUnit {
		// a runtime-served external taking or returning a List of
		// Strings or scalars (`StringOps.split`, `Utf8.validate`): its
		// arguments borrowed, its result owned (D-RC-12)
		l.declareForeignFn(fd, ent)
		fsym := l.symOf(fd)
		var rt *check.TypeInfo = &check.TypeInfo{Kind: check.TkUnit}
		if len(fsym.Type.Returns) == 1 {
			rt = fsym.Type.Returns[0]
			if fd.Yields {
				// a runtime-served generator (`Utf8.iterate`): its
				// stream, the List of what it yields, owned
				rt = &check.TypeInfo{Kind: check.TkSequence, Elem: rt, Params: []*check.TypeInfo{rt}}
			}
		}
		e.emitCall(in, call, fd, fsym.Type.Params, rt, ent.mangled, fsym, in.Pos)
		return
	}
	if fd, ent, ok := e.externalCarried(call); ok {
		// any other runtime-served external of values the emitter
		// carries (an OsName, a Result, an optional): the runtime's
		// function borrows its arguments and returns its result owned
		// (D-RC-12), as the old path calls it
		l.declareForeignFn(fd, ent)
		fsym := l.symOf(fd)
		var rt *check.TypeInfo = &check.TypeInfo{Kind: check.TkUnit}
		switch len(fsym.Type.Returns) {
		case 1:
			rt = fsym.Type.Returns[0]
		case 0:
		default:
			// several results: the aggregate the runtime's Brava
			// function returns, as any Brava function's (returnType)
			rt = resultsType(fsym.Type.Returns)
		}
		e.emitCall(in, call, fd, fsym.Type.Params, rt, ent.mangled, fsym, in.Pos)
		return
	}
	if _, ps, rt, callee, ok := e.gatewayExternCall(call); ok {
		e.emitGatewayExtern(in, ps, rt, callee)
		return
	}
	// A Releasable composite explicitly releases each owned field.
	// Select the field type's release across package boundaries. Its
	// storage is reclaimed with the composite (heldWalkFnF).
	if calleeNameOf(call) == "release" && len(in.T) == 0 && len(in.Pos) == 1 && len(call.Args) == 1 {
		if _, field := call.Args[0].Value.(*parse.MemberExpr); field {
			v := in.Pos[0]
			if ti := e.ti[v]; ti != nil && ti.Kind == check.TkClass && e.linear[v] {
				if entry, ok := l.findReleaseFuncTI(ti); ok {
					l.emitRTCall("void %s(ptr %s)", entry.mangled, e.load(v).reg)
					return
				}
			}
		}
	}

	if fd, ent, ok := l.oirForeignCall(call); ok {
		// another unit's Brava function (the predicate lowerCall routes
		// by): it borrows its arguments and returns its result owned
		// (D-RC-12), whichever path compiled it
		l.declareForeignFn(fd, ent)
		fsym := l.symOf(fd)
		var rt *check.TypeInfo = &check.TypeInfo{Kind: check.TkUnit}
		switch len(fsym.Type.Returns) {
		case 1:
			rt = fsym.Type.Returns[0]
			if fd.Yields {
				// another unit's generator (`read_frames(raw)`): its
				// stream, the List of what it yields, owned
				rt = &check.TypeInfo{Kind: check.TkSequence, Elem: rt, Params: []*check.TypeInfo{rt}}
			}
		case 0:
		default:
			rt = resultsType(fsym.Type.Returns) // several results: one aggregate (returnType)
		}
		e.emitCall(in, call, fd, fsym.Type.Params, rt, ent.mangled, fsym, in.Pos)
		return
	}
	if fd, fsym, ok := l.foreignGenericCallee(call); ok {
		e.foreignGenericCall(in, call, fd, fsym)
		return
	}
	fsym := l.cr.ForeignMethods[call]
	if co := l.cr.CoreMethodOverload[call]; co != nil && (fsym != nil || l.calleeSymOf(call) == nil) {
		// the overload the checker picked by arity and types (finding
		// #1160); a method-form call `v.f(args)` the checker resolved
		// only there (a Parser combinator on a chain step,
		// `member_of(Digit).repeat(4)`: no ForeignMethods record, its
		// receiver typed after the check) is that function's call,
		// the receiver first, as `f(v, args)` is (FX6)
		fsym = co
	}
	if fsym != nil && len(in.Args) > 0 {
		// `v.f(args)` of a used package's function taking v first (the
		// checker's ForeignMethods): called like any consumed Brava
		// function, the receiver its first argument (D-RC-12)
		fd, _ := fsym.Decl.(*parse.FunctionDecl)
		ent, ok := l.funcByDecl[fd]
		if !ok && fd != nil {
			for _, ext := range l.externs {
				if ext.CR != nil && ext.CR != l.cr && ext.CR.Symbols[fd] != nil {
					ent, ok = l.foreignFnEntry(ext, fd)
					break
				}
			}
		}
		if fd == nil || !ok || ent.mangled == "" || ent.intrinsicName != "" || ent.gatewayIntrinsic || fd.IsSeparate ||
			l.sretEligible(fd) || l.tupEligible(fd) {
			e.refuse("foreign-method-%s", calleeNameOf(call))
		}
		if mentionsTypeParamFn(fsym.Type) {
			// a generic one (`xs.distinct()` of Query): its instance over
			// the receiver's and the arguments' types
			argExprs := []parse.Expr{call.Func.(*parse.MemberExpr).Object}
			for _, a := range call.Args {
				argExprs = append(argExprs, a.Value)
			}
			name, subst, ok := l.instantiateCall(fd, ent.mangled, argExprs, call)
			if !ok {
				e.refuse("foreign-method-generic")
			}
			ptypes := make([]*check.TypeInfo, len(fsym.Type.Params))
			for i, p := range fsym.Type.Params {
				ptypes[i] = l.substSig(p, subst)
				if sigOpen(ptypes[i]) {
					e.refuse("foreign-method-param")
				}
			}
			var rt *check.TypeInfo
			if functionYields(fd) {
				rt = returnType(l.cr, fd) // a generator's stream (foreignGenericCall's)
			} else {
				rt = l.substSig(fsym.Type.Returns[0], subst)
				if sigOpen(rt) {
					e.refuse("foreign-method-result")
				}
			}
			e.instCall = true
			e.emitForeignMethod(in, call, fd, ptypes, rt, name, fsym)
			return
		}
		l.declareForeignFn(fd, ent)
		e.declareExtern(ent, fsym)
		var rt *check.TypeInfo = &check.TypeInfo{Kind: check.TkUnit}
		if functionYields(fd) {
			rt = returnType(l.cr, fd) // a generator's stream
		} else if len(fsym.Type.Returns) == 1 {
			rt = fsym.Type.Returns[0]
		}
		e.emitForeignMethod(in, call, fd, fsym.Type.Params, rt, ent.mangled, fsym)
		return
	}
	sym := l.calleeSymOf(call)
	viaContract := false
	if sym == nil || e.isContractFn(sym) {
		if cs := e.contractCallee(call, in.Pos, sym); cs != nil {
			sym, viaContract = cs, true
		}
	}
	if fd := e.nestedFn(sym); fd != nil {
		// a nested function (§11.6): its environment first
		if _, ok := call.Func.(*parse.IdentExpr); !ok || sym.Type == nil || mentionsTypeParamFn(sym.Type) {
			e.refuse("callee-nested-form")
		}
		e.envArg = e.nestedEnv(fd, in, e.envFor[in])
		e.emitCall(in, call, fd, sym.Type.Params, returnType(l.cr, fd), e.nestedName(fd), sym, in.Pos)
		e.envArg = ""
		return
	}
	if sym != nil && sym.Kind == check.SymFunction && sym.Type != nil {
		// a gateway `is intrinsic` binding: its declaration in the
		// gateway, or the gateway function the checker resolved
		if gfd, ok := sym.Decl.(*parse.FunctionDecl); ok && gfd.Gateway != "" && gfd.IntrinsicName != "" {
			e.gatewayIntrinsicCall(in, gfd.IntrinsicName, gfd.IntrinsicArgs, ir.LLVMType(returnType(l.cr, gfd)), sym)
			return
		}
		if _, ok := sym.Decl.(*parse.ExternalFunction); ok {
			if ent, ok := l.knownFuncs[sym.Name]; ok && ent.gatewayIntrinsic && ent.intrinsicName != "" {
				rt := "void"
				switch len(sym.Type.Returns) {
				case 0:
				case 1:
					rt = ir.LLVMType(sym.Type.Returns[0])
				default:
					rt = ir.LLVMType(resultsType(sym.Type.Returns))
				}
				e.gatewayIntrinsicCall(in, ent.intrinsicName, ent.intrinsicArgs, rt, sym)
				return
			}
		}
	}
	if sym == nil || sym.Kind != check.SymFunction {
		if os.Getenv("OIR_WHY") != "" {
			fmt.Fprintf(os.Stderr, "oir-why: callee %s type %v ov %v mov %v fm %v cmo %v\n", calleeNameOf(call), l.cr.TypeOf[call], l.cr.Overload[call], l.cr.MethodOverload[call], l.cr.ForeignMethods[call], l.cr.CoreMethodOverload[call])
		}
		e.refuse("callee-%s", calleeNameOf(call))
	}
	fd, ok := sym.Decl.(*parse.FunctionDecl)
	// a function of this unit, a class's constructor included (called
	// like any function: it borrows its arguments and returns the new
	// object owned)
	// inside a consumed package's generic instance (foreignInstCR), a
	// function of that package: called by the name it links under
	foreignOwn := ok && l.foreignInstCR != nil && l.cr.Symbols[fd] != nil && !l.oirAuto.unit[fd]
	contractStub := ok && fd.Body == nil && !fd.Interface && !fd.IsExternal && !fd.IsSeparate && fd.IntrinsicName == ""
	if !ok || (!l.oirAuto.unit[fd] && (!foreignOwn || contractStub)) || l.oirBuilder().Enclosing(fd) != nil {
		if cfd, csym, ok := l.classFuncByArg(call); ok {
			// a consumed generic class's own function picked by its first
			// argument (`is_empty(q)` on a PriorityQueue)
			e.foreignGenericCall(in, call, cfd, csym)
			return
		}
		if contractStub && len(in.Pos) > 0 && in.Pos[0] >= 0 {
			// a contract's function called on a type parameter's value
			// (`CameraContract.start(cam, ...)` in an instance where T is
			// D435Camera): the implementation the instance's type gives,
			// the function of that name whose first parameter is the
			// value's type, of this unit or a consumed package's
			if os.Getenv("OIR_WHY") != "" {
				fmt.Fprintf(os.Stderr, "oir-why: contract call %s on %s (%v)\n", fd.Name.Name, typeName(e.ti[in.Pos[0]]), e.ti[in.Pos[0]] != nil && e.ti[in.Pos[0]].Kind == check.TkTypeParam)
			}
			if ifd, ient, isym, iok := l.contractImpl(fd, e.ti[in.Pos[0]]); iok {
				if !l.oirAuto.unit[ifd] {
					e.declareExtern(ient, isym)
				}
				var rt *check.TypeInfo = &check.TypeInfo{Kind: check.TkUnit}
				if len(isym.Type.Returns) == 1 {
					rt = isym.Type.Returns[0]
				}
				e.borrowedContractCall = true
				e.emitCall(in, call, ifd, isym.Type.Params, rt, ient.mangled, isym, in.Pos)
				return
			}
		}
		if ok && fd.Yields && fd.Body != nil && !fd.IsExternal && l.cr.Symbols[fd] == nil && mentionsTypeParamFn(sym.Type) {
			if _, has := l.funcByDecl[fd]; has {
				// a consumed package's generic generator (`indexed(names)`):
				// its instance, returning its stream (foreignGenericCall)
				e.foreignGenericCall(in, call, fd, sym)
				return
			}
		}
		if ok && fd.Ctor != nil && fd.Body != nil && l.cr.Symbols[fd] == nil && mentionsTypeParamFn(sym.Type) {
			if _, has := l.funcByDecl[fd]; has {
				var argExprs []parse.Expr
				for _, a := range call.Args {
					argExprs = append(argExprs, a.Value)
				}
				if l.callGetsInstance(fd, argExprs, call) {
					// a consumed generic class's constructor (`Bag()`,
					// typed by its destination, R-11-TYPEPARAM-3): its
					// instance over the call's types and the destination's
					// (instantiateCall), returning the new object owned
					e.foreignGenericCall(in, call, fd, sym)
					return
				}
			}
		}
		if os.Getenv("OIR_WHY") != "" {
			fmt.Fprintf(os.Stderr, "oir-why: callee-other %s at %v decl %T unit %v sym %v\n", calleeNameOf(call), call.Span, sym.Decl, ok && l.oirAuto.unit[fd], sym.Name)
		}
		e.refuse("callee-other-%s", calleeNameOf(call))
	}
	// the operands, parameter by parameter: a method-style call `v.f(…)`
	// passes its receiver first (the builder's first operand)
	pos := in.Pos
	switch fn := call.Func.(type) {
	case *parse.IdentExpr:
	case *parse.MemberExpr:
		gw := false
		if id, ok := fn.Object.(*parse.IdentExpr); ok {
			rs := l.cr.Refs[id]
			// `Gw.f(...)` of a bodied function of one of the unit's
			// gateways (§16.2, finding #497): a function of the unit,
			// called by the name it is mangled under (funcByDecl)
			gw = rs != nil && rs.Kind == check.SymGateway && fd.Body != nil
			// A qualified function of the current package and a concrete
			// contract function selected in a generic instance are plain calls.
			plain := rs != nil && rs.Kind == check.SymPackage && fd.Body != nil &&
				(viaContract || l.oirAuto.unit[fd])
			gw = gw || plain
			if !gw && rs != nil && (rs.Kind == check.SymPackage || rs.Kind == check.SymType || rs.Kind == check.SymGateway) {
				e.refuse("callee-qualified")
			}
		}
		if !gw {
			if l.cr.MethodOverload[call] == nil || len(in.Args) == 0 {
				e.refuse("callee-method")
			}
			pos = append([]int{in.Args[0].V}, in.Pos...)
		}
	default:
		e.refuse("callee-form")
	}
	ent, ok := l.funcByDecl[fd]
	if !ok && foreignOwn && fd.Body != nil && fd.IntrinsicName == "" {
		// a private function or constructor of the consumed package
		// whose instance this is: by the symbol it links under, as the
		// old path calls it (foreignFnEntry)
		if ext := l.foreignExtern(); ext != nil {
			ent, ok = l.foreignFnEntry(*ext, fd)
		}
	}
	if ok && e.runtimeExternal(fd, sym, ent) {
		// a runtime unit's own binding of a runtime symbol (`is external
		// "" "brava_rt_..."`, RuntimeCollections' kernels): words,
		// Booleans and raw addresses, nothing counted, called by the
		// symbol it links
		e.emitCall(in, call, fd, sym.Type.Params, returnType(l.cr, fd), ent.mangled, sym, pos)
		return
	}
	if ok && len(in.T) == 1 && e.vretDef(in) == fd {
		// a function whose result is held by value, called to define a
		// by-value variable: its `.sret` variant writes the result into the
		// variable's block (sub-step 7.4); any other call of it takes the
		// plain symbol and a heap cell
		if fg := e.fgroup[in.T[0]]; fg != nil && fg.inl != nil && l.sameHeld(e.ti[in.T[0]], returnType(l.cr, fd)) {
			e.sretBlock, e.sretInl = fg.value, fg
			e.emitCall(in, call, fd, sym.Type.Params, returnType(l.cr, fd), ent.mangled, sym, pos)
			if e.sretBlock != "" {
				panic("lower: a by-value call's result block was not used (value-representation step 7.4)")
			}
			if e.sretInl != nil {
				e.sretInl = nil // (a collected argument: the plain symbol, adopted by store)
			}
			return
		}
	}
	if ok && l.sretEligible(fd) && len(in.T) == 1 && (e.frame != nil || l.curSret != "") {
		// a function with a result-slot variant whose result is bound to
		// a frame local, is the frame temporary of the call (frameTemps:
		// an operand, an argument), or is returned by a result-slot
		// variant: its `.sret` writes the result into that block
		// (sretCallTo's conditions; R-14-NOALLOC-3)
		fr, mv := e.frameDest(b, ii, in.T[0])
		var checks []*oir.Instr
		toSret := false
		if fr == nil {
			if sfr, sc := e.sretDestPeek(b, ii, in.T[0]); sfr != nil {
				fr, checks, toSret = sfr, sc, true
			} else if tfr := e.frame[in.T[0]]; tfr != nil && e.frameTemp[in.T[0]] {
				fr = tfr
			}
		}
		if fr != nil && e.sretCallOK(call, sym, fr.c) {
			if toSret {
				for _, c := range checks {
					e.skip[c] = true
				}
				if e.sretMade == nil {
					e.sretMade = map[int]bool{}
				}
				e.sretMade[in.T[0]] = true
			} else if mv != nil {
				e.skip[mv] = true
			}
			e.sretBlock = fr.block
			e.emitCall(in, call, fd, sym.Type.Params, returnType(l.cr, fd), ent.mangled, sym, pos)
			return
		}
	}
	if ok && l.tupEligible(fd) && len(in.T) > 1 && e.frame != nil && e.tupCall(b, ii, in, call, fd, sym, ent, pos) {
		return
	}
	// (a function with a result-slot variant whose result is not bound to
	// a frame local: its plain variant, which returns the result owned,
	// as any function's; lowerFunction emits both)
	if why := calleeKindWhy(l, fd, ent, ok); why != "" {
		if os.Getenv("OIR_WHY") != "" {
			fmt.Fprintf(os.Stderr, "oir-why: %s callee-kind-%s %s\n", e.fd.Name.Name, why, calleeNameOf(call))
		}
		e.refuse("callee-kind-%s", why)
	}
	if sym.Type == nil || len(sym.Type.Params) != len(pos) || len(fd.Params) != len(pos) {
		e.refuse("callee-arity")
	}
	if foreignOwn && !mentionsTypeParamFn(sym.Type) {
		l.declareForeignFn(fd, ent)
	}
	mangled := ent.mangled
	ptypes := sym.Type.Params
	retTI := returnType(l.cr, fd)
	// generic by its declaration: inside an instance the class's type
	// parameter nodes are rebound to the instance's arguments, so the
	// callee's signature may read as concrete; its call is still its
	// instance's (instantiateCall), never the erased body's
	if mentionsTypeParamFn(sym.Type) || len(genericParamNamesIn(l.cr, fd, l.instOrigParam)) > 0 {
		// a generic of the unit called with concrete type arguments: its
		// instance (monomorphisation, finding #400), the parameters and
		// result substituted
		if _, ok := call.Func.(*parse.IdentExpr); !ok {
			e.refuse("callee-generic-form")
		}
		var argExprs []parse.Expr
		for _, a := range call.Args {
			argExprs = append(argExprs, a.Value)
		}
		name, subst, ok := l.instantiateCall(fd, ent.mangled, argExprs, call)
		if !ok {
			e.refuse("callee-generic")
		}
		mangled = name
		ptypes = make([]*check.TypeInfo, len(sym.Type.Params))
		for i, p := range sym.Type.Params {
			ptypes[i] = l.substSig(p, subst) // a generic class's instance
			if sigOpen(ptypes[i]) {
				e.refuse("callee-generic-param")
			}
		}
		if functionYields(fd) {
			// a generator's instance returns its stream (returnType), never
			// its yielded type: `yield from traverse(n.left)` inside a
			// consumed generic class's instance (#1270)
		} else if len(sym.Type.Returns) > 1 {
			// several results: their aggregate over the instance's types
			// (returnType's resultsType, the instance's own return)
			rs := make([]*check.TypeInfo, len(sym.Type.Returns))
			for i, r := range sym.Type.Returns {
				rs[i] = l.substSig(r, subst)
				if sigOpen(rs[i]) {
					e.refuse("callee-generic-results")
				}
			}
			retTI = resultsType(rs)
		}
		if len(sym.Type.Returns) == 1 && !functionYields(fd) {
			retTI = l.substSig(sym.Type.Returns[0], subst) // a generic class's instance
			if sigOpen(retTI) {
				e.refuse("callee-generic-result")
			}
		}
	}
	if mangled != ent.mangled {
		e.instCall = true
	}
	e.borrowedContractCall = viaContract
	e.emitCall(in, call, fd, ptypes, retTI, mangled, sym, pos)
}

// substSig is a generic callee's parameter or result type over the call's
// type arguments: a type parameter, a generic class's instance, a
// function type's parameters and results.
func (l *lowerer) substSig(t *check.TypeInfo, subst map[string]*check.TypeInfo) *check.TypeInfo {
	t = substTypeParams(t, subst)
	if sigOpen(t) {
		t = l.substInstance(t, subst, 0)
	}
	return libraryViewDeep(t, 0)
}

// libraryViewDeep is t with every collection Collections' own signatures
// spell with the library's `class List(T)` / `Set(T)` / `Map(K, V)` read
// as the built-in collection it names (R-17-COLL-3: one entity), at any
// depth: List's sublist operations take and return such types
// (`join(parts: List(List(T)), ...)`).
func libraryViewDeep(t *check.TypeInfo, depth int) *check.TypeInfo {
	if t == nil || depth > 8 {
		return t
	}
	v := check.LibraryCollectionView(t)
	if v != t {
		// LibraryCollectionView keeps the class's own element only
		el := libraryViewDeep(v.Elem, depth+1)
		if v.Kind == check.TkSequence && el != nil && el.Kind == check.TkChar && !el.CharSubset {
			return check.StringType() // List(CodePoint): one type (R-03-STRING-1)
		}
		out := *v
		out.Elem = el
		if el != nil {
			out.Params = []*check.TypeInfo{el}
		}
		if t.Kind == check.TkClass && v.Kind == check.TkCollection && len(t.Params) >= 2 {
			out.Key = libraryViewDeep(t.Params[0], depth+1)
			out.Value = libraryViewDeep(t.Params[1], depth+1)
			out.Elem = nil
			out.Params = []*check.TypeInfo{out.Key, out.Value}
		}
		return &out
	}
	switch t.Kind {
	case check.TkSequence, check.TkSet, check.TkRef:
		el := t.Elem
		if el == nil && len(t.Params) >= 1 {
			el = t.Params[0]
		}
		nel := libraryViewDeep(el, depth+1)
		if nel != el {
			out := *t
			out.Elem = nel
			out.Params = []*check.TypeInfo{nel}
			if t.Kind == check.TkRef {
				out.Params = t.Params
			}
			return &out
		}
	}
	return t
}

// sigOpen reports a type that still names a type parameter, a function
// type's included.
func sigOpen(t *check.TypeInfo) bool {
	return mentionsTypeParam(t) || (t != nil && t.Kind == check.TkFunc && mentionsTypeParamFn(t))
}

// calleeKindWhy names why a function of the unit is not called by the
// emitter's plain call (the refusal's detail), or "".
func calleeKindWhy(l *lowerer, fd *parse.FunctionDecl, ent funcEntry, ok bool) string {
	switch {
	case !ok:
		return "unmangled"
	case l.tupEligible(fd):
		return "tup"
	case functionYields(fd) && !fd.Yields:
		return "generator"
	case fd.IntrinsicName != "":
		return "intrinsic"
	case fd.IsExternal:
		return "external"
	case fd.IsSeparate:
		return "separate"
	case fd.Body == nil && !fd.Interface: // (an interface file's declaration is bodied in its unit's object)
		return "bodiless"
	}
	return ""
}

// emitCall emits the call of fd (mangled) with the operands pos, each
// fitted to its parameter type, and stores its result(s).
func (e *oirEmitter) emitCall(in *oir.Instr, call *parse.CallExpr, fd *parse.FunctionDecl, ptypes []*check.TypeInfo, retTI *check.TypeInfo, mangled string, sym *check.Symbol, pos []int) {
	l := e.l
	if len(ptypes) != len(pos) || len(fd.Params) != len(pos) {
		e.refuse("callee-arity")
	}
	// a collection class's own type in its package's signatures is the
	// built-in collection (builtinCollection)
	cp := make([]*check.TypeInfo, len(ptypes))
	var collectArgs map[int]value
	var collectDrops []func()
	finish := func() {
		for k := len(collectDrops) - 1; k >= 0; k-- {
			collectDrops[k]()
		}
	}
	for i, pt := range ptypes {
		cp[i] = l.builtinCollection(pt)
		if i < len(pos) && pos[i] >= 0 {
			// an Iterable(T) parameter takes the List it accumulates
			// (iterableList; iterableArg refuses any other argument)
			e.iterableArg(cp[i], pos[i])
			cp[i] = e.iterableList(cp[i])
			if at, pk := e.ti[pos[i]], cp[i]; at != nil && pk != nil && pk.Kind == check.TkSet && !check.IsBounded(pk) &&
				at.Kind == check.TkSequence && e.ll[pos[i]] == "ptr" && e.frame[pos[i]] == nil {
				// a stream or a List a Set parameter collects (`width(gen())`,
				// R-09-IDX-8, FX13 #1232): the Set of its elements, ascending
				// and distinct (seqToSet, its own references), lent to the
				// call and dropped after it (a raise of the call drops it too)
				if el := setElemType(pk); el != nil && !mentionsTypeParam(el) {
					if collectArgs == nil {
						collectArgs = map[int]value{}
					}
					set := value{reg: l.seqToSet(e.load(pos[i]).reg, el), ty: "ptr"}
					collectArgs[i] = set
					e.p6Own(func() { e.drop(set, pk) })
					collectDrops = append(collectDrops, func() {
						e.p6OwnEnd()
						e.drop(set, pk)
					})
					continue
				}
			}
			if at, pk := e.ti[pos[i]], cp[i]; at != nil && pk != nil && (pk.Kind == check.TkSequence || pk.Kind == check.TkSet) &&
				(at.Kind == check.TkClass || (pk.Kind == check.TkSet && isCollKind(at.Kind) && at.Kind != check.TkSet)) {
				// an Iterable object, or a stream / List a Set parameter
				// collects (FX13 #1232: the old path's bindCollect makes
				// the parameter's collection): not carried here. A Set
				// given to a Core function's List parameter is read as
				// the List of its elements, ascending (its seq), as the
				// old path passes it
				e.refuse("arg-collect-%s-%s", typeName(at), typeName(pk))
			}
		}
	}
	ptypes, retTI = cp, l.builtinCollection(retTI)
	for i, pt := range ptypes {
		if i < len(pos) && e.witness[pos[i]] != nil {
			if ll := ir.LLVMType(pt); ll == "" || ll == "void" {
				e.refuse("callee-type-param-slot")
			}
			continue // a type argument's slot (its zero, below)
		}
		if e.llOf(pt) == "" {
			e.whyCalleeParam(call, i, pt)
			e.refuse("callee-param-%s", typeName(pt)) // a representation outside the slice (a word, a wide Integral)
		}
	}
	off := len(pos) - len(call.Args)
	for i, a := range call.Args {
		if a.Name.Name != "" && (i+off >= len(fd.Params) || fd.Params[i+off].Name.Name != a.Name.Name) {
			e.refuse("call-arg-named-order")
		}
	}
	var args []string
	if e.envArg != "" {
		args = append(args, "ptr "+e.envArg) // a nested function's environment
	}
	// the parameters fd takes by move (finding #1277): the call hands the
	// callee the references the OIR consumes, in parameter order
	ownM := e.ownedEntry(fd)
	if e.borrowedContractCall {
		e.borrowedContractCall = false
		ownM = nil
	}
	instCall := e.instCall
	if e.instCall {
		e.instCall = false
		// a generic function's instance (rule P over generic functions):
		// a parameter the mask owns is owned where the argument's kind is
		// a counted, not Releasable one, as the instance's body decided
		// from the same kind (oir.Builder.OwnedBit, instanceOwnedSplit)
		if ownM != nil {
			eff := make([]bool, len(ownM))
			any := false
			for i, o := range ownM {
				if o && i < len(pos) && pos[i] >= 0 && pos[i] < len(e.f.Vars) && l.oirBuilder().OwnedBit(fd, e.f.Vars[pos[i]].Kind) {
					eff[i] = true
					any = true
				}
			}
			ownM = nil
			if any {
				ownM = eff
			}
		}
	}
	// `x = f(…, x, …)`: f's sole variant takes x by move (sole.go, finding
	// #2285); else the borrowing symbol, and x dropped after the call
	soleM, soleSym := e.soleCall(in, fd, mangled, instCall, ownM)
	soleSkip := -1
	if soleM != nil {
		ownM = soleM
	} else if drop := e.soleFallback(in, pos); drop != nil {
		soleSkip = pos[in.Sole-1]
		defer func() {
			if r := recover(); r != nil {
				panic(r)
			}
			drop()
		}()
	}
	// a by-value argument of a payload-pointer parameter: the callee's
	// by-value-parameter variant (sub-step 7.5, inline_value_vp.go), which
	// takes the block's address as the borrowed value and the owned
	// parameters as the owned entry does, under its one symbol
	mangled, vpV := e.vpCallee(in, fd, mangled, soleM, soleSkip, instCall)
	var consumed []int
	if ownM != nil {
		if e.envArg != "" || len(ownM) != len(pos) {
			e.refuse("owned-call-form")
		}
		for _, a := range in.Args {
			if a.M == oir.Consume && e.ll[a.V] == "ptr" && !e.linear[a.V] && a.V != soleSkip {
				consumed = append(consumed, a.V)
			}
		}
		n := 0
		for _, o := range ownM {
			if o {
				n++
			}
		}
		if len(consumed) != n {
			e.refuse("owned-call-operands") // the OIR consumes other operands than the callee takes
		}
	}
	// The consumed operands move into the call only at the call itself: a
	// conversion of an argument before it that raises (a range check)
	// leaves them in their slots, so its landing drops them.
	heldUntilCall := len(consumed) > 0
	if heldUntilCall {
		held := append([]int(nil), consumed...)
		takes := in.Takes
		e.p6Own(func() {
			for _, v := range held {
				e.drop(e.load(v), e.ti[v])
				if takes && e.loanSlot(v) {
					// a loan the call was to take (rule L): dropped here,
					// given back null
					e.emit("store ptr null, ptr %s", e.slot[v])
				}
			}
		})
	}
	nextOwned := 0
	for i, v := range pos {
		if ownM != nil && ownM[i] {
			v = consumed[nextOwned]
			nextOwned++
		}
		e.iterableArg(ptypes[i], v)
		if fd.Params[i].Mutable {
			args = append(args, e.loanArg(fd, call, i, i < off || !call.Args[i-off].Mutable, v, ptypes[i], vpV))
			continue
		}
		pt := ir.LLVMType(ptypes[i])
		if e.witness[v] != nil {
			// a type argument's slot: no value (the old path's null
			// witness), its zero
			args = append(args, pt+" "+llZero(pt))
			continue
		}
		if set, ok := collectArgs[i]; ok {
			args = append(args, "ptr "+set.reg) // the collected Set
			continue
		}
		src := e.load(v)
		e.checkDebugScalarBinding(v, src, ptypes[i]) // an argument is a binding (R-02-ARITH-4)
		x := e.fit(src, e.ti[v], ptypes[i], pt)
		args = append(args, pt+" "+x.reg)
	}
	if heldUntilCall {
		e.p6OwnEnd()
	}
	if in.Takes {
		// rule L (oir termUses): a `mutable` parameter whose reference
		// the call takes, on its panic edge too, leaves the caller's slot
		// null from the call on, so that the panic exit gives the loan back
		// droppable (the caller's drop of null does nothing); the normal path
		// rebinds it
		for _, a := range in.Args {
			if a.M == oir.Consume && e.loanSlot(a.V) {
				e.emit("store ptr null, ptr %s", e.slot[a.V])
			}
		}
	}
	if len(collectDrops) > 0 && e.sretInl != nil {
		// a collected argument: the plain symbol, its heap result adopted
		e.sretBlock, e.sretInl = "", nil
	}
	if len(collectDrops) > 0 && (e.sretBlock != "" || len(in.T) > 1) {
		e.refuse("arg-collect-form")
	}
	if e.sretBlock != "" {
		// the result-slot variant, the frame block first (sretRewrite);
		// the result is the block. The variant is emitted with the owned
		// convention under its one symbol
		l.sretCall, l.sretDest = call, e.sretBlock
		name, parts, _ := l.sretRewrite(call, fd, mangled, args)
		e.sretBlock = ""
		if ownM != nil {
			e.ownCalls[name] = append([]bool{false}, ownM...)
		}
		r := e.reg()
		leave := e.freezeBracket(fd)
		e.emit("%s = call ptr %s(%s)", r, name, strings.Join(parts, ", "))
		leave()
		if inl := e.sretInl; inl != nil {
			// the result is in the variable's block
			e.sretInl = nil
			finish()
			e.storeSret(in.T[0], inl, r)
		}
		return
	}
	rt := ir.LLVMType(retTI)
	if ownM == nil && len(in.T) <= 1 {
		// a read (or write) of a layout the compiler builds, a runtime
		// function calling another: inline (rt_accessors.go)
		vals := make([]value, len(args))
		for i, a := range args {
			k := strings.LastIndexByte(a, ' ')
			vals[i] = value{reg: a[k+1:], ty: a[:k]}
		}
		if r, ok := l.inlineAccessorCall(mangled, vals); ok {
			if r != "" {
				if len(in.T) != 1 || rt != e.ll[in.T[0]] {
					e.refuse("call-result-type-%s", rt)
				}
				e.store(in.T[0], l.singleResult(value{reg: r, ty: rt}, l.cr.TypeOf[call]))
			}
			finish()
			return
		}
	}
	if soleSym != "" {
		// the sole variant (sole.go), owned at ownM's positions
		mangled = soleSym
		e.ownCalls[mangled] = ownM
		l.declareOwnEntry(mangled, rt, args)
	} else if vpV {
		e.vpDeclare(ownM, mangled, rt, args)
	} else if n, ok := e.rebindsTemplate(in, fd, ptypes, retTI, mangled, pos, instCall, ownM); ok {
		// `x = C(from x, …)` with x dropped right after: the template
		// constructor's in-place variant (finding #2256, rebind.go), which
		// takes its parameters as the owned entry does, and the count of
		// the template's known holders last (#2273)
		mangled = reuseName(mangled)
		args = append(args, "i64 "+n)
		if ownM != nil {
			e.ownCalls[mangled] = ownM
		}
		l.declareOwnEntry(mangled, rt, args)
	} else if ownM != nil {
		// the owned entry of the function (ownedWrapper)
		mangled = e.declareOwned(mangled, ownM, rt, args)
	} else if e.borCall[in] {
		// a projection read as a borrow: its borrowing variant (borrow_result.go)
		mangled = e.declareBor(in, fd, mangled, rt, args, instCall || e.sretBlock != "" || len(collectDrops) > 0 || soleSym != "" || vpV)
	}
	if rt == "void" {
		if len(in.T) != 0 {
			e.refuse("call-results")
		}
		leave := e.freezeBracket(fd)
		e.emit("call void %s(%s)", mangled, strings.Join(args, ", "))
		leave()
		finish()
		return
	}
	if len(in.T) > 1 {
		if retTI.Kind != check.TkResults || len(fd.Returns) != len(in.T) || len(sym.Type.Returns) != len(in.T) {
			e.refuse("call-results")
		}
		agg := e.reg()
		leave := e.freezeBracket(fd)
		e.emit("%s = call %s %s(%s)", agg, rt, mangled, strings.Join(args, ", "))
		leave()
		e.unpack(agg, rt, in.T, retTI.Params) // (the instance's result types, retTI)
		return
	}
	if len(in.T) != 1 {
		e.refuse("call-results")
	}
	if rt != e.ll[in.T[0]] {
		e.refuse("call-result-type-%s-%s", rt, e.ll[in.T[0]])
	}
	r := e.reg()
	leave := e.freezeBracket(fd)
	e.emit("%s = call %s %s(%s)", r, rt, mangled, strings.Join(args, ", "))
	leave()
	finish()
	e.store(in.T[0], l.singleResult(value{reg: r, ty: rt}, l.cr.TypeOf[call]))
}

// freezeBracket brackets the call `main` makes of the steady-state function
// of a program of the fixed mode (R-14-NOALLOC-10): the thread is frozen
// from the first instruction of the call to its return, so a request for
// memory the Store would take from the region in between is fatal
// (Runtime/freeze.brava). It emits the entering call and returns the
// function that emits the leaving one; any other call gets a no-op. A
// steady-state function that panics out of the call leaves the thread
// frozen, which only a `try` of `main` around the call can observe.
func (e *oirEmitter) freezeBracket(fd *parse.FunctionDecl) func() {
	l := e.l
	if !e.isMain || l.runtime || l.cr == nil || l.cr.SteadyStateFunction == "" ||
		fd.Name.Name != l.cr.SteadyStateFunction || !l.oirAuto.unit[fd] || l.oirBuilder().Enclosing(fd) != nil {
		return func() {}
	}
	l.emitRTCall("void @brava_rt_freeze_enter()")
	return func() { l.emitRTCall("void @brava_rt_freeze_leave()") }
}

// isFormatToString reports `Format.to_string(x)` (lowerToStringCall's
// package-qualified form).
func isFormatToString(l *lowerer, call *parse.CallExpr) bool {
	mem, ok := call.Func.(*parse.MemberExpr)
	if !ok || mem.Member.Name != "to_string" || len(call.Args) != 1 || call.Args[0].Name.Name != "" {
		return false
	}
	obj, ok := mem.Object.(*parse.IdentExpr)
	if !ok || obj.Name.Name != "Format" {
		return false
	}
	ps := l.cr.Refs[obj]
	return ps != nil && ps.Kind == check.SymPackage
}

// llZero is the zero constant of an LLVM type.
func llZero(ty string) string {
	switch {
	case ty == "ptr":
		return "null"
	case ty == "double" || ty == "float":
		return "0.0"
	case strings.HasPrefix(ty, "{") || strings.HasPrefix(ty, "["):
		return "zeroinitializer"
	}
	return "0"
}

var classArithOps = map[scan.TokenKind]string{scan.PLUS: "+", scan.MINUS: "-", scan.STAR: "*"}

// tryAttr emits the total narrowing `T'try(x)` (R-02-ATTR-12) of an
// integer range, a glyph subset or an enumeration subset (tryWindowV),
// and of `CodePoint'try(c)`; a digits or delta T, a glyph enumeration
// from a code point and `Position(xs)'try(n)` (whose xs the call names
// in its callee) are not carried.
func (e *oirEmitter) tryAttr(in *oir.Instr, call *parse.CallExpr, a *parse.AttrExpr) {
	l := e.l
	if len(call.Args) != 1 || len(in.Pos) != 1 || len(in.T) != 1 || call.Args[0].Name.Name != "" {
		e.refuse("try-form")
	}
	xs := ""
	if check.PositionTypeCall(a.X) != nil {
		// `Position(xs)'try(n)`: 1 <= n <= count(xs) (R-02-POS-3); xs is
		// the call's first read (the builder's)
		if len(in.Args) < 2 || e.ll[in.Args[0].V] != "ptr" {
			e.refuse("try-position")
		}
		xs = e.load(in.Args[0].V).reg
	}
	optTI := l.cr.TypeOf[call]
	if optTI == nil || optTI.Kind != check.TkRef || optTI.Elem == nil {
		e.refuse("try-untyped")
	}
	optTy := ir.LLVMType(optTI)
	if optTy != e.ll[in.T[0]] {
		e.refuse("try-type")
	}
	elem := optTI.Elem
	v, vt := e.plain(in.Pos[0])
	if cv := check.ExactConversionOf(l.cr, call.Args[0].Value); cv != nil && cv.Kind == check.ExactTry {
		e.store(in.T[0], l.exactTryV(v, cv, optTy)) // `T'try(x to U)` (R-02-UNIT-10)
		return
	}
	argTI := l.exprTypeInfo(call.Args[0].Value)
	if vt != nil && e.llOf(vt) == "i128" {
		argTI = vt
	}
	var r value
	argE := call.Args[0].Value
	if xs == "" && l.tryExact(argE, argTI, elem) && isIntType(v.ty) {
		// a word or 128-bit source or target, on exact values
		// (tryExactV, FX14)
		e.store(in.T[0], l.tryExactV(v, argE, argTI, elem, optTy))
		return
	}
	viaCore := func(core func() value) value {
		// (lowerTryReal / lowerTryDelta / lowerTryGlyph on the OIR's
		// operand: a scalar in, an inline option out)
		if v.ty == "ptr" || strings.HasPrefix(v.ty, "{") {
			e.refuse("try-operand-%s", v.ty)
		}
		rv, ok := e.oldCore(call, map[parse.Expr]value{argE: v}, func() (value, bool) { return core(), true })
		if !ok {
			e.refuse("try-core")
		}
		return rv
	}
	switch {
	case elem.Kind == check.TkReal:
		r = viaCore(func() value { return l.lowerTryReal(argE, argTI, elem, optTy) })
	case elem.Kind == check.TkDecimal:
		r = viaCore(func() value { return l.lowerTryDelta(argE, argTI, elem, optTy) })
	case elem.Kind == check.TkChar && !elem.CharSubset:
		r = l.buildOptional(optTy, "true", l.widenIntTypedI64(v, argTI), "i64", ir.LLVMType(elem))
	case elem.Kind == check.TkEnum && argTI != nil && argTI.Kind == check.TkChar:
		r = viaCore(func() value { return l.lowerTryGlyph(argE, argTI, elem, optTy) })
	default:
		if v.ty == "i1" {
			// a Boolean source is the range 0 .. 1 (R-02-CONV-2, FX14
			// #1242: `T'try` narrows to every integer range type)
			r := e.reg()
			e.emit("%s = zext i1 %s to i64", r, v.reg)
			v = value{reg: r, ty: "i64"}
		}
		if v.ty != "i64" && v.ty != "i128" && v.ty != "i8" && v.ty != "i32" {
			e.refuse("try-arg-%s", v.ty)
		}
		if _, _, ok := boundsOf(elem); !ok && xs == "" {
			e.refuse("try-bounds")
		}
		n := ""
		if pin, ok := e.pins[in.Pin]; ok && xs != "" && in.Pin > 0 {
			// a list a loop holds (hoistUnique): its pinned length word
			n = e.reg()
			e.emit("%s = load i64, ptr %s", n, pin.n)
		}
		r = l.tryWindowVN(v, argTI, elem, optTy, xs, n)
	}
	e.store(in.T[0], r)
}

// roundTo emits `round(x, to = T, mode = m)` (lowerRoundTo's unfused
// form, roundToV); false when the call has no `to`.
func (e *oirEmitter) roundTo(in *oir.Instr, call *parse.CallExpr) bool {
	l := e.l
	vi, mi, hasTo := -1, -1, false
	for i, a := range call.Args {
		switch {
		case a.Name.Name == "to":
			hasTo = true
		case a.Name.Name == "mode":
			mi = i
		case a.Name.Name == "x" || (a.Name.Name == "" && i == 0):
			vi = i
		case a.Name.Name == "":
			mi = i
		}
	}
	if !hasTo {
		return false
	}
	if vi < 0 || mi < 0 || len(in.T) != 1 || len(in.Pos) != len(call.Args) {
		e.refuse("round-to-form")
	}
	dst := l.cr.TypeOf[call]
	if dst != nil && dst.Kind == check.TkTypeParam && len(in.T) == 1 {
		dst = e.ti[in.T[0]] // `to = U`: the instance's type (#3101)
	}
	if dst == nil || (dst.Kind != check.TkDecimal && dst.Kind != check.TkReal) {
		e.refuse("round-to-type")
	}
	if f, ok := l.cr.RoundFolds[call]; ok && dst.Kind == check.TkReal {
		// a static operand rounded once from its exact value (finding #2925)
		r := value{reg: fmt.Sprintf("0x%016X", math.Float64bits(f)), ty: "double"}
		l.emitFloatBoundCheckNamed(r.reg, dst, "RangeOverflow")
		if r.ty != e.ll[in.T[0]] {
			r = e.fit(r, dst, e.ti[in.T[0]], e.ll[in.T[0]])
		}
		e.store(in.T[0], r)
		return true
	}
	if bin, ok := fusedRoundOperand(l, call.Args[vi].Value, dst); ok && (e.fusedBin[in] != nil || !unitScaled(bin)) {
		// one rounding of the exact product, quotient or power
		// (lowerRoundTo's fused forms): the operation's operands, its
		// own instruction not emitted (fusedRounds)
		bi := e.fusedBin[in]
		if bi == nil || len(bi.Args) == 0 || len(bi.Args) > 2 {
			e.refuse("round-to-fused")
		}
		mode := l.widenIntTypedI64(e.load(in.Pos[mi]), nil)
		lhs, _ := e.plain(bi.Args[0].V)
		var r value
		if bin.Op == scan.STARSTAR {
			n, ok := deltaPowExponent(bin.Right)
			if !ok {
				e.refuse("round-to-fused-power")
			}
			r = l.emitDeltaPowRounded(coerce(l.b, lhs, "i128"), l.cr.TypeOf[bin.Left].DecScale, n, dst, mode)
		} else {
			rhs, _ := e.plain(bi.Args[len(bi.Args)-1].V) // (`a * a`: one operand read twice)
			ctx := l.deltaContextFor(bin.Left, bin.Right)
			r = l.emitDeltaMulDivRounded(bin.Op, coerce(l.b, lhs, "i128"), coerce(l.b, rhs, "i128"), ctx.DecScale, dst, mode)
		}
		if r.ty != e.ll[in.T[0]] {
			r = e.fit(r, dst, e.ti[in.T[0]], e.ll[in.T[0]])
		}
		e.store(in.T[0], r)
		return true
	}
	v, _ := e.plain(in.Pos[vi])
	mode := l.widenIntTypedI64(e.load(in.Pos[mi]), nil)
	r := l.roundToV(v, l.exprTypeInfo(call.Args[vi].Value), dst, mode)
	if r.ty != e.ll[in.T[0]] {
		r = e.fit(r, dst, e.ti[in.T[0]], e.ll[in.T[0]])
	}
	e.store(in.T[0], r)
	return true
}

// fusedRoundOperand: x, the value of `round(x, to = T, mode)` with T a
// delta type, is an operation rounded once from its exact result
// (lowerRoundTo's fused forms): a power of a delta base, or a product or
// quotient in a delta context.
func fusedRoundOperand(l *lowerer, x parse.Expr, dst *check.TypeInfo) (*parse.BinaryExpr, bool) {
	bin, ok := x.(*parse.BinaryExpr)
	if !ok || dst == nil || dst.Kind != check.TkDecimal || check.ExactConversionOf(l.cr, x) != nil {
		return nil, false
	}
	switch bin.Op {
	case scan.STARSTAR:
		return bin, isExactDecimalLHS(l.cr, bin.Left)
	case scan.STAR, scan.SLASH:
		return bin, l.deltaContextFor(bin.Left, bin.Right) != nil
	}
	return nil, false
}

// fusedRounds finds each fused `round(a op b, to = T, mode)` (fusedRoundOperand):
// the instruction computing `a op b`, whose one use is the round, is not
// emitted (e.skip); the round computes from its operands.
func (e *oirEmitter) fusedRounds() {
	e.fusedBin = map[*oir.Instr]*oir.Instr{}
	uses := map[int]int{}
	def := map[int]*oir.Instr{}
	for _, b := range e.f.Blocks {
		for _, in := range b.Instrs {
			for _, a := range in.Args {
				uses[a.V]++
			}
			for _, t := range in.T {
				def[t] = in
			}
		}
		uses[b.Term.X]++
		for _, x := range b.Term.Xs {
			uses[x]++
		}
	}
	for _, b := range e.f.Blocks {
		for _, in := range b.Instrs {
			call, ok := in.Src.(*parse.CallExpr)
			if !ok || in.Class != oir.CCall || calleeNameOf(call) != "round" || len(in.Pos) != len(call.Args) {
				continue
			}
			vi, hasTo := -1, false
			for i, a := range call.Args {
				switch {
				case a.Name.Name == "to":
					hasTo = true
				case a.Name.Name == "x" || (a.Name.Name == "" && i == 0):
					vi = i
				}
			}
			if !hasTo || vi < 0 || in.Pos[vi] < 0 {
				continue
			}
			bin, ok := fusedRoundOperand(e.l, call.Args[vi].Value, e.l.cr.TypeOf[call])
			if !ok || unitScaled(bin) {
				continue
			}
			v := in.Pos[vi]
			bi := def[v]
			if bi == nil || bi.Src != parse.Node(bin) || len(bi.T) != 1 || uses[v] != 1 {
				continue
			}
			e.fusedBin[in] = bi
			e.skip[bi] = true
		}
	}
}

func (e *oirEmitter) countV(v value, ti *check.TypeInfo) value {
	ti = check.AsList(ti) // a String's count is its List's
	r := e.reg()
	switch {
	case ti != nil && (ti.Kind == check.TkSequence || ti.Kind == check.TkSet) && e.llOf(ti) == "ptr":
		r = e.l.seqCount(v.reg)
	case ti != nil && ti.Kind == check.TkCollection && e.llOf(ti) == "ptr":
		// a Map's seq holds a key and a value per entry (lowerCollectionCount)
		n := e.l.seqCount(v.reg)
		e.emit("%s = sdiv i64 %s, 2", r, n)
	case ti != nil && e.isRangeVal(ti) && ir.IsRangeRep(v.ty):
		// `count(r)` of a range value: its `'count` (FX2's rangeCount: 0
		// when empty, the members of a type with holes, RangeOverflow
		// past the word)
		return e.l.rangeCount(e.rangePartsV(v, ti))
	case ti != nil && ti.Kind == check.TkClass && check.IsBounded(ti) && v.ty == "ptr":
		// `count(q)` of a BoundedPriorityQueue (R-17-BOUNDED-2): its
		// PriorityQueue's count, the length of the heap sequence in its
		// `items` field (collections_priority_queue.brava; the old path's
		// emitBoundedCheck reads the same slot)
		gl, ok := e.l.layoutForTypeInfo(ti)
		if !ok {
			e.refuse("count-class-layout")
		}
		slot, ok := gl.fieldIndex("items")
		if !ok {
			e.refuse("count-class-items")
		}
		fp, heap := e.l.fieldGEP(gl, v.reg, slot), e.reg()
		e.l.b.EmitLoad(ir.Load{Dst: heap, Ty: "ptr", Addr: fp})
		r = e.l.seqCount(heap)
	default:
		e.refuse("count-%s", typeName(ti))
	}
	return value{reg: r, ty: "i64"}
}

// collCall is a universe collection operation.
func (e *oirEmitter) collCall(b *oir.Block, ii int, in *oir.Instr, call *parse.CallExpr) {
	l := e.l
	name := calleeNameOf(call)
	if m, method := call.Func.(*parse.MemberExpr); method && e.pkgQualified(m) == "" {
		// the method form `xs.op(args)`: the receiver is the builder's
		// first operand, the call's first parameter
		if len(in.Args) == 0 || len(in.Pos) != len(call.Args) {
			e.refuse("%s-method-form", name)
		}
		mi := *in
		mi.Pos = append([]int{in.Args[0].V}, in.Pos...)
		in = &mi
	}
	switch name {
	case "abs", "min", "max":
		if _, method := call.Func.(*parse.MemberExpr); !method && name != "abs" && len(in.Pos) == 1 && len(in.T) == 1 && l.freeAggregateAsMethod(call) != nil {
			// `max(xs)` of a List without `use Query`: the aggregate the
			// method form names (freeAggregateAsMethod, finding #1161),
			// lowerMinMax's value core over the borrowed source
			if lt := e.ti[in.Pos[0]]; lt != nil && (lt.Kind == check.TkSequence || lt.Kind == check.TkSet) {
				// (a Set's seq holds its elements ascending, as a List's)
				mi := *in
				mi.Args, mi.Pos = []oir.Arg{{V: in.Pos[0], M: oir.Val}}, nil
				e.queryOp(&mi, call, name)
				return
			}
		}
		// over one scalar type (lowerScalarAbsMinMax, the old chain's
		// last arm): the argument's type, an abs leaving it checked
		if len(in.T) != 1 || len(in.Pos) != len(call.Args) || l.cr.ExprTypes[call] == nil {
			e.refuse("%s-form", name)
		}
		var args []value
		for _, p := range in.Pos {
			v, vt := e.plain(p)
			if vt == nil || v.ty == "ptr" || strings.HasPrefix(v.ty, "{") {
				e.refuse("%s-arg-%s", name, v.ty)
			}
			args = append(args, v)
		}
		r, ok := l.lowerScalarAbsMinMax(call, name, args)
		if !ok {
			e.refuse("%s-kind", name)
		}
		e.store(in.T[0], e.fit(r, l.cr.ExprTypes[call], e.ti[in.T[0]], e.ll[in.T[0]]))
	case "count":
		if len(in.Pos) != 1 || len(in.T) != 1 {
			e.refuse("count-form")
		}
		if ct := e.ti[in.Pos[0]]; ct != nil && ct.Kind == check.TkClass {
			if fd, fsym, ok := l.classFuncByArg(call); ok {
				// `count(q)` of a consumed generic class with its own
				// count (a PriorityQueue): that function's instance
				e.foreignGenericCall(in, call, fd, fsym)
				return
			}
		}
		x, xt := e.plain(in.Pos[0])
		e.store(in.T[0], e.fit(e.countV(x, xt), integralTI, e.ti[in.T[0]], e.ll[in.T[0]]))
	case "is_empty":
		// a built-in collection is empty iff its seq length is 0
		// (lowerCollIsEmpty); the collection borrowed
		if len(in.Pos) != 1 || len(in.T) != 1 || e.ll[in.T[0]] != "i1" {
			e.refuse("is_empty-form")
		}
		ct := e.ti[in.Pos[0]]
		if ct == nil || !isCollKind(ct.Kind) || e.llOf(ct) != "ptr" {
			e.refuse("is_empty-of-%s", typeName(ct))
		}
		x := e.load(in.Pos[0])
		n, r := e.reg(), e.reg()
		n = l.seqCount(x.reg)
		e.emit("%s = icmp eq i64 %s, 0", r, n)
		e.store(in.T[0], value{reg: r, ty: "i1"})
	case "append":
		if len(in.Pos) != 2 || len(in.T) != 1 {
			e.refuse("append-form")
		}
		xs, el := in.Pos[0], in.Pos[1]
		lt := e.ti[xs]
		if lt == nil || lt.Kind != check.TkSequence || e.llOf(lt) != "ptr" || e.ti[in.T[0]] == nil || e.ti[in.T[0]].Kind != check.TkSequence {
			e.refuse("append-%s", typeName(lt))
		}
		et := setElemType(lt)
		if e.ti[el] == nil || e.llOf(et) == "" {
			e.refuse("append-elem")
		}
		var ev value
		if lit, ok := call.Args[len(call.Args)-1].Value.(*parse.StringLiteral); ok && et.Kind == check.TkChar && !lit.IsFmt &&
			check.GlyphLiteralCode(lit) >= 0 && check.IsCodePointList(e.ti[el]) {
			// a one-glyph literal appended to a List(CodePoint)
			// (`append(held, "!")`, R-02-CODE-2): its code point
			ev = value{reg: fmt.Sprint(check.GlyphLiteralCode(lit)), ty: "i64"}
		} else {
			src := e.load(el)
			ev = e.bindStore(el, src, et, e.llOf(et))
		}
		// the element is borrowed (D-RC-12): the new slot takes its own
		// reference; an element temporary dropped right after the call
		// gives the slot its own instead (a move: the copy and the drop
		// cancel, as a borrowed projection's do)
		own := false
		if d := e.droppedAfter(b, ii, el); d != nil && e.countedTI(et) && !e.borrowed[el] && !e.mutable[el] && e.f.Vars[el].Name == "" {
			e.skip[d] = true
		} else {
			// a frame local's heap copy moves into the slot (#2290, #2296)
			if !e.takeEscapeCopy(el, ev) {
				e.dup(ev, et)
			}
			own = true
		}
		// (propagation by return: the slot's own reference is given back
		// if the append raises)
		if own {
			e.p6Own(func() { e.drop(ev, et) })
			defer e.p6OwnEnd()
		}
		slot := slotEncode(l.b, ev)
		if e.loanAppend(b, ii, in, xs, lt, slot) || e.frameAppend(b, ii, in, xs, lt, slot) {
			return
		}
		if e.frameFromUpdate(b, ii, in, xs, lt, func(cur value, inPlace bool) value {
			l.emitRTCall("void @brava_rt_seq_append(ptr %s, i64 %s)", cur.reg, slot)
			return cur
		}) {
			return // `ys = append(xs, v)` into a frame local: built in its block (R-14-NOALLOC-3)
		}
		// D-RC-4 (docs/spec/design/rc_reliability.md 2.2): `xs = append(xs, v)` with xs
		// dead after the call is `isunique(xs) ? push in place : copy`,
		// decided at run time. The OIR's shape: the call borrows xs, then
		// xs's old value is dropped and the result moved into xs.
		t := in.T[0]
		if drop, mv := e.rebindAfter(b, ii, xs, t); drop != nil {
			e.skip[drop], e.skip[mv] = true, true
			l.ensureStoreHelpers()
			cur := e.load(xs)
			u := e.reg()
			e.emit("%s = call i1 @brava_store_unique(ptr %s)", u, cur.reg)
			inL, cpL, jn := l.b.FreshLabel("o.inplace"), l.b.FreshLabel("o.copy"), l.b.FreshLabel("o.appended")
			e.emit("br i1 %s, label %%%s, label %%%s", u, inL, cpL)
			l.b.StartBlock(inL)
			l.emitRTCall("void @brava_rt_seq_append(ptr %s, i64 %s)", cur.reg, slot)
			e.emit("br label %%%s", jn)
			l.b.StartBlock(cpL)
			r := e.reg()
			l.emitRTCallAssign(r, "ptr @brava_rt_seq_append_persistent(ptr %s, i64 %s)", cur.reg, slot)
			e.dropReplaced(cur, lt, xs)
			e.store(xs, value{reg: r, ty: "ptr"})
			e.emit("br label %%%s", jn)
			l.b.StartBlock(jn)
			return
		}
		if mv := e.linearRebindAfter(b, ii, in, xs, t); mv != nil {
			// `hs = append(hs, h)` of a Releasable List (a `with mutable`
			// binding or its loan): the append consumes hs and its result
			// is moved straight back. The List is its holder's alone unless
			// it is static storage (the empty literal): in place when its
			// count says it is the sole holding, else the copy that
			// replaces it (D-RC-4, R-00-MUTABLE-18, finding #2275)
			e.skip[mv] = true
			l.ensureStoreHelpers()
			cur := e.load(xs)
			u := e.reg()
			e.emit("%s = call i1 @brava_store_unique(ptr %s)", u, cur.reg)
			inL, cpL, jn := l.b.FreshLabel("o.lin.inplace"), l.b.FreshLabel("o.lin.copy"), l.b.FreshLabel("o.lin.done")
			e.emit("br i1 %s, label %%%s, label %%%s", u, inL, cpL)
			l.b.StartBlock(inL)
			l.emitRTCall("void @brava_rt_seq_append(ptr %s, i64 %s)", cur.reg, slot)
			e.emit("br label %%%s", jn)
			l.b.StartBlock(cpL)
			r := e.reg()
			l.emitRTCallAssign(r, "ptr @brava_rt_seq_append_persistent(ptr %s, i64 %s)", cur.reg, slot)
			e.dropReplaced(cur, lt, xs)
			e.store(xs, value{reg: r, ty: "ptr"})
			e.emit("br label %%%s", jn)
			l.b.StartBlock(jn)
			return
		}
		if x, ok := e.fieldAppendDefer(b, ii, xs, t, et); ok {
			// `items = append(old.items, v)` in a template constructor's
			// in-place variant: the field rebuilt from itself (rebind.go,
			// finding #2281)
			e.fieldAppend(xs, t, x, lt, slot)
			return
		}
		if rb := e.elemRebindAfter(b, ii, xs, t); rb != nil && !e.linear[xs] {
			// `c[k] = append(c[k], v)`: the element rebuilt from itself,
			// in place under its container's sole holding (rebind.go,
			// finding #2273)
			e.elemUpdate(in, xs, rb, lt, func(cur value, inPlace bool) value {
				if inPlace {
					l.emitRTCall("void @brava_rt_seq_append(ptr %s, i64 %s)", cur.reg, slot)
					return cur
				}
				r := e.reg()
				l.emitRTCallAssign(r, "ptr @brava_rt_seq_append_persistent(ptr %s, i64 %s)", cur.reg, slot)
				return value{reg: r, ty: "ptr"}
			})
			return
		}
		if e.lastUseUpdate(b, ii, xs, t, lt, func(cur value, inPlace bool) value {
			if inPlace {
				l.emitRTCall("void @brava_rt_seq_append(ptr %s, i64 %s)", cur.reg, slot)
				return cur
			}
			r := e.reg()
			l.emitRTCallAssign(r, "ptr @brava_rt_seq_append_persistent(ptr %s, i64 %s)", cur.reg, slot)
			return value{reg: r, ty: "ptr"}
		}) {
			return
		}
		cur := e.load(xs)
		r := e.reg()
		l.emitRTCallAssign(r, "ptr @brava_rt_seq_append_persistent(ptr %s, i64 %s)", cur.reg, slot)
		if e.linear[xs] && !e.borrowed[xs] {
			// a Releasable List is consumed by the append: its elements
			// moved into the copy, the old seq's storage is freed
			e.dropReplaced(cur, lt, xs)
		}
		e.store(t, value{reg: r, ty: "ptr"})
	case "fixed":
		// Format.fixed(value, places, mode) (R-17-FORMAT-1): the old
		// path's formatter (fixedV), a fresh String owned
		at, ok := fixedArgIndex(call)
		if !l.isFormatFixedCallee(call) || !ok || len(in.Pos) != 3 || len(in.T) != 1 {
			e.refuse("fixed-form")
		}
		v, vt := e.plain(in.Pos[at[0]])
		pv, pt := e.plain(in.Pos[at[1]])
		mv, _ := e.plain(in.Pos[at[2]])
		if vt == nil || pt == nil || strings.HasPrefix(v.ty, "{") || v.ty == "ptr" {
			e.refuse("fixed-arg")
		}
		places := l.widenIntTypedI64(pv, pt)
		mode := l.widenIntTypedI64(mv, nil)
		e.store(in.T[0], l.fixedV(vt, v, places, mode))
	case "first_position", "last_position":
		// `first_position(xs)` / `last_position(xs)` (R-17-LIST-12): the
		// @Position(xs) 1 or count(xs), NONE when empty
		// (lowerListEndPosition); the List or String borrowed
		if len(in.Pos) != 1 || len(in.T) != 1 || len(call.Args) != 1 {
			e.refuse("%s-form", name)
		}
		r, ok := l.lowerListEndPosition(call, name, []value{e.load(in.Pos[0])})
		if !ok || r.ty != e.ll[in.T[0]] {
			e.refuse("%s-kind", name)
		}
		e.store(in.T[0], r)
	case "keys", "values":
		// `keys(m)` / `values(m)` of a Map (lowerCollViews): a fresh List
		// of the entries' keys or values, each slot its own reference
		// (coll_keys' seq_dup_all), owned; the Map borrowed
		if len(in.Pos) != 1 || len(in.T) != 1 || len(call.Args) != 1 {
			e.refuse("%s-form", name)
		}
		ct := unrefColl(e.ti[in.Pos[0]])
		if ct == nil || ct.Kind != check.TkCollection || e.llOf(ct) != "ptr" || e.ll[in.T[0]] != "ptr" {
			e.refuse("%s-%s", name, typeName(ct))
		}
		r, ok := l.lowerCollViews(call, name, []value{e.load(in.Pos[0])})
		if !ok || r.ty != "ptr" {
			e.refuse("%s-kind", name)
		}
		e.store(in.T[0], r)
	case "prepend", "insert":
		// `xs = prepend(xs, v)` / `xs = insert(xs, i, v)` of a List
		// (lowerListPrepend / lowerListInsert): in place when xs is its
		// value's sole holder, else a copy (D-RC-4); the element is
		// borrowed (D-RC-12) and its slot takes its own reference, one
		// cell for both branches; the index is 1-based (#258)
		want := map[string]int{"prepend": 2, "insert": 3}[name]
		if len(in.Pos) != want || len(in.T) != 1 {
			e.refuse("%s-form", name)
		}
		xs, el := in.Pos[0], in.Pos[want-1]
		lt := e.ti[xs]
		if lt == nil || lt.Kind != check.TkSequence || e.llOf(lt) != "ptr" || e.ti[in.T[0]] == nil || e.ti[in.T[0]].Kind != check.TkSequence {
			e.refuse("%s-%s", name, typeName(lt))
		}
		et := setElemType(lt)
		if e.ti[el] == nil || e.llOf(et) == "" {
			e.refuse("%s-elem", name)
		}
		idx := "0"
		if name == "insert" {
			iv, it := e.plain(in.Pos[1])
			if iv.ty != "i64" || it == nil {
				e.refuse("insert-index")
			}
			r := e.reg()
			e.emit("%s = sub i64 %s, 1", r, iv.reg)
			idx = r
			if l.contractChecks {
				// List.insert takes an existing position. The runtime
				// also serves prepend and accepts a slot past the end.
				list := e.load(xs)
				length, valid := e.reg(), e.reg()
				length = l.seqCount(list.reg)
				e.emit("%s = icmp ult i64 %s, %s", valid, idx, length)
				e.branchPanic(facts.CheckIndex, valid, "IndexOutOfRange")
			}
		}
		esrc := e.load(el)
		ev := e.bindStore(el, esrc, et, e.llOf(et))
		if !e.takeEscapeCopy(el, ev) { // a frame local's heap copy moves into the slot
			e.dup(ev, et)
		}
		cell := slotEncode(l.b, ev)
		e.rebindUpdate(b, ii, in, xs, lt, func(cur value, inPlace bool) value {
			if name == "insert" {
				l.emitSeqPositionCheck(cur.reg, idx) // i in 1..count(s) (R-17-LIST-3)
			}
			if inPlace {
				if name == "prepend" {
					l.ensureExtern("@brava_rt_seq_prepend_inplace")
					e.emit("call void @brava_rt_seq_prepend_inplace(ptr %s, i64 %s)", cur.reg, cell)
				} else {
					l.ensureExtern("@brava_rt_seq_insert_inplace")
					e.emit("call void @brava_rt_seq_insert_inplace(ptr %s, i64 %s, i64 %s)", cur.reg, idx, cell)
				}
				return cur
			}
			r := e.reg()
			l.ensureExtern("@brava_rt_seq_insert_persistent")
			e.emit("%s = call ptr @brava_rt_seq_insert_persistent(ptr %s, i64 %s, i64 %s)", r, cur.reg, idx, cell)
			return value{reg: r, ty: "ptr"}
		})
	case "contains":
		// membership of a List or a Set: the old chain's own operation
		// (lowerCollContains), on the OIR's operands, both borrowed
		if len(in.Pos) != 2 || len(in.T) != 1 {
			e.refuse("contains-form")
		}
		ct := unrefColl(e.ti[in.Pos[0]])
		if ct != nil && ct.Kind == check.TkCollection && e.llOf(ct) == "ptr" {
			e.mapContains(in, call, ct, name)
			return
		}
		if ct == nil || (ct.Kind != check.TkSet && ct.Kind != check.TkSequence) || e.llOf(ct) != "ptr" {
			e.refuse("contains-%s", typeName(ct))
		}
		et := setElemType(ct)
		if et == nil {
			e.refuse("contains-elem")
		}
		// (a group, class or 128-bit element: probed by its equality
		// function, lowerCollContains's content scan; an optional
		// element by its option's box, the probe's box freed after it)
		xs := e.load(in.Pos[0])
		x := e.fit(e.load(in.Pos[1]), e.ti[in.Pos[1]], et, e.llOf(et))
		// (a 128-bit probe's box is freed after the scan, probing)
		cc := call
		if m, isM := call.Func.(*parse.MemberExpr); isM && e.pkgQualified(m) == "Collections" {
			// `Collections.contains(xs, v)`: the bare call's form, xs first
			// (R-12-PROVIDED-1)
			cc = &parse.CallExpr{Func: &parse.IdentExpr{Name: m.Member}, Args: call.Args, Span: call.Span}
		}
		r, ok := l.probing(func() (value, bool) { return l.lowerCollContains(cc, "contains", []value{xs, x}) })
		if !ok || r.ty != "i1" {
			e.refuse("contains")
		}
		e.store(in.T[0], r)
	case "index_of":
		// `index_of(xs, e)` of a List (R-17-LIST-12): the @Position of
		// the first equal element, NONE when absent (lowerListIndexOf on
		// the OIR's operands, both borrowed; the result a scalar option)
		if len(in.Pos) != 2 || len(in.T) != 1 {
			e.refuse("index_of-form")
		}
		ct := unrefColl(e.ti[in.Pos[0]])
		if ct == nil || ct.Kind != check.TkSequence || e.llOf(ct) != "ptr" {
			e.refuse("index_of-%s", typeName(ct))
		}
		et := setElemType(ct)
		if et == nil || (e.countedTI(et) && !slotByFn(et) && !seqByContent(et)) {
			e.refuse("index_of-elem")
		}
		// (a group or class element is compared by its `==`, a 128-bit or
		// optional one by its box: lowerListIndexOf's equality scan, the
		// probe's box freed after it, probing)
		xs := e.load(in.Pos[0])
		x := e.fit(e.load(in.Pos[1]), e.ti[in.Pos[1]], et, e.llOf(et))
		r, ok := l.probing(func() (value, bool) { return l.lowerListIndexOf(call, "index_of", []value{xs, x}) })
		if !ok || r.ty != e.ll[in.T[0]] {
			e.refuse("index_of")
		}
		e.store(in.T[0], r)
	case "add", "remove", "put":
		// a persistent update of a Set or a Map (`s = add(s, e)`, D-RC-4:
		// in place when the holder is the sole one): the old path's
		// operation (emitSetAddV, emitCollRemoveV, emitCollPut) with the
		// in-place decision made at run time
		if len(in.T) != 1 || len(in.Pos) != map[string]int{"add": 2, "remove": 2, "put": 3}[name] {
			e.refuse("%s-form", name)
		}
		xs := in.Pos[0]
		ct := e.ti[xs]
		if name == "remove" && ct != nil && ct.Kind == check.TkSequence && e.llOf(ct) == "ptr" {
			// `remove(xs, i)` of a List: positional (lowerListRemove)
			iv, it := e.plain(in.Pos[1])
			if iv.ty != "i64" || it == nil {
				e.refuse("remove-list-index")
			}
			e.rebindUpdate(b, ii, in, xs, ct, func(cur value, inPlace bool) value {
				return l.emitListRemoveV(ct, cur, iv, inPlace)
			})
			return
		}
		if ct == nil || e.llOf(ct) != "ptr" || (ct.Kind != check.TkSet && ct.Kind != check.TkCollection) ||
			(name == "add" && ct.Kind != check.TkSet) || (name == "put" && ct.Kind != check.TkCollection) {
			e.refuse("%s-%s", name, typeName(ct))
		}
		kt := collKeyType(ct)
		ksrc := e.load(in.Pos[1])
		k := e.bindStore(in.Pos[1], ksrc, kt, e.llOf(kt))
		if name != "remove" && e.countedTI(kt) {
			// the element or key is borrowed (D-RC-12) and moved into the
			// Set or Map by the kernel, which drops it when an equal one
			// is there
			e.dup(k, kt)
		}
		var v value
		var cells func() // (#1223) the put's own references, given back if it raises
		if name == "put" && e.countedTI(kt) {
			kc := k
			cells = func() { e.drop(kc, kt) }
		}
		if name == "put" {
			vt := collValueType(ct)
			vsrc := e.load(in.Pos[2])
			v = e.bindStore(in.Pos[2], vsrc, vt, e.llOf(vt))
			e.dup(v, vt) // the value is borrowed (D-RC-12): the slot takes its own reference
			if e.countedTI(vt) {
				vc, kcells := v, cells
				cells = func() {
					if kcells != nil {
						kcells()
					}
					e.drop(vc, vt)
				}
			}
			// one cell for both branches of the update (W3 sees one move)
			var bcells func()
			v, bcells = e.boxCell(v, vt)
			if bcells != nil {
				kcells := cells
				cells = func() {
					if kcells != nil {
						kcells()
					}
					bcells()
				}
			}
		}
		update := func(cur value, inPlace bool) value {
			switch name {
			case "add":
				return l.emitSetAddV(ct, cur, k, inPlace)
			case "put":
				return e.p6Put(ct, cur, k, v, inPlace, cells)
			}
			// (a 128-bit probe's box is freed after it, probing)
			r, ok := l.probing(func() (value, bool) { return l.emitCollRemoveV(ct, cur, k, inPlace) })
			if !ok {
				e.refuse("remove-kind")
			}
			return r
		}
		e.rebindUpdate(b, ii, in, xs, ct, update)
	case "to_string":
		// the universe's `to_string(x)`: what an f-string inserts for
		// `{x}` (lowerToStringCall); a user override is a call
		if len(in.Pos) != 1 || len(in.T) != 1 || len(call.Args) != 1 {
			e.refuse("to_string-form")
		}
		if e.toStringOverride(call) {
			e.refuse("to_string-override")
		}
		e.store(in.T[0], e.formatPiece(call.Args[0].Value, in.Pos[0]))
	case "merge", "intersect", "difference":
		if name == "merge" && len(in.Pos) == 3 && len(in.T) == 1 {
			e.mapMergeResolve(b, ii, in, call)
			return
		}
		// Set algebra, a Map merge, a List merge (concatenation): the old
		// chain's operation (lowerSetMapCombiner), both operands
		// borrowed, the new collection owned (D-RC-12)
		if len(in.Pos) != 2 || len(in.T) != 1 {
			e.refuse("%s-form", name)
		}
		ct, bt := e.ti[in.Pos[0]], e.ti[in.Pos[1]]
		// (every kernel's result holds its own reference to each counted
		// element, key or value: seq_concat's clone and seq_each_part,
		// coll_merge's and set_*'s seq_dup_all, set_merge_eq's dup per add)
		if ct == nil || bt == nil || e.llOf(ct) != "ptr" || ct.Kind != bt.Kind ||
			(ct.Kind != check.TkSet && ct.Kind != check.TkCollection && ct.Kind != check.TkSequence) {
			e.refuse("%s-%s", name, typeName(ct))
		}
		// `a = merge(a, b)` (intersect, difference) with a dead after it:
		// in place when a is its value's sole holder, else the new
		// collection replacing it (D-RC-4, R-00-MUTABLE-18, finding #2271);
		// b only read, a itself among them (`a = merge(a, a)`)
		other := e.load(in.Pos[1])
		if !l.combinerInPlaceOK(call, name, ct) {
			// (a Map of Releasable values: the persistent merge)
			r, ok := l.lowerSetMapCombiner(call, name, []value{e.load(in.Pos[0]), other})
			if !ok || r.ty != "ptr" {
				e.refuse("%s-kind", name)
			}
			e.store(in.T[0], r)
			return
		}
		e.rebindUpdate(b, ii, in, in.Pos[0], ct, func(cur value, inPlace bool) value {
			if inPlace {
				l.combinerInPlace(call, name, ct, cur, other)
				return cur
			}
			r, ok := l.lowerSetMapCombiner(call, name, []value{cur, other})
			if !ok || r.ty != "ptr" {
				e.refuse("%s-kind", name)
			}
			return r
		})
	case "sort":
		// `xs = sort(xs)` (stable, rationale 25): in place when xs is its
		// value's sole holder, else a sorted copy (D-RC-4); the old
		// chain's kernels (emitSortKernel)
		if len(in.Pos) != 1 || len(in.T) != 1 {
			e.refuse("sort-form")
		}
		xs := in.Pos[0]
		lt := e.ti[xs]
		// (a sort moves slots, so counted elements keep their counts; a
		// copy takes its own reference to each, emitCollCloneTI)
		if lt == nil || lt.Kind != check.TkSequence || e.llOf(lt) != "ptr" {
			e.refuse("sort-%s", typeName(lt))
		}
		e.rebindUpdate(b, ii, in, xs, lt, func(cur value, inPlace bool) value {
			target := cur
			if !inPlace {
				target = l.emitCollCloneTI(cur, lt)
			}
			r, ok := l.emitSortKernel("sort", lt, target.reg, []value{target})
			if !ok {
				e.refuse("sort-kind")
			}
			return r
		})
	case "sort_minrun":
		// `xs = sort_minrun(xs, run)` (the sort's verification hook, its
		// merge run length forced): as `sort`, in place only when xs is
		// its value's sole holder, else on a copy (D-RC-4; the old path
		// sorts the source in place unconditionally)
		if len(in.Pos) != 2 || len(in.T) != 1 {
			e.refuse("sort_minrun-form")
		}
		xs := in.Pos[0]
		lt := e.ti[xs]
		if lt == nil || lt.Kind != check.TkSequence || e.llOf(lt) != "ptr" {
			e.refuse("sort_minrun-%s", typeName(lt))
		}
		run, rt := e.plain(in.Pos[1])
		if run.ty != "i64" || rt == nil {
			e.refuse("sort_minrun-run")
		}
		e.rebindUpdate(b, ii, in, xs, lt, func(cur value, inPlace bool) value {
			target := cur
			if !inPlace {
				target = l.emitCollCloneTI(cur, lt)
			}
			r, ok := l.emitSortKernel("sort_minrun", lt, target.reg, []value{target, run})
			if !ok {
				e.refuse("sort_minrun-kind")
			}
			return r
		})
	case "clear":
		// `xs = clear(xs)` (lowerCollClear's): in place when xs is its
		// value's sole holder (seq_clear, a Map's typed coll_clear), else
		// a fresh empty collection like it (seq_new_like). seq_clear gives
		// back the reference each counted slot holds (an element, a key,
		// a value, a box: its descriptor's parts, seq_each_part); the
		// typed kernels are the Word and Real kinds, whose slots own
		// nothing
		if len(in.Pos) != 1 || len(in.T) != 1 {
			e.refuse("clear-form")
		}
		xs := in.Pos[0]
		ct := e.ti[xs]
		if ct == nil || !isCollKind(ct.Kind) || e.llOf(ct) != "ptr" {
			e.refuse("clear-of-%s", typeName(ct))
		}
		if _, rel := l.mapValueRelease(ct); rel {
			e.refuse("clear-releasable")
		}
		e.rebindUpdate(b, ii, in, xs, ct, func(cur value, inPlace bool) value {
			if !inPlace {
				r := e.reg()
				l.emitRTCallAssign(r, "ptr @brava_rt_seq_new_like(ptr %s)", cur.reg)
				return value{reg: r, ty: "ptr"}
			}
			var elem *check.TypeInfo
			if ct.Kind != check.TkCollection {
				elem = setElemType(ct)
			}
			if _, typed := l.emitTypedColl("coll_clear", "void", ct, "ptr "+cur.reg); !typed {
				if !l.emitTypedSeqVoid("seq_clear", elem, "ptr "+cur.reg) {
					l.ensureExtern("@brava_rt_seq_clear")
					e.emit("call void @brava_rt_seq_clear(ptr %s)", cur.reg)
				}
			}
			return cur
		})
	case "first", "last":
		// the first or last element of a List (runtimeCalls' seq_first /
		// seq_last): the list borrowed, the element owned (D-RC-12)
		if len(in.Pos) != 1 || len(in.T) != 1 {
			e.refuse("%s-form", name)
		}
		lt := unrefColl(e.ti[in.Pos[0]])
		// (a Set is a seq in ascending order: its least / greatest
		// element, as the old path reads it with the same calls)
		if lt == nil || (lt.Kind != check.TkSequence && lt.Kind != check.TkSet) || e.llOf(lt) != "ptr" {
			e.refuse("%s-%s", name, typeName(lt))
		}
		if et := setElemType(lt); (isBoxedElem(et) || isOptElem(et)) && e.ll[in.T[0]] != e.llOf(et) {
			e.refuse("%s-boxed-%s", name, e.ll[in.T[0]])
		}
		// (a 128-bit or optional element: the slot's box read into the
		// value it holds, slotDecode; the List keeps its box)
		xs := e.load(in.Pos[0])
		raw := l.seqEnd(xs.reg, name == "last")
		el := slotDecode(l.b, raw, e.ll[in.T[0]])
		e.dup(el, e.ti[in.T[0]])
		e.store(in.T[0], el)
	case "take":
		e.mapTake(in, call)
	case "contains_key":
		ct := unrefColl(e.ti[in.Pos[0]])
		if len(in.Pos) != 2 || len(in.T) != 1 || ct == nil || ct.Kind != check.TkCollection || e.llOf(ct) != "ptr" {
			e.refuse("contains-key-form")
		}
		e.mapContains(in, call, ct, name)
	case "get":
		// `get(m, k)`: @V, NONE on a miss (R-17-MAP-1), the old chain's
		// own operation (lowerMapGet) on the OIR's operands; the present
		// value is owned (D-RC-12)
		if len(in.Pos) != 2 || len(in.T) != 1 {
			e.refuse("get-form")
		}
		ct := unrefColl(e.ti[in.Pos[0]]) // (#2223) a narrowed `@List` borrows the List
		if ct != nil && ct.Kind == check.TkSequence && e.llOf(ct) == "ptr" {
			// `get(xs, i)` of a List: @T, NONE outside 1..count (#258),
			// the old chain's operation (lowerListGet); the element owned
			xs := e.load(in.Pos[0])
			iv, it := e.plain(in.Pos[1])
			if iv.ty != "i64" || it == nil {
				e.refuse("get-list-index")
			}
			r, ok := l.lowerListGet(call, "get", []value{xs, iv})
			if !ok || r.ty != e.ll[in.T[0]] {
				e.refuse("get-list-result-%s", r.ty)
			}
			e.dup(r, e.ti[in.T[0]])
			e.store(in.T[0], r)
			return
		}
		if ct == nil || ct.Kind != check.TkCollection || e.llOf(ct) != "ptr" {
			e.refuse("get-%s", typeName(ct))
		}
		m := e.load(in.Pos[0])
		k := e.fit(e.load(in.Pos[1]), e.ti[in.Pos[1]], collKeyType(ct), e.llOf(collKeyType(ct)))
		r, ok := l.probing(func() (value, bool) { return l.lowerMapGet(call, "get", []value{m, k}) })
		if !ok || r.ty != e.ll[in.T[0]] {
			e.refuse("get-result-%s", r.ty)
		}
		e.dup(r, e.ti[in.T[0]]) // the walks skip a NONE
		e.store(in.T[0], r)
	case "iterator":
		// `iterator(xs)` / `xs.iterator()` (§6.4.1, lowerIteratorCall): a
		// new cell over the source's sequence, which takes a reference of
		// its own to it (iteratorOver); the cell is owned (D-RC-12)
		if len(in.Pos) != 1 || len(in.T) != 1 || !e.l.isIteratorCell(e.ti[in.T[0]]) {
			e.refuse("iterator-form-%s-%s-%s", typeName(e.ti[in.T[0]]), check.DisplayName(l.cr, l.cr.TypeOf[call]), check.DisplayName(l.cr, l.cr.ExprTypes[call]))
		}
		src := in.Pos[0]
		st := e.ti[src]
		if st == nil || e.ll[src] != "ptr" || e.frame[src] != nil || check.IsBounded(st) ||
			(st.Kind != check.TkSequence && st.Kind != check.TkSet && st.Kind != check.TkCollection) {
			e.refuse("iterator-source-%s", typeName(st))
		}
		stride := "1"
		if st.Kind == check.TkCollection {
			stride = "2" // a Map's entries are key, value cell pairs
		}
		if e.isIterTI(st) {
			// an Iterable value: a List, or a stream's iteration (lazy.go)
			e.rawArg[src] = true
			x := e.load(src)
			l.ensureStoreHelpers()
			e.emit("call void @brava_store_dup(ptr %s)", x.reg)
			c := e.lazyIterCell(x, setElemType(st))
			e.store(in.T[0], value{reg: l.newIteratorCell(c.reg, "0", stride), ty: "ptr"})
			return
		}
		e.store(in.T[0], value{reg: l.iteratorOver(e.load(src).reg, st, stride), ty: "ptr"})
	case "to_text", "from_text":
		if !e.glyphTextCall(in, call, name) {
			e.refuse("coll-%s", name)
		}
	case "previous", "midpoint":
		e.positionOp(in, call, name)
	case "next":
		if op := check.UniversePositionOp(l.cr, call); op == "next" {
			e.positionOp(in, call, op)
			return
		}
		// `next(mutable it)` of a compiler-provided iterator
		// (lowerIteratorNext): the element owned, or NONE; the lent slot
		// is rebound to the cell one step on, the old cell dropped
		elem, ok := l.cr.IteratorNext[call]
		if !ok || len(in.Pos) != 1 || len(in.T) != 1 || !e.l.isIteratorCell(e.ti[in.Pos[0]]) {
			e.refuse("coll-next")
		}
		it := in.Pos[0]
		lent := false
		for _, a := range in.Args {
			if a.V == it && a.M == oir.Loan {
				lent = true
			}
		}
		if !lent || e.frame[it] != nil || e.slot[it] == "" {
			e.refuse("next-not-lent")
		}
		t := in.T[0]
		if e.frame[t] != nil || e.slot[t] == "" {
			e.refuse("next-result-slot")
		}
		l.iteratorNextAt(e.slot[it], e.ti[it], elem, e.ll[t], e.slot[t])
	case "to_list", "to_set", "to_map":
		if ops := l.oirSeqCall[call]; name == "to_list" && ops != nil && len(call.Args) == 1 && ops[call.Args[0].Value] &&
			len(in.Pos) == 1 && len(in.T) == 1 && e.ll[in.T[0]] == "ptr" && e.ll[in.Pos[0]] == "ptr" {
			// to_list of an operand read as a List (prim:seq-of): that new
			// List is the result (R-17-QUERY-7, lowerCoreCallOnNonSeq), its
			// own reference taken (the seq-of temporary drops its own)
			x := e.load(in.Pos[0])
			e.dup(x, e.ti[in.T[0]])
			e.store(in.T[0], x)
			return
		}
		if st, rt := unrefColl(e.ti0(in.Pos)), e.ti0(in.T); name == "to_list" && len(in.Pos) == 1 && len(in.T) == 1 && st != nil && rt != nil &&
			st.Kind == check.TkSequence && !check.IsBounded(st) && rt.Kind == check.TkSequence && !check.IsBounded(rt) &&
			e.ll[in.Pos[0]] == "ptr" && e.ll[in.T[0]] == "ptr" && e.frame[in.Pos[0]] == nil {
			// `to_list(xs)` of a List: a new List of its elements
			// (R-17-QUERY-7), each slot its own reference (seq_clone),
			// owned; the source borrowed
			e.store(in.T[0], l.emitCollCloneTI(e.load(in.Pos[0]), rt))
			return
		}
		if st, rt := e.ti0(in.Pos), e.ti0(in.T); name == "to_list" && len(in.Pos) == 1 && len(in.T) == 1 && st != nil && rt != nil &&
			st.Kind == check.TkSet && rt.Kind == check.TkSequence && !check.IsBounded(rt) &&
			e.ll[in.Pos[0]] == "ptr" && e.ll[in.T[0]] == "ptr" {
			// `to_list(s)` of a Set (a bounded one included): a new List
			// of its elements in ascending order (R-17-QUERY-7, its seq's
			// order), each slot its own reference, with the List's
			// descriptor: the concatenation of an empty List and the Set
			// (seq_concat), the empty List dropped after; the source
			// borrowed (a frame local's block read through a heap copy)
			src := e.load(in.Pos[0])
			var cp *value
			if fr := e.frame[in.Pos[0]]; fr != nil {
				c := fr.clone(l)
				e.p6Own(func() { e.drop(c, st) })
				src, cp = c, &c
			}
			z := e.reg()
			l.emitSeqNew(z, rt)
			e.p6Own(func() { e.drop(value{reg: z, ty: "ptr"}, rt) })
			r := e.reg()
			l.emitRTCallAssign(r, "ptr @brava_rt_seq_concat(ptr %s, ptr %s)", z, src.reg)
			e.p6OwnEnd()
			e.drop(value{reg: z, ty: "ptr"}, rt)
			if cp != nil {
				e.p6OwnEnd()
				e.drop(*cp, st)
			}
			e.store(in.T[0], value{reg: r, ty: "ptr"})
			return
		}
		// a bounded value's unbounded counterpart (R-17-BOUNDED-2,
		// lowerBoundedConversion): the same representation, so the same
		// value, its own reference taken (the call borrows its operand; a
		// frame local's is its heap copy, frameEscapes)
		if len(in.Pos) != 1 || len(in.T) != 1 || !check.IsBounded(unrefColl(e.ti[in.Pos[0]])) || e.ti[in.T[0]] == nil ||
			map[string]check.TypeKind{"to_list": check.TkSequence, "to_set": check.TkSet, "to_map": check.TkCollection}[name] != unrefColl(e.ti[in.Pos[0]]).Kind ||
			check.IsBounded(e.ti[in.T[0]]) || e.ll[in.T[0]] != "ptr" || e.ll[in.Pos[0]] != "ptr" {
			e.refuse("coll-%s", name)
		}
		if fr := e.frame[in.Pos[0]]; fr != nil {
			e.store(in.T[0], fr.clone(l)) // a frame local's: a heap copy of its own
			return
		}
		x := e.load(in.Pos[0])
		e.dup(x, e.ti[in.T[0]])
		e.store(in.T[0], x)
	case "order_by", "order_by_descending":
		e.orderByFn(in, call, name)
	case "from_seconds":
		// Time's `from_seconds(x, mode)` (R-17-CLOCK-10, finding #521):
		// lowerClockFromSecondsCall's value core on the OIR's scalar
		// operands (its precondition an AssertError raise), the Duration
		// Time's microseconds(n) returns, owned
		if !l.isClockFromSecondsCallee(call) || len(in.Pos) != 2 || len(in.T) != 1 || e.ll[in.T[0]] != "ptr" {
			e.refuse("from_seconds-form")
		}
		vals := map[parse.Expr]value{}
		for i, a := range call.Args {
			v, _ := e.plain(in.Pos[i])
			if v.ty == "ptr" || strings.HasPrefix(v.ty, "{") {
				e.refuse("from_seconds-operand-%s", v.ty)
			}
			vals[a.Value] = v
		}
		r, ok := e.oldCore(call, vals, func() (value, bool) { return l.lowerClockFromSecondsCall(call) })
		if !ok || r.ty != "ptr" {
			e.refuse("from_seconds-core")
		}
		e.store(in.T[0], r)
	default:
		if fd, fsym, ok := l.classFuncByArg(call); ok {
			// a consumed generic class's own function bound by its first
			// argument (`enqueue(q, v)` on a PriorityQueue, finding #580):
			// its instance, as the old path calls it
			e.foreignGenericCall(in, call, fd, fsym)
			return
		}
		if os.Getenv("OIR_WHY") != "" {
			sym := l.calleeSymOf(call)
			fmt.Fprintf(os.Stderr, "oir-why: coll %s func %T sym %v decl %T prelude %v\n", name, call.Func, sym != nil, func() any {
				if sym != nil {
					return sym.Decl
				}
				return nil
			}(), l.cr.PreludeCalls[call])
		}
		e.refuse("coll-%s", name)
	}
}

// unrefColl is the collection a presence-narrowed reference `@C` holds
// (#1336): a List, Set or Map's reference is the collection's own pointer, so
// an operation that borrows it reads the collection. Any other type is itself.
func unrefColl(t *check.TypeInfo) *check.TypeInfo {
	if t != nil && t.Kind == check.TkRef && t.Elem != nil &&
		(t.Elem.Kind == check.TkSequence || t.Elem.Kind == check.TkSet || t.Elem.Kind == check.TkCollection) {
		return t.Elem
	}
	return t
}

// orderByFn is the call form `order_by(xs, key_of)` (lowerOrderByCallForm,
// #883): the method form's stable keyed sort of a fresh copy of the List
// (copySeqToFresh, each slot its own reference), the key of each element
// the function value's result on the borrowed element (callClosure,
// D-RC-12). A key the comparator orders as a word or a String only: a
// counted key (a group, a List) a function returns is owned, and the keys
// buffer would keep it (refused). The new List is owned; a raise of the
// key function drops it (p6Own).
func (e *oirEmitter) orderByFn(in *oir.Instr, call *parse.CallExpr, name string) {
	l := e.l
	if len(in.Pos) != 2 || len(in.T) != 1 || len(call.Args) != 2 || in.Pos[0] < 0 || in.Pos[1] < 0 {
		e.refuse("coll-%s", name)
	}
	if _, method := call.Func.(*parse.MemberExpr); method {
		e.refuse("coll-%s-method", name)
	}
	lt, ft := e.ti[in.Pos[0]], e.ti[in.Pos[1]]
	if lt == nil || lt.Kind != check.TkSequence || check.IsBounded(lt) || e.ll[in.Pos[0]] != "ptr" || e.frame[in.Pos[0]] != nil ||
		ft == nil || ft.Kind != check.TkFunc || len(ft.Params) != 1 || len(ft.Returns) != 1 || e.ll[in.T[0]] != "ptr" {
		e.refuse("coll-%s", name)
	}
	et, kt := setElemType(lt), ft.Returns[0]
	if et == nil || isOptElem(et) || e.llOf(et) == "" {
		// (a 128-bit element is its box in the slot: the copy gives each
		// slot its own reference, the key function reads the unboxed
		// value, as the old path's copySeqToFresh / sortLevelBy)
		e.refuse("order-by-of-%s", typeName(et))
	}
	if e.countedTI(kt) || isBoxedElem(kt) || isOptElem(kt) || (e.llOf(kt) == "ptr" && !seqByContent(kt)) || e.llOf(kt) == "" {
		e.refuse("order-by-fn-key-%s", typeName(kt))
	}
	pt := ft.Params[0]
	if e.llOf(pt) == "" {
		e.refuse("order-by-fn-param")
	}
	seq := e.load(in.Pos[0])
	res := l.copySeqToFresh(seq.reg, et)
	e.p6Own(func() { e.drop(value{reg: res, ty: "ptr"}, lt) })
	clo := e.load(in.Pos[1])
	retTy, _ := funcTypeLLVM(ft)
	key := &parse.CallExpr{Func: call.Args[1].Value, Args: []parse.Argument{{Value: &parse.IdentExpr{Name: parse.Ident{Name: "it"}}}}}
	l.cr.TypeOf[key] = kt
	l.sortLevelBy(res, key, "", et, name == "order_by_descending", func(ev value) value {
		r := l.callClosure(clo.reg, retTy, []value{e.fit(ev, et, pt, fnABIType(pt))})
		if r.ty != e.llOf(kt) && isIntType(r.ty) && isIntType(e.llOf(kt)) {
			r = e.fit(r, kt, kt, e.llOf(kt))
		}
		return r
	})
	e.p6OwnEnd()
	e.store(in.T[0], value{reg: res, ty: "ptr"})
}

// positionOp emits a position operation of R-02-POS-4 (lowerPositionOp's
// value cores): next(p) / previous(p), the @Position(xs) one step on,
// NONE past an end, reading the count of the list p belongs to (the
// builder's last operand); midpoint(a, b) of two positions.
func (e *oirEmitter) positionOp(in *oir.Instr, call *parse.CallExpr, name string) {
	l := e.l
	if check.UniversePositionOp(l.cr, call) != name || len(in.T) != 1 {
		e.refuse("position-%s-form", name)
	}
	switch name {
	case "next", "previous":
		if len(in.Pos) != 1 || len(in.Args) < 2 || e.ll[in.T[0]] != "{i1, i64}" {
			e.refuse("position-%s-form", name)
		}
		p, pt := e.plain(in.Pos[0])
		if pt == nil || p.ty != "i64" {
			e.refuse("position-%s-operand", name)
		}
		n := ""
		if name == "next" {
			list := in.Args[len(in.Args)-1].V
			lt := e.ti[list]
			if lt == nil || e.ll[list] != "ptr" || e.frame[list] != nil {
				e.refuse("position-list")
			}
			xs := e.load(list)
			n = e.reg()
			switch check.AsList(lt).Kind {
			case check.TkSequence:
				n = l.seqCount(xs.reg)
			default:
				e.refuse("position-list-%s", typeName(lt))
			}
		}
		e.store(in.T[0], l.positionStep(name, p.reg, n))
	case "midpoint":
		if len(in.Pos) != 2 || e.ll[in.T[0]] != "i64" {
			e.refuse("position-midpoint-form")
		}
		a, at := e.plain(in.Pos[0])
		b, bt := e.plain(in.Pos[1])
		if at == nil || bt == nil || a.ty != "i64" || b.ty != "i64" {
			e.refuse("position-midpoint-operand")
		}
		e.store(in.T[0], l.positionPair("midpoint", a.reg, b.reg, check.IsWord(at), check.IsWord(bt)))
	}
}

// rebindUpdate emits `t = op(xs, …)`, an update returning a new value of
// xs's collection: when xs is dead after it and rebound to t
// (`xs = op(xs, …)`, rebindAfter), in place if the run-time count says xs
// is its value's sole holder, else a copy replacing it (D-RC-4,
// docs/spec/design/rc_reliability.md 2.2); otherwise a new value, xs borrowed.
func (e *oirEmitter) rebindUpdate(b *oir.Block, ii int, in *oir.Instr, xs int, ct *check.TypeInfo, op func(cur value, inPlace bool) value) {
	l := e.l
	t := in.T[0]
	if e.ti[t] == nil || e.ll[t] != "ptr" {
		e.refuse("update-result")
	}
	if e.frameFromUpdate(b, ii, in, xs, ct, op) {
		return // `ys = op(xs, …)` into a frame local: built in its block (R-14-NOALLOC-3)
	}
	drop, mv := e.rebindAfter(b, ii, xs, t)
	if drop != nil && e.frame[xs] != nil {
		e.skip[drop], e.skip[mv] = true, true
		e.frameUpdate(in, xs, op) // in the frame local's block
		return
	}
	if drop == nil && e.frame[xs] != nil {
		// a checked rebind of a frame local (the result's capacity check
		// between): in the block, whose operations check the capacity
		if _, ok := e.loanRebind(b, ii, xs, t); ok {
			e.frameUpdate(in, xs, op)
			return
		}
	}
	if drop == nil && e.loanBlock(xs) {
		// a checked rebind of a `mutable` bounded parameter (the result's
		// capacity check between): the caller's frame block updated in
		// place within its capacity (frameUpdateIn checks it), a heap
		// value replaced by the checked new value, as without the rebind
		if bt, ok := e.loanRebind(b, ii, xs, t); ok {
			cur := e.load(xs)
			blkL, heapL, jn := l.b.FreshLabel("o.up.block"), l.b.FreshLabel("o.up.heap"), l.b.FreshLabel("o.up.loan")
			e.emit("br i1 %s, label %%%s, label %%%s", e.immortal(cur), blkL, heapL)
			l.b.StartBlock(blkL)
			e.frameUpdateIn(&oirFrame{ti: ct, c: inlineWords(ct), block: cur.reg}, in, op)
			e.emit("br label %%%s", jn)
			l.b.StartBlock(heapL)
			r := op(cur, false)
			e.loanCheck(value{reg: r.reg, ty: "ptr"}, bt, ct)
			e.store(t, value{reg: r.reg, ty: "ptr"})
			e.drop(cur, ct)
			e.store(xs, value{reg: r.reg, ty: "ptr"})
			e.emit("store ptr null, ptr %s", e.slot[t]) // moved into xs
			e.emit("br label %%%s", jn)
			l.b.StartBlock(jn)
			return
		}
	}
	if drop != nil && e.loanBlock(xs) {
		// a `mutable` bounded parameter whose slot holds the caller's
		// frame block (the immortal count): the update in that block
		// (mutParamInPlace); a heap value takes the D-RC-4 path below
		cur := e.load(xs)
		blkL, heapL, loanJoin := l.b.FreshLabel("o.up.block"), l.b.FreshLabel("o.up.heap"), l.b.FreshLabel("o.up.loan")
		e.emit("br i1 %s, label %%%s, label %%%s", e.immortal(cur), blkL, heapL)
		l.b.StartBlock(blkL)
		e.frameUpdateIn(&oirFrame{ti: ct, c: inlineWords(ct), block: cur.reg}, in, op)
		e.emit("br label %%%s", loanJoin)
		l.b.StartBlock(heapL)
		defer func() {
			e.emit("br label %%%s", loanJoin)
			l.b.StartBlock(loanJoin)
		}()
	}
	if drop == nil {
		if rb := e.elemRebindAfter(b, ii, xs, t); rb != nil {
			// `c[k] = op(c[k], …)`: the element rebuilt from itself
			// (rebind.go, finding #2273)
			e.elemUpdate(in, xs, rb, ct, op)
			return
		}
		if e.lastUseUpdate(b, ii, xs, t, ct, op) {
			return
		}
		cur := e.load(xs)
		r := op(cur, false)
		e.store(t, value{reg: r.reg, ty: "ptr"})
		return
	}
	e.skip[drop], e.skip[mv] = true, true
	l.ensureStoreHelpers()
	cur := e.load(xs)
	u := e.reg()
	e.emit("%s = call i1 @brava_store_unique(ptr %s)", u, cur.reg)
	inL, cpL, jn := l.b.FreshLabel("o.up.inplace"), l.b.FreshLabel("o.up.copy"), l.b.FreshLabel("o.up.done")
	e.emit("br i1 %s, label %%%s, label %%%s", u, inL, cpL)
	l.b.StartBlock(inL)
	op(cur, true)
	e.emit("br label %%%s", jn)
	l.b.StartBlock(cpL)
	r := op(cur, false)
	// the old value released through a fresh load of its slot: an op
	// that loops (the Map merge's resolver, #2291) leaves W3 no alias
	// fact for cur past the loop's head, and the slot is unchanged
	e.drop(e.load(xs), ct)
	e.store(xs, value{reg: r.reg, ty: "ptr"})
	e.emit("br label %%%s", jn)
	l.b.StartBlock(jn)
}

// lastUseUpdate emits `t = op(xs, …)`, a Core update of xs's collection,
// when xs dies with the operation (its drop follows it, droppedAfter) and is
// no rebinding of xs itself (rebindAfter's): rule P's Core case
// (docs/implement/ir_codegen_review.md 5.6, finding #2332). A Core operation
// is a function like any other whose collection parameter is owned: applied
// to an owned value at its last use (an owned parameter's `return
// append(xs, v)`, a local's last update into another binding), it takes the
// value, in place when the run-time count says xs is its sole holder, else
// into a copy that replaces it (D-RC-4); the result moves into t, xs's slot
// is left null and its drop is marked emitted. A panic of the operation
// leaves xs in its slot, whole (an in-place update raises before it
// changes the value), for the landing to drop as the OIR says. False, and
// nothing emitted, for any other xs: a borrowed, lent, frame, Releasable or
// iterator variable, which keeps today's persistent update.
func (e *oirEmitter) lastUseUpdate(b *oir.Block, ii, xs, t int, ct *check.TypeInfo, op func(cur value, inPlace bool) value) bool {
	if xs == t || e.borrowed[xs] || e.loanSlot(xs) || e.linear[xs] || e.frame[xs] != nil || e.fgroup[xs] != nil ||
		e.loanBlock(xs) || e.iter[xs] != nil || e.ll[xs] != "ptr" || e.ll[t] != "ptr" || e.slot[xs] == "" || !e.counted[e.slot[xs]] {
		return false
	}
	if _, ok := e.viewSlots[xs]; ok {
		return false
	}
	if _, ok := e.iterHold[xs]; ok {
		return false
	}
	if pi, ok := e.params[xs]; ok && !e.f.Params[pi].Own {
		return false
	}
	drop := e.droppedAfter(b, ii, xs)
	if drop == nil {
		return false
	}
	e.skip[drop] = true
	l := e.l
	l.ensureStoreHelpers()
	cur := e.load(xs)
	u := e.reg()
	e.emit("%s = call i1 @brava_store_unique(ptr %s)", u, cur.reg)
	inL, cpL, jn := l.b.FreshLabel("o.lu.inplace"), l.b.FreshLabel("o.lu.copy"), l.b.FreshLabel("o.lu.done")
	e.emit("br i1 %s, label %%%s, label %%%s", u, inL, cpL)
	l.b.StartBlock(inL)
	op(cur, true)
	// xs's reference moves into t, through a fresh load of its slot: an
	// op that loops (the Map merge's resolver, #2947) leaves W3 no alias
	// fact for cur past the loop's head, and the slot is unchanged
	e.store(t, e.load(xs))
	e.emit("store ptr null, ptr %s", e.slot[xs])
	e.emit("br label %%%s", jn)
	l.b.StartBlock(cpL)
	r := op(cur, false)
	e.drop(e.load(xs), ct)
	e.store(t, value{reg: r.reg, ty: "ptr"})
	e.emit("store ptr null, ptr %s", e.slot[xs])
	e.emit("br label %%%s", jn)
	l.b.StartBlock(jn)
	return true
}

// mapContains is `contains(m, k)` / `contains_key(m, k)` of a Map: the old
// chain's own operation (lowerCollContains), both operands borrowed.
func (e *oirEmitter) mapContains(in *oir.Instr, call *parse.CallExpr, ct *check.TypeInfo, name string) {
	m := e.load(in.Pos[0])
	k := e.fit(e.load(in.Pos[1]), e.ti[in.Pos[1]], collKeyType(ct), e.llOf(collKeyType(ct)))
	r, ok := e.l.probing(func() (value, bool) { return e.l.lowerCollContains(call, name, []value{m, k}) })
	if !ok || r.ty != "i1" {
		e.refuse("contains-map")
	}
	e.store(in.T[0], r)
}

// storeElement is `xs[i] = v` / `m[k] = v`, the OIR's functional update of
// the place's value (the D-RC-4 rewrite, docs/spec/design/rc_reliability.md 2.2): the
// update consumes the collection, in place when the run-time count says
// this holder is the sole one, else into a copy; the value is moved into
// its slot. The store itself is the old path's (storeAt / emitCollPut).
func (e *oirEmitter) storeElement(b *oir.Block, ii int, in *oir.Instr) {
	l := e.l
	if len(in.Args) != 3 || len(in.T) != 1 {
		e.refuse("store-element-form")
	}
	if e.frameStore(b, ii, in) {
		return
	}
	base, kv, vv := in.Args[0].V, in.Args[1].V, in.Args[2].V
	ct := e.ti[base]
	if ct == nil || e.llOf(ct) != "ptr" || in.Args[0].M != oir.Consume || in.Args[2].M != oir.Consume || e.ti[kv] == nil || e.ti[vv] == nil {
		e.refuse("store-element-form")
	}
	var et, kt *check.TypeInfo
	switch ct.Kind {
	case check.TkCollection:
		kt, et = collKeyType(ct), collValueType(ct)
	case check.TkSequence:
		kt, et = integralTI, setElemType(ct)
		if (e.countedTI(et) && e.llOf(et) != "ptr") || ((isBoxedElem(et) || isOptElem(et)) && l.keepWideBoxes) {
			e.refuse("store-element-counted") // the overwritten slot's drop (seq_set does not give it back)
		}
	default:
		e.refuse("store-element-%s", typeName(ct))
	}
	ksrc := e.load(kv)
	var k value
	if ct.Kind == check.TkCollection {
		k = e.bindStore(kv, ksrc, kt, e.llOf(kt)) // a Map's key
	} else {
		k = e.fit(ksrc, e.ti[kv], kt, e.llOf(kt)) // a List's position
	}
	// propagation by return (#1223): the instruction's panic edge gives
	// its consumed operands back, so a counted key or value the put moves
	// into the entry is a reference of its own (dup), the operand's slot
	// keeping its reference until the put is done; a raise of the put
	// (before it stores anything: an allocation, a key's equality) gives
	// the cells back on their own landing, and the operands' references
	// are given back once the update is whole
	p6Map := l.p6() && ct.Kind == check.TkCollection
	dupK := ct.Kind == check.TkCollection && e.countedTI(kt) && (in.Args[1].M != oir.Consume || p6Map)
	if dupK {
		// a borrowed key is moved into the entry by the put: its own reference
		e.dup(k, kt)
	}
	vsrc := e.load(vv)
	v := e.bindStore(vv, vsrc, et, e.llOf(et))
	dupV := p6Map && e.countedTI(et)
	vCell := v
	if dupV {
		e.dup(v, et)
	}
	p6Cells := p6Map && (dupV || (dupK && e.countedTI(kt)))
	// the place is rebound to the update's result right after it (the
	// builder's store): the update is written into the place's slot, in
	// place or as the copy that replaces the value it consumed
	mv := e.moveAfter(b, ii, in.T[0], base)
	dst := base
	if mv == nil {
		// a nested place's update (`g[2][1] = 4`: the inner List's
		// update is the outer store's operand): the result is the
		// instruction's own, in place or the copy, the consumed value
		// given up either way
		dst = in.T[0]
	} else {
		e.skip[mv] = true
	}
	var bcells func()
	if ct.Kind == check.TkCollection {
		v, bcells = e.boxCell(v, et) // one cell for both branches
	}
	cur := e.load(base)
	// a counted element's slot gives its reference up: the element it
	// held is read first (seq_at, the same IndexOutOfRange as seq_set's)
	// and dropped once the new one is in (the copy's slot held a
	// reference the copy took, the same element)
	var old value
	dropOld := ct.Kind == check.TkSequence && e.countedTI(et)
	// a 128-bit or optional element's slot owns its box (slotOwns): the
	// box it held is read first and given back once the new one is in,
	// as a counted element's reference (a NONE's slot is null: nothing)
	dropBox := ct.Kind == check.TkSequence && (isBoxedElem(et) || isOptElem(et))
	if dropOld || dropBox {
		im := e.reg()
		e.emit("%s = sub i64 %s, 1", im, coerce(l.b, k, "i64"))
		w := e.l.seqAt(cur.reg, im)
		old = value{reg: coerce(l.b, value{reg: w, ty: "i64"}, "ptr"), ty: "ptr"}
	}
	_, word := typedWordElem(setElemType(ct))
	pin, pinned := e.pins[in.Pin]
	pinned = pinned && in.Pin > 0
	if in.Unique && (word || (pinned && pinnedElem(setElemType(ct)))) && ct.Kind == check.TkSequence && !dropOld && !dropBox && !e.loanBlock(base) {
		// a loop's store whose make-unique holds the list sole
		// (oir.Instr.Unique, finding #2178): in place, no test, no copy
		// (only the inline store: a store through seq_set keeps the
		// tested path, whose sole holding W3 checks; a Boolean's is
		// inline through its pin only)
		if pinned {
			et := setElemType(ct)
			idx := e.reg()
			e.emit("%s = sub i64 %s, 1", idx, coerce(l.b, k, "i64"))
			l.pinnedSlotChecked(pin, idx, slotTagOf(et)).store(slotEncode(l.b, l.toSlotForm(v, et)))
		} else {
			l.storeAt(storeLevel{coll: cur, key: k, ti: ct}, v, true, false)
		}
		if dst != base {
			e.store(dst, cur)
			e.clearSlot(base)
		}
		return
	}
	l.ensureStoreHelpers()
	u := e.reg()
	e.emit("%s = call i1 @brava_store_unique(ptr %s)", u, cur.reg)
	if ct.Kind == check.TkSequence && e.loanBlock(base) {
		// a `mutable` bounded parameter holding the caller's frame block
		// (the immortal count): the element stored in the block in place
		// (mutParamInPlace's reading), as for a sole holder
		u2 := e.reg()
		e.emit("%s = or i1 %s, %s", u2, u, e.immortal(cur))
		u = u2
	}
	inL, cpL, jn := l.b.FreshLabel("o.st.inplace"), l.b.FreshLabel("o.st.copy"), l.b.FreshLabel("o.st.done")
	e.emit("br i1 %s, label %%%s, label %%%s", u, inL, cpL)
	var cells func()
	if p6Cells || bcells != nil {
		cells = func() {
			if dupK && e.countedTI(kt) {
				e.drop(k, kt)
			}
			if dupV {
				e.drop(vCell, et)
			}
			if bcells != nil {
				bcells()
			}
		}
	}
	l.b.StartBlock(inL)
	if ct.Kind == check.TkCollection {
		e.p6Put(ct, cur, k, v, true, cells)
	} else {
		l.storeAt(storeLevel{coll: cur, key: k, ti: ct}, v, true, false)
	}
	if dst != base {
		e.store(dst, cur) // the consumed value, updated, is the result
		e.clearSlot(base)
	}
	e.emit("br label %%%s", jn)
	l.b.StartBlock(cpL)
	var r value
	if ct.Kind == check.TkCollection {
		r = e.p6Put(ct, cur, k, v, false, cells)
	} else {
		r = l.storeAt(storeLevel{coll: cur, key: k, ti: ct}, v, false, false)
	}
	e.drop(cur, ct) // the update consumed the old value
	e.store(dst, value{reg: r.reg, ty: "ptr"})
	if dst != base {
		e.clearSlot(base)
	}
	e.emit("br label %%%s", jn)
	l.b.StartBlock(jn)
	if dropOld {
		e.drop(old, et)
	}
	if dropBox {
		nn, rel, done := e.reg(), l.b.FreshLabel("o.st.box"), l.b.FreshLabel("o.st.boxed")
		e.emit("%s = icmp ne ptr %s, null", nn, old.reg)
		e.emit("br i1 %s, label %%%s, label %%%s", nn, rel, done)
		l.b.StartBlock(rel)
		e.emit("call void %s(ptr %s)", l.boxPartFn("release"), old.reg)
		e.emit("br label %%%s", done)
		l.b.StartBlock(done)
	}
	if p6Map {
		// the consumed operands' references (their cells, own ones, are
		// in the entry)
		if dupK && e.countedTI(kt) && in.Args[1].M == oir.Consume {
			e.drop(e.load(kv), kt)
		}
		if dupV {
			e.drop(e.load(vv), et)
		}
	}
	if ct.Kind == check.TkCollection && check.IsBounded(ct) {
		// a put of a new key grows a BoundedMap (R-17-BOUNDED-3, the
		// old path's storeAt)
		l.emitBoundedCheck(e.load(dst), ct)
	}
}

// makeUnique is a loop's `make-unique` (oir fbuild.hoistUnique, finding
// #2178): the list the variable holds, kept when its holding is sole and
// copied otherwise, the copy taking the old value's place (the consumed
// operand's reference given up), so the loop's element stores are in
// place. A copy that raises (an allocation) consumes nothing: the slot
// keeps the old value.
func (e *oirEmitter) makeUnique(b *oir.Block, ii int, in *oir.Instr) {
	l := e.l
	if len(in.Args) != 1 || len(in.T) != 1 || in.Args[0].M != oir.Consume {
		e.refuse("make-unique-form")
	}
	base := in.Args[0].V
	ct := e.ti[base]
	if ct == nil || ct.Kind != check.TkSequence || e.llOf(ct) != "ptr" {
		e.refuse("make-unique-type")
	}
	mv := e.moveAfter(b, ii, in.T[0], base)
	dst := base
	if mv == nil {
		dst = in.T[0]
	} else {
		e.skip[mv] = true
	}
	cur := e.load(base)
	l.ensureStoreHelpers()
	u := e.reg()
	e.emit("%s = call i1 @brava_store_unique(ptr %s)", u, cur.reg)
	soleL, cpL, jn := l.b.FreshLabel("o.mu.sole"), l.b.FreshLabel("o.mu.copy"), l.b.FreshLabel("o.mu.done")
	e.emit("br i1 %s, label %%%s, label %%%s", u, soleL, cpL)
	l.b.StartBlock(soleL)
	if dst != base {
		e.store(dst, cur)
		e.clearSlot(base)
	}
	e.emit("br label %%%s", jn)
	l.b.StartBlock(cpL)
	r := l.emitCollCloneTI(cur, ct)
	e.drop(cur, ct) // the copy replaces the old value
	e.store(dst, value{reg: r.reg, ty: "ptr"})
	if dst != base {
		e.clearSlot(base)
	}
	e.emit("br label %%%s", jn)
	l.b.StartBlock(jn)
	// the words of the list, now the loop's own: its element stores and
	// reads touch only elements, so the length, the data block and the
	// width stay what they are here for the whole loop; kept in frame
	// slots, which no store into the heap can reach, LLVM holds them in
	// registers (and tests the width once) where it could not prove the
	// header's words unchanged by the element stores
	// (a make-unique whose result is not the variable's own slot keeps
	// none: its loop's accesses read the header)
	if pinnedElem(setElemType(ct)) && dst == base && in.Pin > 0 {
		if e.pins == nil {
			e.pins = map[int]seqPin{}
		}
		p := seqPin{n: e.p6EntryAlloca("i64"), data: e.p6EntryAlloca("ptr"), word: e.p6EntryAlloca("i64")}
		e.pins[in.Pin] = p
		l.storePin(e.load(dst).reg, p)
	}
}

// pinnedElem: a List element whose slot a loop's pinned words reach inline
// (makeUnique's pin): a Word or Real element (typedWordElem) or a Boolean,
// stored zero-extended at its slot's width like any narrow element.
func pinnedElem(et *check.TypeInfo) bool {
	if _, word := typedWordElem(et); word {
		return true
	}
	return et != nil && et.Kind == check.TkBoolean
}

// boxCell is the slot cell of the value v of a Map's value type vt (one
// cell for both branches of an update): a 128-bit or optional value's
// heap box (slotEncode's, an optional value in its option form first,
// toSlotForm), with the drop that gives the box back if the put raises
// (p6Put; nil for a cell that is the value itself). The Map's slot owns
// the box from the put on (slotOwns), and the put drops the box of a
// value it replaces.
func (e *oirEmitter) boxCell(v value, vt *check.TypeInfo) (value, func()) {
	l := e.l
	v = l.toSlotForm(v, vt)
	if !isBoxedWide(v.ty) {
		return value{reg: slotEncode(l.b, v), ty: "i64"}, nil
	}
	bp := coerce(l.b, v, "ptr")
	c := e.reg()
	e.emit("%s = ptrtoint ptr %s to i64", c, bp)
	if l.keepWideBoxes {
		return value{reg: c, ty: "i64"}, nil
	}
	return value{reg: c, ty: "i64"}, func() {
		e.emit("call void %s(ptr %s)", l.boxPartFn("release"), bp)
	}
}

// p6Put is a Map put (emitCollPut) under propagation by return (#1223):
// the put's own cells (a counted key's or value's reference moved into
// the entry) are given back by cells if the put raises, which it does
// before it stores anything (an allocation, a key's equality); from the
// put on they are the Map's. A persistent put's new Map is the
// instruction's own until it is returned: dropped if ordering its
// entries raises. Under longjmp it is emitCollPut.
func (e *oirEmitter) p6Put(ct *check.TypeInfo, cur, k, v value, inPlace bool, cells func()) value {
	l := e.l
	if cells != nil {
		e.p6Own(cells)
	}
	owned := false
	l.putDone = func(m value) {
		if cells != nil {
			e.p6OwnEnd()
		}
		if !inPlace {
			e.p6Own(func() { e.drop(m, ct) })
			owned = true
		}
	}
	r := l.emitCollPut(ct, cur, k, v, inPlace)
	if l.putDone != nil {
		panic("oir: a Map put emitted without its putDone point (#1223)")
	}
	if owned {
		e.p6OwnEnd()
	}
	return r
}

// moveAfter finds, after instruction ii of b, the move of t into dst with
// only drops of other variables between; nil when the shape is another.
func (e *oirEmitter) moveAfter(b *oir.Block, ii, t, dst int) *oir.Instr {
	for _, in := range b.Instrs[ii+1:] {
		switch {
		case in.Op == oir.IMove && len(in.T) == 1 && in.T[0] == dst && len(in.Args) == 1 && in.Args[0].V == t:
			return in
		case in.Op == oir.IDrop && len(in.Args) == 1 && in.Args[0].V != t && in.Args[0].V != dst:
			continue
		}
		return nil
	}
	return nil
}

// loanSlot reports whether v is a `mutable` parameter of a counted kind: its
// slot is the caller's (rule L).
func (e *oirEmitter) loanSlot(v int) bool {
	pi, ok := e.params[v]
	return ok && e.f.Params[pi].Loan && e.ll[v] == "ptr" && e.slot[v] != "" && e.counted[e.slot[v]]
}

// rebindAfter finds, right after instruction ii of b, the drop of xs and
// the move of t into xs (Insert's completion of `xs = op(xs, …)` with xs
// dead after the call); nil when the shape is another.
func (e *oirEmitter) rebindAfter(b *oir.Block, ii, xs, t int) (*oir.Instr, *oir.Instr) {
	// the drops of the call's other temporaries (an element appended,
	// borrowed and dead after the call) may sit between them, and the
	// `own` of the result a `mutable` binding takes (a slice's, finding
	// #2272): the result is fresh, or xs's own value updated in place,
	// so it is its sole holder's already and the `own` is marked emitted
	var d, own *oir.Instr
	cur := t
	for _, in := range b.Instrs[ii+1:] {
		if d != nil && own == nil && in.Op == oir.IOp && in.What == "own" && len(in.Args) == 1 && in.Args[0].V == t && len(in.T) == 1 {
			own, cur = in, in.T[0]
			continue
		}
		if in.Op != oir.IDrop || len(in.Args) != 1 {
			if d != nil && in.Op == oir.IMove && in.T[0] == xs && in.Args[0].V == cur {
				if own != nil {
					e.skip[own] = true
				}
				return d, in
			}
			return nil, nil
		}
		switch in.Args[0].V {
		case xs:
			if d != nil {
				return nil, nil
			}
			d = in
		case t:
			return nil, nil
		}
	}
	return nil, nil
}

// ---- constructions and projections ---------------------------------------------

// construct is a List literal: a fresh List with its descriptor, its
// elements appended (scalars and Strings: nothing to count).
func (e *oirEmitter) construct(in *oir.Instr) {
	call := in.Src.(*parse.CallExpr)
	l := e.l
	ti := e.ti[in.T[0]]
	if ti != nil && ti.Kind == check.TkUnion {
		e.constructVariant(in, call, ti)
		return
	}
	if ti != nil && ti.Kind == check.TkChannel && ti.Callback != nil {
		e.callbackNew(in, call, ti)
		return
	}
	if ti != nil && (ti.Kind == check.TkGroup || ti.Kind == check.TkClass) {
		// a group value, or the closing construction of a class's
		// constructor (desugarConstructors): every field named
		e.constructGroup(in, call, ti)
		return
	}
	if ti != nil && ti.Kind == check.TkSet && !call.CtorTemplate {
		e.constructSet(in, call, ti)
		return
	}
	if ti != nil && ti.Kind == check.TkCollection && !call.CtorTemplate {
		e.constructMap(in, call, ti)
		return
	}
	if ti == nil || ti.Kind != check.TkSequence || call.CtorTemplate {
		e.refuse("construct")
	}
	for _, a := range call.Args {
		if a.KeyExpr != nil || a.Name.Name != "" || a.From || a.Mutable {
			e.refuse("construct-arg")
		}
	}
	if len(in.Args) != len(call.Args) {
		e.refuse("construct-args")
	}
	et := setElemType(ti)
	// the elements first, each checked against the element type, then the
	// List made and filled in one block: its fresh register is never live
	// across a check's branch (W3 reads a register by its last store)
	var cells []string
	var vals []value
	for _, a := range in.Args {
		if e.ti[a.V] == nil || e.llOf(et) == "" || a.M != oir.Consume {
			e.refuse("construct-elem")
		}
		src := e.load(a.V)
		v := e.bindStore(a.V, src, et, e.llOf(et))
		if v.ty == "double" && e.ti[a.V] != et && et.Kind == check.TkReal && et.HasRealBounds {
			l.emitFloatBoundCheckNamed(v.reg, et, "RangeOverflow") // (a real literal beside a named first element)
		}
		vals = append(vals, v)
	}
	r := e.reg()
	// the List and room for its elements by one call (seq_new_cap) where
	// the literal's descriptor allows (R12: one allocating call fewer)
	// (the room seq_reserve gives a new List: at least four slots, so a
	// literal followed by appends does not grow at once)
	l.seqCap, l.seqCapUsed = 0, false
	if len(vals) > 0 {
		l.seqCap = max(len(vals), 4)
	}
	l.emitLiteralSeqNewTyped(r, call, check.TkSequence, ti) // the literal's descriptor, as the old path picks it
	l.seqCap = 0
	if l.p6() {
		if l.seqCapUsed {
			e.p6FillRoom(r, vals, listSlotTag(ti))
			e.store(in.T[0], value{reg: r, ty: "ptr"})
			return
		}
		e.p6FillSeq(r, vals, listSlotTag(ti), func() { e.drop(value{reg: r, ty: "ptr"}, ti) })
		e.store(in.T[0], value{reg: r, ty: "ptr"})
		return
	}
	for _, c := range cells {
		l.emitRTCall("void @brava_rt_seq_append(ptr %s, i64 %s)", r, c)
	}
	e.store(in.T[0], value{reg: r, ty: "ptr"})
}

// constructSet is a Set literal of scalars or Strings, as lowerConstructor
// builds one: a fresh seq with the Set's descriptor, each element added
// unless an equal one is there (R-07-LIT-12, by value or, for a String,
// by content; a group, class or 128-bit element by its equality
// function), then sorted ascending (R-07-COLL-4). A counted element (a
// String included, P8) is added as its own reference.
func (e *oirEmitter) constructSet(in *oir.Instr, call *parse.CallExpr, ti *check.TypeInfo) {
	l := e.l
	for _, a := range call.Args {
		if a.KeyExpr != nil || a.Name.Name != "" || a.From || a.Mutable {
			e.refuse("construct-arg")
		}
	}
	if len(in.Args) != len(call.Args) || e.llOf(ti) != "ptr" {
		e.refuse("construct-set")
	}
	et := setElemType(ti)
	// the elements first (checked), then the Set made and filled in one
	// block (as constructList)
	type cell struct {
		str bool
		reg string
		v   value
	}
	var cells []cell
	eqFn, byEq := l.collKeyEq(ti)
	// propagation by return: a counted element is added as its own
	// reference (dup), given back by its own landing if the add raises
	// (an element's `==`, an allocation); the operands are given back
	// once the Set is whole (as constructMap)
	owned := l.p6() && e.countedTI(et)
	for _, a := range in.Args {
		if e.ti[a.V] == nil || (e.countedTI(et) && a.M != oir.Consume) {
			e.refuse("construct-elem")
		}
		src := e.load(a.V)
		v := e.bindStore(a.V, src, et, e.llOf(et))
		if seqByContent(et) {
			// a List element (a String among them) by content
			cells = append(cells, cell{true, v.reg, v})
			continue
		}
		if v.ty == "i64" && e.ti[a.V] != et {
			l.emitNarrowCheck(et, v)
		}
		if owned {
			cells = append(cells, cell{false, "", v})
			continue
		}
		cells = append(cells, cell{false, slotEncode(l.b, v), v})
	}
	r := e.reg()
	if e.litBlock != "" {
		r = e.litBlock // a frame local's block (frameLiteral): emptied, then filled in place
		e.emit("store i64 0, ptr %s", r)
	} else {
		l.emitLiteralSeqNewTyped(r, call, check.TkSet, ti) // the literal's descriptor, as the old path picks it
	}
	lb := e.litBlock
	e.p6Own(func() { e.p6DropLiteral(r, lb, ti) })
	for _, c := range cells {
		if c.str {
			// a List element (a String) by content, moved in as its own reference
			// (the runtime gives it back when an equal one is there)
			if owned {
				e.dup(c.v, et)
				cv := c.v
				e.p6Own(func() { e.drop(cv, et) })
			}
			l.ensureExtern("@brava_rt_set_add_inplace_seq")
			l.emitRTCall("void @brava_rt_set_add_inplace_seq(ptr %s, ptr %s)", r, c.reg)
			if owned {
				e.p6OwnEnd()
			}
			continue
		}
		if owned {
			e.dup(c.v, et)
			c.reg = slotEncode(l.b, c.v)
			cv := c.v
			e.p6Own(func() { e.drop(cv, et) })
		}
		if byEq {
			// a group, class or 128-bit element: by its equality function
			// (#401); the element moved in, dropped when an equal one is there
			l.ensureExtern("@brava_rt_set_add_inplace_eq")
			l.emitRTCall("void @brava_rt_set_add_inplace_eq(ptr %s, i64 %s, ptr %s)", r, c.reg, eqFn)
		} else {
			l.ensureExtern("@brava_rt_set_add_inplace")
			l.emitRTCall("void @brava_rt_set_add_inplace(ptr %s, i64 %s)", r, c.reg)
		}
		if owned {
			e.p6OwnEnd()
		}
	}
	l.emitAscendingOrder(r, ti)
	e.p6OwnEnd()
	if owned {
		for _, a := range in.Args {
			if e.countedTI(e.ti[a.V]) && !e.borrowed[a.V] {
				e.drop(e.load(a.V), e.ti[a.V])
			}
		}
	}
	if e.litBlock != "" {
		return
	}
	e.store(in.T[0], value{reg: r, ty: "ptr"})
}

// constructMap is a Map literal, as lowerConstructor builds one: a fresh
// seq with the literal's descriptor, each entry put by the old path's own
// encoding of its key (mapLiteralEntry: a computed key's value, or a
// literal key's source text), its value moved into the slot, then the
// entries in ascending key order (R-07-COLL-4).
func (e *oirEmitter) constructMap(in *oir.Instr, call *parse.CallExpr, ti *check.TypeInfo) {
	l := e.l
	if e.llOf(ti) != "ptr" {
		e.refuse("construct-map")
	}
	// the literal's type by the old path's rule (literalTI, finding
	// #1127): its own, its slot's, the block it is written into (this
	// instruction's type), its keys'; mapLiteralEntry reads the same
	savedCall, savedTI := l.litDestCall, l.litDestTI
	l.litDestCall, l.litDestTI = call, ti
	defer func() { l.litDestCall, l.litDestTI = savedCall, savedTI }()
	mapTI, _ := l.literalTI(call)
	keyIsString, keyTI := true, collKeyType(mapTI)
	if mapTI != nil && mapTI.Kind == check.TkCollection {
		keyIsString = seqByContent(keyTI) // a List key by content, a String's among them
	}
	kt, vt := collKeyType(ti), collValueType(ti)
	r := e.reg()
	if e.litBlock != "" {
		r = e.litBlock // a frame local's block (frameLiteral)
		e.emit("store i64 0, ptr %s", r)
	} else {
		l.emitLiteralSeqNewTyped(r, call, check.TkCollection, ti)
	}
	ai := 0
	next := func() oir.Arg {
		if ai >= len(in.Args) {
			e.refuse("construct-map-args")
		}
		a := in.Args[ai]
		ai++
		if e.ti[a.V] == nil || a.M != oir.Consume {
			e.refuse("construct-map-arg")
		}
		return a
	}
	// the entries' keys and values first, each checked against its type
	type entry struct {
		a      parse.Argument
		kp     *value
		v      value
		ka, va oir.Arg
	}
	var ents []entry
	for _, a := range call.Args {
		if a.From || a.Mutable || a.Value == nil {
			e.refuse("construct-arg")
		}
		en := entry{a: a, ka: oir.Arg{V: -1}}
		if a.KeyExpr != nil {
			ka := next()
			ksrc := e.load(ka.V)
			k := e.bindStore(ka.V, ksrc, kt, e.llOf(kt))
			en.kp, en.ka = &k, ka
		} else if a.Name.Name == "" && !a.KeyText {
			e.refuse("construct-map-key") // the old path's interned "_0" key
		}
		en.va = next()
		vsrc := e.load(en.va.V)
		en.v = e.bindStore(en.va.V, vsrc, vt, e.llOf(vt))
		ents = append(ents, en)
	}
	if ai != len(in.Args) {
		e.refuse("construct-map-args")
	}
	if l.p6() {
		// propagation by return: a put raises (DuplicateKey, an
		// allocation, a key's `==`) with the operands still their
		// slots', as the panic edge says (it consumed nothing). Each
		// entry takes its own references (each put is atomic: all or
		// nothing), the Map is dropped on a raise, and the operands are
		// given back once the Map is whole: the construction's
		// consumption.
		lb := e.litBlock
		e.p6Own(func() { e.p6DropLiteral(r, lb, ti) })
		for _, en := range ents {
			if en.kp != nil {
				e.dup(*en.kp, kt)
			}
			e.dup(en.v, vt)
			e.p6Own(func() {
				if en.kp != nil {
					e.drop(*en.kp, kt)
				}
				e.drop(en.v, vt)
			})
			l.mapLiteralEntry(call, en.a, r, en.v, en.kp, keyIsString, keyTI)
			e.p6OwnEnd()
		}
	}
	if mapTI != nil && mapTI.Kind == check.TkCollection {
		l.emitAscendingOrder(r, mapTI)
	}
	if l.p6() {
		e.p6OwnEnd()
		for _, en := range ents {
			for _, a := range []oir.Arg{en.ka, en.va} {
				if a.V >= 0 && e.countedTI(e.ti[a.V]) && !e.borrowed[a.V] {
					e.drop(e.load(a.V), e.ti[a.V])
				}
			}
		}
	}
	if e.litBlock != "" {
		return
	}
	e.store(in.T[0], value{reg: r, ty: "ptr"})
}

// p6DropLiteral drops a collection literal's partial result r on a raise
// in its construction: a fresh value is released, a frame local's block
// (frameLiteral) emptied (its slots give their references back).
func (e *oirEmitter) p6DropLiteral(r, litBlock string, ti *check.TypeInfo) {
	if litBlock != "" {
		e.l.emitRTCall("void @brava_rt_seq_clear(ptr %s)", r)
		return
	}
	if e.countedTI(ti) {
		e.drop(value{reg: r, ty: "ptr"}, ti)
		return
	}
	e.l.emitRTCall("void @brava_rt_seq_free(ptr %s)", r)
}

// constructGroup is a group construction `G(f = e, …)` naming every
// field: a fresh object with its descriptor (allocObject), each field's
// value moved in (the construction consumes its operands, D-RC-12).
func (e *oirEmitter) constructGroup(in *oir.Instr, call *parse.CallExpr, ti *check.TypeInfo) {
	l := e.l
	if check.IsHardwareRaw(ti) {
		// `Hardware.Raw(bytes)`, `Raw(bytes, bits)`, `Raw(address,
		// length)` (lowerHardwareRawCall): a fresh raw seq, owned; the
		// construction consumes its operands, given back once read
		if len(in.Args) != len(call.Args) || call.CtorTemplate || len(in.T) != 1 {
			e.refuse("hw-raw-construct")
		}
		vals := map[parse.Expr]value{}
		for i, a := range call.Args {
			if a.Name.Name != "" || in.Args[i].M != oir.Consume && in.Args[i].M != oir.Val {
				e.refuse("hw-raw-operand")
			}
			v, _ := e.plain(in.Args[i].V)
			vals[a.Value] = v
		}
		r, ok := e.oldCore(call, vals, func() (value, bool) { return l.lowerHardwareRawCall(call) })
		if !ok || r.ty != "ptr" {
			e.refuse("hw-raw-construct")
		}
		for _, a := range in.Args {
			if a.M == oir.Consume {
				e.drop(e.load(a.V), e.ti[a.V])
			}
		}
		e.store(in.T[0], r)
		return
	}
	gl, ok := l.layoutForTypeInfo(ti)
	if !ok && e.fieldless(ti) && len(call.Args) == 0 && len(in.Args) == 0 && !call.CtorTemplate {
		// an object of no fields (lowerConstructor's fallback): it holds
		// nothing, so every one is the same immortal block (static, behind
		// the Store's immortal header; an allocated one nothing counts
		// would never be freed)
		global := fmt.Sprintf("@.fieldless.obj.%d", len(l.b.Mod.Globals))
		l.b.Mod.AddGlobal(fmt.Sprintf("%s = private constant { i64, i64, i64 } { i64 0, i64 %d, i64 0 }, align 8", global, storeImmortal))
		e.store(in.T[0], value{reg: "getelementptr " + pInbStatic + " (i8, ptr " + global + ", i64 16)", ty: "ptr"})
		return
	}
	if !ok || !gl.counted || call.CtorTemplate || len(in.Args) != len(call.Args) || len(call.Args) > len(gl.fieldNames) {
		e.refuse("construct-group")
	}
	switch gl.typeName {
	case "PanicInfo", "PanicRecord", "PanicRecordInfo", "PanicSuppressed":
		e.refuse("construct-runtime-group") // the runtime's own records (runtimeRecord)
	}
	idx := make([]int, len(call.Args))
	seen := map[int]bool{}
	for i, a := range call.Args {
		if a.KeyExpr != nil || a.From || a.Mutable || a.Name.Name == "" {
			e.refuse("construct-group-arg")
		}
		j, found := gl.fieldIndex(a.Name.Name)
		if !found || seen[j] {
			e.refuse("construct-group-field")
		}
		seen[j] = true
		idx[i] = j
		if in.Args[i].M != oir.Consume || e.ti[in.Args[i].V] == nil {
			e.refuse("construct-group-field-type")
		}
	}
	vals := make([]value, len(in.Args))
	var sinkBudget []int
	for i, a := range in.Args {
		ft := e.fieldTI(ti, gl.fieldNames[idx[i]])
		if ft == nil {
			e.refuse("construct-group-field-type")
		}
		if gl.inlineCap(idx[i]) != 0 {
			// an inline field (finding #839 / #847 / #861): written into
			// its block below; a literal deferred to it (inlineFieldLits)
			// has no value yet
			if e.fieldLit[a.V] == nil {
				vals[i] = e.load(a.V)
				if vals[i].ty != "ptr" {
					e.refuse("construct-inline-field-%s", vals[i].ty)
				}
			}
			continue
		}
		if slot := gl.fieldTypes[idx[i]]; slot == "ptr" && slotWord(e.llOf(ft)) {
			// a field of a type parameter: the uniform pointer slot of
			// the generic layout (a pointer slot holds a word only there,
			// preregisterClass), the word carried in it (lowerMember's
			// coerce)
			x := e.bindStore(a.V, e.load(a.V), ft, e.llOf(ft))
			if !slotWord(x.ty) {
				e.refuse("construct-param-slot-%s", x.ty)
			}
			vals[i] = value{reg: coerce(l.b, x, "ptr"), ty: "ptr"}
			continue
		}
		if slot := gl.fieldTypes[idx[i]]; slot == "ptr" && isBoxedWide(e.llOf(ft)) {
			// a 128-bit value or an inline option in the uniform pointer
			// slot: a fresh box of its own, which the object owns and its
			// descriptor drops (R-00-PERF-6, the old path's coerce)
			x := e.bindStore(a.V, e.load(a.V), ft, e.llOf(ft))
			if !isBoxedWide(x.ty) {
				e.refuse("construct-param-box-%s", x.ty)
			}
			vals[i] = value{reg: coerce(l.b, x, "ptr"), ty: "ptr"}
			continue
		}
		if check.IsSinkBudget(groupFieldType(ti, gl.fieldNames[idx[i]])) {
			// a sink budget (SinkOptions' R-15-REG-2, SinkTimeout's
			// §15.8.5): the Clock Duration as
			// its count of microseconds (the old path's), the Duration
			// the construction took then dropped
			d := e.load(a.V)
			if d.ty != "ptr" || gl.fieldTypes[idx[i]] != "i64" {
				e.refuse("construct-sink-budget")
			}
			vals[i] = value{reg: l.durationMicroseconds(d), ty: "i64"}
			sinkBudget = append(sinkBudget, a.V) // dropped once nothing raises
			continue
		}
		fv := e.load(a.V)
		vals[i] = e.bindStore(a.V, fv, ft, gl.fieldTypes[idx[i]]) // a field's value is a binding (#2109)
	}
	// the fields left out: a static default (a literal, NONE, TRUE /
	// FALSE), an omitted `@T` member NONE (lowerConstructor's default
	// application, §4.1.1); any other default is not carried
	type omitted struct {
		j int
		v value
	}
	var rest []omitted
	for j := range gl.fieldNames {
		if seen[j] {
			continue
		}
		if gl.inlineCap(j) != 0 {
			// an omitted inline field: its empty block (inlineFieldInit)
			// when its default is empty or absent; any other default is
			// not carried
			if len(gl.fieldDefaults) == len(gl.fieldNames) && gl.fieldDefaults[j] != nil && !emptyListDefault(gl.fieldDefaults[j]) {
				e.refuse("construct-inline-default")
			}
			continue
		}
		ft := groupFieldType(ti, gl.fieldNames[j])
		slot := gl.fieldTypes[j]
		var def parse.Expr
		if len(gl.fieldDefaults) == len(gl.fieldNames) {
			def = gl.fieldDefaults[j]
		}
		if c := e.constGroupCall(def, ft); c != nil {
			def = c // `= Pkg.CONSTANT` of a group: the constant's construction
		}
		if gl.typeName == "SinkOptions" && slot == "i64" {
			// SinkOptions left out (R-15-REG-2): priority 0, budget 5 s
			// in microseconds (the old path's)
			d := "0"
			if gl.fieldNames[j] == "budget" {
				d = defaultSinkBudgetMicroseconds
			}
			rest = append(rest, omitted{j, value{reg: d, ty: "i64"}})
			continue
		}
		if ti == check.UniverseSinkRecord("SinkResult") && gl.fieldNames[j] == "annotations" {
			// Omitted annotations are an empty Map, with the normal
			// collection descriptor and ownership of an explicit Map.
			r := e.reg()
			l.emitSeqNew(r, l.builtinCollection(ft))
			rest = append(rest, omitted{j, value{reg: r, ty: "ptr"}})
			continue
		}
		var defaultMember string
		switch member := def.(type) {
		case *parse.IdentExpr:
			defaultMember = member.Name.Name
		case *parse.MemberExpr:
			defaultMember = member.Member.Name
		}
		// A member of an ordinary enum is stored as its ordinal.
		enumDefault := -1
		if defaultMember != "" && ft != nil {
			switch {
			case ft.Kind == check.TkEnum && len(ft.EnumCodes) == 0:
				enumDefault = enumOrdinal(ft, defaultMember)
			case ft.Kind == check.TkUnion && slot == "ptr":
				if v, ok := l.staticNullaryVariant(ft, defaultMember); ok {
					rest = append(rest, omitted{j, v})
					continue
				}
			}
		}
		switch {
		case enumDefault >= 0:
			rest = append(rest, omitted{j, value{reg: fmt.Sprint(enumDefault), ty: slot}})
		case def != nil && ft != nil && emptyListDefault(def) && ft.Kind == check.TkSequence && ft.BoundedCap == 0 &&
			slot == "ptr" && concreteTI(setElemType(ft)) && (gl.inlineCap(j) == 0):
			// `= List()`: a fresh empty List of the field's type, owned by
			// the new object (lowerConstructor's default, evaluated per
			// construction)
			r := e.reg()
			l.emitSeqNew(r, l.builtinCollection(ft))
			rest = append(rest, omitted{j, value{reg: r, ty: "ptr"}})
		case def != nil && ft != nil && slot != "ptr" && !strings.HasPrefix(slot, "{") && staticDefaultFits(e.staticScalarDefault(def), ft):
			// a constant of literal data (StaticConst): its word
			sv := e.staticScalarDefault(def)
			rest = append(rest, omitted{j, value{reg: fmt.Sprint(sv.Word), ty: slot}})
		case def != nil && groupConstructorDefault(def, ft):
			// `= Group(...)` of literal data: a fresh object of the
			// member's group (finding 2202)
			v, ok := e.staticGroup(ft, def.(*parse.CallExpr), 0)
			if !ok {
				e.refuse("construct-group-default")
			}
			rest = append(rest, omitted{j, v})
		case def != nil:
			if ft == nil || !staticFieldDefault(def) {
				e.refuse("construct-group-default")
			}
			var v value
			if ft.Kind == check.TkDecimal {
				v = l.lowerExprMaybeDelta(def, ft)
			} else {
				v = l.lowerExprV(def)
			}
			rest = append(rest, omitted{j, value{reg: coerce(l.b, v, slot), ty: slot}})
		case slot == "ptr":
			rest = append(rest, omitted{j, vNull})
		case strings.HasPrefix(slot, "{i1,"):
			rest = append(rest, omitted{j, value{reg: "zeroinitializer", ty: slot}})
		default:
			e.refuse("construct-group-missing")
		}
	}
	// every inline field's capacity check comes first, while the
	// construction still owns each argument: a check after an earlier
	// argument was copied and dropped would raise into a landing that
	// drops it again (finding #1470)
	for i, a := range in.Args {
		if c := gl.inlineCap(idx[i]); c != 0 && e.fieldLit[a.V] == nil {
			l.inlineCheckFits(vals[i], c)
		}
	}
	var obj string
	if fg := e.fgroup[in.T[0]]; fg != nil {
		obj = fg.value // a frame group (oir_frame_group.go): its block's fields rewritten
	} else {
		obj = l.allocObject(gl)
	}
	if gl.inlineCaps != nil {
		l.inlineFieldInit(gl, obj) // every inline field's empty block, its slot pointing at it
	}
	for _, v := range sinkBudget {
		// (the Duration a budget was read from: the construction's, given
		// back once the object is made; its panic edge gives it back before)
		e.drop(e.load(v), e.ti[v])
	}
	// the literals written straight into their blocks (inlineFieldAssignExpr)
	// come before any argument is given to the object: building one may
	// raise, and a landing drops the arguments the construction still owns
	// (finding #1470)
	for i, a := range in.Args {
		if c := gl.inlineCap(idx[i]); c != 0 {
			if lit := e.fieldLit[a.V]; lit != nil {
				fr := &oirFrame{ti: e.fieldTI(ti, gl.fieldNames[idx[i]]), c: c, block: l.inlineBlock(gl, obj, idx[i])}
				if !e.frameLiteral(lit, fr) {
					e.refuse("construct-inline-literal")
				}
			}
		}
	}
	for i, a := range in.Args {
		v := vals[i]
		if c := gl.inlineCap(idx[i]); c != 0 {
			// any other value is copied (its capacity checked above,
			// R-17-BOUNDED-3) and then dropped, the block holding no
			// reference
			if e.fieldLit[a.V] != nil {
				continue
			}
			l.inlineFieldStoreValueAs(gl, obj, idx[i], v, false) // checked above
			e.drop(v, e.ti[a.V])
			continue
		}
		if v.ty != gl.fieldTypes[idx[i]] {
			e.refuse("construct-group-store-%s", v.ty)
		}
		l.storeField(gl, l.fieldGEP(gl, obj, idx[i]), idx[i], v.reg)
	}
	for _, o := range rest {
		if o.v.ty != gl.fieldTypes[o.j] {
			e.refuse("construct-group-default-%s", o.v.ty)
		}
		l.storeField(gl, l.fieldGEP(gl, obj, o.j), o.j, o.v.reg)
	}
	e.store(in.T[0], value{reg: obj, ty: "ptr"})
}

// staticFieldDefault: a field default whose value is a constant with no
// count (a number, possibly negated, TRUE / FALSE, NONE, a String
// literal without interpolation).
// groupConstructorDefault: a member default that constructs a group of
// the member's type from defaults and literal data only
// (`settings: DisplaySettings = DisplaySettings()`,
// `cells: Extent = Extent(width = 80, height = 24)`): evaluated per
// construction like a literal default (R-04-INIT-1, finding 2202).
func groupConstructorDefault(def parse.Expr, ft *check.TypeInfo) bool {
	call, ok := def.(*parse.CallExpr)
	if !ok || ft == nil || ft.Kind != check.TkGroup {
		return false
	}
	for _, a := range call.Args {
		if !staticFieldDefault(a.Value) && !nestedGroupLiteral(a.Value) {
			return false
		}
	}
	return true
}

// staticGroup builds a group of type ti from a construction of literal
// data, `G(m = 1, n = "x", inner = H(k = 2))`, its omitted members taking
// their declared defaults of the same kinds: a fresh counted object, owned
// (finding 2202). ok is false for anything else, which the caller refuses.
func (e *oirEmitter) staticGroup(ti *check.TypeInfo, call *parse.CallExpr, depth int) (value, bool) {
	l := e.l
	if depth > 16 || ti == nil || ti.Kind != check.TkGroup || call.CtorTemplate {
		return value{}, false
	}
	gl, ok := l.layoutForTypeInfo(ti)
	if !ok || !gl.counted || gl.inlineCaps != nil {
		return value{}, false
	}
	given := map[string]parse.Expr{}
	for _, a := range call.Args {
		if a.Name.Name == "" || a.From || a.Mutable || a.KeyExpr != nil {
			return value{}, false
		}
		given[a.Name.Name] = a.Value
	}
	vals := make([]value, len(gl.fieldNames))
	for j, name := range gl.fieldNames {
		x, written := given[name]
		if !written && len(gl.fieldDefaults) == len(gl.fieldNames) {
			x = gl.fieldDefaults[j]
		}
		ft := groupFieldType(ti, name)
		slot := gl.fieldTypes[j]
		if ft == nil {
			return value{}, false
		}
		var member string
		switch m := x.(type) {
		case *parse.IdentExpr:
			member = m.Name.Name
		case *parse.MemberExpr:
			member = m.Member.Name
		}
		switch {
		case x == nil && slot == "ptr":
			vals[j] = vNull
		case x == nil:
			return value{}, false
		case member != "" && ft.Kind == check.TkEnum && len(ft.EnumCodes) == 0 && enumOrdinal(ft, member) >= 0:
			vals[j] = value{reg: fmt.Sprint(enumOrdinal(ft, member)), ty: slot}
		case member != "" && ft.Kind == check.TkUnion && slot == "ptr":
			v, ok := l.staticNullaryVariant(ft, member)
			if !ok {
				return value{}, false
			}
			vals[j] = v
		case ft.Kind == check.TkGroup:
			inner, isCall := x.(*parse.CallExpr)
			if c := e.constGroupCall(x, ft); c != nil {
				inner, isCall = c, true
			}
			if !isCall {
				return value{}, false
			}
			v, ok := e.staticGroup(ft, inner, depth+1)
			if !ok {
				return value{}, false
			}
			vals[j] = v
		case slot != "ptr" && !strings.HasPrefix(slot, "{") && staticDefaultFits(e.staticScalarDefault(x), ft):
			vals[j] = value{reg: fmt.Sprint(e.staticScalarDefault(x).Word), ty: slot}
		case staticFieldDefault(x) && ft.Kind != check.TkDecimal:
			v := l.lowerExprV(x)
			vals[j] = value{reg: coerce(l.b, v, slot), ty: slot}
		default:
			return value{}, false
		}
	}
	for j, v := range vals {
		if v.ty != gl.fieldTypes[j] {
			return value{}, false
		}
	}
	obj := l.allocObject(gl)
	for j, v := range vals {
		l.storeField(gl, l.fieldGEP(gl, obj, j), j, v.reg)
	}
	return value{reg: obj, ty: "ptr"}, true
}

// constGroupCall: a member default `Pkg.NAME` naming a public constant of
// group type ft in a loaded package, whose value is a construction of
// literal data (`BLACK: Pixel = Pixel(red = 0, ...)`): that construction,
// or nil. (A default's package name is not in the reference map.)
func (e *oirEmitter) constGroupCall(def parse.Expr, ft *check.TypeInfo) *parse.CallExpr {
	m, ok := def.(*parse.MemberExpr)
	if !ok || ft == nil || ft.Kind != check.TkGroup {
		return nil
	}
	obj, ok := m.Object.(*parse.IdentExpr)
	if !ok {
		return nil
	}
	for _, ext := range e.l.externs {
		if ext.Pkg == nil || ext.Pkg.Name != obj.Name.Name {
			continue
		}
		for _, entry := range ext.Pkg.Public {
			cd, isConst := entry.Decl.(*parse.ConstDecl)
			if !isConst || cd.Name.Name != m.Member.Name {
				continue
			}
			if call, isCall := cd.Init.(*parse.CallExpr); isCall && groupConstructorDefault(call, ft) {
				return call
			}
			return nil
		}
	}
	return nil
}

// nestedGroupLiteral: a call whose arguments are literal data or such
// calls again (a group literal inside a group literal).
func nestedGroupLiteral(x parse.Expr) bool {
	call, ok := x.(*parse.CallExpr)
	if !ok {
		return false
	}
	for _, a := range call.Args {
		if !staticFieldDefault(a.Value) && !nestedGroupLiteral(a.Value) {
			return false
		}
	}
	return true
}

func staticFieldDefault(def parse.Expr) bool {
	if u, ok := def.(*parse.UnaryExpr); ok && u.Op == scan.MINUS {
		def = u.X
	}
	switch d := def.(type) {
	case *parse.IntLiteral, *parse.RealLiteral, *parse.BoolLit, *parse.NoneLit:
		return true
	case *parse.StringLiteral:
		return !d.IsFmt
	case *parse.IdentExpr:
		return d.Name.Name == "NONE" || d.Name.Name == "TRUE" || d.Name.Name == "FALSE"
	}
	return false
}

// field is `o.f` of a group or class object: the field's value, owned
// (the read takes its own reference, D-RC-12).
func (e *oirEmitter) field(in *oir.Instr) {
	x := in.Src.(*parse.MemberExpr)
	l := e.l
	if vl, ok := e.narrowF[x]; ok && resultInst(e.ti[in.Args[0].V]) {
		e.resultField(in, vl)
		return
	}
	if vl, ok := e.narrowF[x]; ok && (e.ti[in.Args[0].V].Kind == check.TkUnion || e.presentUnion(in.Args[0].V) != nil) {
		e.variantField(in, x, vl)
		return
	}
	a := in.Args[0].V
	ot := e.ti[a]
	if rec := rawRecord(ot); rec != nil {
		e.recordField(in, x, rec)
		return
	}
	if pt := presentObject(ot); pt != nil && e.ll[a] == "ptr" {
		ot = pt // a narrowed `@T` of an object: the object (the typing's)
	}
	gl, ok := l.layoutForTypeInfo(ot)
	if !ok || l.layoutTI(ot) == "" {
		e.refuse("field-layout")
	}
	i, found := gl.fieldIndex(x.Member.Name)
	obj := e.load(a)
	if e.l.debugMode && check.DebugCheckedOption(e.ti[a]) && obj.ty == "ptr" {
		// a field of an `@T` object the checker narrowed to present
		if !in.Raise {
			e.refuse("option-field-check-edge")
		}
		e.checkPointerPresence(obj)
	}
	if found && gl.inlineCap(i) == 0 && gl.fieldTypes[i] == "ptr" && slotWord(e.ll[in.T[0]]) {
		// a field of a type parameter read from the generic layout's
		// uniform pointer slot: the word it carries (lowerMember)
		want := e.ll[in.T[0]]
		if !slotWord(want) {
			e.refuse("field-param-slot-%s", want)
		}
		fp := e.l.fieldGEP(gl, obj.reg, i)
		r := e.reg()
		e.l.b.EmitLoad(ir.Load{Dst: r, Ty: "ptr", Addr: fp})
		e.store(in.T[0], value{reg: coerce(l.b, value{reg: r, ty: "ptr"}, want), ty: want})
		return
	}
	if found && gl.inlineCap(i) == 0 && gl.fieldTypes[i] == "ptr" && isBoxedWide(e.ll[in.T[0]]) {
		// a 128-bit value or an inline option in the generic layout's
		// uniform pointer slot: read from the object's box (lowerMember's
		// coerce), which stays the object's
		fp := e.l.fieldGEP(gl, obj.reg, i)
		r := e.reg()
		e.l.b.EmitLoad(ir.Load{Dst: r, Ty: "ptr", Addr: fp})
		want := e.ll[in.T[0]]
		e.store(in.T[0], value{reg: coerce(l.b, value{reg: r, ty: "ptr"}, want), ty: want})
		return
	}
	if found && gl.inlineCap(i) != 0 && gl.fieldTypes[i] == "ptr" && e.ll[in.T[0]] == "ptr" {
		// an inline field (finding #839 / #847 / #861): its slot points
		// at the block, whose value a borrow reads in place (immortal: no
		// count); an owned read takes a heap copy of its own
		// (inlineSlotRead), so no value outlives or aliases the block
		fp := e.l.fieldGEP(gl, obj.reg, i)
		r := e.reg()
		e.l.b.EmitLoad(ir.Load{Dst: r, Ty: "ptr", Addr: fp})
		c := gl.inlineCap(i)
		wasBorrowed := e.borrowed[in.T[0]]
		inPlace := e.inlineFieldInPlace(in)
		taken := !inPlace && !wasBorrowed && e.fieldTakenAtOnce(in)
		if wasBorrowed && !inPlace {
			e.refuse("inline-field-borrow") // a borrow (borrows) of a read that is not in place
		}
		v := value{reg: l.inlineSlotRead(c, r, inPlace || taken), ty: "ptr"}
		if taken {
			// the block itself, one reference to an immortal value, which
			// its one use copies and gives back (fieldTakenAtOnce)
			e.dup(v, e.ti[in.T[0]])
		}
		e.store(in.T[0], v)
		return
	}
	if !found || gl.inlineCap(i) != 0 || gl.fieldTypes[i] != e.ll[in.T[0]] {
		e.refuse("field-index")
	}
	fp := e.l.fieldGEP(gl, obj.reg, i)
	r := e.l.loadField(gl, fp, i, e.fieldTI(ot, x.Member.Name))
	take := e.inlTake[in] && !e.borrowed[in.T[0]] && gl.fieldTypes[i] == "ptr"
	if take {
		// a by-value variable's reference moves out (inlineTake): the word is cleared
		// right after its load, which W3 reads as the move
		e.emit("store ptr null, ptr %s", fp)
	}
	v := value{reg: r, ty: gl.fieldTypes[i]}
	if e.l.debugMode && e.l.cr.NarrowedMembers[x] != nil {
		if !in.Raise {
			e.refuse("option-field-payload-check-edge")
		}
		if v.ty == "ptr" || isInlineOpt(v.ty) {
			e.branchPanic(facts.CheckAssert, e.optionPresent(v).reg, "AssertError: read of an absent Option")
		}
	}
	if !e.borrowed[in.T[0]] && !take {
		e.dup(v, e.ti[in.T[0]])
	}
	e.store(in.T[0], l.singleResult(v, l.cr.TypeOf[x]))
}

// get is `xs[i]` on a List: the element, owned (a scalar or an uncounted
// String: nothing to count).
func (e *oirEmitter) get(in *oir.Instr) {
	if in.What == "take-apart" {
		e.takeApart(in) // rule T (take.go)
		return
	}
	if strings.HasPrefix(in.What, "field-address:") {
		e.recordFieldAddress(in)
		return
	}
	if in.What == "option-read" {
		x := e.load(in.Args[0].V)
		if x.ty == "ptr" && check.DebugCheckedOption(e.ti[in.Args[0].V]) {
			// the null test and the payload read share this load
			e.checkPointerPresence(x)
			e.dup(x, e.ti[in.T[0]])
			e.store(in.T[0], x)
			return
		}
		if _, ok := optPayload(x.ty); !ok {
			e.refuse("option-read-representation")
		}
		present := e.reg()
		e.emit("%s = extractvalue %s %s, 0", present, x.ty, x.reg)
		e.branchPanic(facts.CheckAssert, present, "AssertError: read of an absent Option")
		e.store(in.T[0], e.unwrapOpt(x))
		return
	}
	if in.What == "narrow" {
		e.narrowRead(in)
		return
	}
	if _, ok := in.Src.(*parse.MemberExpr); ok {
		e.field(in)
		return
	}
	l := e.l
	a, i := in.Args[0].V, in.Args[1].V
	if r, ok := e.rng[i]; ok {
		// a range subscript (rangeSliceV): a new collection, owned, each
		// slot its own reference (the kernels' seq_dup_all, by the
		// result's descriptor: the source's, a Map's own)
		xs, xt := e.plain(a)
		xt = check.AsList(xt) // a String is a List(CodePoint)
		if xt == nil || (xt.Kind != check.TkSequence && xt.Kind != check.TkSet && xt.Kind != check.TkCollection) {
			e.refuse("slice-of-%s", typeName(xt))
		}
		lo, _ := e.plain(r[0])
		hi, _ := e.plain(r[1])
		if lo.ty == hi.ty && (lo.ty == "i8" || lo.ty == "i16" || lo.ty == "i32") {
			// an enumeration's (or a Byte's) bounds, `slice(m, Day.Mon..Day.Fri)`:
			// ordinals in their storage, widened to the word the key
			// slots hold (an ordinal is never negative)
			wl, wh := e.reg(), e.reg()
			e.emit("%s = zext %s %s to i64", wl, lo.ty, lo.reg)
			e.emit("%s = zext %s %s to i64", wh, hi.ty, hi.reg)
			lo, hi = value{reg: wl, ty: "i64"}, value{reg: wh, ty: "i64"}
		}
		if lo.ty != hi.ty || (lo.ty != "i64" && !(lo.ty == "ptr" && xt.Kind != check.TkSequence)) {
			e.refuse("slice-bounds-%s", lo.ty)
		}
		if at := e.ti[a]; xt.Kind == check.TkSequence && at != nil && check.AsList(at) == xt && e.ll[a] == "ptr" &&
			e.ll[in.T[0]] == "ptr" && e.f.Vars[a].Name != "" {
			if ii := e.instrIndex(in); ii >= 0 {
				// `xs = slice(xs, lo..hi)` (`xs = xs[lo..hi]`) with xs dead
				// after it: the kept run moved down in place when xs is its
				// value's sole holder, else the slice replacing it (D-RC-4,
				// R-00-MUTABLE-18, finding #2272)
				e.rebindUpdate(e.curBlock, ii, in, a, at, func(cur value, inPlace bool) value {
					if inPlace {
						l.ensureExtern("@brava_rt_seq_slice_inplace")
						e.emit("call void @brava_rt_seq_slice_inplace(ptr %s, i64 %s, i64 %s)", cur.reg, lo.reg, hi.reg)
						return cur
					}
					return l.rangeSliceV(xt, cur.reg, lo, hi)
				})
				return
			}
		}
		v := l.rangeSliceV(xt, xs.reg, lo, hi)
		if v.ty != e.ll[in.T[0]] {
			e.refuse("slice-result")
		}
		e.store(in.T[0], v)
		return
	}
	if _, ok := e.posRange[i]; ok {
		e.refuse("index-by-positions")
	}
	if it := e.ti[i]; in.What != "at-element" && it != nil && (it.Kind == check.TkSequence || it.Kind == check.TkSet) && !e.mapKeyIndex(a, it) {
		// a gather by a List or Set of indexes (gatherV): a new List,
		// owned, each slot its own reference (seq_gather / coll_gather's
		// seq_dup_all, by the List's descriptor: the source's, a Map's
		// values' record)
		xs, xt := e.plain(a)
		if xt == nil || (xt.Kind != check.TkSequence && xt.Kind != check.TkCollection) {
			e.refuse("gather-of-%s", typeName(xt))
		}
		ks := e.load(i)
		e.store(in.T[0], l.gatherV(xt, xs.reg, ks))
		return
	}
	xs, xt := e.plain(a)
	xt = check.AsList(xt) // a String is a List(CodePoint): `s[i]` is a List's
	iv, it := e.plain(i)
	if xt != nil && xt.Kind == check.TkCollection {
		e.checkDebugScalarValue(iv, it, collKeyType(xt))
		iv = e.fit(iv, it, collKeyType(xt), e.llOf(collKeyType(xt)))
	} else if iv.ty == "i128" {
		// an index carried at 128 bits (an Integral parameter, a
		// `Position(xs)`): a value past the word is no position, read
		// as 0, which the access rejects (IndexOutOfRange)
		iv = e.wordPosition(iv)
	} else if in.What == "at-element" && isIntType(iv.ty) {
		iv = value{reg: l.widenIntTypedI64(iv, it), ty: "i64"}
	} else if iv.ty != "i64" {
		e.refuse("index-type")
	}
	if xt != nil && xt.Kind == check.TkCollection {
		// `m[k]` (eager, M6): the old path's lookup (mapSubscriptV),
		// its result owned (D-RC-12)
		el := l.mapSubscriptV(xt, xs.reg, iv, nil, e.ti[in.T[0]])
		if el.ty != e.ll[in.T[0]] {
			e.refuse("map-index-%s-%s", el.ty, e.ll[in.T[0]])
		}
		e.dup(el, e.ti[in.T[0]])
		e.store(in.T[0], el)
		return
	}
	idx := e.reg()
	e.emit("%s = sub i64 %s, 1", idx, iv.reg)
	// the element is read in the frame, whatever it holds
	// (emitSeqSlotChecked: the length test, IndexOutOfRange raised in the
	// frame, a plain load of the slot word; no call, so no status to test
	// after it, finding #1165; W3 reaches its fixed point over the new
	// blocks since it visits in reverse postorder, #1253)
	tag := listSlotTag(xt) // (the slot's width, finding #1540)
	var raw string
	if pin, ok := e.pins[in.Pin]; ok && in.Unique && in.Pin > 0 && e.frame[a] == nil {
		raw = l.pinnedSlotChecked(pin, idx, tag).load() // the loop's words (makeUnique)
	} else {
		raw = l.emitSeqSlotCheckedK(xs.reg, idx, tag, e.frame[a] != nil || in.WidthKnown).load()
	}
	el := slotDecode(l.b, raw, e.ll[in.T[0]])
	e.dup(el, e.ti[in.T[0]])
	e.store(in.T[0], el)
}

func (e *oirEmitter) wordPosition(iv value) value {
	w, back, fits, r := e.reg(), e.reg(), e.reg(), e.reg()
	e.emit("%s = trunc i128 %s to i64", w, iv.reg)
	e.emit("%s = sext i64 %s to i128", back, w)
	e.emit("%s = icmp eq i128 %s, %s", fits, back, iv.reg)
	e.emit("%s = select i1 %s, i64 %s, i64 0", r, fits, w)
	return value{reg: r, ty: "i64"}
}

func (e *oirEmitter) optionPresent(x value) value {
	r := e.reg()
	if x.ty == "ptr" {
		e.emit("%s = icmp ne ptr %s, null", r, x.reg)
	} else {
		e.emit("%s = extractvalue %s %s, 0", r, x.ty, x.reg)
	}
	return value{reg: r, ty: "i1"}
}

func (e *oirEmitter) checkPointerPresence(x value) {
	e.branchPanic(facts.CheckAssert, e.optionPresent(x).reg, "AssertError: read of an absent Option")
}

// ---- iteration ---------------------------------------------------------------

// iterOp is the iteration protocol (oir/build.go forStmt): an iterator
// over a range keeps the next value and the last; over a List it holds
// its own reference to the List (the snapshot) and a position.
func (e *oirEmitter) iterOp(in *oir.Instr) {
	l := e.l
	switch in.What {
	case "coro-yield":
		e.coroYield(in)
	case "iterator":
		it := e.iter[in.T[0]]
		src := in.Args[0].V
		if it.cls {
			// a copy of the iterator object, the loop's own (the
			// insertion pass drops it when the loop ends)
			if e.borrowed[in.T[0]] {
				e.refuse("for-over-class-borrowed")
			}
			x := e.load(src)
			if e.linear[src] {
				// a Releasable iterator moves into the loop's binding
				// (its release ends the loop, R-10-LOOP-4)
				if in.Args[0].M != oir.Consume {
					e.refuse("for-over-class-linear")
				}
			} else {
				e.dup(x, e.ti[src])
			}
			e.store(in.T[0], x)
			return
		}
		if it.list && it.stream != "" {
			// an Iterable object: the stream its `iterator` returns, a new
			// List the iterator owns (the insertion pass drops it when the
			// loop ends); the object only read
			if e.borrowed[in.T[0]] || e.ll[src] != "ptr" {
				e.refuse("for-over-iterable-borrowed")
			}
			r := e.reg()
			e.emit("%s = call ptr %s(ptr %s)", r, it.stream, e.load(src).reg)
			if it.lazy {
				e.lazyIterOwned(in, it, value{reg: r, ty: "ptr"})
				return
			}
			e.store(in.T[0], value{reg: r, ty: "ptr"})
			e.emit("store i64 0, ptr %s", it.cur)
			return
		}
		if it.lazy && !it.mapKV {
			// an Iterable value: a stream starts an iteration; a List is
			// walked by position (lazy.go)
			e.lazyIterStart(in, it, func(x value) {
				e.dup(x, e.ti[src])
				e.store(in.T[0], x)
				e.emit("store i64 0, ptr %s", it.cur)
			})
			return
		}
		if it.list {
			x := e.load(src)
			ordered := it.mapKV && l.orderedMap(e.ti[src])
			switch {
			case ordered && !e.borrowed[in.T[0]]:
				// a Map walks ascending: the iterator's own reference to
				// it, or to a settled copy when it is shared with a pending
				// run (no shared value written, finding #2091)
				x = value{reg: l.emitCollOrderedOwned(x.reg), ty: "ptr"}
			case ordered:
				// a borrow: the view's copy, if any, given back at the
				// iterator's drop
				orig := x.reg
				x = value{reg: l.emitCollOrdered(orig), ty: "ptr"}
				ms, vs := l.lyAlloca("ptr"), l.lyAlloca("ptr")
				e.emit("store ptr %s, ptr %s", orig, ms)
				e.emit("store ptr %s, ptr %s", x.reg, vs)
				if e.viewSlots == nil {
					e.viewSlots = map[int][2]string{}
				}
				e.viewSlots[in.T[0]] = [2]string{ms, vs}
			case !e.borrowed[in.T[0]]:
				// the iterator owns its source (a reference of its own):
				// a body that updates the iterated binding finds it shared
				// and updates a copy (D-RC-4), the loop walking the value
				// it began with
				e.dup(x, e.ti[src])
			}
			if o, ok := e.iterHold[in.T[0]]; ok {
				// a walk of an inline field in place: the iterator holds
				// the object, whose storage the block is (inlineFieldInPlace)
				h := e.load(o)
				e.dup(h, e.ti[o])
				e.emit("store ptr %s, ptr %s", h.reg, e.holdSlot[in.T[0]])
			}
			e.store(in.T[0], x)
			e.emit("store i64 0, ptr %s", it.cur)
			if e.hoistListWords(it, in.T[0]) {
				// the walk's own reference keeps the list's words as they are
				// (R-10-LOOP-4): read them once
				e.emit("store i64 %s, ptr %s", l.seqWord(x.reg, 0, "i64"), it.hi)
				e.emit("store ptr %s, ptr %s.data", l.seqWord(x.reg, 16, "ptr"), it.cur)
				e.emit("store i64 %s, ptr %s.capw", l.seqWord(x.reg, 8, "i64"), it.cur)
			}
			return
		}
		var lo, hi value
		if xs, ok := e.posRange[src]; ok {
			n, counted := e.posCount[src]
			if !counted {
				x, xt := e.plain(xs)
				n = e.countV(x, xt)
			}
			if !it.hasStep {
				e.iterUnit(it, "i64", "1", n.reg)
				return
			}
			lo, hi = value{reg: "1", ty: "i64"}, value{reg: coerce(l.b, n, "i64"), ty: "i64"}
		} else if it.rv {
			p := e.rangePartsV(e.load(src), e.ti[src])
			if p.bty != e.iterW(it) {
				e.refuse("for-over-range-rep") // (iterRep chose its representation's word)
			}
			lo, hi = value{reg: p.lo, ty: p.bty}, value{reg: p.hi, ty: p.bty}
			if it.runs != nil {
				// the member positions of its bounds (the cursor walks
				// positions, next maps each to its member)
				lo = value{reg: l.emitMemberIndex(p.lo, it.runs), ty: "i64"}
				hi = value{reg: l.emitMemberIndex(p.hi, it.runs), ty: "i64"}
			}
		} else if b, ok := e.typeRng[src]; ok {
			if !it.hasStep {
				e.iterUnit(it, "i64", fmt.Sprint(b[0]), fmt.Sprint(b[1]))
				return
			}
			lo, hi = value{reg: fmt.Sprint(b[0]), ty: "i64"}, value{reg: fmt.Sprint(b[1]), ty: "i64"}
		} else {
			r := e.rng[src]
			lo, _ = e.plain(r[0]) // (a Byte bound on the word, zero-extended)
			hi, _ = e.plain(r[1])
			// an enumeration's ordinal stored narrow: on the word,
			// zero-extended (ordinals are non-negative)
			widen := func(v value, t *check.TypeInfo) value {
				if (v.ty == "i8" || v.ty == "i16" || v.ty == "i32") && t != nil && (t.Kind == check.TkEnum || t.Kind == check.TkChar) {
					w := e.reg()
					e.emit("%s = zext %s %s to i64", w, v.ty, v.reg)
					return value{reg: w, ty: "i64"}
				}
				return v
			}
			lo, hi = widen(lo, e.ti[r[0]]), widen(hi, e.ti[r[1]])
			if it.runs != nil {
				lo = value{reg: l.emitMemberIndex(lo.reg, it.runs), ty: "i64"}
				hi = value{reg: l.emitMemberIndex(hi.reg, it.runs), ty: "i64"}
			}
			if e.iterW(it) == "i128" {
				// a 128-bit range: both bounds at 128 bits by their reading
				lo = value{reg: l.liftI128(lo, it.u), ty: "i128"}
				hi = value{reg: l.liftI128(hi, it.u), ty: "i128"}
			}
			if (lo.ty == "i128" || hi.ty == "i128") && e.iterW(it) == "i64" && e.llOf(it.elem) == "i64" && !check.IsWideUnsigned(e.ti[r[0]]) && !check.IsWideUnsigned(e.ti[r[1]]) &&
				e.ti[r[0]] != nil && e.ti[r[1]] != nil && e.ti[r[0]].Kind != check.TkDecimal && e.ti[r[1]].Kind != check.TkDecimal {
				// a bound computed at 128 bits (an `Integral` result) of a
				// loop over the word: checked to fit it (rangeBoundsOf's
				// boundWord64, RangeOverflow past it)
				lo = value{reg: l.boundWord64(lo, false), ty: "i64"}
				hi = value{reg: l.boundWord64(hi, false), ty: "i64"}
			}
			if lo.ty != e.iterW(it) || hi.ty != e.iterW(it) || ((check.IsWord(e.ti[r[0]]) || check.IsWord(e.ti[r[1]])) && !it.u) {
				e.refuse("range-bounds")
			}
		}
		W := e.iterW(it)
		if it.hasStep {
			sv, _ := e.plain(it.step)
			if sv.ty != "i64" {
				e.refuse("step-type")
			}
			if W == "i128" {
				sv = value{reg: l.liftI128(sv, it.u && check.IsWord(e.ti[it.step])), ty: "i128"}
			}
			// a zero step panics StepZero (lowerForRangeRegsTy); a
			// negative one walks from the last value down
			z := e.reg()
			e.emit("%s = icmp ne %s %s, 0", z, W, sv.reg)
			okL, failL := l.b.FreshLabel("o.step_ok"), l.b.FreshLabel("o.step_zero")
			e.l.checkBranch(facts.CheckLimit, z, true, okL, failL, failStepZero)
			l.b.StartBlock(okL)
			neg := e.rangeStepNegative(it, sv.reg)
			// the trip count t = floor((hi - lo) / |step|) steps from the
			// first value to the last, the counter k from 0 to t: a count
			// of values (t + 1) would wrap for the full word's span. The
			// span is an unsigned difference (only read while lo <= hi),
			// |step| unsigned too (|INT_MIN| is 2 ** 63).
			start, ng, abs, span, t, g := e.reg(), e.reg(), e.reg(), e.reg(), e.reg(), e.reg()
			e.emit("%s = select i1 %s, %s %s, %s %s", start, neg, W, hi.reg, W, lo.reg)
			e.emit("%s = sub %s 0, %s", ng, W, sv.reg)
			e.emit("%s = select i1 %s, %s %s, %s %s", abs, neg, W, ng, W, sv.reg)
			e.emit("%s = sub %s %s, %s", span, W, hi.reg, lo.reg)
			e.emit("%s = udiv %s %s, %s", t, W, span, abs)
			le := "sle"
			if it.u {
				le = "ule"
			}
			e.emit("%s = icmp %s %s %s, %s", g, le, W, lo.reg, hi.reg)
			e.emit("store %s %s, ptr %s", W, start, it.cur)
			e.emit("store %s %s, ptr %s", W, hi.reg, it.hi)
			e.emit("store %s 0, ptr %s.k", W, it.cur)
			e.emit("store %s %s, ptr %s.t", W, t, it.cur)
			e.emit("store %s %s, ptr %s.step", W, sv.reg, it.cur)
			e.emit("store i1 %s, ptr %s.more", g, it.cur)
			return
		}
		if r, ok := e.rng[src]; ok && e.nonNegativeConst(r[0]) {
			it.nonneg = true
		}
		e.iterUnit(it, W, lo.reg, hi.reg)
	case "next":
		it := e.iter[in.Args[0].V]
		if it.mapKV {
			e.nextEntry(in, it)
			return
		}
		if it.pack != nil && it.lazy {
			e.lazyNext(in, it, func() { e.nextPack(in, it) })
			return
		}
		if it.pack != nil {
			e.nextPack(in, it)
			return
		}
		if it.cls {
			e.nextObject(in, it)
			return
		}
		if it.lazy && it.pack == nil {
			if len(in.T) != 2 {
				e.refuse("lazy-next-arity")
			}
			e.lazyNext(in, it, func() { e.nextList(in, it) })
			return
		}
		if it.list {
			e.nextList(in, it)
			return
		}
		e.nextRangeStep(in, it)
	default:
		e.chunkOp(in)
	}
}

// nextList is a step of a `for` over a List: the element at the position.
func (e *oirEmitter) nextList(in *oir.Instr, it *oirIter) {
	l := e.l
	found, elem := in.T[0], in.T[1]
	{
		{
			xs := e.load(in.Args[0].V)
			pos := e.reg()
			e.l.b.EmitLoad(ir.Load{Dst: pos, Ty: "i64", Addr: it.cur})
			// (the length word and the slot read in the frame, no call: the
			// position is below the length just read; the slot's width is
			// the element type's, tested against the seq's own tag, a
			// word's too, unless the element type fixes the width
			// (slotWidthKnown): an erased generic body steps a narrow List
			// as words, finding #1774)
			hoist := e.hoistListWords(it, in.Args[0].V)
			n := e.listLimit(in, it, xs, hoist)
			ok := e.reg()
			e.emit("%s = icmp slt i64 %s, %s", ok, pos, n)
			e.store(found, value{reg: ok, ty: "i1"})
			getL, noneL, jn := l.b.FreshLabel("o.next"), l.b.FreshLabel("o.done"), l.b.FreshLabel("o.stepped")
			e.emit("br i1 %s, label %%%s, label %%%s", ok, getL, noneL)
			l.b.StartBlock(getL)
			lti := e.ti[in.Args[0].V]
			var raw string
			if hoist {
				data, cw := e.reg(), e.reg()
				e.l.b.EmitLoad(ir.Load{Dst: data, Ty: "ptr", Addr: it.cur + ".data"})
				e.l.b.EmitLoad(ir.Load{Dst: cw, Ty: "i64", Addr: it.cur + ".capw"})
				ref := l.seqSlotFromWords(data, cw, pos, listSlotTag(lti), !slotWidthKnown(lti))
				if in.WidthKnown {
					ref.dyn = "" // the loop's width test holds (oir/loops.go)
				}
				raw = ref.load()
			} else {
				raw = l.seqSlotInRange(xs.reg, pos, listSlotTag(lti), e.frame[in.Args[0].V] != nil || in.WidthKnown, !slotWidthKnown(lti)).load()
			}
			// (pos < the length just read: read with no check)
			el := slotDecode(l.b, raw, e.ll[elem])
			if !e.borrowed[elem] {
				e.dup(el, e.ti[elem])
			}
			e.store(elem, el)
			nx := e.reg()
			e.emit("%s = add i64 %s, 1", nx, pos)
			e.emit("store i64 %s, ptr %s", nx, it.cur)
			e.emit("br label %%%s", jn)
			l.b.StartBlock(noneL)
			if e.ll[elem] == "ptr" {
				e.store(elem, vNull)
			} else {
				e.store(elem, value{reg: "zeroinitializer", ty: e.ll[elem]})
			}
			e.emit("br label %%%s", jn)
			l.b.StartBlock(jn)
			return
		}
	}
}

// nextRange is a step of a `for` over a range: the cursor's value (LR1,
// finding #2331).
//
// The counter is advanced only while the value just yielded is not the
// range's last: a unit step compares the cursor with the last value, a
// stepped one the trip counter k with the trip count t (the number of
// steps from the first value to the last, floor(span / |step|), computed
// by the iterator). So `cur + step` always lies between the range's
// bounds, never past the word, and the count of iterations is a function
// LLVM's induction-variable analysis can see: `cur == hi` (or `k == t`)
// is the loop's one exit test, with the `more` flag a phi after mem2reg.
// The old shape added with llvm.sadd.with.overflow and, on overflow,
// pulled the bound in (`cur = hi; hi = hi - 1`), which left no induction
// variable and a library call in the body. The trip count is never
// computed as span / step + 1, which wraps for the full word's span.
func (e *oirEmitter) nextRange(in *oir.Instr, it *oirIter) {
	l := e.l
	found, elem := in.T[0], in.T[1]
	{
		// the cursor's width (iterRep): the word, or a 128-bit range's
		// word; an unsigned word or 128-bit range reads unsigned
		W := e.iterW(it)
		cur, more := e.reg(), e.reg()
		e.l.b.EmitLoad(ir.Load{Dst: cur, Ty: W, Addr: it.cur})
		e.l.b.EmitLoad(ir.Load{Dst: more, Ty: "i1", Addr: it.cur + ".more"})
		e.store(found, value{reg: more, ty: "i1"})
		cv := value{reg: cur, ty: W}
		if it.runs != nil {
			// a member position: its member (emitMemberAt), only while
			// one is left (past the last position it maps nowhere)
			cv = value{reg: l.emitMemberAt(cur, it.runs), ty: "i64"}
		}
		if W == "i128" && e.ll[elem] != "i128" {
			e.refuse("for-wide-elem-%s", e.ll[elem])
		}
		if ll := e.ll[elem]; W == "i64" && ll != "i64" && isIntType(ll) && ll != "i128" {
			// an enumeration's member by its ordinal (`for d in Day'range`)
			cv = value{reg: coerce(l.b, cv, ll), ty: ll}
		}
		e.store(elem, cv)
		// the next value, only while one is left
		stepL, jn := l.b.FreshLabel("o.step"), l.b.FreshLabel("o.stepped")
		e.emit("br i1 %s, label %%%s, label %%%s", more, stepL, jn)
		l.b.StartBlock(stepL)
		last := e.reg()
		var k string
		if it.hasStep {
			var t string
			k, t = e.reg(), e.reg()
			e.l.b.EmitLoad(ir.Load{Dst: k, Ty: W, Addr: it.cur + ".k"})
			e.l.b.EmitLoad(ir.Load{Dst: t, Ty: W, Addr: it.cur + ".t"})
			e.emit("%s = icmp eq %s %s, %s", last, W, k, t)
		} else {
			hi := e.reg()
			e.l.b.EmitLoad(ir.Load{Dst: hi, Ty: W, Addr: it.hi})
			e.emit("%s = icmp eq %s %s, %s", last, W, cur, hi)
		}
		endL, nextL := l.b.FreshLabel("o.step_end"), l.b.FreshLabel("o.step_next")
		e.emit("br i1 %s, label %%%s, label %%%s", last, endL, nextL)
		l.b.StartBlock(endL)
		e.emit("store i1 false, ptr %s.more", it.cur)
		e.emit("br label %%%s", jn)
		l.b.StartBlock(nextL)
		step := "1"
		if it.hasStep {
			sv, k1 := e.reg(), e.reg()
			e.l.b.EmitLoad(ir.Load{Dst: sv, Ty: W, Addr: it.cur + ".step"})
			e.emit("%s = add "+pNuwCounter+" %s %s, 1", k1, W, k)
			e.emit("store %s %s, ptr %s.k", W, k1, it.cur)
			step = sv
		}
		nx := e.reg()
		e.emit("%s = add %s %s %s, %s", nx, e.counterFlags(it, in.Args[0].V), W, cur, step)
		e.emit("store %s %s, ptr %s", W, nx, it.cur)
		e.emit("br label %%%s", jn)
		l.b.StartBlock(jn)
	}
}

// iterUnit starts a unit-step range loop over the cursor width W: the
// first value, the last, and whether there is one (lo <= hi; `5..1` runs
// zero times, R-10-STEP-2).
func (e *oirEmitter) iterUnit(it *oirIter, W, lo, hi string) {
	le := "sle"
	if it.u {
		le = "ule"
	}
	g := e.reg()
	if v, err := strconv.ParseInt(lo, 10, 64); err == nil && v >= 0 {
		it.nonneg = true
	}
	e.emit("store %s %s, ptr %s", W, lo, it.cur)
	e.emit("store %s %s, ptr %s", W, hi, it.hi)
	e.emit("%s = icmp %s %s %s, %s", g, le, W, lo, hi)
	e.emit("store i1 %s, ptr %s.more", g, it.cur)
}

// hoistListWords reports a `for x in xs` walk of a List or Set whose
// length, data pointer and capacity word are read once, in the iterator
// (LR2, finding #2331). The walk holds its own reference to the list
// (R-10-LOOP-4: a body that updates the iterated binding finds it shared
// and updates a copy), or borrows a value the body does not write; an
// element store writes slots, never the three header words (L6). A frame
// block, a walk held through an inline field, a lazy stream, a Map, a pack
// and a class iterator keep a read per step.
func (e *oirEmitter) hoistListWords(it *oirIter, itv int) bool {
	if !it.list || it.lazy || it.stream != "" || it.mapKV || it.pack != nil || it.cls {
		return false
	}
	if e.frame[itv] != nil {
		return false
	}
	if _, held := e.iterHold[itv]; held {
		return false
	}
	return true
}

// counterFlags are the K1 flags on the increment of a range loop's
// counter (design 2.2): the add runs only while the counter is not the
// last value, so a signed cursor does not wrap (nsw) and an unsigned one,
// or one known not to be negative, does not either (nuw).
func (e *oirEmitter) counterFlags(it *oirIter, itv int) string {
	switch {
	case it.hasStep && it.u && check.IsWord(e.ti[it.step]):
		return pNuwCounter
	case it.hasStep && it.u:
		return ""
	case it.u:
		return pNuwCounter
	case it.hasStep || !e.cursorNonNegative(it, itv):
		return pNswCounter
	}
	return pNswCounter + " " + pNuwCounter
}

// nonNegativeConst reports a variable that one IConst defines, with a
// literal value that is not negative (a range's first value `1`).
func (e *oirEmitter) nonNegativeConst(v int) bool {
	var def *oir.Instr
	for _, b := range e.f.Blocks {
		for _, in := range b.Instrs {
			for _, t := range in.T {
				if t != v {
					continue
				}
				if def != nil || in.Op != oir.IConst {
					return false
				}
				def = in
			}
		}
	}
	if def == nil {
		return false
	}
	if def.HasWord {
		return def.Word >= 0
	}
	if lit, ok := def.Src.(*parse.IntLiteral); ok {
		t := strings.ReplaceAll(lit.Text, "_", "")
		return t != "" && t[0] >= '0' && t[0] <= '9'
	}
	return false
}

// cursorNonNegative reports a unit-step cursor whose values are never
// negative: the positions of a list, a member position of a type with
// holes, or an element type whose range starts at 0 or above.
func (e *oirEmitter) cursorNonNegative(it *oirIter, itv int) bool {
	if it.runs != nil || it.nonneg {
		return true
	}
	if lo, _, ok := boundsI128(it.elem); ok && lo.Sign() >= 0 && !check.IsWord(it.elem) {
		return true
	}
	return false
}

func (e *oirEmitter) rangeStepNegative(it *oirIter, step string) string {
	if it.u && check.IsWord(e.ti[it.step]) {
		return "false"
	}
	neg := e.reg()
	e.emit("%s = icmp slt %s %s, 0", neg, e.iterW(it), step)
	return neg
}

// nextObject is a step of `for x in it` over a class implementing
// Iterator(T): `next(mutable it)` on the iterator's slot (it rebinds
// it), its `@T` result owned (D-RC-12): present, the element is its
// value; NONE ends the loop (lowerForUserIterator).
func (e *oirEmitter) nextObject(in *oir.Instr, it *oirIter) {
	l := e.l
	found, elem, itv := in.T[0], in.T[1], in.Args[0].V
	if e.slot[itv] == "" || e.borrowed[elem] {
		e.refuse("for-over-class-step")
	}
	retTy := it.next.retType
	item := e.reg()
	e.emit("%s = call %s %s(ptr %s)", item, retTy, it.next.mangled, e.slot[itv])
	var present string
	var payload value
	if strings.HasPrefix(retTy, "{i1, ") {
		present, payload.reg = e.reg(), e.reg()
		e.emit("%s = extractvalue %s %s, 0", present, retTy, item)
		e.emit("%s = extractvalue %s %s, 1", payload.reg, retTy, item)
		payload.ty = retTy[len("{i1, ") : len(retTy)-1]
	} else if retTy == "ptr" {
		present = e.reg()
		e.emit("%s = icmp ne ptr %s, null", present, item)
		payload = value{reg: item, ty: "ptr"}
	} else {
		e.refuse("for-over-class-result-%s", retTy)
	}
	e.store(found, value{reg: present, ty: "i1"})
	if payload.ty != e.ll[elem] {
		payload = e.fit(payload, it.elem, e.ti[elem], e.ll[elem])
	}
	if payload.ty != e.ll[elem] {
		e.refuse("for-over-class-elem-type")
	}
	e.store(elem, payload) // NONE: null or zero, which its drop leaves alone
	_ = l
}

// nextEntry is a step of `for k, v in m`: the key at the position, the
// value after it, both owned (a loop element only read is a borrow), the
// position stepped by an entry (lowerForSeq's two-variable shape, #102).
// nextPack is the next pack of a tuple generator's stream (lowerForSeq's
// multiYieldElemTypes arm): each variable a part, read from the pack the
// stream holds, owned (a counted part its own reference).
func (e *oirEmitter) nextPack(in *oir.Instr, it *oirIter) {
	l := e.l
	found, vs := in.T[0], in.T[1:]
	xs := e.load(in.Args[0].V)
	pos := e.reg()
	e.l.b.EmitLoad(ir.Load{Dst: pos, Ty: "i64", Addr: it.cur})
	n := l.seqCount(xs.reg)
	ok := e.reg()
	e.emit("%s = icmp slt i64 %s, %s", ok, pos, n)
	e.store(found, value{reg: ok, ty: "i1"})
	getL, noneL, jn := l.b.FreshLabel("o.next"), l.b.FreshLabel("o.done"), l.b.FreshLabel("o.stepped")
	e.emit("br i1 %s, label %%%s, label %%%s", ok, getL, noneL)
	l.b.StartBlock(getL)
	w := l.seqSlotRead(xs.reg, pos) // (pos < the length just read: no check)
	pk := e.reg()
	e.emit("%s = inttoptr i64 %s to ptr", pk, w)
	for i, v := range vs {
		raw := l.seqSlotRead(pk, fmt.Sprint(i)) // (a cell of the pack: in range by construction)
		x := slotDecode(l.b, raw, e.ll[v])
		if !e.borrowed[v] {
			e.dup(x, e.ti[v])
		}
		e.store(v, x)
	}
	nx := e.reg()
	e.emit("%s = add i64 %s, 1", nx, pos)
	e.emit("store i64 %s, ptr %s", nx, it.cur)
	e.emit("br label %%%s", jn)
	l.b.StartBlock(noneL)
	for _, v := range vs {
		if e.ll[v] == "ptr" {
			e.store(v, vNull)
		} else if isIntType(e.ll[v]) {
			e.store(v, value{reg: "0", ty: e.ll[v]})
		} else {
			e.store(v, value{reg: "zeroinitializer", ty: e.ll[v]})
		}
	}
	e.emit("br label %%%s", jn)
	l.b.StartBlock(jn)
}

func (e *oirEmitter) nextEntry(in *oir.Instr, it *oirIter) {
	l := e.l
	found, kv, vv := in.T[0], in.T[1], in.T[2]
	m := e.load(in.Args[0].V)
	pos := e.reg()
	e.l.b.EmitLoad(ir.Load{Dst: pos, Ty: "i64", Addr: it.cur})
	n := l.seqCount(m.reg)
	ok := e.reg()
	e.emit("%s = icmp slt i64 %s, %s", ok, pos, n)
	e.store(found, value{reg: ok, ty: "i1"})
	getL, noneL, jn := l.b.FreshLabel("o.next"), l.b.FreshLabel("o.done"), l.b.FreshLabel("o.stepped")
	e.emit("br i1 %s, label %%%s, label %%%s", ok, getL, noneL)
	l.b.StartBlock(getL)
	// both cells are read (the calls that may raise) before either takes
	// its reference into its slot: the entry is read whole or not at all
	var raws [2]string
	for i := range raws {
		at := pos
		if i == 1 {
			at = e.reg()
			e.emit("%s = add i64 %s, 1", at, pos)
		}
		// (pos < the length just read, and even: a Map's flat sequence
		// holds whole entries, so pos + 1 is in range too: no check)
		raws[i] = l.seqSlotRead(m.reg, at)
	}
	for i, v := range []int{kv, vv} {
		x := slotDecode(l.b, raws[i], e.ll[v])
		if !e.borrowed[v] {
			e.dup(x, e.ti[v])
		}
		e.store(v, x)
	}
	nx := e.reg()
	e.emit("%s = add i64 %s, 2", nx, pos)
	e.emit("store i64 %s, ptr %s", nx, it.cur)
	e.emit("br label %%%s", jn)
	l.b.StartBlock(noneL)
	for _, v := range []int{kv, vv} {
		if e.ll[v] == "ptr" {
			e.store(v, vNull)
		} else {
			e.store(v, value{reg: "zeroinitializer", ty: e.ll[v]})
		}
	}
	e.emit("br label %%%s", jn)
	l.b.StartBlock(jn)
}

var _ = fmt.Sprintf

var builtinFnNames = check.BuiltinFunctionNames()

// rawRecord is the record group R of a compiler-private unit's `@R`, the
// raw address of a runtime record (R-16-INTR-17), or nil.
func rawRecord(ti *check.TypeInfo) *check.TypeInfo {
	if ti != nil && ti.Kind == check.TkRef && ti.RawAddress && ti.Elem != nil && ti.Elem.Kind == check.TkGroup {
		return ti.Elem
	}
	return nil
}

// storeRecordField is `r.f = v` of a runtime record reached through its
// raw address (R-16-INTR-17): the field is written in place, with no
// count on either side (a record holds no counted value); the result is
// the record's address, the place's value again.
func (e *oirEmitter) storeRecordField(in *oir.Instr) {
	l := e.l
	rec := rawRecord(e.ti[in.Args[0].V])
	gl, ok := l.layoutForTypeInfo(rec)
	if !ok || l.layoutTI(rec) == "" {
		e.refuse("record-field-layout")
	}
	name := strings.TrimPrefix(in.What, "store-field:")
	i, found := gl.fieldIndex(name)
	if !found || gl.inlineCap(i) != 0 {
		e.refuse("record-field-index")
	}
	ft := groupFieldType(rec, name)
	if e.countedTI(ft) {
		e.refuse("record-field-counted")
	}
	base := e.load(in.Args[0].V)
	vv := in.Args[1].V
	// (the runtime's arithmetic is the machine's, as a `wr` of the
	// word was: the value is stored as given)
	v := e.fit(e.load(vv), e.ti[vv], ft, gl.fieldTypes[i])
	if v.ty != gl.fieldTypes[i] {
		e.refuse("record-field-store-%s", v.ty)
	}
	fp := e.reg()
	e.emit("%s = getelementptr "+pInbRaw+" %%%s, ptr %s, i32 0, i32 %d", fp, gl.typeName, base.reg, gl.slot(i))
	l.storeField(gl, fp, i, v.reg)
	e.store(in.T[0], base)
}

// recordField is a read of a runtime record's field through its raw
// address (R-16-INTR-17): raw memory, so a plain load with no promise
// (fieldLoad's noundef/nonnull rest on a Brava construction, and its
// LoadField is what alias tags apply to), the GEP on the runtime's raw
// fact R1; nothing is counted.
func (e *oirEmitter) recordField(in *oir.Instr, x *parse.MemberExpr, rec *check.TypeInfo) {
	l := e.l
	gl, ok := l.layoutForTypeInfo(rec)
	if !ok || l.layoutTI(rec) == "" {
		e.refuse("record-field-layout")
	}
	i, found := gl.fieldIndex(x.Member.Name)
	if !found || gl.inlineCap(i) != 0 || gl.fieldTypes[i] != e.ll[in.T[0]] {
		e.refuse("record-field-read")
	}
	obj := e.load(in.Args[0].V)
	fp := e.reg()
	e.emit("%s = getelementptr "+pInbRaw+" %%%s, ptr %s, i32 0, i32 %d", fp, gl.typeName, obj.reg, gl.slot(i))
	r := l.loadField(gl, fp, i, nil)
	e.store(in.T[0], value{reg: r, ty: gl.fieldTypes[i]})
}

// recordFieldAddress is a runtime record's field given where a call
// takes an address (R-16-INTR-17): the field's place, as a raw address.
func (e *oirEmitter) recordFieldAddress(in *oir.Instr) {
	l := e.l
	rec := rawRecord(e.ti[in.Args[0].V])
	gl, ok := l.layoutForTypeInfo(rec)
	if !ok || l.layoutTI(rec) == "" {
		e.refuse("record-address-layout")
	}
	i, found := gl.fieldIndex(strings.TrimPrefix(in.What, "field-address:"))
	if !found || gl.inlineCap(i) != 0 {
		e.refuse("record-address-index")
	}
	if gl.storeTy(i) != gl.fieldTypes[i] {
		// the call reads or writes the field at its full width
		e.refuse("record-address-narrow-field")
	}
	base := e.load(in.Args[0].V)
	fp := e.reg()
	e.emit("%s = getelementptr "+pInbRaw+" %%%s, ptr %s, i32 0, i32 %d", fp, gl.typeName, base.reg, gl.slot(i))
	e.store(in.T[0], value{reg: fp, ty: "ptr"})
}

// copyWithChanges is `G(from t, f = e, …)` of a group (§4.1.2): a new
// object whose named fields are the values given (moved in) and whose
// other fields are the template's, each taking its own reference; the
// template, consumed by the operation, is then dropped.
func (e *oirEmitter) copyWithChanges(b *oir.Block, ii int, in *oir.Instr) {
	call := in.Src.(*parse.CallExpr)
	l := e.l
	ti := e.ti[in.T[0]]
	gl, ok := l.layoutForTypeInfo(ti)
	if !ok || !gl.counted || len(in.Args) != len(call.Args) {
		e.refuse("update-group")
	}
	// a generic instance's fields are typed by its arguments (fieldTI);
	// a field of a type parameter is the layout's uniform pointer slot
	// (constructGroup's forms)
	fieldType := func(name string) *check.TypeInfo {
		if len(ti.Params) > 0 {
			return e.fieldTI(ti, name)
		}
		return groupFieldType(ti, name)
	}
	switch gl.typeName {
	case "SinkResult", "SinkOptions", "PanicInfo", "PanicRecordInfo", "PanicSuppressed":
		e.refuse("update-runtime-group")
	}
	for _, a := range in.Args {
		if a.M != oir.Consume {
			e.refuse("update-arg-mode")
		}
	}
	// a field rebuilt from itself whose append the in-place variant
	// finishes here (rebind.go, finding #2281)
	e.fieldAppendCommit(in)
	tv := in.Args[0].V
	if tt := e.ti[tv]; tt != ti && !(tt != nil && tt.Kind == check.TkRef && tt.Elem == ti && e.ll[tv] == "ptr") {
		// (a template read under its `?` narrowing, `Link(from old, ...)`
		// of an `@Link`: the group's pointer, present)
		e.refuse("update-template-type")
	}
	over := map[int]value{}
	overArg := map[int]int{}
	for i, a := range call.Args[1:] {
		if a.KeyExpr != nil || a.From || a.Mutable || a.Name.Name == "" {
			e.refuse("update-arg")
		}
		j, found := gl.fieldIndex(a.Name.Name)
		if !found {
			e.refuse("update-field")
		}
		if _, dup := over[j]; dup {
			e.refuse("update-field-twice")
		}
		ft := fieldType(a.Name.Name)
		if ft == nil {
			e.refuse("update-field-type")
		}
		v := in.Args[i+1].V
		if slot := gl.fieldTypes[j]; slot == "ptr" && len(ti.Params) > 0 && (slotWord(e.llOf(ft)) || isBoxedWide(e.llOf(ft))) {
			// a type parameter's pointer slot: a word carried in it, a
			// 128-bit value or inline option in a fresh box the object
			// owns (constructGroup's)
			x := e.bindStore(v, e.load(v), ft, e.llOf(ft))
			if !slotWord(x.ty) && !isBoxedWide(x.ty) {
				e.refuse("update-param-slot-%s", x.ty)
			}
			over[j] = value{reg: coerce(l.b, x, "ptr"), ty: "ptr"}
			continue
		}
		if gl.inlineCap(j) != 0 {
			overArg[j] = v // an inline field: written into its block below
			if e.fieldLit[v] != nil {
				over[j] = value{}
				continue
			}
		}
		over[j] = e.bindStore(v, e.load(v), ft, gl.fieldTypes[j])
	}
	tmpl := e.load(tv)
	// the capacity checks of the given values first, while all are still
	// owned (finding #1470)
	for j, v := range over {
		if c := gl.inlineCap(j); c != 0 && e.fieldLit[overArg[j]] == nil {
			l.inlineCheckFits(v, c)
		}
	}
	reused := ""
	boxedOver := false
	for j := range over {
		// a type parameter's pointer slot given a boxed value (a 128-bit
		// value, an inline option): the copy, whose box the old object's
		// release gives back
		if ft := fieldType(gl.fieldNames[j]); ft != nil && gl.fieldTypes[j] == "ptr" {
			if ll := e.llOf(ft); ll != "ptr" && !slotWord(ll) {
				boxedOver = true
			}
		}
	}
	if !boxedOver && e.reuseClosing(in, call, gl, ti, tv) {
		// a template constructor's in-place variant: the template updated
		// in place when the caller's binding and this copy are its only
		// holders (rebind.go, finding #2256)
		reused = e.reuseInPlace(in, gl, tmpl, over, fieldType, reuseCountParam)
	} else if !boxedOver {
		// a group's template held by nothing else, or an element of a
		// container rebuilt into the same slot: updated in place
		// (rebind.go, R-00-MUTABLE-18)
		reused = e.groupRebindReuse(b, ii, in, gl, ti, tv, tmpl, over, fieldType)
	}
	var obj string
	if fg := e.fgroup[in.T[0]]; fg != nil {
		obj = fg.value // a frame group (oir_frame_group.go)
	} else {
		obj = l.allocObject(gl)
	}
	if gl.inlineCaps != nil {
		l.inlineFieldInit(gl, obj)
	}
	// the literals written straight into their blocks come before any
	// value is given to the object: building one may raise, and a landing
	// drops the values the update still owns (finding #1470)
	for i := range gl.fieldNames {
		if c := gl.inlineCap(i); c != 0 {
			if _, ok := over[i]; ok {
				if lit := e.fieldLit[overArg[i]]; lit != nil {
					fr := &oirFrame{ti: groupFieldType(ti, gl.fieldNames[i]), c: c, block: l.inlineBlock(gl, obj, i)}
					if fr.ti == nil || !e.frameLiteral(lit, fr) {
						e.refuse("update-inline-literal")
					}
				}
			}
		}
	}
	for i := range gl.fieldNames {
		if c := gl.inlineCap(i); c != 0 {
			// an inline field (finding #839 / #847 / #861): the value
			// given, or the template's, copied into the new block (the
			// old path's template copy, inlineFieldStoreValue)
			if v, ok := over[i]; ok {
				if e.fieldLit[overArg[i]] != nil {
					continue
				}
				l.inlineFieldStoreValueAs(gl, obj, i, v, false) // checked above
				e.drop(v, e.ti[overArg[i]])
				continue
			}
			tp := l.fieldGEP(gl, tmpl.reg, i)
			r := e.reg()
			e.l.b.EmitLoad(ir.Load{Dst: r, Ty: "ptr", Addr: tp})
			// the template's value is of the field's own bounded type: its
			// count the type bounds, no check (inlineCopyFromAs)
			l.inlineFieldStoreValueAs(gl, obj, i, value{reg: r, ty: "ptr"}, false)
			continue
		}
		fp := l.fieldGEP(gl, obj, i)
		if v, ok := over[i]; ok {
			if v.ty != gl.fieldTypes[i] {
				e.refuse("update-store-%s", v.ty)
			}
			l.storeField(gl, fp, i, v.reg)
			continue
		}
		tp := l.fieldGEP(gl, tmpl.reg, i)
		r := l.loadField(gl, tp, i, nil)
		fv := value{reg: r, ty: gl.fieldTypes[i]}
		ft := fieldType(gl.fieldNames[i])
		if ft == nil {
			e.refuse("update-kept-field-type")
		}
		if fv.ty == "ptr" && len(ti.Params) > 0 && isBoxedWide(e.llOf(ft)) {
			// a 128-bit value or an inline option kept from the template
			// in a type parameter's pointer slot: the template's box stays
			// the template's; the new object gets a fresh box of its own
			// holding the same value (constructGroup's coerce), which its
			// descriptor drops
			raw := e.reg()
			e.emit("%s = ptrtoint ptr %s to i64", raw, fv.reg)
			nb := coerce(l.b, slotDecode(l.b, raw, e.llOf(ft)), "ptr")
			e.emit("store ptr %s, ptr %s", nb, fp)
			continue
		}
		if fv.ty == "ptr" && len(ti.Params) > 0 && slotWord(e.llOf(ft)) {
			// a word in a type parameter's pointer slot: its bits, no count
			l.storeField(gl, fp, i, fv.reg)
			continue
		}
		e.dup(fv, ft)
		l.storeField(gl, fp, i, fv.reg)
	}
	if fg := e.fgroup[tv]; fg == nil {
		e.drop(tmpl, ti)
	} else if fg.inl != nil {
		// a by-value template: its block is never freed, its reference (the
		// kept field took a retain of its own, a given one is replaced) is
		// given back, the operation having consumed it
		e.l.dropRefClear(fg.inl, fg.value)
	}
	e.store(in.T[0], value{reg: obj, ty: "ptr"})
	if reused != "" {
		e.emit("br label %%%s", reused)
		l.b.StartBlock(reused)
	}
}

// mathIntegerOp: a call of Math.quotient ("sdiv") or Math.remainder
// ("srem") through the package Math.
func mathIntegerOp(call *parse.CallExpr, l *lowerer) (string, bool) {
	mem, ok := call.Func.(*parse.MemberExpr)
	if !ok || len(call.Args) != 2 {
		return "", false
	}
	obj, ok := mem.Object.(*parse.IdentExpr)
	if !ok || obj.Name.Name != "Math" {
		return "", false
	}
	if ps := l.cr.Refs[obj]; ps == nil || ps.Kind != check.SymPackage {
		return "", false
	}
	switch mem.Member.Name {
	case "quotient":
		return "sdiv", true
	case "remainder":
		return "srem", true
	}
	return "", false
}

// reassigned reports a name the body assigns (a parameter rebound becomes
// a local of its own, oir.assignedNames).
func (e *oirEmitter) reassigned(name string) bool {
	found := false
	oir.Walk(e.fd, func(n parse.Node) bool {
		switch st := n.(type) {
		case *parse.NameBindStmt:
			if id, ok := st.LHS.(*parse.IdentExpr); ok && id.Name.Name == name {
				found = true
			}
		case *parse.CompoundAssignStmt:
			if id, ok := st.LHS.(*parse.IdentExpr); ok && id.Name.Name == name {
				found = true
			}
		case *parse.DestructureStmt:
			for _, id := range st.Names {
				if id.Name == name {
					found = true
				}
			}
		}
		return !found
	})
	return found
}

// deltaBinary is an operator on delta values (i128 scaled, §2.3), as
// lowerBinary's i128 arm computes it: comparisons and +/- on the scaled
// values, * and / rescaled (emitDeltaMulDiv; by an integer operand, not
// rescaled), / checked for a zero divisor. An integer operand (a count)
// is widened.
func (e *oirEmitter) deltaBinary(x *parse.BinaryExpr, a, b value, lt, rt *check.TypeInfo, cmp bool) value {
	l := e.l
	isDelta := func(t *check.TypeInfo) bool { return t != nil && t.Kind == check.TkDecimal }
	if !isDelta(lt) && !isDelta(rt) {
		e.refuse("binary-wide")
	}
	widen := func(v value, t *check.TypeInfo, right bool) value {
		if v.ty == "i128" {
			return v
		}
		if v.ty == "double" {
			// a real literal operand the deltaLiterals walk did not reach
			// (an inlined constant's initialiser, `MX_SUM == 0.30`): the
			// literal at the other side's scale, exact (lowerBinary's
			// deltaContextFor)
			lit, other := x.Left, rt
			if right {
				lit, other = x.Right, lt
			}
			if isDelta(other) {
				if dv, ok := l.tryDeltaLiteralConvert(lit, other); ok && dv.ty == "i128" {
					return dv
				}
			}
		}
		if v.ty != "i64" || isDelta(t) {
			e.refuse("delta-operand-%s", v.ty)
		}
		r := e.reg()
		e.emit("%s = sext i64 %s to i128", r, v.reg)
		return value{reg: r, ty: "i128"}
	}
	a, b = widen(a, lt, false), widen(b, rt, true)
	if lt != nil && lt.Kind == check.TkReal && isDelta(rt) && a.ty == "i128" {
		lt = rt // a real literal brought to the other side's scale (widen)
	}
	if rt != nil && rt.Kind == check.TkReal && isDelta(lt) && b.ty == "i128" {
		rt = lt
	}
	if cmp {
		if !isDelta(lt) || !isDelta(rt) {
			e.refuse("delta-compare-mixed")
		}
		r := e.reg()
		e.emit("%s = %s i128 %s, %s", r, compareOp(x.Op, "i128"), a.reg, b.reg)
		return value{reg: r, ty: "i1"}
	}
	switch x.Op {
	case scan.PLUS, scan.MINUS:
		if !isDelta(lt) || !isDelta(rt) {
			e.refuse("delta-add-mixed")
		}
		r := e.reg()
		op := "add"
		if x.Op == scan.MINUS {
			op = "sub"
		}
		e.emit("%s = %s i128 %s, %s", r, op, a.reg, b.reg)
		return value{reg: r, ty: "i128"}
	case scan.STAR, scan.SLASH:
		if x.Op == scan.SLASH {
			l.emitDivZeroCheck(b.reg, "i128")
		}
		dt := l.deltaContextFor(x.Left, x.Right)
		if dt == nil {
			e.refuse("delta-context")
		}
		k := dt.DecScale
		if l.unscaledIntOperand(x.Left) || l.unscaledIntOperand(x.Right) {
			k = 0
		}
		return l.emitDeltaMulDiv(x.Op, a.reg, b.reg, k)
	case scan.STARSTAR:
		// a delta base's power by a non-negative integer literal
		// (R-00-REALPOW-1, lowerBinary's arm): a literal base's static
		// power, else n = 0 or 1 (lowerDeltaPow; n >= 2 is round's fused
		// form, the checker rejects it elsewhere)
		if !isDelta(lt) {
			e.refuse("delta-pow-base")
		}
		n, ok := deltaPowExponent(x.Right)
		if !ok {
			e.refuse("delta-pow-exponent")
		}
		if n >= 2 {
			if v, exact := check.DeltaLiteralPow(x.Left, l.cr.TypeOf[x.Left], n); exact {
				c := e.reg()
				e.emit("%s = add i128 0, %s", c, v.String())
				return value{reg: c, ty: "i128"}
			}
			e.refuse("delta-pow-unfused") // (only round's fused form computes it)
		}
		left := x.Left
		if u, ok := left.(*parse.UnaryExpr); ok && u.Op == scan.MINUS {
			left = u.X
		}
		switch left.(type) {
		case *parse.IntLiteral, *parse.RealLiteral:
			e.refuse("delta-pow-literal-base") // (its value is not scaled outside a delta context)
		}
		return l.lowerDeltaPow(a.reg, l.cr.TypeOf[x.Left], x.Right)
	}
	e.refuse("delta-op-%v", x.Op)
	return value{}
}

// droppedAfter finds the drop of v among the drops (and the rebinding
// move) that directly follow instruction ii of b: v dies with the call.
func (e *oirEmitter) droppedAfter(b *oir.Block, ii, v int) *oir.Instr {
	for _, in := range b.Instrs[ii+1:] {
		switch {
		case in.Op == oir.IDrop && len(in.Args) == 1:
			if in.Args[0].V == v {
				return in
			}
		case in.Op == oir.IMove && len(in.Args) == 1 && in.Args[0].V != v && in.T[0] != v:
		default:
			return nil
		}
	}
	return nil
}

// mathIntegerCallee: Math.quotient / Math.remainder (mathIntegerOp).
func mathIntegerCallee(call *parse.CallExpr, l *lowerer) bool {
	_, ok := mathIntegerOp(call, l)
	return ok
}

// discreteBuiltin: the call names Discrete's body-less operation (the
// compiler computes it), not a function of the program's of that name.
func (e *oirEmitter) discreteBuiltin(call *parse.CallExpr) bool {
	sym := e.l.calleeSymOf(call)
	if sym == nil {
		return true
	}
	fd, ok := sym.Decl.(*parse.FunctionDecl)
	return !ok || fd.Body == nil && !fd.Interface
}

// ---- the Query DSL's list steps (§9.6) -------------------------------------

// queryStep names the Query DSL step `xs.where(it > 3)`, `xs.any(...)`,
// `xs.all(...)`, `xs.to_list()`, `xs.to_sequence()` on a List value with
// the implicit element `it` (lowerQueryDSLCall's dispatch; a `.from(x)`
// chain, a Map or a Set source is not carried), or "".
func (e *oirEmitter) queryStep(call *parse.CallExpr) string {
	m, ok := call.Func.(*parse.MemberExpr)
	if !ok || !coreOrNone(e.l.cr.MethodOverload[call]) || !coreOrNone(e.l.cr.Overload[call]) {
		// (a Query function the checker resolved the method form to is
		// the DSL step it names: lowerQueryDSLCall lowers it whatever the
		// overload, as here; a user method is not a query step)
		return ""
	}
	switch m.Member.Name {
	case "where", "any", "all", "select":
		if len(call.Args) != 1 || call.Args[0].Name.Name != "" {
			return ""
		}
	case "to_list", "to_sequence", "reverse":
		if len(call.Args) != 0 {
			return ""
		}
	case "group_by":
		// `xs.group_by(k)` (R-17-QUERY-29): one element-bound key
		if len(call.Args) != 1 || call.Args[0].Name.Name != "" {
			return ""
		}
	case "to_collection":
		// `xs.to_collection(k, v)` (R-17-QUERY-31): element-bound key and
		// value
		if len(call.Args) != 2 || call.Args[0].Name.Name != "" || call.Args[1].Name.Name != "" {
			return ""
		}
	case "flat_map", "take_while", "skip_while", "distinct_by":
		// `xs.flat_map(List(it, it))` (lowerFlatMap), `xs.take_while(p)`
		// / `xs.skip_while(p)` (R-17-QUERY-8), `xs.distinct_by(k)`
		// (R-17-QUERY-10): one element-bound argument
		if len(call.Args) != 1 || call.Args[0].Name.Name != "" {
			return ""
		}
	case "order_by", "order_by_descending":
		// `xs.order_by(key)` (lowerOrderBy): a stable keyed sort of a
		// fresh copy, the key an element-bound expression
		if len(call.Args) != 1 || call.Args[0].Name.Name != "" {
			return ""
		}
	case "then_by", "then_by_descending":
		// `….order_by(a).then_by(b)` (lowerThenBy, #247): a further sort
		// level of the chain that ends in an order_by
		if len(call.Args) != 1 || call.Args[0].Name.Name != "" || thenByLevels(call) == nil {
			return ""
		}
	case "take":
		// `xs.take(n)` (lowerTake): n is an ordinary operand
		if len(call.Args) != 1 || call.Args[0].Name.Name != "" {
			return ""
		}
	case "min_by", "max_by":
		// `xs.min_by(it.f)` / `xs.max_by(it.f)` (lowerMinMaxBy): the
		// element with the least / greatest key, an element-bound
		// expression
		if len(call.Args) != 1 || call.Args[0].Name.Name != "" {
			return ""
		}
	case "sum", "average":
		// `xs.sum(it.f)` / `xs.average(it.f)` (lowerSumAverage): the
		// projection an element-bound expression, typed by the checker
		if len(call.Args) != 1 || call.Args[0].Name.Name != "" || e.l.cr.ExprTypes[call] == nil {
			return ""
		}
	case "min", "max":
		// `xs.min()` / `xs.max()` of a scalar element (lowerMinMax)
		if len(call.Args) != 0 || e.l.cr.ExprTypes[call] == nil {
			return ""
		}
	case "from":
		// the element binder `.from(x)` (§9.6.3): the source itself
		if (len(call.Args) != 1 && len(call.Args) != 2) || call.Args[0].Name.Name != "" {
			return ""
		}
		for _, a := range call.Args {
			if _, ok := a.Value.(*parse.IdentExpr); !ok {
				return ""
			}
		}
	default:
		return ""
	}
	if c, ok := m.Object.(*parse.CallExpr); ok {
		if cm, ok := c.Func.(*parse.MemberExpr); ok && cm.Member.Name == "from" && e.queryStep(c) == "" {
			return "" // a binder this emitter does not carry
		}
	}
	if id, ok := m.Object.(*parse.IdentExpr); ok {
		if sym := e.l.cr.Refs[id]; sym != nil && (sym.Kind == check.SymPackage || sym.Kind == check.SymType) {
			return ""
		}
	}
	return m.Member.Name
}

// freeReverse reports the free call `reverse(xs)` of a List (the
// universe's builtin, lowered by seq_reverse, or Query's generator of the
// same elements): the method form `xs.reverse()`'s new List.
func (e *oirEmitter) freeReverse(call *parse.CallExpr, in *oir.Instr) bool {
	id, ok := call.Func.(*parse.IdentExpr)
	if !ok || id.Name.Name != "reverse" || len(call.Args) != 1 || call.Args[0].Name.Name != "" || len(in.Pos) != 1 || in.Pos[0] < 0 {
		return false
	}
	if sym := e.l.calleeSymOf(call); sym != nil && sym.Decl != nil {
		if fd, ok := sym.Decl.(*parse.FunctionDecl); !ok || !isCoreFunc(sym) || fd.Body == nil && !functionYieldsSym(sym) {
			return false // a user's function of that name
		}
	}
	lt := e.ti[in.Pos[0]]
	return lt != nil && lt.Kind == check.TkSequence && !check.IsBounded(lt) && e.llOf(lt) == "ptr"
}

// queryResultTI is a query step's result type: the source List's for
// `where` and the passthroughs, Boolean for `any` / `all`.
func (e *oirEmitter) queryResultTI(in *oir.Instr, op string) *check.TypeInfo {
	if op == "any" || op == "all" {
		return boolTI
	}
	if op == "min_by" || op == "max_by" {
		// the source's element
		if len(in.Args) > 0 {
			if lt := e.ti[in.Args[0].V]; lt != nil && lt.Kind == check.TkSequence {
				et := setElemType(lt)
				if plainIntegral(et) {
					et = integralTI
				}
				return et
			}
		}
		return nil
	}
	if op == "min" || op == "max" || op == "sum" || op == "average" {
		if call, ok := in.Src.(*parse.CallExpr); ok {
			t := e.l.cr.ExprTypes[call]
			if plainIntegral(t) {
				t = integralTI
			}
			return t
		}
	}
	if op == "group_by" || op == "to_collection" {
		// a Map from the key's type to the List of the elements (group_by)
		// or to the value's type (to_collection), the types the key and
		// value name (queryArgTI)
		if call, ok := in.Src.(*parse.CallExpr); ok && len(in.Args) > 0 {
			if t := e.l.cr.ExprTypes[call]; t != nil && t.Kind == check.TkCollection && concreteTI(mapKey(t)) && concreteTI(mapVal(t)) {
				return t
			}
			if lt := e.ti[in.Args[0].V]; lt != nil && lt.Kind == check.TkSequence {
				et := setElemType(lt)
				kt := e.queryArgTI(call, call.Args[0].Value, et)
				var vt *check.TypeInfo
				if op == "group_by" {
					vt = &check.TypeInfo{Kind: check.TkSequence, Elem: et, Params: []*check.TypeInfo{et}}
				} else if len(call.Args) == 2 {
					vt = e.queryArgTI(call, call.Args[1].Value, et)
				}
				if concreteTI(kt) && concreteTI(vt) {
					return &check.TypeInfo{Kind: check.TkCollection, Key: kt, Value: vt, Params: []*check.TypeInfo{kt, vt}}
				}
			}
		}
		e.refuse("%s-type", op)
	}
	if op == "flat_map" {
		// the List of the projected Lists' elements
		if call, ok := in.Src.(*parse.CallExpr); ok && len(call.Args) == 1 {
			if t := e.l.cr.ExprTypes[call]; t != nil && t.Kind == check.TkSequence && concreteTI(setElemType(t)) {
				return t
			}
			if pt := e.exprTI(call.Args[0].Value); pt != nil && pt.Kind == check.TkSequence && concreteTI(setElemType(pt)) {
				el := setElemType(pt)
				return &check.TypeInfo{Kind: check.TkSequence, Elem: el, Params: []*check.TypeInfo{el}}
			}
			// a List literal the checker left untyped whose first element
			// is the step's element (clauseList): the source's List
			if lc, ok := call.Args[0].Value.(*parse.CallExpr); ok && len(lc.Args) > 0 && len(in.Args) > 0 {
				if id, ok := lc.Func.(*parse.IdentExpr); ok && id.Name.Name == "List" {
					if fid, ok := lc.Args[0].Value.(*parse.IdentExpr); ok && (fid.Name.Name == queryElemName(call) || fid.Name.Name == "it") {
						if lt := e.ti[in.Args[0].V]; lt != nil && lt.Kind == check.TkSequence && concreteTI(setElemType(lt)) {
							return lt
						}
					}
				}
			}
		}
		e.refuse("flat-map-type")
	}
	if op == "select" {
		// the List of the projection's type (the checker's ExprTypes)
		if call, ok := in.Src.(*parse.CallExpr); ok {
			if t := e.l.cr.ExprTypes[call]; t != nil && t.Kind == check.TkSequence {
				if plainIntegral(setElemType(t)) && e.l.cr.SelectNarrow[call] == nil && len(in.Args) > 0 {
					// an Integral courier projection of a 128-bit element
					// (`ws.select(it + 1)`): evaluated at 128 bits, its List
					// holds the exact values boxed (lowerSelect's
					// boxedSelects), the signed 128-bit word's
					if lt := e.ti[in.Args[0].V]; lt != nil && lt.Kind == check.TkSequence {
						if se := setElemType(lt); check.IsWide(se) && !check.IsWideUnsigned(se) {
							return &check.TypeInfo{Kind: check.TkSequence, Elem: wideTI, Params: []*check.TypeInfo{wideTI}}
						}
					}
				}
				return t
			}
			// (untyped there, a projection bound to an `Iterable(T)` slot:
			// the List of the projection's own type, a bare field of the
			// source's element or the element itself)
			if len(in.Args) > 0 && len(call.Args) == 1 {
				if lt := e.ti[in.Args[0].V]; lt != nil && lt.Kind == check.TkSequence {
					et := setElemType(lt)
					if id, ok := call.Args[0].Value.(*parse.IdentExpr); ok && et != nil {
						if id.Name.Name == "it" || id.Name.Name == queryElemName(call) {
							return lt
						}
						for _, f := range et.Fields {
							if f.Name == id.Name.Name && f.Type != nil && !hasTypeParam(f.Type) {
								return &check.TypeInfo{Kind: check.TkSequence, Elem: f.Type, Params: []*check.TypeInfo{f.Type}}
							}
						}
					}
				}
			}
		}
		if call, ok := in.Src.(*parse.CallExpr); ok && len(in.Args) > 0 && len(call.Args) == 1 {
			if mt := e.ti[in.Args[0].V]; mt != nil && mt.Kind == check.TkCollection {
				// a Map source's projection the checker left untyped: the
				// List of its key or value type when it names one
				k, v := mapKey(mt), mapVal(mt)
				kn, vn := queryMapBinders(call)
				q := &oirQElem{kv: true, kname: kn, vname: vn, kt: k, vt: v}
				var pt *check.TypeInfo
				switch x := call.Args[0].Value.(type) {
				case *parse.IdentExpr:
					_, pt, _ = q.kvRead(x.Name.Name, e.l.cr.Refs[x] == nil)
				case *parse.MemberExpr:
					if id, ok := x.Object.(*parse.IdentExpr); ok && id.Name.Name == "it" {
						if x.Member.Name == "key" {
							pt = k
						} else if x.Member.Name == "value" {
							pt = v
						}
					}
				}
				if pt != nil && !hasTypeParam(pt) {
					return &check.TypeInfo{Kind: check.TkSequence, Elem: pt, Params: []*check.TypeInfo{pt}}
				}
			}
		}
		e.refuse("select-type")
	}
	if len(in.Args) == 0 {
		return nil
	}
	return e.ti[in.Args[0].V]
}

type oirQElem struct {
	name string
	v    value
	ti   *check.TypeInfo
	// an entry of a Map source (§9.6.3 rule 4, finding #302): its key
	// and value, named by the chain's `.from(k, v)` binders, by `key` /
	// `value` bare, or as `it.key` / `it.value`
	kv           bool
	kname, vname string
	k, val       value
	kt, vt       *check.TypeInfo
}

// kvRead is the key or the value of the Map entry a query step's
// element-bound argument names (name of an identifier, or member of
// `it.member`), if it names one.
func (q *oirQElem) kvRead(name string, bare bool) (value, *check.TypeInfo, bool) {
	if q == nil || !q.kv {
		return value{}, nil, false
	}
	switch {
	case name != "" && name == q.kname, bare && q.kname == "" && name == "key":
		return q.k, q.kt, true
	case name != "" && name == q.vname, bare && q.vname == "" && name == "value":
		return q.val, q.vt, true
	}
	return value{}, nil, false
}

// queryOp is the query step op over the List in.Args[0] (borrowed), its
// element-bound argument evaluated per element by the clause evaluator
// with `it` bound to the element and the locals it reads (the builder's
// clauseReads) as the instruction's other operands (lowerWhere,
// lowerAnyAll; the result is owned, D-RC-12).
func (e *oirEmitter) queryOp(in *oir.Instr, call *parse.CallExpr, op string) {
	l := e.l
	if len(in.Args) == 0 || len(in.T) != 1 {
		e.refuse("query-form")
	}
	src := in.Args[0].V
	lt := e.ti[src]
	if lt != nil && lt.Kind == check.TkCollection && !check.IsBounded(lt) && e.llOf(lt) == "ptr" &&
		(op == "where" || op == "select" || op == "from" || op == "any" || op == "all") {
		e.queryMapOp(in, call, op)
		return
	}
	if lt == nil || (lt.Kind != check.TkSequence && lt.Kind != check.TkSet) || e.llOf(lt) != "ptr" {
		// (a Set's seq holds its elements in ascending order, one slot
		// each, as a List's: the step reads it so, as the old path's
		// lowerQueryDSLCall does)
		e.refuse("query-source-%s", typeName(lt))
	}
	et := setElemType(lt)
	if fr := e.frame[src]; fr != nil && (op == "to_list" || op == "to_sequence") {
		// a frame local's List: a heap copy of its own, owned (the
		// counterpart conversion's form, collCall)
		e.store(in.T[0], fr.clone(l))
		return
	}
	seq := e.load(src)
	if op == "reverse" {
		// `xs.reverse()`: a new List of the elements in reverse order,
		// each slot its own reference (seq_reverse), owned
		l.ensureExtern("@brava_rt_seq_reverse")
		r := e.reg()
		l.emitRTCallAssign(r, "ptr @brava_rt_seq_reverse(ptr %s)", seq.reg)
		e.store(in.T[0], value{reg: r, ty: "ptr"})
		return
	}
	if op == "take" {
		// `xs.take(n)`: a new List of the first n elements, each slot its
		// own reference (seq_take, the typed kernel where there is one),
		// owned
		if len(in.Pos) != 1 || in.Pos[0] < 0 {
			e.refuse("take-form")
		}
		n, nt := e.plain(in.Pos[0])
		if nt == nil || n.ty == "ptr" || strings.HasPrefix(n.ty, "{") {
			e.refuse("take-count-%s", n.ty)
		}
		ni := l.widenToI64(n)
		if tr, ok := l.emitTypedSeqPtr("seq_take", listElem(lt), "ptr "+seq.reg, "i64 "+ni); ok {
			e.store(in.T[0], value{reg: tr, ty: "ptr"})
			return
		}
		r := e.reg()
		l.emitRTCallAssign(r, "ptr @brava_rt_seq_take(ptr %s, i64 %s)", seq.reg, ni)
		e.store(in.T[0], value{reg: r, ty: "ptr"})
		return
	}
	if op == "order_by" || op == "order_by_descending" {
		// a fresh copy of the List, each slot its own reference
		// (copySeqToFresh), sorted by the key the clause evaluator
		// computes for each element (sortLevelBy, lowerOrderBy's core);
		// the result is owned
		if isOptElem(et) {
			// (a 128-bit element's slot is its box: copied with its own
			// reference, read unboxed for the key, copySeqToFresh /
			// sortLevelBy; an optional element is not carried)
			e.refuse("order-by-of-%s", typeName(et))
		}
		res := l.copySeqToFresh(seq.reg, et)
		key := call.Args[0].Value
		name := queryElemName(call)
		args := in.Args[1:]
		l.sortLevelBy(res, key, name, et, op == "order_by_descending", func(ev value) value {
			e.qElem, e.qArgs = &oirQElem{name: name, v: ev, ti: et}, args
			kv, kt := e.clause(key)
			e.qElem, e.qArgs = nil, nil
			if kv.ty == "ptr" && (kt == nil || (kt.Kind != check.TkGroup && kt.Kind != check.TkClass && kt.Kind != check.TkSequence)) {
				e.refuse("order-by-key-%s", typeName(kt))
			}
			// (an object or List key is a read the clause borrows from the
			// element the fresh copy holds: the keys buffer only orders
			// it, by the comparator sortLevelBy takes from the key's type)
			return kv
		})
		e.store(in.T[0], value{reg: res, ty: "ptr"})
		return
	}
	if op == "then_by" || op == "then_by_descending" {
		// the source is the chain's previous step, already ordered by the
		// levels before this one: a fresh copy is sorted by this level's
		// key, then again, stably, by each earlier level's key from the
		// least significant to the order_by's (lowerThenBy's LSD order),
		// so the result is ordered by (order_by, then_by, …) with the
		// source order the final tiebreak. Only this step's key reads
		// the step's captured operands; an earlier key reading anything
		// but the element is refused by the clause evaluator.
		if isOptElem(et) {
			// (a 128-bit element's slot is its box: copied with its own
			// reference, read unboxed for the key, copySeqToFresh /
			// sortLevelBy; an optional element is not carried)
			e.refuse("order-by-of-%s", typeName(et))
		}
		res := l.copySeqToFresh(seq.reg, et)
		name := queryElemName(call)
		for i, lv := range thenByLevels(call) {
			args := in.Args[1:]
			if i > 0 {
				args = nil
			}
			key := lv.key
			l.sortLevelBy(res, key, name, et, lv.desc, func(ev value) value {
				e.qElem, e.qArgs = &oirQElem{name: name, v: ev, ti: et}, args
				kv, kt := e.clause(key)
				e.qElem, e.qArgs = nil, nil
				if kv.ty == "ptr" && (kt == nil || (kt.Kind != check.TkGroup && kt.Kind != check.TkClass && kt.Kind != check.TkSequence)) {
					e.refuse("order-by-key-%s", typeName(kt))
				}
				return kv
			})
		}
		e.store(in.T[0], value{reg: res, ty: "ptr"})
		return
	}
	if op == "min" || op == "max" {
		// the least / greatest element by its own order (lowerMinMax's
		// value core, its empty-source check included): a scalar, read
		// from its slot
		ell := e.llOf(et)
		byLt := false
		if et != nil && (et.Kind == check.TkGroup || et.Kind == check.TkClass) && ell == "ptr" && byContent(et) {
			_, byLt = l.groupLtMangled(et)
		}
		str := seqByContent(et) // a List element (a String) by content
		if !str && !byLt && needsDeepLt(et) {
			_, byLt = l.slotLtFn(et) // a List of Lists of Lists, of groups (#1620)
		}
		if (e.countedTI(et) && !byLt && !str) || (ell == "ptr" && !str && !byLt) || ell == "" {
			e.refuse("%s-of-%s", op, typeName(et))
		}
		// (a String element, compared by content, seqOrderComparator; a
		// group or class element by its derived `<` (emitElemLess); either
		// read from its slot and given its own reference: the result is
		// owned, D-RC-12)
		r := l.minMaxV(seq.reg, et, op == "max")
		if r.ty == "i64" && ell != "i64" {
			r = slotDecode(l.b, r.reg, ell)
		}
		if byLt || str {
			e.dup(r, et)
		}
		e.store(in.T[0], e.fit(r, et, e.ti[in.T[0]], e.ll[in.T[0]]))
		return
	}
	if op == "min_by" || op == "max_by" {
		// the element of the least / greatest key, the first such, an
		// empty source panicking (minMaxByV, lowerMinMaxBy's core), the
		// key computed by the clause evaluator; the element is owned
		// (its own reference, D-RC-12)
		if isOptElem(et) {
			e.refuse("%s-of-optional", op)
		}
		key := call.Args[0].Value
		name := queryElemName(call)
		args := in.Args[1:]
		r := l.minMaxByV(seq.reg, et, op == "max_by", key, func(raw string) value {
			ev := slotDecode(l.b, raw, e.llOf(et))
			e.qElem, e.qArgs = &oirQElem{name: name, v: ev, ti: et}, args
			kv, kt := e.clause(key)
			e.qElem, e.qArgs = nil, nil
			if kt == nil || kv.ty == "ptr" || strings.HasPrefix(kv.ty, "{") || kv.ty == "double" {
				e.refuse("%s-key-%s", op, kv.ty)
			}
			return kv
		})
		if r.ty == "i64" && e.llOf(et) != "i64" {
			r = slotDecode(l.b, r.reg, e.llOf(et))
		}
		e.dup(r, et)
		e.store(in.T[0], e.fit(r, et, e.ti[in.T[0]], e.ll[in.T[0]]))
		return
	}
	if op == "sum" || op == "average" {
		// the total at 128 bits (a real projection in its own floating
		// type) or the mean rounded half to even, an empty mean panicking
		// (lowerSumAverage's value core, sumAverageV), the projection
		// computed by the clause evaluator for each element
		key := call.Args[0].Value
		name := queryElemName(call)
		args := in.Args[1:]
		r := l.sumAverageV(seq.reg, op == "average", key, func(raw string) value {
			ev := slotDecode(l.b, raw, e.llOf(et))
			e.qElem, e.qArgs = &oirQElem{name: name, v: ev, ti: et}, args
			pv, pt := e.clause(key)
			e.qElem, e.qArgs = nil, nil
			if pt == nil || pv.ty == "ptr" || strings.HasPrefix(pv.ty, "{") {
				e.refuse("%s-projection-%s", op, pv.ty)
			}
			return pv
		})
		if r.ty == "float" {
			e.refuse("%s-binary32", op)
		}
		e.store(in.T[0], e.fit(r, e.l.cr.ExprTypes[call], e.ti[in.T[0]], e.ll[in.T[0]]))
		return
	}
	if op == "group_by" || op == "to_collection" {
		e.queryToMap(in, call, op, seq, lt, et)
		return
	}
	if op == "flat_map" || op == "take_while" || op == "skip_while" || op == "distinct_by" {
		e.queryStepList(in, call, op, seq, lt, et)
		return
	}
	if op == "to_list" || op == "to_sequence" || op == "from" {
		// identity on the eager List (lowerQueryDSLCall): the result is
		// owned, so it takes its own reference
		e.dup(seq, lt)
		e.store(in.T[0], seq)
		return
	}
	res := ""
	boxedResOK := false
	switch op {
	case "where":
		res = e.reg()
		l.emitQuerySeqNew(res, call, check.TkSequence, et)
	case "select":
		res = e.reg()
		if rt := e.ti[in.T[0]]; rt != nil && rt.Kind == check.TkSequence && isBoxedElem(setElemType(rt)) && e.llOf(setElemType(rt)) == "i128" {
			// a List of 128-bit elements: described as the result's
			// type (its slots' boxes are its own)
			l.emitSeqNewDesc(res, l.collDescriptorOf(check.TkSequence, setElemType(rt)))
			boxedResOK = true
		} else if rt := e.ti[in.T[0]]; rt != nil && rt.Kind == check.TkSequence && e.countedTI(setElemType(rt)) && concreteTI(setElemType(rt)) {
			// a List of counted elements: described as the result's type,
			// so its drop gives back the references its slots took
			l.emitSeqNewDesc(res, l.collDescriptorOf(check.TkSequence, setElemType(rt)))
		} else {
			l.emitProjectionSeqNew(res, call)
		}
	}
	n := l.seqCount(seq.reg)
	pre := l.b.Block.Label
	head, body, cont, done := l.b.FreshLabel("o.qhead"), l.b.FreshLabel("o.qbody"), l.b.FreshLabel("o.qcont"), l.b.FreshLabel("o.qdone")
	hit, join := l.b.FreshLabel("o.qhit"), l.b.FreshLabel("o.qjoin")
	e.emit("br label %%%s", head)
	l.b.StartBlock(head)
	i, nx := e.reg(), e.reg()
	e.emit("%s = phi i64 [ 0, %%%s ], [ %s, %%%s ]", i, pre, nx, cont)
	c := e.reg()
	e.emit("%s = icmp slt i64 %s, %s", c, i, n)
	e.emit("br i1 %s, label %%%s, label %%%s", c, body, done)
	l.b.StartBlock(body)
	raw := l.seqAt(seq.reg, i)
	ev := slotDecode(l.b, raw, e.llOf(et))
	e.qElem, e.qArgs = &oirQElem{name: queryElemName(call), v: ev, ti: et}, in.Args[1:]
	var temps []clauseTemp
	if op != "select" {
		// (a predicate's own objects, `it > Pair(first = 1, second = 2)`:
		// made per element and dropped once its truth is read)
		e.clauseTemps = &temps
	}
	pv, pt := e.clause(call.Args[0].Value)
	e.clauseTemps = nil
	if len(temps) > 0 {
		pv = value{reg: asI1(l.b, pv), ty: "i1"}
		e.dropClauseTemps(temps)
	}
	e.qElem, e.qArgs = nil, nil
	if op == "select" {
		if want := l.cr.SelectNarrow[call]; want != nil {
			// the Integral courier projection takes the element type of
			// the collection its stream binds to: range-checked there
			// (RangeOverflow, R-02-SUBTYPE_ASSIGN-4, FX12 #1217) and
			// brought to that type's storage, as lowerSelect; the List
			// being built is dropped on the check's raise (p6Own)
			pv = l.toBindStorage(pv, call.Args[0].Value, want)
			lt := e.ti[in.T[0]]
			e.p6Own(func() { e.drop(value{reg: res, ty: "ptr"}, lt) })
			l.emitNarrowCheckFrom(want, pv, call.Args[0].Value)
			e.p6OwnEnd()
			pt = want
		}
		// a scalar projection, widened into its slot (lowerSelect's
		// projSlot); a counted or real projection is not carried
		// (a String, not counted before P8, is its pointer in the slot,
		// as lowerSelect's)
		str := pv.ty == "ptr" && seqByContent(pt) // a String
		if boxedResOK && pv.ty != "i128" && isIntType(pv.ty) && plainIntegral(pt) {
			pv = e.fit(pv, pt, wideTI, "i128") // (a narrower courier value, exact at 128 bits)
		}
		if pv.ty == "i128" {
			// a 128-bit projection into a List of 128-bit elements: each
			// slot holds a box of its own (projSlot), the List described
			// as one of boxes, so its drop gives them back (lowerSelect's
			// boxedSelects)
			if rt := e.ti[in.T[0]]; rt == nil || e.llOf(setElemType(rt)) != "i128" || !isBoxedElem(setElemType(rt)) || !boxedResOK {
				if os.Getenv("OIR_WHY") != "" {
					fmt.Fprintf(os.Stderr, "oir-why: select-i128 rt %s pt %s narrow %v\n", typeName(e.ti[in.T[0]]), typeName(pt), l.cr.SelectNarrow[call] != nil)
					if rt := e.ti[in.T[0]]; rt != nil {
						fmt.Fprintf(os.Stderr, "oir-why:   elem %s ll %s\n", typeName(setElemType(rt)), e.llOf(setElemType(rt)))
					}
				}
				e.refuse("select-projection-%s", pv.ty)
			}
		} else if pv.ty == "ptr" && e.countedTI(pt) && !isBoxedElem(pt) && !isOptElem(pt) {
			// a counted projection (`select(it)`, `select(it.inner)`): a
			// read the clause borrows from the element, so the new slot
			// takes its own reference (the List is described by the
			// projection's type, emitProjectionSeqNew)
			e.dup(pv, pt)
		} else if pv.ty == "double" {
			// a binary64 real projection (`select(reading.power)`) into a
			// List of binary64 reals: its bits in the slot (slotEncode,
			// #284), as lowerSelect's (#1270)
			if rt := e.ti[in.T[0]]; rt == nil || rt.Kind != check.TkSequence || e.llOf(setElemType(rt)) != "double" {
				e.refuse("select-projection-double")
			}
		} else if (pv.ty != "i64" && pv.ty != "i1" && pv.ty != "i8" && pv.ty != "i32" && !str) || e.countedTI(pt) {
			e.refuse("select-projection-%s", pv.ty)
		}
		slot := ""
		if pv.ty == "double" {
			slot = slotEncode(l.b, pv)
		} else {
			slot = l.projSlot(pv)
		}
		l.emitRTCall("void @brava_rt_seq_append(ptr %s, i64 %s)", res, slot)
		e.emit("br label %%%s", cont)
		l.b.StartBlock(cont)
		e.emit("%s = add i64 %s, 1", nx, i)
		e.emit("br label %%%s", head)
		l.b.StartBlock(done)
		e.store(in.T[0], value{reg: res, ty: "ptr"})
		return
	}
	pc := asI1(l.b, pv)
	switch op {
	case "where":
		match := l.b.FreshLabel("o.qmatch")
		e.emit("br i1 %s, label %%%s, label %%%s", pc, match, cont)
		l.b.StartBlock(match)
		l.emitAppendSlot(res, raw, et)
		e.emit("br label %%%s", cont)
	case "any":
		e.emit("br i1 %s, label %%%s, label %%%s", pc, hit, cont)
	case "all":
		e.emit("br i1 %s, label %%%s, label %%%s", pc, cont, hit)
	}
	l.b.StartBlock(cont)
	e.emit("%s = add i64 %s, 1", nx, i)
	e.emit("br label %%%s", head)
	l.b.StartBlock(done)
	if op == "where" {
		e.store(in.T[0], value{reg: res, ty: "ptr"})
		return
	}
	e.emit("br label %%%s", join)
	l.b.StartBlock(hit)
	e.emit("br label %%%s", join)
	l.b.StartBlock(join)
	r := e.reg()
	hv, dv := "true", "false"
	if op == "all" {
		hv, dv = "false", "true"
	}
	e.emit("%s = phi i1 [ %s, %%%s ], [ %s, %%%s ]", r, hv, hit, dv, done)
	e.store(in.T[0], value{reg: r, ty: "i1"})
}

// queryStepList emits the List steps that build a new List element by
// element from an element-bound argument (the clause evaluator, `it` the
// element, its own objects dropped per element): `flat_map` appends each
// projected List's elements (lowerFlatMap), `take_while` the elements
// before the first one failing the predicate, `skip_while` the elements
// from it on (R-17-QUERY-8), `distinct_by` the first element of each key
// (R-17-QUERY-10, its keys words or Strings compared by content, kept in
// a raw List of their own). Each slot of the result takes its own
// reference; the result is owned, given back on a raise inside the
// argument (qOwn).
func (e *oirEmitter) queryStepList(in *oir.Instr, call *parse.CallExpr, op string, seq value, lt, et *check.TypeInfo) {
	l := e.l
	rt := e.ti[in.T[0]]
	if rt == nil || rt.Kind != check.TkSequence || !concreteTI(setElemType(rt)) || e.ll[in.T[0]] != "ptr" {
		e.refuse("%s-type", op)
	}
	rel := setElemType(rt)
	res := e.reg()
	l.emitSeqNewDesc(res, l.collDescriptorOf(check.TkSequence, rel))
	resV := value{reg: res, ty: "ptr"}
	keys := ""
	keysStr := false
	if op == "distinct_by" {
		keys = e.reg()
		if pt := e.queryArgTI(call, call.Args[0].Value, et); seqByContent(pt) {
			keysStr = true
			// the List keys seen (Strings among them), each its own
			// reference (a seq of seqs, STORE_SEQ_SEQ)
			l.emitRTCallAssign(keys, "ptr @brava_rt_seq_seq_new()")
		} else {
			l.emitSeqNewRaw(keys) // the keys seen (words the clause read)
		}
	}
	e.qOwn = func() {
		e.drop(resV, rt)
		if keys != "" {
			l.ensureExtern("@brava_rt_seq_free")
			l.emitRTCall("void @brava_rt_seq_free(ptr %s)", keys)
		}
	}
	defer func() { e.qOwn = nil }()
	n := l.seqCount(seq.reg)
	pre := l.b.Block.Label
	head, body, cont, done := l.b.FreshLabel("o.qshead"), l.b.FreshLabel("o.qsbody"), l.b.FreshLabel("o.qscont"), l.b.FreshLabel("o.qsdone")
	i, nx := e.reg(), e.reg()
	e.emit("br label %%%s", head)
	l.b.StartBlock(head)
	e.emit("%s = phi i64 [ 0, %%%s ], [ %s, %%%s ]", i, pre, nx, cont)
	c := e.reg()
	e.emit("%s = icmp slt i64 %s, %s", c, i, n)
	e.emit("br i1 %s, label %%%s, label %%%s", c, body, done)
	l.b.StartBlock(body)
	raw := l.seqAt(seq.reg, i)
	ev := slotDecode(l.b, raw, e.llOf(et))
	e.qElem, e.qArgs = &oirQElem{name: queryElemName(call), v: ev, ti: et}, in.Args[1:]
	var temps []clauseTemp
	e.clauseTemps = &temps
	pv, pt := e.clause(call.Args[0].Value)
	e.clauseTemps = nil
	e.qElem, e.qArgs = nil, nil
	switch op {
	case "flat_map":
		if pv.ty != "ptr" || pt == nil || pt.Kind != check.TkSequence || e.llOf(setElemType(pt)) != e.llOf(rel) {
			e.refuse("flat-map-projection")
		}
		m := l.seqCount(pv.reg)
		ipre := l.b.Block.Label
		ih, ib, id := l.b.FreshLabel("o.fmhead"), l.b.FreshLabel("o.fmbody"), l.b.FreshLabel("o.fmdone")
		j, jn := e.reg(), e.reg()
		// the back edge leaves its own block: the checked read (seqAt)
		// ends the body's
		il := l.b.FreshLabel("o.fmstep")
		e.emit("br label %%%s", ih)
		l.b.StartBlock(ih)
		e.emit("%s = phi i64 [ 0, %%%s ], [ %s, %%%s ]", j, ipre, jn, il)
		jc := e.reg()
		e.emit("%s = icmp slt i64 %s, %s", jc, j, m)
		e.emit("br i1 %s, label %%%s, label %%%s", jc, ib, id)
		l.b.StartBlock(ib)
		w := l.seqAt(pv.reg, j)
		l.emitAppendSlot(res, w, rel)
		e.emit("br label %%%s", il)
		l.b.StartBlock(il)
		e.emit("%s = add i64 %s, 1", jn, j)
		e.emit("br label %%%s", ih)
		l.b.StartBlock(id)
		e.dropClauseTemps(temps)
		e.emit("br label %%%s", cont)
	case "take_while", "skip_while":
		pc := asI1(l.b, pv)
		e.dropClauseTemps(temps)
		if op == "take_while" {
			keep := l.b.FreshLabel("o.twkeep")
			e.emit("br i1 %s, label %%%s, label %%%s", pc, keep, done)
			l.b.StartBlock(keep)
			l.emitAppendSlot(res, raw, et)
			e.emit("br label %%%s", cont)
			break
		}
		// skip_while: the first failing element ends the skipping; the
		// rest is copied as it stands
		rest := l.b.FreshLabel("o.swrest")
		e.emit("br i1 %s, label %%%s, label %%%s", pc, cont, rest)
		l.b.StartBlock(rest)
		rpre := l.b.Block.Label
		rh, rb, rd := l.b.FreshLabel("o.swhead"), l.b.FreshLabel("o.swbody"), l.b.FreshLabel("o.swdone")
		k, kn := e.reg(), e.reg()
		// the back edge leaves its own block, as above
		rl := l.b.FreshLabel("o.swstep")
		e.emit("br label %%%s", rh)
		l.b.StartBlock(rh)
		e.emit("%s = phi i64 [ %s, %%%s ], [ %s, %%%s ]", k, i, rpre, kn, rl)
		kc := e.reg()
		e.emit("%s = icmp slt i64 %s, %s", kc, k, n)
		e.emit("br i1 %s, label %%%s, label %%%s", kc, rb, rd)
		l.b.StartBlock(rb)
		w := l.seqAt(seq.reg, k)
		l.emitAppendSlot(res, w, et)
		e.emit("br label %%%s", rl)
		l.b.StartBlock(rl)
		e.emit("%s = add i64 %s, 1", kn, k)
		e.emit("br label %%%s", rh)
		l.b.StartBlock(rd)
		e.emit("br label %%%s", done)
	case "distinct_by":
		// the key as a word (a List, a String among them, by content:
		// seq_eq)
		str := pv.ty == "ptr" && seqByContent(pt)
		if pt == nil || (e.countedTI(pt) && !str) || isBoxedElem(pt) || isOptElem(pt) || (!str && !isIntType(pv.ty)) || pv.ty == "i128" {
			e.refuse("distinct-by-key-%s", pv.ty)
		}
		if str != keysStr {
			e.refuse("distinct-by-key-kind") // (the keys' seq was made for the other kind)
		}
		if str {
			// a List key: its own reference, taken before the clause's
			// temporaries go (it may be one); the keys seen own theirs
			// (a seq of seqs, STORE_SEQ_SEQ), a repeated key is given back
			// at once
			e.dup(pv, pt)
		}
		kw := l.widenToI64(pv)
		if !str && check.IsWord(pt) {
			kw = coerce(l.b, pv, "i64")
		}
		e.dropClauseTemps(temps)
		m := l.seqCount(keys)
		spre := l.b.Block.Label
		sh, sb, snext, fresh := l.b.FreshLabel("o.dbhead"), l.b.FreshLabel("o.dbbody"), l.b.FreshLabel("o.dbnext"), l.b.FreshLabel("o.dbfresh")
		j, jn := e.reg(), e.reg()
		e.emit("br label %%%s", sh)
		l.b.StartBlock(sh)
		e.emit("%s = phi i64 [ 0, %%%s ], [ %s, %%%s ]", j, spre, jn, snext)
		jc := e.reg()
		e.emit("%s = icmp slt i64 %s, %s", jc, j, m)
		e.emit("br i1 %s, label %%%s, label %%%s", jc, sb, fresh)
		l.b.StartBlock(sb)
		w := l.seqAt(keys, j)
		eq := e.reg()
		if str {
			a, b := e.reg(), e.reg()
			e.emit("%s = inttoptr i64 %s to ptr", a, w)
			e.emit("%s = inttoptr i64 %s to ptr", b, kw)
			l.emitRTCallAssign(eq, "i1 @brava_rt_seq_eq(ptr %s, ptr %s)", a, b)
		} else {
			e.emit("%s = icmp eq i64 %s, %s", eq, w, kw)
		}
		e.emit("%s = add i64 %s, 1", jn, j)
		if str {
			seen := l.b.FreshLabel("o.dbseen")
			e.emit("br i1 %s, label %%%s, label %%%s", eq, seen, snext)
			l.b.StartBlock(seen)
			e.drop(pv, pt) // (a key seen before: given back)
			e.emit("br label %%%s", cont)
		} else {
			e.emit("br i1 %s, label %%%s, label %%%s", eq, cont, snext)
		}
		l.b.StartBlock(snext)
		e.emit("br label %%%s", sh)
		l.b.StartBlock(fresh)
		l.emitRTCall("void @brava_rt_seq_append(ptr %s, i64 %s)", keys, kw)
		l.emitAppendSlot(res, raw, et)
		e.emit("br label %%%s", cont)
	}
	l.b.StartBlock(cont)
	e.emit("%s = add i64 %s, 1", nx, i)
	e.emit("br label %%%s", head)
	l.b.StartBlock(done)
	if keys != "" {
		l.ensureExtern("@brava_rt_seq_free")
		l.emitRTCall("void @brava_rt_seq_free(ptr %s)", keys)
	}
	e.store(in.T[0], resV)
}

// queryArgTI is the type of a query step's element-bound argument x that
// names the element (`it`, the `.from` binder) or one of its fields (bare,
// or `it.f`), else the checker's type of x; nil when unknown.
func (e *oirEmitter) queryArgTI(call *parse.CallExpr, x parse.Expr, et *check.TypeInfo) *check.TypeInfo {
	name := queryElemName(call)
	switch v := x.(type) {
	case *parse.IdentExpr:
		if v.Name.Name == name || v.Name.Name == "it" && e.l.cr.Refs[v] == nil {
			return et
		}
		if e.l.cr.Refs[v] == nil && et != nil && (et.Kind == check.TkGroup || et.Kind == check.TkClass) {
			if ft := e.fieldTI(et, v.Name.Name); ft != nil {
				return ft
			}
		}
	case *parse.MemberExpr:
		if id, ok := v.Object.(*parse.IdentExpr); ok && (id.Name.Name == name || id.Name.Name == "it") && et != nil &&
			(et.Kind == check.TkGroup || et.Kind == check.TkClass) {
			if ft := e.fieldTI(et, v.Member.Name); ft != nil {
				return ft
			}
		}
	}
	if t := e.exprTI(x); t != nil && !plainIntegral(t) {
		return t
	}
	return nil
}

// queryToMap emits `xs.group_by(k)` (R-17-QUERY-29: each key mapped to
// the List of its elements, in source order) and `xs.to_collection(k,
// v)` (R-17-QUERY-31: each element's key mapped to its value, a later
// element's replacing an earlier one's), the key and value evaluated per
// element by the clause evaluator, as the Query package's bodies
// compute them (put of a new Map, owned). A key the Map compares by
// content (a String) or as a word; a counted key, or a counted
// to_collection value, is not carried.
func (e *oirEmitter) queryToMap(in *oir.Instr, call *parse.CallExpr, op string, seq value, lt, et *check.TypeInfo) {
	l := e.l
	mt := e.ti[in.T[0]]
	if mt == nil || mt.Kind != check.TkCollection || e.ll[in.T[0]] != "ptr" {
		e.refuse("%s-type", op)
	}
	kt, vt := mapKey(mt), mapVal(mt)
	// (a List key or to_collection value, a String among them, is put as
	// its own reference: the clause reads it borrowed, the Map's slot
	// owns it)
	strK := seqByContent(kt)
	strV := seqByContent(vt)
	if !concreteTI(kt) || !concreteTI(vt) || (e.countedTI(kt) && !strK) || isBoxedElem(kt) || isOptElem(kt) || e.llOf(kt) == "" ||
		(op == "to_collection" && ((e.countedTI(vt) && !strV) || isOptElem(vt) || e.llOf(vt) == "")) ||
		(op == "group_by" && (vt.Kind != check.TkSequence || e.llOf(setElemType(vt)) != e.llOf(et))) {
		e.refuse("%s-parts", op)
	}
	m := e.reg()
	l.emitSeqNewDesc(m, l.collDescriptorOf(check.TkCollection, kt, vt))
	mv := value{reg: m, ty: "ptr"}
	e.qOwn = func() { e.drop(mv, mt) }
	defer func() { e.qOwn = nil }()
	n := l.seqCount(seq.reg)
	pre := l.b.Block.Label
	head, body, cont, done := l.b.FreshLabel("o.qmhead"), l.b.FreshLabel("o.qmbody"), l.b.FreshLabel("o.qmcont"), l.b.FreshLabel("o.qmdone")
	i, nx := e.reg(), e.reg()
	e.emit("br label %%%s", head)
	l.b.StartBlock(head)
	e.emit("%s = phi i64 [ 0, %%%s ], [ %s, %%%s ]", i, pre, nx, cont)
	c := e.reg()
	e.emit("%s = icmp slt i64 %s, %s", c, i, n)
	e.emit("br i1 %s, label %%%s, label %%%s", c, body, done)
	l.b.StartBlock(body)
	raw := l.seqAt(seq.reg, i)
	ev := slotDecode(l.b, raw, e.llOf(et))
	eval := func(x parse.Expr, want *check.TypeInfo) value {
		e.qElem, e.qArgs = &oirQElem{name: queryElemName(call), v: ev, ti: et}, in.Args[1:]
		v, t := e.clause(x)
		e.qElem, e.qArgs = nil, nil
		if t == nil || v.ty == "i128" {
			e.refuse("%s-arg-%s", op, v.ty)
		}
		if seqByContent(want) {
			if check.AsList(t).Kind != check.TkSequence {
				e.refuse("%s-arg-string", op)
			}
			return v
		}
		if !isIntType(v.ty) && v.ty != "double" {
			e.refuse("%s-arg-%s", op, v.ty)
		}
		if isIntType(v.ty) && check.DisplayName(l.cr, t) != check.DisplayName(l.cr, want) {
			wide := value{reg: coerce(l.b, v, "i64"), ty: "i64"}
			e.p6Own(func() { e.drop(mv, mt) })
			l.emitNarrowCheck(want, wide)
			e.p6OwnEnd()
		}
		return e.fit(v, t, want, e.llOf(want))
	}
	kv := eval(call.Args[0].Value, kt)
	if op == "to_collection" {
		vv := eval(call.Args[1].Value, vt)
		if strK {
			e.dup(kv, kt)
		}
		if strV {
			e.dup(vv, vt)
		}
		l.emitCollPutRaw(mt, mv, kv, vv, true)
		e.emit("br label %%%s", cont)
	} else {
		keyPtr, containsName, getName, eqArg := l.mapKeyLookup(mt, kv)
		l.ensureExtern(containsName)
		l.ensureExtern(getName)
		pres := e.reg()
		e.emit("%s = call i1 %s(ptr %s, ptr %s%s)", pres, containsName, m, keyPtr, eqArg)
		addL, newL := l.b.FreshLabel("o.gbadd"), l.b.FreshLabel("o.gbnew")
		e.emit("br i1 %s, label %%%s, label %%%s", pres, addL, newL)
		l.b.StartBlock(addL)
		// the key's List, the Map's only (made here): appended in place
		gw, gp := e.reg(), e.reg()
		e.emit("%s = call i64 %s(ptr %s, ptr %s%s)", gw, getName, m, keyPtr, eqArg)
		e.emit("%s = inttoptr i64 %s to ptr", gp, gw)
		l.emitAppendSlot(gp, raw, et)
		e.emit("br label %%%s", cont)
		l.b.StartBlock(newL)
		g := e.reg()
		l.emitSeqNewDesc(g, l.collDescriptorOf(check.TkSequence, setElemType(vt)))
		l.emitAppendSlot(g, raw, et)
		// (the new List moves into the Map: its reference is the Map's)
		if strK {
			e.dup(kv, kt) // (the key's own reference, the Map's slot's)
		}
		l.emitCollPutRaw(mt, mv, kv, value{reg: g, ty: "ptr"}, true)
		e.emit("br label %%%s", cont)
	}
	l.b.StartBlock(cont)
	e.emit("%s = add i64 %s, 1", nx, i)
	e.emit("br label %%%s", head)
	l.b.StartBlock(done)
	e.store(in.T[0], mv)
}

// queryMapBinders are the key and value binders of the chain's `.from(k,
// v)` over a Map source (§9.6.3 rule 4), "" when it has none.
func queryMapBinders(call *parse.CallExpr) (string, string) {
	for x := call; x != nil; {
		m, ok := x.Func.(*parse.MemberExpr)
		if !ok {
			break
		}
		if m.Member.Name == "from" && len(x.Args) == 2 {
			k, ok1 := x.Args[0].Value.(*parse.IdentExpr)
			v, ok2 := x.Args[1].Value.(*parse.IdentExpr)
			if ok1 && ok2 {
				return k.Name.Name, v.Name.Name
			}
			break
		}
		c, ok := m.Object.(*parse.CallExpr)
		if !ok {
			break
		}
		x = c
	}
	return "", ""
}

// queryMapOp is a query step over a Map source (finding #302,
// lowerWhereMap / lowerSelectMap): the Map's seq holds its entries'
// keys and values at even and odd slots; the element-bound argument
// reads an entry's key and value. `where` keeps the matching entries, a
// new Map of the source's type, each slot its own reference; `select`
// collapses each entry to its projection, a new List; `any` / `all`
// test the entries; `from(k, v)` names them (the source itself, owned).
func (e *oirEmitter) queryMapOp(in *oir.Instr, call *parse.CallExpr, op string) {
	l := e.l
	src := in.Args[0].V
	mt := e.ti[src]
	kt, vt := mapKey(mt), mapVal(mt)
	if kt == nil || vt == nil || hasTypeParam(kt) || hasTypeParam(vt) || e.llOf(kt) == "" || e.llOf(vt) == "" ||
		isBoxedElem(kt) || isOptElem(kt) {
		e.refuse("query-source-map-parts")
	}
	m := e.load(src)
	if op == "from" {
		e.dup(m, mt)
		e.store(in.T[0], m)
		return
	}
	kn, vn := queryMapBinders(call)
	rt := e.ti[in.T[0]]
	res := ""
	switch op {
	case "where":
		res = e.reg()
		l.emitSeqNewDesc(res, l.collDescriptorOf(check.TkCollection, kt, vt))
	case "select":
		if rt == nil || rt.Kind != check.TkSequence || !concreteTI(setElemType(rt)) {
			e.refuse("select-type")
		}
		res = e.reg()
		l.emitSeqNewDesc(res, l.collDescriptorOf(check.TkSequence, setElemType(rt)))
	}
	n := l.seqCount(m.reg)
	pre := l.b.Block.Label
	head, body, cont, done := l.b.FreshLabel("o.mqhead"), l.b.FreshLabel("o.mqbody"), l.b.FreshLabel("o.mqcont"), l.b.FreshLabel("o.mqdone")
	hit, join := l.b.FreshLabel("o.mqhit"), l.b.FreshLabel("o.mqjoin")
	i, nx := e.reg(), e.reg()
	e.emit("br label %%%s", head)
	l.b.StartBlock(head)
	e.emit("%s = phi i64 [ 0, %%%s ], [ %s, %%%s ]", i, pre, nx, cont)
	c := e.reg()
	e.emit("%s = icmp slt i64 %s, %s", c, i, n)
	e.emit("br i1 %s, label %%%s, label %%%s", c, body, done)
	l.b.StartBlock(body)
	rk, i1, rv := e.reg(), e.reg(), e.reg()
	rk = l.seqAt(m.reg, i)
	e.emit("%s = add i64 %s, 1", i1, i)
	rv = l.seqAt(m.reg, i1)
	kv := slotDecode(l.b, rk, e.llOf(kt))
	vv := slotDecode(l.b, rv, e.llOf(vt))
	e.qElem = &oirQElem{kv: true, kname: kn, vname: vn, k: kv, val: vv, kt: kt, vt: vt}
	e.qArgs = in.Args[1:]
	var temps []clauseTemp
	if op != "select" {
		e.clauseTemps = &temps
	}
	pv, pt := e.clause(call.Args[0].Value)
	e.clauseTemps = nil
	if len(temps) > 0 {
		pv = value{reg: asI1(l.b, pv), ty: "i1"}
		e.dropClauseTemps(temps)
	}
	e.qElem, e.qArgs = nil, nil
	if op == "select" {
		et := setElemType(rt)
		str := pv.ty == "ptr" && seqByContent(pt) // a String
		switch {
		case pv.ty == "ptr" && e.countedTI(pt) && !isBoxedElem(pt) && !isOptElem(pt):
			e.dup(pv, pt) // a read the clause borrows: the slot's own reference
		case pv.ty == "i128" && e.llOf(et) == "i128":
		case (pv.ty == "i64" || pv.ty == "i1" || pv.ty == "i8" || pv.ty == "i32" || str) && !e.countedTI(pt):
		default:
			e.refuse("select-projection-%s", pv.ty)
		}
		if pv.ty != "ptr" && pv.ty != "i128" {
			pv = e.fit(pv, pt, et, e.llOf(et))
		}
		l.emitRTCall("void @brava_rt_seq_append(ptr %s, i64 %s)", res, l.projSlot(pv))
		e.emit("br label %%%s", cont)
		l.b.StartBlock(cont)
		e.emit("%s = add i64 %s, 2", nx, i)
		e.emit("br label %%%s", head)
		l.b.StartBlock(done)
		e.store(in.T[0], value{reg: res, ty: "ptr"})
		return
	}
	pc := asI1(l.b, pv)
	switch op {
	case "where":
		match := l.b.FreshLabel("o.mqmatch")
		e.emit("br i1 %s, label %%%s, label %%%s", pc, match, cont)
		l.b.StartBlock(match)
		l.emitAppendSlot(res, rk, kt)
		l.emitAppendSlot(res, rv, vt)
		e.emit("br label %%%s", cont)
	case "any":
		e.emit("br i1 %s, label %%%s, label %%%s", pc, hit, cont)
	case "all":
		e.emit("br i1 %s, label %%%s, label %%%s", pc, cont, hit)
	}
	l.b.StartBlock(cont)
	e.emit("%s = add i64 %s, 2", nx, i)
	e.emit("br label %%%s", head)
	l.b.StartBlock(done)
	if op == "where" {
		e.store(in.T[0], value{reg: res, ty: "ptr"})
		return
	}
	e.emit("br label %%%s", join)
	l.b.StartBlock(hit)
	e.emit("br label %%%s", join)
	l.b.StartBlock(join)
	r := e.reg()
	hv, dv := "true", "false"
	if op == "all" {
		hv, dv = "false", "true"
	}
	e.emit("%s = phi i1 [ %s, %%%s ], [ %s, %%%s ]", r, hv, hit, dv, done)
	e.store(in.T[0], value{reg: r, ty: "i1"})
}

// queryElemName is the name a query step's element-bound argument calls
// the element: the binder of a `.from(x)` receiver, else `it`.
// thenByLevel is one sort level of an order_by / then_by chain.
type thenByLevel struct {
	key  parse.Expr
	desc bool
}

// thenByLevels are the sort levels of the then_by step call, least
// significant first (call's own, then the earlier ones down to the
// chain's order_by); nil when the chain does not end in an order_by.
func thenByLevels(call *parse.CallExpr) []thenByLevel {
	m, ok := call.Func.(*parse.MemberExpr)
	if !ok || len(call.Args) != 1 {
		return nil
	}
	levels := []thenByLevel{{call.Args[0].Value, m.Member.Name == "then_by_descending"}}
	cur := m.Object
	for {
		cc, ok := cur.(*parse.CallExpr)
		if !ok {
			return nil
		}
		cm, ok := cc.Func.(*parse.MemberExpr)
		if !ok || len(cc.Args) != 1 || cc.Args[0].Name.Name != "" {
			return nil
		}
		switch cm.Member.Name {
		case "then_by", "then_by_descending":
			levels = append(levels, thenByLevel{cc.Args[0].Value, cm.Member.Name == "then_by_descending"})
			cur = cm.Object
		case "order_by", "order_by_descending":
			return append(levels, thenByLevel{cc.Args[0].Value, cm.Member.Name == "order_by_descending"})
		default:
			return nil
		}
	}
}

func queryElemName(call *parse.CallExpr) string {
	// the binder of the chain's `from(s)`, whichever step it precedes
	// (`.from(s).where(...).select(s.name)`): the steps between keep the
	// element (R-09-QUERY-3)
	for x := call; x != nil; {
		m, ok := x.Func.(*parse.MemberExpr)
		if !ok {
			break
		}
		c, ok := m.Object.(*parse.CallExpr)
		if !ok {
			break
		}
		if cm, ok := c.Func.(*parse.MemberExpr); ok && cm.Member.Name == "from" && len(c.Args) == 1 {
			if id, ok := c.Args[0].Value.(*parse.IdentExpr); ok {
				return id.Name.Name
			}
			break
		}
		x = c
	}
	return "it"
}

// sameObjectType: two type records of one group or class type (the
// checker may give one type several records): the same kind, the same
// layout, the same instance arguments' walks (heldArgsKey).
func (e *oirEmitter) sameObjectType(a, b *check.TypeInfo) bool {
	if a == nil || b == nil || a.Kind != b.Kind || hasTypeParam(a) || hasTypeParam(b) {
		return false
	}
	ga, oka := e.l.layoutForTypeInfo(a)
	gb, okb := e.l.layoutForTypeInfo(b)
	return oka && okb && ga.typeName == gb.typeName && e.l.heldArgsKey(a) == e.l.heldArgsKey(b)
}

// fieldTI is the type of the field name of the group or class ti, over
// ti's type arguments when ti is an instance of a generic (its record
// keeps the generic's field types) and over a generic instance's
// arguments when the emitter writes one.
func (e *oirEmitter) fieldTI(ti *check.TypeInfo, name string) *check.TypeInfo {
	return e.l.builtinCollection(e.fieldTI0(ti, name))
}

func (e *oirEmitter) fieldTI0(ti *check.TypeInfo, name string) *check.TypeInfo {
	ft := groupFieldType(ti, name)
	if ft == nil || (ft.Kind != check.TkTypeParam && !hasTypeParam(ft)) {
		return ft
	}
	if len(ti.Params) > 0 && !hasTypeParam(ti) {
		if base := e.l.cr.GenericBase(ti); base != nil {
			if names := e.l.typeParamNames(base); len(names) == len(ti.Params) {
				subst := map[string]*check.TypeInfo{}
				for i, n := range names {
					subst[n] = ti.Params[i]
				}
				ft = e.l.substInstance(ft, subst, 0)
			}
		}
	}
	if e.l.instSubst != nil && (ft.Kind == check.TkTypeParam || hasTypeParam(ft)) {
		ft = e.l.substInstance(ft, e.l.instSubst, 0)
	}
	return ft
}

// ---- channels (§13.1, §13.8) -------------------------------------------------

// chanCall names a call of one of Concurrent's channel operations on a
// channel end (lowerConcurrencyCall's: `channel`, `send`, `try_send`,
// `receive`, `try_receive`; not a callback's), or "".
func (e *oirEmitter) chanCall(call *parse.CallExpr) string {
	name, pkg := e.l.callNameAndPkg(call)
	if pkg != "" && pkg != "Concurrent" && pkg != "Channel" {
		return ""
	}
	switch name {
	case "channel":
		if e.l.resolvedExternal(call) {
			return name
		}
	case "respond":
		// `respond(cb, v)` (R-16-CB-6): the universe's builtin on a
		// request-response callback (cbOp)
		if id, ok := call.Func.(*parse.IdentExpr); ok && len(call.Args) == 2 {
			if s := e.l.cr.Refs[id]; s != nil && s.Kind == check.SymFunction && s.Decl == nil {
				if ti := e.l.cr.TypeOf[call.Args[0].Value]; ti != nil && ti.Kind == check.TkChannel && ti.Callback != nil {
					return name
				}
			}
		}
	case "send", "try_send", "receive", "try_receive":
		if len(call.Args) > 0 && e.l.resolvedExternal(call) {
			if ti := e.l.cr.TypeOf[call.Args[0].Value]; ti != nil && ti.Callback == nil && e.l.chanEndSide(ti) >= 0 {
				return name
			}
			if ti := e.l.cr.TypeOf[call.Args[0].Value]; ti != nil && ti.Kind == check.TkChannel && ti.Callback != nil {
				return name // on a gateway callback value (cbOp)
			}
		}
	}
	return ""
}

// asWordCall reports a call of a function bound to brava.as_word (Parse's
// conversions, finding #527), of this unit or of the consumed package
// whose generic instance is lowered here (foreignIntrinsicCallee).
func (e *oirEmitter) asWordCall(call *parse.CallExpr) bool {
	if _, ent, ok := e.l.intrinsicCall(call); ok {
		return ent.intrinsicName == "brava.as_word"
	}
	fd := e.l.foreignIntrinsicCallee(call)
	return fd != nil && fd.IntrinsicName == "brava.as_word" && len(call.Args) == len(fd.Params)
}

// chanElemLL is the LLVM type of a channel end's element: a word, a
// pointer or a short scalar per cell ("" for a channel the emitter does
// not carry: inline cells, a 128-bit element's box).
func (e *oirEmitter) chanElemLL(ti *check.TypeInfo) string {
	el := chanElemTI(ti)
	if !concreteTI(el) {
		return ""
	}
	if e.l.chanCellWidth(el) > 0 {
		// a channel of inline cells (findings #855 / #861): each value
		// byte-copied into its cell, the value a pointer on either side
		return "ptr"
	}
	switch ll := e.llOf(el); ll {
	case "i64", "i1", "i8", "i32", "double", "ptr":
		return ll
	}
	return ""
}

// chanDest is the types of the two ends a `channel()` call is
// destructured into (the targets' declared types: the call's own type
// leaves the element open, R-13-CHAN-1).
func (e *oirEmitter) chanDest(call *parse.CallExpr) []*check.TypeInfo {
	var out []*check.TypeInfo
	found := false
	oir.Walk(e.fd, func(n parse.Node) bool {
		if found {
			return false
		}
		st, ok := n.(*parse.DestructureStmt)
		var decl parse.Node = st
		if ws, isWith := n.(*parse.WithStmt); isWith {
			// `with out: Sender(T), in: Receiver(T) = channel()` (R-15-WITH-31)
			for _, wb := range ws.Bindings {
				if wb.Pack != nil && wb.Init == parse.Expr(call) {
					st, ok, decl = wb.Pack, true, ws
				}
			}
		}
		if !ok {
			return true
		}
		if st.RHS != parse.Expr(call) || len(st.Names) != 2 {
			return true
		}
		found = true
		for i, id := range st.Names {
			if i >= len(st.Types) || st.Types[i] == nil {
				return false
			}
			// a discarded `_` target has no symbol: its written type
			var ti *check.TypeInfo
			if sym := e.l.declSymOf(decl, id.Name); sym != nil && sym.Type != nil && sym.Type.Kind != check.TkBad {
				ti = sym.Type
			} else if t := e.l.cr.TypeOf[st.Types[i]]; t != nil && t.Kind != check.TkBad {
				ti = t
			} else {
				ti = e.l.resolveDeclType(st.Types[i])
			}
			if ti == nil || ti.Kind == check.TkBad {
				return false
			}
			out = append(out, ti)
		}
		return false
	})
	if len(out) != 2 {
		return nil
	}
	return out
}

// typeChanCall types a channel operation's results.
func (e *oirEmitter) typeChanCall(in *oir.Instr, call *parse.CallExpr, name string, set func(int, *check.TypeInfo)) {
	if name == "channel" {
		dt := e.chanDest(call)
		if len(in.T) != 2 || dt == nil || e.l.chanEndSide(dt[0]) != 0 || e.l.chanEndSide(dt[1]) != 1 {
			e.refuse("channel-dest")
		}
		set(in.T[0], dt[0])
		set(in.T[1], dt[1])
		return
	}
	if len(in.T) == 0 {
		return
	}
	if len(in.Pos) == 0 || e.ti[in.Pos[0]] == nil {
		return // typed once its channel operand is
	}
	if ct := e.ti[in.Pos[0]]; callbackMulti(ct) {
		// the receive of a callback of several parameters: one result
		// per parameter (destructured, callbackParts)
		if name != "receive" || len(in.T) != len(ct.CallbackParams) {
			e.refuse("cb-multi-%s", name)
		}
		for i, pt := range ct.CallbackParams {
			set(in.T[i], pt)
		}
		return
	}
	el := chanElemTI(e.ti[in.Pos[0]])
	switch name {
	case "try_send":
		set(in.T[0], boolTI)
	case "receive":
		set(in.T[0], el)
	case "try_receive":
		set(in.T[0], &check.TypeInfo{Kind: check.TkRef, Elem: el})
	default:
		e.refuse("chan-%s-result", name)
	}
}

// chanOp is a channel operation on the OIR's operands, by the old path's
// value-level operations (lowerConcurrencyCall's): every end and message
// borrowed by the call (D-RC-12). `channel()` returns its two ends owned
// (a reference on each side); a sent message is given the channel's own
// reference (the old path's sendHeld, and a channel end's pin), which
// passes to the receiver: `receive` returns it owned; a message
// `try_send` refuses gives that reference back.
func (e *oirEmitter) chanOp(in *oir.Instr, call *parse.CallExpr, name string) {
	l := e.l
	if name == "channel" {
		if len(in.T) != 2 || len(in.Pos) > 1 {
			e.refuse("channel-form")
		}
		capV := "0"
		if len(in.Pos) == 1 {
			c, ct := e.plain(in.Pos[0])
			if c.ty != "i64" || ct == nil {
				e.refuse("channel-capacity-%s", c.ty)
			}
			capV = c.reg
		}
		el := chanElemTI(e.ti[in.T[0]])
		// (the channel comes back as its send end, owned, chanNew; the
		// receive end is a second reference)
		ch := value{reg: l.chanNew(capV, el), ty: "ptr"}
		e.store(in.T[0], ch)
		l.retainEnd(ch, 1)
		e.store(in.T[1], ch)
		return
	}
	if len(in.Pos) < 1 {
		e.refuse("chan-%s-form", name)
	}
	if ct := e.ti[in.Pos[0]]; ct != nil && ct.Kind == check.TkChannel && ct.Callback != nil {
		e.cbOp(in, call, name, ct)
		return
	}
	ct := e.ti[in.Pos[0]]
	ell := e.chanElemLL(ct)
	if ct == nil || ell == "" {
		e.refuse("chan-%s-of-%s", name, typeName(ct))
	}
	el := chanElemTI(ct)
	ch := e.load(in.Pos[0])
	if e.l.chanCellWidth(el) > 0 {
		e.chanCellOp(in, name, ch, el)
		return
	}
	switch name {
	case "send", "try_send":
		if len(in.Pos) != 2 {
			e.refuse("chan-%s-form", name)
		}
		v := e.bindStore(in.Pos[1], e.load(in.Pos[1]), el, ell)
		e.dup(v, el) // the message's reference in flight
		if name == "send" {
			if len(in.T) != 0 {
				e.refuse("send-result")
			}
			l.chanSend(ch.reg, v)
			return
		}
		sent := l.chanTrySend(ch.reg, v)
		if e.countedTI(el) {
			refused := e.reg()
			e.emit("%s = xor i1 %s, true", refused, sent)
			l.emitIf(refused, func() { e.drop(v, el) })
		}
		if len(in.T) == 1 {
			e.store(in.T[0], value{reg: sent, ty: "i1"})
		}
	case "receive":
		if len(in.Pos) != 1 || len(in.T) != 1 {
			e.refuse("receive-form")
		}
		r := l.chanReceive(ch.reg, ell)
		e.store(in.T[0], e.fit(r, el, e.ti[in.T[0]], e.ll[in.T[0]]))
	case "try_receive":
		if len(in.Pos) != 1 || len(in.T) != 1 {
			e.refuse("try-receive-form")
		}
		if e.countedTI(el) {
			// a counted message: the taken reference is the call's
			// result, owned (D-RC-12), as receive's is; the slot it
			// travels through is the helper's own frame
			// (tryReceiveRefFn), not this one
			if l.chanCellWidth(el) != 0 || e.ll[in.T[0]] != "ptr" {
				e.refuse("try-receive-counted")
			}
			r := e.reg()
			e.emit("%s = call ptr %s(ptr %s)", r, l.tryReceiveRefFn(), ch.reg)
			e.store(in.T[0], value{reg: r, ty: "ptr"})
			return
		}
		r := l.chanTryReceive(ch.reg, el, e.ti[in.T[0]])
		if r.ty != e.ll[in.T[0]] {
			e.refuse("try-receive-type-%s", r.ty)
		}
		e.store(in.T[0], r)
	}
}

// chanCellOp is a channel operation on a channel of inline cells
// (findings #855 / #861, the old path's w-word routines): a send copies
// the message into a cell (a frame local's block read in place,
// frameInPlace; any other message borrowed, nothing counted crossing), a
// receive copies the cell into the frame local it is bound to
// (inlineReceive) or into a fresh heap value owned (chanSeqHeap).
func (e *oirEmitter) chanCellOp(in *oir.Instr, name string, ch value, el *check.TypeInfo) {
	l := e.l
	switch name {
	case "send", "try_send":
		if len(in.Pos) != 2 {
			e.refuse("chan-%s-form", name)
		}
		var src string
		if fr := e.frame[in.Pos[1]]; fr != nil && e.escape[in.Pos[1]].reg == "" {
			src = fr.block
		} else {
			v := e.load(in.Pos[1])
			if v.ty != "ptr" {
				e.refuse("chan-cell-%s", v.ty)
			}
			src = v.reg
		}
		if name == "send" {
			if len(in.T) != 0 {
				e.refuse("send-result")
			}
			l.emitRTCall("void @brava_rt_chan_send_seq(ptr %s, ptr %s)", ch.reg, src)
			return
		}
		r := e.reg()
		l.emitRTCallAssign(r, "i1 @brava_rt_chan_try_send_seq(ptr %s, ptr %s)", ch.reg, src)
		if len(in.T) == 1 {
			e.store(in.T[0], value{reg: r, ty: "i1"})
		}
	case "receive":
		if len(in.Pos) != 1 || len(in.T) != 1 {
			e.refuse("receive-form")
		}
		t := in.T[0]
		if ii := e.instrIndex(in); ii >= 0 {
			if fr, mv := e.frameDest(e.curBlock, ii, t); fr != nil && l.inlineCapOf(el) <= fr.c {
				dst := fr.block
				l.emitRTCall("void @brava_rt_chan_receive_seq(ptr %s, ptr %s)", ch.reg, dst)
				e.skip[mv] = true
				return
			}
		}
		blk := l.chanSeqTemp(el)
		l.emitRTCall("void @brava_rt_chan_receive_seq(ptr %s, ptr %s)", ch.reg, blk)
		e.store(t, e.fit(l.chanSeqHeap(blk, el), el, e.ti[t], e.ll[t]))
	default:
		e.refuse("chan-cell-%s", name)
	}
}

// instrIndex is the index of in in the block being emitted (-1 if none).
func (e *oirEmitter) instrIndex(in *oir.Instr) int {
	if e.curBlock == nil {
		return -1
	}
	for i, x := range e.curBlock.Instrs {
		if x == in {
			return i
		}
	}
	return -1
}

// cbOp is send / try_send / receive / try_receive on a gateway callback
// value (lowerCallbackOp's value core, callbackOpV) on the OIR's operands:
// one scalar value per call (llOf), nothing counted.
func (e *oirEmitter) cbOp(in *oir.Instr, call *parse.CallExpr, name string, ct *check.TypeInfo) {
	l := e.l
	if callbackMulti(ct) {
		// a callback of several parameters: its message's parts
		// (callbackParts), each into its result
		if name != "receive" || len(in.Pos) != 1 || len(in.T) != len(ct.CallbackParams) {
			e.refuse("cb-multi-%s", name)
		}
		obj := l.callbackObjOf(e.load(in.Pos[0]))
		raw := e.reg()
		l.emitRTCallAssign(raw, "i64 @brava_rt_cb_receive(ptr %s)", obj)
		tys := make([]string, len(in.T))
		for i, t := range in.T {
			tys[i] = e.ll[t]
		}
		for i, v := range l.callbackParts(raw, tys) {
			e.store(in.T[i], v)
		}
		return
	}
	if name == "respond" {
		// the reply to the request the callback delivered (the old
		// path's): its word, borrowed; a counted reply is not carried
		rt := ct.CallbackResult
		if len(in.Pos) != 2 || len(in.T) != 0 || rt == nil || e.countedTI(rt) {
			e.refuse("cb-respond-form")
		}
		obj := l.callbackObjOf(e.load(in.Pos[0]))
		v := e.fit(e.load(in.Pos[1]), e.ti[in.Pos[1]], rt, e.llOf(rt))
		if v.ty == "ptr" || v.ty == "" {
			e.refuse("cb-respond-type-%s", v.ty)
		}
		l.emitRTCall("void @brava_rt_cb_respond(ptr %s, i64 %s)", obj, slotEncode(l.b, v))
		return
	}
	el := chanElemTI(ct)
	ell := e.llOf(el)
	obj := l.callbackObjOf(e.load(in.Pos[0]))
	var v value
	switch name {
	case "send", "try_send":
		if len(in.Pos) != 2 {
			e.refuse("cb-%s-form", name)
		}
		v = e.fit(e.load(in.Pos[1]), e.ti[in.Pos[1]], el, ell)
	default:
		if len(in.Pos) != 1 || len(in.T) != 1 {
			e.refuse("cb-%s-form", name)
		}
	}
	r := l.callbackOpV(name, ct, e.exprTI(call), obj, v)
	switch {
	case name == "send":
		if len(in.T) != 0 {
			e.refuse("send-result")
		}
	case len(in.T) == 1:
		if name == "receive" {
			r = e.fit(r, el, e.ti[in.T[0]], e.ll[in.T[0]])
		}
		if r.ty != e.ll[in.T[0]] {
			e.refuse("cb-%s-type-%s", name, r.ty)
		}
		e.store(in.T[0], r)
	}
}

// callbackNew is a new gateway callback value, `on_free()` or
// `Gw.on_free(capacity = n)` (lowerCallbackNew's value core,
// callbackNewV): the builder's construction of the callback type, its one
// operand the capacity (R-16-CB-12). Owns nothing (llOf).
func (e *oirEmitter) callbackNew(in *oir.Instr, call *parse.CallExpr, ti *check.TypeInfo) {
	if len(in.T) != 1 || len(in.Args) != len(call.Args) || len(call.Args) > 1 || e.ll[in.T[0]] != "ptr" {
		e.refuse("cb-new-form")
	}
	capV := "0"
	if len(call.Args) == 1 {
		if a := call.Args[0]; a.Name.Name != "capacity" || a.KeyExpr != nil || a.From || a.Mutable {
			e.refuse("cb-new-arg")
		}
		c, ct := e.plain(in.Args[0].V)
		if c.ty != "i64" || ct == nil {
			e.refuse("cb-new-capacity-%s", c.ty)
		}
		capV = c.reg
	}
	e.store(in.T[0], e.l.callbackNewV(ti.Callback, capV))
}

// runtimeExternal: in a runtime unit, a body-less `is external` function
// of the unit bound to a runtime symbol, of words, Booleans, binary64
// reals and raw addresses only (no counted value crosses it).
func (e *oirEmitter) runtimeExternal(fd *parse.FunctionDecl, sym *check.Symbol, ent funcEntry) bool {
	if !e.l.cr.RuntimeUnit || !fd.IsExternal || fd.Body != nil || fd.IntrinsicName != "" || fd.IsSeparate || ent.mangled == "" ||
		ent.intrinsicName != "" || ent.gatewayIntrinsic || sym == nil || sym.Type == nil || len(sym.Type.Returns) > 1 || mentionsTypeParamFn(sym.Type) {
		return false
	}
	plain := func(ti *check.TypeInfo) bool {
		if ti == nil || e.countedTI(ti) {
			return false
		}
		switch e.llOf(ti) {
		case "i1", "i8", "i64", "double", "ptr":
			return true
		}
		return false
	}
	for i, pt := range sym.Type.Params {
		if !plain(pt) || (i < len(fd.Params) && fd.Params[i].Mutable) {
			return false
		}
	}
	return len(sym.Type.Returns) == 0 || plain(sym.Type.Returns[0])
}

// externalCarried: a call of a runtime-served external (bodyless,
// `is external`, not an intrinsic, a gateway or a universe stub) of
// another unit, whose parameters and result are all values the emitter
// carries, none Releasable, no parameter `mutable` (externalCallOf's
// conditions, the representation test the emitter's own).
func (e *oirEmitter) externalCarried(x *parse.CallExpr) (*parse.FunctionDecl, funcEntry, bool) {
	l := e.l
	picked := l.cr.Overload[x]
	if l.cr.RuntimeUnit || picked == nil || picked.Kind != check.SymFunction || l.cr.MethodOverload[x] != nil {
		return e.extNo(x, 1)
	}
	switch fn := x.Func.(type) {
	case *parse.IdentExpr:
	case *parse.MemberExpr:
		id, ok := fn.Object.(*parse.IdentExpr)
		if !ok {
			return e.extNo(x, 2)
		}
		if ps := l.cr.Refs[id]; ps == nil || ps.Kind != check.SymPackage {
			return e.extNo(x, 3)
		}
	default:
		return e.extNo(x, 4)
	}
	if _, io := check.IoCallee(x, l.cr); io {
		return e.extNo(x, 5)
	}
	fd, ok := picked.Decl.(*parse.FunctionDecl)
	if !ok || fd == nil || !fd.IsExternal || fd.Body != nil || fd.IntrinsicName != "" || fd.Gateway != "" || fd.IsSeparate ||
		universeStub(fd) || len(x.Args) != len(fd.Params) {
		return e.extNo(x, 6)
	}
	// (the unit's own external too: it has no body here, the runtime
	// serves it under the name it links by)
	ent, ok := l.funcByDecl[fd]
	if !ok && l.cr.Symbols[fd] != nil && strings.HasPrefix(externSymName(fd), "brava_rt_") {
		// A generic body instantiated here can call its own package's
		// internal runtime bindings. Reuse the declaration under the
		// runtime symbol even though it was not exported to this unit.
		if ext := l.foreignExtern(); ext != nil {
			ent, ok = l.foreignFnEntry(*ext, fd)
		}
	}
	if !ok {
		// a used package's external not yet registered here (an
		// overloaded one, `Hash.sha_256`): by the symbol that package
		// links it under (foreignFnEntry)
		// Only one the consumer's registrations know (knownFuncs, the old
		// path's own lookup) is defined by its package's object; any
		// other is the old path's E_LOWER.
		served := false
		for _, kf := range l.knownFuncs {
			if kf.overloadDecl == fd && kf.mangled != "" {
				served = true // (registered for the old path's call too)
				break
			}
		}
		for _, ext := range l.externs {
			if served && ext.CR != nil && ext.CR != l.cr && ext.CR.Symbols[fd] != nil {
				if ent, ok = l.foreignFnEntry(ext, fd); ok {
					e.declareExtern(ent, ext.CR.Symbols[fd])
				}
				break
			}
		}
	}
	if !ok || ent.intrinsicName != "" || ent.gatewayIntrinsic || ent.mangled == "" {
		return e.extNo(x, 7)
	}
	sym := l.symOf(fd)
	if sym == nil || sym.Type == nil || sym.Type.Kind != check.TkFunc || mentionsTypeParamFn(sym.Type) ||
		len(sym.Type.Params) != len(fd.Params) {
		return e.extNo(x, 8)
	}
	carried := func(ti *check.TypeInfo) bool {
		if ti == nil || e.llOf(ti) == "" || check.IsBounded(ti) || hasTypeParam(ti) {
			return false
		}
		if externSymName(fd) == "brava_rt_scope_keep_link_workers" && l.taskScopeType(ti) {
			// This runtime operation borrows the scope. The owning
			// binding still releases it through the usual cleanup.
			return true
		}
		return ti.Kind != check.TkClass || !l.implementsReleasable(ti)
	}
	for i, a := range x.Args {
		if a.Name.Name != "" || a.From || a.KeyExpr != nil || a.Mutable || fd.Params[i].Mutable || !carried(sym.Type.Params[i]) {
			return e.extNo(x, 9)
		}
	}
	for _, r := range sym.Type.Returns {
		if !carried(r) {
			return e.extNo(x, 10)
		}
	}
	return fd, ent, true
}

// slotWord: a value of LLVM type ll travels in a generic layout's uniform
// pointer slot as its bits (coerce): a word of at most 64 bits or a
// binary64 real (lowerMember's coerce, bit-preserving); an i128 is boxed
// there instead and is not carried.
func slotWord(ll string) bool {
	return (isIntType(ll) && ll != "i128") || ll == "double"
}

// clauseCall is a call in a contract clause of a function of the unit (or
// of the consumed package whose instance is lowered here) with a scalar
// result: the callee borrows the clause's values (D-RC-12) and its result
// owns nothing, so the clause still owns nothing (R-11-REQUIRE-2). A
// generic callee is called through its instance (finding #977).
func (e *oirEmitter) clauseCall(c *parse.CallExpr) (value, *check.TypeInfo, bool) {
	l := e.l
	if _, ok := c.Func.(*parse.IdentExpr); !ok {
		return value{}, nil, false
	}
	sym := l.calleeSymOf(c)
	if sym == nil || sym.Kind != check.SymFunction || sym.Type == nil || e.nestedFn(sym) != nil {
		return value{}, nil, false
	}
	fd, ok := sym.Decl.(*parse.FunctionDecl)
	if !ok || l.oirBuilder().Enclosing(fd) != nil {
		return value{}, nil, false
	}
	ent, ok := l.funcByDecl[fd]
	if !ok && l.foreignInstCR != nil && l.cr.Symbols[fd] != nil {
		if ext := l.foreignExtern(); ext != nil {
			ent, ok = l.foreignFnEntry(*ext, fd)
		}
	}
	foreign := false
	if ok && !l.oirAuto.unit[fd] && l.foreignInstCR == nil {
		// a consumed package's Brava function (plainForeignCall's or
		// foreignGenericCallee's predicate): called like any, its
		// arguments borrowed
		// (the checker records no overload for a clause's call: the
		// predicates' own conditions on the declaration)
		// (not inside a generic instance: the clause's operands are typed
		// by the generic body, no instance of the callee follows from them)
		foreign = fd.Body != nil && !fd.IsExternal && fd.IntrinsicName == "" && fd.Gateway == "" && !universeStub(fd) &&
			fd.Ctor == nil && l.cr.Symbols[fd] == nil && l.instSubst == nil
	}
	if !ok || (!l.oirAuto.unit[fd] && l.foreignInstCR == nil && !foreign) || l.sretEligible(fd) || l.tupEligible(fd) || functionYields(fd) ||
		fd.IntrinsicName != "" || fd.IsExternal || fd.IsSeparate || fd.Body == nil ||
		len(sym.Type.Params) != len(c.Args) || len(fd.Params) != len(c.Args) || len(sym.Type.Returns) != 1 {
		return value{}, nil, false
	}
	for i, a := range c.Args {
		if a.Mutable || fd.Params[i].Mutable || (a.Name.Name != "" && fd.Params[i].Name.Name != a.Name.Name) {
			return value{}, nil, false
		}
	}
	mangled := ent.mangled
	ptypes := sym.Type.Params
	retTI := sym.Type.Returns[0]
	if mentionsTypeParamFn(sym.Type) || len(genericParamNamesIn(l.cr, fd, l.instOrigParam)) > 0 {
		var argExprs []parse.Expr
		for _, a := range c.Args {
			argExprs = append(argExprs, a.Value)
		}
		name, subst, ok := l.instantiateCall(fd, ent.mangled, argExprs, c)
		if !ok {
			return value{}, nil, false
		}
		mangled = name
		ptypes = make([]*check.TypeInfo, len(sym.Type.Params))
		for i, p := range sym.Type.Params {
			ptypes[i] = l.substInstance(substTypeParams(p, subst), subst, 0)
			if mentionsTypeParam(ptypes[i]) {
				return value{}, nil, false
			}
		}
		retTI = l.substInstance(substTypeParams(retTI, subst), subst, 0)
		if mentionsTypeParam(retTI) {
			return value{}, nil, false
		}
	} else if (l.foreignInstCR != nil || foreign) && !l.oirAuto.unit[fd] {
		l.declareForeignFn(fd, ent)
	}
	retTI = l.builtinCollection(retTI)
	rt := ir.LLVMType(retTI)
	owned := false
	if rt == "ptr" && e.clauseTemps != nil && concreteTI(retTI) && e.llOf(retTI) == "ptr" {
		// a counted result (`contains(pallet_items(db, pid), target)`,
		// `flat_map(suspicious_window(log, e))`): owned by the clause, a
		// temporary dropped once the clause is evaluated (clauseTemps;
		// #1270)
		owned = true
	} else if rt != "i64" && rt != "i1" && rt != "double" && rt != "i128" {
		return value{}, nil, false
	}
	var args []string
	for i, a := range c.Args {
		pt := l.builtinCollection(ptypes[i])
		v, vt := e.clause(a.Value)
		ll := e.llOf(pt)
		if ll == "" || ll != ir.LLVMType(pt) {
			e.refuse("clause-call-param-%s", typeName(pt))
		}
		x := e.fit(v, vt, pt, ll)
		args = append(args, ll+" "+x.reg)
	}
	// a raise of the call gives back what the clause holds: the
	// temporaries it made so far and the query step's result (qOwn)
	end := e.clauseCallCleanup()
	r := e.reg()
	e.emit("%s = call %s %s(%s)", r, rt, mangled, strings.Join(args, ", "))
	end()
	if owned {
		*e.clauseTemps = append(*e.clauseTemps, clauseTemp{value{reg: r, ty: rt}, retTI})
	}
	return value{reg: r, ty: rt}, retTI, true
}

// clauseGroup is a construction `T(f = v, ...)` of a counted group in a
// clause whose every field is named and given a scalar that fits it
// statically (a literal, an enumeration member) or another such
// construction (`Nest(inner = Pair(first = 1, second = 2), tag = 1)`):
// a new object, which nothing it reads can make raise. The outermost
// object (top) is the clause's temporary (clauseTemps), dropped once the
// clause is evaluated; a nested one moves into its field. Without a
// temporaries list (a contract clause, which owns nothing) it is not
// carried.
func (e *oirEmitter) clauseGroup(c *parse.CallExpr, top bool) (value, *check.TypeInfo, bool) {
	l := e.l
	if e.clauseTemps == nil || c.CtorTemplate {
		return value{}, nil, false
	}
	sym := l.calleeSymOf(c)
	if sym == nil || sym.Kind != check.SymType || sym.Type == nil || sym.Type.Kind != check.TkGroup || hasTypeParam(sym.Type) {
		return value{}, nil, false
	}
	ti := sym.Type
	gl, ok := l.layoutForTypeInfo(ti)
	if !ok || !gl.counted || gl.inlineCaps != nil || len(c.Args) != len(gl.fieldNames) {
		return value{}, nil, false
	}
	vals := make([]value, len(gl.fieldNames))
	seen := make([]bool, len(gl.fieldNames))
	for _, a := range c.Args {
		if a.KeyExpr != nil || a.From || a.Mutable || a.Name.Name == "" || a.Value == nil {
			return value{}, nil, false
		}
		j, found := gl.fieldIndex(a.Name.Name)
		if !found || seen[j] {
			return value{}, nil, false
		}
		seen[j] = true
		ft := e.fieldTI(ti, a.Name.Name)
		if ft == nil {
			return value{}, nil, false
		}
		if inner, isCall := a.Value.(*parse.CallExpr); isCall && ft.Kind == check.TkGroup {
			v, vt, ok := e.clauseGroup(inner, false)
			if !ok || !e.sameObjectType(vt, ft) || gl.fieldTypes[j] != "ptr" {
				return value{}, nil, false
			}
			vals[j] = v
			continue
		}
		slot := gl.fieldTypes[j]
		if slot != "i64" && slot != "i1" && slot != "i8" && slot != "i32" {
			return value{}, nil, false
		}
		switch x := a.Value.(type) {
		case *parse.IntLiteral:
			n, err := strconv.ParseInt(normaliseIntLiteral(x.Text), 10, 64)
			lo, hi, ok := boundsOf(ft)
			if err != nil || !ok || n < lo || n > hi || check.IsWord(ft) {
				return value{}, nil, false
			}
			vals[j] = value{reg: strconv.FormatInt(n, 10), ty: slot}
		case *parse.BoolLit:
			if ft.Kind != check.TkBoolean {
				return value{}, nil, false
			}
			vals[j] = vFalse
			if x.Val {
				vals[j] = vTrue
			}
		case *parse.IdentExpr:
			v, vt := e.clause(x)
			if vt == nil || vt.Kind != check.TkEnum || ft.Kind != check.TkEnum || check.DisplayName(l.cr, vt) != check.DisplayName(l.cr, ft) || v.ty != slot || strings.HasPrefix(v.reg, "%") {
				return value{}, nil, false
			}
			vals[j] = v
		default:
			return value{}, nil, false
		}
	}
	for j, v := range vals {
		if v.ty != gl.fieldTypes[j] {
			return value{}, nil, false
		}
	}
	obj := l.allocObject(gl)
	for j, v := range vals {
		l.storeField(gl, l.fieldGEP(gl, obj, j), j, v.reg)
	}
	r := value{reg: obj, ty: "ptr"}
	if top {
		*e.clauseTemps = append(*e.clauseTemps, clauseTemp{r, ti})
	}
	return r, ti, true
}

// clauseList is a List literal `List(a, b, ...)` of scalars or Strings in
// a query step's element-bound argument (`flat_map(List(it, it + 1))`):
// a new List of the literal's type, the clause's temporary (clauseTemps,
// dropped once read). An element whose value may lie outside the
// element type is checked (RangeOverflow, R-02-SUBTYPE_ASSIGN-4); on that
// raise the List and what the step holds are given back.
func (e *oirEmitter) clauseCollectionLiteral(c *parse.CallExpr, elemHint *check.TypeInfo) (value, *check.TypeInfo, bool) {
	l := e.l
	id, ok := c.Func.(*parse.IdentExpr)
	if !ok || id.Name.Name != "List" && id.Name.Name != "Set" || e.clauseTemps == nil {
		return value{}, nil, false
	}
	if sym := l.cr.Refs[id]; sym != nil && sym.Decl != nil {
		return value{}, nil, false
	}
	kind := check.TkSequence
	if id.Name.Name == "Set" {
		kind = check.TkSet
	}
	ti := e.exprTI(c)
	if ti == nil || ti.Kind == kind && setElemType(ti) == nil {
		// (a literal the checker left untyped or typed with no element,
		// its first element the step's element: a List of the element's
		// type, flat_map's)
		if elemHint == nil && len(c.Args) > 0 && e.qElem != nil && !e.qElem.kv {
			if fid, ok := c.Args[0].Value.(*parse.IdentExpr); ok && (fid.Name.Name == e.qElem.name || fid.Name.Name == "it") {
				elemHint = e.qElem.ti
			}
		}
		if elemHint != nil {
			ti = &check.TypeInfo{Kind: kind, Elem: elemHint, Params: []*check.TypeInfo{elemHint}}
		}
	}
	if ti == nil || ti.Kind != kind || check.IsBounded(ti) || !concreteTI(setElemType(ti)) {
		return value{}, nil, false
	}
	et := setElemType(ti)
	ell := e.llOf(et)
	str := seqByContent(et) // a List element (a String) by content
	if !str && (ell != "i64" && ell != "i1" && ell != "i8" && ell != "i32" || e.countedTI(et) || check.IsWord(et)) {
		return value{}, nil, false
	}
	elements := make([]value, 0, len(c.Args))
	for _, a := range c.Args {
		if a.Name.Name != "" || a.KeyExpr != nil || a.From || a.Mutable || a.Value == nil {
			e.refuse("clause-list-arg")
		}
		v, vt := e.clause(a.Value)
		if str {
			if !seqByContent(vt) || v.ty != "ptr" {
				e.refuse("clause-list-elem")
			}
		} else {
			if !isIntType(v.ty) || v.ty == "i128" || vt == nil {
				e.refuse("clause-list-elem-%s", v.ty)
			}
			same := check.DisplayName(l.cr, vt) == check.DisplayName(l.cr, et) && !plainIntegral(vt)
			raw := v
			v = e.fit(v, vt, et, ell)
			if !same && !strings.HasPrefix(raw.reg, "%") {
				// a literal: checked statically
				if n, err := strconv.ParseInt(raw.reg, 10, 64); err == nil {
					if lo, hi, ok := boundsOf(et); ok && (n < lo || n > hi) {
						e.refuse("clause-list-literal-range")
					}
					same = true
				}
			}
			if !same {
				cleanup := e.clauseCallCleanup()
				l.emitNarrowCheck(et, value{reg: coerce(l.b, raw, "i64"), ty: "i64"}) // (the value before it is brought to the slot)
				cleanup()
			}
		}
		elements = append(elements, v)
	}
	r := e.reg()
	cleanup := e.clauseCallCleanup()
	oldCap, oldCapUsed := l.seqCap, l.seqCapUsed
	l.seqCap, l.seqCapUsed = len(elements), false
	l.emitSeqNew(r, ti)
	l.seqCap, l.seqCapUsed = oldCap, oldCapUsed
	cleanup()
	lv := value{reg: r, ty: "ptr"}
	*e.clauseTemps = append(*e.clauseTemps, clauseTemp{lv, ti})
	for _, v := range elements {
		cleanup := e.clauseCallCleanup()
		if str {
			// The clause still owns its temporary. Give the collection's
			// retained copy a separate SSA name so its move consumes only
			// that copy and the clause can release the original afterwards.
			retained := e.reg()
			e.emit("%s = getelementptr i8, ptr %s, i64 0", retained, v.reg)
			v.reg = retained
			l.dupString(v.reg)
			e.p6Own(func() { e.drop(v, et) })
		}
		switch {
		case kind == check.TkSequence:
			l.emitRTCall("void @brava_rt_seq_append(ptr %s, i64 %s)", r, slotEncode(l.b, v))
		case str:
			l.ensureExtern("@brava_rt_set_add_inplace_seq")
			l.emitRTCall("void @brava_rt_set_add_inplace_seq(ptr %s, ptr %s)", r, v.reg)
		default:
			l.ensureExtern("@brava_rt_set_add_inplace")
			l.emitRTCall("void @brava_rt_set_add_inplace(ptr %s, i64 %s)", r, slotEncode(l.b, v))
		}
		if str {
			e.p6OwnEnd()
		}
		cleanup()
	}
	if kind == check.TkSet {
		defer e.clauseCallCleanup()()
		l.emitAscendingOrder(r, ti)
	}
	return lv, ti, true
}

// clauseField is the field name of the object ov (of type oti) a clause
// reads, borrowed for the clause: the slot's value, when the field has a
// slot of its own type.
func (e *oirEmitter) clauseField(ov value, oti *check.TypeInfo, name string) (value, *check.TypeInfo, bool) {
	if oti == nil || (oti.Kind != check.TkGroup && oti.Kind != check.TkClass) || ov.ty != "ptr" {
		return value{}, nil, false
	}
	gl, ok := e.l.layoutForTypeInfo(oti)
	ft := e.fieldTI(oti, name)
	i, found := gl.fieldIndex(name)
	if ok && found && ft != nil && gl.inlineCap(i) != 0 && gl.fieldTypes[i] == "ptr" && e.llOf(ft) == "ptr" {
		// an inline bounded field (findings #839, #861): its slot points at
		// the block, which holds the value in place; a clause owns nothing,
		// so it reads the block itself, as a borrow does (lowerMember)
		fp := e.l.fieldGEP(gl, ov.reg, i)
		r := e.reg()
		e.l.b.EmitLoad(ir.Load{Dst: r, Ty: "ptr", Addr: fp})
		return value{reg: e.l.inlineSlotRead(gl.inlineCap(i), r, true), ty: "ptr"}, ft, true
	}
	if !ok || !found || ft == nil || gl.inlineCap(i) != 0 || gl.fieldTypes[i] != e.llOf(ft) {
		return value{}, nil, false
	}
	fp := e.l.fieldGEP(gl, ov.reg, i)
	r := e.l.loadField(gl, fp, i, ft)
	return value{reg: r, ty: gl.fieldTypes[i]}, ft, true
}

// clauseConvert is `T(x)` in a clause, T an integer range or a word type
// carried in the 64-bit word and x an integer: x checked against T's
// bounds (RangeOverflow), as the convert instruction does.
func (e *oirEmitter) clauseConvert(c *parse.CallExpr) (value, *check.TypeInfo, bool) {
	if len(c.Args) != 1 || c.Args[0].Name.Name != "" {
		return value{}, nil, false
	}
	sym := e.l.calleeSymOf(c)
	if sym == nil || sym.Kind != check.SymType || sym.Type == nil {
		return value{}, nil, false
	}
	ti := sym.Type
	if ti.Kind == check.TkDecimal {
		// `Money(1_000_000.0)` of a literal: its exact scaled immediate
		// (tryDeltaLiteralConvert, as convert takes it), range-checked at
		// compile time
		if v, ok := e.l.tryDeltaLiteralConvert(c.Args[0].Value, ti); ok {
			return v, ti, true
		}
		return value{}, nil, false
	}
	if ti.Kind == check.TkByte && e.llOf(ti) == "i8" && !e.l.isWordExpr(c.Args[0].Value) && !e.l.isWideTyped(c.Args[0].Value) && !e.l.isWideInt(c.Args[0].Value) {
		// `Byte(100)`: an integer checked against 0..255 and carried in
		// its byte (lowerTypeConversion's Byte arm)
		v, vt := e.clause(c.Args[0].Value)
		if v.ty != "i64" || vt == nil || (vt.Kind != check.TkRange && vt.Kind != check.TkIntegral && vt.Kind != check.TkCountable) {
			e.refuse("clause-convert-%s", v.ty)
		}
		e.l.emitBoundCheck(v.reg, 0, 255, "RangeOverflow")
		r := e.reg()
		e.emit("%s = trunc i64 %s to i8", r, v.reg)
		return value{reg: r, ty: "i8"}, ti, true
	}
	if (ti.Kind != check.TkRange && ti.Kind != check.TkIntegral) || e.llOf(ti) != "i64" || check.IsWide(ti) {
		return value{}, nil, false
	}
	if e.l.isWordExpr(c.Args[0].Value) || e.l.isWideTyped(c.Args[0].Value) || e.l.isWideInt(c.Args[0].Value) {
		return value{}, nil, false
	}
	v, vt := e.clause(c.Args[0].Value)
	if v.ty != "i64" || vt == nil || (vt.Kind != check.TkRange && vt.Kind != check.TkIntegral && vt.Kind != check.TkCountable) {
		e.refuse("clause-convert-%s", v.ty)
	}
	if lo, hi, ok := boundsOf(ti); ok {
		e.l.emitBoundCheck(v.reg, lo, hi, "RangeOverflow")
	}
	return v, ti, true
}

// boolTIOf is ti when it is a Boolean, else nil.
func boolTIOf(ti *check.TypeInfo) *check.TypeInfo {
	if ti != nil && ti.Kind == check.TkBoolean {
		return ti
	}
	return nil
}

func (e *oirEmitter) extNo(x *parse.CallExpr, why int) (*parse.FunctionDecl, funcEntry, bool) {
	if os.Getenv("OIR_WHY") != "" {
		fmt.Fprintf(os.Stderr, "oir-why: externalCarried %s: no %d\n", calleeNameOf(x), why)
	}
	return nil, funcEntry{}, false
}

// foreignGenericCall calls a consumed package's generic function: its
// instance over the call's concrete types (instantiateCall), lowered in
// this module; an erased call is refused.
func (e *oirEmitter) foreignGenericCall(in *oir.Instr, call *parse.CallExpr, fd *parse.FunctionDecl, fsym *check.Symbol) {
	l := e.l
	// a consumed package's generic function: its instance over the
	// call's concrete types (instantiateCall), lowered in this
	// module; an erased call is refused
	var argExprs []parse.Expr
	for _, a := range call.Args {
		argExprs = append(argExprs, a.Value)
	}
	ent := l.funcByDecl[fd]
	name, subst, ok := l.instantiateCall(fd, ent.mangled, argExprs, call)
	if !ok {
		e.refuse("callee-foreign-generic")
	}
	ptypes := make([]*check.TypeInfo, len(fsym.Type.Params))
	for i, p := range fsym.Type.Params {
		ptypes[i] = l.substSig(p, subst)
		if sigOpen(ptypes[i]) {
			e.refuse("callee-generic-param")
		}
	}
	var retTI *check.TypeInfo = &check.TypeInfo{Kind: check.TkUnit}
	switch len(fsym.Type.Returns) {
	case 0:
	case 1:
		if functionYields(fd) {
			retTI = returnType(l.cr, fd) // a generator's stream
			break
		}
		retTI = l.substSig(fsym.Type.Returns[0], subst)
		if sigOpen(retTI) {
			e.refuse("callee-generic-result")
		}
	default:
		if !functionYields(fd) {
			e.refuse("callee-generic-results")
		}
		retTI = returnType(l.cr, fd) // a tuple generator's stream of packs
	}
	e.emitCall(in, call, fd, ptypes, retTI, name, fsym, in.Pos)
}

// declareExtern declares another unit's function this module calls by
// the symbol it links under (declareForeignFn's form, outside an
// instance too), once.
func (e *oirEmitter) declareExtern(ent funcEntry, sym *check.Symbol) {
	l := e.l
	if l.declaredExterns[ent.mangled] || sym == nil || sym.Type == nil {
		return
	}
	for _, f := range l.b.Mod.Funcs {
		if f.Name == ent.mangled {
			return
		}
	}
	var ps []string
	fd, _ := sym.Decl.(*parse.FunctionDecl)
	for i, pt := range sym.Type.Params {
		if fd != nil && i < len(fd.Params) && fd.Params[i].Mutable {
			ps = append(ps, "ptr")
		} else {
			ps = append(ps, ir.LLVMType(pt))
		}
	}
	rt := "void"
	switch len(sym.Type.Returns) {
	case 0:
	case 1:
		rt = ir.LLVMType(sym.Type.Returns[0])
	default:
		rt = "ptr"
	}
	l.addExtern(rt + " " + ent.mangled + "(" + strings.Join(ps, ", ") + ")")
	l.declaredExterns[ent.mangled] = true
}

// unsignedNarrow: ti's narrow storage holds a nonnegative value (an
// enumeration's ordinal, a Byte, a code point), so widening it to the
// word is a zero extension.
func unsignedNarrow(ti *check.TypeInfo) bool {
	return ti != nil && (ti.Kind == check.TkEnum || ti.Kind == check.TkByte || ti.Kind == check.TkChar)
}

// wordLiteralOperand is an integer literal inside the unsigned word
// (`0x8000_0000_0000_0000`), which the OIR carries at 128 bits, as its
// word's bit pattern; any other value as it is.
func wordLiteralOperand(v value, c parse.Expr) value {
	lit, ok := c.(*parse.IntLiteral)
	if !ok || v.ty != "i128" {
		return v
	}
	n, ok := new(big.Int).SetString(strings.ReplaceAll(lit.Text, "_", ""), 0)
	if !ok || n.IsInt64() || !n.IsUint64() {
		return v // (a literal on the word, or a delta's scaled immediate, as it is)
	}
	return value{reg: fmt.Sprint(int64(n.Uint64())), ty: "i64"}
}

// wordTI is the unsigned 64-bit word 0 .. 2**64 - 1 (Bits.Word64's
// reading): the type of word arithmetic with a literal past int64.
var wordTI = &check.TypeInfo{Kind: check.TkIntegral, HwBits: 64, HwSigned: false, WordLow: 0, WordHigh: 1<<64 - 1}

// wordLiteral: c is an integer literal inside the unsigned word past
// int64 (`0x8000_0000_0000_0000`), which reads unsigned (isWordExpr).
func wordLiteral(c parse.Expr) bool {
	lit, ok := c.(*parse.IntLiteral)
	if !ok {
		return false
	}
	n, ok := new(big.Int).SetString(strings.ReplaceAll(lit.Text, "_", ""), 0)
	return ok && !n.IsInt64() && n.IsUint64()
}

// emptyListDefault: a field default `List()` (an empty construction).
func emptyListDefault(def parse.Expr) bool {
	c, ok := def.(*parse.CallExpr)
	if !ok || len(c.Args) != 0 {
		return false
	}
	id, ok := c.Func.(*parse.IdentExpr)
	return ok && id.Name.Name == "List"
}

// staticScalarDefault is the static scalar value of a field default that
// names a package constant of literal data (check.StaticConst), looked up
// in the CheckResult that resolved the default (the declaring package's:
// a used package's group carries its own defaults), nil otherwise.
func (e *oirEmitter) staticScalarDefault(def parse.Expr) *check.StaticValue {
	l := e.l
	crs := []*check.CheckResult{l.cr}
	for _, ext := range l.externs {
		if ext.CR != nil && ext.CR != l.cr {
			crs = append(crs, ext.CR)
		}
	}
	var id *parse.IdentExpr
	switch d := def.(type) {
	case *parse.IdentExpr:
		id = d
	case *parse.MemberExpr:
		// a qualified package constant, `Image.MAX_PIXELS`, in a member
		// default: the public constant of that name of the loaded
		// package of that name (a default's package name is not in the
		// reference map; finding 2202)
		obj, ok := d.Object.(*parse.IdentExpr)
		if !ok {
			return nil
		}
		for _, ext := range l.externs {
			if ext.Pkg == nil || ext.Pkg.Name != obj.Name.Name {
				continue
			}
			for _, entry := range ext.Pkg.Public {
				cd, isConst := entry.Decl.(*parse.ConstDecl)
				if !isConst || cd.Name.Name != d.Member.Name {
					continue
				}
				owner := ext.CR
				if owner == nil {
					owner = l.cr
				}
				sv := check.StaticConstOf(owner, cd)
				if sv == nil || sv.Lit != nil || sv.Items != nil || sv.Type == nil {
					return nil
				}
				switch sv.Type.Kind {
				case check.TkByte, check.TkCountable, check.TkRange, check.TkBoolean, check.TkIntegral:
					return sv
				}
				return nil
			}
		}
		return nil
	default:
		return nil
	}
	for _, cr := range crs {
		sym := cr.Refs[id]
		if sym == nil {
			continue
		}
		cd, ok := sym.Decl.(*parse.ConstDecl)
		if !ok || sym.Kind != check.SymConstant || cr.TypeOf[cd.Init] == nil {
			return nil
		}
		sv := check.StaticConst(cr, cd)
		if sv == nil || sv.Lit != nil || sv.Items != nil || sv.Type.Kind == check.TkSequence {
			return nil
		}
		switch sv.Type.Kind {
		case check.TkByte, check.TkCountable, check.TkRange, check.TkBoolean:
			return sv
		}
		return nil
	}
	return nil
}

// staticDefaultFits: the static scalar sv is a value of the field type ft
// (a Boolean of a Boolean, an integer inside ft's bounds).
func staticDefaultFits(sv *check.StaticValue, ft *check.TypeInfo) bool {
	if sv == nil || ft == nil {
		return false
	}
	if sv.Type.Kind == check.TkBoolean || ft.Kind == check.TkBoolean {
		return sv.Type.Kind == ft.Kind
	}
	if check.IsWord(ft) || check.IsWide(ft) {
		return false
	}
	switch ft.Kind {
	case check.TkByte, check.TkCountable, check.TkRange, check.TkIntegral:
	default:
		return false
	}
	lo, hi, ok := boundsOf(ft)
	return ok && sv.Word >= lo && sv.Word <= hi
}

// gatewayIntrinsicCall is a call of a gateway `is intrinsic` binding
// (§16.9, finding #709): the old path's own lowering (lowerGatewayIntrinsic)
// on the OIR's operands, scalars or raw addresses (nothing counted crosses
// it); several results come back as one aggregate (#1092), each brought to
// its variable.
func (e *oirEmitter) gatewayIntrinsicCall(in *oir.Instr, name string, meta []string, retLL string, sym *check.Symbol) {
	l := e.l
	if sym.Type == nil || len(in.Pos) != len(sym.Type.Params) {
		e.refuse("gateway-intrinsic-form")
	}
	var args []value
	for _, p := range in.Pos {
		if p < 0 {
			e.refuse("gateway-intrinsic-arg")
		}
		v, t := e.plain(p)
		if (e.countedTI(t) && !check.IsCodePointList(check.AsList(t))) || strings.HasPrefix(v.ty, "{") {
			// (a String is lent to the intrinsic: its code points read,
			// nothing kept)
			e.refuse("gateway-intrinsic-arg-%s", typeName(t))
		}
		args = append(args, v)
	}
	v := l.lowerGatewayIntrinsic(name, meta, retLL, args)
	switch {
	case len(in.T) == 0:
	case len(in.T) == 1 && len(sym.Type.Returns) == 1:
		if v.ty == "void" {
			e.refuse("gateway-intrinsic-result")
		}
		if rt := sym.Type.Returns[0]; v.ty == "ptr" && e.ll[in.T[0]] == "i64" && rt != nil && rt.HardwareName == "Pointer" {
			// an address an intrinsic gives (`brava.mem.address_of.*`):
			// the Hardware.Pointer word that holds it (§17.21)
			v = value{reg: coerce(l.b, v, "i64"), ty: "i64"}
		}
		e.store(in.T[0], e.fit(v, sym.Type.Returns[0], e.ti[in.T[0]], e.ll[in.T[0]]))
	case len(in.T) == len(sym.Type.Returns):
		el := splitAggregate(v.ty)
		if len(el) != len(in.T) {
			e.refuse("gateway-intrinsic-results")
		}
		for i, t := range in.T {
			r := e.reg()
			e.emit("%s = extractvalue %s %s, %d", r, v.ty, v.reg, i)
			e.store(t, e.fit(value{reg: r, ty: el[i]}, sym.Type.Returns[i], e.ti[t], e.ll[t]))
		}
	default:
		e.refuse("gateway-intrinsic-results")
	}
}

// retMake is `prim:ret-make` (#1067): a return inside a `try` or `with`
// body makes its result i there, as the return itself would (oirEmitter.
// term, retSeveral): a frame value's heap copy, the fit to the result's
// type, the result's range check as a binding (R-02-ARITH-4). Each raise
// takes this instruction's edge, to the body's handler; the result is
// the consumed operand's value, which the return only returns.
func (e *oirEmitter) retMake(in *oir.Instr) {
	src, t := in.Args[0].V, in.T[0]
	rt := e.ti[t]
	if rt == nil {
		e.refuse("ret-make-untyped")
	}
	if len(e.fd.Returns) <= 1 && iterableElemType(e.l.cr, e.retTI) != nil && (e.ti[src] == nil || (e.ti[src].Kind != check.TkSequence && e.ti[src].Kind != check.TkSet)) {
		e.refuse("iterable-ret-%s", typeName(e.ti[src]))
	}
	x := e.load(src)
	if fr := e.frame[src]; fr != nil && e.escape[src].reg == "" {
		x = fr.clone(e.l) // a result leaves the frame: a heap copy
	}
	want := e.ll[t]
	if rt.Kind == check.TkRef && e.ti[src] != nil && e.ti[src].Kind != check.TkRef {
		x = e.bindStore(src, x, rt, want) // an optional result holds its payload
	} else {
		x = e.fit(x, e.ti[src], rt, want)
	}
	if len(e.fd.Returns) <= 1 {
		if (x.ty == "i64" || (x.ty == "i128" && rt.Kind == check.TkDecimal)) && !e.boundAs(src, rt) {
			e.l.emitNarrowCheck(rt, x) // the result is a binding (R-02-ARITH-4)
		}
	} else {
		if !e.packable(rt, want) {
			e.refuse("ret-several-%s", typeName(rt))
		}
		if (isIntType(x.ty) || x.ty == "i128" && rt.Kind == check.TkDecimal) && !e.boundAs(src, rt) {
			e.l.emitNarrowCheck(rt, x)
		}
	}
	if x.ty != want {
		e.refuse("ret-make-fit-%s", typeName(rt))
	}
	e.store(t, x)
}

// wordArithInWord reports integer arithmetic x on an unsigned word
// (Word64) whose word operands and result are known to lie inside the
// signed 64-bit word (`Word64(n) * 8` of an Offset n): its bits read the
// same signed and unsigned, so it is computed on the word with the
// overflow checks of any integer arithmetic, as the old path's generic
// arm computes it (lowerBinary: neither wide nor a comparison).
func (e *oirEmitter) wordArithInWord(x *parse.BinaryExpr) bool {
	l := e.l
	if _, ok := check.IsIntArith(x); !ok {
		return false
	}
	iv, ok := check.IntIntervalOf(l.cr, x)
	if !ok || !iv.FitsI64() || (l.debugMode && iv.Runtime) {
		return false
	}
	for _, o := range []parse.Expr{x.Left, x.Right} {
		if !l.isWordExpr(o) {
			continue
		}
		ov, ok := check.IntIntervalOf(l.cr, o)
		if !ok || ov.Lo.Sign() < 0 || !ov.FitsI64() {
			return false
		}
	}
	return true
}

// mapKeyIndex: the index of type it into the collection variable a is
// one key of a Map whose key type is a List (a String among them), not
// an Iterable of keys (a gather).
func (e *oirEmitter) mapKeyIndex(a int, it *check.TypeInfo) bool {
	xt := e.ti[a]
	if xt != nil && xt.Kind == check.TkRef {
		xt = xt.Elem // a narrowed `@Map`
	}
	if xt == nil || xt.Kind != check.TkCollection {
		return false
	}
	kt := check.AsList(collKeyType(xt))
	return kt != nil && kt.Kind == it.Kind && sameElemType(e.l, setElemType(kt), setElemType(it))
}

// nonSeqCarried reports a Core call on a receiver that is not a seq which
// the OIR carries by its own means: a query step in method form on a
// range value, whose receiver the builder materialises (prim:range-list).
func (e *oirEmitter) nonSeqCarried(call *parse.CallExpr, recv parse.Expr, name string) bool {
	ti := e.l.cr.TypeOf[recv]
	if _, method := call.Func.(*parse.MemberExpr); method && check.IsRangeValue(ti) {
		return oir.RangeQueryStep(name)
	}
	return false
}

// coreOrNone reports no symbol, or a Core library function's.
func coreOrNone(sym *check.Symbol) bool {
	return sym == nil || isCoreFunc(sym)
}

// ti0 is the type of the first of vs, or nil.
func (e *oirEmitter) ti0(vs []int) *check.TypeInfo {
	if len(vs) == 0 || vs[0] < 0 {
		return nil
	}
	return e.ti[vs[0]]
}

// clearSlot empties the slot of v, whose value an instruction consumed
// (a moved value's slot is cleared at the move).
func (e *oirEmitter) clearSlot(v int) {
	if sl := e.slot[v]; sl != "" && e.ll[v] == "ptr" {
		e.emit("store ptr null, ptr %s", sl)
	}
}

// p6SavedPayload reads the payload word of the panic a handler took, from
// the state its entry saved (the buffer's +0, panic_state.brava SB_VALUE).
// The saved state holds the payload's reference until the handler's record
// dies, so the word is the payload for the whole handler.
func (e *oirEmitter) p6SavedPayload(in *oir.Instr) string {
	buf := ""
	if len(in.Args) == 1 {
		buf = e.p6Buf[in.Args[0].V]
	}
	if buf == "" {
		e.refuse("p6-%s-state", in.What)
	}
	r := e.reg()
	e.l.b.EmitLoad(ir.Load{Dst: r, Ty: "ptr", Addr: buf, Align: pAl8})
	return r
}

// pkgQualified is the package a member call's qualifier names (`Pkg.f`),
// or "" (a method-form receiver).
func (e *oirEmitter) pkgQualified(m *parse.MemberExpr) string {
	if id, ok := m.Object.(*parse.IdentExpr); ok {
		if ps := e.l.cr.Refs[id]; ps != nil && ps.Kind == check.SymPackage {
			return id.Name.Name
		}
	}
	return ""
}

// wordElems reports an element type held in its word, uncounted: an
// integer range or Integral (not a word or 128-bit type).
func (e *oirEmitter) wordElems(el *check.TypeInfo) bool {
	if el == nil || e.countedTI(el) || check.IsWord(el) {
		return false
	}
	return e.llOf(el) == "i64" && (el.Kind == check.TkRange || el.Kind == check.TkIntegral || el.Kind == check.TkCountable)
}

// recheckedList is a new List of type lt holding the word elements of the
// List xs, each checked against lt's element type (the binding's
// RangeOverflow, R-02-ARITH-4); xs is only read; a raise gives the new
// List back (p6Own).
func (e *oirEmitter) recheckedList(xs value, lt *check.TypeInfo) value {
	l := e.l
	el := setElemType(lt)
	r := e.reg()
	l.emitSeqNew(r, lt)
	nv := value{reg: r, ty: "ptr"}
	n := e.l.seqCount(xs.reg)
	iSlot := e.reg()
	e.emit("%s = alloca i64", iSlot)
	e.emit("store i64 0, ptr %s", iSlot)
	head, body, done := l.b.FreshLabel("rl.head"), l.b.FreshLabel("rl.body"), l.b.FreshLabel("rl.done")
	e.emit("br label %%%s", head)
	l.b.StartBlock(head)
	i := e.reg()
	e.l.b.EmitLoad(ir.Load{Dst: i, Ty: "i64", Addr: iSlot})
	more := e.reg()
	e.emit("%s = icmp slt i64 %s, %s", more, i, n)
	e.emit("br i1 %s, label %%%s, label %%%s", more, body, done)
	l.b.StartBlock(body)
	v := e.l.seqAt(xs.reg, i)
	e.p6Own(func() { e.drop(nv, lt) })
	l.emitNarrowCheck(el, value{reg: v, ty: "i64"})
	l.emitRTCall("void @brava_rt_seq_append(ptr %s, i64 %s)", r, v)
	e.p6OwnEnd()
	ni := e.reg()
	e.emit("%s = add i64 %s, 1", ni, i)
	e.emit("store i64 %s, ptr %s", ni, iSlot)
	e.emit("br label %%%s", head)
	l.b.StartBlock(done)
	return nv
}

// mergeResolveCall: `merge(a, b, resolve = f)` (R-17-MAP-4), the
// resolver named by its parameter.
func mergeResolveCall(call *parse.CallExpr) bool {
	if calleeNameOf(call) != "merge" || len(call.Args) != 3 {
		return false
	}
	for i, a := range call.Args {
		if a.KeyExpr != nil || a.From || a.Mutable || (a.Name.Name != "" && (i != 2 || a.Name.Name != "resolve")) {
			return false
		}
	}
	return true
}

// mapMergeResolve is `merge(a, b, resolve = f)` of Maps whose values are
// not Releasable (R-17-MAP-4; lowerMapMergeResolve's form on the OIR's
// operands): every key of a and b, a key in both bound to f(key,
// value_in_a, value_in_b). Both Maps and f are borrowed; the result is
// owned (D-RC-12). `a = merge(a, b, resolve = f)` with a dead after it
// updates a in place when a is its value's sole holder (D-RC-4,
// R-00-MUTABLE-18, findings #2271, #2291): each pair of b is put into a,
// the resolved value for a key a holds, b's value for one it does not; a
// panic of f leaves a half-updated, and a is dead after it
// (R-00-MUTABLE-20). Otherwise the plain merge's new Map
// (lowerSetMapCombiner, its own references) is updated in place with each
// resolved value, and a raise of f drops it (p6Own). Counted or boxed
// values are refused: the resolved value replacing b's would need b's
// reference given back.
func (e *oirEmitter) mapMergeResolve(b *oir.Block, ii int, in *oir.Instr, call *parse.CallExpr) {
	l := e.l
	if !mergeResolveCall(call) {
		e.refuse("merge-resolve-form")
	}
	ct, bt, ft := e.ti[in.Pos[0]], e.ti[in.Pos[1]], e.ti[in.Pos[2]]
	if ct == nil || bt == nil || ft == nil || ct.Kind != check.TkCollection || bt.Kind != check.TkCollection || check.IsBounded(ct) ||
		e.llOf(ct) != "ptr" || e.ll[in.Pos[1]] != "ptr" || e.frame[in.Pos[0]] != nil || e.frame[in.Pos[1]] != nil ||
		ft.Kind != check.TkFunc || len(ft.Params) != 3 || len(ft.Returns) != 1 || e.ll[in.T[0]] != "ptr" {
		e.refuse("merge-resolve-%s", typeName(ct))
	}
	if _, isRel := l.mapValueRelease(ct); isRel {
		e.refuse("merge-resolve-releasable")
	}
	kt, vt := collOrderKeyType(ct), collValueType(ct)
	strKey := seqByContent(kt) // a List key (a String) by content
	if kt == nil || vt == nil || e.countedTI(vt) || isBoxedElem(vt) || e.llOf(vt) == "" || e.llOf(vt) == "ptr" {
		e.refuse("merge-resolve-elem")
	}
	// a key that holds a reference (a group, a List, a boxed wide value):
	// the slot's own dup by the Map's record (seq_dup_slot, which the
	// put's drop of a key already there undoes)
	ownedKey := !strKey && (e.countedTI(kt) || isBoxedElem(kt))
	bm := e.load(in.Pos[1])
	clo := e.load(in.Pos[2])
	vTy := ir.LLVMType(vt)
	build := func(a value, inPlace bool) value {
		r := a
		if !inPlace {
			var ok bool
			r, ok = l.lowerSetMapCombiner(call, "merge", []value{a, bm})
			if !ok || r.ty != "ptr" {
				e.refuse("merge-resolve-kind")
			}
			e.p6Own(func() { e.drop(r, ct) })
		}
		// put moves the pair's key into r: a String key its own
		// reference (the kernel gives it back, the key being there), P8
		put := func(kRaw string, v value) {
			kp := rawKeyValue(l.b, ct, kRaw)
			switch {
			case strKey:
				l.dupString(coerce(l.b, kp, "ptr"))
			case ownedKey:
				l.emitRTCall("void @brava_rt_seq_dup_slot(ptr %s, i64 0, i64 %s)", coerce(l.b, r, "ptr"), kRaw)
			}
			l.emitCollPutRaw(ct, r, kp, v, true)
		}
		l.emitPairLoop(bm.reg, func(kRaw, vbRaw string) {
			kv := rawKeyValue(l.b, ct, kRaw)
			// (in place, a's value at a key of b is still its own: b's
			// keys are distinct and each is put once)
			pres, vaRaw := l.emitMapLookupRaw(ct, a.reg, kv)
			resolveAt := func() {
				kArg := slotDecode(l.b, kRaw, ir.LLVMType(kt))
				va := slotDecode(l.b, vaRaw, vTy)
				vb := slotDecode(l.b, vbRaw, vTy)
				// the resolver is a function value: its Integral slots use
				// the 128-bit function-type ABI (fnABIType, #721)
				widen := func(v value, t *check.TypeInfo) value {
					if fnABIType(t) == "i128" && v.ty != "i128" {
						return value{reg: l.liftI128(v, false), ty: "i128"}
					}
					return v
				}
				cargs := []value{widen(kArg, kt), widen(va, vt), widen(vb, vt)}
				var res value
				if fnABIType(vt) == "i128" && vTy != "i128" {
					res = l.narrowWideTo(l.callClosure(clo.reg, "i128", cargs).reg, vt)
				} else {
					res = l.callClosure(clo.reg, vTy, cargs)
				}
				put(kRaw, res)
			}
			if !inPlace {
				l.emitIf(pres, resolveAt)
				return
			}
			l.emitIf(pres, resolveAt)
			absent := l.b.FreshReg()
			l.b.Emit("%s = xor i1 %s, true", absent, pres)
			l.emitIf(absent, func() { put(kRaw, slotDecode(l.b, vbRaw, vTy)) })
		})
		if !inPlace {
			e.p6OwnEnd()
		}
		return r
	}
	e.rebindUpdate(b, ii, in, in.Pos[0], ct, build)
}

// qualifiedListUpdate names the List updates whose package-qualified
// spelling (`Collections.append(xs, v)`) the emitter lowers as the bare
// compiler-provided operation (R-12-PROVIDED-1).
var qualifiedListUpdate = map[string]bool{"append": true, "prepend": true, "contains": true}

// qualifiedCombiner names the combinations of two collections whose
// package-qualified spelling (`Collections.intersect(sa, sb)`) the emitter
// lowers as the bare compiler-provided operation (R-12-PROVIDED-1).
var qualifiedCombiner = map[string]bool{"merge": true, "intersect": true, "difference": true}

// fromTextCall: `Discrete.from_text(s, to = T)` (§17.6), the type
// argument named by its parameter.
func fromTextCall(l *lowerer, call *parse.CallExpr) bool {
	if calleeNameOf(call) != "from_text" || len(call.Args) != 2 || !isDiscreteCallee(l, call) {
		return false
	}
	a0, a1 := call.Args[0], call.Args[1]
	return a0.Name.Name == "" && a0.KeyExpr == nil && !a0.Mutable && a1.KeyExpr == nil && !a1.Mutable && (a1.Name.Name == "" || a1.Name.Name == "to")
}

// contractCallee resolves, inside a generic instance, a call of a
// contract function (`Vehicles.name(v)`, v: T: Vehicle) to the concrete
// type's own function: among the package's same-named functions, the one
// whose first parameter is the operand's concrete type (monomorphisation:
// a direct call, no dispatch; finding #1282). nil when none is unique.
func (e *oirEmitter) contractCallee(call *parse.CallExpr, pos []int, ref *check.Symbol) *check.Symbol {
	if len(pos) == 0 || pos[0] < 0 || e.ti[pos[0]] == nil {
		return nil
	}
	var cands []*check.Symbol
	switch fn := call.Func.(type) {
	case *parse.MemberExpr:
		id, ok := fn.Object.(*parse.IdentExpr)
		if !ok {
			return nil
		}
		ps := e.l.cr.Refs[id]
		if ps == nil || ps.Kind != check.SymPackage || ps.Members == nil {
			return nil
		}
		cands = ps.Members.Symbols[fn.Member.Name]
	case *parse.IdentExpr:
		if ref == nil || ref.Scope == nil {
			return nil
		}
		cands = ref.Scope.Symbols[ref.Name]
	default:
		return nil
	}
	var found *check.Symbol
	for _, c := range cands {
		if c == nil || c.Kind != check.SymFunction || c.Type == nil || len(c.Type.Params) == 0 || !e.sameClass(c.Type.Params[0], e.ti[pos[0]]) {
			continue
		}
		if found != nil {
			return nil
		}
		found = c
	}
	return found
}

// sameClass: a (a consumed package's own TypeInfo of a class) is the class
// of the operand type b: the unit that consumes a package holds its own
// TypeInfo of each class, so classes match by their declared name, b
// being the running generic instance's type argument.
func (e *oirEmitter) sameClass(a, b *check.TypeInfo) bool {
	if a == b {
		return true
	}
	return a != nil && b != nil && a.Kind == check.TkClass && b.Kind == check.TkClass &&
		a.ClassName != "" && a.ClassName == b.ClassName
}

// isContractFn: sym is a contract's function declaration (bodiless, inside
// a contract), read in a generic instance where the call goes to the
// concrete type's own function (finding #1282).
func (e *oirEmitter) isContractFn(sym *check.Symbol) bool {
	if e.l.instSubst == nil || sym == nil || sym.Kind != check.SymFunction || sym.Scope == nil {
		return false
	}
	fd, ok := sym.Decl.(*parse.FunctionDecl)
	if !ok || fd.Body != nil {
		return false
	}
	for _, c := range sym.Scope.Symbols[sym.Name] {
		if cf, ok := c.Decl.(*parse.FunctionDecl); ok && cf.Body != nil {
			return true
		}
	}
	return false
}

// doublingV is the product `(2.0 * a) * b` (LR11, oir.doublingOperands) on
// the values of a and b: `a * (b + b)` in a proven unit, where no check
// sits on the intermediate `2.0 * a`; both round the real product 2ab once.
// A unit that checks its intermediates (floatOpChecks) computes the product
// as written, so the check on `2.0 * a` still runs.
func (e *oirEmitter) doublingV(x *parse.BinaryExpr, a, b value) value {
	l := e.l
	if a.ty != "double" || b.ty != "double" {
		e.refuse("doubling-operands")
	}
	inner, ok := x.Left.(*parse.BinaryExpr)
	if !ok {
		e.refuse("doubling-form")
	}
	bound := l.cr.TypeOf[x]
	if dst := e.approxBindings[x]; dst != nil {
		bound = dst
	}
	if l.floatOpChecks() {
		two := value{reg: "0x4000000000000000", ty: "double"}
		var t value
		if oir.IsTwoLiteral(inner.Left) {
			t = l.realArithV(inner, two, a, nil)
		} else {
			t = l.realArithV(inner, a, two, nil)
		}
		return l.realArithV(x, t, b, bound)
	}
	r := e.reg()
	e.emit("%s = fadd double %s, %s", r, b.reg, b.reg)
	return l.realArithV(x, a, value{reg: r, ty: "double"}, bound)
}

// whyCalleeParam prints, under OIR_WHY, why parameter i of the call, of type
// pt, has no representation the emitter carries.
func (e *oirEmitter) whyCalleeParam(call *parse.CallExpr, i int, pt *check.TypeInfo) {
	if os.Getenv("OIR_WHY") == "" {
		return
	}
		el := setElemType(pt)
		_, lok := e.l.layoutForTypeInfo(el)
		fmt.Fprintf(os.Stderr, "oir-why: callee-param %s #%d %s elem=%s ll=%q holds=%v layout=%v tp=%v elholds=%v\n", calleeNameOf(call), i, typeName(pt), typeName(el), e.llOf(el), e.l.holdsEnds(pt, 0), lok, hasTypeParam(el), e.l.holdsEnds(el, 0))
		if pt.Kind == check.TkFunc {
			for _, x := range append(append([]*check.TypeInfo{}, pt.Params...), pt.Returns...) {
				fmt.Fprintf(os.Stderr, "oir-why:   fn part %s %v open=%v\n", typeName(x), x != nil && x.Kind == check.TkTypeParam, x != nil && mentionsTypeParam(x))
			}
		}
		fmt.Fprintf(os.Stderr, "oir-why:   elem name %q display %q fields %d inst %v foreign %v\n", e.l.baseTypeName(el), check.DisplayName(e.l.cr, el), len(el.Fields), e.l.instSubst != nil, e.l.foreignInstCR != nil)
}

// loanArg is the argument written for the `mutable` parameter i of fd: the
// address of the caller's slot, or, where the callee's variant takes the
// parameter as a block (sub-step 7.7), the address of the by-value variable's
// block, which the callee writes in place. notLent is true when the call does
// not lend the operand.
func (e *oirEmitter) loanArg(fd *parse.FunctionDecl, call *parse.CallExpr, i int, notLent bool, v int, pt *check.TypeInfo, vpV bool) string {
	if vpV && e.l.vpMutParam(fd, i) {
		fg := e.fgroup[v]
		if notLent || fg == nil || fg.inl == nil || fg.value == "" {
			panic("lower: a writable by-value parameter given no block (value-representation step 7.7): " + calleeNameOf(call))
		}
		return "ptr " + fg.value
	}
	if notLent || e.slot[v] == "" {
		e.refuse("loan-form")
	}
	if e.ll[v] != ir.LLVMType(pt) {
		e.refuse("loan-type")
	}
	return "ptr " + e.slot[v]
}

// unitScaled: `x * U'unit` (or `U'unit * x`): the unit operand is erased to the literal one,
// so the product is x itself and there is no second operation to fuse.
func unitScaled(bin *parse.BinaryExpr) bool {
	isUnit := func(e parse.Expr) bool {
		lit, ok := e.(*parse.IntLiteral)
		return ok && lit.UnitOne
	}
	return bin.Op == scan.STAR && (isUnit(bin.Right) || isUnit(bin.Left))
}
