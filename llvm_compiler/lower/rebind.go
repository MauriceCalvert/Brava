package lower

import (
	"sort"
	"strings"

	"bravac/check"
	"bravac/oir"
	"bravac/parse"
)

// In-place rebinding by a template constructor (R-00-MUTABLE-18, finding
// #2256; R-07-TEMPLATE-1).
//
// `x = C(from x, …)`, with x a counted binding whose reference the
// assignment drops right after the call, is D-RC-4's rewrite (docs/spec/
// design/rc_reliability.md 2.2: `x = op(x, …)` with x dead after is
// `isunique(x) ? op_in_place(x) : op_copy(x)`) for a constructor whose
// body the caller cannot see: the constructor's closing construction,
// `copy_C(from old, f = v, …)` (oir: update:copy-with-changes), is the
// operation, and it runs inside the constructor.
//
// So every template constructor of a class with no type parameter has a
// second symbol, `<symbol>$reuse`, emitted from the same body and taking
// its parameters as the owned entry `$own` does. It differs in one
// place: its closing construction, whose template is the constructor's
// own copy of `old` (the OIR's `copy %old`), tests the template's count
// against its hidden last parameter (brava_store_count_is), 2 for a
// binding. The two holders are then known: the copy the constructor
// made, and the caller's binding, which the caller drops as the next
// thing it does after a normal return. (For an element rebuilt from
// itself the caller passes 3, its container's slot being the third
// holder, when the container is held alone: elemTemplateCount.) When the test holds, the
// object would be freed by that drop under the copying construction, so
// no other holder exists, counted or borrowed (a borrow that outlived the
// drop would already read freed storage): the construction writes the
// changed fields into the template itself, giving back each field's old
// value after the new one is stored, and returns the template, its copy's
// reference now the result's. The caller's drop then leaves the result
// as the binding's only reference. When the test fails, the construction
// copies as the plain symbol does.
//
// Soundness:
//   - The arguments and the constructor's body (its `require`, every field
//     value) are evaluated before the closing construction; the in-place
//     branch is the last thing the constructor does and raises nothing. A
//     panic anywhere before it leaves the template unchanged and the
//     caller's binding owning it, exactly as the plain symbol does (the
//     caller's code is the plain call's, only the symbol differs).
//   - A new field value derived from the old one (`total = old.total + 1`,
//     `values = old.values`) was computed, with its own reference, before
//     any field is written; each old value is given back after its
//     replacement is stored, so a value that is both is never freed.
//   - The caller's side (rebindsTemplate) requires the OIR's own shape:
//     the call borrows x, and the very next instruction is the drop of x,
//     an ordinary counted drop (not a view, frame group, frame local or
//     Releasable). A `mutable` loan's cell, a `mutable` local and a plain
//     local all qualify: each owns one counted reference. A for-loop's
//     iterator over the value, a copy kept elsewhere, a capture: each is
//     a counted holder, so the count is above 2 and the copy is made.
//   - The predicate reuseEligible depends on the declaration alone, so the
//     unit that defines the constructor and every unit that calls it agree
//     on the variant's existence.

// reuseCountParam is the in-place variant's hidden last parameter: the
// template's count at which its holders are the ones its caller knows
// (rebindsTemplate); any other count, the copy.
const reuseCountParam = "%__reuse"

// reuseName is the symbol of the in-place variant of the template
// constructor symbol sym.
func reuseName(sym string) string { return p6SymSuffix(sym, SuffixReuse) }

// reuseEligible reports whether the template constructor fd (its
// parameter types ps, its result rt) has an in-place variant: a class's
// template constructor of no type parameter, outside the runtime.
func (l *lowerer) reuseEligible(fd *parse.FunctionDecl, ps []*check.TypeInfo, rt *check.TypeInfo) bool {
	if fd == nil || fd.Ctor == nil || !fd.Ctor.Template || (fd.Body == nil && !fd.Interface) ||
		fd.IntrinsicName != "" || fd.IsExternal || fd.IsSeparate || fd.Yields || len(fd.Params) == 0 ||
		fd.Params[0].Mutable || len(fd.Returns) != 1 || len(ps) != len(fd.Params) {
		return false
	}
	if rt == nil || rt.Kind != check.TkClass || len(rt.Params) > 0 || hasTypeParam(rt) {
		return false
	}
	for _, p := range ps {
		if p == nil || p.Kind == check.TkTypeParam || mentionsTypeParam(p) {
			return false
		}
	}
	return ps[0] == rt || (ps[0] != nil && l.layoutTI(ps[0]) == l.layoutTI(rt))
}

// reuseEligibleInst reports whether the generic template constructor fd's
// instances have an in-place variant, each emitted with its instance
// (lowerGenericInstance): the declaration's shape alone, so the instance
// and its callers in the module agree.
func (l *lowerer) reuseEligibleInst(fd *parse.FunctionDecl) bool {
	return !l.runtime && fd != nil && fd.Ctor != nil && fd.Ctor.Template && fd.Body != nil &&
		fd.IntrinsicName == "" && !fd.IsExternal && !fd.IsSeparate && !fd.Yields && len(fd.Params) > 0 &&
		!fd.Params[0].Mutable && len(fd.Returns) == 1
}

// reuseEligibleDecl is reuseEligible on fd's own symbol in this unit.
func (l *lowerer) reuseEligibleDecl(fd *parse.FunctionDecl) bool {
	if l.runtime || l.cr == nil || fd == nil || fd.Ctor == nil || !fd.Ctor.Template {
		return false
	}
	sym := l.cr.Symbols[fd]
	if sym == nil || sym.Type == nil || len(sym.Type.Returns) != 1 {
		return false
	}
	return l.reuseEligible(fd, sym.Type.Params, sym.Type.Returns[0])
}

// lowerReuseVariant emits fd's in-place variant under name$reuse.
func (l *lowerer) lowerReuseVariant(fd *parse.FunctionDecl, pkg, name string) {
	saved := l.curReuse
	l.curReuse = true
	savedNest, hadNest := "", false
	if l.oirNestName != nil {
		savedNest, hadNest = l.oirNestName[fd]
	}
	defer func() {
		l.curReuse = saved
		if hadNest {
			l.oirNestName[fd] = savedNest
		}
	}()
	l.lowerFunctionNamed(fd, pkg, reuseName(name))
}

// rebindsTemplate reports whether the call in, of the template
// constructor fd (parameter types ps, result rt), is the rebinding of its
// template's binding: the call borrows the binding x it reads `from`, and
// the next instruction drops x's counted reference (the assignment's
// drop of the old value). The call then goes to fd's in-place variant,
// whose hidden last operand, returned here, is the count at which the
// template's known holders are its only ones: 2 (x and the
// constructor's own copy), or for an element rebuilt from itself
// (`c[k] = C(from c[k], …)`, elemRebindAfter, finding #2273) 3 when the
// container is its value's sole holder (elemTemplateCount).
func (e *oirEmitter) rebindsTemplate(in *oir.Instr, fd *parse.FunctionDecl, ps []*check.TypeInfo, rt *check.TypeInfo, mangled string, pos []int, instCall bool, ownM []bool) (string, bool) {
	l := e.l
	if e.envArg != "" || len(pos) == 0 || len(in.T) != 1 || e.callBlock == nil ||
		e.callAt+1 >= len(e.callBlock.Instrs) || e.callBlock.Instrs[e.callAt] != in {
		return "", false
	}
	if !strings.HasPrefix(mangled, "@brava_") && !strings.HasPrefix(mangled, `@"brava_`) || strings.HasPrefix(mangled, "@brava_rt_") {
		return "", false
	}
	if instCall {
		// a generic class's template constructor: its instance's variant,
		// emitted with the instance (lowerGenericInstance)
		if !l.reuseEligibleInst(fd) {
			return "", false
		}
	} else if !l.reuseEligible(fd, ps, rt) {
		return "", false
	}
	if full := e.ownedEntry(fd); (full == nil) != (ownM == nil) || (ownM != nil && ownM[0]) {
		return "", false // the variant takes the owned entry's convention; `old` itself borrowed
	}
	x := pos[0]
	for _, a := range in.Args {
		if a.V == x && a.M != oir.Val {
			return "", false
		}
	}
	nx := e.callBlock.Instrs[e.callAt+1]
	if nx.Op != oir.IDrop || len(nx.Args) != 1 || nx.Args[0].V != x || e.skip[nx] {
		return "", false
	}
	// an ordinary counted drop (instr's IDrop): the binding owns one
	// reference of the class value, which the drop gives back
	if _, v := e.viewSlots[x]; v {
		return "", false
	}
	if _, h := e.iterHold[x]; h {
		return "", false
	}
	if e.borrowed[x] || e.fgroup[x] != nil || e.fieldLit[x] != nil || e.linear[x] || e.frame[x] != nil ||
		e.ll[x] != "ptr" || e.slot[x] == "" || !e.counted[e.slot[x]] || e.panicRec[x] {
		return "", false
	}
	xt := e.ti[x]
	if xt == nil || xt.Kind != check.TkClass || (xt != rt && l.layoutTI(xt) != l.layoutTI(rt)) {
		return "", false
	}
	if rb := e.elemRebindAfter(e.callBlock, e.callAt, x, in.T[0]); rb != nil {
		return e.elemTemplateCount(rb), true
	}
	return "2", true
}

// reuseClosing reports whether the copy-with-changes in (template operand
// tv, result type ti, layout gl) is the closing construction of the
// in-place variant being emitted, with its template the constructor's own
// copy of its `old` parameter and its result returned at once.
func (e *oirEmitter) reuseClosing(in *oir.Instr, call *parse.CallExpr, gl groupLayout, ti *check.TypeInfo, tv int) bool {
	if !e.l.curReuse || e.fd == nil || e.fd.Ctor == nil || !e.fd.Ctor.Template || !call.Synthetic {
		return false
	}
	if ti == nil || ti.Kind != check.TkClass || gl.inlineCaps != nil || e.ti[tv] != ti ||
		e.fgroup[in.T[0]] != nil || e.fgroup[tv] != nil || len(e.f.Params) == 0 {
		return false
	}
	p0 := e.f.Params[0]
	if p0.Own || p0.Loan || p0.TypeArg {
		return false
	}
	defs := 0
	fromOld := false
	var at *oir.Block
	for _, b := range e.f.Blocks {
		for _, x := range b.Instrs {
			for _, t := range x.T {
				if t == tv {
					defs++
					fromOld = x.Op == oir.ICopy && len(x.Args) == 1 && x.Args[0].V == p0.V
				}
			}
			if x == in {
				at = b
			}
		}
	}
	if defs != 1 || !fromOld || at == nil || at.Instrs[len(at.Instrs)-1] != in {
		return false
	}
	return at.Term.Tag == oir.TRet && len(at.Term.Xs) == 1 && at.Term.Xs[0] == in.T[0]
}

// groupRebindInPlace reports whether the copy-with-changes in of the group
// ti (template operand tv, layout gl) updates its template in place when
// the template's count is 1 (R-00-MUTABLE-18 extended to groups, value
// representation design 13 item 4; rule T of a class cell). The update
// consumes its template: at count 1 that reference is the only one, and
// the copying construction would free the template right after reading
// it, so no other holder exists, counted or borrowed (a borrow that
// outlived the drop would read freed storage). The changed fields are
// then written into the template, each old value given back after its
// replacement is stored, and the template's reference is the result's.
// Every field value was evaluated before, and the in-place branch raises
// nothing: a panic leaves the template as the copy would.
func (e *oirEmitter) groupRebindInPlace(in *oir.Instr, gl groupLayout, ti *check.TypeInfo, tv int) bool {
	if e.l.runtime || ti == nil || ti.Kind != check.TkGroup || len(ti.Params) > 0 || gl.inlineCaps != nil {
		return false
	}
	if e.ti[tv] != ti || e.ll[tv] != "ptr" || e.fgroup[tv] != nil || e.fgroup[in.T[0]] != nil || e.linear[tv] {
		return false
	}
	return true
}

// groupRebindCount is the hidden count operand of groupRebindInPlace's
// in-place branch: "1" for a template its binding alone holds; for a
// template that is an element read from its container and rebuilt into the
// same slot (elemRebindAfter, `tasks[k] = Task(from tasks[k], …)`), 2 (the
// container's slot and the template's binding) when the container is its
// value's sole holder, else -1, which no count equals (the construction
// copies). ok is false when the construction is not rebuilt in place.
func (e *oirEmitter) groupRebindCount(b *oir.Block, ii int, in *oir.Instr, gl groupLayout, ti *check.TypeInfo, tv int) (string, bool) {
	if !e.groupRebindInPlace(in, gl, ti, tv) {
		return "", false
	}
	rb := e.elemRebindAfter(b, ii, tv, in.T[0])
	if rb == nil {
		return "1", true
	}
	l := e.l
	l.ensureStoreHelpers()
	u := e.reg()
	e.emit("%s = call i1 @brava_store_unique(ptr %s)", u, e.load(rb.base).reg)
	n := e.reg()
	e.emit("%s = select i1 %s, i64 2, i64 -1", n, u)
	return n, true
}

// groupRebindReuse emits groupRebindInPlace's in-place branch when it
// applies (groupRebindCount's count), returning the label the copying
// branch must join; "" when it does not apply.
func (e *oirEmitter) groupRebindReuse(b *oir.Block, ii int, in *oir.Instr, gl groupLayout, ti *check.TypeInfo, tv int, tmpl value, over map[int]value, fieldType func(string) *check.TypeInfo) string {
	cnt, ok := e.groupRebindCount(b, ii, in, gl, ti, tv)
	if !ok {
		return ""
	}
	return e.reuseInPlace(in, gl, tmpl, over, fieldType, cnt)
}

// reuseInPlace emits the in-place branch of a closing construction: when
// the template tmpl's count is count (2 for reuseClosing's two holders, 1
// for groupRebindInPlace's one), the changed
// fields over are written into tmpl, each old value given back after its
// replacement is stored, and tmpl is the result; else control goes on to
// the copying construction. It returns the label the copying branch must
// join.
func (e *oirEmitter) reuseInPlace(in *oir.Instr, gl groupLayout, tmpl value, over map[int]value, fieldType func(string) *check.TypeInfo, count string) string {
	l := e.l
	l.ensureStoreHelpers()
	u := e.reg()
	e.emit("%s = call i1 @brava_store_count_is(ptr %s, i64 %s)", u, tmpl.reg, count)
	inL, cpL, jn := l.b.FreshLabel("o.reuse"), l.b.FreshLabel("o.reusecopy"), l.b.FreshLabel("o.reused")
	e.emit("br i1 %s, label %%%s, label %%%s", u, inL, cpL)
	l.b.StartBlock(inL)
	js := make([]int, 0, len(over))
	for j := range over {
		js = append(js, j)
	}
	sort.Ints(js)
	type gone struct {
		v  value
		ft *check.TypeInfo
	}
	var olds []gone
	for _, j := range js {
		v := over[j]
		ft := fieldType(gl.fieldNames[j])
		if ft == nil {
			e.refuse("reuse-field-type")
		}
		fp := e.l.fieldGEP(gl, tmpl.reg, j)
		if gl.fieldTypes[j] == "ptr" && slotWord(e.llOf(ft)) {
			// a type parameter's pointer slot carrying a word: nothing to
			// give back (a boxed one never reaches here: reuseClosing)
		} else if gl.fieldTypes[j] == "ptr" || e.countedTI(ft) {
			o := e.l.loadField(gl, fp, j, nil)
			olds = append(olds, gone{value{reg: o, ty: gl.fieldTypes[j]}, ft})
		}
		if v.ty != gl.fieldTypes[j] {
			e.refuse("reuse-store-%s", v.ty)
		}
		e.l.storeField(gl, fp, j, v.reg)
	}
	for _, o := range olds {
		e.drop(o.v, o.ft)
	}
	e.store(in.T[0], tmpl)
	e.emit("br label %%%s", jn)
	l.b.StartBlock(cpL)
	return jn
}

// In-place rebinding of an element rebuilt from itself (R-00-MUTABLE-18,
// finding #2273; the reading of finding #2280: the solely held container
// is its element's only holder).
//
// `c[k] = op(c[k], …)` is `c = set(c, k, op(c[k], …))`, a rebinding of the
// container c whose element is rebuilt from itself. The OIR's shape: the
// element read `x = get:index c k` (x owns a reference of its own, the
// read's dup), the update `t = op(x, …)`, the drops of x and of other
// temporaries, `store-element consume c k consume t`, the move of its
// result into c. When c is its value's sole holder (brava_store_unique)
// and x's count is 2 (brava_store_pair: c's slot and x itself), nothing
// else holds the element, counted or borrowed (a borrow that outlived
// the store's drop of the old element would read freed storage): op
// updates it in place and x's reference moves to t. The store then puts
// t, the same element, back into its own slot, and drops the old one: the
// count is back to the slot's one. Otherwise op makes the new value, as
// without the rewrite. Either way x's slot is given up right after op,
// so the drop of x that follows has nothing to give back.
//
// Soundness:
//   - The tests and the in-place update come after every operand of op
//     is evaluated; an update that raises does so before it changes the
//     element (the kernels' own contract, as for a binding's rebinding),
//     and the container still holds it: no torn value.
//   - Between the read and the store nothing rebinds c or k, or lends or
//     consumes c (elemRebindAfter), so the store is to the slot read.
//   - The store's own D-RC-4 test of c is the one made here, c unchanged
//     between; its in-place branch is the one taken.

// elemRB is the match of elemRebindAfter: the container c and key k of
// the element read.
type elemRB struct {
	base, key int
}

// elemRebindAfter matches `t = op(x, …)`, instruction ii of b, as the
// rebuilding of the element x of a counted binding c (the shape above);
// nil when the shape is another.
func (e *oirEmitter) elemRebindAfter(b *oir.Block, ii, x, t int) *elemRB {
	if b == nil || ii < 0 || ii >= len(b.Instrs) || e.f.Vars[x].Name != "" {
		return nil
	}
	gi := -1
	for j := ii - 1; j >= 0 && gi < 0; j-- {
		for _, d := range b.Instrs[j].T {
			if d == x {
				gi = j
			}
		}
	}
	if gi < 0 {
		return nil
	}
	g := b.Instrs[gi]
	if g.Op != oir.IOp || g.Class != oir.CGet || g.What != "index" || len(g.Args) != 2 || len(g.T) != 1 {
		return nil
	}
	c, k := g.Args[0].V, g.Args[1].V
	if _, r := e.rng[k]; r || c == x || k == x {
		return nil // a range subscript is a slice, not an element
	}
	si := -1
	for j := ii + 1; j < len(b.Instrs) && si < 0; j++ {
		y := b.Instrs[j]
		if y.Op == oir.IDrop && len(y.Args) == 1 && y.Args[0].V != c && y.Args[0].V != k && y.Args[0].V != t {
			continue
		}
		if y.Op != oir.IOp || y.Class != oir.CUpdate || y.What != "store-element" || len(y.Args) != 3 ||
			y.Args[0].V != c || y.Args[1].V != k || y.Args[2].V != t || y.Args[0].M != oir.Consume || y.Args[2].M != oir.Consume {
			return nil
		}
		si = j
	}
	if si < 0 {
		return nil
	}
	for j := gi + 1; j < si; j++ {
		y := b.Instrs[j]
		for _, d := range y.T {
			if d == c || d == k {
				return nil
			}
		}
		for _, a := range y.Args {
			if a.V == c && a.M != oir.Val {
				return nil
			}
		}
	}
	ct := e.ti[c]
	if ct == nil || (ct.Kind != check.TkSequence && ct.Kind != check.TkCollection) || e.ll[c] != "ptr" || e.slot[c] == "" ||
		!e.counted[e.slot[c]] || e.frame[c] != nil || e.loanBlock(c) || e.borrowed[c] || e.linear[c] || e.fgroup[c] != nil {
		return nil
	}
	if e.borrowed[x] || e.ll[x] != "ptr" || e.slot[x] == "" || !e.counted[e.slot[x]] || e.frame[x] != nil ||
		e.fgroup[x] != nil || e.linear[x] || e.fieldLit[x] != nil {
		return nil
	}
	if _, v := e.viewSlots[x]; v {
		return nil
	}
	return &elemRB{base: c, key: k}
}

// elemUpdate emits `t = op(x, …)` (in, its result t) for the element x of
// rb's container: in place when the container is its value's sole holder
// and x's count is 2, x's reference moving to t; else op's new value, x's
// reference given back. x's slot is cleared either way (its drop that
// follows gives back nothing).
func (e *oirEmitter) elemUpdate(in *oir.Instr, x int, rb *elemRB, xt *check.TypeInfo, op func(cur value, inPlace bool) value) {
	l := e.l
	t := in.T[0]
	if e.ti[t] == nil || e.ll[t] != "ptr" {
		e.refuse("elem-update-result")
	}
	l.ensureStoreHelpers()
	cur := e.load(x)
	c := e.load(rb.base)
	u1 := e.reg()
	e.emit("%s = call i1 @brava_store_unique(ptr %s)", u1, c.reg)
	chk, inL, cpL, jn := l.b.FreshLabel("o.el.sole"), l.b.FreshLabel("o.el.inplace"), l.b.FreshLabel("o.el.copy"), l.b.FreshLabel("o.el.done")
	e.emit("br i1 %s, label %%%s, label %%%s", u1, chk, cpL)
	l.b.StartBlock(chk)
	u2 := e.reg()
	e.emit("%s = call i1 @brava_store_pair(ptr %s)", u2, cur.reg)
	e.emit("br i1 %s, label %%%s, label %%%s", u2, inL, cpL)
	l.b.StartBlock(inL)
	op(cur, true)
	e.store(t, cur) // x's reference, now t's
	e.clearSlot(x)
	e.emit("br label %%%s", jn)
	l.b.StartBlock(cpL)
	r := op(cur, false)
	e.store(t, value{reg: r.reg, ty: "ptr"})
	e.drop(cur, xt)
	e.clearSlot(x)
	e.emit("br label %%%s", jn)
	l.b.StartBlock(jn)
}

// elemTemplateCount is the hidden count operand of a call of a template
// constructor's in-place variant (rebindsTemplate) whose template x is an
// element read from its container (elemRebindAfter): 3 (the container's
// slot, x and the constructor's own copy) when the container is its
// value's sole holder, else -1, which no count equals (the variant
// copies).
func (e *oirEmitter) elemTemplateCount(rb *elemRB) string {
	l := e.l
	l.ensureStoreHelpers()
	c := e.load(rb.base)
	u := e.reg()
	e.emit("%s = call i1 @brava_store_unique(ptr %s)", u, c.reg)
	n := e.reg()
	e.emit("%s = select i1 %s, i64 3, i64 -1", n, u)
	return n
}

// In-place rebinding of a collection field rebuilt from itself inside a
// template constructor (R-00-MUTABLE-18, finding #2281; #2280 item 2):
// `bag = Bag(from bag, e)` whose body sets `items = append(old.items, e)`.
//
// In the in-place variant the field read `old.items` is a borrowed view of
// the template's own field, and the template's holders are the caller's
// known ones (the closing construction adds the constructor's copy: the
// hidden count less one, here). When they are its only holders and the
// field's List is the template's alone (its count 1), the field is updated
// in place, in two steps so that no panic of the body tears the object:
//
//   - at the append: the List's room for one more slot is reserved (the
//     one raise the append can make, AllocationFailure, made where the
//     append makes it) and the result takes a reference of the List itself;
//     nothing the template holds has changed, so a panic of the rest of the
//     body gives the reference back and leaves the template as it was;
//   - at the closing construction, which raises nothing on its in-place
//     branch: the element is stored into the reserved slot (no raise), and
//     the construction writes the same List back into the field.
//
// Otherwise the append copies, as without the rewrite. The rewrite applies
// when the body takes the template only by field reads and the closing
// copy (fieldAppendDefer), so its holders cannot change between the two
// steps, the appended element owns nothing (a word slot: nothing to give
// back between them), and the append's result goes only, through one move,
// to the closing construction.

// fieldDeferred is a deferred field append: the frame cells of the flag
// (the in-place step taken) and of the element's slot word.
type fieldDeferred struct {
	flag, slot string
}

// fieldAppendDefer matches `t = append(f, v)`, instruction ii of b, f a
// field read of the in-place variant's template, as the rebuilding of
// that field (the shape above); it returns the variable the closing
// construction takes the result as.
func (e *oirEmitter) fieldAppendDefer(b *oir.Block, ii, f, t int, et *check.TypeInfo) (int, bool) {
	l := e.l
	if !l.curReuse || e.fd == nil || e.fd.Ctor == nil || !e.fd.Ctor.Template || len(e.f.Params) == 0 || b == nil {
		return 0, false
	}
	p0 := e.f.Params[0]
	if p0.Own || p0.Loan || p0.TypeArg || e.countedTI(et) || !e.borrowed[f] || e.f.Vars[f].Name != "" {
		return 0, false
	}
	gi := -1
	for j := ii - 1; j >= 0 && gi < 0; j-- {
		for _, d := range b.Instrs[j].T {
			if d == f {
				gi = j
			}
		}
	}
	if gi < 0 {
		return 0, false
	}
	g := b.Instrs[gi]
	if g.Op != oir.IOp || g.Class != oir.CGet || !strings.HasPrefix(g.What, "field:") || len(g.Args) != 1 || g.Args[0].V != p0.V {
		return 0, false
	}
	// the closing construction: the block's last instruction, returned
	if len(b.Instrs) == 0 || b.Term.Tag != oir.TRet {
		return 0, false
	}
	cl := b.Instrs[len(b.Instrs)-1]
	if cl.Op != oir.IOp || cl.Class != oir.CUpdate || cl.What != "copy-with-changes" || len(cl.Args) < 2 || len(cl.T) != 1 ||
		len(b.Term.Xs) != 1 || b.Term.Xs[0] != cl.T[0] {
		return 0, false
	}
	tv := cl.Args[0].V
	// t's one use: a move into x, or the construction itself
	x := t
	for j := ii + 1; j < len(b.Instrs); j++ {
		y := b.Instrs[j]
		if y.Op == oir.IMove && len(y.Args) == 1 && y.Args[0].V == t && len(y.T) == 1 {
			x = y.T[0]
			break
		}
	}
	// every use of p0, tv, t and x in the function: p0 only by field reads
	// and the template's copy (after the append, in b), tv only by the
	// construction, t only by its move, x only by the construction (once);
	// drops (a landing's) of tv, t and x
	copyAt, xUses := -1, 0
	for _, bb := range e.f.Blocks {
		for j, y := range bb.Instrs {
			for _, a := range y.Args {
				switch a.V {
				case p0.V:
					switch {
					case y.Op == oir.IOp && y.Class == oir.CGet && strings.HasPrefix(y.What, "field:") && a.M == oir.Val:
					case y.Op == oir.ICopy && len(y.T) == 1 && y.T[0] == tv && bb == b && copyAt < 0:
						copyAt = j
					default:
						return 0, false
					}
				case tv:
					if y != cl && y.Op != oir.IDrop {
						return 0, false
					}
				case t:
					if y != b.Instrs[ii] && y.Op != oir.IDrop && !(y.Op == oir.IMove && x != t && y.T[0] == x) && !(x == t && y == cl) {
						return 0, false
					}
				case x:
					switch {
					case y == cl:
						xUses++
					case y.Op == oir.IDrop:
					default:
						return 0, false
					}
				}
			}
			for _, d := range y.T {
				if (d == x && x != t && !(y.Op == oir.IMove && y.Args[0].V == t)) || d == p0.V {
					return 0, false
				}
			}
		}
	}
	if copyAt <= ii || xUses != 1 {
		return 0, false
	}
	return x, true
}

// fieldAppend emits the deferred field append's first step at
// `t = append(f, v)` (fieldAppendDefer's x the closing construction's
// variable): when the template's holders are the known ones and the
// field's List is its own alone, the room for the slot reserved and the
// List itself, with a reference, the result; else the copying append.
func (e *oirEmitter) fieldAppend(f, t, x int, lt *check.TypeInfo, slot string) {
	l := e.l
	l.ensureStoreHelpers()
	flag, cell := e.p6EntryAlloca("i1"), e.p6EntryAlloca("i64")
	e.emit("store i64 %s, ptr %s", slot, cell)
	cur := e.load(f)
	o := e.load(e.f.Params[0].V)
	n1, u1 := e.reg(), e.reg()
	e.emit("%s = sub i64 %s, 1", n1, reuseCountParam)
	e.emit("%s = call i1 @brava_store_count_is(ptr %s, i64 %s)", u1, o.reg, n1)
	chk, inL, cpL, jn := l.b.FreshLabel("o.fd.held"), l.b.FreshLabel("o.fd.inplace"), l.b.FreshLabel("o.fd.copy"), l.b.FreshLabel("o.fd.done")
	e.emit("br i1 %s, label %%%s, label %%%s", u1, chk, cpL)
	l.b.StartBlock(chk)
	u2 := e.reg()
	e.emit("%s = call i1 @brava_store_unique(ptr %s)", u2, cur.reg)
	e.emit("br i1 %s, label %%%s, label %%%s", u2, inL, cpL)
	l.b.StartBlock(inL)
	l.ensureExtern("@brava_rt_seq_reserve")
	l.emitRTCall("void @brava_rt_seq_reserve(ptr %s, i64 1)", cur.reg)
	e.dup(cur, lt)
	e.store(t, cur)
	e.emit("store i1 true, ptr %s", flag)
	e.emit("br label %%%s", jn)
	l.b.StartBlock(cpL)
	r := e.reg()
	l.emitRTCallAssign(r, "ptr @brava_rt_seq_append_persistent(ptr %s, i64 %s)", cur.reg, slot)
	e.store(t, value{reg: r, ty: "ptr"})
	e.emit("store i1 false, ptr %s", flag)
	e.emit("br label %%%s", jn)
	l.b.StartBlock(jn)
	if e.fieldDefer == nil {
		e.fieldDefer = map[int]fieldDeferred{}
	}
	e.fieldDefer[x] = fieldDeferred{flag: flag, slot: cell}
}

// fieldAppendCommit is the deferred field append's second step, before
// the closing construction in takes its operands: the element stored in
// the slot reserved for it (the List the field's own and the operand's,
// its count 2); were it anything else, the copying append.
func (e *oirEmitter) fieldAppendCommit(in *oir.Instr) {
	l := e.l
	for _, a := range in.Args {
		d, ok := e.fieldDefer[a.V]
		if !ok {
			continue
		}
		lt := e.ti[a.V]
		fl := e.reg()
		e.emit("%s = load i1, ptr %s", fl, d.flag)
		ap, chk, inL, cpL, jn := l.b.FreshLabel("o.fc.apply"), l.b.FreshLabel("o.fc.pair"), l.b.FreshLabel("o.fc.inplace"), l.b.FreshLabel("o.fc.copy"), l.b.FreshLabel("o.fc.done")
		e.emit("br i1 %s, label %%%s, label %%%s", fl, ap, jn)
		l.b.StartBlock(ap)
		cur := e.load(a.V)
		sw := e.reg()
		e.emit("%s = load i64, ptr %s", sw, d.slot)
		e.emit("br label %%%s", chk)
		l.b.StartBlock(chk)
		u := e.reg()
		e.emit("%s = call i1 @brava_store_pair(ptr %s)", u, cur.reg)
		e.emit("br i1 %s, label %%%s, label %%%s", u, inL, cpL)
		l.b.StartBlock(inL)
		l.emitRTCall("void @brava_rt_seq_append(ptr %s, i64 %s)", cur.reg, sw)
		e.emit("br label %%%s", jn)
		l.b.StartBlock(cpL)
		r := e.reg()
		l.emitRTCallAssign(r, "ptr @brava_rt_seq_append_persistent(ptr %s, i64 %s)", cur.reg, sw)
		e.drop(cur, lt)
		e.store(a.V, value{reg: r, ty: "ptr"})
		e.emit("br label %%%s", jn)
		l.b.StartBlock(jn)
		delete(e.fieldDefer, a.V)
	}
}

// linearRebindAfter finds, after `t = append(xs, …)` (in, instruction ii
// of b) consuming the Releasable (linear) List variable xs, the move of t
// back into xs, past drops of other temporaries; nil when the shape is
// another (finding #2275). A linear List has one owner by its type
// (R-15-WITH-16), the variable; its count is 1 but for static storage.
func (e *oirEmitter) linearRebindAfter(b *oir.Block, ii int, in *oir.Instr, xs, t int) *oir.Instr {
	if !e.linear[xs] || e.borrowed[xs] || e.ll[xs] != "ptr" || e.slot[xs] == "" || e.frame[xs] != nil || e.loanBlock(xs) {
		return nil
	}
	consumed := false
	for _, a := range in.Args {
		if a.V == xs {
			consumed = a.M == oir.Consume
		}
	}
	if !consumed {
		return nil
	}
	for _, y := range b.Instrs[ii+1:] {
		switch {
		case y.Op == oir.IMove && len(y.T) == 1 && y.T[0] == xs && len(y.Args) == 1 && y.Args[0].V == t:
			return y
		case y.Op == oir.IDrop && len(y.Args) == 1 && y.Args[0].V != xs && y.Args[0].V != t:
			continue
		}
		return nil
	}
	return nil
}
