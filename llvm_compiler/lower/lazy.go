package lower

import (
	"fmt"
	"regexp"
	"strings"

	"bravac/check"
	"bravac/lower/ir"
	"bravac/oir"
	"bravac/parse"
)

// Lazy generators (R-11-YIELD-12, R-11-YIELD-10; oir/lazy.go builds the
// two functions). The standard state-machine translation is LLVM's
// switched-resume coroutine lowering (CoroSplit, which opt runs at every
// optimisation level, -O0 included).
//
// An `Iterable(T)` value is, at run time, either the List it accumulates
// (iterable_bind.go: a List, a Set, a query's result, an eager stream) or
// a lazy stream: the Store object a capture makes (STORE_OBJECT, so its
// descriptor record's kind tells it from a List's, brava.gen_is_stream):
//
//   +0  the coroutine's entry, void(ptr iterator, ptr stream)
//   +8  the List a consumer that reads the value as a List collected
//       (iterView), once; null until then
//   +16 the arguments, one slot word each (slotEncode), each counted one
//       its own reference (the descriptor's children release them)
//
// Each iteration of a stream (a `for` over it, a collection) makes an
// iterator object (brava.gen_start, STORE_OBJECT):
//
//   +0  the coroutine frame's handle, null once destroyed
//   +8  the stream (a reference of its own: the arguments the frame reads)
//   +16 the state: 0 suspended, 1 an element waits in +32, 2 done,
//       3 panicked (the panic in flight is the body's)
//   +24 1 while the iterator destroys a suspended frame (cancellation)
//   +32 the elements of the last yield, slot words, owned by the iterator
//       until the consumer takes them (brava.gen_take)
//   +96 the List of the elements produced so far, for the Iterator(T)
//       cells over the iteration (lazyIterCell; null for a `for`): each
//       cell reads it at its own position, so a copy of a cell keeps its
//       position (R-06-ITER-5) and the producer runs only as far as the
//       furthest cell asked
//
// The coroutine is the generator's body (`<symbol>$coro`): its entry
// allocates the frame (the Store's acquire: the debug heap counts it),
// suspends at once and returns; each resume runs to the next yield, which
// stores the element in the iterator and suspends; the body's end and a
// panic set the state and suspend finally. The iterator's release
// (brava.gen_inst_drop, its descriptor's children) destroys a frame still
// suspended: the coroutine resumes at its yield on the yield's panic edge
// with the cancel flag set, so the frame's owned values are dropped and
// its active `with` bindings released (R-11-YIELD-10) before the frame is
// freed. A consumer's `for` holds the iterator in its hidden binding, so
// the iterator is released, and the producer cancelled, when the loop
// ends by any path (exit, return, a panic's landing).

const (
	genInstBytes = 104 // the iterator object: 4 words, 8 element words, the buffer
	genInstElems = 8
)

// lazyEligibleLL reports a yield function the lowerer makes lazy: the
// builder's shape test (oir LazyEligible), and every argument and the
// element held in one slot word.
func (l *lowerer) lazyEligible(fd *parse.FunctionDecl) bool {
	if l.instSubst != nil || l.foreignInstCR != nil {
		return false
	}
	return l.lazyShape(fd)
}

// lazyShape is lazyEligible apart from the function being lowered: fd's
// calls make lazy streams (a call site's test, whatever it lowers).
func (l *lowerer) lazyShape(fd *parse.FunctionDecl) bool {
	if l.runtime || (l.cr != nil && l.cr.RuntimeUnit) {
		return false
	}
	if !l.oirBuilder().LazyEligible(fd) {
		return false
	}
	sym := l.cr.Symbols[fd]
	for _, pt := range sym.Type.Params {
		if !l.lazyWord(pt) {
			return false
		}
	}
	for _, rt := range sym.Type.Returns {
		if !l.lazyWord(rt) {
			return false
		}
	}
	return true
}

// lazyWord: a value a slot word holds: a scalar of at most 64 bits, or a
// counted reference with a Store header (a String, a List, a Set, a Map,
// an object, an Iterable).
func (l *lowerer) lazyWord(ti *check.TypeInfo) bool {
	if ti == nil {
		return false
	}
	if check.IsIterableContract(l.cr, ti) {
		return true
	}
	ti = l.builtinCollection(ti)
	switch ir.LLVMType(ti) {
	case "i1", "i8", "i16", "i32", "i64", "double":
		return ti.Kind != check.TkFunc
	case "ptr":
		switch check.AsList(ti).Kind {
		case check.TkSequence, check.TkSet, check.TkCollection:
			el := setElemType(check.AsList(ti))
			return !check.IsBounded(check.AsList(ti)) && (el == nil || !l.implementsReleasable(el))
		case check.TkGroup, check.TkClass:
			return l.isHolder(ti) && !l.implementsReleasable(ti) && !hasTypeParam(ti)
		}
	}
	return false
}

// lazyHelpers adds the module's text helpers once (each plain: it raises
// nothing; the frame allocation and the iterator's acquire report a
// failure by null).
func (l *lowerer) lazyHelpers() {
	if l.lazyDone {
		return
	}
	l.lazyDone = true
	l.ensureStoreHelpers()
	l.b.Mod.AddTypeDecl("%brava.gen.inst = type { ptr, ptr, i64, i64, [8 x i64], ptr }")
	l.b.Mod.AddTypeDecl("%brava.gen.frame = type { [8 x i64] }")
	for _, d := range []string{
		"ptr @brava_rt_acquire_or_none(i64, i64, i1)",
		"void @brava_rt_store_release(ptr)",
		"token @llvm.coro.id(i32, ptr, ptr, ptr)",
		"i64 @llvm.coro.size.i64()",
		"ptr @llvm.coro.begin(token, ptr)",
		"i8 @llvm.coro.suspend(token, i1)",
		"ptr @llvm.coro.free(token, ptr)",
		"void @llvm.coro.end(ptr, i1, token)",
		"void @llvm.coro.resume(ptr)",
		"void @llvm.coro.destroy(ptr)",
	} {
		l.b.Mod.AddExtern(d)
	}
	inst := l.storeDescriptor("brava.gen.inst", storeKindObject, "Iterator", false, func() string { return "@brava.gen_inst_drop" })
	frame := l.storeDescriptor("brava.gen.frame", storeKindObject, "Generator frame", false, nil)
	l.b.Mod.AddGlobal(`define internal i1 @brava.gen_is_stream(ptr %x) alwaysinline {
entry:
  %dm = call i64 @brava_store_descriptor(ptr %x)
  %rec = icmp uge i64 %dm, 17
  br i1 %rec, label %r, label %no
r:
  %p = inttoptr i64 %dm to ptr
  %k = load i64, ptr %p
  %s = icmp eq i64 %k, 13
  ret i1 %s
no:
  ret i1 false
}`)
	l.b.Mod.AddGlobal(fmt.Sprintf(`define internal ptr @brava.gen_start(ptr %%x) {
entry:
  %%i = call ptr @brava_rt_acquire_or_none(i64 ptrtoint (ptr %s to i64), i64 %d, i1 true)
  %%bad = icmp eq ptr %%i, null
  br i1 %%bad, label %%fail, label %%ok
fail:
  ret ptr null
ok:
  call void @brava_store_dup(ptr %%x)
  %%sp = getelementptr i8, ptr %%i, i64 8
  store ptr %%x, ptr %%sp
  %%ramp = load ptr, ptr %%x
  call void %%ramp(ptr %%i, ptr %%x) %s
  %%h = load ptr, ptr %%i
  %%nf = icmp eq ptr %%h, null
  br i1 %%nf, label %%nofr, label %%done
nofr:
  call void @brava_rt_store_release(ptr %%i)
  ret ptr null
done:
  ret ptr %%i
}`, inst, genInstBytes, p6PartMark))
	l.b.Mod.AddGlobal(`define internal i64 @brava.gen_resume(ptr %i) {
entry:
  %sp = getelementptr i8, ptr %i, i64 16
  %cur = load i64, ptr %sp
  %over = icmp uge i64 %cur, 2
  br i1 %over, label %done, label %go
done:
  store i64 2, ptr %sp
  ret i64 2
go:
  %h = load ptr, ptr %i
  store i64 0, ptr %sp
  call void @llvm.coro.resume(ptr %h)
  %s = load i64, ptr %sp
  ret i64 %s
}`)
	l.b.Mod.AddGlobal(`define internal i64 @brava.gen_take(ptr %i, i64 %k) alwaysinline {
entry:
  %o = shl i64 %k, 3
  %o2 = add i64 %o, 32
  %p = getelementptr i8, ptr %i, i64 %o2
  %w = load i64, ptr %p
  store i64 0, ptr %p
  ret i64 %w
}`)
	l.b.Mod.AddGlobal(`define internal ptr @brava.gen_take_ptr(ptr %i, i64 %k) alwaysinline {
entry:
  %o = shl i64 %k, 3
  %o2 = add i64 %o, 32
  %p = getelementptr i8, ptr %i, i64 %o2
  %w = load ptr, ptr %p
  store ptr null, ptr %p
  ret ptr %w
}`)
	l.b.Mod.AddGlobal(`define internal ptr @brava.gen_memo(ptr %x) alwaysinline {
entry:
  %p = getelementptr i8, ptr %x, i64 8
  %m = load ptr, ptr %p
  ret ptr %m
}`)
	l.b.Mod.AddGlobal(`define internal void @brava.gen_clear_memo(ptr %x) {
entry:
  %s = call i1 @brava.gen_is_stream(ptr %x)
  br i1 %s, label %clear, label %done
clear:
  %p = getelementptr i8, ptr %x, i64 8
  %m = load ptr, ptr %p
  store ptr null, ptr %p
  call void @brava_rt_store_release(ptr %m)
  br label %done
done:
  ret void
}`)
	l.b.Mod.AddGlobal(`define internal void @brava.gen_set_memo(ptr %x, ptr %m) alwaysinline {
entry:
  %p = getelementptr i8, ptr %x, i64 8
  store ptr %m, ptr %p
  ret void
}`)
	l.b.Mod.AddGlobal(`define internal void @brava.gen_inst_drop(ptr %i) {
entry:
  %h = load ptr, ptr %i
  %live = icmp ne ptr %h, null
  br i1 %live, label %kill, label %rel
kill:
  %cp = getelementptr i8, ptr %i, i64 24
  store i64 1, ptr %cp
  call void @llvm.coro.destroy(ptr %h)
  store ptr null, ptr %i
  br label %rel
rel:
  %sp = getelementptr i8, ptr %i, i64 8
  %s = load ptr, ptr %sp
  call void @brava_rt_store_release(ptr %s)
  %bp = getelementptr i8, ptr %i, i64 96
  %b = load ptr, ptr %bp
  call void @brava_rt_store_release(ptr %b)
  ret void
}`)
	l.b.Mod.AddGlobal(fmt.Sprintf(`define internal i1 @brava.gen_is_inst(ptr %%x) alwaysinline {
entry:
  %%d = call i64 @brava_store_descriptor(ptr %%x)
  %%r = icmp eq i64 %%d, ptrtoint (ptr %s to i64)
  ret i1 %%r
}`, inst))
	l.b.Mod.AddGlobal(fmt.Sprintf(`define internal ptr @brava.gen_frame_alloc(i64 %%n) {
entry:
  %%p = call ptr @brava_rt_acquire_or_none(i64 ptrtoint (ptr %s to i64), i64 %%n, i1 false)
  ret ptr %%p
}`, frame))
	// an Iterable value's count operations: a List's or a stream's, by
	// its header (the Store's generic release reads the descriptor)
	l.b.Mod.AddGlobal(`define internal void @brava_held_retain.iterable(ptr %v) {
entry:
  call void @brava_store_dup(ptr %v)
  ret void
}`)
	l.b.Mod.AddGlobal(`define internal void @brava_held_release.iterable(ptr %v) {
entry:
  call void @brava_rt_store_release(ptr %v)
  ret void
}`)
}

// isIterTI reports the List type the emitter gives an `Iterable(T)`
// variable (iterableList): its value may be a lazy stream.
func (e *oirEmitter) isIterTI(ti *check.TypeInfo) bool {
	if ti == nil {
		return false
	}
	for _, lt := range e.iterLists {
		if lt == ti {
			return true
		}
	}
	return false
}

// coroElems are the types of the values each yield of the coroutine
// being emitted gives (one, or a pack's parts).
func (e *oirEmitter) coroElems() []*check.TypeInfo {
	sym := e.l.cr.Symbols[e.fd]
	if sym == nil || sym.Type == nil || len(sym.Type.Returns) == 0 || len(sym.Type.Returns) > genInstElems {
		e.refuse("coro-elem")
	}
	ts := make([]*check.TypeInfo, len(sym.Type.Returns))
	for i, rt := range sym.Type.Returns {
		ts[i] = e.l.builtinCollection(rt)
	}
	return ts
}

// genStream is the capture's result: the stream object holding the
// arguments (each counted one its own reference) and the entry.
func (e *oirEmitter) genStream(in *oir.Instr) {
	l := e.l
	l.lazyHelpers()
	n := len(in.Args)
	desc := l.lazyStreamDesc(e.name, in, e)
	s := e.reg()
	l.emitAcquire(s, desc, fmt.Sprint(16+8*n))
	f := e.reg()
	e.emit("%s = load ptr, ptr %s", f, lazyEntryGlobal(e.name))
	e.emit("store ptr %s, ptr %s", f, s)
	mp := e.reg()
	e.emit("%s = getelementptr i8, ptr %s, i64 8", mp, s)
	e.emit("store ptr null, ptr %s", mp)
	for k, a := range in.Args {
		x := e.load(a.V)
		if x.ty == "ptr" && e.countedTI(e.ti[a.V]) {
			e.dup(x, e.ti[a.V])
		}
		w := slotEncode(l.b, x)
		p := e.reg()
		e.emit("%s = getelementptr i8, ptr %s, i64 %d", p, s, 16+8*k)
		e.emit("store i64 %s, ptr %s", w, p)
	}
	e.store(in.T[0], value{reg: s, ty: "ptr"})
}

// lazyEntryGlobal names the constant holding the coroutine's entry (its
// final symbol is known after the status pass: lazyCoroutines).
func lazyEntryGlobal(name string) string {
	return "@brava.gen_entry." + strings.TrimPrefix(name, "@")
}

// lazyStreamDesc is the descriptor of the generator's streams: its
// children release the collected List and each counted argument.
func (l *lowerer) lazyStreamDesc(name string, in *oir.Instr, e *oirEmitter) string {
	base := strings.TrimPrefix(name, "@")
	typ := "brava.gen.stream." + base
	n := len(in.Args)
	l.b.Mod.AddTypeDecl(fmt.Sprintf("%%%s = type { ptr, ptr, [%d x i64] }", typ, n))
	children := "@brava.gen_stream_drop." + base
	var b strings.Builder
	fmt.Fprintf(&b, "define internal void %s(ptr %%s) {\nentry:\n", children)
	b.WriteString("  %m = call ptr @brava.gen_memo(ptr %s)\n  call void @brava_rt_store_release(ptr %m)\n")
	for k, a := range in.Args {
		if e.ll[a.V] != "ptr" || !e.countedTI(e.ti[a.V]) {
			continue
		}
		fmt.Fprintf(&b, "  %%p%d = getelementptr i8, ptr %%s, i64 %d\n", k, 16+8*k)
		fmt.Fprintf(&b, "  %%v%d = load ptr, ptr %%p%d\n", k, k)
		fmt.Fprintf(&b, "  call void @brava_rt_store_release(ptr %%v%d)\n", k)
	}
	b.WriteString("  ret void\n}")
	l.b.Mod.AddGlobal(b.String())
	return l.storeDescriptor(typ, storeKindObject, "Iterable", false, func() string { return children })
}

// coroYield hands the values to the iterator (each counted one its own
// reference) and suspends. A resume continues; a destroy takes the
// instruction's panic edge (the cancellation: oir coroCancelTarget).
func (e *oirEmitter) coroYield(in *oir.Instr) {
	l := e.l
	ets := e.coroElems()
	if len(in.Args) != len(ets) {
		e.refuse("coro-yield-arity")
	}
	for k, a := range in.Args {
		et := ets[k]
		ev := e.checkedYieldValue(a.V, et)
		if ev.ty == "ptr" && e.countedTI(et) {
			e.dup(ev, et)
		}
		w := slotEncode(l.b, ev)
		p := e.reg()
		e.emit("%s = getelementptr i8, ptr %%gen.inst, i64 %d", p, 32+8*k)
		e.emit("store i64 %s, ptr %s", w, p)
	}
	sp := e.reg()
	e.emit("%s = getelementptr i8, ptr %%gen.inst, i64 16", sp)
	e.emit("store i64 1, ptr %s", sp)
	s := e.reg()
	e.emit("%s = call i8 @llvm.coro.suspend(token none, i1 false)", s)
	resume, cancel := l.b.FreshLabel("gen.resume"), l.b.FreshLabel("gen.cancel")
	e.emit("switch i8 %s, label %%%s [ i8 1, label %%%s ] ; gen.suspend", s, resume, cancel)
	l.b.StartBlock(cancel)
	l.lazyRaise("@brava_rt_panic_resume")
	l.b.StartBlock(resume)
}

// coroParams defines each parameter's register from the stream's slot
// word (the coroutine's entry takes the iterator and the stream only).
func (e *oirEmitter) coroParams() {
	k := 0
	for _, p := range e.f.Params {
		if p.TypeArg {
			continue
		}
		pi := e.params[p.V]
		name := paramReg(e.fd.Params[pi].Name.Name)
		ptr, w := e.reg(), e.reg()
		e.emit("%s = getelementptr i8, ptr %%gen.stream, i64 %d", ptr, 16+8*k)
		e.emit("%s = load i64, ptr %s", w, ptr)
		k++
		ll := e.ll[p.V]
		if ll == "" {
			ll = ir.LLVMType(e.l.builtinCollection(e.l.cr.Symbols[e.fd].Type.Params[pi]))
		}
		switch ll {
		case "i64":
			e.emit("%s = add i64 %s, 0", name, w)
		case "ptr":
			e.emit("%s = inttoptr i64 %s to ptr", name, w)
		case "double":
			e.emit("%s = bitcast i64 %s to double", name, w)
		case "i1", "i8", "i16", "i32":
			e.emit("%s = trunc i64 %s to %s", name, w, ll)
		default:
			e.refuse("coro-param-%s", ll)
		}
	}
}

// lazyIterStart is a `for` iterator over an Iterable value: a stream
// starts an iteration (the loop's own iterator object, cursor -1); a List
// is walked by position as before (list).
func (e *oirEmitter) lazyIterStart(in *oir.Instr, it *oirIter, list func(x value)) {
	l := e.l
	l.lazyHelpers()
	x := e.load(in.Args[0].V)
	isS := e.reg()
	e.emit("%s = call i1 @brava.gen_is_stream(ptr %s)", isS, x.reg)
	sL, lL, jL := l.b.FreshLabel("gen.it.stream"), l.b.FreshLabel("gen.it.list"), l.b.FreshLabel("gen.it.started")
	e.emit("br i1 %s, label %%%s, label %%%s", isS, sL, lL)
	l.b.StartBlock(sL)
	i := e.reg()
	e.emit("%s = call ptr @brava.gen_start(ptr %s)", i, x.reg)
	nf := e.reg()
	e.emit("%s = icmp eq ptr %s, null", nf, i)
	failL, okL := l.b.FreshLabel("gen.it.nomem"), l.b.FreshLabel("gen.it.ok")
	e.emit("br i1 %s, label %%%s, label %%%s", nf, failL, okL)
	l.b.StartBlock(failL)
	l.lazyRaise("@brava_rt_panic_allocation_failure")
	l.b.StartBlock(okL)
	e.store(in.T[0], value{reg: i, ty: "ptr"})
	e.emit("store i64 -1, ptr %s", it.cur)
	e.emit("br label %%%s", jL)
	l.b.StartBlock(lL)
	list(x)
	e.emit("br label %%%s", jL)
	l.b.StartBlock(jL)
}

// listResults finds the Iterable results of calls bound to a List
// variable that the checker does not collect (a Core function's
// Iterable(T) result, `xs: List(T) = ys.distinct()`): the call stores the
// List its result accumulates (lazyListed), so a stream's collection,
// which may raise, has the call's panic edge.
func (e *oirEmitter) listResults() {
	e.listAt = -1
	defs := map[int]*oir.Instr{}
	n := map[int]int{}
	for _, b := range e.f.Blocks {
		for _, in := range b.Instrs {
			for _, t := range in.T {
				n[t]++
				defs[t] = in
			}
		}
	}
	for _, b := range e.f.Blocks {
		for _, in := range b.Instrs {
			if (in.Op != oir.ICopy && in.Op != oir.IMove) || len(in.Args) != 1 || len(in.T) != 1 {
				continue
			}
			t, a := in.T[0], in.Args[0].V
			if !e.iterListBinding(t, a) || n[a] != 1 {
				continue
			}
			d := defs[a]
			et := setElemType(e.ti[a])
			if d.Op != oir.IOp || d.Class != oir.CCall || !d.Raise || len(d.T) != 1 || et == nil || isPackTI(et) {
				continue
			}
			if e.listRes == nil {
				e.listRes = map[int]*check.TypeInfo{}
			}
			e.listRes[a] = et
		}
	}
}

// iterListBinding: t is a List variable given the Iterable value a.
func (e *oirEmitter) iterListBinding(t, a int) bool {
	return t != a && e.isIterTI(e.ti[a]) && e.ti[t] != nil && e.ti[t].Kind == check.TkSequence && !e.isIterTI(e.ti[t]) &&
		!e.iterVar[t] && e.ll[a] == "ptr" && e.ll[t] == "ptr"
}

// iterToList binds an Iterable value a to a List variable t: t owns the
// List a accumulates (iterView); a moved value is given back, a copied
// one keeps no collected List. (A binding the checker records collects
// with its own panic edge, `prim:collect` (CollectBinds); this one has
// none, so a stream's collection here is refused, p6-unedged.)
func (e *oirEmitter) iterToList(t, a int, move bool) bool {
	if !e.iterListBinding(t, a) || e.listRes[a] != nil {
		return false // (a call made it its List: listResults)
	}
	x := e.load(a)
	v := e.iterView(a, x)
	e.dup(v, e.ti[t])
	if move {
		e.drop(x, e.ti[a])
	} else {
		e.emit("call void @brava.gen_clear_memo(ptr %s)", x.reg)
	}
	e.store(t, v)
	return true
}

// lazyIterOwned is a `for` iterator over the owned Iterable value x (an
// Iterable class's `iterator` result): a stream starts an iteration, then
// is given back (the iteration holds its own reference); a List is the
// iterator's, walked by position.
func (e *oirEmitter) lazyIterOwned(in *oir.Instr, it *oirIter, x value) {
	l := e.l
	l.lazyHelpers()
	isS := e.reg()
	e.emit("%s = call i1 @brava.gen_is_stream(ptr %s)", isS, x.reg)
	sL, lL, jL := l.b.FreshLabel("gen.it.stream"), l.b.FreshLabel("gen.it.list"), l.b.FreshLabel("gen.it.started")
	e.emit("br i1 %s, label %%%s, label %%%s", isS, sL, lL)
	l.b.StartBlock(sL)
	i := e.reg()
	e.emit("%s = call ptr @brava.gen_start(ptr %s)", i, x.reg)
	e.emit("call void @brava_rt_store_release(ptr %s)", x.reg)
	nf := e.reg()
	e.emit("%s = icmp eq ptr %s, null", nf, i)
	failL, okL := l.b.FreshLabel("gen.it.nomem"), l.b.FreshLabel("gen.it.ok")
	e.emit("br i1 %s, label %%%s, label %%%s", nf, failL, okL)
	l.b.StartBlock(failL)
	l.lazyRaise("@brava_rt_panic_allocation_failure")
	l.b.StartBlock(okL)
	e.store(in.T[0], value{reg: i, ty: "ptr"})
	e.emit("store i64 -1, ptr %s", it.cur)
	e.emit("br label %%%s", jL)
	l.b.StartBlock(lL)
	e.store(in.T[0], x)
	e.emit("store i64 0, ptr %s", it.cur)
	e.emit("br label %%%s", jL)
	l.b.StartBlock(jL)
}

// lazyNext is a step of a `for` over an Iterable value: on a stream's
// iterator (cursor -1) the coroutine runs to its next yield; its panic
// is raised here, at the step that resumed it.
func (e *oirEmitter) lazyNext(in *oir.Instr, it *oirIter, list func()) {
	l := e.l
	found := in.T[0]
	cur := e.reg()
	e.emit("%s = load i64, ptr %s", cur, it.cur)
	isS := e.reg()
	e.emit("%s = icmp eq i64 %s, -1", isS, cur)
	sL, lL, jL := l.b.FreshLabel("gen.next.stream"), l.b.FreshLabel("gen.next.list"), l.b.FreshLabel("gen.next.done")
	e.emit("br i1 %s, label %%%s, label %%%s", isS, sL, lL)
	l.b.StartBlock(sL)
	inst := e.load(in.Args[0].V)
	elems := in.T[1:]
	st := e.reg()
	e.emit("%s = call i64 @brava.gen_resume(ptr %s)", st, inst.reg)
	elL, pL, dL := l.b.FreshLabel("gen.next.elem"), l.b.FreshLabel("gen.next.panic"), l.b.FreshLabel("gen.next.end")
	e.emit("switch i64 %s, label %%%s [ i64 1, label %%%s i64 3, label %%%s ]", st, dL, elL, pL)
	l.b.StartBlock(pL)
	l.lazyRaise("@brava_rt_panic_resume")
	l.b.StartBlock(elL)
	for k, elem := range elems {
		var el value
		if e.ll[elem] == "ptr" {
			r := e.reg()
			e.emit("%s = call ptr @brava.gen_take_ptr(ptr %s, i64 %d)", r, inst.reg, k)
			el = value{reg: r, ty: "ptr"}
		} else {
			w := e.reg()
			e.emit("%s = call i64 @brava.gen_take(ptr %s, i64 %d)", w, inst.reg, k)
			el = slotDecode(l.b, w, e.ll[elem])
		}
		e.store(elem, el)
	}
	e.store(found, value{reg: "true", ty: "i1"})
	e.emit("br label %%%s", jL)
	l.b.StartBlock(dL)
	for _, elem := range elems {
		switch {
		case e.ll[elem] == "ptr":
			e.store(elem, vNull)
		case isIntType(e.ll[elem]):
			e.store(elem, value{reg: "0", ty: e.ll[elem]})
		default:
			e.store(elem, value{reg: "zeroinitializer", ty: e.ll[elem]})
		}
	}
	e.store(found, value{reg: "false", ty: "i1"})
	e.emit("br label %%%s", jL)
	l.b.StartBlock(lL)
	list()
	e.emit("br label %%%s", jL)
	l.b.StartBlock(jL)
}

// iterView is an Iterable operand read as the List it accumulates by an
// operation that is not lazy (a query method, a conversion, a Core
// function): a List is itself; a stream runs one iteration to its end,
// collecting its elements (brava.gen_collect), once: the List is kept in
// the stream, which owns it, and the view is borrowed like the operand. A
// panic of the body is the operation's.
func (e *oirEmitter) iterView(v int, x value) value {
	l := e.l
	l.lazyHelpers()
	l.lazyCollect()
	ti := e.ti[v]
	et := setElemType(ti)
	k := 1
	desc := ""
	if isPackTI(et) {
		k = len(et.Returns)
		desc = l.packStreamDescriptor(et.Returns)
	} else {
		desc = l.collDescriptorOf(check.TkSequence, et)
	}
	if desc == "" || k > genInstElems {
		e.refuse("iter-view-desc")
	}
	pre := l.b.Block.Label
	isS := e.reg()
	e.emit("%s = call i1 @brava.gen_is_stream(ptr %s)", isS, x.reg)
	sL, jL := l.b.FreshLabel("gen.view.stream"), l.b.FreshLabel("gen.view")
	e.emit("br i1 %s, label %%%s, label %%%s", isS, sL, jL)
	l.b.StartBlock(sL)
	memo := e.reg()
	e.emit("%s = call ptr @brava.gen_memo(ptr %s)", memo, x.reg)
	has := e.reg()
	e.emit("%s = icmp ne ptr %s, null", has, memo)
	mL := l.b.FreshLabel("gen.view.collect")
	e.emit("br i1 %s, label %%%s, label %%%s", has, jL, mL)
	l.b.StartBlock(mL)
	lst := e.reg()
	l.emitSeqNewDesc(lst, desc)
	st := e.reg()
	e.emit("%s = call i64 @brava.gen_collect(ptr %s, ptr %s, i64 %d)", st, x.reg, lst, k)
	sw := e.reg()
	e.emit("%s = icmp eq i64 %s, 2", sw, st)
	okL, badL := l.b.FreshLabel("gen.view.done"), l.b.FreshLabel("gen.view.raise")
	e.emit("br i1 %s, label %%%s, label %%%s", sw, okL, badL)
	l.b.StartBlock(badL)
	e.emit("call void @brava_rt_store_release(ptr %s)", lst)
	nm := e.reg()
	e.emit("%s = icmp eq i64 %s, 0", nm, st)
	nmL, pL := l.b.FreshLabel("gen.view.nomem"), l.b.FreshLabel("gen.view.panic")
	e.emit("br i1 %s, label %%%s, label %%%s", nm, nmL, pL)
	l.b.StartBlock(nmL)
	l.lazyRaise("@brava_rt_panic_allocation_failure")
	l.b.StartBlock(pL)
	l.lazyRaise("@brava_rt_panic_resume")
	l.b.StartBlock(okL)
	e.emit("call void @brava.gen_set_memo(ptr %s, ptr %s)", x.reg, lst)
	e.emit("br label %%%s", jL)
	l.b.StartBlock(jL)
	r := e.reg()
	e.emit("%s = phi ptr [ %s, %%%s ], [ %s, %%%s ], [ %s, %%%s ]", r, x.reg, pre, memo, sL, lst, okL)
	return value{reg: r, ty: "ptr"}
}

// lazyListed is the owned List of the owned Iterable value r, read where
// a List is wanted (an Iterable class's `iterator` result, the old
// lowering's materialiseIterableClass): a List is itself; a stream runs
// one iteration to its end, collecting its elements into a new List, and
// is released. A panic of the body is raised here.
func (l *lowerer) lazyListed(r string, elem *check.TypeInfo) string {
	if elem == nil {
		return r
	}
	desc := l.collDescriptorOf(check.TkSequence, elem)
	if desc == "" {
		return r // (no word element: no lazy stream, lazyWord)
	}
	l.lazyHelpers()
	l.lazyCollect()
	pre := l.b.Block.Label
	isS := l.b.FreshReg()
	l.b.Emit("%s = call i1 @brava.gen_is_stream(ptr %s)", isS, r)
	sL, jL := l.b.FreshLabel("gen.listed.stream"), l.b.FreshLabel("gen.listed")
	l.b.Emit("br i1 %s, label %%%s, label %%%s", isS, sL, jL)
	l.b.StartBlock(sL)
	lst := l.b.FreshReg()
	l.emitSeqNewDesc(lst, desc)
	st := l.b.FreshReg()
	l.b.Emit("%s = call i64 @brava.gen_collect(ptr %s, ptr %s, i64 1)", st, r, lst)
	l.b.Emit("call void @brava_rt_store_release(ptr %s)", r)
	ok := l.b.FreshReg()
	l.b.Emit("%s = icmp eq i64 %s, 2", ok, st)
	okL, badL := l.b.FreshLabel("gen.listed.done"), l.b.FreshLabel("gen.listed.raise")
	l.b.Emit("br i1 %s, label %%%s, label %%%s", ok, okL, badL)
	l.b.StartBlock(badL)
	l.b.Emit("call void @brava_rt_store_release(ptr %s)", lst)
	nm := l.b.FreshReg()
	l.b.Emit("%s = icmp eq i64 %s, 0", nm, st)
	nmL, pL := l.b.FreshLabel("gen.listed.nomem"), l.b.FreshLabel("gen.listed.panic")
	l.b.Emit("br i1 %s, label %%%s, label %%%s", nm, nmL, pL)
	l.b.StartBlock(nmL)
	l.lazyRaise("@brava_rt_panic_allocation_failure")
	l.b.StartBlock(pL)
	l.lazyRaise("@brava_rt_panic_resume")
	l.b.StartBlock(okL)
	l.b.Emit("br label %%%s", jL)
	l.b.StartBlock(jL)
	res := l.b.FreshReg()
	l.b.Emit("%s = phi ptr [ %s, %%%s ], [ %s, %%%s ]", res, r, pre, lst, okL)
	return res
}

// lazyCollect adds brava.gen_collect: one iteration of the stream x run
// to its end, each element (each pack of k values, a raw seq) appended to
// the List xs; 2 at the end, 3 when the body panicked, 0 when the
// iteration could not start (its storage).
func (l *lowerer) lazyCollect() {
	if l.lazyCollectDone {
		return
	}
	l.lazyCollectDone = true
	l.ensureExtern("@brava_rt_seq_append")
	l.ensureExtern("@brava_rt_seq_new_raw")
	l.b.Mod.AddGlobal(`define internal i64 @brava.gen_collect(ptr %x, ptr %xs, i64 %k) {
entry:
  %i = call ptr @brava.gen_start(ptr %x)
  %nf = icmp eq ptr %i, null
  br i1 %nf, label %nomem, label %h
nomem:
  ret i64 0
h:
  %s = call i64 @brava.gen_resume(ptr %i)
  %e = icmp eq i64 %s, 1
  br i1 %e, label %add, label %out
add:
  %one = icmp eq i64 %k, 1
  br i1 %one, label %word, label %pack
word:
  %w = call i64 @brava.gen_take(ptr %i, i64 0)
  call void @brava_rt_seq_append(ptr %xs, i64 %w)
  br label %h
pack:
  %pk = call ptr @brava_rt_seq_new_raw()
  br label %part
part:
  %j = phi i64 [ 0, %pack ], [ %j1, %part ]
  %pw = call i64 @brava.gen_take(ptr %i, i64 %j)
  call void @brava_rt_seq_append(ptr %pk, i64 %pw)
  %j1 = add i64 %j, 1
  %more = icmp ult i64 %j1, %k
  br i1 %more, label %part, label %packed
packed:
  %cell = ptrtoint ptr %pk to i64
  call void @brava_rt_seq_append(ptr %xs, i64 %cell)
  br label %h
out:
  call void @brava_rt_store_release(ptr %i)
  ret i64 %s
}`)
}

// lazyCoroutines makes each coroutine body a switched-resume coroutine
// once the status pass gave it its final form: the entry allocates the
// frame and suspends; every return of the body (its end, a panic, a
// cancellation's unwind) goes to the exit, which sets the iterator's
// state and suspends finally, or frees the frame when cancelling.
func (l *lowerer) lazyCoroutines() {
	if len(l.lazyCoros) > 0 {
		l.b.Mod.AddExtern("void @brava_rt_store_release.nr(ptr)")
	}
	for _, c := range l.lazyCoros {
		fn := c.fn
		m := fn.Sig.Name
		if m == "" {
			panic("lower: a coroutine body without a symbol: " + fn.Sig.String())
		}
		fn.Sig = ir.MustSignature("internal void " + m + "(ptr %gen.inst, ptr %gen.stream) presplitcoroutine")
		l.b.Mod.AddGlobal(fmt.Sprintf("%s = internal constant ptr %s", lazyEntryGlobal(c.capture), m))
		// every return of the body: its status to the exit
		for _, b := range fn.Blocks {
			for i, ln := range b.Lines {
				t := strings.TrimSpace(ln)
				if code, _, ok := strings.Cut(t, " ; gen.suspend"); ok {
					// switch i8 %s, label %R [ i8 1, label %C ]
					f := strings.Fields(code)
					if len(f) < 10 {
						panic("lower: a coroutine suspension of an unknown form: " + t)
					}
					s, resume, cancel := strings.TrimSuffix(f[2], ","), f[4], f[9]
					b.Lines[i] = fmt.Sprintf("  switch i8 %s, label %%gen.ret [ i8 0, label %s i8 1, label %s ]", s, resume, cancel)
					continue
				}
				if !strings.HasPrefix(t, "ret ") {
					continue
				}
				code, _, _ := strings.Cut(t, " ;")
				status := "false"
				switch {
				case code == "ret void":
				case strings.HasPrefix(code, "ret i1 "):
					status = strings.TrimPrefix(code, "ret i1 ")
				default:
					panic("lower: a coroutine body returns a value: " + t)
				}
				b.Lines[i] = "  store i1 " + status + ", ptr %gen.status\n  br label %gen.exit"
			}
		}
		entry := fn.Blocks[0]
		// a numbered alloca of the entry (a frame buffer the pass hoisted)
		// is named: the prologue's lines come between it and the body's
		// numbered values
		rename := map[string]string{}
		for i, ln := range entry.Lines {
			if m := lazyNumberedAlloca.FindStringSubmatch(ln); m != nil {
				nm := "%gen.a" + m[1]
				rename["%"+m[1]] = nm
				entry.Lines[i] = strings.Replace(ln, "%"+m[1], nm, 1)
			}
		}
		if len(rename) > 0 {
			for _, b := range fn.Blocks {
				for i, ln := range b.Lines {
					if strings.Contains(ln, "%") {
						b.Lines[i] = lazyRegRef.ReplaceAllStringFunc(ln, func(r string) string {
							if nm, ok := rename[r]; ok {
								return nm
							}
							return r
						})
					}
				}
			}
		}
		var allocas, rest []string
		var restLoc []string
		for i, ln := range entry.Lines {
			if allocaAny.MatchString(ln) {
				allocas = append(allocas, ln)
			} else {
				rest = append(rest, ln)
				restLoc = append(restLoc, entry.Location(i))
			}
		}
		body := &ir.BasicBlock{Label: "gen.body", Lines: rest}
		if entry.Locations != nil {
			body.Locations = restLoc
		}
		pro := append(allocas,
			"  %gen.status = alloca i1",
			"  %gen.id = call token @llvm.coro.id(i32 16, ptr null, ptr null, ptr null)",
			"  %gen.size = call i64 @llvm.coro.size.i64()",
			"  %gen.mem = call ptr @brava.gen_frame_alloc(i64 %gen.size)",
			"  %gen.nomem = icmp eq ptr %gen.mem, null",
			"  br i1 %gen.nomem, label %gen.out, label %gen.begin")
		entry.Lines, entry.Locations = pro, nil
		blk := func(label string, lines ...string) *ir.BasicBlock {
			return &ir.BasicBlock{Label: label, Lines: lines}
		}
		tail := []*ir.BasicBlock{
			blk("gen.begin",
				"  %gen.hdl = call ptr @llvm.coro.begin(token %gen.id, ptr %gen.mem)",
				"  store ptr %gen.hdl, ptr %gen.inst",
				"  %gen.s0 = call i8 @llvm.coro.suspend(token none, i1 false)",
				"  switch i8 %gen.s0, label %gen.ret [ i8 0, label %gen.body i8 1, label %gen.cleanup ]"),
			body,
		}
		fn.Blocks = append([]*ir.BasicBlock{entry, tail[0], tail[1]}, fn.Blocks[1:]...)
		fn.Blocks = append(fn.Blocks,
			blk("gen.exit",
				"  %gen.st = load i1, ptr %gen.status",
				"  br i1 %gen.st, label %gen.raised, label %gen.done"),
			blk("gen.raised",
				"  %gen.cp = getelementptr i8, ptr %gen.inst, i64 24",
				"  %gen.c = load i64, ptr %gen.cp",
				"  %gen.isc = icmp ne i64 %gen.c, 0",
				"  br i1 %gen.isc, label %gen.cleanup, label %gen.panicked"),
			blk("gen.panicked",
				"  %gen.sp3 = getelementptr i8, ptr %gen.inst, i64 16",
				"  store i64 3, ptr %gen.sp3",
				"  br label %gen.final"),
			blk("gen.done",
				"  %gen.sp2 = getelementptr i8, ptr %gen.inst, i64 16",
				"  store i64 2, ptr %gen.sp2",
				"  br label %gen.final"),
			blk("gen.final",
				"  %gen.f = call i8 @llvm.coro.suspend(token none, i1 true)",
				"  switch i8 %gen.f, label %gen.ret [ i8 0, label %gen.unreach i8 1, label %gen.cleanup ]"),
			blk("gen.unreach", "  "+pUnreachProven),
			blk("gen.cleanup",
				"  %gen.m = call ptr @llvm.coro.free(token %gen.id, ptr %gen.hdl)",
				"  call void @brava_rt_store_release.nr(ptr %gen.m)",
				"  br label %gen.ret"),
			blk("gen.ret",
				"  call void @llvm.coro.end(ptr null, i1 false, token none)",
				"  ret void"),
			blk("gen.out", "  ret void"),
		)
		// (a body is not stack-checked, whose plan renumbers the others:
		// its numbered values come in definition order, as LLVM requires)
		renumberRegs(fn)
	}
}

var (
	lazyNumberedAlloca = regexp.MustCompile(`^\s*%(\d+) = alloca `)
	lazyRegRef         = regexp.MustCompile(`%\d+\b`)
)

// lazyCoro is a coroutine body awaiting its final form (lazyCoroutines).
type lazyCoro struct {
	fn      *ir.Function
	capture string // the capture's symbol (the entry constant's name)
}

// lowerLazyGenerator emits a lazy generator's capture under its symbol and
// its coroutine body under `<symbol>$coro` (oir LazyCapture,
// LazyCoroutine).
func (l *lowerer) lowerLazyGenerator(fd *parse.FunctionDecl, name string, sig ir.Signature, rec *AutoRecord, refuse func(string, bool) bool) bool {
	bl := l.oirBuilder()
	bl.Lazy = oir.LazyCapture
	em, reason := l.oirEmitOne(fd, nil, name, sig, nil)
	bl.Lazy = oir.LazyEager
	if em == nil {
		return refuse("lazy-capture-"+reason, false)
	}
	coroName := name + SuffixCoro
	coroSig := ir.MustSignature("internal void " + coroName + "(ptr %gen.inst, ptr %gen.stream)")
	bl.Lazy, l.lazyBody = oir.LazyCoroutine, true
	ce, reason := l.oirEmitOne(fd, nil, coroName, coroSig, nil)
	bl.Lazy, l.lazyBody = oir.LazyEager, false
	if ce == nil {
		return refuse("lazy-body-"+reason, false)
	}
	l.oirCommit(fd, em, rec)
	l.oirCommit(fd, ce, &AutoRecord{Func: fd.Name.Name + SuffixCoro})
	l.lazyCoros = append(l.lazyCoros, lazyCoro{fn: ce.ir, capture: name})
	return true
}

// lazyIterCell is the source an Iterator(T) cell holds for an Iterable
// value x (iterator(x), x.iterator(): iterator.go): a List is itself; a
// stream starts an iteration whose buffer (+96) the cells read.
func (e *oirEmitter) lazyIterCell(x value, elem *check.TypeInfo) value {
	l := e.l
	l.lazyHelpers()
	desc := l.collDescriptorOf(check.TkSequence, elem)
	if desc == "" {
		e.refuse("iter-cell-desc")
	}
	pre := l.b.Block.Label
	isS := e.reg()
	e.emit("%s = call i1 @brava.gen_is_stream(ptr %s)", isS, x.reg)
	sL, jL := l.b.FreshLabel("gen.cell.stream"), l.b.FreshLabel("gen.cell")
	e.emit("br i1 %s, label %%%s, label %%%s", isS, sL, jL)
	l.b.StartBlock(sL)
	i := e.reg()
	e.emit("%s = call ptr @brava.gen_start(ptr %s)", i, x.reg)
	nf := e.reg()
	e.emit("%s = icmp eq ptr %s, null", nf, i)
	failL, okL := l.b.FreshLabel("gen.cell.nomem"), l.b.FreshLabel("gen.cell.ok")
	e.emit("br i1 %s, label %%%s, label %%%s", nf, failL, okL)
	l.b.StartBlock(failL)
	l.lazyRaise("@brava_rt_panic_allocation_failure")
	l.b.StartBlock(okL)
	buf := e.reg()
	l.emitRTCallAssign(buf, "ptr @brava_rt_seq_new_desc(i64 ptrtoint (ptr %s to i64))", desc)
	bp := e.reg()
	e.emit("%s = getelementptr i8, ptr %s, i64 96", bp, i)
	e.emit("store ptr %s, ptr %s", buf, bp)
	// (the cell takes the reference iteratorOver would: the instance's
	// own; a List gets its reference there)
	e.emit("call void @brava_rt_store_release(ptr %s)", x.reg)
	e.emit("br label %%%s", jL)
	end := l.b.Block.Label
	l.b.StartBlock(jL)
	r := e.reg()
	e.emit("%s = phi ptr [ %s, %%%s ], [ %s, %%%s ]", r, x.reg, pre, i, end)
	return value{reg: r, ty: "ptr"}
}

// lazyCellList is the List an Iterator(T) cell's source seq reads at pos:
// a List is itself; an iteration's buffer, after the producer ran until
// it holds pos + 1 elements or ended (brava.gen_fill; a panic of the body
// raised here, at the `next` that resumed it).
func (l *lowerer) lazyCellList(seq, pos string) string {
	l.lazyHelpers()
	l.lazyFill()
	pre := l.b.Block.Label
	isI := l.b.FreshReg()
	l.b.Emit("%s = call i1 @brava.gen_is_inst(ptr %s)", isI, seq)
	hL, jL := l.b.FreshLabel("gen.fill"), l.b.FreshLabel("gen.filled")
	l.b.Emit("br i1 %s, label %%%s, label %%%s", isI, hL, jL)
	l.b.StartBlock(hL)
	st := l.b.FreshReg()
	l.b.Emit("%s = call i64 @brava.gen_fill(ptr %s, i64 %s)", st, seq, pos)
	bad := l.b.FreshReg()
	l.b.Emit("%s = icmp eq i64 %s, 3", bad, st)
	pL, okL := l.b.FreshLabel("gen.fill.panic"), l.b.FreshLabel("gen.fill.ok")
	l.b.Emit("br i1 %s, label %%%s, label %%%s", bad, pL, okL)
	l.b.StartBlock(pL)
	l.lazyRaise("@brava_rt_panic_resume")
	l.b.StartBlock(okL)
	bp := l.b.FreshReg()
	l.b.Emit("%s = getelementptr i8, ptr %s, i64 96", bp, seq)
	buf := l.b.FreshReg()
	l.b.Emit("%s = load ptr, ptr %s", buf, bp)
	ok := l.b.Block.Label
	l.b.Emit("br label %%%s", jL)
	l.b.StartBlock(jL)
	r := l.b.FreshReg()
	l.b.Emit("%s = phi ptr [ %s, %%%s ], [ %s, %%%s ]", r, seq, pre, buf, ok)
	return r
}

// lazyFill adds brava.gen_fill: the producer of an iteration run until
// its buffer holds pos + 1 elements (1), or it ended (2) or panicked (3).
func (l *lowerer) lazyFill() {
	if l.lazyFillDone {
		return
	}
	l.lazyFillDone = true
	l.ensureExtern("@brava_rt_seq_append")
	l.b.Mod.AddGlobal(`define internal i64 @brava.gen_fill(ptr %i, i64 %pos) {
entry:
  %bp = getelementptr i8, ptr %i, i64 96
  %b = load ptr, ptr %bp
  br label %h
h:
  %n = load i64, ptr %b
  %have = icmp slt i64 %pos, %n
  br i1 %have, label %yes, label %res
yes:
  ret i64 1
res:
  %s = call i64 @brava.gen_resume(ptr %i)
  %e = icmp eq i64 %s, 1
  br i1 %e, label %add, label %out
add:
  %w = call i64 @brava.gen_take(ptr %i, i64 0)
  call void @brava_rt_seq_append(ptr %b, i64 %w)
  br label %h
out:
  ret i64 %s
}`)
}

// endViews ends the views an operation read (iterView): each borrowed
// stream's collected List is given back after the operation, so the next
// non-lazy read runs a new iteration, performing its effects again
// (R-11-YIELD-14). (A consumed operand's stream was given back at once.)
func (e *oirEmitter) endViews(in *oir.Instr, views map[int]value) {
	if len(views) == 0 || e.l.b.Block == nil || blockEnded(e.l.b.Block) {
		return
	}
	for _, t := range in.T {
		if e.borrowed[t] {
			// a result borrowed from its operand may be the view: the
			// collected List stays the stream's until the stream goes
			return
		}
	}
	for v := range views {
		consumed := false
		for _, a := range in.Args {
			if a.V == v && a.M == oir.Consume {
				consumed = true
			}
		}
		if consumed {
			continue
		}
		x := e.load(v)
		e.emit("call void @brava.gen_clear_memo(ptr %s)", x.reg)
	}
}

// blockEnded: the block's last line is a terminator.
func blockEnded(b *ir.BasicBlock) bool {
	if len(b.Lines) == 0 {
		return false
	}
	t := strings.TrimSpace(b.Lines[len(b.Lines)-1])
	for _, p := range []string{"br ", "ret ", "ret", "unreachable", "switch "} {
		if strings.HasPrefix(t, p) {
			return true
		}
	}
	return false
}

// lazyRaise raises the runtime's panic callee where a generator's helper
// reports one: an allocation that failed, or the body's panic resumed in
// the consumer (a non-check raise: the condition is the generator's
// state, not a value tested here).
func (l *lowerer) lazyRaise(callee string) {
	l.emitRaise("void %s()", callee)
	l.b.Emit("unreachable")
}
