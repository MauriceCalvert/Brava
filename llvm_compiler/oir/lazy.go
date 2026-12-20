package oir

import (
	"slices"

	"bravac/check"
	"bravac/parse"
)

// Lazy generators (R-11-YIELD-12: laziness is normative; the standard
// state-machine translation). A yield function the fused consumer path
// (yield_consumer.go) does not cover is built twice:
//
//   - its capture, under the function's own symbol: the precondition is
//     checked (at the call, when the Iterable is created), then
//     `new:gen-stream` makes the Iterable, a counted object that holds
//     the arguments (each its own reference) and the coroutine's entry;
//   - its coroutine, the body: each `yield` is `iter:coro-yield`, which
//     hands the values to the iterator and suspends; a `yield from`
//     iterates its source and yields each element. The emitter writes
//     the body as an LLVM switched-resume coroutine (lower/lazy.go),
//     whose CoroSplit is the state machine.
//
// A suspended coroutine destroyed early (the consumer's exit, return or
// panic released the iterator, R-11-YIELD-10) resumes at its yield on the
// yield's panic edge: insertion's landing drops what the frame owns there,
// then the cancel handlers release the active `with` bindings innermost
// first (R-15-WITH-3); no `try` handler of the producer runs.
type LazyMode uint8

const (
	LazyEager     LazyMode = iota // the accumulator (the result is the List of the elements)
	LazyCapture                   // the call: the precondition and the Iterable of the arguments
	LazyCoroutine                 // the body, suspended at each yield
)

// captureStream ends the capture: the Iterable holding every argument.
func (b *fbuild) captureStream(fd *parse.FunctionDecl) {
	var args []Arg
	for _, p := range b.f.Params {
		if p.TypeArg {
			continue
		}
		args = append(args, Arg{p.V, Val})
	}
	s := b.op1(CNew, "gen-stream", fd, true, kCounted, args...)
	b.ret([]int{s}, fd)
}

// coroYield hands the values to the iterator and suspends. Its panic edge
// is the cancellation: it skips every `try` handler of the body and runs
// the release of each active `with` binding.
func (b *fbuild) coroYield(at parse.Node, values []int) {
	args := make([]Arg, len(values))
	for i, v := range values {
		args[i] = Arg{v, Val}
	}
	in := &Instr{Op: IOp, Class: CIter, What: "coro-yield", Src: at, Args: args, Raise: true}
	in.PV, in.PB = b.coroCancelTarget()
	b.add(in)
}

// coroYieldFrom yields each element of the source in turn (R-11-YIELD-4):
// a List, a range, another generator's Iterable (resumed lazily).
func (b *fbuild) coroYieldFrom(st *parse.YieldFromStmt) {
	loop := &parse.ForStmt{Span: st.Span, Var: parse.Ident{Name: "_"}, Iter: st.Iter}
	if ti := check.AsList(b.typeOf(st.Iter)); ti != nil && ti.Kind == check.TkCollection && b.cr.CollectBinds[st.Iter] == nil {
		// a Map walked as its pairs; one collected into the yield's
		// List(KeyValue(K, V)) is that List (yieldFromIterator)
		loop.Var2 = parse.Ident{Name: "_"}
	}
	b.iterate(loop, func(_ []parse.Ident, _ []Kind, elements []int) {
		b.coroYield(st, elements)
	})
}

// coroCancelTarget is the panic edge of a suspension: the release of the
// active `with` bindings, innermost first, then the function's exit; the
// body's `try` handlers are not on it.
func (b *fbuild) coroCancelTarget() (pv, pb int) {
	tries, cur, inline, copy := b.tries, b.cur, b.inline, b.scopeCopy
	b.tries = nil
	pv, pb = b.raiseTarget()
	if len(b.withs) == 0 {
		b.tries = tries
		return pv, pb
	}
	withs := slices.Clone(b.withs)
	for i := range withs {
		w := &withs[i]
		ctx := tryCtx{pv: b.f.NewVar("panic.cancel", b.f.PanicKind), handler: b.block("gen.cancel")}
		b.inline, b.scopeCopy = w.inline, w.scopeCopy
		b.at(ctx.handler)
		w.cancel(ctx.pv)
		b.tries = append(b.tries, ctx)
		pv, pb = ctx.pv, ctx.handler
	}
	b.tries, b.cur, b.inline, b.scopeCopy = tries, cur, inline, copy
	return pv, pb
}

// LazyEligible reports a yield function whose calls make a lazy Iterable
// (its capture) and whose body is a coroutine. The others keep the
// accumulator: a nested function (its captures are its enclosing frame's),
// a generic one, one with a `mutable`, owned or function-typed parameter, a
// method of a generic class.
func (bl *Builder) LazyEligible(fd *parse.FunctionDecl) bool {
	if fd == nil || !fd.Yields || fd.Body == nil || bl.nestedOf[fd] != nil || len(bl.captures[fd]) > 0 {
		return false
	}
	sym := bl.cr.Symbols[fd]
	if sym == nil || sym.Type == nil || len(sym.Type.Params) != len(fd.Params) || len(sym.Type.Returns) < 1 || len(sym.Type.Returns) > 8 {
		return false
	}
	if m := bl.ownedMask(fd); slices.Contains(m, true) {
		return false
	}
	for i, p := range fd.Params {
		pt := sym.Type.Params[i]
		if p.Mutable || p.From || p.TypeParam != nil || pt == nil || hasOpenType(pt) {
			return false
		}
		switch pt.Kind {
		case check.TkFunc, check.TkContract, check.TkTypeParam, check.TkBad:
			if !check.IsIterableContract(bl.cr, pt) {
				return false
			}
		}
	}
	for _, rt := range sym.Type.Returns {
		if rt == nil || hasOpenType(rt) {
			return false
		}
	}
	return true
}

func hasOpenType(ti *check.TypeInfo) bool {
	if ti == nil {
		return true
	}
	if ti.Kind == check.TkTypeParam || ti.Kind == check.TkBad {
		return true
	}
	for _, p := range ti.Params {
		if hasOpenType(p) {
			return true
		}
	}
	if ti.Elem != nil && ti.Elem != ti && ti.Kind != check.TkRef && hasOpenType(ti.Elem) {
		return true
	}
	return false
}
