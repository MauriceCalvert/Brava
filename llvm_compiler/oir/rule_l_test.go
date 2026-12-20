package oir

import (
	"strings"
	"testing"
)

// Rule L (docs/implement/ir_codegen_review.md 5.5, finding #2333): the panic
// exit gives a loan back owned or dead (droppable), so a loan is not live
// there: a call that takes it on a panic edge to the exit, straight or
// through a handler that re-raises, needs no copy. Stage 2 generalised the
// stage-1 form (an edge straight to the exit) to the liveness itself.
// handlerMode of loanRebind: no handler, one that re-raises, one that
// returns normally (and so gives the loan back holding a value).

// loanRebind: function f(mutable acc) is acc = g(consume acc) ; return.
// The call takes acc on its panic edge too (Instr.Takes). With handler,
// the edge goes to a handler block that logs and re-raises to the exit
// instead of straight to the exit; with handlerReturns, it returns.
func loanRebind(k Kind, handler bool, handlerReturns ...bool) *Func {
	b := newFB("grow")
	acc := b.v("acc", k)
	b.f.Params = []Param{{V: acc, Kind: k, Loan: true}}
	y := b.v("y", k)
	pv := b.v("pv", kPR)
	exit := b.f.NewBlock("panic.exit")
	pb := exit
	if handler {
		pb = b.f.NewBlock("handler")
	}
	call := &Instr{Op: IOp, Class: CCall, What: "push", T: []int{y}, Args: []Arg{{acc, Consume}}, Takes: true}
	call.Raise, call.PV, call.PB = true, pv, pb
	b.add(call)
	b.add(&Instr{Op: IMove, T: []int{acc}, Args: []Arg{{y, Consume}}})
	b.term(Term{Tag: TRet})
	if handler {
		b.at(pb)
		b.add(op("log", nil))
		if len(handlerReturns) > 0 && handlerReturns[0] {
			z := b.v("z", k)
			b.add(&Instr{Op: IConst, T: []int{z}, What: "fresh"})
			b.add(&Instr{Op: IOp, Class: CPrim, What: "drop-record", Args: []Arg{{pv, Consume}}})
			b.add(&Instr{Op: IMove, T: []int{acc}, Args: []Arg{{z, Consume}}})
			b.term(Term{Tag: TRet})
		} else {
			b.term(Term{Tag: TGoto, To: []int{exit}})
		}
	}
	b.at(exit)
	b.term(Term{Tag: TPanic, X: pv})
	return b.f
}

// TestRuleLLoanTakenWithoutCopy: the call takes the loan itself, no copy
// and no drop of it on the way to the panic exit; the validator accepts the
// loan dead at the exit. Before rule L the loan was copied before the call.
func TestRuleLLoanTakenWithoutCopy(t *testing.T) {
	f := complete(t, loanRebind(kStr, false))
	if n := countOps(f, ICopy); n != 0 {
		t.Errorf("want the loan moved into the call (rule L), got %d copies:\n%s", n, f.Dump())
	}
	if n := countOps(f, IDrop); n != 0 { // the exit raises the record; the loan is given back
		t.Errorf("want no drop (the loan is the caller's to drop), got %d drops:\n%s", n, f.Dump())
	}
}

// TestRuleLHandlerRaises: a panic edge to a handler that re-raises to the
// exit needs no copy either: the loan is not live in the handler (rule L at
// the exit, reached through it).
func TestRuleLHandlerRaises(t *testing.T) {
	f := complete(t, loanRebind(kStr, true))
	if n := countOps(f, ICopy); n != 0 {
		t.Errorf("want no copy (the handler re-raises), got %d:\n%s", n, f.Dump())
	}
}

// TestRuleLHandlerRebinds: a handler that rebinds the loan and
// returns does not read it, so no copy either; the return gives back the
// new value.
func TestRuleLHandlerRebinds(t *testing.T) {
	f := complete(t, loanRebind(kStr, true, true))
	if n := countOps(f, ICopy); n != 0 {
		t.Errorf("want no copy (the handler rebinds the loan), got %d:\n%s", n, f.Dump())
	}
}

// TestRuleLReleasableLoanUnchanged: a Releasable loan is never left dead at
// the exit: it is still needed there (and cannot be copied: a refusal).
func TestRuleLReleasableLoanUnchanged(t *testing.T) {
	f := loanRebind(kLin, false)
	if err := Insert(testUnit(), f); err == nil {
		if vs := Validate(testUnit(), f); len(vs) == 0 && countOps(f, ICopy) == 0 {
			t.Errorf("a Releasable loan taken without a copy was accepted:\n%s", f.Dump())
		}
	}
}

// TestRuleLValidator: the validator's side, on hand-written functions
// (no Insert): a loan dead at the panic exit is accepted; dead at a normal
// return, or read where one path gave it away, is rejected.
func TestRuleLValidator(t *testing.T) {
	u := testUnit()
	// accepted: the loan taken on the edge to the exit, rebound on the
	// normal path
	if vs := Validate(u, completedLoanRebind(t)); len(vs) != 0 {
		t.Fatalf("rule L: rejected: %v", vs)
	}

	// rejected: the loan given away and not rebound before a normal return
	b := newFB("noback")
	acc := b.v("acc", kStr)
	b.f.Params = []Param{{V: acc, Kind: kStr, Loan: true}}
	y := b.v("y", kStr)
	b.add(op("push", []int{y}, Arg{acc, Consume}))
	b.add(&Instr{Op: IDrop, Args: []Arg{{y, Consume}}})
	b.term(Term{Tag: TRet})
	if vs := Validate(u, b.f); len(vs) == 0 || !strings.Contains(vs[0].Msg, "not given back") {
		t.Errorf("a loan dead at a normal return was accepted: %v\n%s", vs, b.f.Dump())
	}

	// rejected: a block reached with the loan owned on one path and given
	// away on the other reads it
	b = newFB("given-read")
	acc = b.v("acc", kStr)
	b.f.Params = []Param{{V: acc, Kind: kStr, Loan: true}}
	c := b.v("c", Raw)
	y = b.v("y", kStr)
	r := b.v("r", Raw)
	left, right, join := b.f.NewBlock("left"), b.f.NewBlock("right"), b.f.NewBlock("join")
	b.add(&Instr{Op: IConst, T: []int{c}})
	b.term(Term{Tag: TCbr, X: c, To: []int{left, right}})
	b.at(left)
	b.add(op("push", []int{y}, Arg{acc, Consume}))
	b.add(&Instr{Op: IDrop, Args: []Arg{{y, Consume}}})
	b.term(Term{Tag: TGoto, To: []int{join}})
	b.at(right)
	b.term(Term{Tag: TGoto, To: []int{join}})
	b.at(join)
	b.add(op("count", []int{r}, Arg{acc, Val}))
	b.term(Term{Tag: TRet})
	if vs := Validate(u, b.f); len(vs) == 0 {
		t.Errorf("a read of a loan given away on one path was accepted:\n%s", b.f.Dump())
	}

	// rejected: the same for a Releasable loan at the panic exit (rule L
	// is for counted loans only)
	f := loanRebind(kLin, false)
	pb := f.Blocks[0].Instrs[0].PB
	pv := f.Blocks[0].Instrs[0].PV
	land := f.NewBlock("landing")
	f.Blocks[land].Instrs = []*Instr{{Op: IDrop, Args: []Arg{{pv, Consume}}}}
	f.Blocks[land].Term = Term{Tag: TGoto, To: []int{pb}}
	f.Blocks[0].Instrs[0].PB = land
	// the exit has nothing to raise once the landing dropped the record:
	// raise a fresh one
	f.Blocks[pb].Instrs = []*Instr{{Op: IConst, T: []int{pv}}}
	if vs := Validate(u, f); len(vs) == 0 {
		t.Errorf("a Releasable loan dead at the panic exit was accepted:\n%s", f.Dump())
	}
}

// completedLoanRebind is loanRebind(kStr, false) after Insert.
func completedLoanRebind(t *testing.T) *Func {
	t.Helper()
	f := loanRebind(kStr, false)
	if err := Insert(testUnit(), f); err != nil {
		t.Fatalf("insert: %v", err)
	}
	return f
}
