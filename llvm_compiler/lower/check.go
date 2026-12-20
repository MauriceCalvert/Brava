package lower

import (
	"fmt"

	"bravac/lower/facts"
	"bravac/lower/ir"
)

// One check emitter (docs/spec/design/llvm_facts_design.md 5.2). Every run-time check the
// lowerer emits, the test of a value against what the program requires of
// it, branches to its failure through checkBranch: the branch carries the
// failure-weight hint (the failure edge is cold), and the failure edge has
// the form facts.Check gives the check's kind (Keep: a panic; ProofGuarded:
// a panic guarded by @brava.proven, 7.3). No other code branches to a
// check's failure: TestNoFailureBranchOutsideEmitCheck holds the lowerer
// to it, and the IR validator checks each check branch's cold edge fails.

// checkFailure is what a failing check does: one of a §15.6 catalogue
// panic (msg), a raise entry that takes no message (raise, the format of
// its call), or the end of the process (fatal, an external's `ensure`).
type checkFailure struct {
	msg   string
	raise string
	fatal string
}

// panicWith fails with the catalogue panic msg (emitPanicMsg).
func panicWith(msg string) checkFailure { return checkFailure{msg: msg} }

// fatalWith ends the process with the ForeignFault msg.
func fatalWith(msg string) checkFailure { return checkFailure{fatal: msg} }

var (
	// failIndex raises IndexOutOfRange.
	failIndex = checkFailure{raise: "void @brava_rt_panic_index_out_of_range()"}
	// failStepZero raises StepZero.
	failStepZero = checkFailure{raise: "void @brava_rt_panic_step_zero()"}
)

// emitCheck continues in a fresh block when ok holds, and fails f when it
// does not.
func (l *lowerer) emitCheck(kind facts.CheckKind, ok string, f checkFailure) {
	okL, failL := l.b.FreshLabel("chk.ok"), l.b.FreshLabel("chk.fail")
	l.checkBranch(kind, ok, true, okL, failL, f)
	l.b.StartBlock(okL)
}

// emitCheckNot continues in a fresh block when bad does not hold, and
// fails f when it does.
func (l *lowerer) emitCheckNot(kind facts.CheckKind, bad string, f checkFailure) {
	okL, failL := l.b.FreshLabel("chk.ok"), l.b.FreshLabel("chk.fail")
	l.checkBranch(kind, bad, false, okL, failL, f)
	l.b.StartBlock(okL)
}

// checkBranch ends the current block with the check's branch on cond (the
// check passes when cond is condPasses) to okL or failL, and emits the
// failure block failL; the caller starts okL.
func (l *lowerer) checkBranch(kind facts.CheckKind, cond string, condPasses bool, okL, failL string, f checkFailure) {
	if l.elide > 0 {
		// the check is discharged by the loop's own tests (oir/loops.go)
		l.b.Emit("br label %%%s", okL)
		l.b.StartBlock(failL) // (no edge reaches it; the optimiser drops it)
		l.b.Emit("br label %%%s", okL)
		return
	}
	l.b.Emit("%s", l.checkBrLine(cond, condPasses, okL, failL))
	l.b.StartBlock(failL)
	l.emitCheckFailure(kind, f)
}

// checkBrLine is the branch of a check on cond to okL or failL, with the
// failure-weight hint: the code that builds a function's text whole (the
// stack check, a closure adapter's argument checks) writes it so.
func (l *lowerer) checkBrLine(cond string, condPasses bool, okL, failL string) string {
	if condPasses {
		return fmt.Sprintf("br i1 %s, label %%%s, label %%%s, !prof %s", cond, okL, failL, l.mdCheckPasses())
	}
	return fmt.Sprintf("br i1 %s, label %%%s, label %%%s, !prof %s", cond, failL, okL, l.mdCheckFails())
}

// mdCheckPasses and mdCheckFails are the failure-weight hints of a check
// branch whose true edge is the passing, or the failing, one: nodes of
// their own (the validator knows a check branch by them), with the weights
// of mdLikely and mdCold.
func (l *lowerer) mdCheckPasses() string {
	return l.b.Mod.Meta.Keyed(ir.CheckPassesKey, func(string) string {
		return `!{!"branch_weights", i32 1048575, i32 1}`
	})
}

func (l *lowerer) mdCheckFails() string {
	return l.b.Mod.Meta.Keyed(ir.CheckFailsKey, func(string) string {
		return `!{!"branch_weights", i32 1, i32 1048575}`
	})
}

// checkForm is the form of a check of kind in the function being lowered:
// facts.Check's, Keep in the runtime (7.2) and in mode none, which makes
// no proof promise (5.4).
func (l *lowerer) checkForm(kind facts.CheckKind) facts.CheckForm {
	if l.b.Mod.Mode == ir.ModeNone {
		return facts.Keep
	}
	return facts.Check(facts.CheckSite{Kind: kind, Untranslated: l.b.Mod.Runtime})
}

// emitCheckFailure emits a check's failure edge in the current block, its
// form the check's (7.3).
func (l *lowerer) emitCheckFailure(kind facts.CheckKind, f checkFailure) {
	if l.checkForm(kind) == facts.ProofGuarded {
		l.declareProven()
		p := l.b.FreshReg()
		proven, raise := l.b.FreshLabel("chk.proven"), l.b.FreshLabel("chk.raise")
		l.b.Emit("%s = load i1, ptr %s", p, facts.ProvenSymbol)
		l.b.Emit("br i1 %s, label %%%s, label %%%s", p, proven, raise)
		l.b.StartBlock(proven)
		l.b.Emit("%s", pUnreachDischarged)
		l.b.StartBlock(raise)
	}
	switch {
	case f.msg != "":
		l.emitPanicMsg(f.msg)
	case f.raise != "":
		l.emitRaise("%s", f.raise)
		l.b.Emit("unreachable")
	case f.fatal != "":
		l.emitFatal(0, f.fatal)
	default:
		panic("lower: a check failure that does nothing")
	}
}

// declareProven declares @brava.proven in the module once: an external
// constant only the link defines (7.3).
func (l *lowerer) declareProven() {
	if l.provenDeclared {
		return
	}
	l.provenDeclared = true
	l.b.Mod.AddGlobal(facts.ProvenSymbol + " = external constant i1")
}

// emitPanicStub ends the current block with the catalogue panic msg where
// no condition is tested: a path the checker admits that the lowering does
// not implement, or a body-less stub. It is not a check, and it stands in
// a block of its own, entered unconditionally.
func (l *lowerer) emitPanicStub(msg string) {
	stub := l.b.FreshLabel("panic.stub")
	l.b.Emit("br label %%%s", stub)
	l.b.StartBlock(stub)
	l.emitPanicMsg(msg)
}
