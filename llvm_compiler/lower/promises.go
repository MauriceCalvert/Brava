package lower

import (
	"fmt"
	"strings"

	"bravac/check"
	"bravac/lower/facts"
	"bravac/lower/ir"
)

// The instruction promises the lowerer writes into emitted lines, each a
// facts value carried by reference (docs/spec/design/llvm_facts_design.md 3.4, 5.1): the
// printer spells it, or drops it in mode `none` unless it is irreducible,
// and refuses any promise spelled as plain text.
var (
	// pInb: `inbounds` on a field or element address of a Box value, or of
	// a slot of the addressed type, at a constant or checked index (L4).
	pInb = ir.Mark(facts.Inbounds(facts.L4, facts.Provenance{Param: -1}))
	// pInbStatic: `inbounds` on an address inside a static global's
	// layout at a constant offset (irreducible).
	pInbStatic = ir.Mark(facts.Inbounds(facts.Typed, facts.Provenance{Param: -1, Source: facts.FromStatic}))
	// pInbRaw: `inbounds` on the runtime unit's raw addresses (R1).
	pInbRaw = ir.Mark(facts.Inbounds(facts.R1, facts.Provenance{Param: -1, Source: facts.FromRuntime}))
	// pAlN: an access's alignment, at most its type's ABI alignment
	// (irreducible: LLVM implies as much for the typed access).
	pAl1  = pAlign(1)
	pAl2  = pAlign(2)
	pAl4  = pAlign(4)
	pAl8  = pAlign(8)
	pAl16 = pAlign(16)
	// pNuwWide: `nuw` on an add or mul of zero-extended operands (Width).
	pNuwWide = ir.Mark(facts.NoWrapWidened())
	// pNswCounter and pNuwCounter: `nsw` / `nuw` on the increment of a
	// counted loop's counter, which runs only while the counter is not the
	// loop's last value (K1).
	pNswCounter = ir.Mark(facts.NoWrapCounterS())
	pNuwCounter = ir.Mark(facts.NoWrapCounterU())
	// pNoUnwind: `nounwind` on a definition the lowerer writes as text (a
	// naked stub): a panic is a status return, nothing unwinds (L5).
	pNoUnwind = ir.Mark(facts.NoUnwind())
	// pNoReturnForeign: `noreturn` on the Linux definition of ExitProcess,
	// the exit_group system call (C8).
	pNoReturnForeign = ir.Mark(facts.NoReturn(facts.C8))
	// pUnreachNoRet: `unreachable` right after a call of a function that
	// never returns (C6, or a C8 foreign entry).
	pUnreachNoRet = ir.Mark(facts.Unreachable(facts.C6, facts.Provenance{Param: -1}))
	// pUnreachProven: `unreachable` where the lowering proves no path
	// arrives (C7); a fatal call in modes none and check.
	pUnreachProven = ir.Mark(facts.Unreachable(facts.C7, facts.Provenance{Param: -1}))
	// pUnreachNaked: a naked function's terminator (its asm ends every path).
	pUnreachNaked = ir.Mark(facts.Unreachable(facts.Naked, facts.Provenance{Param: -1}))
	// pUnreachExit: `unreachable` after the exit_group system call in the
	// Linux definition of ExitProcess (C8).
	pUnreachExit = ir.Mark(facts.Unreachable(facts.C8, facts.Provenance{Param: -1}))
	// pUnreachDischarged: the failure edge of a ProofGuarded check when
	// @brava.proven holds (V1, 7.3); modes none and check end the process
	// there instead.
	pUnreachDischarged = ir.Mark(facts.Unreachable(facts.V1, facts.Provenance{Param: -1}))
)

// pAlign is an access's alignment n (at most its type's ABI alignment).
func pAlign(n int) string {
	return ir.Mark(facts.Align(n, facts.Typed, facts.Provenance{Param: -1}))
}

// declSig reads a declaration's text into a signature whose promises are
// facts values (3.3). The text carries none: a runtime function's text
// (extern.go runtimeExterns) is the types the lowerer calls it with, and
// its promises come from the runtime's facts record rec (2.4): `noreturn`
// on C6, `cold` (a hint) on C5; a C8 foreign entry's declaration is
// `noreturn` on C8; `noalias` on acquire's result rests on R1. A runtime
// function the record names has the record's types, or the lowerer and
// the runtime disagree (a defect: the call would be undefined). Any other
// promise word in the text is a lowerer defect.
func declSig(rec *facts.RuntimeRecord, text string) ir.Signature {
	s := ir.MustSignature(text)
	var ret []string
	for _, a := range s.RetAttrs {
		if a == "noalias" && (s.Name == "@brava_rt_acquire" || s.Name == "@brava_rt_acquire_aligned") {
			s.RetPromises = append(s.RetPromises, facts.AcquireResult())
			continue
		}
		ret = append(ret, a)
	}
	s.RetAttrs = ret
	raw := append(append([]string(nil), s.Attrs...), s.RetAttrs...)
	for _, p := range s.Params {
		raw = append(raw, p.Attrs...)
	}
	if w := facts.Words(strings.Join(raw, " ")); len(w) > 0 {
		panic(fmt.Sprintf("lower: promise %v in the declaration text %s", w, text))
	}
	if facts.ForeignNoReturn[s.Name] {
		s.Promises = append(s.Promises, facts.NoReturn(facts.C8))
	}
	if r, ok := rec.Lookup(s.Name); ok {
		if got := plainSig(s, s.Name); got != r.Sig {
			panic(fmt.Sprintf("lower: the lowerer calls %s as %s, the runtime defines it as %s (runtime facts record)", s.Name, got, r.Sig))
		}
		if r.NoReturn {
			s.Promises = append(s.Promises, facts.NoReturn(facts.C6))
		}
		if r.Raise && !s.HasAttr("cold") {
			s.Attrs = append(s.Attrs, facts.Cold.Text())
		}
	}
	return s
}

// addExtern declares a function from its text (declSig).
func (l *lowerer) addExtern(text string) {
	l.b.Mod.AddExternSig(declSig(l.rtFacts, text))
}

// fieldLoad gives ld, a load of a field of a Box value whose Brava type is
// ti, its promises (design 3.4): `!noundef` (L2: every field is written
// at construction, before any read), `!nonnull` when the field is a
// Box (L1), and the payload's TBAA tag on a first-class field outside the
// runtime unit (L4). A debug build carries none: the debugger may write a field.
func (l *lowerer) fieldLoad(ld ir.Load, ti *check.TypeInfo) ir.Load {
	ld.From, ld.Type = ir.LoadField, ti
	if l.debugMode || ti == nil {
		return ld
	}
	empty := l.b.Mod.Meta.Keyed("empty", func(string) string { return "!{}" })
	at := facts.Provenance{Param: -1}
	ld.Promises = append(ld.Promises, ir.Mark(facts.NoUndefLoad(empty, at)))
	if ld.Ty == "ptr" && l.repOf(ti) == facts.Box {
		ld.Promises = append(ld.Promises, ir.Mark(facts.NonNullLoad(empty, at)))
	}
	if m := l.tbaaMark(ir.TbaaPayload); m != "" && ir.FirstClass(ld.Ty) {
		ld.Promises = append(ld.Promises, m)
	}
	return ld
}

// tbaaMark is the TBAA promise of region for an access the lowerer emits
// (F7: header, payload on L4; F7b: seq, slot on L6), "" in the runtime
// unit, whose raw accesses carry none, and in a debug build.
func (l *lowerer) tbaaMark(region string) string {
	if l.runtime || l.debugMode {
		return ""
	}
	at := facts.Provenance{Param: -1}
	tag := l.b.Mod.TbaaTag(region)
	if region == ir.TbaaSeq || region == ir.TbaaSlot {
		return ir.Mark(facts.TBAASeq(tag, at))
	}
	return ir.Mark(facts.TBAA(tag, at))
}

// tbaaAttach is tbaaMark as a trailing operand (", !tbaa …"), or "".
func (l *lowerer) tbaaAttach(region string) string {
	if m := l.tbaaMark(region); m != "" {
		return ", " + m
	}
	return ""
}
