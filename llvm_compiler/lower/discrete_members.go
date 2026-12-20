package lower

import (
	"bravac/lower/facts"
	"fmt"

	"bravac/check"
	"bravac/lower/ir"
)

// Finding #515 (R-02-EXCEPT-2): order, iteration, 'first, 'last, 'count
// and Discrete.succ / Discrete.pred see the members of a discrete type
// only. An enumeration subset (`Monday..Friday except Wednesday`), a
// glyph subset of CodePoint (`"a".."z" except ("a", "e")`) and CodePoint
// itself (no surrogates) store a member as a value of a window with
// holes in it: the ordinal of the parent member, or the code point.
// memberRuns describes such a type as its maximal runs of members, in
// ascending storage order; the attributes, the steps and the 'range loop
// read them.

// memberRun is one maximal run lo..hi of consecutive members.
type memberRun struct{ lo, hi int64 }

func memberRuns(ti *check.TypeInfo) ([]memberRun, bool) {
	runs, ok := check.DiscreteMemberRuns(ti)
	if !ok {
		return nil, false
	}
	out := make([]memberRun, len(runs))
	for i, run := range runs {
		out[i] = memberRun{run.Low, run.High}
	}
	return out, true
}

// memberCount is the number of members the runs hold.
func memberCount(runs []memberRun) int64 {
	n := int64(0)
	for _, r := range runs {
		n += r.hi - r.lo + 1
	}
	return n
}

// discreteStorageTy is the storage type of a holed discrete value.
func discreteStorageTy(ti *check.TypeInfo) string {
	return ir.LLVMType(ti)
}

// emitMemberStep emits Discrete.succ (up) or Discrete.pred of v64, an
// i64 member of runs: a RangeOverflow panic at the last (first) member,
// otherwise the next (previous) member, the holes skipped.
func (l *lowerer) emitMemberStep(v64 string, runs []memberRun, up bool, op string) string {
	boundary := runs[len(runs)-1].hi
	if !up {
		boundary = runs[0].lo
	}
	atBound := l.b.FreshReg()
	failL := l.b.FreshLabel("disc_step_oob")
	okL := l.b.FreshLabel("disc_step_ok")
	l.b.Emit("%s = icmp eq i64 %s, %d", atBound, v64, boundary)
	l.checkBranch(facts.CheckRange, atBound, false, okL, failL, panicWith("RangeOverflow: Discrete."+op+" stepped past the type bound"))
	l.b.StartBlock(okL)
	r := l.b.FreshReg()
	if up {
		l.b.Emit("%s = add i64 %s, 1", r, v64)
		for k := 0; k+1 < len(runs); k++ {
			hit := l.b.FreshReg()
			l.b.Emit("%s = icmp eq i64 %s, %d", hit, r, runs[k].hi+1)
			nr := l.b.FreshReg()
			l.b.Emit("%s = select i1 %s, i64 %d, i64 %s", nr, hit, runs[k+1].lo, r)
			r = nr
		}
		return r
	}
	l.b.Emit("%s = sub i64 %s, 1", r, v64)
	for k := len(runs) - 1; k > 0; k-- {
		hit := l.b.FreshReg()
		l.b.Emit("%s = icmp eq i64 %s, %d", hit, r, runs[k].lo-1)
		nr := l.b.FreshReg()
		l.b.Emit("%s = select i1 %s, i64 %d, i64 %s", nr, hit, runs[k-1].hi, r)
		r = nr
	}
	return r
}

// emitMemberAt maps a 0-based member position pos (an i64 register) to
// the member's i64 storage value: within run k, pos + (lo_k - start_k),
// where start_k counts the members of the runs before it.
func (l *lowerer) emitMemberAt(pos string, runs []memberRun) string {
	r := l.b.FreshReg()
	l.b.Emit("%s = add i64 %s, %d", r, pos, runs[0].lo)
	start := runs[0].hi - runs[0].lo + 1
	for k := 1; k < len(runs); k++ {
		in := l.b.FreshReg()
		l.b.Emit("%s = icmp sge i64 %s, %d", in, pos, start)
		v := l.b.FreshReg()
		l.b.Emit("%s = add i64 %s, %d", v, pos, runs[k].lo-start)
		nr := l.b.FreshReg()
		l.b.Emit("%s = select i1 %s, i64 %s, i64 %s", nr, in, v, r)
		r = nr
		start += runs[k].hi - runs[k].lo + 1
	}
	return r
}

// emitMemberIndex is emitMemberAt's inverse: the 0-based member position
// of v64, an i64 member of runs.
func (l *lowerer) emitMemberIndex(v64 string, runs []memberRun) string {
	r := l.b.FreshReg()
	l.b.Emit("%s = sub i64 %s, %d", r, v64, runs[0].lo)
	start := runs[0].hi - runs[0].lo + 1
	for k := 1; k < len(runs); k++ {
		in := l.b.FreshReg()
		l.b.Emit("%s = icmp sge i64 %s, %d", in, v64, runs[k].lo)
		p := l.b.FreshReg()
		l.b.Emit("%s = sub i64 %s, %d", p, v64, runs[k].lo-start)
		nr := l.b.FreshReg()
		l.b.Emit("%s = select i1 %s, i64 %s, i64 %s", nr, in, p, r)
		r = nr
		start += runs[k].hi - runs[k].lo + 1
	}
	return r
}

// memberValue wraps an i64 member value in the type's storage.
func (l *lowerer) memberValue(r string, ti *check.TypeInfo) value {
	ty := discreteStorageTy(ti)
	if ty == "i64" {
		return value{reg: r, ty: "i64"}
	}
	t := l.b.FreshReg()
	l.b.Emit("%s = trunc i64 %s to %s", t, r, ty)
	return value{reg: t, ty: ty}
}

// memberConst is a member constant in the type's storage.
func memberConst(n int64, ti *check.TypeInfo) value {
	return value{reg: fmt.Sprintf("%d", n), ty: discreteStorageTy(ti)}
}
