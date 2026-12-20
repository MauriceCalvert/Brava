package lower

import (
	"bravac/lower/ir"
	"fmt"

	"bravac/check"
	"bravac/oir"
	"bravac/parse"
)

// `select` (§13.3, R-13-SELECT-1..5) through the OIR. The builder gives a
// select one `select-wait` operation, reading the branches' channel ends
// and timeout durations, whose result is the index of the branch taken,
// then a switch to one arm per branch; a receiving arm's binding is a
// `receive` operation. The wait is lowerSelectStmt's: the ready check and
// the uniformly random pick inline, a value taken with a try (another
// task may take it first: look again), with nothing ready the task waits
// in the runtime for any branch's channel, or with a timeout branch
// waits the Clock duration with the channels armed (never early). The
// value taken waits in a frame slot of its branch for the arm's
// `receive`. Carried: receiving branches of channels of one-word
// elements that own nothing, and one timeout; a send branch, a callback,
// a counted or a multi-word element is the old path's.

type oirSelect struct {
	st    *parse.SelectStmt
	stash map[int]string // branch index -> the slot of the value taken
	elem  map[int]*check.TypeInfo
}

// selectBranches checks a select's branches and returns, per branch, the
// operand index of its channel or timeout in the select-wait's arguments.
func (e *oirEmitter) selectBranches(st *parse.SelectStmt, in *oir.Instr) []int {
	var at []int
	k := 0
	tmo := 0
	for _, br := range st.Branches {
		switch {
		case br.Timeout != nil:
			tmo++
		case br.Channel != nil && !br.IsSend:
		default:
			e.refuse("select-branch")
		}
		at = append(at, k)
		k++
	}
	if k != len(in.Args) || tmo > 1 {
		e.refuse("select-form")
	}
	return at
}

func (e *oirEmitter) typeSelectWait(in *oir.Instr, set func(int, *check.TypeInfo)) {
	st := in.Src.(*parse.SelectStmt)
	at := e.selectBranches(st, in)
	sel := &oirSelect{st: st, stash: map[int]string{}, elem: map[int]*check.TypeInfo{}}
	for i, br := range st.Branches {
		if br.Channel == nil {
			continue
		}
		ct := e.ti[in.Args[at[i]].V]
		if ct == nil {
			return // typed on a later pass of the fixed point
		}
		if check.RemoteLinkType(e.l.cr, e.l.cr.Scopes[e.fd], ct) == "RemoteReceiver" {
			continue
		}
		if ct.Callback != nil || e.chanElemLL(ct) == "" {
			e.refuse("select-channel-%s", typeName(ct)) // (a callback's ring: the old path's)
		}
		el := chanElemTI(ct)
		if el == nil || e.l.chanCellWidth(el) != 0 {
			e.refuse("select-elem-%s", typeName(el))
		}
		switch ll := e.llOf(el); {
		case ll == "i64" || ll == "i1" || ll == "i8" || ll == "i32" || ll == "double":
			if e.countedTI(el) {
				e.refuse("select-elem-%s", typeName(el))
			}
		case ll == "ptr" && e.countedTI(el) && e.l.chanEndSide(el) < 0:
			// a counted message (an object, a collection): the reference
			// it carried in flight, kept in its branch's stash for the
			// arm's binding, which owns it (as chan_receive's)
		default:
			e.refuse("select-elem-%s", e.llOf(el))
		}
		sel.elem[i] = el
	}
	if e.selects == nil {
		e.selects = map[*parse.SelectStmt]*oirSelect{}
	}
	e.selects[st] = sel
	set(in.T[0], integralTI)
}

// selectArm finds the select branch whose receive src is, and its select.
func (e *oirEmitter) selectArm(src parse.Node) (*oirSelect, int) {
	for _, sel := range e.selects {
		for i := range sel.st.Branches {
			if parse.Node(sel.st.Branches[i].Recv) == src && sel.st.Branches[i].Recv != nil {
				return sel, i
			}
		}
	}
	return nil, -1
}

func (e *oirEmitter) typeSelectReceive(in *oir.Instr, set func(int, *check.TypeInfo)) bool {
	sel, i := e.selectArm(in.Src)
	if sel == nil {
		return e.selectRecvSrc(in.Src) // its select not typed yet
	}
	el := sel.elem[i]
	if plainIntegral(el) {
		el = integralTI
	}
	set(in.T[0], el)
	return true
}

// selectWait emits the wait of a select; its result is the branch taken.
func (e *oirEmitter) selectWait(in *oir.Instr) {
	l := e.l
	st := in.Src.(*parse.SelectStmt)
	sel := e.selects[st]
	if sel == nil {
		e.refuse("select-untyped")
	}
	at := e.selectBranches(st, in)
	type recv struct {
		i             int
		ch            string
		link          string // the control word of a RemoteReceiver, if any
		elemTy        string
		elem          *check.TypeInfo
		ready, before string
	}
	var recvs []recv
	tmo := -1
	var dur value
	for i, br := range st.Branches {
		if br.Timeout != nil {
			tmo = i
			dur = e.load(in.Args[at[i]].V)
			continue
		}
		operand := in.Args[at[i]].V
		ch := e.load(operand)
		el := sel.elem[i]
		if check.RemoteLinkType(l.cr, l.cr.Scopes[e.fd], e.ti[operand]) == "RemoteReceiver" {
			gl, ok := l.layoutForTypeInfo(e.ti[operand])
			if !ok {
				e.refuse("select-remote-layout")
			}
			field, ok := gl.fieldIndex("token")
			if !ok {
				e.refuse("select-remote-token")
			}
			if gl.fieldTypes[field] != "i64" {
				e.refuse("select-remote-token-%s", gl.fieldTypes[field])
			}
			cell := l.fieldGEP(gl, ch.reg, field)
			token := l.loadField(gl, cell, field, nil)
			recvs = append(recvs, recv{i: i, link: token})
			continue
		}
		recvs = append(recvs, recv{i: i, ch: ch.reg, elemTy: e.llOf(el), elem: el})
		sel.stash[i] = l.lyAlloca(e.llOf(el))
		if e.countedTI(el) {
			// (W3: a load of the stash is the received reference)
			if e.selCells == nil {
				e.selCells = map[string]bool{}
			}
			e.selCells[sel.stash[i]] = true
		}
	}
	n := len(recvs)
	arr := "null"
	if n > 0 {
		// The runtime waits on borrowed controls. Channel addresses are
		// untagged and a remote-link address has its low bit set.
		arr = l.lyAlloca(fmt.Sprintf("[%d x i64]", n))
		for i := range recvs {
			slot, w := e.reg(), e.reg()
			e.emit("%s = getelementptr "+pInb+" i64, ptr %s, i64 %d", slot, arr, i)
			if recvs[i].link != "" {
				e.emit("%s = or i64 %s, 1", w, recvs[i].link)
			} else {
				e.emit("%s = ptrtoint ptr %s to i64", w, recvs[i].ch)
			}
			e.emit("store i64 %s, ptr %s", w, slot)
		}
	}
	slept := ""
	if tmo >= 0 {
		slept = l.lyAlloca("i1")
		e.emit("store i1 false, ptr %s", slept)
	}
	loopL, endL := l.b.FreshLabel("o.sel.loop"), l.b.FreshLabel("o.sel.end")
	pickL, noneL := l.b.FreshLabel("o.sel.pick"), l.b.FreshLabel("o.sel.none")
	e.emit("br label %%%s", loopL)
	l.b.StartBlock(loopL)
	count := "0"
	for i := range recvs {
		rdy, z, next := e.reg(), e.reg(), e.reg()
		if recvs[i].link != "" {
			l.emitRTCallAssign(rdy, "i1 @brava_rt_remote_link_ready(i64 %s)", recvs[i].link)
		} else {
			cn := l.chanLen(recvs[i].ch)
			e.emit("%s = icmp sgt i64 %s, 0", rdy, cn)
		}
		e.emit("%s = zext i1 %s to i64", z, rdy)
		recvs[i].ready, recvs[i].before = rdy, count
		e.emit("%s = add i64 %s, %s", next, count, z)
		count = next
	}
	any := e.reg()
	e.emit("%s = icmp sgt i64 %s, 0", any, count)
	e.emit("br i1 %s, label %%%s, label %%%s", any, pickL, noneL)
	l.b.StartBlock(pickL)
	if n > 0 {
		pick := l.selectRandom(count)
		for i := range recvs {
			r := &recvs[i]
			isPick, take := e.reg(), e.reg()
			e.emit("%s = icmp eq i64 %s, %s", isPick, pick, r.before)
			e.emit("%s = and i1 %s, %s", take, r.ready, isPick)
			bodyL, nextL, gotL := l.b.FreshLabel("o.sel.take"), l.b.FreshLabel("o.sel.next"), l.b.FreshLabel("o.sel.got")
			e.emit("br i1 %s, label %%%s, label %%%s", take, bodyL, nextL)
			l.b.StartBlock(bodyL)
			if r.link != "" {
				// Its exclusive receiver will read the ready result in the
				// branch. A competing arm never consumes a remote value.
				e.store(in.T[0], value{reg: fmt.Sprint(r.i), ty: "i64"})
				e.emit("br label %%%s", endL)
				l.b.StartBlock(nextL)
				continue
			}
			ok, slot := l.chanTryTakeElem(r.ch, r.elem)
			e.emit("br i1 %s, label %%%s, label %%%s", ok, gotL, loopL)
			l.b.StartBlock(gotL)
			v := l.chanSlotValueElem(slot, r.elemTy, r.elem)
			e.emit("store %s %s, ptr %s", v.ty, v.reg, sel.stash[r.i])
			e.store(in.T[0], value{reg: fmt.Sprint(r.i), ty: "i64"})
			e.emit("br label %%%s", endL)
			l.b.StartBlock(nextL)
		}
	}
	e.emit(pUnreachProven) // (the pick is below the count of ready arms: one arm takes it)
	l.b.StartBlock(noneL)
	if tmo >= 0 {
		waitL, tmoL := l.b.FreshLabel("o.sel.wait"), l.b.FreshLabel("o.sel.timeout")
		done := e.reg()
		e.l.b.EmitLoad(ir.Load{Dst: done, Ty: "i1", Addr: slept})
		e.emit("br i1 %s, label %%%s, label %%%s", done, tmoL, waitL)
		l.b.StartBlock(waitL)
		e.emit("store i1 true, ptr %s", slept)
		l.emitRTCall("void @brava_rt_sched_select_arm(ptr %s, i64 %d)", arr, n)
		sleep, ok := l.knownFuncs["Clock_sleep"]
		if !ok || sleep.mangled == "" || dur.ty != "ptr" {
			e.refuse("select-timeout-clock")
		}
		e.emit("call void %s(ptr %s)", sleep.mangled, dur.reg)
		fired := e.reg()
		l.emitRTCallAssign(fired, "i1 @brava_rt_sched_select_disarm()")
		e.emit("br i1 %s, label %%%s, label %%%s", fired, loopL, tmoL)
		l.b.StartBlock(tmoL)
		e.store(in.T[0], value{reg: fmt.Sprint(tmo), ty: "i64"})
		e.emit("br label %%%s", endL)
	} else {
		l.emitRTCall("void @brava_rt_sched_select_wait(ptr %s, i64 %d)", arr, n)
		e.emit("br label %%%s", loopL)
	}
	l.b.StartBlock(endL)
}

// selectReceive is a receiving arm's binding: the value the wait took.
func (e *oirEmitter) selectReceive(in *oir.Instr) bool {
	sel, i := e.selectArm(in.Src)
	if sel == nil {
		return false
	}
	el := sel.elem[i]
	slot := sel.stash[i]
	if slot == "" {
		e.refuse("select-stash")
	}
	r := e.reg()
	e.l.b.EmitLoad(ir.Load{Dst: r, Ty: e.llOf(el), Addr: slot})
	e.store(in.T[0], e.fit(value{reg: r, ty: e.llOf(el)}, el, e.ti[in.T[0]], e.ll[in.T[0]]))
	return true
}

// switchTerm is a TSwitch: the arm of the index's value (0, 1, ...).
func (e *oirEmitter) switchTerm(t *oir.Term) {
	x, _ := e.plain(t.X)
	if x.ty != "i64" {
		e.refuse("switch-%s", x.ty)
	}
	def := e.l.b.FreshLabel("o.sw.none")
	cases := ""
	for i, to := range t.To {
		cases += fmt.Sprintf(" i64 %d, label %%%s", i, blockLabel(to))
	}
	e.emit("switch i64 %s, label %%%s [%s ]", x.reg, def, cases)
	e.l.b.StartBlock(def)
	e.emit(pUnreachProven) // (the index is the arm the OIR chose: 0 .. len(To)-1)
}

// selectRecvSrc: src is a select branch's receive (of a select not typed
// yet): typed on a later pass.
func (e *oirEmitter) selectRecvSrc(src parse.Node) bool {
	found := false
	oir.Walk(e.fd, func(n parse.Node) bool {
		if st, ok := n.(*parse.SelectStmt); ok {
			for _, br := range st.Branches {
				if br.Recv != nil && parse.Node(br.Recv) == src {
					found = true
				}
			}
		}
		return !found
	})
	return found
}
