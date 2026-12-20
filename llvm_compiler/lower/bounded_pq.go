package lower

import (
	"strings"
	"bravac/lower/facts"
	"fmt"

	"bravac/check"
	"bravac/lower/ir"
	"bravac/oir"
	"bravac/parse"
)

// The frame form of a BoundedPriorityQueue local (R-17-BOUNDED-2,
// R-14-NOALLOC-3, finding #1530; the decision of which locals and which
// calls is check.AnalyzeBoundedPQ's, shared with the steady-state scan).
//
// One entry-block alloca of 9 + 5 x Capacity i64 words holds a valid
// PriorityQueue(T) instance, so every operation that only reads the queue
// (count, peek, is_empty) is the ordinary one working on the block's
// address:
//
//	w0..w1   the instance's Store header {descriptor, immortal}
//	w2..w3   the instance: items (the sequence below), issued (the ticket)
//	w4..w5   the sequence's Store header {STORE_RAW_SEQ, immortal}
//	w6..w8   the sequence: length, capacity, data pointer (to w9)
//	w9...    Capacity slots, each a pointer to its entry's value
//	then     Capacity entries of four words: the KeyValue's Store header
//	         {descriptor, immortal}, then its cell (KeyValue(T, Ticket)'s
//	         own, value-representation step 5: the key, the element, and
//	         the value, the enqueue ticket, at their places and storage)
//
// Slot i always points to entry i, so the heap moves entries' fields, never
// pointers; the length is the number of live slots. `q = enqueue(q, e)`
// writes entry n + 1 and sifts up, `dequeue(mutable q)` moves the last
// entry to the root and sifts down, both with the order of Collections'
// `leaves_before` (the element's `<`, then the earlier ticket: R-17-PQ-6).
// The block's counts are immortal, so the walks that retain and release a
// queue are no-ops on it, and the queue is never copied or handed to an
// operation that keeps it (the analysis keeps any such local on the heap).

const (
	pqWLen   = 6 // the sequence's length word
	pqWCap   = 7
	pqWData  = 8
	pqWSlots = 9 // slot i (1-based) is word pqWSlots + i - 1
)

// pqFrame is one frame-form queue.
type pqFrame struct {
	decl  parse.Node // the local's declaration
	ti    *check.TypeInfo
	el    *check.TypeInfo
	cap   int64
	real  bool   // the element is a real: keys compare as doubles
	blk   string // the block's address
	inst  string // the instance: the value of the queue
	pqGL  groupLayout
	entGL groupLayout
	key   int // the entry cell's key and value (ticket) fields
	val   int
}

// words is the block's size: the 9 fixed words, then a slot and an entry
// of four words for each of the capacity.
func (fr *pqFrame) words() int64 { return pqWSlots + check.BoundedPQEntryWords*fr.cap }

// entryBase is the word of the first entry's header.
func (fr *pqFrame) entryBase() int64 { return pqWSlots + fr.cap }

// pqFrames decides the frame-form queue locals of the function being
// emitted and the calls that run in place (oir_emit.go frames).
func (e *oirEmitter) pqFrames() {
	l := e.l
	if l.instSubst != nil || e.nest != nil || functionYields(e.fd) {
		return
	}
	typeOf := func(n parse.Node) *check.TypeInfo {
		var sym *check.Symbol
		if st, ok := n.(*parse.TypedVarDecl); ok {
			sym = l.localDeclSym(st)
		} else {
			sym = l.cr.Symbols[n]
		}
		if sym == nil {
			return nil
		}
		return sym.Type
	}
	an := check.AnalyzeBoundedPQ(l.cr, e.fd, typeOf)
	if len(an.Locals) == 0 {
		return
	}
	e.pqOps = an.Ops
	byName := map[string]*check.PQLocal{}
	dup := map[string]bool{}
	for _, loc := range an.Locals {
		if loc.Reason != "" {
			continue
		}
		if byName[loc.Sym.Name] != nil {
			dup[loc.Sym.Name] = true
		}
		byName[loc.Sym.Name] = loc
	}
	for _, loc := range an.Locals {
		if dup[loc.Sym.Name] && loc.Reason == "" {
			e.refuse("bounded-pq-shadow")
		}
	}
	if len(byName) == 0 {
		return
	}
	e.pqf = map[int]*pqFrame{}
	for v, vr := range e.f.Vars {
		loc := byName[vr.Name]
		if loc == nil || vr.Name == "" || e.ti[v] == nil {
			continue
		}
		if _, isParam := e.params[v]; isParam {
			continue
		}
		ti := loc.Type
		gl, ok := l.layoutForTypeInfo(ti)
		items, okI := gl.fieldIndex("items")
		issued, okT := gl.fieldIndex("issued")
		// the entries' KeyValue(T, Ticket): the instance's own cell
		// (value-representation step 5)
		var kvTI *check.TypeInfo
		for _, f := range ti.Fields {
			if f.Name == "items" {
				kvTI = setElemType(check.AsList(l.instFieldType(ti, f.Type)))
			}
		}
		kv, okK := l.layoutForTypeInfo(kvTI)
		okK = okK && !kv.generic
		key, okKey := kv.fieldIndex("key")
		val, okVal := kv.fieldIndex("value")
		if !ok || !okI || !okT || items != 0 || issued != 1 || len(gl.fieldNames) != 2 ||
			!okK || !okKey || !okVal || key != 0 || val != 1 || len(kv.fieldNames) != 2 {
			e.refuse("bounded-pq-layout")
		}
		// the instance's words are its cell's (cell_layout.go): each field
		// a full word at its declared place; an entry's fields are read
		// and written through the KeyValue instance's own cell, which fits
		// the entry's two words (a scalar element and the ticket)
		for _, i := range []int{items, issued} {
			if gl.slot(i) != i || gl.storeTy(i) != gl.fieldTypes[i] {
				e.refuse("bounded-pq-cell-layout")
			}
		}
		for _, i := range []int{key, val} {
			if t := kv.fieldTypes[i]; t == "ptr" || t == "i128" || isInlineOpt(t) || ir.IsRangeRep(t) || strings.HasPrefix(t, "{") {
				e.refuse("bounded-pq-cell-layout")
			}
		}
		el := check.BoundedPQElem(ti)
		fr := &pqFrame{decl: loc.Decl, ti: ti, el: el, cap: ti.BoundedCap, real: el.Kind == check.TkReal, pqGL: gl, entGL: kv, key: key, val: val}
		if ll := ir.LLVMType(el); ll != "i64" && ll != "double" {
			e.refuse("bounded-pq-element-%s", ll)
		}
		e.pqf[v] = fr
	}
	if len(e.pqf) == 0 {
		return
	}
	// the temporaries a rebinding goes through: `q = enqueue(q, e)` and the
	// initialising `priority_queue()` bind their result to one
	e.pqTmp = map[int]bool{}
	for bi, b := range e.f.Blocks {
		if !e.reach[bi] {
			continue
		}
		for ii, in := range b.Instrs {
			call, ok := in.Src.(*parse.CallExpr)
			if !ok || in.Op != oir.IOp || in.Class != oir.CCall {
				continue
			}
			switch e.pqOps[call] {
			case check.PQOpInit, check.PQOpEnqueue:
				if len(in.T) != 1 {
					e.refuse("bounded-pq-call")
				}
				if fr, _ := e.pqDest(b, ii, in.T[0]); fr == nil {
					e.refuse("bounded-pq-rebind")
				}
				e.pqTmp[in.T[0]] = true
			case check.PQOpDequeue:
				if len(in.Pos) != 1 || e.pqf[in.Pos[0]] == nil {
					e.refuse("bounded-pq-dequeue")
				}
			}
		}
	}
}

// pqDest is the frame queue the result t of instruction ii is moved into
// right after it, past the drops of other variables and t's capacity
// check, and that move; it marks the checks emitted only when asked by
// pqInstr (skip), so the probe in pqFrames leaves them.
func (e *oirEmitter) pqDest(b *oir.Block, ii, t int) (*pqFrame, *oir.Instr) {
	var checks []*oir.Instr
	j := ii + 1
	for j < len(b.Instrs) {
		x := b.Instrs[j]
		if x.Op == oir.IDrop && x.Args[0].V != t {
			j++
			continue
		}
		if x.Op == oir.IOp && x.Class == oir.CCheck && x.What == "bounded" && len(x.Args) == 1 && x.Args[0].V == t {
			checks = append(checks, x)
			j++
			continue
		}
		break
	}
	if j >= len(b.Instrs) || e.uses(t) != 1+len(checks) {
		return nil, nil
	}
	mv := b.Instrs[j]
	if mv.Op != oir.IMove || len(mv.Args) != 1 || mv.Args[0].V != t {
		return nil, nil
	}
	fr := e.pqf[mv.T[0]]
	if fr == nil {
		return nil, nil
	}
	e.pqChecks = checks
	return fr, mv
}

// pqBlocks allocates and initialises the blocks in the entry (emitBody).
func (e *oirEmitter) pqBlocks() {
	l := e.l
	for v, fr := range e.pqf {
		if e.slot[v] == "" {
			continue
		}
		blk := l.lyAlloca(fmt.Sprintf("[%d x i64]", fr.words()))
		fr.blk = blk
		l.emitImmortalHeader(blk, "ptrtoint (ptr "+l.objectDescriptor(fr.pqGL)+" to i64)")
		fr.inst = e.pqWord(fr, "2")
		seq := e.pqWord(fr, fmt.Sprint(pqWLen))
		e.emit("store ptr %s, ptr %s", seq, fr.inst)
		e.emit("store i64 0, ptr %s", e.pqWord(fr, "3"))
		l.emitImmortalHeader(e.pqWord(fr, "4"), storeKindRawSeq)
		e.emit("store i64 0, ptr %s", seq)
		e.emit("store i64 %d, ptr %s", fr.cap, e.pqWord(fr, fmt.Sprint(pqWCap)))
		e.emit("store ptr %s, ptr %s", e.pqWord(fr, fmt.Sprint(pqWSlots)), e.pqWord(fr, fmt.Sprint(pqWData)))
		e.emit("store ptr %s, ptr %s", fr.inst, e.slot[v])
		delete(e.counted, e.slot[v]) // the block owns no reference (W3)
		if l.debugMode && fr.decl != nil && check.DebugBoundedQueueElement(fr.ti) != nil {
			if l.debugBoundedQueues == nil {
				l.debugBoundedQueues = map[string]debugBoundedQueue{}
			}
			l.debugBoundedQueues[check.DebugLocalEditKey(fr.decl)] = debugBoundedQueue{
				capacity: fr.cap, entry: "ptrtoint (ptr " + l.objectDescriptor(fr.entGL) + " to i64)",
			}
		}
	}
	for t := range e.pqTmp {
		if e.slot[t] != "" {
			delete(e.counted, e.slot[t])
		}
	}
}

// pqWord is the address of word idx (a constant or a register) of the block.
func (e *oirEmitter) pqWord(fr *pqFrame, idx string) string {
	r := e.reg()
	e.emit("%s = getelementptr "+pInb+" i64, ptr %s, i64 %s", r, fr.blk, idx)
	return r
}

// pqEntryWord is the address of word k of entry i's value (0 the key, 1
// the ticket; negative the header), i a register holding the 1-based index.
func (e *oirEmitter) pqEntryWord(fr *pqFrame, i string, k int64) string {
	m, a := e.reg(), e.reg()
	e.emit("%s = mul i64 %s, 4", m, i)
	e.emit("%s = add i64 %s, %d", a, m, fr.entryBase()-4+2+k)
	return e.pqWord(fr, a)
}

// pqGet reads field k (0 the key, 1 the ticket) of entry i as an i64
// slot, through the entry cell's layout.
func (e *oirEmitter) pqGet(fr *pqFrame, i string, k int) string {
	f := fr.key
	if k == 1 {
		f = fr.val
	}
	fp := e.l.fieldGEP(fr.entGL, e.pqEntryWord(fr, i, 0), f)
	return slotEncode(e.l.b, value{reg: e.l.loadField(fr.entGL, fp, f, nil), ty: fr.entGL.fieldTypes[f]})
}

// pqPut writes the i64 slot x into field k of entry i.
func (e *oirEmitter) pqPut(fr *pqFrame, i string, k int, x string) {
	f := fr.key
	if k == 1 {
		f = fr.val
	}
	fp := e.l.fieldGEP(fr.entGL, e.pqEntryWord(fr, i, 0), f)
	e.l.storeField(fr.entGL, fp, f, slotDecode(e.l.b, x, fr.entGL.fieldTypes[f]).reg)
}

// pqLess is `a < b` on two element slots.
func (e *oirEmitter) pqLess(fr *pqFrame, a, b string) string {
	r := e.reg()
	if fr.real {
		x, y := e.reg(), e.reg()
		e.emit("%s = bitcast i64 %s to double", x, a)
		e.emit("%s = bitcast i64 %s to double", y, b)
		e.emit("%s = fcmp olt double %s, %s", r, x, y)
		return r
	}
	e.emit("%s = icmp slt i64 %s, %s", r, a, b)
	return r
}

// pqLeavesBefore is Collections' leaves_before on two entries (element,
// ticket): the smaller element, or an equal one enqueued earlier.
func (e *oirEmitter) pqLeavesBefore(fr *pqFrame, ak, at, bk, bt string) string {
	lt1 := e.pqLess(fr, ak, bk)
	lt2 := e.pqLess(fr, bk, ak)
	nlt2, tk, both, r := e.reg(), e.reg(), e.reg(), e.reg()
	e.emit("%s = xor i1 %s, true", nlt2, lt2)
	e.emit("%s = icmp slt i64 %s, %s", tk, at, bt)
	e.emit("%s = and i1 %s, %s", both, nlt2, tk)
	e.emit("%s = or i1 %s, %s", r, lt1, both)
	return r
}

// pqLoad reads the i64 at p.
func (e *oirEmitter) pqLoad(p string) string {
	r := e.reg()
	e.l.b.EmitLoad(ir.Load{Dst: r, Ty: "i64", Addr: p})
	return r
}

// pqReset empties the queue and restarts its tickets: the declaration's
// `priority_queue()`.
func (e *oirEmitter) pqReset(fr *pqFrame) {
	e.emit("store i64 0, ptr %s", e.pqWord(fr, fmt.Sprint(pqWLen)))
	e.emit("store i64 0, ptr %s", e.pqWord(fr, "3"))
}

// pqEnqueue adds the element slot x in place: entry n + 1 is linked and
// written, then sifted up with a hole, the ticket after it issued.
func (e *oirEmitter) pqEnqueue(fr *pqFrame, x string) {
	l := e.l
	lenP := e.pqWord(fr, fmt.Sprint(pqWLen))
	n := e.pqLoad(lenP)
	l.emitInlineFull(n, "sge", fr.cap) // R-17-BOUNDED-3: growth past the capacity
	n1 := e.reg()
	e.emit("%s = add i64 %s, 1", n1, n)
	// link entry n + 1: its header and the slot pointing at it
	hdr := e.pqEntryWord(fr, n1, -2)
	l.emitImmortalHeader(hdr, "ptrtoint (ptr "+l.objectDescriptor(fr.entGL)+" to i64)")
	sa := e.reg()
	e.emit("%s = add i64 %s, %d", sa, n1, pqWSlots-1)
	e.emit("store ptr %s, ptr %s", e.pqEntryWord(fr, n1, 0), e.pqWord(fr, sa))
	tk := e.pqLoad(e.pqWord(fr, "3"))
	// sift up
	pre := l.b.Block.Label
	headL, cmpL, mvL, doneL := l.b.FreshLabel("o.pq_up"), l.b.FreshLabel("o.pq_cmp"), l.b.FreshLabel("o.pq_mv"), l.b.FreshLabel("o.pq_up_done")
	hole, par := "%"+headL+".h", "%"+headL+".par"
	e.emit("br label %%%s", headL)
	l.b.StartBlock(headL)
	e.emit("%s = phi i64 [ %s, %%%s ], [ %s, %%%s ]", hole, n1, pre, par, mvL)
	gt := e.reg()
	e.emit("%s = icmp sgt i64 %s, 1", gt, hole)
	e.emit("br i1 %s, label %%%s, label %%%s", gt, cmpL, doneL)
	l.b.StartBlock(cmpL)
	e.emit("%s = lshr i64 %s, 1", par, hole)
	pk, pt := e.pqGet(fr, par, 0), e.pqGet(fr, par, 1)
	lb := e.pqLeavesBefore(fr, x, tk, pk, pt)
	e.emit("br i1 %s, label %%%s, label %%%s", lb, mvL, doneL)
	l.b.StartBlock(mvL)
	e.pqPut(fr, hole, 0, pk)
	e.pqPut(fr, hole, 1, pt)
	e.emit("br label %%%s", headL)
	l.b.StartBlock(doneL)
	e.pqPut(fr, hole, 0, x)
	e.pqPut(fr, hole, 1, tk)
	e.emit("store i64 %s, ptr %s", n1, lenP)
	// the next ticket; 2**62 enqueues outlast any run, the count saturates there
	lim, inc, nt := e.reg(), e.reg(), e.reg()
	e.emit("%s = icmp slt i64 %s, 4611686018427387903", lim, tk)
	e.emit("%s = add i64 %s, 1", inc, tk)
	e.emit("%s = select i1 %s, i64 %s, i64 %s", nt, lim, inc, tk)
	e.emit("store i64 %s, ptr %s", nt, e.pqWord(fr, "3"))
}

// pqDequeue removes the minimum in place and returns its element slot: the
// last entry moves to the root and sifts down with a hole.
func (e *oirEmitter) pqDequeue(fr *pqFrame) string {
	l := e.l
	lenP := e.pqWord(fr, fmt.Sprint(pqWLen))
	n := e.pqLoad(lenP)
	nonEmpty := e.reg()
	e.emit("%s = icmp sgt i64 %s, 0", nonEmpty, n)
	e.branchPanic(facts.CheckRequire, nonEmpty, "AssertError: require precondition violated in dequeue")
	one := "1"
	front := e.pqGet(fr, one, 0)
	lk, lt := e.pqGet(fr, n, 0), e.pqGet(fr, n, 1)
	n1 := e.reg()
	e.emit("%s = sub i64 %s, 1", n1, n)
	e.emit("store i64 %s, ptr %s", n1, lenP)
	pre := l.b.Block.Label
	headL, bodyL, mvL, doneL := l.b.FreshLabel("o.pq_dn"), l.b.FreshLabel("o.pq_dn_cmp"), l.b.FreshLabel("o.pq_dn_mv"), l.b.FreshLabel("o.pq_dn_done")
	hole, nxt := "%"+headL+".h", "%"+headL+".next"
	e.emit("br label %%%s", headL)
	l.b.StartBlock(headL)
	e.emit("%s = phi i64 [ 1, %%%s ], [ %s, %%%s ]", hole, pre, nxt, mvL)
	child, more := e.reg(), e.reg()
	e.emit("%s = shl i64 %s, 1", child, hole)
	e.emit("%s = icmp sle i64 %s, %s", more, child, n1)
	e.emit("br i1 %s, label %%%s, label %%%s", more, bodyL, doneL)
	l.b.StartBlock(bodyL)
	right := e.reg()
	e.emit("%s = add i64 %s, 1", right, child)
	rk, rt := e.pqGet(fr, right, 0), e.pqGet(fr, right, 1)
	ck, ct := e.pqGet(fr, child, 0), e.pqGet(fr, child, 1)
	rightFirst := e.pqLeavesBefore(fr, rk, rt, ck, ct)
	hasRight, take := e.reg(), e.reg()
	e.emit("%s = icmp sle i64 %s, %s", hasRight, right, n1)
	e.emit("%s = and i1 %s, %s", take, hasRight, rightFirst)
	e.emit("%s = select i1 %s, i64 %s, i64 %s", nxt, take, right, child)
	sk, st := e.reg(), e.reg()
	e.emit("%s = select i1 %s, i64 %s, i64 %s", sk, take, rk, ck)
	e.emit("%s = select i1 %s, i64 %s, i64 %s", st, take, rt, ct)
	down := e.pqLeavesBefore(fr, sk, st, lk, lt)
	e.emit("br i1 %s, label %%%s, label %%%s", down, mvL, doneL)
	l.b.StartBlock(mvL)
	e.pqPut(fr, hole, 0, sk)
	e.pqPut(fr, hole, 1, st)
	e.emit("br label %%%s", headL)
	l.b.StartBlock(doneL)
	e.pqPut(fr, hole, 0, lk)
	e.pqPut(fr, hole, 1, lt)
	return front
}

// pqInstr emits the instructions of a frame-form queue; true when it did.
func (e *oirEmitter) pqInstr(b *oir.Block, ii int, in *oir.Instr) bool {
	if len(e.pqf) == 0 {
		return false
	}
	switch in.Op {
	case oir.IDrop:
		v := in.Args[0].V
		return e.pqf[v] != nil || e.pqTmp[v] // the block is never freed
	case oir.ICopy, oir.IMove:
		if len(in.T) == 1 && e.pqf[in.T[0]] != nil {
			e.refuse("bounded-pq-def") // a queue is written by its operations only
		}
		return false
	case oir.IOp:
	default:
		return false
	}
	call, ok := in.Src.(*parse.CallExpr)
	if !ok || in.Class != oir.CCall {
		return false
	}
	l := e.l
	switch e.pqOps[call] {
	case check.PQOpInit:
		fr, mv := e.pqDest(b, ii, in.T[0])
		e.markPQDest(mv)
		e.pqReset(fr)
		e.store(in.T[0], value{reg: fr.inst, ty: "ptr"})
		return true
	case check.PQOpEnqueue:
		fr, mv := e.pqDest(b, ii, in.T[0])
		if len(in.Pos) != 2 || in.Pos[1] < 0 || e.pqf[in.Pos[0]] != fr {
			e.refuse("bounded-pq-enqueue-shape")
		}
		e.markPQDest(mv)
		ev := e.bindStore(in.Pos[1], e.load(in.Pos[1]), fr.el, e.llOf(fr.el))
		e.pqEnqueue(fr, slotEncode(l.b, ev))
		e.store(in.T[0], value{reg: fr.inst, ty: "ptr"})
		return true
	case check.PQOpDequeue:
		fr := e.pqf[in.Pos[0]]
		front := e.pqDequeue(fr)
		if len(in.T) == 1 && e.slot[in.T[0]] != "" {
			e.store(in.T[0], slotDecode(l.b, front, e.llOf(fr.el)))
		}
		return true
	}
	return false
}

// markPQDest marks the move of a rebinding's temporary into its queue, and
// the capacity check before it, emitted (the in-place operation did both).
func (e *oirEmitter) markPQDest(mv *oir.Instr) {
	e.skip[mv] = true
	for _, c := range e.pqChecks {
		e.skip[c] = true
	}
	e.pqChecks = nil
}
