package lower

import (
	"container/heap"
	"fmt"
	"sort"
	"strings"

	"bravac/lower/ir"
)

// W3 (docs/spec/design/rc_reliability.md section 3): the ownership operations of an
// emitted OIR function, checked on its LLVM text, apart from the OIR. The
// check abstracts the function to its counted slots (the stack slots of
// counted variables: the emitter's facts, from the variables' types) and
// the operations on them: a load names the slot's current reference, a
// retain makes a new owned reference, a release gives one back, a store
// moves a reference into a slot, a `ret` hands one to the caller, an
// in-place operation needs the sole holder. On every path, panic paths
// excluded until P6 (they end in `unreachable`), it verifies by abstract
// interpretation with merge equality that
//
//   - a slot that owns a reference is never overwritten (a leak), and one
//     that does not is never released or moved from (a double release, a
//     use after release);
//   - a reference read from a slot is used (passed, stored, released) only
//     while the slot still holds it;
//   - a borrowed parameter's slot is never released, moved from or
//     overwritten;
//   - an in-place collection operation acts on a fresh value or on one
//     whose sole holding a dominating `brava_store_unique` test proved;
//   - at a return (and at `main`'s exit), no slot owns a reference except
//     a `mutable` parameter's, which is given back owned, and the
//     returned one.
//
// Linear in the function's text: each line is scanned once per visit, and
// a block is revisited only when its entry state changes (the state is a
// finite map of slots to three values). R0's regular-expression W3
// (oir/spike/w3.go) parsed the text with patterns and was half the OIR's
// compile time.

// w3Facts are what the emitter knows from the variables' types.
type w3Facts struct {
	counted map[string]bool // slots of counted variables (a `mutable` parameter's pointer included)
	borrow  map[string]bool // slots of borrowed parameters
	owns    map[string]bool // slots of owned parameters (finding #1277): the caller's reference, owned on entry
	// ownCalls: the callees whose parameters at some positions are owned
	// (`<symbol>$own`): the reference of the operand at such a position
	// moves into the call (the callee drops it or moves it on)
	ownCalls map[string][]bool
	loans    map[string]bool // `mutable` parameters' pointers: owned on entry, given back at exits
	views    map[string]bool // slots of borrowed views (a projection or iterator read as a borrow): no ownership
	packs    map[string]bool // the aggregates of calls of several results: each result read from one carries the reference the callee put in it
	cells    map[string]bool // a select branch's stash of a counted message: a load of it is the received reference
}

func (e *oirEmitter) w3Facts() w3Facts {
	f := w3Facts{counted: e.counted, borrow: e.borrow, owns: e.owns, ownCalls: e.ownCalls, loans: map[string]bool{}, views: map[string]bool{}, packs: e.packs, cells: e.selCells}
	for v := range e.borrowed {
		if e.slot[v] != "" {
			f.views[e.slot[v]] = true
		}
	}
	for _, vs := range e.viewSlots {
		// a borrowed Map iterator's slots: the Map and the ordered view it
		// walks, both read as borrows; a copy the view made is given back
		// by coll_ordered_done at the iterator's drop (finding #2091)
		f.views[vs[0]] = true
		f.views[vs[1]] = true
	}
	for _, p := range e.f.Params {
		if p.Loan && e.slot[p.V] != "" && e.counted[e.slot[p.V]] {
			f.loans[e.slot[p.V]] = true
		}
	}
	return f
}

const (
	w3Empty  = 0
	w3Owned  = 1
	w3Borrow = 2
	w3Null   = 3 // holds null (a NONE, an exhausted iterator's element): owns nothing, and releasing it is a no-op
)

type w3Slot struct {
	st  byte
	ver int
}

type w3State struct {
	slots  map[string]w3Slot
	unique map[string]bool // registers proved sole holders on this path
	// what each register holds on this path (finding #977: a register's
	// slot is the one its store made on the path being checked); a
	// register used only in the block that defines it leaves the state
	// at that block's end
	regs map[string]*w3Reg
}

func (s *w3State) clone() *w3State {
	n := &w3State{slots: make(map[string]w3Slot, len(s.slots)), unique: make(map[string]bool, len(s.unique)),
		regs: make(map[string]*w3Reg, len(s.regs))}
	for k, v := range s.slots {
		n.slots[k] = v
	}
	for k := range s.unique {
		n.unique[k] = true
	}
	copies := make(map[*w3Reg]*w3Reg, len(s.regs)) // two registers of one reference stay one (ptrtoint)
	for k, v := range s.regs {
		c, ok := copies[v]
		if !ok {
			cv := *v
			c = &cv
			copies[v] = c
		}
		n.regs[k] = c
	}
	return n
}

// w3Reg is what a register holds: an alias of a slot's reference (at a
// version), or an owned reference of its own (a call's result, a retain).
type w3Reg struct {
	slot  string
	ver   int
	owned bool
}

type w3 struct {
	f    w3Facts
	fn   *ir.Function
	errs []string
	// local: the registers each block defines that no other block uses
	local [][]string
	// defs: each register's defining instruction body (the whole text)
	defs  map[string]string
	label map[string]int
	in    []*w3State
	ids   map[string]int // program point -> version (stable across visits)
	edges map[[2]int]*w3State
	preds map[int][]int // each block's predecessors with an edge state, in block order
	seen  []bool        // the blocks visited at least once
}

// vid is the version of a reference stored at a program point: the same
// point gives the same version on every visit, so the fixed point exists.
func (w *w3) vid(key string) int {
	if v, ok := w.ids[key]; ok {
		return v
	}
	w.ids[key] = len(w.ids) + 1
	return len(w.ids)
}

func oirW3(fn *ir.Function, facts w3Facts) []string {
	w := &w3{f: facts, fn: fn, label: map[string]int{}, ids: map[string]int{}, edges: map[[2]int]*w3State{}, preds: map[int][]int{}}
	for i, b := range fn.Blocks {
		w.label[b.Label] = i
	}
	w.localRegs()
	w.defs = map[string]string{}
	for _, b := range fn.Blocks {
		for _, line := range b.Lines {
			if res, body := w3Split(line); res != "" {
				w.defs[res] = body
			}
		}
	}
	w.in = make([]*w3State, len(fn.Blocks))
	entry := &w3State{slots: map[string]w3Slot{}, unique: map[string]bool{}, regs: map[string]*w3Reg{}}
	for s := range facts.counted {
		st := w3Empty
		if facts.loans[s] {
			st = w3Owned
		}
		entry.slots[s] = w3Slot{st: byte(st)}
	}
	w.in[0] = entry
	w.edges[[2]int{-1, 0}] = entry
	w.preds[0] = []int{-1}
	w.seen = make([]bool, len(fn.Blocks))
	// the worklist is taken in reverse postorder (finding #1253): a block
	// is visited only once every block before it in that order that is
	// waiting has been, so a change made before a loop reaches the loop
	// as one wave. Taken first-in first-out, two waves of different
	// states (one from a block outside the loop whose state was still
	// settling, one from the loop's back edge) could chase each other
	// around a loop long enough to hold both, each visit of the header
	// joining the newest edge of one with the newest of the other, and
	// the iteration never ended. The order changes only when a block is
	// visited, never what a visit checks or the states it joins.
	rank := w.rpoRank()
	work := &w3Work{rank: rank}
	work.push(0)
	queued := map[int]bool{0: true}
	visits := 0
	for work.Len() > 0 && len(w.errs) < 8 {
		bi := work.pop()
		queued[bi] = false
		if visits++; visits > 64*len(fn.Blocks)+64 {
			w.errf("W3 does not reach a fixed point (block %s)", fn.Blocks[bi].Label)
			break
		}
		{
			// the block's entry state is joined once per visit, from the
			// edges recorded so far (joining at every edge update made a
			// block of many predecessors, a landing every word test reaches,
			// quadratic in them); the entry block's first edge is the
			// function's entry state
			n := w.joinIn(bi, fn.Blocks[bi].Label)
			if w.seen[bi] && w.in[bi] != nil && w.in[bi].equal(n) {
				continue
			}
			w.in[bi] = n
		}
		w.seen[bi] = true
		outs := w.block(bi, w.in[bi].clone())
		for _, o := range outs {
			ti, ok := w.label[o.to]
			if !ok {
				w.errf("branch to unknown label %s", o.to)
				continue
			}
			if _, seen := w.edges[[2]int{bi, ti}]; !seen {
				ps := w.preds[ti]
				i := sort.SearchInts(ps, bi)
				ps = append(ps, 0)
				copy(ps[i+1:], ps[i:])
				ps[i] = bi
				w.preds[ti] = ps
			}
			if prev, ok := w.edges[[2]int{bi, ti}]; ok && prev.equal(o.st) && w.seen[ti] {
				continue
			}
			w.edges[[2]int{bi, ti}] = o.st
			if !queued[ti] {
				queued[ti] = true
				work.push(ti)
			}
		}
	}
	return w.errs
}

// w3Work is the worklist: the queued blocks, the one first in reverse
// postorder taken first.
type w3Work struct {
	rank []int // each block's position in reverse postorder
	h    []int
}

func (q *w3Work) Len() int           { return len(q.h) }
func (q *w3Work) Less(i, j int) bool { return q.rank[q.h[i]] < q.rank[q.h[j]] }
func (q *w3Work) Swap(i, j int)      { q.h[i], q.h[j] = q.h[j], q.h[i] }
func (q *w3Work) Push(x any)         { q.h = append(q.h, x.(int)) }
func (q *w3Work) Pop() any {
	x := q.h[len(q.h)-1]
	q.h = q.h[:len(q.h)-1]
	return x
}
func (q *w3Work) push(bi int) { heap.Push(q, bi) }
func (q *w3Work) pop() int    { return heap.Pop(q).(int) }

// rpoRank numbers the blocks in reverse postorder of a depth-first walk
// from the entry over the terminators' successors (in the order they are
// written); a block the walk does not reach comes after every one it does.
func (w *w3) rpoRank() []int {
	n := len(w.fn.Blocks)
	succ := make([][]int, n)
	for bi, b := range w.fn.Blocks {
		for k := len(b.Lines) - 1; k >= 0; k-- {
			_, body := w3Split(b.Lines[k])
			if strings.HasPrefix(body, "br ") || strings.HasPrefix(body, "switch ") {
				for _, lb := range w3Labels(body) {
					if ti, ok := w.label[lb]; ok {
						succ[bi] = append(succ[bi], ti)
					}
				}
				break
			}
			if body != "" {
				break
			}
		}
	}
	post := make([]int, 0, n)
	state := make([]byte, n) // 0 new, 1 on the walk, 2 done
	type frame struct{ b, next int }
	if n > 0 {
		stack := []frame{{0, 0}}
		state[0] = 1
		for len(stack) > 0 {
			top := &stack[len(stack)-1]
			if top.next < len(succ[top.b]) {
				t := succ[top.b][top.next]
				top.next++
				if state[t] == 0 {
					state[t] = 1
					stack = append(stack, frame{t, 0})
				}
				continue
			}
			state[top.b] = 2
			post = append(post, top.b)
			stack = stack[:len(stack)-1]
		}
	}
	rank := make([]int, n)
	for i := range rank {
		rank[i] = n + i
	}
	for i, b := range post {
		rank[b] = len(post) - 1 - i
	}
	return rank
}

// w3Labels lists the `label %x` targets of a terminator, in order.
func w3Labels(body string) []string {
	var labels []string
	for k := strings.Index(body, "label %"); k >= 0; {
		rest := body[k+len("label %"):]
		j := 0
		for j < len(rest) && rest[j] != ',' && rest[j] != ' ' && rest[j] != ']' {
			j++
		}
		labels = append(labels, rest[:j])
		n := strings.Index(rest[j:], "label %")
		if n < 0 {
			break
		}
		k = len(body) - len(rest) + j + n
	}
	return labels
}

type w3Out struct {
	to string
	st *w3State
}

func (w *w3) errf(format string, a ...any) {
	if len(w.errs) < 8 {
		w.errs = append(w.errs, fmt.Sprintf(format, a...))
	}
}

// joinIn is the entry state of block ti: the states of its incoming
// edges seen so far, merged. Merge equality on ownership (a slot owned on
// one edge and not on another is a violation); a slot whose versions
// differ gets the join's own version; the proved sole holders are those
// of every edge.
func (w *w3) joinIn(ti int, label string) *w3State {
	var out *w3State
	for _, pi := range w.preds[ti] {
		g := w.edges[[2]int{pi, ti}]
		if out == nil {
			out = g.clone()
			continue
		}
		for s, h := range out.slots {
			gs := g.slots[s]
			if (h.st == w3Owned && gs.st == w3Null) || (h.st == w3Null && gs.st == w3Owned) {
				// a reference on one path, null on the other: owned (its
				// release is a no-op where it is null)
				out.slots[s] = w3Slot{st: w3Owned, ver: w.vid("m:" + label + ":" + s)}
				continue
			}
			if (h.st == w3Owned) != (gs.st == w3Owned) {
				w.errf("at %s: slot %s is owned on one incoming path and not on another", label, s)
				continue
			}
			if (h.st == w3Null) != (gs.st == w3Null) {
				out.slots[s] = w3Slot{st: w3Empty} // null on one path, given up on the other
				continue
			}
			if h.ver != gs.ver && h.st != w3Empty {
				out.slots[s] = w3Slot{st: h.st, ver: w.vid("m:" + label + ":" + s)}
			}
		}
		for r := range out.unique {
			if !g.unique[r] {
				delete(out.unique, r)
			}
		}
		for r, a := range out.regs {
			if b, ok := g.regs[r]; !ok || *a != *b {
				delete(out.regs, r) // what it holds differs by path: nothing known
			}
		}
	}
	// a version this join once minted stays (the join is monotone, so the
	// fixed point exists): when the edges come to agree on a version after
	// they disagreed, the slot keeps the join's own
	if prev := w.in[ti]; prev != nil {
		for k, v := range out.slots {
			m := w.vid("m:" + label + ":" + k)
			if p := prev.slots[k]; p.ver == m && p.st == v.st && v.st != w3Empty && v.ver != m {
				out.slots[k] = w3Slot{st: v.st, ver: m}
				// every edge holds the one reference v.ver: a register
				// every edge has as an alias of it aliases the slot's
				// reference under the join's version (finding #1070: the
				// slot was renamed and its aliases were not)
				for r, a := range out.regs {
					if !a.owned && a.slot == k && a.ver == v.ver {
						out.regs[r] = &w3Reg{slot: k, ver: m}
					}
				}
			}
		}
	}
	// an empty slot holds no reference: its version is no fact
	for k, v := range out.slots {
		if v.st == w3Empty {
			out.slots[k] = w3Slot{}
		}
	}
	return out
}

func (s *w3State) equal(o *w3State) bool {
	if len(s.slots) != len(o.slots) || len(s.unique) != len(o.unique) || len(s.regs) != len(o.regs) {
		return false
	}
	for k, v := range s.regs {
		if p, ok := o.regs[k]; !ok || *p != *v {
			return false
		}
	}
	for k, v := range s.slots {
		if o.slots[k] != v {
			return false
		}
	}
	for k := range s.unique {
		if !o.unique[k] {
			return false
		}
	}
	return true
}

// fields splits an instruction line into its result register (or "") and
// its body.
func w3Split(line string) (string, string) {
	line = strings.TrimSpace(ir.Plain(line))
	if strings.HasPrefix(line, "%") {
		if i := strings.Index(line, " = "); i > 0 {
			body := line[i+3:]
			if rest, ok := strings.CutPrefix(body, "load volatile ptr,"); ok {
				body = "load ptr," + rest
			}
			return line[:i], body
		}
	}
	if rest, ok := strings.CutPrefix(line, "store volatile ptr "); ok {
		line = "store ptr " + rest
	}
	return "", line
}

// w3Regs lists the `%` registers a body names, in order (labels and the
// slots themselves included; callers filter).
func w3Regs(body string) []string {
	var out []string
	for i := 0; i < len(body); i++ {
		if body[i] != '%' {
			continue
		}
		j := i + 1
		for j < len(body) {
			c := body[j]
			if c == ',' || c == ')' || c == ' ' || c == ']' || c == '(' {
				break
			}
			j++
		}
		out = append(out, body[i:j])
		i = j
	}
	return out
}

// calleeOf is the `@name` a call body calls.
func w3Callee(body string) string {
	i := strings.Index(body, "@")
	if i < 0 {
		return ""
	}
	j := strings.IndexByte(body[i:], '(')
	if j < 0 {
		return ""
	}
	return body[i : i+j]
}

func w3Args(body string) []string {
	i := strings.IndexByte(body, '(')
	j := strings.LastIndexByte(body, ')')
	if i < 0 || j < i {
		return nil
	}
	return w3Regs(body[i+1 : j])
}

// w3ArgReg is one argument of a call: its text and its register ("" for a
// constant).
type w3ArgReg struct {
	full string
	reg  string
}

// w3ArgRegs lists a call's arguments in order, a constant's register empty.
func w3ArgRegs(body string) []w3ArgReg {
	i := strings.IndexByte(body, '(')
	j := strings.LastIndexByte(body, ')')
	if i < 0 || j < i {
		return nil
	}
	var out []w3ArgReg
	for _, a := range splitTop(body[i+1 : j]) {
		f := strings.Fields(a)
		r := ""
		if len(f) > 0 && strings.HasPrefix(f[len(f)-1], "%") {
			r = f[len(f)-1]
		}
		out = append(out, w3ArgReg{full: a, reg: r})
	}
	return out
}

func (w *w3) live(st *w3State, r string, at string) {
	a := st.regs[r]
	if a == nil || a.owned {
		return
	}
	s := st.slots[a.slot]
	if s.st == w3Empty || s.ver != a.ver {
		w.errf("%s: %s reads the reference of %s after the slot gave it up", at, r, a.slot)
	}
}

func (w *w3) block(bi int, st *w3State) []w3Out {
	b := w.fn.Blocks[bi]
	at := func(i int) string { return fmt.Sprintf("%s:%d", b.Label, i) }
	lastCall := ""
	// P6 (oir_p6.go): the state before the last call, while the lines
	// after it are the panic word's test: on the panic edge the call
	// consumed nothing (a raise leaves its operands to the caller, the
	// OIR's rule for a panic edge) and defined nothing
	var p6Pre *w3State
	for i, line := range b.Lines {
		res, body := w3Split(line)
		if p6Pre != nil && !strings.HasPrefix(body, "call ") && !strings.Contains(line, "%p6w.") && !strings.Contains(line, "%p6z.") && !strings.Contains(line, "%p6s.") {
			p6Pre = nil
		}
		if res != "" {
			// a (re)definition: a register holds only what this line makes
			// it hold (a block revisited by the fixed point redefines it)
			delete(st.regs, res)
		}
		op := body
		if k := strings.IndexByte(body, ' '); k > 0 {
			op = body[:k]
		}
		switch op {
		case "load":
			// load ptr, ptr %S
			regs := w3Regs(body)
			if len(regs) == 1 && strings.HasPrefix(body, "load ptr,") && w.f.counted[regs[0]] {
				s := st.slots[regs[0]]
				st.regs[res] = &w3Reg{slot: regs[0], ver: s.ver}
			}
			if len(regs) == 1 && strings.HasPrefix(body, "load ptr,") && w.f.cells[regs[0]] {
				st.regs[res] = &w3Reg{owned: true} // the received message's reference
			}
			if len(regs) == 1 && res != "" && strings.HasPrefix(body, "load ptr,") && !w.f.counted[regs[0]] && i+1 < len(b.Lines) {
				// a field moved out of its object (rule T's take, take.go:
				// the load, then the field cleared): the field's reference
				// passes to the register
				if _, next := w3Split(b.Lines[i+1]); next == "store ptr null, ptr "+regs[0] {
					st.regs[res] = &w3Reg{owned: true}
				}
			}
			if len(regs) == 1 && res != "" && strings.HasPrefix(body, "load i64, ptr ") && i+1 < len(b.Lines) {
				// a payload word moved out of its box (withFail's
				// with-value: the load, then the box's word cleared):
				// the box's reference passes to the binding
				for k := i + 1; k < len(b.Lines) && k <= i+2; k++ {
					// (the word's decoding, an inttoptr, may come between)
					if _, next := w3Split(b.Lines[k]); next == "store i64 0, ptr "+regs[0] {
						st.regs[res] = &w3Reg{owned: true}
						break
					}
				}
			}
		case "store":
			regs := w3Regs(body)
			if len(regs) == 0 || !strings.HasPrefix(body, "store ptr ") {
				for _, r := range regs {
					w.live(st, r, at(i))
				}
				continue
			}
			dst := regs[len(regs)-1]
			if w.f.views[dst] {
				for _, r := range regs[:len(regs)-1] {
					w.live(st, r, at(i))
				}
				continue
			}
			if !w.f.counted[dst] {
				// a store into the heap (an object's field): a counted
				// reference moves there
				for _, r := range regs[:len(regs)-1] {
					w.live(st, r, at(i))
					a := st.regs[r]
					switch {
					case a == nil:
					case a.owned:
						a.owned = false
						delete(st.regs, r)
					default:
						switch st.slots[a.slot].st {
						case w3Borrow:
							w.errf("%s: the borrowed reference of %s is stored without a copy", at(i), a.slot)
						case w3Owned:
							st.slots[a.slot] = w3Slot{st: w3Empty, ver: w.vid(fmt.Sprintf("%s:%d:%s", b.Label, i, a.slot))}
						}
					}
				}
				continue
			}
			ds := st.slots[dst]
			if strings.HasPrefix(body, "store ptr null,") {
				if ds.st == w3Owned && w.f.loans[dst] {
					// rule L (emitCall): a `mutable` parameter's slot cleared
					// as a call takes its reference: the reference moves out
					// of the slot into the registers that read it, which the
					// call then consumes
					var moved *w3Reg
					for r, a := range st.regs {
						if !a.owned && a.slot == dst && a.ver == ds.ver {
							if moved == nil {
								moved = &w3Reg{owned: true}
							}
							st.regs[r] = moved
						}
					}
					if moved != nil {
						st.slots[dst] = w3Slot{st: w3Null, ver: w.vid(fmt.Sprintf("%s:%d:%s", b.Label, i, dst))}
						continue
					}
				}
				if ds.st == w3Owned {
					w.errf("%s: %s is cleared while it owns a reference", at(i), dst)
				}
				st.slots[dst] = w3Slot{st: w3Null, ver: w.vid(fmt.Sprintf("%s:%d:%s", b.Label, i, dst))}
				continue
			}
			src := regs[0]
			if ds.st == w3Borrow {
				w.errf("%s: the borrowed parameter's slot %s is overwritten", at(i), dst)
			}
			a := st.regs[src]
			switch {
			case a == nil && w.f.owns[dst] && (ds.st == w3Empty || ds.st == w3Null):
				// an owned parameter's incoming value (entry)
				st.slots[dst] = w3Slot{st: w3Owned, ver: w.vid(fmt.Sprintf("%s:%d:%s", b.Label, i, dst))}
				continue
			case a == nil && w.f.borrow[dst] && (ds.st == w3Empty || ds.st == w3Null):
				// the parameter's incoming value (entry)
				st.slots[dst] = w3Slot{st: w3Borrow, ver: w.vid(fmt.Sprintf("%s:%d:%s", b.Label, i, dst))}
				continue
			case a == nil:
				w.errf("%s: %s stores %s, a reference no one owns", at(i), dst, src)
				continue
			case a.owned:
				a.owned = false // its reference moves into the slot
			case a.slot == dst:
				w.live(st, src, at(i))
				continue // stored back unchanged
			default:
				w.live(st, src, at(i))
				ss := st.slots[a.slot]
				if ss.st == w3Borrow {
					w.errf("%s: %s takes the borrowed reference of %s without a copy", at(i), dst, a.slot)
				}
				st.slots[a.slot] = w3Slot{st: w3Empty, ver: w.vid(fmt.Sprintf("%s:%d:%s", b.Label, i, a.slot))} // moved out
			}
			if ds.st == w3Owned {
				w.errf("%s: %s is overwritten while it owns a reference (a leak)", at(i), dst)
			}
			st.slots[dst] = w3Slot{st: w3Owned, ver: w.vid(fmt.Sprintf("%s:%d:%s", b.Label, i, dst))}
			st.regs[src] = &w3Reg{slot: dst, ver: st.slots[dst].ver}
		case "call":
			// (the status ABI: a callee's no-raise symbol is the function
			// itself, and a status slot argument is no operand;
			// oir_p6_status.go; so is its unchecked twin `.leaf`,
			// p6StackTwins)
			callee := strings.TrimSuffix(strings.TrimSuffix(w3Callee(body), SuffixNR), SuffixLeaf)
			args := w3Args(body)
			if len(args) > 0 && (strings.HasPrefix(args[0], "%p6.sa") || args[0] == "%p6.st") {
				args = args[1:]
			}
			lastCall = callee
			p6Pre = nil
			if i+1 < len(b.Lines) && (strings.Contains(b.Lines[i+1], p6Word) || strings.Contains(b.Lines[i+1], "%p6s.")) || strings.HasPrefix(res, "%p6s.") {
				// (the word's test, or the status's: oir_p6_status.go)
				p6Pre = st.clone()
			}
			switch {
			case (callee == "@brava_rt_panic_typed" || callee == "@brava_rt_panic_user" || callee == "@brava_rt_panic_value" || callee == "@brava_rt_panic") && len(args) > 0:
				// a raise: the payload moves into the panic's state (the
				// record holds it, D-RC-14), as a store into the heap
				cell := args[0]
				w.live(st, cell, at(i))
				if a := st.regs[cell]; a != nil {
					switch {
					case a.owned:
						a.owned = false
						delete(st.regs, cell)
					case st.slots[a.slot].st == w3Owned:
						st.slots[a.slot] = w3Slot{st: w3Empty, ver: w.vid(fmt.Sprintf("%s:%d:%s", b.Label, i, a.slot))}
					}
				}
				args = args[1:]
			case strings.HasPrefix(callee, "@brava_held_retain.") || strings.HasPrefix(callee, "@brava_part_retain_") || callee == "@brava_rt_chan_retain":
				// (a channel end's reference, R-13-CLIFE-1: its side is a
				// constant operand)
				if len(args) == 1 {
					w.live(st, args[0], at(i))
					if a := st.regs[args[0]]; a != nil && !a.owned && st.slots[a.slot].st == w3Empty {
						w.errf("%s: retain of a released reference", at(i))
					}
					// a new reference of its own (a field, an element read);
					// a second holder ends a sole holding
					st.regs[args[0]] = &w3Reg{owned: true}
					delete(st.unique, args[0])
				}
				continue
			case strings.HasPrefix(callee, "@brava_held_release.") || strings.HasPrefix(callee, "@brava_part_release_") || callee == "@brava_rt_chan_release" ||
				callee == "@brava_token_free":
				// (a take's token: its cell freed, its fields moved out
				// before, take.go)
				if len(args) == 1 {
					a := st.regs[args[0]]
					if a == nil {
						continue // not a counted slot's: the walk checks null itself
					}
					if a.owned {
						a.owned = false
						delete(st.regs, args[0])
						continue
					}
					s := st.slots[a.slot]
					switch {
					case s.st == w3Null && s.ver == a.ver:
						// releasing null: nothing
					case s.st == w3Borrow:
						w.errf("%s: the borrowed parameter %s is released", at(i), a.slot)
					case s.st == w3Empty || s.ver != a.ver:
						w.errf("%s: %s releases the reference of %s, which the slot no longer owns (a double release)", at(i), args[0], a.slot)
					default:
						st.slots[a.slot] = w3Slot{st: w3Empty, ver: w.vid(fmt.Sprintf("%s:%d:%s", b.Label, i, a.slot))}
					}
				}
				continue
			case callee == "@brava_store_unique" || callee == "@brava_store_pair":
				// (pair: an element's count of 2, its container's slot and
				// its own read, tested under its container's sole holding,
				// rebind.go elemUpdate)
				for _, r := range args {
					w.live(st, r, at(i))
				}
				if res != "" && len(args) == 1 {
					st.regs["?u"+res] = &w3Reg{slot: args[0]}
				}
				continue
			case strings.HasPrefix(callee, "@brava_rt_coll_put") && len(args) >= 3:
				// a Map put (coll_put, _str, _eq, _unique*, _persistent*):
				// the value cell (the third argument) moves into the
				// entry's slot
				if !strings.Contains(callee, "persistent") {
					a := st.regs[args[0]]
					if a != nil && !a.owned && !st.unique[args[0]] && !strings.Contains(callee, "unique") {
						w.errf("%s: %s updates %s's value in place without the sole holding (D-RC-4)", at(i), callee, a.slot)
					}
				}
				// the key (the second argument) moves into the entry too
				// (a counted key; the kernel drops it when an equal key is there)
				if a := st.regs[args[1]]; a != nil {
					w.live(st, args[1], at(i))
					switch {
					case a.owned:
						a.owned = false
						delete(st.regs, args[1])
					case st.slots[a.slot].st == w3Borrow:
						w.errf("%s: the borrowed reference of %s is stored without a copy", at(i), a.slot)
					case st.slots[a.slot].st == w3Owned:
						st.slots[a.slot] = w3Slot{st: w3Empty, ver: w.vid(fmt.Sprintf("%s:%d:%s", b.Label, i, a.slot))}
					}
				}
				cell := args[2]
				w.live(st, cell, at(i))
				if a := st.regs[cell]; a != nil {
					switch {
					case a.owned:
						a.owned = false
						delete(st.regs, cell)
					case st.slots[a.slot].st == w3Borrow:
						w.errf("%s: the borrowed reference of %s is stored without a copy", at(i), a.slot)
					case st.slots[a.slot].st == w3Owned:
						st.slots[a.slot] = w3Slot{st: w3Empty, ver: w.vid(fmt.Sprintf("%s:%d:%s", b.Label, i, a.slot))}
					}
				}
				args = append(args[:1:1], args[3:]...)
			case (callee == "@brava_rt_seq_slice_inplace" || callee == "@brava_rt_set_merge_inplace" ||
				callee == "@brava_rt_set_filter_inplace" || callee == "@brava_rt_coll_merge_inplace") && len(args) >= 1:
				// an in-place rebinding kernel (findings #2271, #2272): the
				// collection updated is its holder's alone
				if a := st.regs[args[0]]; a != nil && !a.owned && !st.unique[args[0]] {
					w.errf("%s: %s updates %s's value in place without the sole holding (D-RC-4)", at(i), callee, a.slot)
				}
			case (callee == "@brava_rt_set_add_inplace_eq" || callee == "@brava_rt_set_add_eq") && len(args) >= 2:
				// a Set add by an equality function: the element cell (the
				// second argument) moves into the Set, which drops it when
				// an equal element is there
				if callee == "@brava_rt_set_add_inplace_eq" {
					a := st.regs[args[0]]
					if a != nil && !a.owned && !st.unique[args[0]] {
						w.errf("%s: %s updates %s's value in place without the sole holding (D-RC-4)", at(i), callee, a.slot)
					}
				}
				cell := args[1]
				w.live(st, cell, at(i))
				if a := st.regs[cell]; a != nil {
					switch {
					case a.owned:
						a.owned = false
						delete(st.regs, cell)
					case st.slots[a.slot].st == w3Borrow:
						w.errf("%s: the borrowed reference of %s is stored without a copy", at(i), a.slot)
					case st.slots[a.slot].st == w3Owned:
						st.slots[a.slot] = w3Slot{st: w3Empty, ver: w.vid(fmt.Sprintf("%s:%d:%s", b.Label, i, a.slot))}
					}
				}
				args = append(args[:1:1], args[2:]...)
			case callee == "@brava_rt_seq_append" || callee == "@brava_seq_slot_put" || callee == "@brava_rt_seq_append_raw" || callee == "@brava_rt_seq_append_persistent" ||
				callee == "@brava_rt_seq_prepend_inplace" || callee == "@brava_rt_seq_insert_inplace" || callee == "@brava_rt_seq_insert_persistent":
				if len(args) > 0 && callee != "@brava_rt_seq_append_persistent" && callee != "@brava_rt_seq_insert_persistent" {
					a := st.regs[args[0]]
					if a != nil && !a.owned && !st.unique[args[0]] {
						w.errf("%s: %s updates %s's value in place without the sole holding (D-RC-4)", at(i), callee, a.slot)
					}
				}
				// the cell (the last argument) moves into the collection's
				// slot, as a store into the heap: a counted reference goes
				// with it
				if len(args) > 1 {
					cell := args[len(args)-1]
					w.live(st, cell, at(i))
					if a := st.regs[cell]; a != nil {
						switch {
						case a.owned:
							a.owned = false
							delete(st.regs, cell)
						case st.slots[a.slot].st == w3Borrow:
							w.errf("%s: the borrowed reference of %s is stored without a copy", at(i), a.slot)
						case st.slots[a.slot].st == w3Owned:
							st.slots[a.slot] = w3Slot{st: w3Empty, ver: w.vid(fmt.Sprintf("%s:%d:%s", b.Label, i, a.slot))}
						}
					}
					args = args[:len(args)-1]
				}
			}
			if mask := w.f.ownCalls[callee]; mask != nil {
				// the operands at the owned positions move into the call
				// (finding #1277), as a store into the heap
				regs := w3ArgRegs(body)
				if len(regs) > 0 && (strings.HasPrefix(regs[0].reg, "%p6.sa") || regs[0].reg == "%p6.st") {
					regs = regs[1:]
				}
				moved := map[string]bool{}
				for k, ar := range regs {
					if k >= len(mask) || !mask[k] || ar.reg == "" {
						continue
					}
					moved[ar.reg] = true
					w.live(st, ar.reg, at(i))
					// (on the call's panic edge too: the callee has taken the
					// operands, Instr.Takes)
					for _, state := range []*w3State{st, p6Pre} {
						if state == nil {
							continue
						}
						if a := state.regs[ar.reg]; a != nil {
							switch {
							case a.owned:
								a.owned = false
								delete(state.regs, ar.reg)
							case state.slots[a.slot].st == w3Borrow:
								if state == st {
									w.errf("%s: the borrowed reference of %s is passed to an owned parameter without a copy", at(i), a.slot)
								}
							case state.slots[a.slot].st == w3Owned:
								state.slots[a.slot] = w3Slot{st: w3Empty, ver: w.vid(fmt.Sprintf("%s:%d:%s", b.Label, i, a.slot))}
							}
						}
					}
				}
				rest := args[:0:0]
				for _, r := range args {
					if !moved[r] {
						rest = append(rest, r)
					}
				}
				args = rest
			}
			for _, r := range args {
				w.live(st, r, at(i))
			}
			if res != "" && strings.HasPrefix(body, "call ptr ") && !strings.Contains(callee, SuffixBor) {
				// (a projection's borrowing variant returns a reference its
				// argument's object holds: no one owns it, borrow_result.go)
				st.regs[res] = &w3Reg{owned: true}
				if w3IsClone(callee) {
					// a copy is fresh storage of count one: it stays its
					// sole holder's once stored in a slot (D-RC-4)
					st.unique[res] = true
				}
			}
			if res != "" && (callee == "@brava_rt_chan_receive" || callee == "@brava_rt_task_join") {
				// the received message's word: the reference it carried
				// in flight passes to the receiver (R-13-CLIFE-1); a
				// joined task's result word: the reference its function
				// returned passes to the joiner (R-13-JOIN-1)
				st.regs[res] = &w3Reg{owned: true}
			}
		case "insertvalue":
			// a result put into the aggregate of several results
			// (retSeveral, finding #1092): a counted reference moves into
			// it, as a store into the heap; the aggregate goes to the caller
			regs := w3Regs(body)
			if len(regs) > 0 && strings.Contains(body, ", ptr %") {
				cell := regs[len(regs)-1]
				w.live(st, cell, at(i))
				if a := st.regs[cell]; a != nil {
					switch {
					case a.owned:
						a.owned = false
						delete(st.regs, cell)
					case st.slots[a.slot].st == w3Borrow:
						w.errf("%s: the borrowed reference of %s is returned without a copy", at(i), a.slot)
					case st.slots[a.slot].st == w3Owned:
						st.slots[a.slot] = w3Slot{st: w3Empty, ver: w.vid(fmt.Sprintf("%s:%d:%s", b.Label, i, a.slot))}
					}
				}
			}
		case "extractvalue":
			// a result read from the aggregate of a call of several
			// results (unpack): the reference the callee put there passes
			// to the caller
			regs := w3Regs(body)
			if res != "" && len(regs) == 1 && w.f.packs[regs[0]] && strings.HasPrefix(body, "extractvalue {") {
				if el := splitAggregate(body[len("extractvalue ") : strings.LastIndex(body, "}")+1]); el != nil {
					var k int
					if _, err := fmt.Sscanf(body[strings.LastIndex(body, ",")+1:], " %d", &k); err == nil && k < len(el) && el[k] == "ptr" {
						st.regs[res] = &w3Reg{owned: true}
					}
				}
			}
		case "phi":
			// a String a helper chose by branch (an enumeration's image, a
			// delta's text): owned when every incoming value is a fresh
			// reference by its definition, a call's result or a literal's
			// static storage (phase P8)
			if res != "" && strings.HasPrefix(body, "phi ptr ") && w.freshPhi(body, 0) {
				st.regs[res] = &w3Reg{owned: true}
			}
		case "getelementptr":
			// the address of a package constant's static List (finding
			// #1076, static_const.go): immortal storage no dup or drop
			// changes, read as a fresh reference the OIR then moves or
			// drops like any other
			if res != "" && strings.HasPrefix(body, "getelementptr inbounds i8, ptr @.cst.") {
				st.regs[res] = &w3Reg{owned: true}
			}
			// a String literal (staticString): immortal static storage,
			// read as a fresh reference, as above (phase P8)
			if res != "" && strings.HasPrefix(body, "getelementptr inbounds i8, ptr @.strh.") {
				st.regs[res] = &w3Reg{owned: true}
			}
			// a literal typed as a List of a glyph subset
			// (staticSubsetList): the same immortal static storage
			if res != "" && strings.HasPrefix(body, "getelementptr inbounds i8, ptr @.strs.") {
				st.regs[res] = &w3Reg{owned: true}
			}
		case "inttoptr":
			// a word decoded to its pointer (slotDecode): the same
			// reference, owned only when the word was (a received
			// message)
			regs := w3Regs(body)
			if len(regs) == 1 && strings.HasPrefix(body, "inttoptr i64 ") {
				if a := st.regs[regs[0]]; a != nil {
					st.regs[res] = a
				}
			}
		case "ptrtoint":
			// a counted pointer as its word (a collection cell, slotEncode):
			// the same reference
			regs := w3Regs(body)
			if len(regs) == 1 && strings.HasPrefix(body, "ptrtoint ptr ") {
				if a := st.regs[regs[0]]; a != nil {
					w.live(st, regs[0], at(i))
					st.regs[res] = a
				}
			}
		case "br", "switch":
			// the successors: every `label %x` of the terminator; the
			// true edge of a test of a sole-holder result proves it
			labels := w3Labels(body)
			if len(labels) == 0 {
				w.errf("%s: unread branch %q", at(i), body)
				return nil
			}
			var outs []w3Out
			for li, lb := range labels {
				o := st
				if li < len(labels)-1 {
					o = st.clone()
				}
				if li == 0 && p6Pre != nil && len(labels) == 2 && (strings.Contains(body, "%p6z.") || strings.Contains(body, "%p6s.")) {
					o = p6Pre // the panic edge of the call before the test
				}
				if li == 0 && op == "br" && len(labels) == 2 {
					if regs := w3Regs(body); len(regs) > 0 {
						if u := st.regs["?u"+regs[0]]; u != nil {
							o.unique[u.slot] = true
						}
					}
				}
				outs = append(outs, w3Out{to: lb, st: o})
			}
			for _, o := range outs {
				w.dropLocal(bi, o.st)
			}
			return outs
		case "ret":
			regs := w3Regs(body)
			if strings.HasPrefix(body, "ret ptr ") && len(regs) == 1 {
				if a := st.regs[regs[0]]; a != nil && !a.owned {
					w.live(st, regs[0], at(i))
					st.slots[a.slot] = w3Slot{st: w3Empty, ver: w.vid(fmt.Sprintf("%s:%d:%s", b.Label, i, a.slot))} // handed to the caller
				}
			}
			w.exitAt(st, at(i), b.Label == "p6.exit")
			return nil
		case "unreachable":
			if lastCall == "@ExitProcess" {
				w.exit(st, at(i))
			}
			return nil // a panic path (longjmp until P6)
		default:
			for _, r := range w3Regs(body) {
				w.live(st, r, at(i))
			}
		}
	}
	w.errf("block %s has no terminator", b.Label)
	return nil
}

func (w *w3) exit(st *w3State, at string) { w.exitAt(st, at, false) }

// exitAt checks a function exit; at the panic exit (panicExit) a
// `mutable` parameter is given back droppable, owning its reference or
// holding null (rule L, oir termUses).
func (w *w3) exitAt(st *w3State, at string, panicExit bool) {
	var names []string
	for s := range st.slots {
		names = append(names, s)
	}
	sort.Strings(names)
	for _, s := range names {
		v := st.slots[s]
		switch {
		case w.f.loans[s] && v.st != w3Owned && !(panicExit && v.st == w3Null):
			w.errf("%s: the mutable parameter %s is not given back owned", at, s)
		case !w.f.loans[s] && v.st == w3Owned:
			w.errf("%s: %s still owns a reference at the exit (a leak)", at, s)
		}
	}
}

// localRegs records, per block, the registers it defines that no other
// block names: they leave the path state at the block's end (the state
// stays as small as the registers that cross blocks).
func (w *w3) localRegs() {
	def := map[string]int{}
	for bi, b := range w.fn.Blocks {
		for _, line := range b.Lines {
			if res, _ := w3Split(line); res != "" {
				def[res] = bi
			}
		}
	}
	escapes := map[string]bool{}
	for bi, b := range w.fn.Blocks {
		for _, line := range b.Lines {
			_, body := w3Split(line)
			for _, r := range w3Regs(body) {
				if d, ok := def[r]; ok && d != bi {
					escapes[r] = true
				}
			}
		}
	}
	w.local = make([][]string, len(w.fn.Blocks))
	for r, bi := range def {
		if !escapes[r] {
			w.local[bi] = append(w.local[bi], r)
		}
	}
}

func (w *w3) dropLocal(bi int, st *w3State) {
	for _, r := range w.local[bi] {
		delete(st.regs, r)
		delete(st.regs, "?u"+r)
	}
}

// w3IsClone: the callee copies a collection into fresh storage (the
// runtime's seq_clone/coll_clone and their typed instances).
func w3IsClone(callee string) bool {
	return callee == "@brava_rt_seq_clone" || callee == "@brava_rt_coll_clone" ||
		strings.HasPrefix(callee, "@rcoll_seq_clone") || strings.HasPrefix(callee, "@rcoll_coll_clone__")
}

// freshPhi: every incoming value of the `phi ptr` body is a fresh
// reference by its definition: a call's ptr result, a String literal's
// static storage, or such a phi.
func (w *w3) freshPhi(body string, depth int) bool {
	if depth > 8 {
		return false
	}
	n := 0
	for _, r := range w3Regs(body) {
		if _, isLabel := w.label[r[1:]]; isLabel {
			continue
		}
		d, ok := w.defs[r]
		switch {
		case !ok:
			return false
		case strings.HasPrefix(d, "call ptr "):
		case strings.HasPrefix(d, "getelementptr inbounds i8, ptr @.strh."):
		case strings.HasPrefix(d, "getelementptr inbounds i8, ptr @.strs."):
		case strings.HasPrefix(d, "phi ptr ") && w.freshPhi(d, depth+1):
		default:
			return false
		}
		n++
	}
	return n > 0 && !strings.Contains(body, "@")
}
