package main

import (
	"encoding/binary"
	"fmt"
	"io"
	"sort"
	"strings"
	"time"
	"unicode/utf8"
)

// threadStats is one sampled thread.
type threadStats struct {
	tid     uint32
	label   string
	ticks   int // ticks while the thread existed
	busy    int // ticks on which it had run since the previous one
	sampled int // stacks recorded (busy ones, or all with -idle)
}

// rawStack is a recorded call stack, innermost address first, and how
// often it was seen.
type rawStack struct {
	thread *threadStats
	addrs  []uint64
	count  int
}

// profile accumulates samples; keys intern identical stacks.
type profile struct {
	program     string
	threads     []*threadStats
	stacks      map[string]*rawStack
	ticks       int
	start       time.Time
	elapsed     time.Duration
	cost        time.Duration // time spent sampling, all ticks
	held        time.Duration // time threads spent suspended, all samples
	suspensions int
	truncated   int
	key         []byte
}

func newProfile(program string) *profile {
	return &profile{program: program, stacks: make(map[string]*rawStack)}
}

// record adds one sample of th's stack.
func (p *profile) record(th *threadStats, addrs []uint64, truncated bool) {
	th.sampled++
	if truncated {
		p.truncated++
	}
	k := binary.LittleEndian.AppendUint32(p.key[:0], th.tid)
	for _, a := range addrs {
		k = binary.LittleEndian.AppendUint64(k, a)
	}
	p.key = k
	if s, ok := p.stacks[string(k)]; ok {
		s.count++
		return
	}
	p.stacks[string(k)] = &rawStack{thread: th, addrs: append([]uint64(nil), addrs...), count: 1}
}

// addressSpace names addresses: an address of the main module is given as
// its virtual address at the image's preferred base, for the symbolizer;
// any other gets its frame directly.
type addressSpace interface {
	describe(addr uint64) (va uint64, inMain bool, f frame)
}

// stack is a resolved call stack, innermost frame first.
type stack struct {
	thread *threadStats
	frames []frame
	count  int
}

// resolve symbolizes every recorded address once. A return address is
// looked up one byte back, inside its call instruction, so the line is the
// call's and an inlined call chain is the one at the call.
func (p *profile) resolve(space addressSpace, sym symbolizer) ([]stack, error) {
	type ref struct {
		va     uint64
		inMain bool
		other  frame
	}
	refs := make(map[uint64]ref)
	var mainVAs []uint64
	seen := make(map[uint64]bool)
	lookup := func(i int, a uint64) uint64 {
		if i > 0 {
			return a - 1
		}
		return a
	}
	for _, s := range p.stacks {
		for i, a := range s.addrs {
			a = lookup(i, a)
			if _, ok := refs[a]; ok {
				continue
			}
			va, inMain, f := space.describe(a)
			refs[a] = ref{va, inMain, f}
			if inMain && !seen[va] {
				seen[va] = true
				mainVAs = append(mainVAs, va)
			}
		}
	}
	sort.Slice(mainVAs, func(i, j int) bool { return mainVAs[i] < mainVAs[j] })
	names, err := sym.resolve(mainVAs)
	if err != nil {
		return nil, err
	}
	out := make([]stack, 0, len(p.stacks))
	for _, s := range p.stacks {
		var frames []frame
		for i, a := range s.addrs {
			r := refs[lookup(i, a)]
			if r.inMain {
				frames = append(frames, names[r.va]...)
			} else {
				frames = append(frames, r.other)
			}
		}
		out = append(out, stack{thread: s.thread, frames: frames, count: s.count})
	}
	sort.Slice(out, func(i, j int) bool { return out[i].count > out[j].count })
	return out, nil
}

// reportOptions selects the report's sections.
type reportOptions struct {
	top       int     // functions listed
	lines     int     // hot lines listed
	treeMin   float64 // call-tree cut-off, percent of samples (0: no tree)
	treeDepth int
}

// node is a call-tree node; the roots are threads.
type node struct {
	name     string
	total    int
	self     int
	children map[string]*node
}

func (n *node) child(name string) *node {
	if n.children == nil {
		n.children = make(map[string]*node)
	}
	c, ok := n.children[name]
	if !ok {
		c = &node{name: name}
		n.children[name] = c
	}
	return c
}

func (n *node) sorted() []*node {
	out := make([]*node, 0, len(n.children))
	for _, c := range n.children {
		out = append(out, c)
	}
	sort.Slice(out, func(i, j int) bool {
		if out[i].total != out[j].total {
			return out[i].total > out[j].total
		}
		return out[i].name < out[j].name
	})
	return out
}

// callTree builds the top-down tree: thread, outermost frame, ..., leaf.
func callTree(stacks []stack) *node {
	root := &node{name: "all"}
	for _, s := range stacks {
		n := root.child(s.thread.label)
		root.total += s.count
		n.total += s.count
		for i := len(s.frames) - 1; i >= 0; i-- {
			n = n.child(s.frames[i].fn)
			n.total += s.count
		}
		n.self += s.count
	}
	return root
}

// writeReport prints the text report.
func writeReport(w io.Writer, p *profile, stacks []stack, opt reportOptions) {
	samples := 0
	for _, s := range stacks {
		samples += s.count
	}
	pct := func(n int) float64 {
		if samples == 0 {
			return 0
		}
		return 100 * float64(n) / float64(samples)
	}
	secs := p.elapsed.Seconds()
	rate, cost := 0.0, 0.0
	if secs > 0 {
		rate = float64(p.ticks) / secs
	}
	if p.ticks > 0 {
		cost = float64(p.cost.Microseconds()) / float64(p.ticks)
	}
	fmt.Fprintf(w, "\nbrava-prof  %s\n", p.program)
	fmt.Fprintf(w, "  %.1f s, %d ticks at %.0f Hz, sampler %.1f µs per tick, %d stacks", secs, p.ticks, rate, cost, samples)
	if p.truncated > 0 {
		fmt.Fprintf(w, " (%d cut short)", p.truncated)
	}
	fmt.Fprintln(w)
	if p.suspensions > 0 {
		fmt.Fprintf(w, "  a sampled thread is held %.1f µs on average (suspend, context, stack copy)\n",
			float64(p.held.Microseconds())/float64(p.suspensions))
	}

	// A thread busy under 1 % of the time (an idle worker, a waiting
	// host thread) is counted, not listed, unless it is the busiest.
	fmt.Fprintf(w, "\nthreads%28s %8s\n", "busy", "stacks")
	busiest := -1.0
	busyOf := func(t *threadStats) float64 {
		if t.ticks == 0 {
			return 0
		}
		return 100 * float64(t.busy) / float64(t.ticks)
	}
	for _, t := range p.threads {
		busiest = max(busiest, busyOf(t))
	}
	quiet, quietStacks := 0, 0
	for _, t := range p.threads {
		busy := busyOf(t)
		if busy < 1 && busy < busiest {
			quiet++
			quietStacks += t.sampled
			continue
		}
		fmt.Fprintf(w, "  %-26s %6.1f %% %8d\n", t.label, busy, t.sampled)
	}
	if quiet > 0 {
		fmt.Fprintf(w, "  and %d threads each busy under 1 %% of the time (%d stacks)\n", quiet, quietStacks)
	}
	if samples == 0 {
		fmt.Fprintln(w, "\nno samples")
		return
	}

	// functions: self (innermost) and total (anywhere on the stack, once)
	type fnStat struct {
		name        string
		self, total int
		lines       map[string]int
	}
	fns := make(map[string]*fnStat)
	get := func(name string) *fnStat {
		f, ok := fns[name]
		if !ok {
			f = &fnStat{name: name, lines: make(map[string]int)}
			fns[name] = f
		}
		return f
	}
	type lineStat struct {
		f     frame
		count int
	}
	lines := make(map[string]*lineStat)
	for _, s := range stacks {
		leaf := s.frames[0]
		f := get(leaf.fn)
		f.self += s.count
		if loc := leaf.location(); loc != "" {
			f.lines[loc] += s.count
			l, ok := lines[loc]
			if !ok {
				l = &lineStat{f: leaf}
				lines[loc] = l
			}
			l.count += s.count
		}
		onStack := make(map[string]bool, len(s.frames))
		for _, fr := range s.frames {
			if !onStack[fr.fn] {
				onStack[fr.fn] = true
				get(fr.fn).total += s.count
			}
		}
	}
	list := make([]*fnStat, 0, len(fns))
	for _, f := range fns {
		list = append(list, f)
	}
	sort.Slice(list, func(i, j int) bool {
		if list[i].self != list[j].self {
			return list[i].self > list[j].self
		}
		return list[i].total > list[j].total
	})
	fmt.Fprintf(w, "\nfunctions%40s %8s   hottest line\n", "self", "total")
	for i, f := range list {
		if i == opt.top {
			break
		}
		hot, hotN := "", 0
		for loc, n := range f.lines {
			if n > hotN || n == hotN && loc < hot {
				hot, hotN = loc, n
			}
		}
		fmt.Fprintf(w, "  %-40s %6.1f %% %6.1f %%   %s\n", clip(f.name, 40), pct(f.self), pct(f.total), hot)
	}

	if opt.lines > 0 && len(lines) > 0 {
		ls := make([]*lineStat, 0, len(lines))
		for _, l := range lines {
			ls = append(ls, l)
		}
		sort.Slice(ls, func(i, j int) bool { return ls[i].count > ls[j].count })
		src := make(sourceCache)
		fmt.Fprintf(w, "\nhot lines\n")
		for i, l := range ls {
			if i == opt.lines {
				break
			}
			fmt.Fprintf(w, "  %6.1f %%  %-30s %s\n", pct(l.count), clip(l.f.location(), 30), clip(src.line(l.f.file, l.f.line), 70))
		}
	}

	if opt.treeMin > 0 {
		fmt.Fprintf(w, "\ncall tree (total, self; nodes under %.1f %% left out)\n", opt.treeMin)
		var walk func(n *node, depth int)
		walk = func(n *node, depth int) {
			for _, c := range n.sorted() {
				if pct(c.total) < opt.treeMin || depth > opt.treeDepth {
					continue
				}
				self := ""
				if c.self > 0 {
					self = fmt.Sprintf("%5.1f %%", pct(c.self))
				}
				fmt.Fprintf(w, "  %6.1f %% %7s  %s%s\n", pct(c.total), self, strings.Repeat("  ", depth), c.name)
				walk(c, depth+1)
			}
		}
		walk(callTree(stacks), 0)
	}
}

// writeFolded writes the stacks in the collapsed format of flame-graph tools:
// "thread;outer;...;leaf count" per line, stacks that differ only in their
// addresses or lines merged, heaviest first.
func writeFolded(w io.Writer, stacks []stack) {
	clean := strings.NewReplacer(";", ":", " ", "_", "\n", "")
	counts := make(map[string]int)
	var order []string
	for _, s := range stacks {
		var b strings.Builder
		b.WriteString(clean.Replace(s.thread.label))
		for i := len(s.frames) - 1; i >= 0; i-- {
			b.WriteByte(';')
			b.WriteString(clean.Replace(s.frames[i].fn))
		}
		k := b.String()
		if _, ok := counts[k]; !ok {
			order = append(order, k)
		}
		counts[k] += s.count
	}
	sort.SliceStable(order, func(i, j int) bool { return counts[order[i]] > counts[order[j]] })
	for _, k := range order {
		fmt.Fprintf(w, "%s %d\n", k, counts[k])
	}
}

func clip(s string, n int) string {
	if utf8.RuneCountInString(s) <= n {
		return s
	}
	r := []rune(s)
	return string(r[:n-1]) + "…"
}
