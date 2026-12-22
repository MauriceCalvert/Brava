package main

import (
	"bufio"
	"bytes"
	"fmt"
	"os"
	"path/filepath"
	"regexp"
	"sort"
	"strconv"
	"strings"

	"bravac/lower"
)

// The steady-state worst-case stack bound (R-14-NOALLOC-9, finding #616).
//
// A program that selects the certified no-allocation profile has its
// steady state's stack bounded at link time: the longest call path of
// frame sizes from each steady-state root, with the stack check's reserve
// (R-15-CAT-8) on top, must fit the stack start-up reserves for the
// root's task (a task's fiber, the program thread's own stack).
//
// The sizes are the real ones. They come from the optimised module as llc
// sees it, `llc -pass-remarks-analysis=prologepilog` printing `N stack
// bytes in function 'f'` for every function (inlining and spills are
// already in them), and the call graph comes from the same optimised
// module's `call` instructions. The runtime's own frames are the same
// pass over runtime.bc, written beside runtime.obj by rt.bat
// (`bravac --stack-profile`), so a link joins three sources: the
// program's module, the Core packages' modules and the runtime's sidecar.
//
// The analysis is bounded, not omniscient:
//
//   - A call through a function value reaches the functions whose address
//     is taken somewhere in the link and whose LLVM signature equals the
//     call's; the bound takes the deepest of them.
//   - A call into an operating-system import has no frame in any module
//     and costs nothing here: it runs in the reserve, as the runtime's
//     unchecked callees do (lower/stack_check.go).
//   - A group of functions that call one another (the runtime's release of
//     nested values) is counted once per member: its recursion depth is
//     the nesting of a value's type, which the link does not see. The
//     stack check (R-15-CAT-8) is the defined outcome there.
const (
	// stackReserve is the room the per-call stack check keeps free below
	// every checked frame (lower.stackPanicReserve): the panic path, the
	// sinks, the operating-system callees.
	stackReserve = 64 * 1024
	// checkReserve is the most a check asks for below its frame: the
	// reserve and the room it makes for the unchecked twins its function
	// calls (lower.StackCheckReserveMax). A root's chain keeps this much
	// free below its deepest frame, so no check fails where the bound
	// holds.
	checkReserve = lower.StackCheckReserveMax
	// taskStackBytes is the stack a task's checks allow: the 1 MiB Store
	// block of the fiber Task.start creates (Runtime/tasks.brava,
	// task_start) less the slack at its low end, which the stack check
	// measures from and keeps for the fatal filter (FIBER_BYTES and
	// FIBER_SLACK, Runtime/RtSchedL0).
	taskStackBytes = 1<<20 - 128*1024
	// threadStackBytes is the program thread's stack: the PE image's
	// default reserve, which the link does not override.
	threadStackBytes = 1 << 20
	// osEntryBytes is what the operating system has used of a stack where
	// its code starts: the thread's start frames.
	osEntryBytes = 4096
	// fiberEntryBytes is what the fiber's own preparation has used of a
	// task's stack where task_fiber starts: the record at the block's high
	// end (64) and the prepared frame (296; the Linux one is smaller).
	fiberEntryBytes = 64 + 296
	// retAddr is the return address each call pushes, which the frame size
	// llc reports does not hold.
	retAddr = 8
)

// stackProfile is what the bound needs of a set of modules.
type stackProfile struct {
	frame     map[string]int64
	calls     map[string]map[string]bool
	indirect  map[string]map[string]bool // caller -> signatures it calls through a pointer
	sig       map[string]string          // defined function -> its signature
	addrTaken map[string]bool
	// passed maps a callee to the symbols its calls pass as arguments. A
	// function handed to an operating-system import (a fiber's entry, a
	// thread's) is entered from the system, not through a function value of
	// the program, so such a use takes the address only when the callee has
	// a body in the link.
	passed map[string]map[string]bool
	// taskBodies and sinks are the functions the module hands to
	// brava_rt_task_start and brava_rt_panic_register_impl.
	taskBodies map[string]bool
	sinks      map[string]bool
}

func newStackProfile() *stackProfile {
	return &stackProfile{
		frame:      map[string]int64{},
		calls:      map[string]map[string]bool{},
		indirect:   map[string]map[string]bool{},
		sig:        map[string]string{},
		addrTaken:  map[string]bool{},
		passed:     map[string]map[string]bool{},
		taskBodies: map[string]bool{},
		sinks:      map[string]bool{},
	}
}

// merge adds q's functions to p.
func (p *stackProfile) merge(q *stackProfile) {
	for n, fr := range q.frame {
		if old, ok := p.frame[n]; !ok || fr > old {
			p.frame[n] = fr
		}
	}
	for n, cs := range q.calls {
		if p.calls[n] == nil {
			p.calls[n] = map[string]bool{}
		}
		for c := range cs {
			p.calls[n][c] = true
		}
	}
	for n, ss := range q.indirect {
		if p.indirect[n] == nil {
			p.indirect[n] = map[string]bool{}
		}
		for s := range ss {
			p.indirect[n][s] = true
		}
	}
	for n, s := range q.sig {
		p.sig[n] = s
	}
	for n := range q.addrTaken {
		p.addrTaken[n] = true
	}
	for c, ss := range q.passed {
		if p.passed[c] == nil {
			p.passed[c] = map[string]bool{}
		}
		for n := range ss {
			p.passed[c][n] = true
		}
	}
	for n := range q.taskBodies {
		p.taskBodies[n] = true
	}
	for n := range q.sinks {
		p.sinks[n] = true
	}
}

var (
	remarkFrameRe = regexp.MustCompile(`(\d+) stack bytes in function '([^']+)'`)
	defineRe      = regexp.MustCompile(`^define\b(.*?)@("[^"]+"|[\w.$-]+)\(`)
	callWordRe    = regexp.MustCompile(`\b(?:call|invoke)\b`)
	calleeRe      = regexp.MustCompile(`([@%])("[^"]+"|[\w.$-]+)\(`)
	symRe         = regexp.MustCompile(`@("[^"]+"|[\w.$-]+)`)
)

func symName(s string) string { return strings.Trim(s, `"`) }

// parseFrames reads llc's prologepilog remarks.
func parseFrames(remarks string) map[string]int64 {
	out := map[string]int64{}
	for _, m := range remarkFrameRe.FindAllStringSubmatch(remarks, -1) {
		n, err := strconv.ParseInt(m[1], 10, 64)
		if err == nil {
			out[m[2]] = n
		}
	}
	return out
}

// matchClose returns the index just past the bracket that closes the one
// at s[i].
func matchClose(s string, i int) int {
	lvl := 0
	for j := i; j < len(s); j++ {
		switch s[j] {
		case '(', '{', '[', '<':
			lvl++
		case ')', '}', ']', '>':
			lvl--
			if lvl == 0 {
				return j + 1
			}
		}
	}
	return len(s)
}

// leadType is the type an operand or parameter opens with: a scalar word,
// or a whole aggregate.
func leadType(s string) string {
	s = strings.TrimSpace(s)
	if s == "" {
		return ""
	}
	if s[0] == '{' || s[0] == '[' || s[0] == '<' {
		return s[:matchClose(s, 0)]
	}
	if i := strings.IndexAny(s, " \t"); i >= 0 {
		return s[:i]
	}
	return s
}

// trailType is the type a prefix ends with: the return type written
// before a callee.
func trailType(s string) string {
	s = strings.TrimSpace(s)
	if s == "" {
		return ""
	}
	if last := s[len(s)-1]; last == '}' || last == ']' || last == '>' {
		lvl := 0
		for j := len(s) - 1; j >= 0; j-- {
			switch s[j] {
			case ')', '}', ']', '>':
				lvl++
			case '(', '{', '[', '<':
				lvl--
				if lvl == 0 {
					return s[j:]
				}
			}
		}
	}
	if i := strings.LastIndexAny(s, " \t"); i >= 0 {
		return s[i+1:]
	}
	return s
}

// splitArgs splits a parameter or argument list at its top-level commas.
func splitArgs(s string) []string {
	var out []string
	lvl, start := 0, 0
	for i := 0; i <= len(s); i++ {
		if i == len(s) || (s[i] == ',' && lvl == 0) {
			if f := strings.TrimSpace(s[start:i]); f != "" {
				out = append(out, f)
			}
			start = i + 1
			continue
		}
		switch s[i] {
		case '(', '{', '[', '<':
			lvl++
		case ')', '}', ']', '>':
			lvl--
		}
	}
	return out
}

// sigKey is a function type's identity for matching an indirect call to
// the functions it may reach: the return type and the parameter types.
func sigKey(ret, params string) string {
	var ts []string
	for _, a := range splitArgs(params) {
		ts = append(ts, leadType(a))
	}
	return ret + "(" + strings.Join(ts, ",") + ")"
}

// parseCallGraph reads an optimised module's text. tag names the module:
// its internal functions are qualified with it, so two modules' private
// functions of one name stay two functions.
func parseCallGraph(ir string, frames map[string]int64, tag string) *stackProfile {
	p := newStackProfile()
	internal := map[string]bool{}
	defined := map[string]bool{}
	var taskArgs, sinkArgs [][]string
	cur := ""
	sc := bufio.NewScanner(strings.NewReader(ir))
	sc.Buffer(make([]byte, 1<<20), 1<<26)
	for sc.Scan() {
		ln := sc.Text()
		switch {
		case strings.HasPrefix(ln, "define "):
			if m := defineRe.FindStringSubmatch(ln); m != nil {
				cur = symName(m[2])
				defined[cur] = true
				if strings.Contains(" "+m[1], " internal ") || strings.Contains(" "+m[1], " private ") {
					internal[cur] = true
				}
				if p.calls[cur] == nil {
					p.calls[cur] = map[string]bool{}
				}
				open := len(m[0]) - 1
				params := ln[open+1 : matchClose(ln, open)-1]
				p.sig[cur] = sigKey(trailType(m[1]), params)
			}
			continue
		case ln == "}":
			cur = ""
			continue
		case strings.HasPrefix(ln, "declare "), strings.HasPrefix(ln, "attributes "),
			strings.HasPrefix(ln, "!"), strings.HasPrefix(ln, "source_filename"),
			strings.HasPrefix(ln, "target "), strings.HasPrefix(ln, "%") && strings.Contains(ln, " = type "):
			continue
		}
		if cur == "" {
			// A global's initialiser names the functions whose address it
			// holds. The frame tables and the llvm.* bookkeeping name every
			// function without taking its address as a value, and a callback
			// (brava_ca.*) is an address given to the operating system.
			eq := strings.Index(ln, " = ")
			if !strings.HasPrefix(ln, "@") || eq < 0 || strings.HasPrefix(ln, "@llvm.") || strings.Contains(ln, "bravaft") || strings.HasPrefix(ln, "@brava_ca.") {
				continue
			}
			for _, m := range symRe.FindAllStringSubmatch(ln[eq:], -1) {
				p.addrTaken[symName(m[1])] = true
			}
			continue
		}
		rest := ln
		if loc := callWordRe.FindStringIndex(ln); loc != nil {
			tail := ln[loc[1]:]
			if m := calleeRe.FindStringSubmatchIndex(tail); m != nil {
				name := symName(tail[m[4]:m[5]])
				open := m[1] - 1
				args := tail[open+1 : matchClose(tail, open)-1]
				switch {
				case tail[m[2]:m[3]] == "%":
					if p.indirect[cur] == nil {
						p.indirect[cur] = map[string]bool{}
					}
					p.indirect[cur][sigKey(trailType(tail[:m[0]]), args)] = true
				case strings.HasPrefix(name, "llvm."):
				default:
					p.calls[cur][name] = true
					if p.passed[name] == nil {
						p.passed[name] = map[string]bool{}
					}
					// (the task bodies and sinks handed to the scheduler and the
					// panic machinery run as roots of their own, entered from the
					// fiber or from a raise: no function value reaches them)
					if name != "brava_rt_task_start" && name != "brava_rt_panic_register_impl" {
						for _, sm := range symRe.FindAllStringSubmatch(args, -1) {
							p.passed[name][symName(sm[1])] = true
						}
					}
					var syms []string
					for _, a := range splitArgs(args) {
						if sm := symRe.FindStringSubmatch(a); sm != nil && strings.HasPrefix(leadType(a), "ptr") {
							syms = append(syms, symName(sm[1]))
						}
					}
					switch name {
					case "brava_rt_task_start":
						taskArgs = append(taskArgs, syms)
					case "brava_rt_panic_register_impl":
						sinkArgs = append(sinkArgs, syms)
					}
				}
				// the arguments' own symbols are address-taken uses, except
				// those of a direct call (p.passed: judged once the link
				// shows whether the callee has a body), and the task bodies
				// and sinks handed to the scheduler and the panic machinery,
				// which run as roots of their own, entered from the operating
				// system's fiber or from a raise
				rest = ln[:loc[1]] + tail[:m[0]] + " " + tail[open:]
				if tail[m[2]:m[3]] == "@" && !strings.HasPrefix(name, "llvm.") {
					// a direct call's argument symbols are in p.passed
					rest = ln[:loc[1]] + tail[:m[0]]
				}
			}
		}
		for _, m := range symRe.FindAllStringSubmatch(rest, -1) {
			p.addrTaken[symName(m[1])] = true
		}
	}
	for n, fr := range frames {
		p.frame[n] = fr
	}
	for _, syms := range taskArgs {
		for _, s := range syms {
			if defined[s] {
				p.taskBodies[s] = true
				break
			}
		}
	}
	for _, syms := range sinkArgs {
		for _, s := range syms {
			if defined[s] {
				p.sinks[s] = true
				break
			}
		}
	}
	if tag == "" {
		return p // (one module whose names the link made unique)
	}
	return p.qualify(tag, internal)
}

// qualify renames the internal functions of a module with tag.
func (p *stackProfile) qualify(tag string, internal map[string]bool) *stackProfile {
	if len(internal) == 0 {
		return p
	}
	rn := func(n string) string {
		if internal[n] {
			return tag + "::" + n
		}
		return n
	}
	q := newStackProfile()
	for n, fr := range p.frame {
		q.frame[rn(n)] = fr
	}
	for n, cs := range p.calls {
		q.calls[rn(n)] = map[string]bool{}
		for c := range cs {
			q.calls[rn(n)][rn(c)] = true
		}
	}
	for n, ss := range p.indirect {
		q.indirect[rn(n)] = ss
	}
	for n, s := range p.sig {
		q.sig[rn(n)] = s
	}
	for n := range p.addrTaken {
		q.addrTaken[rn(n)] = true
	}
	for c, ss := range p.passed {
		q.passed[rn(c)] = map[string]bool{}
		for n := range ss {
			q.passed[rn(c)][rn(n)] = true
		}
	}
	for n := range p.taskBodies {
		q.taskBodies[rn(n)] = true
	}
	for n := range p.sinks {
		q.sinks[rn(n)] = true
	}
	return q
}

// profileModule builds the profile of one module: its optimised bitcode
// goes through llc (frame sizes) and opt (the text the call graph is read
// from).
func profileModule(f flags, bcPath, tag string) (*stackProfile, error) {
	remarks, err := f.capture(f.llcPath, append(append([]string{"-filetype=null"}, f.llcFlags()...),
		"-pass-remarks-analysis=prologepilog", bcPath)...)
	if err != nil {
		return nil, fmt.Errorf("llc (frame sizes) on %s: %w", bcPath, err)
	}
	tmp, err := os.CreateTemp("", "bravac-stack-*.ll")
	if err != nil {
		return nil, err
	}
	tmp.Close()
	defer os.Remove(tmp.Name())
	if _, err := f.capture(f.optPath, "-S", "-o", tmp.Name(), bcPath); err != nil {
		return nil, fmt.Errorf("opt (call graph) on %s: %w", bcPath, err)
	}
	ir, err := os.ReadFile(tmp.Name())
	if err != nil {
		return nil, err
	}
	return parseCallGraph(string(ir), parseFrames(remarks), tag), nil
}

// writeStackProfile serialises p (the runtime's sidecar).
func writeStackProfile(path string, p *stackProfile) error {
	var b bytes.Buffer
	b.WriteString("brava-stack-profile 3\n")
	sortedKeys := func(m map[string]bool) []string {
		out := make([]string, 0, len(m))
		for k := range m {
			out = append(out, k)
		}
		sort.Strings(out)
		return out
	}
	names := make([]string, 0, len(p.frame))
	for n := range p.frame {
		names = append(names, n)
	}
	sort.Strings(names)
	for _, n := range names {
		fmt.Fprintf(&b, "frame\t%s\t%d\n", n, p.frame[n])
	}
	for _, n := range sortedKeysOfSig(p.sig) {
		fmt.Fprintf(&b, "sig\t%s\t%s\n", n, p.sig[n])
	}
	callers := make([]string, 0, len(p.calls))
	for n := range p.calls {
		callers = append(callers, n)
	}
	sort.Strings(callers)
	for _, n := range callers {
		for _, c := range sortedKeys(p.calls[n]) {
			fmt.Fprintf(&b, "call\t%s\t%s\n", n, c)
		}
	}
	callers = callers[:0]
	for n := range p.indirect {
		callers = append(callers, n)
	}
	sort.Strings(callers)
	for _, n := range callers {
		for _, s := range sortedKeys(p.indirect[n]) {
			fmt.Fprintf(&b, "indirect\t%s\t%s\n", n, s)
		}
	}
	for _, n := range sortedKeys(p.addrTaken) {
		fmt.Fprintf(&b, "addr\t%s\n", n)
	}
	callees := make([]string, 0, len(p.passed))
	for c := range p.passed {
		callees = append(callees, c)
	}
	sort.Strings(callees)
	for _, c := range callees {
		for _, n := range sortedKeys(p.passed[c]) {
			fmt.Fprintf(&b, "pass\t%s\t%s\n", c, n)
		}
	}
	for _, n := range sortedKeys(p.taskBodies) {
		fmt.Fprintf(&b, "task\t%s\n", n)
	}
	for _, n := range sortedKeys(p.sinks) {
		fmt.Fprintf(&b, "sink\t%s\n", n)
	}
	return os.WriteFile(path, b.Bytes(), 0o644)
}

func sortedKeysOfSig(m map[string]string) []string {
	out := make([]string, 0, len(m))
	for k := range m {
		out = append(out, k)
	}
	sort.Strings(out)
	return out
}

// readStackProfile reads a sidecar writeStackProfile wrote.
func readStackProfile(path string) (*stackProfile, error) {
	data, err := os.ReadFile(path)
	if err != nil {
		return nil, err
	}
	lines := strings.Split(strings.ReplaceAll(string(data), "\r\n", "\n"), "\n")
	if len(lines) == 0 || lines[0] != "brava-stack-profile 3" {
		return nil, fmt.Errorf("%s is not a current stack profile (rebuild the runtime with build.bat)", path)
	}
	p := newStackProfile()
	for _, ln := range lines[1:] {
		if ln == "" {
			continue
		}
		f := strings.Split(ln, "\t")
		bad := fmt.Errorf("%s: bad line %q", path, ln)
		switch {
		case f[0] == "frame" && len(f) == 3:
			n, err := strconv.ParseInt(f[2], 10, 64)
			if err != nil {
				return nil, bad
			}
			p.frame[f[1]] = n
		case f[0] == "sig" && len(f) == 3:
			p.sig[f[1]] = f[2]
		case f[0] == "call" && len(f) == 3:
			if p.calls[f[1]] == nil {
				p.calls[f[1]] = map[string]bool{}
			}
			p.calls[f[1]][f[2]] = true
		case f[0] == "indirect" && len(f) == 3:
			if p.indirect[f[1]] == nil {
				p.indirect[f[1]] = map[string]bool{}
			}
			p.indirect[f[1]][f[2]] = true
		case f[0] == "addr" && len(f) == 2:
			p.addrTaken[f[1]] = true
		case f[0] == "pass" && len(f) == 3:
			if p.passed[f[1]] == nil {
				p.passed[f[1]] = map[string]bool{}
			}
			p.passed[f[1]][f[2]] = true
		case f[0] == "task" && len(f) == 2:
			p.taskBodies[f[1]] = true
		case f[0] == "sink" && len(f) == 2:
			p.sinks[f[1]] = true
		default:
			return nil, bad
		}
	}
	return p, nil
}

// writeRuntimeStackProfile is `bravac --stack-profile FILE.bc
// --stack-profile-out FILE.stack`, the step rt.bat and rt_debug.bat run
// after opt: the runtime's frames and call graph for the link-time bound.
func writeRuntimeStackProfile(f flags, bcPath, outPath string) error {
	if f.capture == nil {
		f.capture = toolCapture(f.toolTimeout)
	}
	p, err := profileModule(f, bcPath, "rt")
	if err != nil {
		return err
	}
	return writeStackProfile(outPath, p)
}

// stackSidecarPath is where the stack profile of the runtime object at
// rtObj lives.
func stackSidecarPath(rtObj string) string {
	return strings.TrimSuffix(rtObj, filepath.Ext(rtObj)) + ".stack"
}

// stackGraph is a profile's call graph condensed to its strongly
// connected groups, over which the longest frame paths are computed.
type stackGraph struct {
	p      *stackProfile
	succ   map[string][]string // function -> callees with a frame in the link
	comp   map[string]int      // function -> group
	groups [][]string
	// groupCost is a group's own bytes: every member's frame and return
	// address once.
	groupCost []int64
	memo      map[int]pathCost
}

// pathCost is the longest call path from a function: its bytes and the
// functions along it.
type pathCost struct {
	bytes int64
	chain []string
}

// isPanicPath names the runtime's panic-raising family. A raise runs in
// the reserve the stack check keeps free below every checked frame, not
// on the path whose frames are being bounded: with cut set, the graph
// leaves these functions out. The raise's own bound is the sink roots'
// (steadyRoots), measured over the direct calls of the whole graph.
func isPanicPath(n string) bool {
	return strings.HasPrefix(userName(n), "brava_rt_panic")
}

func buildStackGraph(p *stackProfile, cut, indirect bool) *stackGraph {
	g := &stackGraph{p: p, succ: map[string][]string{}, comp: map[string]int{}, memo: map[int]pathCost{}}
	// the functions a call through a pointer of each signature may reach
	byRet := map[string][]string{}
	taken := map[string]bool{}
	for n := range p.addrTaken {
		taken[n] = true
	}
	for c, ss := range p.passed {
		if _, ok := p.frame[c]; ok {
			for n := range ss {
				taken[n] = true
			}
		}
	}
	for n := range taken {
		if _, ok := p.frame[n]; !ok {
			continue
		}
		if s, ok := p.sig[n]; ok {
			byRet[s] = append(byRet[s], n)
		}
	}
	for _, v := range byRet {
		sort.Strings(v)
	}
	names := make([]string, 0, len(p.frame))
	for n := range p.frame {
		names = append(names, n)
	}
	sort.Strings(names)
	for _, n := range names {
		seen := map[string]bool{}
		add := func(c string) {
			if _, ok := p.frame[c]; ok && !seen[c] && !(cut && isPanicPath(c)) {
				seen[c] = true
				g.succ[n] = append(g.succ[n], c)
			}
		}
		cs := make([]string, 0, len(p.calls[n]))
		for c := range p.calls[n] {
			cs = append(cs, c)
		}
		sort.Strings(cs)
		for _, c := range cs {
			add(c)
		}
		ss := make([]string, 0, len(p.indirect[n]))
		for s := range p.indirect[n] {
			if indirect {
				ss = append(ss, s)
			}
		}
		sort.Strings(ss)
		for _, s := range ss {
			for _, c := range byRet[s] {
				add(c)
			}
		}
	}
	// Tarjan
	index := map[string]int{}
	low := map[string]int{}
	on := map[string]bool{}
	var st []string
	next := 0
	var strong func(v string)
	strong = func(v string) {
		index[v], low[v] = next, next
		next++
		st = append(st, v)
		on[v] = true
		for _, w := range g.succ[v] {
			if _, seen := index[w]; !seen {
				strong(w)
				if low[w] < low[v] {
					low[v] = low[w]
				}
			} else if on[w] && index[w] < low[v] {
				low[v] = index[w]
			}
		}
		if low[v] == index[v] {
			var grp []string
			for {
				w := st[len(st)-1]
				st = st[:len(st)-1]
				on[w] = false
				g.comp[w] = len(g.groups)
				grp = append(grp, w)
				if w == v {
					break
				}
			}
			sort.Strings(grp)
			g.groups = append(g.groups, grp)
		}
	}
	for _, n := range names {
		if _, seen := index[n]; !seen {
			strong(n)
		}
	}
	g.groupCost = make([]int64, len(g.groups))
	for i, grp := range g.groups {
		for _, n := range grp {
			g.groupCost[i] += p.frame[n] + retAddr
		}
	}
	return g
}

// cost is the bytes the deepest call path from fn uses, fn's frame and
// return address included. A function with no frame in the link (an
// operating-system import) costs nothing.
func (g *stackGraph) cost(fn string) pathCost {
	if _, ok := g.p.frame[fn]; !ok {
		return pathCost{}
	}
	return g.groupPath(g.comp[fn], fn)
}

func (g *stackGraph) groupPath(c int, entry string) pathCost {
	if pc, ok := g.memo[c]; ok {
		return pathCost{bytes: pc.bytes, chain: append([]string{entry}, pc.chain...)}
	}
	best := pathCost{}
	for _, n := range g.groups[c] {
		for _, w := range g.succ[n] {
			if g.comp[w] == c {
				continue
			}
			if cc := g.groupPath(g.comp[w], w); cc.bytes > best.bytes {
				best = cc
			}
		}
	}
	pc := pathCost{bytes: g.groupCost[c] + best.bytes, chain: best.chain}
	g.memo[c] = pc
	return pathCost{bytes: pc.bytes, chain: append([]string{entry}, pc.chain...)}
}

// depthAbove is the bytes the frames use between from and target on the
// deepest call path that reaches target, target's own excluded; ok is
// false when target is not reachable from from.
func (g *stackGraph) depthAbove(from, target string) (int64, bool) {
	if _, ok := g.p.frame[from]; !ok {
		return 0, false
	}
	if _, ok := g.p.frame[target]; !ok {
		return 0, false
	}
	type res struct {
		bytes int64
		ok    bool
	}
	memo := map[int]res{}
	tc := g.comp[target]
	var dp func(c int) res
	dp = func(c int) res {
		if r, hit := memo[c]; hit {
			return r
		}
		memo[c] = res{} // groups form a DAG: no re-entry
		own := g.groupCost[c]
		if c == tc {
			// the other members of the target's group sit above it
			r := res{own - (g.p.frame[target] + retAddr), true}
			memo[c] = r
			return r
		}
		best, found := int64(0), false
		for _, n := range g.groups[c] {
			for _, w := range g.succ[n] {
				if g.comp[w] == c {
					continue
				}
				if r := dp(g.comp[w]); r.ok && (!found || r.bytes > best) {
					best, found = r.bytes, true
				}
			}
		}
		r := res{own + best, found}
		memo[c] = r
		return r
	}
	r := dp(g.comp[from])
	return r.bytes, r.ok
}

// stackRoot is one steady-state root of a link.
type stackRoot struct {
	name string
	role string // "the steady-state function", "a task body", "a registered panic sink"
	// prefix is the bytes in use where the root's frame starts.
	prefix int64
	// reserve is what the stack check keeps free below every frame; a
	// sink runs inside that reserve, so it has none of its own.
	reserve int64
	// limit is the stack start-up reserves for the root.
	limit int64
}

// stackFinding is a root whose bound exceeds its reserve.
type stackFinding struct {
	root  stackRoot
	frame int64 // the frames along the longest path from the root
	chain []string
}

func (s stackFinding) need() int64 { return s.root.prefix + s.frame + s.root.reserve }

func (s stackFinding) message() string {
	r := s.root
	return fmt.Sprintf("E_STACK_BOUND_EXCEEDED: the worst-case stack of %s (%s) is %d bytes: %d in use where it starts, %d of frames along %s, "+
		"and %d kept free below every frame by the stack check (R-15-CAT-8); start-up reserves %d bytes for it (R-14-NOALLOC-9). "+
		"Hold less in frames (a smaller bounded value) or shorten the call path",
		userName(r.name), r.role, s.need(), r.prefix, s.frame, strings.Join(s.chain, " -> "), r.reserve, r.limit)
}

// userName strips the module qualification from a function name for a
// message.
func userName(n string) string {
	if i := strings.Index(n, "::"); i >= 0 {
		return n[i+2:]
	}
	return n
}

// shortChain names a call path for a message: the program's and the
// libraries' functions, then the first runtime function the path enters.
func shortChain(chain []string) []string {
	var out []string
	for _, n := range chain {
		out = append(out, userName(n))
		if strings.HasPrefix(userName(n), "brava_rt_") {
			out = append(out, "...")
			break
		}
	}
	return out
}

// boundRoots judges every root against its reserve.
func (g *stackGraph) boundRoots(roots []stackRoot) []stackFinding {
	var out []stackFinding
	for _, r := range roots {
		c := g.cost(r.name)
		fnd := stackFinding{root: r, frame: c.bytes}
		if fnd.need() > r.limit {
			fnd.chain = shortChain(c.chain)
			out = append(out, fnd)
		}
	}
	return out
}

// lookup finds a runtime function by its link name, qualified or not.
func (p *stackProfile) lookup(name string) (string, bool) {
	for _, n := range []string{name, "rt::" + name} {
		if _, ok := p.frame[n]; ok {
			return n, true
		}
	}
	return "", false
}

// steadyRoots finds the roots of a link from the merged profile: the
// steady-state function on the program thread, every task body on a task's
// fiber, every sink inside the panic reserve.
func steadyRoots(p *stackProfile, g, direct *stackGraph, steadyFn string) ([]stackRoot, error) {
	steady := "brava_" + steadyFn
	main, ok := p.lookup("brava_main")
	if !ok {
		return nil, fmt.Errorf("stack bound: the program's module has no brava_main")
	}
	// The steady-state function is whatever of its variants the image holds
	// (lower.SymbolTail: its own name, the owned entry `$own`, the stack-check
	// twins, `.vp`, `.sret`, `.frame`, `$reuse`, the optimiser's numeric tails,
	// combinations of them). Each is a root: the bound is the largest of them,
	// and two can survive together.
	variants, unknown := steadyVariants(p, steady)
	if len(variants) == 0 && len(unknown) > 0 {
		return nil, fmt.Errorf("stack bound: the steady-state function %s has no symbol %s, and the image holds %s, whose suffix the lowerer's variant table (lower.VariantSuffixes) does not know",
			steadyFn, steady, strings.Join(unknown, ", "))
	}
	var roots []stackRoot
	for _, v := range variants {
		above, ok := g.depthAbove(main, v)
		if !ok {
			// No call edge reaches it: its own frame stacked on main's bounds it.
			above = p.frame[main]
		}
		roots = append(roots, stackRoot{name: v, role: "the steady-state function", prefix: osEntryBytes + above, reserve: checkReserve, limit: threadStackBytes})
	}
	if len(variants) == 0 {
		// No symbol of the function is left in the image: it is noinline, so a
		// symbol that is gone has no caller, and its call was folded into the
		// constant the optimiser knew (a pure function of a constant). It runs
		// nowhere, and main's frame is the whole of the path.
		roots = append(roots, stackRoot{name: steady, role: "the steady-state function", prefix: osEntryBytes + p.frame[main], reserve: checkReserve, limit: threadStackBytes})
	}

	taskPrefix := int64(fiberEntryBytes)
	if fiber, ok := p.lookup("brava_rt_task_fiber.nr"); ok {
		taskPrefix += p.frame[fiber] + retAddr
	}
	for _, n := range sortedSet(p.taskBodies) {
		roots = append(roots, stackRoot{name: n, role: "a task body", prefix: taskPrefix, reserve: checkReserve, limit: taskStackBytes})
	}

	if len(p.sinks) > 0 {
		// A sink runs where a panic is raised: below the frame whose check
		// kept the reserve free, under the panic machinery that calls it.
		prefix := int64(0)
		if inv, ok := p.lookup("brava_rt_panic_sink_invoke_protected_slot.nr"); ok {
			if panicFn, ok := p.lookup("brava_rt_panic"); ok {
				if b, ok := direct.depthAbove(panicFn, inv); ok {
					prefix = b + p.frame[inv] + retAddr
				}
			}
		}
		for _, n := range sortedSet(p.sinks) {
			roots = append(roots, stackRoot{name: n, role: "a registered panic sink", prefix: prefix, limit: stackReserve})
		}
	}
	return roots, nil
}

// steadyVariants are the symbols of the profile that are the function whose
// symbol is steady or a variant of it, in name order, and the symbols that
// start like it with a tail the variant table does not know.
func steadyVariants(p *stackProfile, steady string) (variants, unknown []string) {
	names := make([]string, 0, len(p.frame))
	for n := range p.frame {
		names = append(names, n)
	}
	sort.Strings(names)
	for _, n := range names {
		ok, unk := lower.SymbolTail(n, steady)
		switch {
		case ok:
			variants = append(variants, n)
		case unk:
			unknown = append(unknown, n)
		}
	}
	return variants, unknown
}

func sortedSet(m map[string]bool) []string {
	out := make([]string, 0, len(m))
	for k := range m {
		out = append(out, k)
	}
	sort.Strings(out)
	return out
}

// checkSteadyStack is R-14-NOALLOC-9 at the link: with the certified
// no-allocation profile selected, the worst-case stack of every
// steady-state root must fit the stack start-up reserves for it. The
// profile is the whole-program module's (docs/spec/design/llvm_facts_design.md 6.3): its call
// graph from the module the link saved before code generation, its frames
// from the code generator's remarks, every name as the link left it
// (internalization made the program's, the libraries' and the runtime's
// functions one namespace). The roots keep a frame and a call edge of their
// own there: the steady-state function is noinline (lower oir_auto.go), the
// task bodies and sinks are entered through their addresses, and the
// runtime's functions the bound names are noinline and kept
// (lower.StackRootRuntime).
func checkSteadyStack(ctx *compileContext, f flags, frames map[string]int64, module string) error {
	tmp, err := os.CreateTemp("", "bravac-stack-*.ll")
	if err != nil {
		return err
	}
	tmp.Close()
	defer os.Remove(tmp.Name())
	if _, err := f.capture(f.optPath, "-S", "-o", tmp.Name(), module); err != nil {
		return fmt.Errorf("stack bound: opt (call graph) on %s: %w", module, err)
	}
	ir, err := os.ReadFile(tmp.Name())
	if err != nil {
		return err
	}
	prof := parseCallGraph(string(ir), frames, "")
	for _, n := range lower.StackRootRuntime {
		if _, ok := prof.frame[n]; !ok {
			return fmt.Errorf("stack bound: the runtime's %s has no frame in the linked program (lower.StackRootRuntime)", n)
		}
	}
	if dump := os.Getenv("BRAVAC_STACK_DUMP"); dump != "" {
		if err := writeStackProfile(dump, prof); err != nil {
			return err
		}
	}
	g := buildStackGraph(prof, true, true)
	roots, err := steadyRoots(prof, g, buildStackGraph(prof, false, false), ctx.Manifest.SteadyStateFunction)
	if err != nil {
		return err
	}
	if os.Getenv("BRAVAC_STACK_REPORT") != "" {
		for i, grp := range g.groups {
			if len(grp) > 1 {
				fmt.Fprintf(os.Stderr, "stack bound: group of %d functions, %d bytes: %s\n", len(grp), g.groupCost[i], strings.Join(shortChain(grp), ", "))
			}
		}
		for _, r := range roots {
			c := g.cost(r.name)
			chain := shortChain(c.chain)
			fmt.Fprintf(os.Stderr, "stack bound: %s (%s): %d in use + %d frames + %d reserve = %d of %d: %s\n",
				userName(r.name), r.role, r.prefix, c.bytes, r.reserve, r.prefix+c.bytes+r.reserve, r.limit, strings.Join(chain, " -> "))
		}
	}
	var msgs []string
	for _, fnd := range g.boundRoots(roots) {
		msgs = append(msgs, fnd.message())
	}
	if len(msgs) > 0 {
		return fmt.Errorf("%s", strings.Join(msgs, "\n"))
	}
	return nil
}
