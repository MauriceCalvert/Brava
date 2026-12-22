package lower

import (
	"fmt"
	"regexp"
	"strconv"
	"strings"

	"bravac/lower/facts"
	"bravac/lower/ir"
)

// Stack exhaustion is a defined outcome (R-15-CAT-8, finding #834): a
// call in Brava code that would exceed the task's stack raises
// StackExhausted before the callee binds anything. Every Brava function
// body (every package but `runtime`) gets a prologue check: one compare
// of the stack pointer against the current stack's reservation base plus
// a reserve, and one branch to a cold block that raises the panic.
//
// The stack's base is the thread environment block's DeallocationStack
// (gs:[0x1478] on Windows x64). The runtime's stack switch swaps it with the
// fiber (ensureWindowsStackSwitch), so the same load reads the running
// task's own stack bound: the program's thread stack, or the 1 MiB Store
// block of a task's fiber, where it is the block's address plus the slack
// the stack keeps for the fatal filter (R-13-FIBER-1). The load
// is plain (fact S1, facts.StackBoundVolatile): every read a frame makes
// gives the bound of the stack the frame lives on. A frame never moves to
// another stack; the word changes only inside a task switch, which is a
// call, and a task resumed on another worker thread finds that thread's
// word set to its own stack's bound by the switch that resumed it; no
// other thread writes a thread's word. So LLVM may merge two reads, or
// move one, and every place it puts the read gives the same value.
//
// The requirement is per function (finding #836), so the check holds
// whichever module or package the caller lives in. Every alloca of a
// function, from any block, is hoisted into the first block ahead of the
// check (as clang places locals): the frame is static and bounded by the
// sum of the alloca sizes (llvmSize never underestimates). An alloca
// whose element count is not a constant is not produced by the lowering;
// meeting one panics loudly.
//
// LLVM allocates the frame in the prologue, before the check runs, so
// the check proves room for what follows: the stack pointer below the
// frame stays at least stackPanicReserve above the base. That reserve
// covers the panic path (the panic runtime, the unwind and the sinks),
// the unchecked runtime callees, and the next checked callee's frame
// when that frame is at most stackSelfFrame plus spills. A function
// whose allocas exceed stackSelfFrame gets a guard instead (frameGuard):
// the guard's tiny frame checks for the reserve plus the body's whole
// frame before the body's prologue allocates it.
//
// A leaf (a function that calls nothing checking its stack itself) keeps
// its check for the callers that need it, and its direct callers in the
// unit call an unchecked twin instead, reserving the twin's frame in their
// own check (p6StackTwins, findings #1165 and #2335). The link holds every
// real frame to what the check covering it assumed (emitFrameMarks,
// checkFrames): a frame grown past it is a build error.
const (
	stackPanicReserve = 64 * 1024
	stackSelfFrame    = 16 * 1024
	tebDeallocStack   = 0x1478
	tcbStackLow       = 0x10 // Linux: the stack limit in the runtime's thread control block
)

// markStackChecked records a Brava function body that gets the prologue check.
//
// A compiler-private runtime unit's code is unchecked as the runtime's is
// (CheckResult.RuntimeUnit: the typed-collection kernels of
// RuntimeCollections, instantiated into the consuming module): its frames
// are the runtime callees the caller's reserve covers. They include the
// frees a drop reaches (seq_free_typed), and a drop raises nothing
// (R-00-RC-3), so no StackExhausted may leave one (r7j-b3, #1072).
func (l *lowerer) markStackChecked() {
	if l.runtime || (l.cr != nil && l.cr.RuntimeUnit) {
		return
	}
	l.stackFns = append(l.stackFns, l.b.Fn)
}

var (
	numRegRe   = regexp.MustCompile(`%(\d+)\b`)
	allocaRe   = regexp.MustCompile(`^  (%[-a-zA-Z$._0-9]+) = alloca (.+?)(, align \d+)?$`)
	allocaCnt  = regexp.MustCompile(`^(.+?), i(?:8|16|32|64) (%[-a-zA-Z$._0-9]+|\d+)$`)
	allocaAny  = regexp.MustCompile(`= alloca `)
	typeDeclRe = regexp.MustCompile(`^(%[-a-zA-Z$._0-9"]+) = type (.+)$`)
)

// emitStackChecks rewrites every recorded function so it opens with the
// stack check. The entry block's static allocas move into a new first
// block ahead of the check (the frame stays static), and numbered
// registers are renamed so moving them keeps the IR well-formed.
func (l *lowerer) emitStackChecks() {
	if len(l.stackFns) == 0 {
		return
	}
	types := map[string]string{}
	for _, t := range l.b.Mod.Types {
		if m := typeDeclRe.FindStringSubmatch(strings.TrimSpace(t)); m != nil {
			types[m[1]] = m[2]
		}
	}
	type plan struct {
		fn      *ir.Function
		hoisted []string
		rest    ir.BasicBlock
		frame   int64
	}
	var plans []plan
	for _, fn := range l.stackFns {
		if len(fn.Blocks) == 0 || fn.Blocks[0].Label != "entry" {
			continue
		}
		p := plan{fn: fn}
		frame := int64(0)
		for bi, blk := range fn.Blocks {
			var keep ir.BasicBlock
			for i, ln := range blk.Lines {
				if !allocaAny.MatchString(ln) {
					keep.Append(blk.Location(i), ln)
					continue
				}
				m := allocaRe.FindStringSubmatch(ln)
				if m == nil {
					panic("lower: stack check: unrecognised alloca in " + fn.Name + ": " + ln)
				}
				ty, count := m[2], int64(1)
				if c := allocaCnt.FindStringSubmatch(ty); c != nil {
					n, err := strconv.ParseInt(c[2], 10, 64)
					if err != nil {
						panic("lower: stack check: dynamic alloca in " + fn.Name + ": " + ln)
					}
					ty, count = c[1], n
				}
				frame += count * ((llvmSize(ty, types, 0) + 15) / 16 * 16)
				p.hoisted = append(p.hoisted, ln)
			}
			if bi == 0 {
				p.rest = keep
			} else {
				blk.Lines, blk.Locations = keep.Lines, keep.Locations
			}
		}
		p.frame = (frame + 4095) / 4096 * 4096
		if p.frame <= stackSelfFrame {
			if l.stackFrame == nil {
				l.stackFrame = map[*ir.Function]int64{}
			}
			l.stackFrame[fn] = p.frame
		}
		plans = append(plans, p)
	}
	name, _ := l.internString("StackExhausted")
	idx := l.stringIdx["StackExhausted"]
	if l.staticStrs == nil {
		l.staticStrs = make(map[int]bool)
	}
	l.staticStrs[idx] = true
	msg := staticStringRef(name[len("@.str."):])
	l.ensureExtern("@brava_rt_panic")
	stackBaseSlot := l.stackBaseSlot()
	// the read of the bound: plain on S1 (facts.StackBoundVolatile), so the
	// reads of the functions inlined into one body may merge
	load := "load "
	if facts.StackBoundVolatile(l.b.Mod.Mode == ir.ModeNone) {
		load = "load volatile "
	}
	check := func(reserve int64, next string) []string {
		return []string{
			"  %.stk.sp = alloca i8, align 1",
			"  %.stk.spi = ptrtoint ptr %.stk.sp to i64",
			"  %.stk.base = " + load + "i64, ptr " + stackBaseSlot + ", " + pAl8 + "",
			"  %.stk.lim = add i64 %.stk.base, " + strconv.FormatInt(reserve, 10),
			"  %.stk.low = icmp ult i64 %.stk.spi, %.stk.lim",
			"  " + l.checkBrLine("%.stk.low", false, next, ".stk.ovf"),
		}
	}
	ovfBlock := func(fn *ir.Function) *ir.BasicBlock {
		// propagation by return (oir_p6.go): the function's frame is not
		// built yet, so it returns at once with the word set
		end := "  " + p6ZeroRet(fn.Sig.Ret)
		return &ir.BasicBlock{Label: ".stk.ovf", Lines: []string{
			"  call void @brava_rt_panic(ptr " + msg + ", i64 0) " + p6RaiseMark,
			end,
		}}
	}
	for _, p := range plans {
		fn := p.fn
		fn.Blocks[0].Lines, fn.Blocks[0].Locations = p.rest.Lines, p.rest.Locations
		lines := append(append([]string{}, p.hoisted...), check(stackPanicReserve, "entry")...)
		first := &ir.BasicBlock{Label: ".stk.entry", Lines: lines}
		fn.Blocks = append([]*ir.BasicBlock{first}, append(fn.Blocks, ovfBlock(fn))...)
		renumberRegs(fn)
		if p.frame > stackSelfFrame {
			guard := frameGuard(fn, stackPanicReserve+p.frame, check, ovfBlock(fn))
			l.b.Mod.Funcs = append(l.b.Mod.Funcs, guard)
			l.frameBounds = append(l.frameBounds, frameBound{fn: fn, reserved: p.frame}, frameBound{fn: guard})
		} else {
			l.frameBounds = append(l.frameBounds, frameBound{fn: fn})
		}
	}
}

// stackBaseSlot is the address of the thread's lowest usable stack
// address: Windows keeps it in the TEB (gs:[0x1478], DeallocationStack);
// on Linux the runtime's start code keeps it in the thread control block
// it builds (fs:[0x10], Runtime/linux.brava start).
func (l *lowerer) stackBaseSlot() string {
	if l.isLinux() {
		return "addrspace(257) inttoptr (i64 " + strconv.Itoa(tcbStackLow) + " to ptr addrspace(257))"
	}
	return "addrspace(256) inttoptr (i64 " + strconv.Itoa(tebDeallocStack) + " to ptr addrspace(256))"
}

// checkStackBounds is S1's premise check (mode `check`,
// docs/spec/design/llvm_facts_design.md 5.3): after every plain read of
// the stack-bound word, the helper reads the word again, volatile, and
// ends the process if the two differ, which they would if LLVM had merged
// or moved the read to where the word held another stack's bound. Called
// after the status pass, so C4 and the status ABI are those of mode
// `normal`.
func (l *lowerer) checkStackBounds(end func(string) string) {
	m := l.b.Mod
	const read = "  %.stk.base = load i64, ptr "
	any := false
	for _, fn := range m.Funcs {
		if len(fn.Blocks) == 0 || fn.Blocks[0].Label != ".stk.entry" {
			continue
		}
		b := fn.Blocks[0]
		for i, ln := range b.Lines {
			if strings.HasPrefix(ln, read) {
				b.Lines = append(b.Lines[:i+1], append([]string{"  call void @brava_check_stack_bound(i64 %.stk.base)"}, b.Lines[i+1:]...)...)
				if b.Locations != nil && len(b.Locations) > i {
					b.Locations = append(b.Locations[:i+1], append([]string{b.Locations[i]}, b.Locations[i+1:]...)...)
				}
				any = true
				break
			}
		}
	}
	if !any {
		return
	}
	m.AddGlobal(`define internal void @brava_check_stack_bound(i64 %seen) noinline ` + pNoUnwind + ` {
entry:
  %now = load volatile i64, ptr ` + l.stackBaseSlot() + `, ` + pAl8 + `
  %z = icmp eq i64 %seen, %now
  br i1 %z, label %ok, label %bad
ok:
  ret void
bad:
` + end("broken promise (-promises=check): a read of the stack bound gave another stack's bound (S1)") + `
}`)
}

// frameBound is a checked function and the frame its guard reserved
// beyond the stack check's reserve (frameGuard; 0 without a guard), or an
// unchecked twin and the frame its callers' checks reserved for it
// (p6StackTwins: limit, its frame and spill allowance).
type frameBound struct {
	fn       *ir.Function
	reserved int64
	limit    int64 // > 0: a twin, whose real frame may not exceed limit
}

// StackCheckReserveMax is the most room a stack check asks for below its
// own frame: the reserve, and the largest need of the unchecked twins its
// function calls (p6StackTwins caps a twin's need at stackSelfFrame). The
// steady-state stack bound (R-14-NOALLOC-9) keeps this much free below the
// deepest checked frame, or a check could fail where the bound passed.
const StackCheckReserveMax = stackPanicReserve + stackSelfFrame

// FrameSlack is how far a checked function's real frame may exceed what its
// guard reserved (R-15-CAT-8): the reserve below every checked frame holds
// the next checked callee's frame up to stackSelfFrame, so a frame the
// whole-program optimisation grew past reserved + FrameSlack (inlining
// merges a callee's frame into its caller's) would be allocated before its
// check could refuse it (docs/spec/design/llvm_facts_design.md 6.3).
const FrameSlack = stackSelfFrame

// FrameMarkPrefix starts the module line naming a checked function and its
// reserved frame (emitFrameMarks); the link compares the real frames the
// code generator reports against them.
const FrameMarkPrefix = "; brava-frame "

// FrameLimitPrefix starts the module line naming an unchecked twin
// (p6StackTwins) and the most its real frame may take: the room its
// callers' checks reserved for its own frame. A twin has no check of its
// own, so a frame the whole-program optimisation grew past that room
// (a runtime function or a helper inlined into it) would run below what
// the caller's check proved; the link refuses it (checkFrames).
const FrameLimitPrefix = "; brava-frame-limit "

// emitFrameMarks writes one `; brava-frame <symbol> <reserved>` line per
// checked function and one `; brava-frame-limit <symbol> <bytes>` line
// per twin, under its final symbol (after the status ABI's renames).
func (l *lowerer) emitFrameMarks() {
	for _, b := range l.frameBounds {
		if b.limit > 0 {
			l.b.Mod.AddGlobal(fmt.Sprintf("%s%s %d", FrameLimitPrefix, strings.TrimPrefix(b.fn.Sig.Name, "@"), b.limit))
			continue
		}
		l.b.Mod.AddGlobal(fmt.Sprintf("%s%s %d", FrameMarkPrefix, strings.TrimPrefix(b.fn.Sig.Name, "@"), b.reserved))
	}
}

// frameGuard splits a function whose frame exceeds stackSelfFrame. LLVM
// allocates a frame in the prologue, before the function's own check
// runs, so a check inside a large frame comes too late to keep the frame
// itself on the stack. The function's body moves to `<name>.frame`
// (internal, noinline) and the original symbol becomes a guard with a
// tiny frame that checks for the body's whole frame plus the reserve and
// then calls the body. Callers in any module reach the guard.
func frameGuard(fn *ir.Function, reserve int64, check func(int64, string) []string, ovf *ir.BasicBlock) *ir.Function {
	if fn.Sig.Name == "" {
		panic("lower: stack check: no symbol in the signature of " + fn.Name)
	}
	ret := strings.Join(append(append([]string(nil), fn.Sig.RetAttrs...), fn.Sig.Ret), " ")
	name := fn.Sig.Name
	guardSig := fn.Sig.Clone()
	var args []string
	for i, prm := range guardSig.Params {
		if prm.Type == "..." {
			panic("lower: stack check: unsupported parameter in " + fn.Sig.String())
		}
		a := "%.a" + strconv.Itoa(i)
		guardSig.Params[i].Name = a
		args = append(args, ir.Param{Type: prm.Type, Attrs: prm.Attrs, Name: a}.String())
	}
	body := name + SuffixFrame
	fn.Sig.Linkage = []string{"internal"}
	fn.Sig.Name = body
	fn.Sig.AddAttr("noinline")
	call := "call " + ret + " " + body + "(" + strings.Join(args, ", ") + ")"
	tail := []string{"  " + call, "  ret void"}
	if ret != "void" {
		tail = []string{"  %.r = " + call, "  ret " + ret + " %.r"}
	}
	return &ir.Function{Name: fn.Name, Sig: guardSig, Blocks: []*ir.BasicBlock{
		{Label: ".stk.entry", Lines: check(reserve, "call")},
		{Label: "call", Lines: tail},
		ovf,
	}}
}

var linkageWord = map[string]bool{
	"internal": true, "private": true, "dso_local": true, "linkonce_odr": true,
	"weak_odr": true, "external": true, "dllexport": true,
}

// splitTop splits s at the commas outside brackets.
func splitTop(s string) []string {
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

var numDefRe = regexp.MustCompile(`(?m)^\s*%(\d+) = `)

// renumberRegs renumbers a function's numbered registers in order of
// definition, as LLVM requires, after the entry allocas moved ahead of
// the code that defined lower numbers.
func renumberRegs(fn *ir.Function) {
	next := map[string]string{}
	n := 0
	for _, m := range numRegRe.FindAllStringSubmatch(fn.Sig.String(), -1) {
		if _, ok := next[m[1]]; !ok {
			next[m[1]] = strconv.Itoa(n)
			n++
		}
	}
	for _, blk := range fn.Blocks {
		for _, ln := range blk.Lines {
			for _, m := range numDefRe.FindAllStringSubmatch(ln, -1) {
				if _, ok := next[m[1]]; !ok {
					next[m[1]] = strconv.Itoa(n)
					n++
				}
			}
		}
	}
	sub := func(s string) string {
		return numRegRe.ReplaceAllStringFunc(s, func(tok string) string {
			if v, ok := next[tok[1:]]; ok {
				return "%" + v
			}
			return tok
		})
	}
	for i := range fn.Sig.Params {
		fn.Sig.Params[i].Name = sub(fn.Sig.Params[i].Name)
	}
	for _, blk := range fn.Blocks {
		for i, ln := range blk.Lines {
			blk.Lines[i] = sub(ln)
		}
	}
}

// orderNumberedRegs renumbers every function whose numbered registers
// are not defined in increasing order, as LLVM's parser requires. An
// inline layout read (rt_accessors.go) numbers its own values, so a
// register a loop names before its body (the step its header's phi
// takes from the back edge) may be defined after them.
func (l *lowerer) orderNumberedRegs() {
	for _, fn := range l.b.Mod.Funcs {
		if numberedDisordered(fn) {
			renumberRegs(fn)
		}
	}
}

// numberedDisordered reports whether fn defines a numbered register
// below one it defined (or took as a parameter) earlier.
func numberedDisordered(fn *ir.Function) bool {
	last := -1
	for _, m := range numRegRe.FindAllStringSubmatch(fn.Sig.String(), -1) {
		if v, _ := strconv.Atoi(m[1]); v > last {
			last = v
		}
	}
	for _, blk := range fn.Blocks {
		for _, ln := range blk.Lines {
			for _, m := range numDefRe.FindAllStringSubmatch(ln, -1) {
				v, _ := strconv.Atoi(m[1])
				if v <= last {
					return true
				}
				last = v
			}
		}
	}
	return false
}

// llvmSize estimates the byte size of an LLVM type for the frame bound.
// It rounds every scalar and field up to 8 bytes, so it never
// underestimates on x86-64.
func llvmSize(t string, types map[string]string, depth int) int64 {
	t = strings.TrimSpace(t)
	if depth > 16 {
		return 64
	}
	switch {
	case t == "i128" || t == "fp128" || t == "x86_fp80":
		return 16
	case strings.HasPrefix(t, "<{") && strings.HasSuffix(t, "}>"):
		return sumFields(t[2:len(t)-2], types, depth)
	case strings.HasPrefix(t, "{") && strings.HasSuffix(t, "}"):
		return sumFields(t[1:len(t)-1], types, depth)
	case strings.HasPrefix(t, "[") && strings.HasSuffix(t, "]"):
		inner := t[1 : len(t)-1]
		if i := strings.Index(inner, " x "); i > 0 {
			n, err := strconv.ParseInt(strings.TrimSpace(inner[:i]), 10, 64)
			if err == nil {
				el := llvmSize(inner[i+3:], types, depth+1)
				if el == 8 && strings.TrimSpace(inner[i+3:]) == "i8" {
					el = 1
				}
				return n * el
			}
		}
		return 64
	case strings.HasPrefix(t, "%"):
		if body, ok := types[t]; ok {
			return llvmSize(body, types, depth+1)
		}
		return 64
	}
	return 8
}

func sumFields(s string, types map[string]string, depth int) int64 {
	total, lvl, start := int64(0), 0, 0
	for i := 0; i <= len(s); i++ {
		if i == len(s) || (s[i] == ',' && lvl == 0) {
			if f := strings.TrimSpace(s[start:i]); f != "" {
				sz := llvmSize(f, types, depth+1)
				total += (sz + 7) / 8 * 8
			}
			start = i + 1
			continue
		}
		switch s[i] {
		case '{', '[', '<':
			lvl++
		case '}', ']', '>':
			lvl--
		}
	}
	return total
}
