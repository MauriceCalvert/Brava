package main

import (
	"fmt"
	"os"
	"path/filepath"
	"regexp"
	"sort"
	"strings"

	"bravac/lower"
	"bravac/lower/ir"
)

// Rule A1 of docs/implement/ir_codegen_review.md 5.9 (finding #2334): plain
// reference counts while no task can share. R-00-PERF-3 asks for atomic
// count updates only for counts "that may be shared between tasks". The
// Store's count primitives (lower/store.go, Runtime/store_count.brava) read
// the link word @brava_multitask (lower.MultitaskSymbol): 0 selects plain
// loads and stores, anything else the atomic path. The link defines it here,
// in a module of its own, from what the linked units contain; LTO folds it.
//
// The safety argument. A count is shared between threads only if a second
// thread runs code of the program. On Windows a thread runs program code
// only when one of these happens, and each sets the word:
//
//  1. The program or its runtime starts a thread (CreateThread, the worker
//     pool behind tasks, the regular-file worker), a pool callback
//     (CreateTimerQueueTimer for deadlines and the kill watchdog,
//     CreateThreadpoolWait for process streams) or a fiber (CreateFiberEx,
//     the task start). Each is a call of an operating-system function.
//  2. A foreign library the program calls runs program code on a thread of
//     its own: a gateway's `is external` binding, a callback, a library the
//     program loads. Each needs a call of a foreign function.
//  3. Code outside the program calls into it: an exported function
//     (`is exported`, dllexport).
//
// So the word is 0 only when all of these hold:
//
//   - no linked module defines a foreign entry (a C export, a callback's
//     trampoline: ir.ForeignEntryAttr) or a dllexport function; the entry
//     of a task's fiber has the attribute but is entered only by the
//     runtime's own switch, so it counts when reached (fiberEntry);
//   - the code the program can reach (below) reaches no task start,
//     channel creation or channel send (shareEntries: the chapter-13
//     operations count by name, whatever their implementation calls), no
//     inline system call, no foreign data but the linker's, and no foreign
//     function outside threadSafeImports and threadStartImports.
//     threadSafeImports are operating-system functions that start no
//     thread and call no program code on another one, each reviewed; an
//     import missing from both lists counts as a thread start, never the
//     reverse;
//   - when it reaches a threadStartImports function (CreateThread,
//     CreateTimerQueueTimer, CreateThreadpoolWait), the code another thread
//     can then run touches no count. That code is a code address the
//     program took (brava.code_address, the `@brava_ca.f` constant every
//     platform entry is read through), so the check walks from every
//     `@brava_ca.f` the program reaches and refuses a reference to the link
//     word itself: every count access reads it (lower/store.go's helpers,
//     store_count.brava's dup, drop and unique). The deadline and watchdog
//     callbacks of a panic's sink (Runtime/deadline.brava, fatal.brava)
//     take the scheduler's lock and touch no count; the regular-file worker
//     releases a buffer and fails the check.
//
// "Reach" over-approximates every execution: the roots are the entry, the
// symbols the link keeps, llvm.used and the global constructors, and data
// in a section the loader or the linker reads by place (the TLS callbacks
// of .CRT$XL*); an edge is any reference to a symbol, a call or an address
// taken, from a function or from a global's initialiser, so an indirect
// call reaches every function whose address any reached code or data
// holds. Internal symbols of different modules with one name are merged
// (more edges, never fewer). Three references are not followed, each for
// a stated reason: the function table (brava_ft.*, read to name a frame,
// never called); the task fiber's entry that llvm.used keeps for the stack
// bound (brava_rt_task_fiber.nr, entered only on a fiber the task start
// makes); and the body of a dormant function (sched_grow, which does
// nothing until a task start ran; TestMultitaskDormantGuards holds the
// runtime to it). In the walk from other threads' entries a descriptor
// (brava_desc.*) is not entered: its children's release runs only after a
// drop, which reads the link word.
//
// Anything this pass cannot read sets the word: a missing module, an
// inline system call, a Linux image (whose runtime makes its threads with
// raw system calls; not yet analysed), a link whose runtime module is not
// among the inputs. Unsure is multitask.

// multitaskModuleSuffix names the link's module that defines the word.
const multitaskModuleSuffix = "_multitask"

// threadSafeImports are the foreign functions a single-task program may
// reach: none starts a thread, queues work to one, makes a fiber or runs
// program code on another thread. Reviewed against the Windows
// documentation of each; extend only with that review.
var threadSafeImports = map[string]bool{
	// memory
	"GetProcessHeap": true, "HeapAlloc": true, "HeapFree": true, "VirtualAlloc": true, "VirtualFree": true,
	"RtlMoveMemory": true,
	// the process's working-set limits and pages held in memory (the region's
	// start, R-16-REGION-9): synchronous, on the caller's thread
	"SetProcessWorkingSetSize": true, "VirtualLock": true,
	// locks: the caller's own thread waits; nothing is started
	"AcquireSRWLockExclusive": true, "ReleaseSRWLockExclusive": true,
	// stack walking and unwind data (panic chains)
	"RtlCaptureStackBackTrace": true, "RtlLookupFunctionEntry": true,
	// clocks and timing
	"GetSystemTimePreciseAsFileTime": true, "GetTickCount": true, "GetTickCount64": true,
	"QueryPerformanceCounter": true, "QueryPerformanceFrequency": true, "Sleep": true,
	// console and standard handles: synchronous
	"GetStdHandle": true, "SetStdHandle": true, "WriteFile": true, "ReadFile": true,
	"GetConsoleMode": true, "GetFileType": true,
	// process state, arguments, environment, locale, text conversion
	"ExitProcess": true, "GetCommandLineW": true, "WideCharToMultiByte": true,
	"MultiByteToWideChar": true, "GetLastError": true, "SetLastError": true,
	"GetUserDefaultLocaleName": true, "GetEnvironmentVariableW": true,
	"GetEnvironmentStringsW": true, "FreeEnvironmentStringsW": true,
	"GetCurrentProcessId": true, "GetCurrentThreadId": true, "CloseHandle": true,
	// the faulting thread's own filter and stack reserve (Runtime/fatal.brava):
	// the filter runs on the thread that faults, which in a program that
	// starts none is the program's own
	"SetUnhandledExceptionFilter": true, "SetThreadStackGuarantee": true,
	// thread-local storage of the running thread
	"TlsAlloc": true, "TlsGetValue": true, "TlsSetValue": true,
	// processor count, process and handle queries
	"GetActiveProcessorCount": true, "NtQueryInformationProcess": true,
	"NtQueryInformationFile": true,
	// condition variables: wake or wait on the caller's own thread
	"SleepConditionVariableSRW": true, "WakeConditionVariable": true,
	"WakeAllConditionVariable": true,
	// fibers of the running thread: a switch, a conversion or a deletion
	// runs no new code (CreateFiberEx, which makes one, is not listed:
	// only the task start makes a fiber)
	"SwitchToFiber": true, "DeleteFiber": true, "ConvertThreadToFiber": true,
	// the timer a thread start armed: deleting it waits for its callback
	"DeleteTimerQueueTimer": true,
	// the Windows event log the floor sink reports to: synchronous
	"RegisterEventSourceW": true, "ReportEventW": true, "DeregisterEventSource": true,
}

// fiberEntry is the first code of a task's fiber (lower.ensureFiberEntry). It
// carries ir.ForeignEntryAttr for its SEH scope, but nothing outside the
// program enters it: the runtime writes its address into a stack it prepares
// (Kernel32.fiber_prepare), and every Windows runtime defines it. So its
// definition says nothing, and reaching it means a fiber can be made: it is a
// share entry. Judged as a foreign entry it set the word in every program
// (finding #3381).
const fiberEntry = "brava_fiber_entry"

// shareEntries are the runtime's chapter-13 operations (Runtime/tasks.brava,
// channels.brava) and the entry of a fiber: reaching one sets the word
// whatever it calls.
var shareEntries = []string{
	"brava_rt_task_start", "brava_rt_chan_new", "brava_rt_chan_send", fiberEntry,
}

// threadStartImports start a thread or a pool callback that runs a code
// address the program took: reaching one is allowed when no such code
// address the program reaches can touch a count (multitaskReason).
var threadStartImports = map[string]bool{
	"CreateThread": true, "CreateTimerQueueTimer": true, "CreateThreadpoolWait": true,
}

// dormant are runtime functions whose body does nothing unless a share
// entry ran first, so the walk does not enter them: the worker pool's
// growth (sched_grow) returns at once while no fiber exists
// (`s.fibers == 0`), and only task_start raises s.fibers
// (TestMultitaskDormantGuards holds the runtime to both).
var dormant = map[string]bool{
	"brava_rt_sched_grow": true,
}

// multitaskWord is the link word's symbol without its @.
var multitaskWord = strings.TrimPrefix(lower.MultitaskSymbol, "@")

// linkerData are the undefined data symbols a reached function may read:
// the link word this module defines and the symbols the linker makes.
var linkerData = map[string]bool{
	strings.TrimPrefix(lower.MultitaskSymbol, "@"): true,
	"__ImageBase": true,
}

// globalIsDeclaration reports whether a global's text (after `@name = `)
// declares it rather than defines it.
func globalIsDeclaration(rest string) bool {
	for _, w := range strings.Fields(rest) {
		switch w {
		case "external", "extern_weak":
			return true
		case "global", "constant":
			return false
		}
	}
	return false
}

// notEdges are data whose references are never calls (see above).
func notEdge(sym string) bool {
	return strings.HasPrefix(sym, "brava_ft.") || sym == "brava_rt_task_fiber.nr"
}

var (
	mtDefineRe = regexp.MustCompile(`^define\b[^@]*@("[^"]+"|[-\w.$]+)\s*\(`)
	mtDeclRe   = regexp.MustCompile(`^declare\b[^@]*@("[^"]+"|[-\w.$]+)\s*\(`)
	mtGlobalRe = regexp.MustCompile(`^@("[^"]+"|[-\w.$]+)\s*=\s*(.*)$`)
	mtRefRe    = regexp.MustCompile(`@("[^"]+"|[-\w.$]+)`)
	mtSection  = regexp.MustCompile(`section "([^"]*)"`)
)

// mtGraph is the reference graph of the linked modules.
type mtGraph struct {
	refs       map[string][]string // a defined function or global: the symbols it references
	defined    map[string]bool
	declaredFn map[string]bool // functions declared and (maybe) defined nowhere
	exported   []string        // functions defined dllexport
	roots      []string
	used       []string        // the symbols @llvm.used and @llvm.compiler.used list
	asm        map[string]bool // functions with an inline system call
	// the binder's view (reach.go): the module that defines a symbol, and
	// which defined symbols are functions
	module map[string]string
	isFn   map[string]bool
	cur    string // the module being read
}

func unquoteSym(s string) string { return strings.Trim(s, `"`) }

// define records which module defines sym and whether it is a function.
func (g *mtGraph) define(sym string, fn bool) {
	if g.module == nil {
		g.module, g.isFn = map[string]string{}, map[string]bool{}
	}
	g.module[sym] = g.cur
	g.isFn[sym] = fn
}

// add reads one module's text into the graph.
func (g *mtGraph) add(text string) { g.addNamed("", text) }

// addNamed reads the module called name; the binder reports a symbol under
// the module that defines it.
func (g *mtGraph) addNamed(name, text string) {
	g.cur = name
	fn := ""
	var body []string
	for _, raw := range strings.Split(text, "\n") {
		line := strings.TrimRight(raw, "\r")
		if fn != "" {
			if line == "}" {
				g.refs[fn] = append(g.refs[fn], body...)
				fn, body = "", nil
				continue
			}
			code := line
			if i := strings.Index(code, ";"); i >= 0 && !strings.Contains(code[:i], `c"`) {
				code = code[:i]
			}
			if strings.Contains(code, " asm ") && strings.Contains(code, "syscall") {
				g.asm[fn] = true
			}
			for _, m := range mtRefRe.FindAllStringSubmatch(code, -1) {
				body = append(body, unquoteSym(m[1]))
			}
			continue
		}
		switch {
		case strings.HasPrefix(line, "define "):
			m := mtDefineRe.FindStringSubmatch(line)
			if m == nil {
				continue
			}
			fn = unquoteSym(m[1])
			g.defined[fn] = true
			g.define(fn, true)
			// a C export or a callback's trampoline (lower.foreignEntry),
			// or a symbol the image exports: foreign code enters here
			if strings.Contains(line[:strings.Index(line, "@")], "dllexport") ||
				strings.Contains(line, ir.ForeignEntryAttr) && fn != fiberEntry {
				g.exported = append(g.exported, fn)
			}
			if !strings.HasSuffix(strings.TrimSpace(line), "{") {
				fn = "" // a one-line body is not emitted by bravac; nothing to read
			}
		case strings.HasPrefix(line, "declare "):
			if m := mtDeclRe.FindStringSubmatch(line); m != nil {
				g.declaredFn[unquoteSym(m[1])] = true
			}
		case strings.HasPrefix(line, "@"):
			m := mtGlobalRe.FindStringSubmatch(line)
			if m == nil {
				continue
			}
			name, rest := unquoteSym(m[1]), m[2]
			if globalIsDeclaration(rest) {
				continue // foreign data: reaching it is judged in multitaskReason
			}
			g.defined[name] = true
			g.define(name, false)
			var refs []string
			for _, r := range mtRefRe.FindAllStringSubmatch(rest, -1) {
				if s := unquoteSym(r[1]); s != name {
					refs = append(refs, s)
				}
			}
			g.refs[name] = append(g.refs[name], refs...)
			switch name {
			case "llvm.used", "llvm.compiler.used":
				for _, r := range refs {
					if !notEdge(r) {
						g.used = append(g.used, r)
					}
				}
				continue
			case "llvm.global_ctors", "llvm.global_dtors":
				g.roots = append(g.roots, name)
				continue
			}
			// data in a section the loader or the linker reads by place
			// (the TLS callbacks of .CRT$XL*), except the function table
			if s := mtSection.FindStringSubmatch(rest); s != nil &&
				!strings.HasPrefix(s[1], ".bravaft$") && s[1] != "llvm.metadata" {
				g.roots = append(g.roots, name)
			}
		}
	}
}

// reach walks the graph from starts. It returns why the code it reaches
// can share a count with another thread ("" when it cannot), every symbol
// it reached, and the foreign functions among them. countFree also refuses
// a count access (a reference to the link word, which every count access
// reads): the walk from the entries of other threads.
func (g *mtGraph) reach(starts []string, countFree bool) (string, map[string]bool, []string) {
	share := map[string]bool{}
	for _, s := range shareEntries {
		share[s], share[s+".nr"] = true, true
	}
	parent := map[string]string{}
	seen := map[string]bool{}
	var queue []string
	visit := func(sym, from string) {
		if !seen[sym] {
			seen[sym] = true
			parent[sym] = from
			queue = append(queue, sym)
		}
	}
	for _, r := range starts {
		visit(r, "")
	}
	chain := func(sym string) string {
		var path []string
		for s := sym; s != ""; s = parent[s] {
			path = append([]string{s}, path...)
		}
		return strings.Join(path, " -> ")
	}
	var foreign []string
	for len(queue) > 0 {
		sym := queue[0]
		queue = queue[1:]
		switch {
		case share[sym]:
			return "reaches a task or channel operation: " + chain(sym), seen, foreign
		case g.asm[sym]:
			return "reaches an inline system call: " + chain(sym), seen, foreign
		case countFree && sym == multitaskWord:
			return "code another thread runs reaches a count: " + chain(sym), seen, foreign
		}
		if !g.defined[sym] {
			if strings.HasPrefix(sym, "llvm.") {
				continue
			}
			if !g.declaredFn[sym] {
				// data no linked module defines: the link word itself, or
				// a symbol the linker makes (the image base)
				if linkerData[sym] {
					continue
				}
				return "reaches the foreign data " + sym + ": " + chain(sym), seen, foreign
			}
			foreign = append(foreign, sym)
			if !threadSafeImports[sym] && !threadStartImports[sym] {
				return "reaches the foreign function " + sym + ": " + chain(sym), seen, foreign
			}
			continue
		}
		if dormant[strings.TrimSuffix(sym, ".nr")] {
			continue
		}
		// a descriptor's release of the children runs only after a drop
		// found the last reference, and a drop reads the link word: the
		// walk for counts need not enter it
		if countFree && strings.HasPrefix(sym, "brava_desc.") {
			continue
		}
		for _, r := range g.refs[sym] {
			if !notEdge(r) {
				visit(r, sym)
			}
		}
	}
	return "", seen, foreign
}

// multitaskReason returns why the program can share a count with another
// thread ("" when it cannot), and the foreign functions it reaches.
func (g *mtGraph) multitaskReason(entries []string) (string, []string) {
	if len(g.exported) > 0 {
		sort.Strings(g.exported)
		return "foreign code can enter at " + g.exported[0], nil
	}
	// the link's own names that no module defines are the linker's (the
	// link fails on a kept symbol nobody defines): no code to walk
	var starts0 []string
	for _, e := range entries {
		if g.defined[e] {
			starts0 = append(starts0, e)
		}
	}
	why, seen, foreign := g.reach(append(append(starts0, g.roots...), g.used...), false)
	sort.Strings(foreign)
	if why != "" {
		return why, foreign
	}
	starts := false
	for _, f := range foreign {
		starts = starts || threadStartImports[f]
	}
	if !starts {
		return "", foreign
	}
	// A thread or a pool callback is started: the code it can run is a
	// code address the program took (brava.code_address, `@brava_ca.f`).
	// Every such entry the program reaches must touch no count.
	var entriesOfThreads []string
	for sym := range seen {
		if strings.HasPrefix(sym, "brava_ca.") {
			entriesOfThreads = append(entriesOfThreads, sym)
		}
	}
	sort.Strings(entriesOfThreads)
	why, _, _ = g.reach(entriesOfThreads, true)
	return why, foreign
}

// multitaskOf decides the word for a link of the modules beside inputs (the
// sealed .ll of each bitcode input, sealedModuleOf). entries are the image's
// entry and the symbols the link keeps.
func multitaskOf(inputs []string, entries []string, elf bool) (string, []string) {
	if elf {
		return "a Linux image: its runtime's threads are not analysed", nil
	}
	g := newMtGraph()
	for _, in := range inputs {
		data, err := os.ReadFile(sealedModuleOf(in))
		if err != nil {
			return "cannot read " + sealedModuleOf(in), nil
		}
		g.add(string(data))
	}
	// the runtime's code must be among what was read (its allocator is
	// the mark): a runtime linked as a native object only is not analysed
	if !g.defined["brava_rt_acquire"] {
		return "the runtime's module is not among the link's inputs", nil
	}
	return g.multitaskReason(entries)
}

// defineMultitask writes and compiles the link's module that defines the
// word (an extra input of the link, like the unbound-slot stubs), and
// returns its bitcode. The module records the decision as a comment.
func defineMultitask(user *compiledFile, ctx *compileContext, inputs []string) (string, error) {
	elf := targetIsLinux(ctx)
	reason, foreign := multitaskOf(inputs, linkEntries(elf), elf)
	var b strings.Builder
	if data, err := os.ReadFile(sealedModuleOf(user.bcPath)); err == nil {
		for _, line := range strings.Split(string(data), "\n") {
			t := strings.TrimSpace(line)
			if strings.HasPrefix(t, "target triple") || strings.HasPrefix(t, "target datalayout") {
				b.WriteString(t + "\n")
			}
		}
	}
	word := 0
	if reason != "" {
		word = 1
		fmt.Fprintf(&b, "; brava-multitask: %s\n", reason)
	} else {
		b.WriteString("; brava-multitask: none: every count is task-local (rule A1)\n")
	}
	if len(foreign) > 0 {
		fmt.Fprintf(&b, "; brava-foreign: %s\n", strings.Join(foreign, " "))
	}
	fmt.Fprintf(&b, "%s = constant i64 %d, align 8\n", lower.MultitaskSymbol, word)
	dir := filepath.Dir(user.bcPath)
	stem := strings.TrimSuffix(filepath.Base(user.bcPath), filepath.Ext(user.bcPath)) + multitaskModuleSuffix
	llPath := filepath.Join(dir, stem+".ll")
	bcPath := filepath.Join(dir, stem+".bc")
	if err := os.WriteFile(llPath, []byte(lower.SealModule(b.String())), 0o644); err != nil {
		return "", err
	}
	f := ctx.flags
	if err := f.runner(f.optPath, f.preLinkPasses(), f.targetRecord().Mattr(), "-o", bcPath, llPath); err != nil {
		return "", fmt.Errorf("opt failed on %s: %w", llPath, err)
	}
	return bcPath, nil
}

// linkEntries are the reachability roots the link itself names: the image's
// entry and the symbols it keeps.
func linkEntries(elf bool) []string {
	out := []string{"brava_main"}
	if elf {
		out = append(out, "_start")
	}
	return append(out, linkKeepList(elf)...)
}
