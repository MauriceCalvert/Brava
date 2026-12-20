//go:build windows

// brava-prof is a sampling profiler for Brava programs on Windows.
//
//	brava-prof [flags] program.exe [args...]   start a program and profile it
//	brava-prof [flags] -pid N                  profile a running process
//
// It samples every thread of the target at a fixed rate. A thread that has
// not run since the previous tick (its cycle counter did not move) is counted
// idle and left alone; a running one is suspended for the few microseconds
// it takes to copy its registers and the top of its stack. Stacks are walked
// afterwards from the copy with the x64 unwind tables of each module, and
// symbolized with llvm-symbolizer from the DWARF that `bravac -g` emits,
// inlined frames included; system DLL frames are named from their exports.
//
// The report lists the threads' load, functions by self and total time with
// their hottest line, the hottest source lines, and a call tree. -svg writes
// an interactive flame graph, -folded the collapsed stacks other flame-graph
// tools read. llvm_compiler\bprof.bat builds a source with -g and runs this.
package main

import (
	"flag"
	"fmt"
	"io"
	"os"
	"os/exec"
	"os/signal"
	"path/filepath"
	"strings"
	"syscall"
	"time"
)

func main() {
	os.Exit(run())
}

func run() int {
	var (
		hz         = flag.Int("hz", 1000, "samples per second per thread")
		duration   = flag.Duration("duration", 0, "stop after this long (default: when the program ends or on Ctrl-C)")
		delay      = flag.Duration("delay", 0, "start sampling after this long (skip start-up)")
		pid        = flag.Int("pid", 0, "attach to a running process instead of starting one")
		idle       = flag.Bool("idle", false, "also record stacks of threads that did not run since the last tick")
		busyCycles = flag.Uint64("busy", 200_000, "CPU cycles a thread must use between ticks to count as running")
		depth      = flag.Int("depth", 256, "deepest stack recorded, in frames")
		stackKB    = flag.Int("stack", 512, "stack bytes copied per sample, in KiB")
		top        = flag.Int("top", 30, "functions listed")
		lines      = flag.Int("lines", 20, "hot source lines listed")
		treeMin    = flag.Float64("tree", 1.5, "call-tree cut-off in percent of samples (0: no tree)")
		treeDepth  = flag.Int("tree-depth", 40, "deepest call-tree level printed")
		out        = flag.String("o", "", "also write the report to this file")
		svg        = flag.String("svg", "", "write a flame graph (SVG) to this file")
		folded     = flag.String("folded", "", "write collapsed stacks to this file")
		symbolizer = flag.String("symbolizer", "", "llvm-symbolizer to use (default: C:\\Program Files\\LLVM\\bin, then PATH)")
		raw        = flag.Bool("raw", false, "show linkage names instead of Package.function")
		keep       = flag.Bool("keep", false, "leave a started program running when sampling stops")
		quiet      = flag.Bool("quiet", false, "discard the started program's output")
	)
	flag.Usage = func() {
		fmt.Fprintf(os.Stderr, "usage: brava-prof [flags] program.exe [args...]\n       brava-prof [flags] -pid N\n\n")
		flag.PrintDefaults()
	}
	flag.Parse()
	if (*pid == 0) == (flag.NArg() == 0) || *hz < 1 || *hz > 10000 {
		flag.Usage()
		return 2
	}
	tool, err := findSymbolizer(*symbolizer)
	if err != nil {
		return fail(err)
	}

	// start or attach
	var cmd *exec.Cmd
	exited := make(chan struct{})
	program := fmt.Sprintf("process %d", *pid)
	if *pid == 0 {
		cmd = exec.Command(flag.Arg(0), flag.Args()[1:]...)
		cmd.Stdin = os.Stdin
		cmd.Stdout, cmd.Stderr = os.Stdout, os.Stderr
		if *quiet {
			cmd.Stdout, cmd.Stderr = io.Discard, io.Discard
		}
		if err := cmd.Start(); err != nil {
			return fail(err)
		}
		*pid = cmd.Process.Pid
		program = strings.Join(append([]string{filepath.Base(flag.Arg(0))}, flag.Args()[1:]...), " ")
		go func() { cmd.Wait(); close(exited) }()
	}
	t, err := openTarget(uint32(*pid))
	if err != nil {
		if cmd != nil {
			cmd.Process.Kill()
		}
		return fail(err)
	}
	defer t.close()
	if cmd == nil {
		go func() { waitExit(t); close(exited) }()
	}

	interrupt := make(chan os.Signal, 1)
	signal.Notify(interrupt, os.Interrupt)
	stopReason := "the program ended"

	if *delay > 0 {
		select {
		case <-time.After(*delay):
		case <-exited:
			return fail(fmt.Errorf("the program ended during the %v delay", *delay))
		case <-interrupt:
			stopReason = "interrupted"
		}
	}

	// sample
	p := newProfile(program)
	s := newSampler(t, p, *idle, *busyCycles, *depth, *stackKB)
	raisePriority()
	var deadline <-chan time.Time
	if *duration > 0 {
		deadline = time.After(*duration)
	}
	pace := newPacer(time.Second / time.Duration(*hz))
	defer pace.close()
	p.start = time.Now()
	lastScan := time.Time{}
sampling:
	for stopReason != "interrupted" {
		pace.wait()
		select {
		case <-exited:
			break sampling
		case <-deadline:
			stopReason = fmt.Sprintf("%v elapsed", *duration)
			break sampling
		case <-interrupt:
			stopReason = "interrupted"
			continue
		default:
		}
		begin := time.Now()
		if begin.Sub(lastScan) >= 100*time.Millisecond {
			t.refreshThreads()
			lastScan = begin
		}
		s.tick()
		p.cost += time.Since(begin)
		p.ticks++
	}
	p.elapsed = time.Since(p.start)
	signal.Stop(interrupt)
	if cmd != nil && !*keep {
		select {
		case <-exited:
		default:
			cmd.Process.Kill()
			<-exited
		}
	}
	fmt.Fprintf(os.Stderr, "brava-prof: stopped (%s), resolving %d stacks\n", stopReason, len(p.stacks))

	// resolve and report
	t.modules.refresh()
	p.threads = t.stats
	stacks, err := p.resolve(&t.modules, symbolizerFor(tool, t.modules.exe, *raw))
	if err != nil {
		return fail(err)
	}
	opt := reportOptions{top: *top, lines: *lines, treeMin: *treeMin, treeDepth: *treeDepth}
	var report strings.Builder
	writeReport(&report, p, stacks, opt)
	if !hasSourceLines(stacks) {
		report.WriteString("\nno source lines: build the program with `bravac -g` (llvm_compiler\\bprof.bat does)\n")
	}
	fmt.Print(report.String())
	if *out != "" {
		if err := os.WriteFile(*out, []byte(report.String()), 0o644); err != nil {
			return fail(err)
		}
	}
	if *folded != "" {
		if err := writeFile(*folded, func(w io.Writer) { writeFolded(w, stacks) }); err != nil {
			return fail(err)
		}
	}
	if *svg != "" {
		title := fmt.Sprintf("%s — %d samples, %.1f s", program, sampleCount(stacks), p.elapsed.Seconds())
		if err := writeFile(*svg, func(w io.Writer) { writeFlame(w, title, callTree(stacks)) }); err != nil {
			return fail(err)
		}
		fmt.Fprintf(os.Stderr, "brava-prof: flame graph in %s\n", *svg)
	}
	return 0
}

func symbolizerFor(tool, exe string, raw bool) symbolizer {
	return symbolizer{tool: tool, exe: exe, raw: raw}
}

// waitExit blocks until an attached process ends.
func waitExit(t *target) {
	syscall.WaitForSingleObject(t.process, syscall.INFINITE)
}

func hasSourceLines(stacks []stack) bool {
	for _, s := range stacks {
		for _, f := range s.frames {
			if f.file != "" {
				return true
			}
		}
	}
	return len(stacks) == 0
}

func sampleCount(stacks []stack) int {
	n := 0
	for _, s := range stacks {
		n += s.count
	}
	return n
}

func writeFile(path string, write func(io.Writer)) error {
	f, err := os.Create(path)
	if err != nil {
		return err
	}
	write(f)
	return f.Close()
}

func fail(err error) int {
	fmt.Fprintln(os.Stderr, "brava-prof:", err)
	return 1
}
