package main

import (
	"fmt"
	"os"
	"path/filepath"
	"sort"
	"strings"

	"bravac/lower"
)

// The binder (R-14-REACH-1..3, docs/implement/reachability_proof_plan.md).
//
// Reachability is decided here, from the references of the modules the link
// takes, and written to a report beside the image. The walk is the one
// multitask.go makes (the same graph): the roots are the image's entry, the
// symbols the link keeps, @llvm.used, the global constructors, data in a
// section the loader reads by place, and every function foreign code can
// enter; an edge is any reference to a symbol from a function or from a
// global's initialiser. The function table (brava_ft.*) is no edge: it names
// frames, it is never called.
//
// The report is evidence (R-14-REACH-3): it traces every reachable symbol to
// the module that defines it and to one chain of references from a root.

// reachReportHeader names the report's format.
const reachReportHeader = "brava-reach-report 1"

// reachEntry is one reachable symbol.
type reachEntry struct {
	sym    string
	module string
	fn     bool
	chain  []string // the roots-to-symbol path, the symbol last
}

// reachReport is the result of the walk.
type reachReport struct {
	roots   []string
	entries map[string]*reachEntry
	graph   *mtGraph
}

func newMtGraph() *mtGraph {
	return &mtGraph{refs: map[string][]string{}, defined: map[string]bool{}, declaredFn: map[string]bool{}, asm: map[string]bool{}}
}

// moduleName is the name a report gives the module read from path: the
// file's stem.
func moduleName(path string) string {
	return strings.TrimSuffix(filepath.Base(path), filepath.Ext(path))
}

// bindReach reads the sealed module of each bitcode input and walks from
// entries (the image's entry and the symbols the link keeps) and the graph's
// own roots.
func bindReach(inputs, entries []string) (*reachReport, error) {
	g := newMtGraph()
	for _, in := range inputs {
		ll := sealedModuleOf(in)
		data, err := os.ReadFile(ll)
		if err != nil {
			return nil, fmt.Errorf("reach: cannot read %s: %w", ll, err)
		}
		g.addNamed(moduleName(ll), string(data))
	}
	return g.bind(entries), nil
}

// bind walks the graph breadth first, so each chain is a shortest one.
func (g *mtGraph) bind(entries []string) *reachReport {
	r := &reachReport{entries: map[string]*reachEntry{}, graph: g}
	var starts []string
	for _, e := range entries {
		if g.defined[e] {
			starts = append(starts, e)
		}
	}
	// the runtime's fixed roots (R-14-REACH-2): the task fiber's entry and the
	// panic path the stack bound reads. @llvm.used is no root of its own: the
	// modules list the closed keep list and these roots there, and a function
	// listed anywhere else is one the binder must not reach by that means.
	rest := append(append(append([]string(nil), g.roots...), g.exported...), lower.StackRootRuntime...)
	keep := map[string]bool{}
	for _, e := range append(entries, lower.StackRootRuntime...) {
		keep[e] = true
	}
	for _, u := range g.used {
		if keep[u] {
			rest = append(rest, u)
		}
	}
	sort.Strings(rest)
	starts = append(starts, rest...)
	parent := map[string]string{}
	var queue []string
	visit := func(sym, from string) {
		if _, ok := parent[sym]; !ok && g.defined[sym] {
			parent[sym] = from
			queue = append(queue, sym)
		}
	}
	for _, s := range starts {
		if _, ok := parent[s]; !ok && g.defined[s] {
			r.roots = append(r.roots, s)
		}
		visit(s, "")
	}
	for len(queue) > 0 {
		sym := queue[0]
		queue = queue[1:]
		for _, ref := range g.refs[sym] {
			if !notEdge(ref) {
				visit(ref, sym)
			}
		}
	}
	for sym := range parent {
		var chain []string
		for s := sym; s != ""; s = parent[s] {
			chain = append([]string{s}, chain...)
		}
		r.entries[sym] = &reachEntry{sym: sym, module: g.module[sym], fn: g.isFn[sym], chain: chain}
	}
	return r
}

// has reports whether sym is reachable.
func (r *reachReport) has(sym string) bool { return r.entries[sym] != nil }

// symbols returns the reachable symbols in name order.
func (r *reachReport) symbols() []string {
	out := make([]string, 0, len(r.entries))
	for s := range r.entries {
		out = append(out, s)
	}
	sort.Strings(out)
	return out
}

// text renders the report: a header, the roots, then one line per reachable
// symbol in name order: `F` (function) or `D` (data), the symbol, the module
// that defines it and the chain of references from a root. The text depends
// on the modules only, so two builds of one program write one report.
func (r *reachReport) text() string {
	var b strings.Builder
	fns := 0
	for _, e := range r.entries {
		if e.fn {
			fns++
		}
	}
	fmt.Fprintf(&b, "%s\n", reachReportHeader)
	fmt.Fprintf(&b, "roots %s\n", strings.Join(r.roots, " "))
	fmt.Fprintf(&b, "symbols %d functions %d\n", len(r.entries), fns)
	for _, s := range r.symbols() {
		e := r.entries[s]
		kind := "D"
		if e.fn {
			kind = "F"
		}
		fmt.Fprintf(&b, "%s %s %s %s\n", kind, e.sym, e.module, strings.Join(e.chain, " > "))
	}
	return b.String()
}

// reachReportPath is where the report of the image is written: beside it.
func reachReportPath(image string) string { return image + ".reach" }

// reachLinkArgs is what the link does with its modules before the linker
// runs, and the arguments that carry the result to it: the callback values
// are checked (callback_table.go), the proof set (proof_set.go) and the
// reachability report are written beside the image, and the linker is told to keep what the link must keep: the
// closed keep list, and the function-table entry of every function the
// report reaches (lower.FrameEntryPrefix). An entry the link does not name is
// removed with its function, whatever else the unit holds. The entries go in
// a response file beside the image: a program reaches more of them than a
// command line holds.
func reachLinkArgs(ctx *compileContext, user *compiledFile, inputs []string, rtObj, image string, elf bool) ([]string, error) {
	if err := checkCallbackValues(ctx, inputs, rtObj); err != nil {
		return nil, err
	}
	if err := writeProofSet(user, ctx, image); err != nil {
		return nil, err
	}
	r, err := writeReachReport(inputs, elf, image)
	if err != nil {
		return nil, err
	}
	var args []string
	for _, sym := range linkKeepList(elf) {
		if elf {
			args = append(args, "-u", sym)
		} else {
			args = append(args, "/include:"+sym)
		}
	}
	rsp := image + ".ft.rsp"
	if err := os.WriteFile(rsp, []byte(r.frameEntryArgs(elf)), 0o644); err != nil {
		return nil, err
	}
	return append(args, "@"+rsp), nil
}

// frameEntryArgs is the linker's option for each function-table entry whose
// function the report reaches, one per line, in name order. An entry names
// the unit that defines its function (lower.FrameEntryPrefix: a function two
// units define under one name has an entry in each, and both are kept: a
// copy the report does not reach is no larger than its entry). The entry's
// function is the first symbol its initialiser refers to, which is not
// always the one its name says: the status ABI retargets the entry of a
// function that cannot raise to the function's `.nr` body. Every reached
// function keeps its entry, the `.nr` bodies among them: an entry is a
// reference that takes the function's address, which keeps the whole-program
// optimiser from changing its calling convention or its arguments, and a
// `.nr` body of the debug runtime so changed fails the code generator's
// debug-info check (R-00-REPR-2 `run_by_value_params`, built with
// `--debug-heap`).
func (r *reachReport) frameEntryArgs(elf bool) string {
	var out []string
	for sym := range r.graph.defined {
		rest, ok := strings.CutPrefix(sym, lower.FrameEntryPrefix)
		if !ok || !strings.Contains(rest, ".") || len(r.graph.refs[sym]) == 0 {
			continue
		}
		target := r.graph.refs[sym][0]
		if fn := r.entries[target]; fn != nil && fn.fn {
			if elf {
				out = append(out, "--undefined="+sym)
			} else {
				out = append(out, "/include:"+sym)
			}
		}
	}
	sort.Strings(out)
	return strings.Join(out, "\n") + "\n"
}

// checkReachImage is the symbol check (R-14-REACH-1): every `brava_`
// function of the linked image is one the report reaches, or a variant of
// one (reachBase). An image holding any other is removed and the build
// fails, naming the first of them: something kept code the binder did not
// reach (a function listed in @llvm.used, a root the binder does not walk).
// A COFF image's symbols are read from the linker's map; an ELF image's
// symbols are not read yet (finding #3243), so its check is the include
// list's alone. A link at LTO level 0 (`--debug-mode`, `-O0`) is not checked.
func checkReachImage(f flags, image string, elf bool) error {
	if elf || f.ltoLevel() == "0" {
		// (the whole-program link at level 0 keeps the code nothing
		// reaches: finding #3311)
		return nil
	}
	mp, err := os.ReadFile(reachMapPath(image))
	if err != nil {
		if f.runner != nil || f.fakeTools {
			return nil // a test's fake runner made no image to read
		}
		return fmt.Errorf("reach: the linker wrote no map of %s: %w", image, err)
	}
	rep, err := os.ReadFile(reachReportPath(image))
	if err != nil {
		return err
	}
	extra := parseReachReport(string(rep)).extras(string(mp))
	if len(extra) == 0 {
		return nil
	}
	os.Remove(image)
	if len(extra) > 8 {
		extra = append(extra[:8], fmt.Sprintf("and %d more", len(extra)-8))
	}
	return fmt.Errorf("reach: R-14-REACH-1: the image holds %s, which the reachability report (%s) does not reach",
		strings.Join(extra, ", "), reachReportPath(image))
}

// checkLinkedImage holds the linked image to what the link promised: the
// reachability check (R-14-REACH-1), then the imports it binds.
func checkLinkedImage(user *compiledFile, ctx *compileContext, f flags, linker, image string) error {
	if err := checkReachImage(f, image, false); err != nil {
		return err
	}
	return checkLinkedImports(user, ctx, f, linker, image)
}

// parseReachReport reads back the symbols a report names.
func parseReachReport(text string) *reachReport {
	r := &reachReport{entries: map[string]*reachEntry{}}
	for _, ln := range strings.Split(text, "\n") {
		if f := strings.Fields(ln); len(f) >= 3 && (f[0] == "F" || f[0] == "D") {
			r.entries[f[1]] = &reachEntry{sym: f[1], module: f[2], fn: f[0] == "F"}
		}
	}
	return r
}

// reachMapPath is the linker's map of the image: its symbols.
func reachMapPath(image string) string {
	return strings.TrimSuffix(image, filepath.Ext(image)) + ".map"
}

// writeReachReport binds the link's modules and writes the report beside the
// image (R-14-REACH-3: on every build). A link whose modules cannot be read
// fails: a build without its report is not certifiable.
func writeReachReport(inputs []string, elf bool, image string) (*reachReport, error) {
	r, err := bindReach(inputs, linkEntries(elf))
	if err != nil {
		return nil, err
	}
	if err := os.WriteFile(reachReportPath(image), []byte(r.text()), 0o644); err != nil {
		return nil, err
	}
	return r, nil
}

// reachBase is the name a symbol has in the modules when the code generator
// or the lowerer made it a variant: the lowerer's variants (the stack-check
// twins `.leaf` and `.nr`, `.vp`, `.sret`, `$own`, ..., lower.VariantSuffixes)
// and the optimiser's clones (`.<n>`, `.cold`, `.llvm.<n>`, a generator's
// `.resume`, `.destroy` and `.cleanup`). The twins keep one frame-table entry
// under the base name. A generator's `<fn>$coro` body is held whole.
func reachBase(sym string) string { return lower.BaseSymbol(sym) }

// mapSymbols are the functions of Brava's own code in the linker's map of an
// image: the `Publics by Value` lines in its text section whose name starts
// with `brava_`.
func mapSymbols(mapText string) []string {
	var out []string
	seen := map[string]bool{}
	in := false
	for _, ln := range strings.Split(mapText, "\n") {
		if strings.Contains(ln, "Publics by Value") {
			in = true
			continue
		}
		f := strings.Fields(ln)
		// code only: the first section of the image is its text
		if !in || len(f) < 4 || !strings.HasPrefix(f[0], "0001:") || !strings.HasPrefix(f[1], "brava_") || seen[f[1]] {
			continue
		}
		seen[f[1]] = true
		out = append(out, f[1])
	}
	sort.Strings(out)
	return out
}

// reachExtras are the `brava_` symbols of the image the report does not
// name: a symbol is covered when the report names it or a variant of the same
// base (reachBase). A non-empty result means something outside the binder's
// decision kept code in the image (R-14-REACH-1: the image holds what the
// report reaches, no more).
func (r *reachReport) extras(mapText string) []string {
	covered := map[string]bool{}
	for s, e := range r.entries {
		if e.fn {
			covered[reachBase(s)] = true
		}
	}
	var out []string
	for _, s := range mapSymbols(mapText) {
		if !covered[reachBase(s)] && !r.has(s) {
			out = append(out, s)
		}
	}
	return out
}
