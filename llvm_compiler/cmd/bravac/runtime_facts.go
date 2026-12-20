package main

import (
	"fmt"
	"os"
	"path/filepath"
	"strings"

	"bravac/lower/facts"
	"bravac/lower/ir"
)

// The runtime facts record (docs/spec/design/llvm_facts_design.md 2.4) beside each runtime
// build's object (`runtime.facts` beside `runtime.obj`,
// `runtime_debug.facts` beside `runtime_debug.obj`): its promise mode, and
// per runtime function its plain signature, C4, C5 and C6, which the
// runtime's lowering derives from its bodies. Every other unit is lowered
// against the record of the runtime its program links, which replaces
// any table of runtime names in the compiler, and its object's hash
// includes the record's.

const runtimeFactsName = "runtime.facts"

// testRecordPath is the record a build is lowered against when none is
// beside the runtime it links: set only by this package's tests
// (TestMain), whose binary has no runtime beside it and whose builds link
// stand-in runtime objects.
var testRecordPath string

// writeRuntimeFacts writes the runtime unit's record into dir.
func writeRuntimeFacts(dir string, rec *facts.RuntimeRecord) error {
	return os.WriteFile(filepath.Join(dir, runtimeFactsName), []byte(rec.Format()), 0o644)
}

// recordPathOf is the record beside a runtime object.
func recordPathOf(obj string) string {
	return strings.TrimSuffix(obj, filepath.Ext(obj)) + ".facts"
}

// linkedRuntimeObj is the runtime object the program's link takes
// (linkAll, linkAllLinux): --runtime (already the mode's, selectModeRuntime),
// its -g build in `dwarf`, or the guarded `runtime_debug.obj`; without
// --runtime, the runtime beside bravac (bin\..\Runtime), the target's and
// the mode's.
func linkedRuntimeObj(ctx *compileContext) string {
	f := ctx.flags
	rt := f.runtime
	if rt == "" {
		exe, err := os.Executable()
		if err != nil {
			return ""
		}
		dir := filepath.Join(filepath.Dir(exe), "..", "Runtime")
		if targetIsLinux(ctx) {
			dir = filepath.Join(dir, "linux-x86_64")
		}
		if f.promises != "" && f.promises != "normal" {
			dir = filepath.Join(dir, f.promises)
		}
		if set := f.targetRecord().Set; set != facts.DefaultInstructionSet {
			dir = filepath.Join(dir, strings.ToLower(string(set)))
		}
		rt = filepath.Join(dir, "runtime.obj")
	}
	switch {
	case f.debugHeap:
		return filepath.Join(filepath.Dir(rt), "runtime_debug.obj")
	case f.debugInfo:
		libs := filepath.Dir(rt)
		if f.runtimeLibs != "" {
			libs = f.runtimeLibs
		}
		return filepath.Join(libs, "dwarf", filepath.Base(rt))
	}
	return rt
}

// runtimeRecord is the facts record of the runtime the program links, read
// once (nil while the build is the runtime's own: its record is being
// made). --runtime-facts names it outright.
func (ctx *compileContext) runtimeRecord() (*facts.RuntimeRecord, error) {
	if ctx.flags.runtimeUnit {
		return nil, nil
	}
	if ctx.rtRecord != nil || ctx.rtRecordErr != nil {
		return ctx.rtRecord, ctx.rtRecordErr
	}
	path := ctx.flags.runtimeFacts
	if path == "" {
		rtObj := linkedRuntimeObj(ctx)
		if err := ensureRuntimeAt(ctx.flags, rtObj); err != nil {
			ctx.rtRecordErr = err
			return nil, err
		}
		path = recordPathOf(rtObj)
		if _, err := os.Stat(path); err != nil && testRecordPath != "" {
			path = testRecordPath
		}
	}
	data, err := os.ReadFile(path)
	if err != nil {
		ctx.rtRecordErr = fmt.Errorf("bravac: the runtime facts record %s cannot be read (build the runtime: build.bat): %w", path, err)
		return nil, ctx.rtRecordErr
	}
	rec, err := facts.ParseRuntimeRecord(string(data))
	if err != nil {
		ctx.rtRecordErr = fmt.Errorf("bravac: %s: %w", path, err)
		return nil, ctx.rtRecordErr
	}
	mode := ctx.flags.promises
	if mode == "" {
		mode = "normal"
	}
	if rec.Mode != mode {
		ctx.rtRecordErr = fmt.Errorf("bravac: -promises=%s: the runtime facts record %s is of mode %s (P6: units of different modes never link together)", mode, path, rec.Mode)
		return nil, ctx.rtRecordErr
	}
	if set := ctx.flags.targetRecord().Set; rec.Set != set {
		ctx.rtRecordErr = fmt.Errorf("bravac: instruction set %s: the runtime facts record %s is of %s (B2: a program links the runtime of its own instruction set)", set, path, rec.Set)
		return nil, ctx.rtRecordErr
	}
	ctx.rtRecord = rec
	return rec, nil
}

// selectSetRuntime points the link at the runtime of the build's
// instruction set (B2, R-14-MANIFEST-23): the default's is --runtime
// itself, another's the subdirectory named after it (rt.bat builds
// Runtime\avxfma), in mode normal only, without -g or --debug-heap.
func selectSetRuntime(f *flags) error {
	set := f.targetRecord().Set
	if set == facts.DefaultInstructionSet || f.runtime == "" || f.runtimeUnit {
		return nil
	}
	if (f.promises != "" && f.promises != "normal") || f.debugHeap || f.debugInfo {
		return fmt.Errorf("bravac: instruction set %s: its runtime is built only in mode normal, without -g or --debug-heap", set)
	}
	if f.runtimeLibs == "" {
		f.runtimeLibs = filepath.Dir(f.runtime)
	}
	f.runtime = filepath.Join(filepath.Dir(f.runtime), strings.ToLower(string(set)), filepath.Base(f.runtime))
	return ensureRuntimeAt(*f, f.runtime)
}

// runtimeFactsMode reads the mode a runtime facts record names; ok is
// false when there is no record.
func runtimeFactsMode(dir string) (mode string, ok bool, err error) {
	data, err := os.ReadFile(filepath.Join(dir, runtimeFactsName))
	if os.IsNotExist(err) {
		return "", false, nil
	}
	if err != nil {
		return "", false, err
	}
	for _, ln := range strings.Split(strings.ReplaceAll(string(data), "\r\n", "\n"), "\n") {
		if m, found := strings.CutPrefix(ln, "mode "); found {
			return strings.TrimSpace(m), true, nil
		}
	}
	return "", true, fmt.Errorf("%s: names no mode", filepath.Join(dir, runtimeFactsName))
}

// selectModeRuntime points the link at the runtime of the program's
// promise mode (P6: units of different modes never link together). The
// `normal` runtime is --runtime itself; another mode's is the
// subdirectory named after it (rt.bat builds Runtime\none and
// Runtime\check). The -g and --debug-heap runtimes exist only in
// `normal`. A runtime whose record names another mode is refused; a
// `normal` runtime without a record predates it and is `normal`.
func selectModeRuntime(f *flags) error {
	mode, err := ir.ParseMode(f.promises)
	if err != nil {
		return err
	}
	if f.runtime == "" || f.runtimeUnit {
		return nil
	}
	if mode != ir.ModeNormal {
		if f.debugHeap || f.debugInfo {
			return fmt.Errorf("bravac: -promises=%s: the -g and --debug-heap runtimes are built only in mode normal", mode)
		}
		f.runtimeLibs = filepath.Dir(f.runtime)
		f.runtime = filepath.Join(f.runtimeLibs, mode.String(), filepath.Base(f.runtime))
	}
	if err := ensureRuntimeAt(*f, f.runtime); err != nil {
		return err
	}
	got, ok, err := runtimeFactsMode(filepath.Dir(f.runtime))
	if err != nil {
		return err
	}
	if !ok {
		if mode == ir.ModeNormal {
			return nil
		}
		return fmt.Errorf("bravac: -promises=%s: %s has no runtime facts record: build the mode's runtime (rt.bat)", mode, f.runtime)
	}
	if got != mode.String() {
		return fmt.Errorf("bravac: -promises=%s: the runtime %s was built in mode %s (P6: units of different modes never link together)", mode, f.runtime, got)
	}
	return nil
}

// defineProven gives the program unit's module, on the link path, the one
// definition of @brava.proven (docs/spec/design/llvm_facts_design.md 7.3): the flag a
// ProofGuarded check reads, false until F8 defines it true for a program
// that meets R-00-VERIFY-11. Every other unit declares it external; the
// program's own declaration, if its checks read the flag, becomes the
// definition (a module cannot both declare and define it).
func defineProven(ll string) string {
	decl := facts.ProvenSymbol + " = external constant i1\n"
	def := facts.ProvenSymbol + " = constant i1 false\n"
	if strings.Contains(ll, decl) {
		return strings.Replace(ll, decl, def, 1)
	}
	if !strings.HasSuffix(ll, "\n") {
		ll += "\n"
	}
	return ll + def
}
