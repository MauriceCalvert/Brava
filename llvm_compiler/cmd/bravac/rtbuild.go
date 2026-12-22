package main

import (
	"bytes"
	"crypto/sha256"
	"encoding/hex"
	"fmt"
	"io"
	"io/fs"
	"os"
	"os/exec"
	"path/filepath"
	"regexp"
	"runtime"
	"sort"
	"strings"
	"sync"

	"bravac/lower"
)

// The runtime builder (`bravac --build-runtime VARIANT`, and on demand from
// any build that links the canonical runtime). The runtime is a tree of
// packages, each built as its own unit (docs/implement/runtime_units_plan.md),
// and a variant is rebuilt when its build key changes: the bravac binary,
// the variant's flags, or a runtime source.
//
//   - The front end (bravac --runtime-unit) compiles the units, reusing
//     every unit whose sources and dependencies are unchanged, and lists
//     their bitcode in runtime.units, the link's runtime inputs.
//   - The store check (W1, W2, W6) runs over every unit's module, and the
//     builder checks that some unit defines each entry of the keep list
//     and each root of the stack bound.
//   - The stack profile is each unit's, at the variant's level, kept beside
//     the unit and redone when its module changes; runtime.stack is their
//     union.
//
// The guarded debug runtime (-debug-heap) is assembled from the same
// sources as one package (the memory overlay swapped in, the sequence
// accessors given slot checks: assembleDebugRuntime) and built as one module.
//
// A variant is built under its directory's lock (coreCacheLock), once per
// process; a build that needs a variant waits for one being built by
// another and then finds it current.

// rtVariant is one runtime build: the directory under Runtime\ it is
// written to ("" for Runtime\ itself) and the front end's flags.
type rtVariant struct {
	name  string
	level string // -O2, -O0
	flags []string
}

var rtVariants = []rtVariant{
	{name: "", level: "-O2"},
	{name: "dwarf", level: "-O0", flags: []string{"-g"}},
	{name: "linux-x86_64", level: "-O2", flags: []string{"--target", "x86_64-unknown-linux-gnu"}},
	{name: "linux-x86_64/dwarf", level: "-O0", flags: []string{"-g", "--target", "x86_64-unknown-linux-gnu"}},
	{name: "none", level: "-O2", flags: []string{"-promises=none"}},
	{name: "check", level: "-O2", flags: []string{"-promises=check"}},
	{name: "avxfma", level: "-O2", flags: []string{"-instruction-set=AvxFma"}},
}

func rtVariantNamed(name string) (rtVariant, bool) {
	for _, v := range rtVariants {
		if v.name == name {
			return v, true
		}
	}
	return rtVariant{}, false
}

// isaFlags are the flags --print-target-flags and --stack-profile take for
// the variant (its instruction set).
func (v rtVariant) isaFlags() []string {
	var out []string
	for _, f := range v.flags {
		if strings.HasPrefix(f, "-instruction-set=") {
			out = append(out, f)
		}
	}
	return out
}

// runtimePendingList is the repository's list of units whose proof does not
// yet succeed (verification/prove_pending.txt, two levels above the runtime
// directory), or "" outside a source tree.
func runtimePendingList(root string) string {
	p := filepath.Join(root, "..", "..", "verification", "prove_pending.txt")
	if st, err := os.Stat(p); err != nil || st.IsDir() {
		return ""
	}
	return p
}

// canonicalRuntimeRoot is the runtime directory beside the running bravac
// (bin\..\Runtime): the only one the builder writes.
func canonicalRuntimeRoot() string {
	exe, err := os.Executable()
	if err != nil {
		return ""
	}
	if r, err := filepath.EvalSymlinks(exe); err == nil {
		exe = r
	}
	root, err := filepath.Abs(filepath.Join(filepath.Dir(exe), "..", "Runtime"))
	if err != nil {
		return ""
	}
	if st, err := os.Stat(filepath.Join(root, "runtime.brava")); err != nil || st.IsDir() {
		return "" // not a runtime source tree (a test binary, an installed bravac)
	}
	return root
}

// checkRuntimeDirName holds the runtime's directory to the name its packages
// are written under. A package's directory is named as the package
// (R-12-DISK-6), and the runtime is package `Runtime`: on a case-insensitive
// disk a directory created as `runtime` by an older build still opens as
// `Runtime`, but the build then finds none of the `Runtime.Rt<Leaf>`
// packages and says each one is not found. Say what is wrong instead.
func checkRuntimeDirName(root string) error {
	parent := filepath.Dir(root)
	entries, err := os.ReadDir(parent)
	if err != nil {
		return nil
	}
	want := filepath.Base(root)
	for _, e := range entries {
		if strings.EqualFold(e.Name(), want) && e.Name() != want {
			return fmt.Errorf("bravac: the runtime directory %s is named %q on disk, and a package's directory is named as the package (R-12-DISK-6): rename it to %q (a case-only rename, through a temporary name on Windows)",
				root, e.Name(), want)
		}
	}
	return nil
}

func samePath(a, b string) bool {
	if runtime.GOOS == "windows" {
		return strings.EqualFold(filepath.Clean(a), filepath.Clean(b))
	}
	return filepath.Clean(a) == filepath.Clean(b)
}

var (
	rtEnsured   = map[string]bool{}
	rtEnsuredMu sync.Mutex
)

// ensureRuntimeAt builds, if stale, the canonical runtime variant whose
// object is rtObj; any other runtime (a stand-in, an explicit path outside
// the canonical tree) is left alone. The guarded debug runtime
// (runtime_debug.obj, for Windows or beside the Linux variant) is built by
// buildDebugRuntime.
func ensureRuntimeAt(f flags, rtObj string) error {
	// the Linux host builds its runtime with rt.sh
	if runtime.GOOS != "windows" || f.runtimeUnit || rtObj == "" || f.fakeTools {
		return nil
	}
	root := canonicalRuntimeRoot()
	if root == "" {
		return nil
	}
	if err := checkRuntimeDirName(root); err != nil {
		return err
	}
	abs, err := filepath.Abs(rtObj)
	if err != nil {
		return nil
	}
	dir := filepath.Dir(abs)
	base := strings.ToLower(filepath.Base(abs))
	rtEnsuredMu.Lock()
	defer rtEnsuredMu.Unlock()
	key := strings.ToLower(abs)
	if rtEnsured[key] {
		return nil
	}
	rel, err := filepath.Rel(root, dir)
	if err != nil || strings.HasPrefix(rel, "..") {
		return nil
	}
	name := strings.ToLower(filepath.ToSlash(rel))
	if name == "." {
		name = ""
	}
	if base == "runtime_debug.obj" && (name == "" || name == "linux-x86_64") {
		if err := buildDebugRuntime(f, root, name != ""); err != nil {
			return err
		}
		rtEnsured[key] = true
		return nil
	}
	if base != "runtime.obj" {
		return nil
	}
	v, ok := rtVariantNamed(name)
	if !ok {
		return nil
	}
	if err := buildRuntimeVariant(f, root, v); err != nil {
		return err
	}
	rtEnsured[key] = true
	return nil
}

// llvmTool is the LLVM tool the runtime is built with: the flag's path
// when it names a file, else the LLVM install rt.bat used, else PATH.
func llvmTool(flagPath, name string) string {
	if flagPath != "" && flagPath != name {
		return flagPath
	}
	if runtime.GOOS == "windows" {
		p := filepath.Join(`C:\Program Files\LLVM\bin`, name+".exe")
		if _, err := os.Stat(p); err == nil {
			return p
		}
	}
	return name
}

// runtimeSources are the runtime's source files, by path: its entry and
// every package below it (the directories Rt<Leaf>; a variant's outputs are
// not sources).
func runtimeSources(root string) ([]string, error) {
	var srcs []string
	err := filepath.WalkDir(root, func(p string, d fs.DirEntry, err error) error {
		if err != nil {
			return err
		}
		if d.IsDir() {
			if p != root && !strings.HasPrefix(d.Name(), "Rt") {
				return filepath.SkipDir
			}
			return nil
		}
		if strings.HasSuffix(p, ".brava") {
			srcs = append(srcs, p)
		}
		return nil
	})
	sort.Strings(srcs)
	return srcs, err
}

// hashTree hashes the files at paths under their names relative to root.
func hashTree(h io.Writer, root string, paths []string) error {
	for _, p := range paths {
		data, err := os.ReadFile(p)
		if err != nil {
			return err
		}
		rel, err := filepath.Rel(root, p)
		if err != nil {
			rel = p
		}
		fmt.Fprintf(h, "\x00%s\x00%d\x00", filepath.ToSlash(rel), len(data))
		h.Write(data)
	}
	return nil
}

func readStamp(path string) string {
	data, err := os.ReadFile(path)
	if err != nil {
		return ""
	}
	return strings.TrimSpace(string(data))
}

func allExist(paths ...string) bool {
	for _, p := range paths {
		if _, err := os.Stat(p); err != nil {
			return false
		}
	}
	return true
}

// runTool runs a build step, its output shown only when it fails.
func runTool(tool string, args ...string) error {
	cmd := exec.Command(tool, args...)
	out, err := cmd.CombinedOutput()
	if err != nil {
		return fmt.Errorf("runtime build: %s %s: %v\n%s", filepath.Base(tool), strings.Join(args, " "), err, out)
	}
	return nil
}

func (v rtVariant) linux() bool {
	for _, f := range v.flags {
		if strings.Contains(f, "linux") {
			return true
		}
	}
	return false
}

// buildRuntimeVariant brings Runtime\<v.name> up to date (see the file
// comment for the stages).
func buildRuntimeVariant(f flags, root string, v rtVariant) error {
	dir := root
	if v.name != "" {
		dir = filepath.Join(root, filepath.FromSlash(v.name))
	}
	self, err := os.Executable()
	if err != nil {
		return err
	}
	srcs, err := runtimeSources(root)
	if err != nil {
		return err
	}
	units := filepath.Join(dir, runtimeUnitsName)
	stack := filepath.Join(dir, "runtime.stack")
	factsPath := filepath.Join(dir, runtimeFactsName)

	bh := sha256.New()
	fmt.Fprintf(bh, "bravac:%s\x00variant:%s\x00%s\x00%s", compilerBinaryHash(), v.name, v.level, strings.Join(v.flags, " "))
	if err := hashTree(bh, root, srcs); err != nil {
		return err
	}
	pending := runtimePendingList(root)
	if pending != "" {
		// which units' failures are warnings decides whether the build stops
		b, err := os.ReadFile(pending)
		if err != nil {
			return err
		}
		fmt.Fprintf(bh, "\x00pending:%x", sha256.Sum256(b))
	}
	buildKey := hex.EncodeToString(bh.Sum(nil))
	buildStamp := filepath.Join(dir, "runtime.build.sha256")
	fresh := func() bool {
		if readStamp(buildStamp) != buildKey || !allExist(units, stack, factsPath) {
			return false
		}
		bcs, err := readRuntimeUnits(units)
		return err == nil && allExist(bcs...)
	}
	if fresh() {
		return nil // the common case, without the lock
	}
	if err := os.MkdirAll(dir, 0o755); err != nil {
		return err
	}
	unlock, err := coreCacheLock(dir, "runtime")
	if err != nil {
		return err
	}
	defer unlock()
	if fresh() {
		return nil // another compile built it while this one waited
	}
	fmt.Fprintf(os.Stderr, "bravac: building the runtime %s\n", filepath.Join("Runtime", filepath.FromSlash(v.name)))
	// no stamp while the outputs are being replaced: a build that stops
	// part way leaves outputs no later build takes for fresh
	if err := os.Remove(buildStamp); err != nil && !os.IsNotExist(err) {
		return err
	}

	// the runtime is proven like any unit (R-00-TIER-4, R-00-VERIFY-9); the
	// units of the repository's pending list report their failures as
	// warnings
	front := []string{"--runtime-unit", "--out", dir, v.level}
	if pending != "" {
		front = append(front, "--prove-pending", pending)
	}
	front = append(front, v.flags...)
	if err := runTool(self, append(front, root)...); err != nil {
		return err
	}
	if err := runTool(self, "--store-check", units); err != nil {
		return err
	}
	bcs, err := readRuntimeUnits(units)
	if err != nil {
		return err
	}
	if err := checkRuntimeDefines(bcs, v.linux()); err != nil {
		return err
	}
	mattrOut, err := exec.Command(self, append([]string{"--print-target-flags"}, v.isaFlags()...)...).Output()
	if err != nil {
		return fmt.Errorf("runtime build: bravac --print-target-flags: %v", err)
	}
	mattr := strings.TrimSpace(string(mattrOut))
	opt, llc := llvmTool(f.optPath, "opt"), llvmTool(f.llcPath, "llc")
	if err := runtimeStackProfile(self, bcs, stack, v, mattr, opt, llc); err != nil {
		return err
	}
	// the single module's artefacts of a runtime built before its split
	for _, old := range []string{"runtime.obj", "runtime.lto.bc", "runtime.ir.sha256", "runtime.bravac.sha256"} {
		os.Remove(filepath.Join(dir, old))
	}
	return os.WriteFile(buildStamp, []byte(buildKey+"\n"), 0o644)
}

// checkRuntimeDefines checks that some unit of the runtime defines each
// runtime entry of the keep list and each root of the stack bound: a unit
// keeps only what it defines (lower.emitUsed), so a name no unit defines
// would leave the link without it unnoticed.
func checkRuntimeDefines(bcs []string, elf bool) error {
	want := append(lower.RuntimeKeepList(elf), lower.StackRootRuntime...)
	found := map[string]bool{}
	for _, bc := range bcs {
		data, err := os.ReadFile(sealedModuleOf(bc))
		if err != nil {
			return err
		}
		for _, n := range want {
			if found[n] {
				continue
			}
			if definesIn(data, n) {
				found[n] = true
			}
		}
	}
	var missing []string
	for _, n := range want {
		if !found[n] {
			missing = append(missing, n)
		}
	}
	if len(missing) > 0 {
		return fmt.Errorf("runtime build: no unit of the runtime defines %s (the keep list and the stack bound's roots)", strings.Join(missing, ", "))
	}
	return nil
}

// definesIn reports whether the module text defines function or global n.
func definesIn(mod []byte, n string) bool {
	for _, ln := range bytes.Split(mod, []byte("\n")) {
		if bytes.HasPrefix(ln, []byte("define ")) && bytes.Contains(ln, []byte(" @"+n+"(")) {
			return true
		}
		if rest, ok := bytes.CutPrefix(ln, []byte("@"+n+" ")); ok && bytes.HasPrefix(bytes.TrimLeft(rest, " "), []byte("= ")) && !bytes.Contains(ln, []byte("= external ")) && !bytes.Contains(ln, []byte("= extern_weak ")) {
			return true
		}
	}
	return false
}

// runtimeStackProfile writes the runtime's stack profile (the frame sizes
// and call graph of every unit at the variant's level, R-14-NOALLOC-9) to
// out: each unit's profile kept beside it (<unit>.unit.stack: the entry's
// Runtime.stack would be runtime.stack on a file system that ignores case),
// redone when its
// module, the level, the target features or the tools change.
func runtimeStackProfile(self string, bcs []string, out string, v rtVariant, mattr, opt, llc string) error {
	type job struct{ bc, sidecar, stamp, key string }
	var jobs []job
	for _, bc := range bcs {
		ll := sealedModuleOf(bc)
		h := sha256.New()
		fmt.Fprintf(h, "%s\x00%s\x00%s\x00%s\x00", v.level, mattr, opt, llc)
		data, err := os.ReadFile(ll)
		if err != nil {
			return err
		}
		h.Write(data)
		base := strings.TrimSuffix(bc, filepath.Ext(bc))
		j := job{bc: bc, sidecar: base + ".unit.stack", stamp: base + ".unit.stack.sha256", key: hex.EncodeToString(h.Sum(nil))}
		if readStamp(j.stamp) != j.key || !allExist(j.sidecar) {
			jobs = append(jobs, j)
		}
	}
	workers := runtime.NumCPU() / 2
	if workers > 8 {
		workers = 8
	}
	if workers < 1 {
		workers = 1
	}
	errs := make(chan error, len(jobs))
	sem := make(chan struct{}, workers)
	var wg sync.WaitGroup
	for _, j := range jobs {
		wg.Add(1)
		go func(j job) {
			defer wg.Done()
			sem <- struct{}{}
			defer func() { <-sem }()
			optimised := strings.TrimSuffix(j.sidecar, ".stack") + ".stack.bc"
			defer os.Remove(optimised)
			if err := runTool(opt, v.level, mattr, "-o", optimised, sealedModuleOf(j.bc)); err != nil {
				errs <- err
				return
			}
			sp := append([]string{"--stack-profile", optimised, "--stack-profile-out", j.sidecar, "--opt", opt, "--llc", llc}, v.isaFlags()...)
			if err := runTool(self, sp...); err != nil {
				errs <- err
				return
			}
			errs <- os.WriteFile(j.stamp, []byte(j.key+"\n"), 0o644)
		}(j)
	}
	wg.Wait()
	close(errs)
	for err := range errs {
		if err != nil {
			return err
		}
	}
	merged := newStackProfile()
	for _, bc := range bcs {
		p, err := readStackProfile(strings.TrimSuffix(bc, filepath.Ext(bc)) + ".unit.stack")
		if err != nil {
			return err
		}
		merged.merge(p)
	}
	return writeStackProfile(out, merged)
}

// buildDebugRuntime brings the guarded debug runtime (-debug-heap) up to
// date: runtime_debug.{obj,lto.bc,ll,stack,facts} in Runtime\ (Windows) or
// Runtime\linux-x86_64\ (linux), built from the assembled sources as one
// module at -O0 with debug information.
func buildDebugRuntime(f flags, root string, linux bool) error {
	dir, tag := root, "windows"
	var target []string
	if linux {
		dir, tag = filepath.Join(root, "linux-x86_64"), "linux"
		target = []string{"--target", "x86_64-unknown-linux-gnu"}
	}
	self, err := os.Executable()
	if err != nil {
		return err
	}
	overlay := filepath.Join(filepath.Dir(root), "runtime_debug_src")
	srcs, err := runtimeSources(root)
	if err != nil {
		return err
	}
	over, err := filepath.Glob(filepath.Join(overlay, "*.brava"))
	if err != nil {
		return err
	}
	sort.Strings(over)
	bh := sha256.New()
	fmt.Fprintf(bh, "bravac:%s\x00debug-heap:%s\x00", compilerBinaryHash(), tag)
	if err := hashTree(bh, root, srcs); err != nil {
		return err
	}
	if err := hashTree(bh, overlay, over); err != nil {
		return err
	}
	key := hex.EncodeToString(bh.Sum(nil))
	out := func(ext string) string { return filepath.Join(dir, "runtime_debug"+ext) }
	stamp := out(".build.sha256")
	fresh := func() bool {
		return readStamp(stamp) == key && allExist(out(".obj"), out(".lto.bc"), out(".ll"), out(".stack"), out(".facts"))
	}
	if fresh() {
		return nil
	}
	if err := os.MkdirAll(dir, 0o755); err != nil {
		return err
	}
	unlock, err := coreCacheLock(dir, "runtime_debug")
	if err != nil {
		return err
	}
	defer unlock()
	if fresh() {
		return nil
	}
	fmt.Fprintf(os.Stderr, "bravac: building the guarded debug runtime (%s)\n", tag)
	// no stamp while the outputs are being replaced: a build that stops
	// part way leaves outputs no later build takes for fresh
	if err := os.Remove(stamp); err != nil && !os.IsNotExist(err) {
		return err
	}
	scratch := filepath.Join(filepath.Dir(root), "runtime_debug_build", tag)
	os.RemoveAll(scratch)
	defer os.RemoveAll(scratch)
	leaf := filepath.Join(scratch, "Runtime")
	if err := assembleDebugRuntime(root, overlay, leaf); err != nil {
		return err
	}
	// not proven: the debug runtime is a diagnostic build of the same
	// packages flattened into one, with the memory_debug overlay; the
	// runtime the programs ship with is proven by buildRuntimeVariant
	front := append([]string{"--runtime-unit", "--prove=false", "-g", "-O0"}, target...)
	if err := runTool(self, append(front, "--out", leaf, "--stop-after-ir", leaf)...); err != nil {
		return err
	}
	ll := filepath.Join(leaf, "Runtime.ll")
	if err := runTool(self, "--store-check", ll); err != nil {
		return err
	}
	mattrOut, err := exec.Command(self, "--print-target-flags").Output()
	if err != nil {
		return fmt.Errorf("runtime build: bravac --print-target-flags: %v", err)
	}
	mattr := strings.TrimSpace(string(mattrOut))
	opt, llc := llvmTool(f.optPath, "opt"), llvmTool(f.llcPath, "llc")
	bc := filepath.Join(leaf, "runtime.opt.bc")
	steps := [][]string{
		{opt, "-O0", mattr, "-o", bc, ll},
		{llc, "-filetype=obj", mattr, "-expand-div-rem-bits=64", "-expand-fp-convert-bits=64", "-o", out(".obj"), bc},
		{opt, "-passes=lto-pre-link<O0>,strip-dead-prototypes", mattr, "-o", out(".lto.bc"), ll},
		{self, "--stack-profile", bc, "--stack-profile-out", out(".stack"), "--opt", opt, "--llc", llc},
	}
	for _, s := range steps {
		if err := runTool(s[0], s[1:]...); err != nil {
			return err
		}
	}
	for src, dst := range map[string]string{ll: out(".ll"), filepath.Join(leaf, runtimeFactsName): out(".facts")} {
		data, err := os.ReadFile(src)
		if err != nil {
			return err
		}
		if err := os.WriteFile(dst, data, 0o644); err != nil {
			return err
		}
	}
	return os.WriteFile(stamp, []byte(key+"\n"), 0o644)
}

var (
	rtHeaderRe  = regexp.MustCompile(`^package Runtime\.\w+ is\s*$`)
	rtUseRe     = regexp.MustCompile(`^\s+use Runtime\.\w+\s*$`)
	rtEndRe     = regexp.MustCompile(`^end Runtime\.\w+\s*$`)
	rtLayerRe   = regexp.MustCompile(`^(memory|sequences)(_l\d+)?\.brava$`)
	slotLoadRe  = regexp.MustCompile(`^(\s*)(?:return\s+|[A-Za-z_][A-Za-z0-9_]*\s*:\s*Count\s*=\s*)slot_load\(data,\s*(.+)\)\s*$`)
	slotStoreRe = regexp.MustCompile(`^(\s*)slot_store\(data,\s*(.+)\)\s*$`)
)

// assembleDebugRuntime writes the guarded debug runtime's sources to leaf
// as one package Runtime: every runtime source but the entry, its package
// header and `use Runtime.…` clauses made the one package's; memory.brava
// and its layers replaced by the guarded allocator
// (runtime_debug_src/memory_debug.brava); and sequences.brava and its
// layers given a dbg_check_slot(s, data, <index>, <tag>) before every
// element-slot load or store of their `data` buffer, the slot checked
// against the buffer's recorded size (BRIEF 2026-87). Fewer than 4 checks
// means the accessors changed shape and the transform no longer applies.
func assembleDebugRuntime(root, overlay, leaf string) error {
	if err := os.MkdirAll(leaf, 0o755); err != nil {
		return err
	}
	srcs, err := runtimeSources(root)
	if err != nil {
		return err
	}
	inserted := 0
	for _, src := range srcs {
		base := filepath.Base(src)
		if filepath.Dir(src) == root {
			continue // the entry: one package needs no list of packages
		}
		m := rtLayerRe.FindStringSubmatch(base)
		if m != nil && m[1] == "memory" {
			continue
		}
		data, err := os.ReadFile(src)
		if err != nil {
			return err
		}
		text := flattenRuntimeSource(string(data))
		if m != nil && m[1] == "sequences" {
			var n int
			text, n = insertSlotChecks(text)
			inserted += n
		}
		if err := os.WriteFile(filepath.Join(leaf, base), []byte(text), 0o644); err != nil {
			return err
		}
	}
	mem, err := os.ReadFile(filepath.Join(overlay, "memory_debug.brava"))
	if err != nil {
		return err
	}
	if err := os.WriteFile(filepath.Join(leaf, "memory.brava"), []byte(flattenRuntimeSource(string(mem))), 0o644); err != nil {
		return err
	}
	if inserted < 4 {
		return fmt.Errorf("runtime build: only %d slot checks inserted in the debug runtime: the sequence accessors changed shape; update assembleDebugRuntime", inserted)
	}
	return nil
}

// flattenRuntimeSource makes a runtime package's file a file of the one
// package Runtime.
func flattenRuntimeSource(text string) string {
	lines := strings.Split(text, "\n")
	out := lines[:0]
	for _, ln := range lines {
		bare := strings.TrimRight(ln, "\r")
		cr := ln[len(bare):]
		switch {
		case rtHeaderRe.MatchString(bare):
			out = append(out, "package Runtime is"+cr)
		case rtUseRe.MatchString(bare):
		case rtEndRe.MatchString(bare):
			out = append(out, "end Runtime"+cr)
		default:
			out = append(out, ln)
		}
	}
	return strings.Join(out, "\n")
}

// insertSlotChecks is assembleDebugRuntime's transform of a sequences file.
func insertSlotChecks(text string) (string, int) {
	lines := strings.Split(text, "\n")
	var out []string
	n := 0
	for _, ln := range lines {
		bare := strings.TrimRight(ln, "\r")
		cr := ln[len(bare):]
		m := slotLoadRe.FindStringSubmatch(bare)
		if m == nil {
			m = slotStoreRe.FindStringSubmatch(bare)
		}
		if m != nil {
			a := splitTopLevel(m[2])
			if len(a) >= 2 {
				out = append(out, fmt.Sprintf("%sdbg_check_slot(s, data, %s, %s)%s", m[1], a[0], a[1], cr))
				n++
			}
		}
		out = append(out, ln)
	}
	return strings.Join(out, "\n"), n
}

// splitTopLevel splits an argument text at its top-level commas.
func splitTopLevel(text string) []string {
	var parts []string
	depth, cur := 0, strings.Builder{}
	for _, ch := range text {
		switch {
		case ch == '(':
			depth++
		case ch == ')':
			depth--
		}
		if ch == ',' && depth == 0 {
			parts = append(parts, strings.TrimSpace(cur.String()))
			cur.Reset()
			continue
		}
		cur.WriteRune(ch)
	}
	return append(parts, strings.TrimSpace(cur.String()))
}

// buildRuntimeCommand is `bravac --build-runtime NAME`: one variant by its
// directory under Runtime\ ("default" for Runtime\ itself), the guarded
// debug runtime (debug-heap, linux-x86_64/debug-heap), or "all".
func buildRuntimeCommand(f flags, name string) error {
	root := canonicalRuntimeRoot()
	if root == "" {
		return fmt.Errorf("bravac --build-runtime: no runtime source tree beside this bravac (bin\\..\\Runtime)")
	}
	if err := checkRuntimeDirName(root); err != nil {
		return err
	}
	switch name {
	case "all":
		for _, v := range rtVariants {
			if err := buildRuntimeVariant(f, root, v); err != nil {
				return err
			}
		}
		return buildDebugRuntime(f, root, false)
	case "default":
		name = ""
	case "debug-heap":
		return buildDebugRuntime(f, root, false)
	case "linux-x86_64/debug-heap":
		return buildDebugRuntime(f, root, true)
	}
	v, ok := rtVariantNamed(name)
	if !ok {
		var names []string
		for _, v := range rtVariants {
			if v.name == "" {
				names = append(names, "default")
			} else {
				names = append(names, v.name)
			}
		}
		return fmt.Errorf("bravac --build-runtime: unknown variant %q (%s, debug-heap, linux-x86_64/debug-heap, all)", name, strings.Join(names, ", "))
	}
	return buildRuntimeVariant(f, root, v)
}
