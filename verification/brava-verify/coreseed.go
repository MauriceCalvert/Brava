package main

import (
	"bytes"
	"crypto/sha256"
	"encoding/hex"
	"fmt"
	"io"
	"os"
	"os/exec"
	"path/filepath"
	"sort"
	"strings"
	"sync"
	"sync/atomic"
)

// The Core seed.
//
// A fixture build that compiled, lowered and optimised the Core units it
// loads into its own scratch directory would spend about half of a six-second
// build on them for a small program. bravac already knows how to reuse a unit it finds in the
// output directory (tryCacheHitSkip: the same sources, dependency
// interfaces, compiler binary and build configuration, checked against the
// unit's recorded hashes), so the verifier starts each build with the Core
// units earlier builds left behind: it copies them from the seed directory
// into the build's own `stdlib/` directory first, and puts the units the
// build compiled itself into the seed afterwards. bravac's own freshness
// check, not the seed, decides whether a copied unit is used: a unit that
// does not match is compiled again in the build's directory, and the seed
// keeps no unit that bravac did not leave after a successful build.
//
// The seed is a directory per build base under runs/_core-seed: the compiler
// binary and the Core sources, and, per fixture, the flags that reach the
// units (the proof header, the guarded heap, the extra flags, the manifest).
// It survives from one run to the next, and a changed compiler or Core
// source starts a new directory; setupCoreSeed keeps the newest few.
//
// bravac's `--core-cache` is not used: it proves every Core unit it files,
// and Core has units whose proof does not finish clean yet (Time, Clock).
//
// A fixture uses the seed only when every unit it loads from a library is
// Core. A used package is filed under its package name alone, so two
// fixtures that each carry a package of the same name would overwrite one
// another's unit. coreSeedEligible refuses such a fixture.

var (
	// coreSeedRoot is the directory of all seeds; empty when the seed is off.
	coreSeedRoot string
	// coreSeedBase names the build base: the compiler and the Core sources.
	coreSeedBase string
	// coreSeedMu guards the seed directories: a build copies a seed under the
	// read lock, a publication replaces units under the write lock. Two
	// verifier processes on one checkout do not share the lock; the sidecar
	// of a unit is written last, so a copy that races a publication sees a
	// unit without one and bravac compiles it again.
	coreSeedMu sync.RWMutex
)

// coreSeedKeep is how many seed directories are kept.
const coreSeedKeep = 8

// setupCoreSeed turns the seed on for the checkout at repo and the compiler
// at bravac.
func setupCoreSeed(repo, bravac string) error {
	data, err := os.ReadFile(bravac)
	if err != nil {
		return err
	}
	h := sha256.New()
	h.Write(data)
	if err := hashTree(h, filepath.Join(repo, "standard_source")); err != nil {
		return err
	}
	coreSeedBase = hex.EncodeToString(h.Sum(nil))[:12]
	root := filepath.Join(repo, "runs", "_core-seed")
	if err := os.MkdirAll(root, 0o755); err != nil {
		return err
	}
	pruneSeeds(root, coreSeedKeep)
	coreSeedRoot = root
	return nil
}

// hashTree feeds the paths, sizes and modification times of the files under
// dir into h: the Core sources are named by what a build would read of them.
func hashTree(h io.Writer, dir string) error {
	return filepath.WalkDir(dir, func(p string, d os.DirEntry, err error) error {
		if err != nil {
			return err
		}
		if d.IsDir() {
			return nil
		}
		info, err := d.Info()
		if err != nil {
			return err
		}
		rel, _ := filepath.Rel(dir, p)
		fmt.Fprintf(h, "%s\x00%d\x00%d\n", filepath.ToSlash(rel), info.Size(), info.ModTime().UnixNano())
		return nil
	})
}

// pruneSeeds removes the seed directories of root beyond the newest keep, by
// modification time (a unit published into one touches it).
func pruneSeeds(root string, keep int) {
	entries, err := os.ReadDir(root)
	if err != nil {
		return
	}
	type entry struct {
		path string
		mod  int64
	}
	var dirs []entry
	for _, e := range entries {
		if !e.IsDir() {
			continue
		}
		info, err := e.Info()
		if err != nil {
			continue
		}
		dirs = append(dirs, entry{filepath.Join(root, e.Name()), info.ModTime().UnixNano()})
	}
	if len(dirs) <= keep {
		return
	}
	sort.Slice(dirs, func(i, j int) bool { return dirs[i].mod > dirs[j].mod })
	for _, old := range dirs[keep:] {
		os.RemoveAll(old.path)
	}
}

// coreSeedEligible reports whether a fixture's build may use the seed: the
// seed is on, and every library the build can load is the standard one. That
// excludes a fixture with a `#@stdlib-path`, a directory form program
// (`#@package-dir`), a manifest that names library roots, and a source
// directory holding a subdirectory a `use` could name (an uppercase-initial
// name: a package of the program's own root).
func coreSeedEligible(srcPath, stdlibPath string) bool {
	if coreSeedRoot == "" || stdlibPath != "" || isPackageDirTest(srcPath) {
		return false
	}
	dir := srcPath
	if info, err := os.Stat(srcPath); err != nil || !info.IsDir() {
		dir = filepath.Dir(srcPath)
	}
	entries, err := os.ReadDir(dir)
	if err != nil {
		return false
	}
	for _, e := range entries {
		if e.IsDir() {
			if c := e.Name()[0]; c >= 'A' && c <= 'Z' {
				return false
			}
		}
	}
	if data, err := os.ReadFile(filepath.Join(dir, "manifest.brava")); err == nil && strings.Contains(string(data), "roots") {
		return false
	}
	return true
}

// coreSeed is the seed directory one fixture's build uses.
type coreSeed struct{ dir string }

// newCoreSeed is the seed a fixture's build uses, or nil when the fixture may
// not use one. The directory is named by the build base and by what else
// reaches the Core units: the proof header, the guarded heap, the extra
// flags of the build, and the fixture's manifest (its target and
// instruction set).
func newCoreSeed(srcPath, stdlibPath, proveHdr string, debugHeap bool, extra []string) *coreSeed {
	if !coreSeedEligible(srcPath, stdlibPath) {
		return nil
	}
	h := sha256.New()
	fmt.Fprintf(h, "%s\x00prove:%s\x00heap:%t\x00extra:%s", coreSeedBase, strings.ToLower(proveHdr), debugHeap, strings.Join(extra, " "))
	dir := srcPath
	if info, err := os.Stat(srcPath); err != nil || !info.IsDir() {
		dir = filepath.Dir(srcPath)
	}
	if data, err := os.ReadFile(filepath.Join(dir, "manifest.brava")); err == nil {
		h.Write([]byte("\x00manifest:"))
		h.Write(data)
	}
	return &coreSeed{dir: filepath.Join(coreSeedRoot, coreSeedBase+"-"+hex.EncodeToString(h.Sum(nil))[:12])}
}

// seedInto copies the seed's units into out/stdlib, where bravac looks for
// the units of a build.
func (s *coreSeed) seedInto(out string) {
	if s == nil {
		return
	}
	coreSeedMu.RLock()
	defer coreSeedMu.RUnlock()
	entries, err := os.ReadDir(s.dir)
	if err != nil {
		return // nothing seeded yet
	}
	dst := filepath.Join(out, "stdlib")
	if err := os.MkdirAll(dst, 0o755); err != nil {
		return
	}
	n := 0
	for _, e := range entries {
		if e.IsDir() || strings.HasSuffix(e.Name(), ".new") {
			continue // a file a publication was still writing
		}
		if copyFile(filepath.Join(s.dir, e.Name()), filepath.Join(dst, e.Name())) == nil && strings.HasSuffix(e.Name(), sidecarExt) {
			n++
		}
	}
	coreSeeds.copied.Add(int64(n))
	coreSeeds.builds.Add(1)
}

// sidecarExt ends the file bravac writes last for a unit: its recorded hashes.
const sidecarExt = ".bravai.deps"

// publish puts the units a successful build compiled into the seed: each unit
// of out/stdlib whose sidecar differs from the seed's, its files copied under
// a temporary name and renamed, the sidecar last.
func (s *coreSeed) publish(out string) {
	if s == nil {
		return
	}
	src := filepath.Join(out, "stdlib")
	entries, err := os.ReadDir(src)
	if err != nil {
		return
	}
	units := map[string][]string{}
	for _, e := range entries {
		if e.IsDir() {
			continue
		}
		if i := strings.IndexByte(e.Name(), '.'); i > 0 {
			units[e.Name()[:i]] = append(units[e.Name()[:i]], e.Name())
		}
	}
	coreSeedMu.Lock()
	defer coreSeedMu.Unlock()
	if err := os.MkdirAll(s.dir, 0o755); err != nil {
		return
	}
	for stem, names := range units {
		have, err := os.ReadFile(filepath.Join(src, stem+sidecarExt))
		if err != nil {
			continue // a unit without its record is no unit
		}
		if old, err := os.ReadFile(filepath.Join(s.dir, stem+sidecarExt)); err == nil && bytes.Equal(old, have) {
			continue
		}
		sort.Slice(names, func(i, j int) bool {
			return strings.HasSuffix(names[j], sidecarExt) && !strings.HasSuffix(names[i], sidecarExt)
		})
		ok := true
		for _, name := range names {
			tmp := filepath.Join(s.dir, name+".new")
			if copyFile(filepath.Join(src, name), tmp) != nil || os.Rename(tmp, filepath.Join(s.dir, name)) != nil {
				os.Remove(tmp)
				ok = false
				break
			}
		}
		if ok {
			coreSeeds.published.Add(1)
		}
	}
}

// copyFile copies the file src to dst.
func copyFile(src, dst string) error {
	in, err := os.Open(src)
	if err != nil {
		return err
	}
	defer in.Close()
	out, err := os.Create(dst)
	if err != nil {
		return err
	}
	if _, err := io.Copy(out, in); err != nil {
		out.Close()
		return err
	}
	return out.Close()
}

// compileCleanSeeded compiles a fixture that is expected to compile, to
// objects in a scratch directory seeded with the Core units, and reports
// whether bravac exited 0 and said nothing: the verdict of a compile-only
// fixture that expects to pass. The separate compile the harness has always
// made (bravac on the source, its IR to stdout) reads and lowers every Core
// unit the program loads; this one reuses them. A false return decides
// nothing: the caller then makes the separate compile, whose verdict stands,
// so a program the seeded compile fails on, or comments on, is judged
// exactly as before.
func compileCleanSeeded(bravac, src, profile, stdlibPath, cteStepLimit, proveHdr string) bool {
	seed := newCoreSeed(src, stdlibPath, proveHdr, false, nil)
	if seed == nil {
		return false
	}
	dir, err := os.MkdirTemp("", "verify-cc-*")
	if err != nil {
		return false
	}
	defer os.RemoveAll(dir)
	seed.seedInto(dir)
	args := compileArgs(src, profile, stdlibPath, cteStepLimit, proveHdr)
	target := args[len(args)-1]
	args = append(args[:len(args)-1:len(args)-1],
		"--out", dir,
		"--opt", llvmTool("opt"),
		"--llc", llvmTool("llc"),
		"--tool-timeout", toolTimeout.String())
	if !hasSiblingManifest(src) {
		args = append(args, "--callback-values", fmt.Sprint(fixtureCallbackValues))
	}
	runtimeObj, cmdEnv := runtimeObjectFor(bravac)
	args = append(args, "--runtime", runtimeObj, target)
	cmd := exec.Command(bravac, args...)
	if len(cmdEnv) > 0 {
		cmd.Env = append(os.Environ(), cmdEnv...)
	}
	var stderr strings.Builder
	cmd.Stderr = &stderr
	timedOut, err := runGuarded(cmd, buildTimeout, 0)
	seededCompiles.tried.Add(1)
	clean := !timedOut && err == nil && stderr.Len() == 0
	if clean {
		seededCompiles.clean.Add(1)
		seed.publish(dir)
	}
	return clean
}

// counters of how the front-end shortcuts fared in this run, reported at the
// end of it.
var (
	separateCompiles struct{ clean, judged atomic.Int64 }
	seededCompiles   struct{ tried, clean atomic.Int64 }
	coreSeeds        struct{ builds, copied, published atomic.Int64 }
)

// frontEndSummary is the line reporting the shortcuts; empty when none ran.
func frontEndSummary() string {
	var parts []string
	if c, j := separateCompiles.clean.Load(), separateCompiles.judged.Load(); c+j > 0 {
		parts = append(parts, fmt.Sprintf("%d run fixtures built first without a separate compile, %d judged by one", c, j))
	}
	if t, c := seededCompiles.tried.Load(), seededCompiles.clean.Load(); t > 0 {
		parts = append(parts, fmt.Sprintf("%d compile-only fixtures compiled from the Core seed, %d clean, %d re-compiled separately", t, c, t-c))
	}
	if b := coreSeeds.builds.Load(); b > 0 {
		parts = append(parts, fmt.Sprintf("%d builds seeded (%d unit copies), %d units published", b, coreSeeds.copied.Load(), coreSeeds.published.Load()))
	}
	if len(parts) == 0 {
		return ""
	}
	return "verify: front end: " + strings.Join(parts, "; ")
}
