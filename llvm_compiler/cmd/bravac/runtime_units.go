package main

import (
	"fmt"
	"io/fs"
	"os"
	"path/filepath"
	"regexp"
	"sort"
	"strings"

	"bravac/lower/facts"
)

// The runtime as separately built units (docs/implement/runtime_units_plan.md):
// in a --runtime-unit build the entry is the runtime's directory, and every
// package under it is a unit of the runtime. Each runtime unit is checked,
// lowered and cached like a library unit, with the runtime's carve-outs and
// symbol prefix, and lowers against the facts of the runtime units below it.

// runtimeDirOf is the runtime's directory in a --runtime-unit build whose
// entry is srcPath, or "".
func runtimeDirOf(f flags, srcPath string) string {
	if !f.runtimeUnit || srcPath == "" {
		return ""
	}
	abs, err := filepath.Abs(srcPath)
	if err != nil {
		return ""
	}
	if st, err := os.Stat(abs); err != nil || !st.IsDir() {
		abs = filepath.Dir(abs)
	}
	// one package of the runtime built alone (Runtime/Rt<Leaf>): the
	// runtime is the tree it belongs to, so the packages it uses are
	// runtime units too
	if strings.HasPrefix(filepath.Base(abs), "Rt") {
		if st, err := os.Stat(filepath.Join(filepath.Dir(abs), "runtime.brava")); err == nil && !st.IsDir() {
			return filepath.Dir(abs)
		}
	}
	return abs
}

// runtimeUnitAt reports whether the package at path (its directory, or a
// source file of it) is a unit of the runtime being built.
func (ctx *compileContext) runtimeUnitAt(path string) bool {
	return ctx != nil && ctx.runtimeDir != "" && underRoot(path, ctx.runtimeDir)
}

// mergeRuntimeFacts adds a runtime unit's record to the merged one.
func (ctx *compileContext) mergeRuntimeFacts(rec *facts.RuntimeRecord) {
	if rec == nil {
		return
	}
	if ctx.rtUnits == nil {
		ctx.rtUnits = &facts.RuntimeRecord{Mode: rec.Mode, Set: rec.Set, Syms: map[string]facts.RuntimeSym{}}
	}
	for k, v := range rec.Syms {
		ctx.rtUnits.Syms[k] = v
	}
}

// unitFactsPath is the facts record of the runtime unit stem in dir.
func unitFactsPath(dir, stem string) string {
	return filepath.Join(dir, stem+".facts")
}

func writeUnitFacts(dir, stem string, rec *facts.RuntimeRecord) error {
	return os.WriteFile(unitFactsPath(dir, stem), []byte(rec.Format()), 0o644)
}

// reuseUnitFacts merges the kept record of a runtime unit whose object is
// reused; false (the unit is lowered again) when it has none.
func (ctx *compileContext) reuseUnitFacts(dir, stem string) bool {
	data, err := os.ReadFile(unitFactsPath(dir, stem))
	if err != nil {
		return false
	}
	rec, err := facts.ParseRuntimeRecord(strings.ReplaceAll(string(data), "\r\n", "\n"))
	if err != nil {
		return false
	}
	ctx.mergeRuntimeFacts(rec)
	return true
}

var codeAddressRe = regexp.MustCompile(`"brava\.code_address"\s+"([A-Za-z0-9_]+)"`)

// platformEntries is the set of runtime functions the platform calls: every
// name a `brava.code_address` binding in the runtime's sources names
// (lower.Options.PlatformEntries). The unit that defines one marks it a
// platform entry even when the binding sits in another unit.
func (ctx *compileContext) platformEntries() map[string]bool {
	if ctx.rtEntries != nil {
		return ctx.rtEntries
	}
	ctx.rtEntries = map[string]bool{}
	dir := ctx.runtimeDir
	if dir == "" {
		return ctx.rtEntries
	}
	_ = filepath.WalkDir(dir, func(p string, d fs.DirEntry, err error) error {
		if err != nil || d.IsDir() || !strings.HasSuffix(p, ".brava") {
			return nil
		}
		data, err := os.ReadFile(p)
		if err != nil {
			return nil
		}
		for _, m := range codeAddressRe.FindAllSubmatch(data, -1) {
			ctx.rtEntries[string(m[1])] = true
		}
		return nil
	})
	return ctx.rtEntries
}

// runtimeUnitsName is the list, beside a runtime built as units, of the
// units' bitcode: the link's runtime inputs.
const runtimeUnitsName = "runtime.units"

// writeRuntimeUnits writes runtime.units beside the runtime's entry: the
// pre-link bitcode of every runtime unit the build compiled, entry first,
// the others by path, each relative to the list's directory.
func writeRuntimeUnits(entry *compiledFile, ctx *compileContext) error {
	dir := filepath.Dir(entry.bcPath)
	var units []string
	for _, cf := range ctx.compiledFiles {
		if cf != entry && cf.bcPath != "" && ctx.runtimeUnitAt(cf.srcPath) {
			units = append(units, cf.bcPath)
		}
	}
	sort.Strings(units)
	var b strings.Builder
	b.WriteString("# the runtime's units (docs/implement/runtime_units_plan.md): the link's runtime inputs\n")
	for _, p := range append([]string{entry.bcPath}, units...) {
		rel, err := filepath.Rel(dir, p)
		if err != nil {
			return err
		}
		b.WriteString(filepath.ToSlash(rel) + "\n")
	}
	return os.WriteFile(filepath.Join(dir, runtimeUnitsName), []byte(b.String()), 0o644)
}

// readRuntimeUnits is the bitcode runtime.units lists, as paths.
func readRuntimeUnits(path string) ([]string, error) {
	data, err := os.ReadFile(path)
	if err != nil {
		return nil, err
	}
	var out []string
	for _, ln := range strings.Split(strings.ReplaceAll(string(data), "\r\n", "\n"), "\n") {
		ln = strings.TrimSpace(ln)
		if ln == "" || strings.HasPrefix(ln, "#") {
			continue
		}
		out = append(out, filepath.Join(filepath.Dir(path), filepath.FromSlash(ln)))
	}
	if len(out) == 0 {
		return nil, fmt.Errorf("%s lists no unit", path)
	}
	return out, nil
}

// runtimeModules is the runtime bitcode a link takes for the runtime whose
// object is rtObj: its units (runtime.units beside it), or the single
// module's LTO bitcode (runtimeBitcode) of a runtime built as one module
// (the guarded debug runtime, a stand-in); none without a runtime.
func runtimeModules(rtObj string) ([]string, error) {
	if rtObj == "" {
		return nil, nil
	}
	if strings.EqualFold(filepath.Base(rtObj), "runtime.obj") {
		units := filepath.Join(filepath.Dir(rtObj), runtimeUnitsName)
		if _, err := os.Stat(units); err == nil {
			return readRuntimeUnits(units)
		}
	}
	return []string{runtimeBitcode(rtObj)}, nil
}
