// cache.go — opt-in incremental skip cache for brava-verify.
//
// With --incremental, a fixture whose inputs are byte-identical to the
// previous run is not re-executed; its prior outcome is reused. Inputs
// are the fixture's own files PLUS a global toolchain epoch (bravac,
// runtime.obj, every standard_source/**/*.brava, the LLVM tools, and the
// brava-verify binary itself). Any change to the compiler, runtime,
// stdlib, toolchain, or this binary changes the epoch and so misses
// every entry — a full re-run. The cache is only sound for the
// deterministic serial (--workers 1) run.
package main

import (
	"crypto/sha256"
	"encoding/hex"
	"encoding/json"
	"hash"
	"os"
	"path/filepath"
	"sort"
	"strconv"
	"strings"
	"sync"

	"brava/verification/internal/headerparse"
)

const cacheFileName = ".verify_cache.json"

const cacheSkipMessage = "cached (inputs unchanged)"

// cacheEntry is one fixture's stored outcome plus the input key that produced it.
type cacheEntry struct {
	Key               string   `json:"key"`
	TestID            string   `json:"test_id"`
	RuleIDs           []string `json:"rule_ids"`
	Outcome           string   `json:"outcome"`
	Pass              bool     `json:"pass"`
	Layer             string   `json:"layer"`
	Mode              string   `json:"mode"`
	ExpectedDiagCodes []string `json:"expected_diag_codes"`
}

// verifyCache is the persisted fixture-outcome cache, guarded for concurrent workers.
type verifyCache struct {
	mu      sync.Mutex
	path    string
	epoch   string
	entries map[string]cacheEntry
}

// fixtureKey hashes the epoch and every input file of one fixture into its cache key.
func (c *verifyCache) fixtureKey(
	inputs []string,
) string {
	h := sha256.New()
	h.Write([]byte(c.epoch))
	sort.Strings(inputs)
	for _, p := range inputs {
		hashInto(h, p)
	}
	return hex.EncodeToString(h.Sum(nil))[:32]
}

// get returns the cached entry for a fixture path when its key matches, else false.
func (c *verifyCache) get(
	relPath string,
	key string,
) (cacheEntry, bool) {
	c.mu.Lock()
	defer c.mu.Unlock()
	e, ok := c.entries[relPath]
	if ok && e.Key == key {
		return e, true
	}
	return cacheEntry{}, false
}

// put records a fixture's outcome under its repo-relative path and input key.
func (c *verifyCache) put(
	relPath string,
	key string,
	r testResult,
) {
	c.mu.Lock()
	defer c.mu.Unlock()
	c.entries[relPath] = cacheEntry{
		Key:               key,
		TestID:            r.TestID,
		RuleIDs:           r.RuleIDs,
		Outcome:           r.Outcome,
		Pass:              r.Pass,
		Layer:             r.Layer,
		Mode:              r.Mode,
		ExpectedDiagCodes: r.ExpectedDiagCodes,
	}
}

// save writes the cache file, stamped with the current epoch.
func (c *verifyCache) save() error {
	c.mu.Lock()
	defer c.mu.Unlock()
	stored := storedCache{Epoch: c.epoch, Entries: c.entries}
	data, err := json.MarshalIndent(stored, "", "  ")
	if err != nil {
		return err
	}
	return os.WriteFile(c.path, data, 0o644)
}

// storedCache is the on-disk JSON shape: an epoch stamp plus the entry map.
type storedCache struct {
	Epoch   string                `json:"epoch"`
	Entries map[string]cacheEntry `json:"entries"`
}

// cacheMutex is a tiny embeddable lock alias so verifyCache stays a single declared field set.
type cacheMutex = sync.Mutex

// cachedResult rebuilds a skipped fixture's result from its cache entry.
func cachedResult(
	path string,
	e cacheEntry,
) testResult {
	return testResult{
		TestID:            e.TestID,
		RuleIDs:           e.RuleIDs,
		Outcome:           e.Outcome,
		Pass:              e.Pass,
		Layer:             e.Layer,
		Mode:              e.Mode,
		Path:              path,
		Message:           cacheSkipMessage,
		ExpectedDiagCodes: e.ExpectedDiagCodes,
	}
}

// epochHash folds every toolchain input common to all fixtures into one digest.
func epochHash(
	repo string,
	bravac string,
) string {
	h := sha256.New()
	hashInto(h, bravac)
	// the runtime: its build's stamp (the bravac, the variant, every source)
	// and its unit list (docs/implement/runtime_units_plan.md); the object
	// of a runtime built as one module
	rt := filepath.Join(repo, "llvm_compiler", "Runtime")
	hashInto(h, filepath.Join(rt, "runtime.build.sha256"))
	hashInto(h, filepath.Join(rt, "runtime.units"))
	hashInto(h, filepath.Join(rt, "runtime.obj"))
	if self, err := os.Executable(); err == nil {
		hashInto(h, self)
	}
	for _, name := range []string{"opt", "llc", "lld-link"} {
		hashMeta(h, llvmTool(name))
	}
	var srcs []string
	filepath.WalkDir(filepath.Join(repo, "standard_source"), func(p string, d os.DirEntry, err error) error {
		if err == nil && !d.IsDir() && strings.HasSuffix(p, ".brava") {
			srcs = append(srcs, p)
		}
		return nil
	})
	sort.Strings(srcs)
	for _, p := range srcs {
		hashInto(h, p)
	}
	return hex.EncodeToString(h.Sum(nil))[:32]
}

// fixtureInputs returns every file whose contents define a fixture's outcome.
func fixtureInputs(
	path string,
) []string {
	inputs := []string{path}
	h, err := headerparse.ParseFile(path)
	if err != nil {
		return inputs
	}
	if v, _ := h.First("package-dir"); v == "true" {
		dir := filepath.Dir(path)
		entries, _ := os.ReadDir(dir)
		for _, e := range entries {
			if !e.IsDir() && strings.HasSuffix(e.Name(), ".brava") {
				inputs = append(inputs, filepath.Join(dir, e.Name()))
			}
		}
	}
	if v, _ := h.First("layer"); v == "programs" {
		// A whole program: its packages, expected output and input all
		// live under its directory.
		filepath.WalkDir(filepath.Dir(path), func(p string, d os.DirEntry, err error) error {
			if err == nil && !d.IsDir() && p != path {
				inputs = append(inputs, p)
			}
			return nil
		})
	} else {
		for _, key := range []string{"expect-stdout-file", "stdin-file"} {
			if v, ok := h.First(key); ok {
				inputs = append(inputs, filepath.Join(filepath.Dir(path), strings.TrimSpace(v)))
			}
		}
	}
	for _, stdlib := range filepath.SplitList(resolveStdlibPath(h, path)) {
		filepath.WalkDir(stdlib, func(p string, d os.DirEntry, err error) error {
			if err == nil && !d.IsDir() {
				inputs = append(inputs, p)
			}
			return nil
		})
	}
	return inputs
}

// hashInto folds a file's path and full contents into h, ignoring a missing file.
func hashInto(
	h hash.Hash,
	path string,
) {
	data, err := os.ReadFile(path)
	if err != nil {
		return
	}
	h.Write([]byte(path))
	h.Write(data)
}

// hashMeta folds a file's path, size and modtime into h (cheap proxy for the LLVM tools).
func hashMeta(
	h hash.Hash,
	path string,
) {
	info, err := os.Stat(path)
	if err != nil {
		return
	}
	h.Write([]byte(path))
	h.Write([]byte(info.ModTime().UTC().String()))
	h.Write([]byte(strconv.FormatInt(info.Size(), 10)))
}

// loadCache reads the cache file for the given epoch, dropping a stale-epoch map wholesale.
func loadCache(
	repo string,
	epoch string,
) *verifyCache {
	c := &verifyCache{
		path:    filepath.Join(repo, "verification", cacheFileName),
		epoch:   epoch,
		entries: map[string]cacheEntry{},
	}
	data, err := os.ReadFile(c.path)
	if err != nil {
		return c
	}
	var stored storedCache
	if json.Unmarshal(data, &stored) == nil && stored.Epoch == epoch && stored.Entries != nil {
		c.entries = stored.Entries
	}
	return c
}
