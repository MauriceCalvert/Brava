package main

import (
	"crypto/sha256"
	"encoding/hex"
	"fmt"
	"io/fs"
	"os"
	"path/filepath"
	"strconv"
	"strings"
	"sync"
	"time"
)

// The shared Core cache (--core-cache DIR, R-00-VERIFY-9): each Core unit
// is compiled, and proven, once per build configuration, into
// DIR/<configuration key>/, and every program built with that
// configuration reuses its object, interface and proof record through the
// ordinary freshness checks (tryCacheHitSkip, reuseCachedObject,
// needsRecompile), which compare the unit's sources and its dependencies'
// interfaces. Without the flag a Core unit's artefacts live under the
// program's own --out directory, as before.

// stdlibOutDir is the directory of the Core units' artefacts.
func stdlibOutDir(ctx *compileContext) string {
	if ctx.flags.coreCache != "" {
		return filepath.Join(ctx.flags.coreCache, coreCacheKey(ctx))
	}
	return filepath.Join(ctx.flags.out, "stdlib")
}

// coreCacheKey names one build configuration: the compiler binary, the
// content of the Core root it reads, the target, and every flag an object
// depends on (writeObjectConfig). Two configurations never share a
// directory, so one never overwrites the other's units.
//
// The Core root is keyed by what it holds, not where it is: the same
// sources in another checkout are the same units (each unit's own freshness
// check compares its sources' digests, needsRecompile). Only a build with
// debug information also keys the root's absolute path, because the objects
// then carry the source paths.
func coreCacheKey(ctx *compileContext) string {
	h := sha256.New()
	fmt.Fprintf(h, "bravac:%s\x00stdlib:%s", compilerBinaryHash(), stdlibContentDigest(ctx.flags.stdlibPath))
	if ctx.flags.debugInfo {
		if abs, err := filepath.Abs(ctx.flags.stdlibPath); err == nil {
			fmt.Fprintf(h, "\x00path:%s", abs)
		} else {
			fmt.Fprintf(h, "\x00path:%s", ctx.flags.stdlibPath)
		}
	}
	if ctx.Manifest != nil {
		fmt.Fprintf(h, "\x00triple:%s", ctx.Manifest.TargetTriple)
	}
	writeObjectConfig(h, ctx)
	return hex.EncodeToString(h.Sum(nil))[:16]
}

var (
	stdlibDigestMu    sync.Mutex
	stdlibDigestCache = map[string]string{}
)

// stdlibContentDigest is the digest of the Core root's sources: every
// .brava file under root, named by its path relative to root, in path order.
// It is computed once per root and process. A root that cannot be read has
// its own digest, the error's text, so it never shares a directory with a
// root that can.
func stdlibContentDigest(root string) string {
	abs, err := filepath.Abs(root)
	if err != nil {
		abs = root
	}
	stdlibDigestMu.Lock()
	defer stdlibDigestMu.Unlock()
	if d, ok := stdlibDigestCache[abs]; ok {
		return d
	}
	h := sha256.New()
	err = filepath.WalkDir(abs, func(path string, e fs.DirEntry, err error) error {
		if err != nil {
			return err
		}
		if e.IsDir() || filepath.Ext(path) != ".brava" {
			return nil
		}
		data, err := os.ReadFile(path)
		if err != nil {
			return err
		}
		rel, err := filepath.Rel(abs, path)
		if err != nil {
			return err
		}
		fmt.Fprintf(h, "%s\x00%d\x00", filepath.ToSlash(rel), len(data))
		h.Write(data)
		return nil
	})
	digest := hex.EncodeToString(h.Sum(nil))
	if err != nil {
		digest = "unreadable:" + err.Error()
	}
	stdlibDigestCache[abs] = digest
	return digest
}

// coreCacheStale is the age past which a lock is taken to belong to a
// compile that died holding it, whatever process id it names. It is the
// fallback: a lock whose holder is known to be gone is taken over at once
// (coreCacheLockDead).
const coreCacheStale = 30 * time.Minute

// coreCacheLockDead reports whether the lock file at path names a process
// that is no longer running, and removes it when it does, so the waiting
// compile takes over at once instead of after coreCacheStale. A compile
// that is killed (or runs out of memory) holds its locks to the end; without
// this every other build of those units waits out the age rule.
//
// Only a lock that names a process id, and a process known to be gone, is
// taken: a lock that is still being written (created, its id not yet in it)
// or that cannot be read is left to the age rule, and so is a holder that
// cannot be asked about. The lock is read again before it is removed, so a
// lock another waiter has just replaced is not removed; the window that is
// left is the one the age rule has.
func coreCacheLockDead(path string) bool {
	first, err := os.ReadFile(path)
	if err != nil {
		return false
	}
	pid, err := strconv.Atoi(strings.TrimSpace(string(first)))
	if err != nil || pid <= 0 || pid == os.Getpid() || processAlive(pid) {
		return false
	}
	if again, err := os.ReadFile(path); err != nil || string(again) != string(first) {
		return false
	}
	return os.Remove(path) == nil
}

// coreCacheLock takes the lock of the Core unit stem in dir, waiting while
// another compile holds it, and returns its release. One compile at a time
// builds a unit; a waiting one then finds the unit current and reuses it.
// Locks are taken along a unit's dependency chain only (compileParsed
// recurses into a unit's dependencies while holding its lock), and the
// dependency graph is acyclic, so two compiles never wait on each other.
func coreCacheLock(dir, stem string) (func(), error) {
	if err := os.MkdirAll(dir, 0o755); err != nil {
		return nil, err
	}
	path := filepath.Join(dir, stem+".lock")
	for {
		f, err := os.OpenFile(path, os.O_CREATE|os.O_EXCL|os.O_WRONLY, 0o644)
		if err == nil {
			fmt.Fprintln(f, strconv.Itoa(os.Getpid()))
			f.Close()
			return func() { os.Remove(path) }, nil
		}
		if !os.IsExist(err) {
			return nil, err
		}
		if st, serr := os.Stat(path); serr == nil && time.Since(st.ModTime()) > coreCacheStale {
			os.Remove(path) // a compile that died holding it
			continue
		}
		if coreCacheLockDead(path) {
			continue // its holder is gone
		}
		time.Sleep(200 * time.Millisecond)
	}
}
