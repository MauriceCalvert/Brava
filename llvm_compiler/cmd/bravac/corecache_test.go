package main

import (
	"os"
	"path/filepath"
	"strings"
	"sync"
	"testing"
	"time"
)

func cacheCompile(root, src, out, cache string) error {
	fake := &fakeRunner{succeed: map[string]bool{"opt": true, "llc": true}, produceOutput: true}
	return compile(src, flags{
		out:        out,
		stdlibPath: root,
		coreCache:  cache,
		prove:      true,
		runner:     fake.run,
		optPath:    "opt",
		llcPath:    "llc",
	})
}

// TestCoreCacheSharedAcrossPrograms — R-00-VERIFY-9. With --core-cache, a
// library unit is compiled and proven (without --prove-stdlib) once, into
// the cache's configuration directory, not the program's --out; a second
// program with another --out reuses it: the unit is read from its
// interface and its .ll is not recreated.
func TestCoreCacheSharedAcrossPrograms(t *testing.T) {
	root, src, out := stepsSetup(t)
	cache := filepath.Join(filepath.Dir(out), "corecache")
	if err := cacheCompile(root, src, out, cache); err != nil {
		t.Fatalf("first program: %v", err)
	}
	if _, err := os.Stat(filepath.Join(out, "stdlib", "steps.bravai")); err == nil {
		t.Fatal("the library unit was written under the program's --out, not the cache")
	}
	dirs, err := filepath.Glob(filepath.Join(cache, "*", "steps.bravai"))
	if err != nil || len(dirs) != 1 {
		t.Fatalf("want one cached steps.bravai under %s, got %v (%v)", cache, dirs, err)
	}
	b, err := os.ReadFile(dirs[0])
	if err != nil {
		t.Fatal(err)
	}
	if !strings.Contains(string(b), "\nproved ") {
		t.Fatalf("the cached unit carries no proof record:\n%s", b)
	}
	ll := filepath.Join(filepath.Dir(dirs[0]), "steps.ll")
	if err := os.Remove(ll); err != nil {
		t.Fatal(err)
	}
	out2 := filepath.Join(filepath.Dir(out), "out2")
	if err := cacheCompile(root, src, out2, cache); err != nil {
		t.Fatalf("second program: %v", err)
	}
	if _, err := os.Stat(ll); !os.IsNotExist(err) {
		t.Fatalf("the second program recompiled the cached unit (steps.ll recreated; stat err = %v)", err)
	}
}

// TestCoreCacheLockSerialises — the per-unit lock admits one holder at a
// time, and a lock older than coreCacheStale is taken over.
func TestCoreCacheLockSerialises(t *testing.T) {
	dir := t.TempDir()
	var mu sync.Mutex
	inside, maxInside := 0, 0
	var wg sync.WaitGroup
	for i := 0; i < 4; i++ {
		wg.Add(1)
		go func() {
			defer wg.Done()
			unlock, err := coreCacheLock(dir, "unit")
			if err != nil {
				t.Error(err)
				return
			}
			mu.Lock()
			inside++
			if inside > maxInside {
				maxInside = inside
			}
			mu.Unlock()
			time.Sleep(50 * time.Millisecond)
			mu.Lock()
			inside--
			mu.Unlock()
			unlock()
		}()
	}
	wg.Wait()
	if maxInside != 1 {
		t.Fatalf("%d holders at once", maxInside)
	}
	stale := filepath.Join(dir, "dead.lock")
	if err := os.WriteFile(stale, []byte("1\n"), 0o644); err != nil {
		t.Fatal(err)
	}
	old := time.Now().Add(-2 * coreCacheStale)
	if err := os.Chtimes(stale, old, old); err != nil {
		t.Fatal(err)
	}
	unlock, err := coreCacheLock(dir, "dead")
	if err != nil {
		t.Fatal(err)
	}
	unlock()
}
