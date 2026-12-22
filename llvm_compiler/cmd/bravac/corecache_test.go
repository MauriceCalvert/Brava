package main

import (
	"os"
	"os/exec"
	"path/filepath"
	"strconv"
	"strings"
	"sync"
	"testing"
	"time"
)

// deadPid is the id of a process that has already exited: this test binary
// run on no test.
func deadPid(t *testing.T) int {
	t.Helper()
	cmd := exec.Command(os.Args[0], "-test.run=^$")
	cmd.Env = append(os.Environ(), "BRAVAC_TOOLRUN_HELPER=")
	if err := cmd.Run(); err != nil {
		t.Fatalf("the helper process: %v", err)
	}
	if processAlive(cmd.Process.Pid) {
		t.Skipf("process %d is running again (its id was reused)", cmd.Process.Pid) // law: BL-4 the host reused the process id
	}
	return cmd.Process.Pid
}

// lockResult is what a coreCacheLock call running in its own goroutine
// returned.
type lockResult struct {
	unlock func()
	err    error
}

// startLock calls coreCacheLock in a goroutine; the result arrives on the
// channel once the lock is taken.
func startLock(dir, stem string) <-chan lockResult {
	ch := make(chan lockResult, 1)
	go func() {
		u, err := coreCacheLock(dir, stem)
		ch <- lockResult{u, err}
	}()
	return ch
}

// expectLock fails the test unless the lock is taken within d.
func expectLock(t *testing.T, ch <-chan lockResult, d time.Duration, what string) func() {
	t.Helper()
	select {
	case r := <-ch:
		if r.err != nil {
			t.Fatalf("%s: %v", what, r.err)
		}
		return r.unlock
	case <-time.After(d):
		t.Fatalf("%s: the lock was not taken within %v", what, d)
		return nil
	}
}

// expectWaiting fails the test if the lock is taken within d; a lock that
// is taken then is released again so the goroutine ends.
func expectWaiting(t *testing.T, ch <-chan lockResult, d time.Duration, what string) {
	t.Helper()
	select {
	case r := <-ch:
		if r.unlock != nil {
			r.unlock()
		}
		t.Fatalf("%s: the lock was taken at once, it should have been waited for", what)
	case <-time.After(d):
	}
}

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

// TestCoreCacheLockDeadHolder — a compile that is killed holds its locks to
// the end. A lock that names a process that is gone is taken over at once,
// not after coreCacheStale, and the lock then names the new holder.
func TestCoreCacheLockDeadHolder(t *testing.T) {
	dir := t.TempDir()
	path := filepath.Join(dir, "unit.lock")
	if err := os.WriteFile(path, []byte(strconv.Itoa(deadPid(t))+"\n"), 0o644); err != nil {
		t.Fatal(err)
	}
	unlock := expectLock(t, startLock(dir, "unit"), 5*time.Second, "lock of a dead holder")
	got, err := os.ReadFile(path)
	if err != nil {
		t.Fatal(err)
	}
	if strings.TrimSpace(string(got)) != strconv.Itoa(os.Getpid()) {
		t.Fatalf("the taken lock names %q, want this process (%d)", got, os.Getpid())
	}
	unlock()
	if _, err := os.Stat(path); !os.IsNotExist(err) {
		t.Fatalf("the lock was not released (stat err = %v)", err)
	}
}

// TestCoreCacheLockLiveHolderWaits — a lock that names a running process is
// waited for, however it came about, and is taken once it is released.
func TestCoreCacheLockLiveHolderWaits(t *testing.T) {
	dir := t.TempDir()
	path := filepath.Join(dir, "unit.lock")
	if err := os.WriteFile(path, []byte(strconv.Itoa(os.Getppid())+"\n"), 0o644); err != nil {
		t.Fatal(err)
	}
	if !processAlive(os.Getppid()) {
		t.Skip("the parent process is not running") // law: BL-4 the host has no live parent process
	}
	ch := startLock(dir, "unit")
	expectWaiting(t, ch, 700*time.Millisecond, "lock of a running holder")
	if err := os.Remove(path); err != nil {
		t.Fatal(err)
	}
	expectLock(t, ch, 5*time.Second, "lock after its holder released it")()
}

// TestCoreCacheLockUnnamedHolderWaits — a lock that names no process (the
// holder has created it and not yet written its id, or the text is not an
// id) is not taken early: only the age rule applies to it.
func TestCoreCacheLockUnnamedHolderWaits(t *testing.T) {
	for _, text := range []string{"", "\n", "not a pid\n", "0\n", "-5\n"} {
		dir := t.TempDir()
		path := filepath.Join(dir, "unit.lock")
		if err := os.WriteFile(path, []byte(text), 0o644); err != nil {
			t.Fatal(err)
		}
		ch := startLock(dir, "unit")
		expectWaiting(t, ch, 500*time.Millisecond, "lock that names no process: "+strconv.Quote(text))
		if err := os.Remove(path); err != nil {
			t.Fatal(err)
		}
		expectLock(t, ch, 5*time.Second, "lock after it was released")()
	}
}

// TestCoreCacheLockOldLiveHolderTaken — the age rule stays as the fallback:
// a lock older than coreCacheStale is taken over even when the process it
// names is still running (an id reused by another process, or a holder
// that hangs).
func TestCoreCacheLockOldLiveHolderTaken(t *testing.T) {
	dir := t.TempDir()
	path := filepath.Join(dir, "unit.lock")
	if err := os.WriteFile(path, []byte(strconv.Itoa(os.Getppid())+"\n"), 0o644); err != nil {
		t.Fatal(err)
	}
	old := time.Now().Add(-2 * coreCacheStale)
	if err := os.Chtimes(path, old, old); err != nil {
		t.Fatal(err)
	}
	expectLock(t, startLock(dir, "unit"), 5*time.Second, "old lock of a running holder")()
}

// copyTree copies the directory src to dst (files only, same relative names).
func copyTree(t *testing.T, src, dst string) {
	t.Helper()
	err := filepath.WalkDir(src, func(path string, e os.DirEntry, err error) error {
		if err != nil {
			return err
		}
		rel, _ := filepath.Rel(src, path)
		if e.IsDir() {
			return os.MkdirAll(filepath.Join(dst, rel), 0o755)
		}
		data, err := os.ReadFile(path)
		if err != nil {
			return err
		}
		return os.WriteFile(filepath.Join(dst, rel), data, 0o644)
	})
	if err != nil {
		t.Fatal(err)
	}
}

// TestCoreCacheKeyedByContentNotPath — #2962. The same Core sources at another
// path share the configuration directory, so a build from another checkout reuses
// the units; a source that differs gets a directory of its own; the root's path
// is part of the key only for a build with debug information (the objects carry it).
func TestCoreCacheKeyedByContentNotPath(t *testing.T) {
	root, _, _ := stepsSetup(t)
	other := filepath.Join(t.TempDir(), "elsewhere")
	copyTree(t, root, other)
	key := func(path string, debug bool) string {
		return coreCacheKey(&compileContext{flags: flags{stdlibPath: path, debugInfo: debug}})
	}
	if a, b := key(root, false), key(other, false); a != b {
		t.Errorf("the same sources at two paths keyed %s and %s, want one key", a, b)
	}
	if a, b := key(root, true), key(other, true); a == b {
		t.Errorf("a build with debug information keyed the two paths alike (%s)", a)
	}
	changed := filepath.Join(t.TempDir(), "changed")
	copyTree(t, root, changed)
	files, _ := filepath.Glob(filepath.Join(changed, "*", "*.brava"))
	if len(files) == 0 {
		files, _ = filepath.Glob(filepath.Join(changed, "*.brava"))
	}
	if len(files) == 0 {
		t.Fatalf("no .brava file under %s", changed)
	}
	f, err := os.OpenFile(files[0], os.O_APPEND|os.O_WRONLY, 0)
	if err != nil {
		t.Fatal(err)
	}
	f.WriteString("\n# edited\n")
	f.Close()
	if a, b := key(root, false), key(changed, false); a == b {
		t.Errorf("a source that differs keyed like the original (%s)", a)
	}
}
