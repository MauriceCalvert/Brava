package main

import (
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"strconv"
	"strings"
	"sync"
	"testing"
	"time"
)

// guardHelper lets the test binary play a wedged child when
// BRAVA_VERIFY_GUARD_HELPER is set (see init): "sleep" sleeps a minute;
// "spawn <file>" starts a sleeping grandchild, writes its pid to <file>
// and sleeps — a bravac whose lld-link outlives it.
func init() {
	switch os.Getenv("BRAVA_VERIFY_GUARD_HELPER") {
	case "exit":
		os.Exit(0)
	case "sleep":
		time.Sleep(time.Minute)
		os.Exit(0)
	case "spawn":
		c := exec.Command(os.Args[0])
		c.Env = append(os.Environ(), "BRAVA_VERIFY_GUARD_HELPER=sleep")
		if err := c.Start(); err != nil {
			os.Exit(2)
		}
		_ = os.WriteFile(os.Args[1], []byte(strconv.Itoa(c.Process.Pid)), 0o644)
		time.Sleep(time.Minute)
		os.Exit(0)
	}
}

func guardHelper(mode string, args ...string) *exec.Cmd {
	c := exec.Command(os.Args[0], args...)
	c.Env = append(os.Environ(), "BRAVA_VERIFY_GUARD_HELPER="+mode)
	return c
}

func TestRunGuardedTimesOut(t *testing.T) {
	start := time.Now()
	timedOut, err := runGuarded(guardHelper("sleep"), 500*time.Millisecond, 0)
	if !timedOut || err == nil {
		t.Fatalf("want timeout, got timedOut=%v err=%v", timedOut, err)
	}
	if d := time.Since(start); d > 20*time.Second {
		t.Errorf("runGuarded took %v after a 500ms timeout", d)
	}
}

func TestRunGuardedCompletes(t *testing.T) {
	timedOut, err := runGuarded(exec.Command("go", "version"), time.Minute, 0)
	if timedOut || err != nil {
		t.Fatalf("go version: timedOut=%v err=%v", timedOut, err)
	}
}

// A timeout kills the child's whole tree: the grandchild (lld-link under
// bravac) must not be orphaned.
func TestRunGuardedKillsGrandchild(t *testing.T) {
	pidFile := filepath.Join(t.TempDir(), "pid")
	if timedOut, _ := runGuarded(guardHelper("spawn", pidFile), 2*time.Second, 0); !timedOut {
		t.Fatalf("want timeout")
	}
	data, err := os.ReadFile(pidFile)
	if err != nil {
		t.Fatalf("grandchild pid not written: %v", err)
	}
	pid, _ := strconv.Atoi(strings.TrimSpace(string(data)))
	p, err := os.FindProcess(pid)
	if err != nil {
		return // already gone
	}
	done := make(chan struct{})
	go func() { _, _ = p.Wait(); close(done) }()
	select {
	case <-done:
	case <-time.After(10 * time.Second):
		_ = p.Kill()
		t.Errorf("grandchild %d still running after the guarded run timed out", pid)
	}
}

// buildLLVM hands bravac a per-tool timeout inside its own bound.
func TestBuildLLVMArgsToolTimeout(t *testing.T) {
	args := strings.Join(buildLLVMArgs("dir", "rt.obj", "out", "", "src.brava"), " ")
	if !strings.Contains(args, "--tool-timeout "+toolTimeout.String()) {
		t.Errorf("buildLLVMArgs missing --tool-timeout: %s", args)
	}
	if toolTimeout >= buildTimeout {
		t.Errorf("toolTimeout %v must be shorter than buildTimeout %v", toolTimeout, buildTimeout)
	}
}

// A program that exits at once must still run under its memory limit: the
// process is put in its job before it runs, so the assignment never races its
// exit ("AssignProcessToJobObject: Access is denied" reported as a
// harness_error on the quickest fixture of a parallel run).
//
// The workers are the harness's own shape: many guarded runs at once. They run
// with no busy goroutines beside them: a goroutine spinning in a loop keeps
// its processor until the runtime preempts it, and 4 x NumCPU of them left the
// workers runnable but not running for seconds at a time (a goroutine dump
// shows them in os.Environ, before runGuarded is reached), so the test ran
// out its 10 minute limit on a host with 48 cores while the guard was idle
// (finding #3242). The race itself is pinned deterministically by
// TestSuspendedChildDoesNotRunBeforeItsJob (Windows).
func TestRunGuardedFastExitUnderMemoryLimit(t *testing.T) {
	const limit = 1 << 30
	var wg sync.WaitGroup
	errs := make(chan error, 16)
	for w := 0; w < 16; w++ {
		wg.Add(1)
		go func() {
			defer wg.Done()
			for i := 0; i < 10; i++ {
				timedOut, err := runGuarded(guardHelper("exit"), time.Minute, limit)
				if timedOut || err != nil {
					errs <- fmt.Errorf("timedOut=%v err=%v", timedOut, err)
					return
				}
			}
		}()
	}
	wg.Wait()
	close(errs)
	for err := range errs {
		t.Fatal(err)
	}
}

// Finding #2221: a program killed at its run budget is reported as a
// timeout, not as the bare exit code of the kill.
func TestRunTimeoutMessageNamesTimeout(t *testing.T) {
	timedOut, err := runGuarded(guardHelper("sleep"), 300*time.Millisecond, 0)
	if !timedOut {
		t.Fatalf("runGuarded did not time out (err %v)", err)
	}
	msg := runTimeoutMessage(300*time.Millisecond, err)
	if !strings.HasPrefix(msg, "timeout:") || !strings.Contains(msg, "300ms") {
		t.Errorf("message %q does not name the timeout and its limit", msg)
	}
}
