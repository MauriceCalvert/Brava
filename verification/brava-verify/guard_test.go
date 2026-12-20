package main

import (
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"runtime"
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
// starvedChildTimeout bounds one guarded run of the exiting helper while
// the test saturates the machine: long enough that starvation is never a
// failure, short enough that a child that is never resumed fails the test.
const starvedChildTimeout = 10 * time.Minute

func TestRunGuardedFastExitUnderMemoryLimit(t *testing.T) {
	const limit = 1 << 30
	// Parallel, as the harness runs: the race needs the machine loaded enough
	// for a child to finish between its start and its assignment to the job.
	// Load: more spinning goroutines than cores, so the goroutine that starts
	// a child is often descheduled before it can assign it to its job.
	stop := make(chan struct{})
	defer close(stop)
	for b := 0; b < 4*runtime.NumCPU(); b++ {
		go func() {
			for {
				select {
				case <-stop:
					return
				default:
				}
			}
		}()
	}
	var wg sync.WaitGroup
	errs := make(chan error, 64)
	for w := 0; w < 64; w++ {
		wg.Add(1)
		go func() {
			defer wg.Done()
			for i := 0; i < 15; i++ {
				// The spinners hold every core, so a child's wall-clock time
				// is the host's load, not the guard's: under other work a
				// one-instruction child took over a minute and was reported
				// as a timeout (then "did not exit within 5s of being
				// killed"). The bound only catches a child that never runs
				// (left suspended, or wedged in its job); the property is
				// that every run completes with no job-setup error.
				timedOut, err := runGuarded(guardHelper("exit"), starvedChildTimeout, limit)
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
