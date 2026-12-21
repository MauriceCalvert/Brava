package main

import (
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"strconv"
	"strings"
	"testing"
	"time"
)

// The test binary doubles as the tool under test: with
// BRAVAC_TOOLRUN_HELPER set it plays a wedged tool instead of running
// the tests.
//
//	bravac       run the driver on the arguments (runtime_unit_failure_test.go)
//	sleep        sleep for a minute
//	spawn <file> start a sleeping grandchild, write its pid to <file>,
//	             then sleep (a tool whose child outlives it)
func TestMain(m *testing.M) {
	switch os.Getenv("BRAVAC_TOOLRUN_HELPER") {
	case "":
		// the built runtime's facts record (build.bat): what a test build
		// without --runtime is lowered against
		if p, err := filepath.Abs(filepath.Join("..", "..", "Runtime", runtimeFactsName)); err == nil {
			testRecordPath = p
		}
		os.Exit(m.Run())
	case "bravac":
		// the driver itself, as the bravac binary runs it (the front-end
		// failure tests, which must be killable)
		if err := run(os.Args[1:]); err != nil {
			fmt.Fprintln(os.Stderr, err)
			os.Exit(1)
		}
		os.Exit(0)
	case "sleep":
		time.Sleep(time.Minute)
		os.Exit(0)
	case "spawn":
		c := exec.Command(os.Args[0])
		c.Env = append(os.Environ(), "BRAVAC_TOOLRUN_HELPER=sleep")
		if err := c.Start(); err != nil {
			os.Exit(2)
		}
		_ = os.WriteFile(os.Args[1], []byte(strconv.Itoa(c.Process.Pid)), 0o644)
		time.Sleep(time.Minute)
		os.Exit(0)
	}
	os.Exit(3)
}

func helperCmd(mode string, args ...string) *exec.Cmd {
	c := exec.Command(os.Args[0], args...)
	c.Env = append(os.Environ(), "BRAVAC_TOOLRUN_HELPER="+mode)
	return c
}

// A tool that outlives its timeout is killed and reported, not waited on.
func TestRunGuardedTimeoutKills(t *testing.T) {
	start := time.Now()
	timedOut, err := runGuarded(helperCmd("sleep"), 500*time.Millisecond)
	if !timedOut || err == nil {
		t.Fatalf("want timeout, got timedOut=%v err=%v", timedOut, err)
	}
	if d := time.Since(start); d > 20*time.Second {
		t.Errorf("runGuarded took %v after a 500ms timeout", d)
	}
}

// A run inside its bound is not a timeout.
func TestRunGuardedNoTimeout(t *testing.T) {
	timedOut, err := runGuarded(exec.Command("go", "version"), time.Minute)
	if timedOut || err != nil {
		t.Fatalf("go version: timedOut=%v err=%v", timedOut, err)
	}
}

// On timeout the tool's whole process tree dies, not just the tool:
// a grandchild left running is exactly the orphan the guard exists to
// prevent.
func TestRunGuardedKillsTree(t *testing.T) {
	pidFile := filepath.Join(t.TempDir(), "pid")
	timedOut, _ := runGuarded(helperCmd("spawn", pidFile), 2*time.Second)
	if !timedOut {
		t.Fatalf("want timeout")
	}
	data, err := os.ReadFile(pidFile)
	if err != nil {
		t.Fatalf("grandchild pid not written: %v", err)
	}
	pid, _ := strconv.Atoi(strings.TrimSpace(string(data)))
	if !processExitsWithin(pid, 10*time.Second) {
		t.Errorf("grandchild %d still running after its tool timed out", pid)
	}
}

// The timeout error names the tool and its arguments so the failing
// link is identifiable from the build log.
func TestRunToolTimeoutMessage(t *testing.T) {
	t.Setenv("BRAVAC_TOOLRUN_HELPER", "sleep")
	err := runToolIfAvailable(500*time.Millisecond, os.Args[0], "/out:fixture_x.exe")
	if err == nil || !strings.Contains(err.Error(), "timed out") || !strings.Contains(err.Error(), "fixture_x.exe") {
		t.Fatalf("timeout error should name the run: %v", err)
	}
}

func processExitsWithin(pid int, d time.Duration) bool {
	p, err := os.FindProcess(pid)
	if err != nil {
		return true // already gone
	}
	done := make(chan struct{})
	go func() { _, _ = p.Wait(); close(done) }()
	select {
	case <-done:
		return true
	case <-time.After(d):
		fmt.Fprintf(os.Stderr, "pid %d alive\n", pid)
		_ = p.Kill()
		return false
	}
}
