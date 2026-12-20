package main

import (
	"bytes"
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"time"
)

// defaultToolTimeout bounds one external tool run. A fixture links in
// milliseconds and the largest example program in seconds; ten minutes
// only ever fires on a wedged tool.
const defaultToolTimeout = 10 * time.Minute

// killGrace is how long a killed tool may take to exit before the
// driver stops waiting for it. A process wedged mid-termination (the
// 2026-11-18 lld-link spin) can never be reaped; the driver must not
// hang on it.
const killGrace = 5 * time.Second

// toolRunner returns the production runner: runToolIfAvailable bounded
// by timeout (0 = unbounded).
func toolRunner(timeout time.Duration) func(tool string, args ...string) error {
	return func(tool string, args ...string) error {
		return runToolIfAvailable(timeout, tool, args...)
	}
}

// toolCapture returns the production capturing runner: the tool runs as
// under toolRunner and its standard error comes back as a string (llc's
// optimisation remarks, stackbound.go); its standard output is discarded.
func toolCapture(timeout time.Duration) func(tool string, args ...string) (string, error) {
	return func(tool string, args ...string) (string, error) {
		path := tool
		if !filepath.IsAbs(tool) {
			p, err := exec.LookPath(tool)
			if err != nil {
				return "", fmt.Errorf("tool %q not found on PATH: %w", tool, err)
			}
			path = p
		}
		cmd := exec.Command(path, args...)
		// both streams: llc writes its remarks to standard error, lld-link
		// its LTO code generator's to standard output
		var stderr bytes.Buffer
		cmd.Stderr = &stderr
		cmd.Stdout = &stderr
		timedOut, err := runGuarded(cmd, timeout)
		if timedOut {
			return stderr.String(), fmt.Errorf("%s timed out after %v and was killed with its process tree (%s): %v",
				filepath.Base(tool), timeout, strings.Join(args, " "), err)
		}
		if err != nil {
			return stderr.String(), fmt.Errorf("%s: %w\n%s", filepath.Base(tool), err, stderr.String())
		}
		return stderr.String(), nil
	}
}

// runToolIfAvailable looks up the tool on PATH and runs it. If the
// tool is not found, a descriptive error is returned so the caller
// can decide whether to treat it as fatal.
//
// The tool runs in a kill-on-close job object, so it and everything it
// spawns die with this driver even when the driver itself is killed (a
// harness timeout or the host's commit running out), and a run that
// outlives timeout has its whole tree killed and fails with an error
// naming the tool and its arguments.
func runToolIfAvailable(timeout time.Duration, tool string, args ...string) error {
	path := tool
	if !filepath.IsAbs(tool) {
		p, err := exec.LookPath(tool)
		if err != nil {
			return fmt.Errorf("tool %q not found on PATH: %w", tool, err)
		}
		path = p
	}
	cmd := exec.Command(path, args...)
	cmd.Stdout = os.Stdout
	cmd.Stderr = os.Stderr
	timedOut, err := runGuarded(cmd, timeout)
	if timedOut {
		return fmt.Errorf("%s timed out after %v and was killed with its process tree (%s): %v",
			filepath.Base(tool), timeout, strings.Join(args, " "), err)
	}
	if err != nil {
		return fmt.Errorf("%s: %w", filepath.Base(tool), err)
	}
	return nil
}

// runGuarded starts cmd inside a kill-on-close job and waits for it at
// most timeout (0 = no bound). On expiry it kills the job's whole
// process tree and reports timedOut; if even that does not let the
// process exit within killGrace, it stops waiting and returns an error
// rather than hanging.
func runGuarded(cmd *exec.Cmd, timeout time.Duration) (timedOut bool, err error) {
	cmd.WaitDelay = killGrace
	if err := cmd.Start(); err != nil {
		return false, err
	}
	// Best effort: without a job the child is still killed on timeout,
	// just not its descendants.
	job, _ := newProcJob(cmd.Process.Pid)
	defer job.close()
	done := make(chan error, 1)
	go func() { done <- cmd.Wait() }()
	var expired <-chan time.Time
	if timeout > 0 {
		t := time.NewTimer(timeout)
		defer t.Stop()
		expired = t.C
	}
	select {
	case err := <-done:
		return false, err
	case <-expired:
	}
	if job != nil {
		job.terminate()
	}
	_ = cmd.Process.Kill()
	select {
	case err := <-done:
		if err == nil {
			err = fmt.Errorf("killed")
		}
		return true, err
	case <-time.After(killGrace):
		return true, fmt.Errorf("process %d did not exit within %v of being killed; abandoned", cmd.Process.Pid, killGrace)
	}
}
