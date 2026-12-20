package main

import (
	"errors"
	"fmt"
	"os/exec"
	"time"
)

// killGrace is how long a killed process may take to exit before the
// harness stops waiting. A process wedged mid-termination (the 2026-11-18
// lld-link rpmalloc spin, which even TerminateProcess cannot end) must not
// hang the harness.
const killGrace = 5 * time.Second

// errJobSetup marks a failure to place the child in its job object when a
// memory limit was required (finding #456); the child has been killed.
var errJobSetup = errors.New("job setup")

// runGuarded starts cmd inside a kill-on-close job object — so the child
// and every process it spawns (bravac → opt/llc/lld-link) die with the
// harness — and waits at most timeout. On expiry the whole tree is killed
// and timedOut is true. memLimit, when non-zero, caps each process's
// committed memory; failing to apply it is an errJobSetup error. Without a
// memory limit the job is best effort: if it cannot be created the direct
// child is still killed on timeout.
func runGuarded(cmd *exec.Cmd, timeout time.Duration, memLimit uint64) (timedOut bool, err error) {
	cmd.WaitDelay = killGrace
	// The child starts suspended and runs only once it is in its job: a
	// process assigned after it has run can already have exited.
	suspendOnStart(cmd)
	if err := cmd.Start(); err != nil {
		return false, err
	}
	job, jerr := newProcJob(cmd.Process.Pid, memLimit)
	if jerr != nil && memLimit != 0 {
		_ = cmd.Process.Kill()
		_ = cmd.Wait()
		return false, fmt.Errorf("%w: memory limit: %v", errJobSetup, jerr)
	}
	defer job.close()
	if rerr := resumeProcess(cmd.Process.Pid); rerr != nil {
		job.terminate()
		_ = cmd.Process.Kill()
		_ = cmd.Wait()
		return false, fmt.Errorf("resume: %w", rerr)
	}
	done := make(chan error, 1)
	go func() { done <- cmd.Wait() }()
	t := time.NewTimer(timeout)
	defer t.Stop()
	select {
	case err := <-done:
		return false, err
	case <-t.C:
	}
	job.terminate()
	_ = cmd.Process.Kill()
	select {
	case err := <-done:
		if err == nil {
			err = errors.New("killed")
		}
		return true, err
	case <-time.After(killGrace):
		return true, fmt.Errorf("process %d did not exit within %v of being killed; abandoned", cmd.Process.Pid, killGrace)
	}
}
