//go:build !windows && !linux

package main

import "os/exec"

// procJob is a no-op off Windows (finding #456): the harness targets the
// Windows toolchain; there a test process is unbounded and runGuarded
// kills only the direct child on timeout.
type procJob struct{}

func newProcJob(pid int, memLimit uint64) (*procJob, error) { return nil, nil }

func suspendOnStart(cmd *exec.Cmd) {}

func resumeProcess(pid int) error { return nil }

func (j *procJob) terminate() {}

func (j *procJob) close() {}
