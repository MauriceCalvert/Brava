//go:build !windows

package main

// procJob is a no-op off Windows: runGuarded still kills the direct
// child on timeout, but not its descendants.
type procJob struct{}

func newProcJob(pid int) (*procJob, error) { return nil, nil }

func (j *procJob) terminate() {}

func (j *procJob) close() {}
