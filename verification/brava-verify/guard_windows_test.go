//go:build windows

package main

import (
	"testing"
	"time"
)

// The guard puts a child in its job before the child runs a single
// instruction (suspendOnStart): a child that exits at once is otherwise gone
// before AssignProcessToJobObject reaches it. The test starts the helper that
// exits immediately, waits far longer than it needs, and requires it to be
// alive still; then it takes the guard's own steps and requires the exit.
func TestSuspendedChildDoesNotRunBeforeItsJob(t *testing.T) {
	cmd := guardHelper("exit")
	suspendOnStart(cmd)
	if err := cmd.Start(); err != nil {
		t.Fatal(err)
	}
	done := make(chan error, 1)
	go func() { done <- cmd.Wait() }()
	defer func() { _ = cmd.Process.Kill() }()

	select {
	case err := <-done:
		t.Fatalf("the child ran before it was resumed (exit %v)", err)
	case <-time.After(500 * time.Millisecond):
	}
	job, err := newProcJob(cmd.Process.Pid, 1<<30)
	if err != nil {
		t.Fatalf("job assignment of the suspended child: %v", err)
	}
	defer job.close()
	if err := resumeProcess(cmd.Process.Pid); err != nil {
		t.Fatal(err)
	}
	select {
	case err := <-done:
		if err != nil {
			t.Fatalf("child: %v", err)
		}
	case <-time.After(time.Minute):
		t.Fatal("the resumed child did not exit")
	}
}
