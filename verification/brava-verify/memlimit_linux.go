//go:build linux

package main

import (
	"os/exec"
	"syscall"
	"unsafe"
)

// The Linux counterpart of memlimit_windows.go (finding #456): a test
// process gets a cap on its private writable memory (RLIMIT_DATA: anonymous
// mappings and the heap), so allocation past the cap fails at once with
// ENOMEM and the runtime panics AllocationFailure, as on Windows. The limit
// is set on the started process by prlimit; the child's first instructions
// run before it, which is harmless: it allocates little before main.
// A timeout kills the child's whole process group.

const (
	sysPrlimit64 = 302 // x86-64
	rlimitData   = 2
)

type rlimit struct{ cur, max uint64 }

type procJob struct{ pid int }

func newProcJob(pid int, memLimit uint64) (*procJob, error) {
	if memLimit != 0 {
		lim := rlimit{cur: memLimit, max: memLimit}
		if _, _, e := syscall.Syscall6(sysPrlimit64, uintptr(pid), rlimitData,
			uintptr(unsafe.Pointer(&lim)), 0, 0, 0); e != 0 {
			return nil, e
		}
	}
	return &procJob{pid: pid}, nil
}

func suspendOnStart(cmd *exec.Cmd) {
	cmd.SysProcAttr = &syscall.SysProcAttr{Setpgid: true}
}

func resumeProcess(pid int) error { return nil }

func (j *procJob) terminate() {
	if j != nil {
		_ = syscall.Kill(-j.pid, syscall.SIGKILL)
	}
}

func (j *procJob) close() {}
