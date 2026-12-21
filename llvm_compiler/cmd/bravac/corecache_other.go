//go:build !windows

package main

import (
	"errors"
	"syscall"
)

// processAlive reports whether a process with this id is running. It says
// no only for a process known to be gone (ESRCH); one it may not signal
// (EPERM) is running, so a lock is taken over early only when its holder is
// certainly dead.
func processAlive(pid int) bool {
	err := syscall.Kill(pid, 0)
	return err == nil || !errors.Is(err, syscall.ESRCH)
}
