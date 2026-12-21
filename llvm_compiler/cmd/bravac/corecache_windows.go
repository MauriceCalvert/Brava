//go:build windows

package main

import "syscall"

const (
	processQueryLimitedInformation = 0x1000
	processStillActive             = 259 // STILL_ACTIVE, the exit code of a process that has not exited
	errorInvalidParameter          = syscall.Errno(87)
)

// processAlive reports whether a process with this id is running. It says
// no only for a process known to be gone (no process has the id, or it has
// exited); one it cannot ask about counts as running, so a lock is taken
// over early only when its holder is certainly dead.
func processAlive(pid int) bool {
	h, err := syscall.OpenProcess(processQueryLimitedInformation, false, uint32(pid))
	if err != nil {
		return err != errorInvalidParameter
	}
	defer syscall.CloseHandle(h)
	var code uint32
	if err := syscall.GetExitCodeProcess(h, &code); err != nil {
		return true
	}
	return code == processStillActive
}
