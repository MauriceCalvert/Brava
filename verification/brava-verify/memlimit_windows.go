//go:build windows

package main

import (
	"fmt"
	"os/exec"
	"syscall"
	"unsafe"
)

// Finding #456: a fixture that allocates until the allocator fails
// (R-11-YIELD_EAGER-3) was bounded only by the host's commit limit. With a
// large page file it grew to ~32 GB and outlived the 15 s run timeout, so
// the harness killed it with nothing on stderr and reported the wrong
// outcome. Every spawned test process now runs in a Windows job object
// with a per-process memory cap: allocation past the cap fails at once
// (HeapAlloc returns NULL, the runtime panics AllocationFailure), the same
// way on every host.

var (
	modKernel32                  = syscall.NewLazyDLL("kernel32.dll")
	procCreateJobObjectW         = modKernel32.NewProc("CreateJobObjectW")
	procSetInformationJobObject  = modKernel32.NewProc("SetInformationJobObject")
	procAssignProcessToJobObject = modKernel32.NewProc("AssignProcessToJobObject")
	procTerminateJobObject       = modKernel32.NewProc("TerminateJobObject")
	procNtResumeProcess          = syscall.NewLazyDLL("ntdll.dll").NewProc("NtResumeProcess")
)

const (
	jobObjectExtendedLimitInformation = 9
	jobObjectLimitProcessMemory       = 0x0000_0100
	jobObjectLimitKillOnJobClose      = 0x0000_2000
	processSetQuota                   = 0x0100
	processTerminate                  = 0x0001
	processSuspendResume              = 0x0800
	createSuspended                   = 0x0000_0004
)

// JOBOBJECT_EXTENDED_LIMIT_INFORMATION (amd64 layout; Go's natural
// alignment matches the C struct).
type jobBasicLimit struct {
	PerProcessUserTimeLimit int64
	PerJobUserTimeLimit     int64
	LimitFlags              uint32
	MinimumWorkingSetSize   uintptr
	MaximumWorkingSetSize   uintptr
	ActiveProcessLimit      uint32
	Affinity                uintptr
	PriorityClass           uint32
	SchedulingClass         uint32
}

type jobIOCounters struct {
	ReadOperationCount, WriteOperationCount, OtherOperationCount uint64
	ReadTransferCount, WriteTransferCount, OtherTransferCount    uint64
}

type jobExtendedLimit struct {
	Basic                 jobBasicLimit
	IO                    jobIOCounters
	ProcessMemoryLimit    uintptr
	JobMemoryLimit        uintptr
	PeakProcessMemoryUsed uintptr
	PeakJobMemoryUsed     uintptr
}

// procJob is a kill-on-close Windows job object holding one spawned
// process and everything it starts: when its last handle closes —
// close() here, or the OS closing it because the harness died — every
// process still in it is terminated, so a wedged lld-link under a killed
// bravac is never orphaned.
type procJob struct{ h syscall.Handle }

// newProcJob puts process pid in a new kill-on-close job. A non-zero
// memLimit also caps each process's committed memory at memLimit bytes.
func newProcJob(pid int, memLimit uint64) (*procJob, error) {
	job, _, e := procCreateJobObjectW.Call(0, 0)
	if job == 0 {
		return nil, fmt.Errorf("CreateJobObjectW: %v", e)
	}
	j := &procJob{h: syscall.Handle(job)}
	info := jobExtendedLimit{ProcessMemoryLimit: uintptr(memLimit)}
	info.Basic.LimitFlags = jobObjectLimitKillOnJobClose
	if memLimit != 0 {
		info.Basic.LimitFlags |= jobObjectLimitProcessMemory
	}
	if ok, _, e := procSetInformationJobObject.Call(job, jobObjectExtendedLimitInformation,
		uintptr(unsafe.Pointer(&info)), unsafe.Sizeof(info)); ok == 0 {
		j.close()
		return nil, fmt.Errorf("SetInformationJobObject: %v", e)
	}
	ph, err := syscall.OpenProcess(processSetQuota|processTerminate, false, uint32(pid))
	if err != nil {
		j.close()
		return nil, fmt.Errorf("OpenProcess: %v", err)
	}
	defer syscall.CloseHandle(ph)
	if ok, _, e := procAssignProcessToJobObject.Call(job, uintptr(ph)); ok == 0 {
		j.close()
		return nil, fmt.Errorf("AssignProcessToJobObject: %v", e)
	}
	return j, nil
}

// suspendOnStart makes cmd's process start suspended, so runGuarded can put
// it in its job before it runs a single instruction. Assigning a process that
// is already running races its exit: a fast program that has finished by then
// makes AssignProcessToJobObject fail with "Access is denied", which the
// harness reported as a harness_error on whichever fixture was quickest.
func suspendOnStart(cmd *exec.Cmd) {
	if cmd.SysProcAttr == nil {
		cmd.SysProcAttr = &syscall.SysProcAttr{}
	}
	cmd.SysProcAttr.CreationFlags |= createSuspended
}

// resumeProcess lets a process started by suspendOnStart run.
func resumeProcess(pid int) error {
	ph, err := syscall.OpenProcess(processSuspendResume, false, uint32(pid))
	if err != nil {
		return fmt.Errorf("OpenProcess(resume): %v", err)
	}
	defer syscall.CloseHandle(ph)
	if r, _, _ := procNtResumeProcess.Call(uintptr(ph)); r != 0 {
		return fmt.Errorf("NtResumeProcess: status 0x%x", r)
	}
	return nil
}

// terminate kills every process in the job.
func (j *procJob) terminate() {
	if j != nil {
		procTerminateJobObject.Call(uintptr(j.h), 1)
	}
}

// close releases the job, killing whatever is still in it.
func (j *procJob) close() {
	if j != nil && j.h != 0 {
		_ = syscall.CloseHandle(j.h)
		j.h = 0
	}
}
