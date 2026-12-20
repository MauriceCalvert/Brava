//go:build windows

package main

import (
	"syscall"
	"unsafe"
)

var (
	modKernel32                  = syscall.NewLazyDLL("kernel32.dll")
	procCreateJobObjectW         = modKernel32.NewProc("CreateJobObjectW")
	procSetInformationJobObject  = modKernel32.NewProc("SetInformationJobObject")
	procAssignProcessToJobObject = modKernel32.NewProc("AssignProcessToJobObject")
	procTerminateJobObject       = modKernel32.NewProc("TerminateJobObject")
)

const (
	jobObjectExtendedLimitInformation = 9
	jobObjectLimitKillOnJobClose      = 0x0000_2000
	processSetQuota                   = 0x0100
	processTerminate                  = 0x0001
)

// JOBOBJECT_EXTENDED_LIMIT_INFORMATION (amd64 layout; Go's natural
// alignment matches the C struct).
type jobExtendedLimit struct {
	PerProcessUserTimeLimit int64
	PerJobUserTimeLimit     int64
	LimitFlags              uint32
	MinimumWorkingSetSize   uintptr
	MaximumWorkingSetSize   uintptr
	ActiveProcessLimit      uint32
	Affinity                uintptr
	PriorityClass           uint32
	SchedulingClass         uint32
	IOCounters              [6]uint64
	ProcessMemoryLimit      uintptr
	JobMemoryLimit          uintptr
	PeakProcessMemoryUsed   uintptr
	PeakJobMemoryUsed       uintptr
}

// procJob is a Windows job object holding one spawned tool and every
// process it starts. The job is kill-on-close: when its last handle
// closes — close() here, or the OS closing it because this driver died —
// every process still in it is terminated.
type procJob struct{ h syscall.Handle }

func newProcJob(pid int) (*procJob, error) {
	h, _, e := procCreateJobObjectW.Call(0, 0)
	if h == 0 {
		return nil, e
	}
	j := &procJob{h: syscall.Handle(h)}
	var info jobExtendedLimit
	info.LimitFlags = jobObjectLimitKillOnJobClose
	if ok, _, e := procSetInformationJobObject.Call(h, jobObjectExtendedLimitInformation,
		uintptr(unsafe.Pointer(&info)), unsafe.Sizeof(info)); ok == 0 {
		j.close()
		return nil, e
	}
	ph, err := syscall.OpenProcess(processSetQuota|processTerminate, false, uint32(pid))
	if err != nil {
		j.close()
		return nil, err
	}
	defer syscall.CloseHandle(ph)
	if ok, _, e := procAssignProcessToJobObject.Call(h, uintptr(ph)); ok == 0 {
		j.close()
		return nil, e
	}
	return j, nil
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
		syscall.CloseHandle(j.h)
		j.h = 0
	}
}
