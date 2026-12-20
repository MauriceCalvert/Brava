//go:build windows

package lower

import (
	"syscall"
	"unsafe"
)

// oirClock is a nanosecond clock fine enough to time one function's
// lowering (time.Now ticks in about half a millisecond here): the
// performance counter.
var (
	k32     = syscall.NewLazyDLL("kernel32.dll")
	qpc     = k32.NewProc("QueryPerformanceCounter")
	qpf     = k32.NewProc("QueryPerformanceFrequency")
	qpcFreq int64
)

func oirClock() int64 {
	if qpcFreq == 0 {
		qpf.Call(uintptr(unsafe.Pointer(&qpcFreq)))
	}
	var c int64
	qpc.Call(uintptr(unsafe.Pointer(&c)))
	return int64(float64(c) * 1e9 / float64(qpcFreq))
}
