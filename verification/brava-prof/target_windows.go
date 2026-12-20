//go:build windows

package main

import (
	peFile "debug/pe"
	"encoding/binary"
	"fmt"
	"path/filepath"
	"runtime"
	"sort"
	"strings"
	"syscall"
	"time"
	"unsafe"
)

var (
	kernel32                 = syscall.NewLazyDLL("kernel32.dll")
	procOpenThread           = kernel32.NewProc("OpenThread")
	procSuspendThread        = kernel32.NewProc("SuspendThread")
	procResumeThread         = kernel32.NewProc("ResumeThread")
	procGetThreadContext     = kernel32.NewProc("GetThreadContext")
	procReadProcessMemory    = kernel32.NewProc("ReadProcessMemory")
	procCreateToolhelp32Snap = kernel32.NewProc("CreateToolhelp32Snapshot")
	procThread32First        = kernel32.NewProc("Thread32First")
	procThread32Next         = kernel32.NewProc("Thread32Next")
	procEnumProcessModulesEx = kernel32.NewProc("K32EnumProcessModulesEx")
	procGetModuleFileNameEx  = kernel32.NewProc("K32GetModuleFileNameExW")
	procGetModuleInformation = kernel32.NewProc("K32GetModuleInformation")
	procQueryThreadCycleTime = kernel32.NewProc("QueryThreadCycleTime")
	procGetThreadDescription = kernel32.NewProc("GetThreadDescription")
	procSetThreadPriority    = kernel32.NewProc("SetThreadPriority")
	procGetCurrentThread     = kernel32.NewProc("GetCurrentThread")
	procLocalFree            = kernel32.NewProc("LocalFree")
	procCreateWaitableTimer  = kernel32.NewProc("CreateWaitableTimerExW")
	procSetWaitableTimer     = kernel32.NewProc("SetWaitableTimer")
	procNtQueryInfoThread    = syscall.NewLazyDLL("ntdll.dll").NewProc("NtQueryInformationThread")
)

const (
	threadSuspendResume      = 0x0002
	threadGetContext         = 0x0008
	threadQueryLimited       = 0x0800
	threadQueryInformation   = 0x0040
	processVMRead            = 0x0010
	processQueryInformation  = 0x0400
	processSynchronize       = 0x00100000
	th32csSnapThread         = 0x00000004
	listModulesAll           = 0x03
	contextAMD64Control      = 0x00100001
	contextAMD64Integer      = 0x00100002
	contextSize              = 1232
	contextFlagsOffset       = 0x30
	contextRegsOffset        = 0x78 // Rax..R15, the unwind-code order
	contextRIPOffset         = 0xF8
	threadPriorityTimeCritic = 15
	suspendFailed            = 0xFFFFFFFF
)

type threadEntry32 struct {
	size, usage, threadID, ownerProcessID uint32
	basePri, deltaPri                     int32
	flags                                 uint32
}

// target is the profiled process.
type target struct {
	pid     uint32
	process syscall.Handle
	threads map[uint32]*thread
	stats   []*threadStats
	modules moduleSet
}

// thread is a sampled thread and its handle.
type thread struct {
	handle syscall.Handle
	stats  *threadStats
	cycles uint64
	teb    uint64 // thread environment block: the stack bounds
	gone   bool
}

func openTarget(pid uint32) (*target, error) {
	h, err := syscall.OpenProcess(processVMRead|processQueryInformation|processSynchronize, false, pid)
	if err != nil {
		return nil, fmt.Errorf("open process %d: %v", pid, err)
	}
	t := &target{pid: pid, process: h, threads: make(map[uint32]*thread)}
	t.modules.t = t
	return t, nil
}

func (t *target) close() {
	for _, th := range t.threads {
		syscall.CloseHandle(th.handle)
	}
	syscall.CloseHandle(t.process)
}

// refreshThreads picks up threads created since the last call.
func (t *target) refreshThreads() {
	snap, _, _ := procCreateToolhelp32Snap.Call(th32csSnapThread, 0)
	if syscall.Handle(snap) == syscall.InvalidHandle {
		return
	}
	defer syscall.CloseHandle(syscall.Handle(snap))
	e := threadEntry32{size: uint32(unsafe.Sizeof(threadEntry32{}))}
	for ok, _, _ := procThread32First.Call(snap, uintptr(unsafe.Pointer(&e))); ok != 0; ok, _, _ = procThread32Next.Call(snap, uintptr(unsafe.Pointer(&e))) {
		if e.ownerProcessID != t.pid {
			continue
		}
		if _, known := t.threads[e.threadID]; known {
			continue
		}
		h, _, _ := procOpenThread.Call(threadSuspendResume|threadGetContext|threadQueryLimited|threadQueryInformation, 0, uintptr(e.threadID))
		if h == 0 {
			continue
		}
		st := &threadStats{tid: e.threadID}
		st.label = threadLabel(syscall.Handle(h), e.threadID, len(t.stats))
		t.threads[e.threadID] = &thread{handle: syscall.Handle(h), stats: st, teb: threadTEB(syscall.Handle(h))}
		t.stats = append(t.stats, st)
	}
}

// threadLabel names a thread by its description when it has one, else by
// order of appearance (the first is the main thread).
func threadLabel(h syscall.Handle, tid uint32, index int) string {
	var desc *uint16
	if r, _, _ := procGetThreadDescription.Call(uintptr(h), uintptr(unsafe.Pointer(&desc))); r == 0 && desc != nil {
		s := syscall.UTF16ToString(unsafe.Slice(desc, 256))
		procLocalFree.Call(uintptr(unsafe.Pointer(desc)))
		if s != "" {
			return fmt.Sprintf("%s (tid %d)", s, tid)
		}
	}
	if index == 0 {
		return fmt.Sprintf("main (tid %d)", tid)
	}
	return fmt.Sprintf("thread %d (tid %d)", index, tid)
}

// threadTEB is the address of the thread's environment block, 0 if unknown.
func threadTEB(h syscall.Handle) uint64 {
	var info [48]byte // THREAD_BASIC_INFORMATION
	if r, _, _ := procNtQueryInfoThread.Call(uintptr(h), 0, uintptr(unsafe.Pointer(&info[0])), uintptr(len(info)), 0); r != 0 {
		return 0
	}
	return binary.LittleEndian.Uint64(info[8:])
}

// cycleCount is the thread's consumed CPU cycles.
func (th *thread) cycleCount() (uint64, bool) {
	var c uint64
	r, _, _ := procQueryThreadCycleTime.Call(uintptr(th.handle), uintptr(unsafe.Pointer(&c)))
	return c, r != 0
}

// read copies target memory at addr into buf; it reports the bytes read.
func (t *target) read(addr uint64, buf []byte) int {
	var n uintptr
	procReadProcessMemory.Call(uintptr(t.process), uintptr(addr), uintptr(unsafe.Pointer(&buf[0])), uintptr(len(buf)), uintptr(unsafe.Pointer(&n)))
	return int(n)
}

// sampler takes stacks; its buffers are reused from tick to tick.
type sampler struct {
	t          *target
	p          *profile
	idle       bool
	busyCycles uint64 // cycles since the last tick that make a thread busy
	depth      int
	ctx        []byte // aligned CONTEXT record
	ctxStore   []byte
	stack      stackCopy
	frames     []uint64
}

func newSampler(t *target, p *profile, idle bool, busyCycles uint64, depth, stackKB int) *sampler {
	s := &sampler{t: t, p: p, idle: idle, busyCycles: busyCycles, depth: depth}
	s.ctxStore = make([]byte, contextSize+16)
	off := (16 - uintptr(unsafe.Pointer(&s.ctxStore[0]))%16) % 16
	s.ctx = s.ctxStore[off : off+contextSize]
	s.stack.buf = make([]byte, stackKB*1024)
	return s
}

// stackCopy is a thread's stack from rsp upward, copied while it was
// suspended.
type stackCopy struct {
	lo  uint64
	buf []byte
	n   int
}

func (s *stackCopy) read64(addr uint64) (uint64, bool) {
	if addr < s.lo || addr+8 > s.lo+uint64(s.n) {
		return 0, false
	}
	return binary.LittleEndian.Uint64(s.buf[addr-s.lo:]), true
}

// tick samples every live thread once.
func (s *sampler) tick() {
	for _, th := range s.t.threads {
		if th.gone {
			continue
		}
		th.stats.ticks++
		c, ok := th.cycleCount()
		if !ok {
			th.gone = true
			continue
		}
		// Sampling itself runs a little kernel code on the thread (the
		// suspend and context requests), so a blocked thread's counter moves
		// too; below the threshold it did not run.
		busy := c-th.cycles > s.busyCycles
		th.cycles = c
		if busy || s.idle {
			s.sample(th, busy)
		}
	}
}

// sample suspends th just long enough to copy its registers and the top of
// its stack, then unwinds from the copy.
func (s *sampler) sample(th *thread, busy bool) {
	held := time.Now()
	if r, _, _ := procSuspendThread.Call(uintptr(th.handle)); uint32(r) == suspendFailed {
		th.gone = true
		return
	}
	binary.LittleEndian.PutUint32(s.ctx[contextFlagsOffset:], contextAMD64Control|contextAMD64Integer)
	ok, _, _ := procGetThreadContext.Call(uintptr(th.handle), uintptr(unsafe.Pointer(&s.ctx[0])))
	var regs registers
	var rip uint64
	if ok != 0 {
		for i := range regs {
			regs[i] = binary.LittleEndian.Uint64(s.ctx[contextRegsOffset+8*i:])
		}
		rip = binary.LittleEndian.Uint64(s.ctx[contextRIPOffset:])
		s.copyStack(th, regs[regRSP])
	}
	procResumeThread.Call(uintptr(th.handle))
	s.p.held += time.Since(held)
	s.p.suspensions++
	if ok == 0 {
		return
	}
	frames, truncated := unwindStack(&s.t.modules, &s.stack, rip, regs, s.depth, s.frames)
	s.frames = frames
	// A thread caught inside a wait system call is not running: it ran
	// earlier in the interval and is blocked again. On-CPU profiles leave it
	// out; -idle keeps every stack.
	if busy && s.t.modules.waiting(rip) {
		busy = false
	}
	if busy {
		th.stats.busy++
	}
	if busy || s.idle {
		s.p.record(th.stats, frames, truncated)
	}
}

// copyStack copies the stack from rsp to its top (the TEB's StackBase), at
// most the buffer's size. On a stack the TEB does not describe (a fiber's)
// it halves the size until the read fits in mapped memory.
func (s *sampler) copyStack(th *thread, rsp uint64) {
	s.stack.lo, s.stack.n = rsp, 0
	size := len(s.stack.buf)
	if th.teb != 0 {
		var bounds [16]byte // NT_TIB StackBase, StackLimit
		if s.t.read(th.teb+8, bounds[:]) == 16 {
			top, limit := binary.LittleEndian.Uint64(bounds[:]), binary.LittleEndian.Uint64(bounds[8:])
			if rsp >= limit && rsp < top {
				size = int(min(uint64(size), top-rsp))
				s.stack.n = s.t.read(rsp, s.stack.buf[:size])
				return
			}
		}
	}
	for ; size >= 512; size /= 2 {
		if n := s.t.read(rsp, s.stack.buf[:size]); n > 0 {
			s.stack.n = n
			return
		}
	}
}

// module is a loaded image of the target, its unwind table and exports read
// on first use from the target's memory.
type module struct {
	path, name string
	base, size uint64
	main       bool
	loaded     bool
	preferred  uint64
	image      []byte // the mapped image; unreadable pages left zero
	funcs      []runtimeFunction
	exports    []export
}

// moduleSet implements codeImage and addressSpace over the target's modules.
type moduleSet struct {
	t       *target
	mods    []*module // by base
	exe     string
	checked time.Time
}

// refresh lists the target's modules; the first is the executable.
func (s *moduleSet) refresh() {
	s.checked = time.Now()
	var handles [1024]uintptr
	var needed uint32
	r, _, _ := procEnumProcessModulesEx.Call(uintptr(s.t.process), uintptr(unsafe.Pointer(&handles[0])), unsafe.Sizeof(handles), uintptr(unsafe.Pointer(&needed)), listModulesAll)
	if r == 0 {
		return
	}
	count := int(needed) / int(unsafe.Sizeof(handles[0]))
	if count > len(handles) {
		count = len(handles)
	}
	known := make(map[uint64]bool, len(s.mods))
	for _, m := range s.mods {
		known[m.base] = true
	}
	for i := 0; i < count; i++ {
		if known[uint64(handles[i])] {
			continue
		}
		var info struct {
			base  uintptr
			size  uint32
			entry uintptr
		}
		if r, _, _ := procGetModuleInformation.Call(uintptr(s.t.process), handles[i], uintptr(unsafe.Pointer(&info)), unsafe.Sizeof(info)); r == 0 {
			continue
		}
		var name [520]uint16
		procGetModuleFileNameEx.Call(uintptr(s.t.process), handles[i], uintptr(unsafe.Pointer(&name[0])), uintptr(len(name)))
		path := syscall.UTF16ToString(name[:])
		m := &module{path: path, name: strings.ToLower(filepath.Base(path)), base: uint64(info.base), size: uint64(info.size), main: i == 0}
		if m.main {
			s.exe = path
		}
		s.mods = append(s.mods, m)
	}
	sort.Slice(s.mods, func(i, j int) bool { return s.mods[i].base < s.mods[j].base })
}

// at is the module holding addr, its tables loaded; unknown addresses
// trigger a module refresh at most every 50 ms (a DLL loaded meanwhile).
func (s *moduleSet) at(addr uint64) *module {
	for pass := 0; pass < 2; pass++ {
		i := sort.Search(len(s.mods), func(i int) bool { return s.mods[i].base > addr })
		if i > 0 && addr < s.mods[i-1].base+s.mods[i-1].size {
			m := s.mods[i-1]
			if !m.loaded {
				s.load(m)
			}
			return m
		}
		if pass == 0 && time.Since(s.checked) > 50*time.Millisecond {
			s.refresh()
			continue
		}
		break
	}
	return nil
}

// load copies the module's headers and sections and decodes its .pdata and
// export tables.
func (s *moduleSet) load(m *module) {
	m.loaded = true
	m.image = make([]byte, m.size)
	if s.t.read(m.base, m.image[:min(4096, len(m.image))]) == 0 {
		return
	}
	pe, ok := parsePE(m.image)
	if !ok {
		return
	}
	// The loader writes the load address into the mapped header; the
	// symbolizer wants addresses at the base the file was linked for.
	m.preferred = pe.imageBase
	if m.main {
		if f, err := peFile.Open(m.path); err == nil {
			if oh, ok := f.OptionalHeader.(*peFile.OptionalHeader64); ok {
				m.preferred = oh.ImageBase
			}
			f.Close()
		}
	}
	for _, sec := range pe.sections {
		end := min(uint64(sec.va)+uint64(sec.size+4095)&^4095, m.size)
		if uint64(sec.va) < end {
			s.t.read(m.base+uint64(sec.va), m.image[sec.va:end])
		}
	}
	m.funcs = pe.functions(m.image)
	if !m.main {
		m.exports = pe.exportTable(m.image)
	}
}

func (s *moduleSet) find(addr uint64) (uint64, runtimeFunction, bool, bool) {
	m := s.at(addr)
	if m == nil {
		return 0, runtimeFunction{}, false, false
	}
	rva := uint32(addr - m.base)
	i := sort.Search(len(m.funcs), func(i int) bool { return m.funcs[i].end > rva })
	if i < len(m.funcs) && m.funcs[i].begin <= rva {
		return m.base, m.funcs[i], true, true
	}
	return m.base, runtimeFunction{}, false, true
}

func (s *moduleSet) code(addr uint64, n int) []byte {
	m := s.at(addr)
	if m == nil || addr+uint64(n) > m.base+m.size {
		return nil
	}
	return m.image[addr-m.base : addr-m.base+uint64(n)]
}

func (s *moduleSet) describe(addr uint64) (uint64, bool, frame) {
	m := s.at(addr)
	switch {
	case m == nil:
		return 0, false, frame{fn: fmt.Sprintf("?%#x", addr)}
	case m.main:
		return addr - m.base + m.preferred, true, frame{}
	}
	if name := exportName(m.exports, uint32(addr-m.base)); name != "" {
		return 0, false, frame{fn: m.name + "!" + name}
	}
	return 0, false, frame{fn: m.name}
}

// waiting reports a system call that blocks the thread: an ntdll stub whose
// name says it waits (NtWaitForSingleObject, ZwWaitForAlertByThreadId,
// NtDelayExecution, NtRemoveIoCompletion, ...).
func (s *moduleSet) waiting(addr uint64) bool {
	m := s.at(addr)
	if m == nil || m.main || m.name != "ntdll.dll" {
		return false
	}
	name := exportName(m.exports, uint32(addr-m.base))
	if !strings.HasPrefix(name, "Nt") && !strings.HasPrefix(name, "Zw") {
		return false
	}
	for _, verb := range []string{"Wait", "Delay", "RemoveIoCompletion", "ReplyWaitReceive"} {
		if strings.Contains(name, verb) {
			return true
		}
	}
	return false
}

// pacer spaces ticks with a high-resolution waitable timer: Go's ticker on
// Windows runs far below 1 kHz under load. Ticks keep to a fixed schedule;
// one that runs late is not made up.
type pacer struct {
	timer  syscall.Handle
	period time.Duration
	next   time.Time
}

func newPacer(period time.Duration) *pacer {
	const highResolution, allAccess = 0x2, 0x1F0003
	h, _, _ := procCreateWaitableTimer.Call(0, 0, highResolution, allAccess)
	return &pacer{timer: syscall.Handle(h), period: period, next: time.Now()}
}

func (p *pacer) wait() {
	p.next = p.next.Add(p.period)
	d := time.Until(p.next)
	if d <= 0 {
		p.next = time.Now()
		return
	}
	if p.timer == 0 {
		time.Sleep(d)
		return
	}
	due := -int64(d / 100) // relative, in 100 ns units
	procSetWaitableTimer.Call(uintptr(p.timer), uintptr(unsafe.Pointer(&due)), 0, 0, 0, 0)
	syscall.WaitForSingleObject(p.timer, syscall.INFINITE)
}

func (p *pacer) close() {
	if p.timer != 0 {
		syscall.CloseHandle(p.timer)
	}
}

// raisePriority makes the calling OS thread time-critical, so ticks keep
// their rate while the target saturates the machine.
func raisePriority() {
	runtime.LockOSThread()
	h, _, _ := procGetCurrentThread.Call()
	procSetThreadPriority.Call(h, threadPriorityTimeCritic)
}
