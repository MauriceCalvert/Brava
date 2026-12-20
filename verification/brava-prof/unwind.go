package main

// The x64 Windows unwinder: from a thread's registers and a copy of its
// stack, recover the chain of return addresses using the unwind data every
// module carries (.pdata RUNTIME_FUNCTION entries and their UNWIND_INFO).
// Brava's Windows code keeps no frame pointer, so this is the only exact
// way to its callers. The algorithm is the one the Windows x64 ABI
// specifies: inside an epilog, emulate the epilog's remaining instructions;
// otherwise undo the prolog's operations (only those already executed when
// the address is inside the prolog), then pop the return address.

import "encoding/binary"

// Unwind-code register numbering (also the order of CONTEXT's Rax..R15).
const (
	regRBP = 5
	regRSP = 4
)

// registers holds the sixteen integer registers in unwind-code order.
type registers [16]uint64

// runtimeFunction is one .pdata entry: a function's code range and the
// location of its UNWIND_INFO, all relative to the module base.
type runtimeFunction struct{ begin, end, info uint32 }

// codeImage resolves addresses to the module code around them.
type codeImage interface {
	// find reports whether addr lies in a known module; if a .pdata entry
	// covers it, hasFn is set and fn is that entry. base is the module's
	// load address.
	find(addr uint64) (base uint64, fn runtimeFunction, hasFn, known bool)
	// code returns n bytes of the module image at addr, or nil.
	code(addr uint64, n int) []byte
}

// stackReader reads the copied stack.
type stackReader interface {
	read64(addr uint64) (uint64, bool)
}

// unwindStack appends the thread's frames to out, innermost first: rip, then
// each caller's return address. It stops at the outermost frame, an address
// outside every module, or max frames. truncated reports a walk cut short
// by an unreadable stack slot or the depth limit, not by the stack's end.
func unwindStack(img codeImage, st stackReader, rip uint64, r registers, max int, out []uint64) (frames []uint64, truncated bool) {
	out = append(out[:0], rip)
	for {
		if len(out) >= max {
			return out, true
		}
		before := r[regRSP]
		next, ok := unwindFrame(img, st, rip, &r)
		if !ok {
			return out, true
		}
		if next == 0 || r[regRSP] <= before {
			return out, false
		}
		if _, _, _, known := img.find(next); !known {
			return out, false
		}
		out = append(out, next)
		rip = next
	}
}

// unwindFrame undoes the frame of the function executing at rip and returns
// the caller's return address, updating r (rsp and the nonvolatile
// registers) to the caller's values.
func unwindFrame(img codeImage, st stackReader, rip uint64, r *registers) (uint64, bool) {
	base, fn, hasFn, known := img.find(rip)
	if !known {
		return 0, false
	}
	if !hasFn {
		// A leaf function: no prolog, the return address is on top.
		return popReturn(st, r)
	}
	offset := uint32(rip-base) - fn.begin
	info, ok := readUnwindInfo(img, base+uint64(fn.info))
	if !ok {
		return 0, false
	}
	if offset >= uint32(info.prolog) {
		if ret, ok, matched := emulateEpilog(img, st, rip, base, fn, r); matched {
			return ret, ok
		}
	}
	primary := true
	for {
		for i := 0; i < info.count; {
			op, opInfo, at := info.op(i)
			n := codeSlots(op, opInfo)
			if i+n > info.count {
				return 0, false
			}
			if !primary || offset >= uint32(info.prolog) || uint32(at) <= offset {
				ret, done, ok := applyCode(st, r, info, i, op, opInfo)
				if !ok {
					return 0, false
				}
				if done {
					return ret, true
				}
			}
			i += n
		}
		if info.flags&unwFlagChainInfo == 0 {
			break
		}
		chained := img.code(info.addr+4+uint64(2*((info.count+1)&^1)), 12)
		if chained == nil {
			return 0, false
		}
		fn = runtimeFunction{le32(chained), le32(chained[4:]), le32(chained[8:])}
		if info, ok = readUnwindInfo(img, base+uint64(fn.info)); !ok {
			return 0, false
		}
		primary = false
	}
	return popReturn(st, r)
}

const unwFlagChainInfo = 0x4

// unwindInfo is a decoded UNWIND_INFO header and its code slots.
type unwindInfo struct {
	addr        uint64
	flags       byte
	prolog      byte
	count       int
	frameReg    int
	frameOffset uint64
	codes       []byte
}

func readUnwindInfo(img codeImage, addr uint64) (unwindInfo, bool) {
	hdr := img.code(addr, 4)
	if hdr == nil || hdr[0]&7 == 0 || hdr[0]&7 > 2 {
		return unwindInfo{}, false
	}
	info := unwindInfo{
		addr:        addr,
		flags:       hdr[0] >> 3,
		prolog:      hdr[1],
		count:       int(hdr[2]),
		frameReg:    int(hdr[3] & 15),
		frameOffset: uint64(hdr[3]>>4) * 16,
	}
	if info.codes = img.code(addr+4, 2*info.count); info.codes == nil && info.count > 0 {
		return unwindInfo{}, false
	}
	return info, true
}

// op decodes code slot i: the operation, its info nibble and the prolog
// offset at which it took effect.
func (u unwindInfo) op(i int) (op, opInfo byte, at byte) {
	return u.codes[2*i+1] & 15, u.codes[2*i+1] >> 4, u.codes[2*i]
}

// slot16 and slot32 read the operand slots that follow code slot i.
func (u unwindInfo) slot16(i int) uint64 {
	return uint64(binary.LittleEndian.Uint16(u.codes[2*(i+1):]))
}
func (u unwindInfo) slot32(i int) uint64 {
	return uint64(binary.LittleEndian.Uint32(u.codes[2*(i+1):]))
}

// Unwind operations (UNWIND_CODE.UnwindOp).
const (
	uwopPushNonvol    = 0
	uwopAllocLarge    = 1
	uwopAllocSmall    = 2
	uwopSetFPReg      = 3
	uwopSaveNonvol    = 4
	uwopSaveNonvolFar = 5
	uwopSaveXMM128    = 8
	uwopSaveXMM128Far = 9
	uwopPushMachframe = 10
)

// codeSlots is the number of 16-bit slots an operation occupies.
func codeSlots(op, opInfo byte) int {
	switch op {
	case uwopAllocLarge:
		if opInfo == 0 {
			return 2
		}
		return 3
	case uwopSaveNonvol, 6, uwopSaveXMM128:
		return 2
	case uwopSaveNonvolFar, 7, uwopSaveXMM128Far:
		return 3
	}
	return 1
}

// applyCode undoes one prolog operation. done reports a machine frame,
// which gives the return address itself.
func applyCode(st stackReader, r *registers, info unwindInfo, i int, op, opInfo byte) (ret uint64, done, ok bool) {
	switch op {
	case uwopPushNonvol:
		v, ok := st.read64(r[regRSP])
		if !ok {
			return 0, false, false
		}
		r[opInfo] = v
		r[regRSP] += 8
	case uwopAllocLarge:
		if opInfo == 0 {
			r[regRSP] += info.slot16(i) * 8
		} else {
			r[regRSP] += info.slot32(i)
		}
	case uwopAllocSmall:
		r[regRSP] += uint64(opInfo)*8 + 8
	case uwopSetFPReg:
		r[regRSP] = r[info.frameReg] - info.frameOffset
	case uwopSaveNonvol, uwopSaveNonvolFar:
		at := info.slot16(i) * 8
		if op == uwopSaveNonvolFar {
			at = info.slot32(i)
		}
		v, ok := st.read64(r[regRSP] + at)
		if !ok {
			return 0, false, false
		}
		r[opInfo] = v
	case uwopPushMachframe:
		frame := r[regRSP]
		if opInfo == 1 {
			frame += 8 // an error code was pushed too
		}
		ret, ok1 := st.read64(frame)
		rsp, ok2 := st.read64(frame + 24)
		if !ok1 || !ok2 {
			return 0, false, false
		}
		r[regRSP] = rsp
		return ret, true, true
	}
	return 0, false, true
}

// popReturn pops the return address.
func popReturn(st stackReader, r *registers) (uint64, bool) {
	ret, ok := st.read64(r[regRSP])
	if !ok {
		return 0, false
	}
	r[regRSP] += 8
	return ret, true
}

// emulateEpilog recognises an epilog at rip (an optional stack release,
// nonvolatile pops, then ret or a tail jump out of the function) and, when it
// is one, executes the rest of it. matched reports an epilog.
func emulateEpilog(img codeImage, st stackReader, rip, base uint64, fn runtimeFunction, r *registers) (ret uint64, ok, matched bool) {
	b := img.code(rip, 32)
	if b == nil {
		return 0, false, false
	}
	regs := *r
	i := 0
	switch {
	case has(b, 0x48, 0x83, 0xC4): // add rsp, imm8
		regs[regRSP] += uint64(int64(int8(b[3])))
		i = 4
	case has(b, 0x48, 0x81, 0xC4): // add rsp, imm32
		regs[regRSP] += uint64(int64(int32(le32(b[3:]))))
		i = 7
	case has(b, 0x48, 0x8D, 0x65): // lea rsp, [rbp+disp8]
		regs[regRSP] = regs[regRBP] + uint64(int64(int8(b[3])))
		i = 4
	case has(b, 0x48, 0x8D, 0xA5): // lea rsp, [rbp+disp32]
		regs[regRSP] = regs[regRBP] + uint64(int64(int32(le32(b[3:]))))
		i = 7
	}
	var pops []int
	for i < len(b) {
		switch {
		case b[i] >= 0x58 && b[i] <= 0x5F:
			pops = append(pops, int(b[i]-0x58))
			i++
			continue
		case b[i] == 0x41 && i+1 < len(b) && b[i+1] >= 0x58 && b[i+1] <= 0x5F:
			pops = append(pops, 8+int(b[i+1]-0x58))
			i += 2
			continue
		}
		break
	}
	if i+5 > len(b) {
		return 0, false, false
	}
	switch {
	case b[i] == 0xC3, b[i] == 0xC2, b[i] == 0xF3 && b[i+1] == 0xC3:
	case b[i] == 0xE9: // jmp rel32: a tail call when it leaves the function
		if !leaves(rip+uint64(i)+5+uint64(int64(int32(le32(b[i+1:])))), base, fn) {
			return 0, false, false
		}
	case b[i] == 0xEB:
		if !leaves(rip+uint64(i)+2+uint64(int64(int8(b[i+1]))), base, fn) {
			return 0, false, false
		}
	case b[i] == 0x48 && b[i+1] == 0xFF && (b[i+2]>>3)&7 == 4, b[i] == 0xFF && (b[i+1]>>3)&7 == 4:
		// jmp through memory or a register: only ever a tail call here
	default:
		return 0, false, false
	}
	for _, reg := range pops {
		v, ok := st.read64(regs[regRSP])
		if !ok {
			return 0, false, true
		}
		regs[reg] = v
		regs[regRSP] += 8
	}
	ret, ok = popReturn(st, &regs)
	*r = regs
	return ret, ok, true
}

func leaves(target, base uint64, fn runtimeFunction) bool {
	return target < base+uint64(fn.begin) || target >= base+uint64(fn.end)
}

func has(b []byte, prefix ...byte) bool {
	if len(b) < len(prefix) {
		return false
	}
	for i, p := range prefix {
		if b[i] != p {
			return false
		}
	}
	return true
}

func le32(b []byte) uint32 { return binary.LittleEndian.Uint32(b) }
