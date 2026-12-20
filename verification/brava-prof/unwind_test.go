package main

import "testing"

// fakeImage is one module at base holding the given functions and bytes.
type fakeImage struct {
	base  uint64
	bytes []byte
	funcs []runtimeFunction
}

func (f *fakeImage) find(addr uint64) (uint64, runtimeFunction, bool, bool) {
	if addr < f.base || addr >= f.base+uint64(len(f.bytes)) {
		return 0, runtimeFunction{}, false, false
	}
	rva := uint32(addr - f.base)
	for _, fn := range f.funcs {
		if rva >= fn.begin && rva < fn.end {
			return f.base, fn, true, true
		}
	}
	return f.base, runtimeFunction{}, false, true
}

func (f *fakeImage) code(addr uint64, n int) []byte {
	rva := addr - f.base
	if addr < f.base || rva+uint64(n) > uint64(len(f.bytes)) {
		return nil
	}
	return f.bytes[rva : rva+uint64(n)]
}

type fakeStack struct {
	lo    uint64
	words []uint64
}

func (s fakeStack) read64(addr uint64) (uint64, bool) {
	if addr < s.lo || (addr-s.lo)%8 != 0 || (addr-s.lo)/8 >= uint64(len(s.words)) {
		return 0, false
	}
	return s.words[(addr-s.lo)/8], true
}

// A function `f` at rva 0x100:
//
//	0x100 push rbx          (1 byte)
//	0x101 sub rsp, 0x20     (4 bytes; prolog size 5)
//	0x105 ... body ...
//	0x110 add rsp, 0x20
//	0x114 pop rbx
//	0x115 ret
//
// called from rva 0x400, a leaf-less "caller" area with no .pdata (a leaf).
func testModule() *fakeImage {
	const base = 0x140000000
	img := &fakeImage{base: base, bytes: make([]byte, 0x1000)}
	copy(img.bytes[0x100:], []byte{0x53, 0x48, 0x83, 0xEC, 0x20})
	copy(img.bytes[0x110:], []byte{0x48, 0x83, 0xC4, 0x20, 0x5B, 0xC3})
	// UNWIND_INFO at 0x800: version 1, prolog 5, two codes, no frame register.
	copy(img.bytes[0x800:], []byte{0x01, 0x05, 0x02, 0x00,
		0x05, byte(uwopAllocSmall) | 3<<4, // at 5: alloc 0x20 (3*8+8)
		0x01, byte(uwopPushNonvol) | 3<<4, // at 1: push rbx
	})
	img.funcs = []runtimeFunction{{0x100, 0x120, 0x800}}
	return img
}

func TestUnwindBodyPrologAndEpilog(t *testing.T) {
	img := testModule()
	const caller = 0x140000400
	const top = 0x10000 // the caller's rsp after the return address is popped
	// Frame inside f's body: [rsp..rsp+0x20) locals, saved rbx, return address.
	stack := fakeStack{lo: top - 0x30, words: make([]uint64, 8)}
	stack.words[4] = 0xB0B // saved rbx at rsp+0x20
	stack.words[5] = caller
	cases := []struct {
		name string
		rip  uint64
		rsp  uint64
	}{
		{"body", img.base + 0x108, top - 0x30},
		{"prolog after push", img.base + 0x101, top - 0x10},
		{"epilog before add", img.base + 0x110, top - 0x30},
		{"epilog at pop", img.base + 0x114, top - 0x10},
		{"epilog at ret", img.base + 0x115, top - 0x8},
	}
	for _, c := range cases {
		var r registers
		r[regRSP] = c.rsp
		r[3] = 0xFFFF // rbx as f left it
		ret, ok := unwindFrame(img, stack, c.rip, &r)
		if !ok || ret != caller {
			t.Fatalf("%s: return %#x ok=%v, want %#x", c.name, ret, ok, uint64(caller))
		}
		if r[regRSP] != top {
			t.Errorf("%s: rsp %#x, want %#x", c.name, r[regRSP], uint64(top))
		}
		if c.name != "epilog at ret" && r[3] != 0xB0B {
			t.Errorf("%s: rbx %#x, want the saved 0xB0B", c.name, r[3])
		}
	}
}

func TestUnwindLeafAndChain(t *testing.T) {
	img := testModule()
	// A leaf at 0x300 (no .pdata) called from f's body at 0x10A.
	stack := fakeStack{lo: 0x1000, words: []uint64{img.base + 0x10A, 0, 0, 0, 0, 0xB0B, 0x140000400, 0}}
	var r registers
	r[regRSP] = 0x1000
	frames, truncated := unwindStack(img, stack, img.base+0x300, r, 16, nil)
	// leaf, f, then the caller area: a leaf whose return slot holds 0, the end.
	if len(frames) != 3 || frames[1] != img.base+0x10A || frames[2] != 0x140000400 || truncated {
		t.Fatalf("frames %#x truncated %v", frames, truncated)
	}
}

func TestUnwindFramePointer(t *testing.T) {
	// g at 0x200: push rbp; sub rsp, 0x40; lea rbp, [rsp+0x20] (frame register
	// rbp at offset 0x20); the body may move rsp (an alloca), unwinding goes
	// through rbp.
	img := testModule()
	copy(img.bytes[0x880:], []byte{0x01, 0x0A, 0x03, byte(regRBP) | 2<<4,
		0x0A, byte(uwopSetFPReg),
		0x05, byte(uwopAllocSmall) | 7<<4, // 0x40
		0x01, byte(uwopPushNonvol) | regRBP<<4,
	})
	img.funcs = append(img.funcs, runtimeFunction{0x200, 0x260, 0x880})
	const top = 0x20000
	frameBase := uint64(top - 0x50) // rsp after the prolog
	stack := fakeStack{lo: frameBase - 0x100, words: make([]uint64, 0x100/8+10)}
	at := func(a uint64) *uint64 { return &stack.words[(a-stack.lo)/8] }
	*at(frameBase + 0x40) = 0x7777      // saved rbp
	*at(frameBase + 0x48) = 0x140000400 // return address
	var r registers
	r[regRSP] = frameBase - 0x80 // the body pushed a dynamic area
	r[regRBP] = frameBase + 0x20
	ret, ok := unwindFrame(img, stack, img.base+0x230, &r)
	if !ok || ret != 0x140000400 || r[regRSP] != top || r[regRBP] != 0x7777 {
		t.Fatalf("ret %#x ok %v rsp %#x rbp %#x", ret, ok, r[regRSP], r[regRBP])
	}
}

func TestDemangle(t *testing.T) {
	for in, want := range map[string]string{
		"brava_Drawing_draw_shape":            "Drawing.draw_shape",
		"brava_rt_seq_concat.nr":              "Runtime.seq_concat",
		"rcoll_seq_free_typed__T_Byte.nr":     "RuntimeCollections.seq_free_typed[Byte]",
		"brava_held_release.27":               "held_release",
		"brava_Image_blend$own":               "Image.blend",
		"brava_coord":                         "coord",
		"brava_ext_QueryInformationJobObject": "extern QueryInformationJobObject",
		"brava_DisplayWire_input_message":     "DisplayWire.input_message",
	} {
		if got := demangle(in); got != want {
			t.Errorf("demangle(%q) = %q, want %q", in, got, want)
		}
	}
}
