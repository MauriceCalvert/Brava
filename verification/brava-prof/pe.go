package main

import (
	"encoding/binary"
	"sort"
)

// peImage is what the profiler needs from a mapped PE32+ image's headers.
type peImage struct {
	imageBase uint64
	sections  []peSection
	exception dataDir
	exports   dataDir
}

type peSection struct{ va, size uint32 }

type dataDir struct{ rva, size uint32 }

// parsePE reads the headers at the start of a mapped image.
func parsePE(img []byte) (peImage, bool) {
	var pe peImage
	u16 := func(at int) uint32 { return uint32(binary.LittleEndian.Uint16(img[at:])) }
	u32 := func(at int) uint32 { return binary.LittleEndian.Uint32(img[at:]) }
	if len(img) < 0x40 || img[0] != 'M' || img[1] != 'Z' {
		return pe, false
	}
	nt := int(u32(0x3C))
	if nt+24 > len(img) || u32(nt) != 0x4550 { // "PE\0\0"
		return pe, false
	}
	sections, optSize := int(u16(nt+6)), int(u16(nt+20))
	opt := nt + 24
	if opt+112 > len(img) || u16(opt) != 0x20B { // PE32+
		return pe, false
	}
	pe.imageBase = binary.LittleEndian.Uint64(img[opt+24:])
	dirs := int(u32(opt + 108))
	dir := func(i int) dataDir {
		if i >= dirs || opt+112+8*i+8 > len(img) {
			return dataDir{}
		}
		return dataDir{u32(opt + 112 + 8*i), u32(opt + 112 + 8*i + 4)}
	}
	pe.exports, pe.exception = dir(0), dir(3)
	at := opt + optSize
	for i := 0; i < sections && at+40 <= len(img); i, at = i+1, at+40 {
		pe.sections = append(pe.sections, peSection{va: u32(at + 12), size: u32(at + 8)})
	}
	return pe, true
}

// functions decodes the .pdata table, sorted by start address.
func (pe peImage) functions(img []byte) []runtimeFunction {
	d := pe.exception
	if d.rva == 0 || uint64(d.rva)+uint64(d.size) > uint64(len(img)) {
		return nil
	}
	n := int(d.size / 12)
	out := make([]runtimeFunction, 0, n)
	for i := 0; i < n; i++ {
		e := img[d.rva+uint32(12*i):]
		f := runtimeFunction{le32(e), le32(e[4:]), le32(e[8:])}
		if f.begin < f.end {
			out = append(out, f)
		}
	}
	sort.Slice(out, func(i, j int) bool { return out[i].begin < out[j].begin })
	return out
}

// exportTable lists the named exports by address (forwarders left out).
func (pe peImage) exportTable(img []byte) []export {
	d := pe.exports
	if d.rva == 0 || uint64(d.rva)+40 > uint64(len(img)) {
		return nil
	}
	dir := img[d.rva:]
	names, funcs, nameRVAs, ordinals := le32(dir[24:]), le32(dir[28:]), le32(dir[32:]), le32(dir[36:])
	inside := func(rva uint32, n uint32) bool { return uint64(rva)+uint64(n) <= uint64(len(img)) }
	if !inside(nameRVAs, 4*names) || !inside(ordinals, 2*names) {
		return nil
	}
	var out []export
	for i := uint32(0); i < names; i++ {
		ord := uint32(binary.LittleEndian.Uint16(img[ordinals+2*i:]))
		if !inside(funcs+4*ord, 4) {
			continue
		}
		rva := le32(img[funcs+4*ord:])
		if rva >= d.rva && rva < d.rva+d.size {
			continue // a forwarder string, not code
		}
		at := le32(img[nameRVAs+4*i:])
		end := at
		for end < uint32(len(img)) && img[end] != 0 {
			end++
		}
		if at < end {
			out = append(out, export{rva: rva, name: string(img[at:end])})
		}
	}
	sort.Slice(out, func(i, j int) bool { return out[i].rva < out[j].rva })
	return out
}
