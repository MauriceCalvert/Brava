package ir

import (
	"fmt"
	"regexp"
	"strings"

	"bravac/lower/facts"
)

// Type-based alias information (docs/spec/design/llvm_facts_design.md 3.4, step F7). A Box
// value is a 16-byte header (descriptor at -16, count at -8) and the
// payload behind it (L4). The tree has one root and two sibling scalar
// types, header and payload: a header access and a payload access never
// overlap, so LLVM may keep a field read across a count update. Every
// other access carries no tag and may alias anything: the header's
// initialisation, a covering bulk copy, an element of a collection's
// data, and every access of the runtime unit (R1's raw memory).
//
// F7b (3.4a, fact L6) adds two types under payload: seq, a seq's own
// words (length @0, capacity and slot tag @8, data @16), and slot, an
// element slot behind its data pointer.
//
// The validator checks each tag against the address it sits on, read
// from the line that defines the address in the same function:
//   - a header tag on an access through `getelementptr i8, ptr %v, i64 -8`
//     or `-16` (a header word; the interior header of an inline block
//     is such a word too);
//   - a payload tag on a first-class access through
//     `getelementptr %T, ptr %v, i32 0, i32 N`, a field of a payload
//     layout (a named struct holds no header: frame and inline blocks put
//     the header before it);
//   - a seq tag on an i64 or ptr access through
//     `getelementptr i8, ptr %v, i64 0|8|16`;
//   - a slot tag on an iN access through `getelementptr iN, ptr %d,
//     i64 <index>`;
//   - header and payload tags rest on L4, seq and slot tags on L6;
//   - no tag in the runtime unit.

// The two regions a tag names.
const (
	TbaaHeader  = "header"
	TbaaPayload = "payload"
	TbaaSeq     = "seq"  // under payload (F7b)
	TbaaSlot    = "slot" // under payload (F7b)
)

// tbaaRegions are the regions, in the order the validator looks them up.
var tbaaRegions = []string{TbaaHeader, TbaaPayload, TbaaSeq, TbaaSlot}

// TbaaTag is the module's access tag of region (TbaaHeader or
// TbaaPayload), registered with the tree on first use.
func (m *Module) TbaaTag(region string) string {
	ty := m.tbaaType(region)
	return m.Meta.Keyed("tbaa.tag."+region, func(string) string {
		return fmt.Sprintf("!{%s, %s, i64 0}", ty, ty)
	})
}

// tbaaType is the type node of region: header and payload under the
// root, seq and slot under payload.
func (m *Module) tbaaType(region string) string {
	var parent string
	switch region {
	case TbaaHeader, TbaaPayload:
		parent = m.Meta.Keyed("tbaa.root", func(string) string { return `!{!"Brava TBAA"}` })
	case TbaaSeq, TbaaSlot:
		parent = m.tbaaType(TbaaPayload)
	default:
		panic("ir: no TBAA region " + region)
	}
	return m.Meta.Keyed("tbaa.type."+region, func(string) string {
		return fmt.Sprintf(`!{!"%s", %s, i64 0}`, region, parent)
	})
}

// FirstClass reports whether ty is a type a payload tag may stand on (a
// scalar or pointer the validator sizes; not an aggregate).
func FirstClass(ty string) bool { return abiAlign(ty) > 0 }

// tbaaRegion is the region whose access tag is ref, "" for none.
func (m *Module) tbaaRegion(ref string) string {
	for _, r := range tbaaRegions {
		if t, ok := m.Meta.Lookup("tbaa.tag." + r); ok && t == ref {
			return r
		}
	}
	return ""
}

var (
	vDef        = regexp.MustCompile(`^\s*(%[-\w.$]+)\s*=\s*(.*)$`)
	vHeaderAddr = regexp.MustCompile(`^getelementptr (?:inbounds )?i8, ptr %[-\w.$]+, i64 -(?:8|16)$`)
	vSeqAddr    = regexp.MustCompile(`^getelementptr (?:inbounds )?i8, ptr %[-\w.$]+, i64 (?:0|8|16)$`)
	vSlotAddr   = regexp.MustCompile(`^getelementptr (?:inbounds )?(i8|i16|i32|i64), ptr %[-\w.$]+, i64 \S+$`)
	vFieldAddr  = regexp.MustCompile(`^getelementptr (?:inbounds )?%[-\w.$"]+, ptr %[-\w.$]+, i32 0, i32 \d+$`)
	vRMWAddr    = regexp.MustCompile(`^(?:atomicrmw(?:\s+volatile)?\s+\w+|cmpxchg(?:\s+weak)?(?:\s+volatile)?)\s+ptr\s+(%[-\w.$]+),`)
)

// tbaaDefs maps each register a function's lines define to the
// instruction text that defines it (promise references spelled).
func tbaaDefs(defs map[string]string, line string) {
	code := strings.TrimSpace(Plain(line))
	if i := strings.Index(code, " ; "); i >= 0 {
		code = code[:i]
	}
	if mm := vDef.FindStringSubmatch(code); mm != nil {
		defs[mm[1]] = strings.TrimSpace(mm[2])
	}
}

// tbaaAddress is the address an access line reads or writes, "" when the
// line is no access.
func tbaaAddress(code string) string {
	if p := accessPointer(code); p != "" {
		return p
	}
	c := code
	if mm := vDef.FindStringSubmatch(c); mm != nil {
		c = mm[2]
	}
	if mm := vRMWAddr.FindStringSubmatch(strings.TrimSpace(c)); mm != nil {
		return mm[1]
	}
	return ""
}

// validateTbaa checks the tags a line carries; defs holds the function's
// defining lines (tbaaDefs).
func (m *Module) validateTbaa(line string, defs map[string]string) error {
	for _, r := range Refs(line) {
		if !strings.HasPrefix(r.Text, "!tbaa ") {
			continue
		}
		if m.Runtime {
			return fmt.Errorf("!tbaa in the runtime unit, whose raw accesses carry none")
		}
		region := m.tbaaRegion(strings.TrimPrefix(r.Text, "!tbaa "))
		if region == "" {
			return fmt.Errorf("%s names no access tag of the module", r.Text)
		}
		code := strings.TrimSpace(Plain(line))
		if i := strings.Index(code, " ; "); i >= 0 {
			code = code[:i]
		}
		mm := vAccess.FindStringSubmatch(code)
		if mm == nil {
			return fmt.Errorf("!tbaa off a load, store, atomicrmw or cmpxchg")
		}
		addr := tbaaAddress(code)
		def := defs[addr]
		want := facts.L4
		if region == TbaaSeq || region == TbaaSlot {
			want = facts.L6
		}
		if r.Why != want {
			return fmt.Errorf("a %s tag resting on %s, not %s", region, r.Why, want)
		}
		ty := accessType(mm[1], mm[2])
		switch region {
		case TbaaHeader:
			if !vHeaderAddr.MatchString(def) {
				return fmt.Errorf("a header tag on %s, which is no header word (%q)", addr, def)
			}
		case TbaaPayload:
			if !vFieldAddr.MatchString(def) {
				return fmt.Errorf("a payload tag on %s, which is no field of a payload layout (%q)", addr, def)
			}
			if abiAlign(ty) == 0 {
				return fmt.Errorf("a payload tag on an access of no first-class type")
			}
		case TbaaSeq:
			if !vSeqAddr.MatchString(def) {
				return fmt.Errorf("a seq tag on %s, which is no word of a seq (%q)", addr, def)
			}
			if ty != "i64" && ty != "ptr" {
				return fmt.Errorf("a seq tag on an access of %s, not a word", ty)
			}
		case TbaaSlot:
			sm := vSlotAddr.FindStringSubmatch(def)
			if sm == nil {
				return fmt.Errorf("a slot tag on %s, which is no slot of a data block (%q)", addr, def)
			}
			if ty != sm[1] {
				return fmt.Errorf("a slot tag on an access of %s through a slot of %s", ty, sm[1])
			}
		}
	}
	return nil
}
