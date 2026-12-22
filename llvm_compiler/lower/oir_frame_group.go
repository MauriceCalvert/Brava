package lower

import (
	"fmt"
	"slices"
	"strings"

	"bravac/check"
	"bravac/oir"
	"bravac/parse"
	"bravac/scan"
)

// OIR frame groups (R12, P12's escape analysis; the old lowering's frame
// groups, which P5 did not carry): a group value constructed in a function
// and only read there â€” its fields read, then dropped â€” lives in the frame
// instead of the Store. Its block is the Store's uniform header with the
// immortal count followed by the group (`{ [2 x i64], %T }`, the value at
// +16), allocated once in the entry; each construction writes its fields
// there. Nothing else ever holds it: the OIR copies it nowhere, no
// instruction consumes it, no call receives it (a callee may keep what it
// is given), no terminator returns it. Its drops are skipped (the block is
// never freed) and its slot owns no reference (W3).
//
// What is carried: a group of scalar fields (no field holds a reference,
// so the drop the frame skips would release nothing), defined once by its
// construction or a copy with changes (`G(from t, f = e)`), every other
// use a field read (`v.f`), the template of a copy with changes, a move or
// copy into a variable carried the same way (one block: a copy of a frame
// group shares it, no dup) or a drop.

// frameGroups picks the function's frame groups (e.fgroup).
func (e *oirEmitter) frameGroups() {
	defs := map[int]int{}
	moved := map[int][]int{} // a variable's moves into others
	movedFrom := map[int]int{}
	ctor := map[int]*oir.Instr{}
	bad := map[int]bool{}
	for bi, b := range e.f.Blocks {
		if !e.reach[bi] {
			continue
		}
		for _, in := range b.Instrs {
			for _, t := range in.T {
				defs[t]++
				if in.Op == oir.IOp && len(in.T) == 1 && (in.Class == oir.CNew || in.Class == oir.CUpdate && in.What == "copy-with-changes") {
					ctor[t] = in
				}
			}
			if (in.Op == oir.IMove || in.Op == oir.ICopy) && len(in.T) == 1 && len(in.Args) == 1 {
				moved[in.Args[0].V] = append(moved[in.Args[0].V], in.T[0])
				movedFrom[in.T[0]] = in.Args[0].V
				continue
			}
			for i, a := range in.Args {
				switch {
				case in.Op == oir.IDrop:
				case in.Op == oir.IOp && in.Class == oir.CGet && a.M == oir.Val && strings.HasPrefix(in.What, "field:") && len(in.Args) == 1:
				case in.Op == oir.IOp && in.Class == oir.CPrim && in.What == "binary" && isGroupEquality(in):
					// `a == b` / `a /= b` of two groups: the fields are read
					// by the equality, nothing is kept
				case in.Op == oir.IOp && in.Class == oir.CUpdate && in.What == "copy-with-changes" && i == 0:
					// the template of `G(from t, ...)`: its fields read
					// into the new value, then its drop (skipped)
				default:
					bad[a.V] = true
				}
			}
		}
		switch t := b.Term; t.Tag {
		case oir.TPanic:
			bad[t.X] = true
		case oir.TRet:
			for _, x := range t.Xs {
				bad[x] = true
			}
		}
	}
	// the variables a construction's value reaches by moves alone (a
	// named local bound to it): each defined once, by that move
	var reach func(t int, out *[]int) bool
	reach = func(t int, out *[]int) bool {
		if defs[t] != 1 || bad[t] || e.frame[t] != nil || len(*out) > 8 {
			return false
		}
		if _, isParam := e.params[t]; isParam {
			return false
		}
		*out = append(*out, t)
		for _, u := range moved[t] {
			if movedFrom[u] != t || !reach(u, out) {
				return false
			}
		}
		return true
	}
	for t, in := range ctor {
		var vs []int
		if e.fgroup[t] != nil || !reach(t, &vs) {
			continue
		}
		taken := false
		for _, v := range vs {
			taken = taken || e.fgroup[v] != nil
		}
		if taken {
			continue // held by value already (inlineValues)
		}
		call, ok := in.Src.(*parse.CallExpr)
		ti := e.ti[t]
		if !ok || call.CtorTemplate || ti == nil || ti.Kind != check.TkGroup || check.IsHardwareRaw(ti) {
			continue
		}
		if e.l.debugMode && check.DebugRecordOwner(ti) {
			// A debugger replacement can turn a local alias into a new
			// heap owner. Keep the counted slot and its normal release.
			continue
		}
		gl, ok := e.l.layoutForTypeInfo(ti)
		if !ok || !gl.counted || len(gl.fieldTypes) == 0 {
			continue
		}
		scalar := true
		for fi, ft := range gl.fieldTypes {
			if ft == "ptr" && gl.inlineCap(fi) != 0 {
				continue // an inline field: its block lives in the group's own layout (holds nothing)
			}
			if ft == "ptr" || strings.HasPrefix(ft, "{") || strings.HasPrefix(ft, "%") || strings.HasPrefix(ft, "[") {
				scalar = false
			}
		}
		if !scalar {
			continue
		}
		if e.fgroup == nil {
			e.fgroup = map[int]*frameGroup{}
		}
		fg := &frameGroup{gl: gl}
		for _, v := range vs {
			e.fgroup[v] = fg
		}
	}
}

// frameGroup is a frame group's layout and its value's address in the
// block.
type frameGroup struct {
	gl    groupLayout
	value string
	inl   *inlineInfo // set for a variable held by value (oir_inline_value.go)
	opt   bool        // an `@T` held by value: its slot is the block's address or null (inline_value_opt.go)
}

// frameGroupBlocks allocates the frame groups' blocks in the entry, each
// with its immortal header (emitBody).
func (e *oirEmitter) frameGroupBlocks() {
	l := e.l
	// (the blocks in the order of their variables: a map's iteration order would
	// make the emitted code differ from one run to the next)
	ids := make([]int, 0, len(e.fgroup))
	for v := range e.fgroup {
		ids = append(ids, v)
	}
	slices.Sort(ids)
	for _, v := range ids {
		fg := e.fgroup[v]
		delete(e.counted, e.slot[v]) // the block owns no reference (W3)
		if fg.value != "" {
			continue // (one block for the construction and its moves)
		}
		var base, desc string
		if fg.inl != nil && fg.inl.un != nil {
			// a union (sub-step 7.6): the header, then a byte area as large as
			// its largest member's cell; the descriptor of its first member
			// stands for it (an immortal block is never released through it)
			un := fg.inl.un
			base = l.lyAllocaAlign(fmt.Sprintf("{ [2 x i64], [%d x i8] }", un.size), max(8, un.align))
			desc = l.variantDescriptor(un.members[0])
		} else {
			base = l.lyAlloca("{ [2 x i64], %" + fg.gl.typeName + " }")
			desc = l.objectDescriptor(fg.gl)
		}
		d := e.reg()
		e.emit("%s = ptrtoint ptr %s to i64", d, desc)
		l.emitImmortalHeader(base, d)
		fg.value = e.reg()
		e.emit("%s = getelementptr "+pInb+" i8, ptr %s, i64 16", fg.value, base)
		if fg.inl != nil {
			// a by-value variable's reference word starts empty
			l.storeNullRef(fg.inl, fg.value)
		}
	}
}

// isGroupEquality reports whether in is an `==` or `/=` (it reads both
// operands' fields and keeps neither).
func isGroupEquality(in *oir.Instr) bool {
	x, ok := in.Src.(*parse.BinaryExpr)
	return ok && (x.Op == scan.EQEQ || x.Op == scan.SLASHEQ)
}
