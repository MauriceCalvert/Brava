package lower

import (
	"bravac/check"
	"bravac/oir"
)

// A `with` with a failure arm (R-15-WITH-33, #1932) receives an owning
// Result or optional in transit (R-15-WITH-26). The builder tests it
// (`with-ok`, or `exists` for an optional), moves its payload into the
// binding on success (`with-value`, consuming it), and reads the error
// for `when Err(name)` (`with-error`, borrowing it).
//
// An owning Result in transit has one reference: nothing may hold it
// (R-15-WITH-26). Its payload word moves into the binding, cleared in
// the box, and the box is given back. An owning optional of a
// Releasable is the object's pointer, null when absent.

// typeWithFail types the operations of a `with` failure split.
func (e *oirEmitter) typeWithFail(in *oir.Instr, set func(int, *check.TypeInfo)) {
	if len(in.Args) != 1 {
		e.refuse("with-fail-form")
	}
	src := e.ti[in.Args[0].V]
	switch in.What {
	case "with-ok":
		if !resultInst(src) {
			e.refuse("with-ok-%s", typeName(src))
		}
		set(in.T[0], boolTI)
	case "with-value":
		switch {
		case resultInst(src):
			set(in.T[0], src.Cases[0].Fields[0].Type)
		case src != nil && src.Kind == check.TkRef && src.Elem != nil:
			set(in.T[0], src.Elem)
		default:
			e.refuse("with-value-%s", typeName(src))
		}
	case "with-error":
		if !resultInst(src) {
			e.refuse("with-error-%s", typeName(src))
		}
		et := src.Cases[1].Fields[0].Type
		if plainIntegral(et) {
			et = integralTI
		}
		set(in.T[0], et)
	}
}

// withFail emits the operations of a `with` failure split.
func (e *oirEmitter) withFail(in *oir.Instr) {
	l := e.l
	x := in.Args[0].V
	src := e.ti[x]
	if src != nil && src.Kind == check.TkRef {
		if in.What != "with-value" || e.ll[x] != "ptr" {
			e.refuse("with-fail-optional-%s", in.What)
		}
		// the object's pointer, present here, moves into the binding
		e.store(in.T[0], e.load(x))
		e.clearSlot(x)
		return
	}
	if !resultInst(src) {
		e.refuse("with-fail-%s", typeName(src))
	}
	ok, okFound := l.resultVariant(src, 0) // the instance's layouts (inst_layout.go)
	bad, badFound := l.resultVariant(src, 1)
	if !okFound || !badFound {
		e.refuse("with-fail-layout")
	}
	box := e.load(x)
	switch in.What {
	case "with-ok":
		tag := l.unionTag(src, box.reg)
		r := e.reg()
		e.emit("%s = icmp eq i64 %s, %d", r, tag, ok.tag)
		e.store(in.T[0], value{reg: r, ty: "i1"})
	case "with-value", "with-error":
		vl := ok
		if in.What == "with-error" {
			vl = bad
		}
		t := in.T[0]
		fp := l.variantGEP(vl, box.reg, 0)
		w := l.loadPayload(vl, fp, 0, nil)
		v := value{reg: w, ty: vl.fieldTypes[0]}
		if e.ll[t] != v.ty {
			v = value{reg: coerce(l.b, v, e.ll[t]), ty: e.ll[t]}
		}
		if in.What == "with-value" {
			if l.chanEndSide(e.ti[t]) >= 0 {
				// The new owner keeps an end reference before giving up
				// the Result's reference, preserving the channel side.
				e.dup(v, e.ti[t])
			} else {
				// Transfer the linear payload and clear the Result's slot.
				e.emit("store %s zeroinitializer, ptr %s", vl.storeTy(0), fp)
			}
			e.drop(box, src)
		} else if !e.borrowed[t] {
			e.dup(v, e.ti[t])
		}
		e.store(t, v)
	}
}
