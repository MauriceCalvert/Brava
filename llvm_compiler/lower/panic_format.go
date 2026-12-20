package lower

import (
	"bravac/lower/ir"
	"fmt"

	"bravac/check"
)

// panicFmtEntry is one payload formatter to emit: the symbol and the
// payload type it formats.
type panicFmtEntry struct {
	name string
	ti   *check.TypeInfo
	lty  string // the LLVM type of a scalar payload carried as bits; "" for a class or group
}

// scalarPayloadBits encodes a scalar payload value as the pointer-sized bits
// carried in the panic's payload slot: an integer or boolean widens to i64, a
// real keeps its bit pattern. ok is false for a value that has no such form
// (a wide integer).
func (l *lowerer) scalarPayloadBits(v value) (string, bool) {
	var wide string
	switch {
	case v.ty == "double":
		wide = l.b.FreshReg()
		l.b.Emit("%s = bitcast double %s to i64", wide, v.reg)
	case v.ty == "float":
		f64 := l.b.FreshReg()
		l.b.Emit("%s = fpext float %s to double", f64, v.reg)
		wide = l.b.FreshReg()
		l.b.Emit("%s = bitcast double %s to i64", wide, f64)
	case v.ty == "i1" || v.ty == "i8" || v.ty == "i16" || v.ty == "i32" || v.ty == "i64":
		wide = coerce(l.b, v, "i64")
	default:
		return "", false
	}
	bits := l.b.FreshReg()
	l.b.Emit("%s = inttoptr i64 %s to ptr", bits, wide)
	return bits, true
}

// widePayloadOffset is the offset of the 16-byte slot in a task's reserved
// panic block that holds a 128-bit payload (panic_info.brava, R-15-SINK-20).
const widePayloadOffset = 720

// payloadFromBits decodes a scalar payload carried as bits (scalarPayloadBits)
// into a value of LLVM type lty. A 128-bit payload is read from the reserved
// block slot whose address the payload carries.
func (l *lowerer) payloadFromBits(ptrReg, lty string) value {
	if lty == "i128" {
		r := l.b.FreshReg()
		l.b.EmitLoad(ir.Load{Dst: r, Ty: "i128", Addr: ptrReg, Align: pAl8})
		return value{reg: r, ty: "i128"}
	}
	wide := l.b.FreshReg()
	l.b.Emit("%s = ptrtoint ptr %s to i64", wide, ptrReg)
	switch lty {
	case "i64":
		return value{reg: wide, ty: "i64"}
	case "i1":
		r := l.b.FreshReg()
		l.b.Emit("%s = icmp ne i64 %s, 0", r, wide)
		return value{reg: r, ty: "i1"}
	case "double":
		r := l.b.FreshReg()
		l.b.Emit("%s = bitcast i64 %s to double", r, wide)
		return value{reg: r, ty: "double"}
	case "float":
		d := l.b.FreshReg()
		l.b.Emit("%s = bitcast i64 %s to double", d, wide)
		r := l.b.FreshReg()
		l.b.Emit("%s = fptrunc double %s to float", r, d)
		return value{reg: r, ty: "float"}
	}
	r := l.b.FreshReg()
	l.b.Emit("%s = trunc i64 %s to %s", r, wide, lty)
	return value{reg: r, ty: lty}
}

// panicFormatter returns the symbol of the internal formatter for a typed
// panic whose payload has type ti (a class or group value), or "" when the
// payload is formatted by the runtime's fallback (the type name). The
// formatter is `void (ptr value, ptr img)`: it writes into the reserved
// block's image buffer the text an f-string inserts (R-03-FSTR-2), with
// nothing allocated when the type's form is derived all the way down
// (imageInto, panic_image.go). The runtime calls it when delivery starts,
// never at the raise (R-15-SINK-20).
func (l *lowerer) panicFormatter(ti *check.TypeInfo, lty string) string {
	if ti == nil {
		return ""
	}
	var key string
	if lty != "" {
		// a scalar payload: formatted by its own type's form
		key = "S:" + lty + ":" + check.DisplayName(l.cr, ti)
	} else if ti.Kind != check.TkClass && ti.Kind != check.TkGroup {
		return ""
	} else {
		key = l.heldKey(ti)
	}
	if n, ok := l.panicFmtKeys[key]; ok {
		return n
	}
	if l.panicFmtKeys == nil {
		l.panicFmtKeys = map[string]string{}
	}
	name := fmt.Sprintf("@brava_panic_fmt.%d", len(l.panicFmts)+1)
	l.panicFmtKeys[key] = name
	l.panicFmts = append(l.panicFmts, panicFmtEntry{name: name, ti: ti, lty: lty})
	return name
}

// emitPanicFormatters emits the queued payload formatters: an
// image-writable payload is written in place; any other is formatted as an
// f-string formats it and its String copied in.
func (l *lowerer) emitPanicFormatters() {
	for _, e := range l.panicFmts {
		l.b.NewFunction("internal void "+e.name+"(ptr %v, ptr %img)", e.name)
		l.b.StartBlock("entry")
		in := value{reg: "%v", ty: "ptr"}
		if e.lty != "" {
			in = l.payloadFromBits("%v", e.lty)
		}
		if l.imageWritable(e.ti) {
			l.imageInto(e.ti, in, "%img")
		} else {
			l.ensureImageHelpers()
			s := l.formatValue(nil, e.ti, in)
			l.b.Emit("call void @brava_img_str(ptr %%img, ptr %s)", coerce(l.b, s, "ptr"))
			l.dropString(coerce(l.b, s, "ptr")) // (its text is copied in)
		}
		l.b.Emit("ret void")
	}
}
