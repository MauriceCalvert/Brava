package lower

import (
	"bravac/check"
)

// The payload image written in place (R-15-SINK-20, R-14-NOALLOC-7).
//
// A typed panic's formatter is `void fmt(ptr value, ptr img)`: it writes the
// payload's image into img, the reserved block's image String (a List of
// code points, R-03-STRING-4, in interior storage: its seq { length,
// capacity, data } with room for IMAGE_CAP code points,
// Runtime/panic_info.brava), which the runtime empties before the call.
// For a payload type whose form is derived all the way down
// (check.ImageWritable) the formatter writes each piece straight into the
// List and allocates nothing; for any other (a declared `to_string`, a
// derived form over a collection) it formats the payload as an f-string
// does and copies the String in.
//
// Writing stops when the List is full (a code point is never cut), so a
// later piece cannot land after a gap.

// imageHelpers: brava_img_cp (one code point), brava_img_str (a String's
// code points), brava_img_put (n ASCII bytes, a byte per code point: the
// digits a number writer left) and brava_img_num (an integer or scaled
// decimal of up to 128 bits, k fractional digits, signed or unsigned,
// written as the decimal and wide formatters write it).
var imageHelpers = `define internal void @brava_img_cp(ptr %img, i64 %cp) {
entry:
  %len = load i64, ptr %img
  %capp = getelementptr ` + pInb + ` i8, ptr %img, i64 8
  %capw = load i64, ptr %capp
  %cap = and i64 %capw, 72057594037927935
  %room = icmp ult i64 %len, %cap
  br i1 %room, label %put, label %done
put:
  %dp = getelementptr ` + pInb + ` i8, ptr %img, i64 16
  %data = load ptr, ptr %dp
  %slot = getelementptr ` + pInb + ` i32, ptr %data, i64 %len
  %cp32 = trunc i64 %cp to i32
  store i32 %cp32, ptr %slot
  %n = add i64 %len, 1
  store i64 %n, ptr %img
  br label %done
done:
  ret void
}

define internal void @brava_img_put(ptr %img, ptr %src, i64 %n) {
entry:
  br label %loop
loop:
  %i = phi i64 [0, %entry], [%i1, %body]
  %more = icmp ult i64 %i, %n
  br i1 %more, label %body, label %done
body:
  %bp = getelementptr ` + pInb + ` i8, ptr %src, i64 %i
  %b = load i8, ptr %bp
  %c = zext i8 %b to i64
  call void @brava_img_cp(ptr %img, i64 %c)
  %i1 = add i64 %i, 1
  br label %loop
done:
  ret void
}

define internal void @brava_img_str(ptr %img, ptr %s) {
entry:
  %n = load i64, ptr %s
  %dp = getelementptr ` + pInb + ` i8, ptr %s, i64 16
  %data = load ptr, ptr %dp
  br label %loop
loop:
  %i = phi i64 [0, %entry], [%i1, %body]
  %more = icmp ult i64 %i, %n
  br i1 %more, label %body, label %done
body:
  %sp = getelementptr ` + pInb + ` i32, ptr %data, i64 %i
  %c32 = load i32, ptr %sp
  %c = zext i32 %c32 to i64
  call void @brava_img_cp(ptr %img, i64 %c)
  %i1 = add i64 %i, 1
  br label %loop
done:
  ret void
}

define internal void @brava_img_num(ptr %img, i128 %v, i64 %k, i1 %uns) {
entry:
  %buf = alloca [80 x i8]
  %lt = icmp slt i128 %v, 0
  %nuns = xor i1 %uns, true
  %neg = and i1 %lt, %nuns
  %nv = sub i128 0, %v
  %a = select i1 %neg, i128 %nv, i128 %v
  %pt = icmp ne i64 %k, 0
  br label %loop
loop:
  %n = phi i128 [%a, %entry], [%q, %cont]
  %i = phi i64 [80, %entry], [%i1, %cont]
  %cnt = phi i64 [0, %entry], [%cnt1, %cont]
  %atk = icmp eq i64 %cnt, %k
  %dot = and i1 %atk, %pt
  br i1 %dot, label %putdot, label %digit
putdot:
  %id = sub i64 %i, 1
  %pd = getelementptr [80 x i8], ptr %buf, i64 0, i64 %id
  store i8 46, ptr %pd
  br label %digit
digit:
  %ii = phi i64 [%i, %loop], [%id, %putdot]
  %q = udiv i128 %n, 10
  %d = urem i128 %n, 10
  %d8 = trunc i128 %d to i8
  %c = add i8 %d8, 48
  %i1 = sub i64 %ii, 1
  %p = getelementptr [80 x i8], ptr %buf, i64 0, i64 %i1
  store i8 %c, ptr %p
  %cnt1 = add i64 %cnt, 1
  br label %cont
cont:
  %more = icmp ne i128 %q, 0
  %short = icmp ule i64 %cnt1, %k
  %again = or i1 %more, %short
  br i1 %again, label %loop, label %sign
sign:
  %is = sub i64 %i1, 1
  %ps = getelementptr [80 x i8], ptr %buf, i64 0, i64 %is
  br i1 %neg, label %minus, label %done
minus:
  store i8 45, ptr %ps
  br label %done
done:
  %start = phi i64 [%i1, %sign], [%is, %minus]
  %sp = getelementptr [80 x i8], ptr %buf, i64 0, i64 %start
  %len = sub i64 80, %start
  call void @brava_img_put(ptr %img, ptr %sp, i64 %len)
  ret void
}`

// ensureImageHelpers adds imageHelpers to the module once.
func (l *lowerer) ensureImageHelpers() {
	for _, g := range l.b.Mod.Globals {
		if g == imageHelpers {
			return
		}
	}
	l.b.Mod.AddGlobal(imageHelpers)
}

// imageWritable is check.ImageWritable with the lowerer's own answer to
// "does this type declare `to_string`".
func (l *lowerer) imageWritable(ti *check.TypeInfo) bool {
	return check.ImageWritable(ti, func(t *check.TypeInfo) bool {
		if t.Kind == check.TkClass {
			return true
		}
		_, ok := l.declaredToString(t)
		return ok
	})
}

// imageInto writes the image of v, of the image-writable type ti
// (imageWritable), into img: the same text formatValue builds, piece by
// piece, with nothing allocated.
func (l *lowerer) imageInto(ti *check.TypeInfo, v value, img string) {
	l.ensureImageHelpers()
	putStr := func(s string) {
		l.b.Emit("call void @brava_img_str(ptr %s, ptr %s)", img, s)
	}
	switch {
	case isExactReal(ti):
		l.b.Emit("call void @brava_img_num(ptr %s, i128 %s, i64 %d, i1 0)", img, coerce(l.b, v, "i128"), int64(ti.DecScale))
	case ti.Kind == check.TkChar:
		l.b.Emit("call void @brava_img_cp(ptr %s, i64 %s)", img, coerce(l.b, v, "i64"))
	case ti.Kind == check.TkEnum:
		putStr(l.emitEnumImageSwitch(v, enumDisplayNames(ti, ti.EnumNames)).reg)
	case check.IsCodePointList(check.AsList(ti)):
		putStr(coerce(l.b, v, "ptr")) // a String: its code points
	case ti.Kind == check.TkBoolean:
		b := coerce(l.b, v, "i1")
		yes, no := l.staticString("TRUE").reg, l.staticString("FALSE").reg
		r := l.b.FreshReg()
		l.b.Emit("%s = select i1 %s, ptr %s, ptr %s", r, b, yes, no)
		putStr(r)
	case ti.Kind == check.TkGroup:
		l.groupImageInto(ti, v, img)
	case ti.Kind == check.TkReal:
		writer := "@brava_rt_real_write"
		if check.IsSingle(ti) {
			writer = "@brava_rt_real32_write"
		}
		buf := l.b.FreshReg()
		l.b.Emit("%s = alloca [128 x i8], align 8", buf)
		n := l.b.FreshReg()
		l.emitRTCallAssign(n, "i64 %s(double %s, ptr %s)", writer, coerce(l.b, v, "double"), buf)
		l.b.Emit("call void @brava_img_put(ptr %s, ptr %s, i64 %s)", img, buf, n)
	default:
		wide, uns := l.imageInteger(ti, v)
		flag := 0
		if uns {
			flag = 1
		}
		l.b.Emit("call void @brava_img_num(ptr %s, i128 %s, i64 0, i1 %d)", img, wide, flag)
	}
}

// imageInteger widens an integer value to i128 for brava_img_num, with its
// signedness, as toStringCall and formatValue read it: a value riding a
// pointer slot is unboxed, a narrow one extended by its type's sign, an
// unsigned word or wide range kept unsigned.
func (l *lowerer) imageInteger(ti *check.TypeInfo, v value) (string, bool) {
	if check.IsWide(ti) || v.ty == "i128" {
		return coerce(l.b, v, "i128"), check.IsWideUnsigned(ti) || l.regUnsigned(v.reg)
	}
	r := v.reg
	switch v.ty {
	case "ptr":
		r = coerce(l.b, v, "i64")
	case "i1", "i8", "i16", "i32":
		ext := "zext"
		if signedNarrowType(ti) {
			ext = "sext"
		}
		w := l.b.FreshReg()
		l.b.Emit("%s = %s %s %s to i64", w, ext, v.ty, v.reg)
		r = w
	}
	uns := check.IsWord(ti)
	ext := "sext"
	if uns {
		ext = "zext"
	}
	w := l.b.FreshReg()
	l.b.Emit("%s = %s i64 %s to i128", w, ext, r)
	return w, uns
}

// groupImageInto writes a group's derived form, `Name(field = value, ...)`,
// as derivedGroupString builds it.
func (l *lowerer) groupImageInto(ti *check.TypeInfo, v value, img string) {
	name := l.baseTypeName(ti)
	gl, ok := l.groupLayouts[name]
	if ok && gl.generic {
		gl, ok = l.layoutForTypeInfo(ti) // an instance's own cell (inst_layout.go)
	}
	if !ok || len(gl.fieldNames) != len(ti.Fields) {
		l.errorf("panic payload image: group %q has no layout (an image-writable group is not generic)", name)
		return
	}
	put := func(text string) {
		l.b.Emit("call void @brava_img_str(ptr %s, ptr %s)", img, l.staticString(text).reg)
	}
	ptr := coerce(l.b, v, "ptr")
	put(name + "(")
	for i, fname := range gl.fieldNames {
		sep := fname + " = "
		if i > 0 {
			sep = ", " + sep
		}
		put(sep)
		fp := l.fieldGEP(gl, ptr, i)
		fv := l.loadField(gl, fp, i, nil)
		l.imageInto(ti.Fields[i].Type, value{reg: fv, ty: gl.fieldTypes[i]}, img)
	}
	put(")")
}
