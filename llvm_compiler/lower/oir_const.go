package lower

import (
	"strings"

	"bravac/oir"

	"bravac/check"
	"bravac/parse"
)

// platformMember is the Platform member a read names (`Platform.OS`): a
// build-target fact the lowering folds to a literal (§17.27,
// lowerPlatformMember), its type the member's declared type.
func (l *lowerer) platformMember(src parse.Node) (string, *check.TypeInfo, bool) {
	x, ok := src.(*parse.MemberExpr)
	if !ok {
		return "", nil, false
	}
	id, ok := x.Object.(*parse.IdentExpr)
	if !ok || id.Name.Name != "Platform" {
		return "", nil, false
	}
	ps := l.cr.Refs[id]
	if ps == nil || ps.Kind != check.SymPackage || ps.Members == nil {
		return "", nil, false
	}
	ms := ps.Members.Symbols[x.Member.Name]
	if len(ms) != 1 || ms[0].Kind != check.SymConstant || ms[0].Type == nil {
		return "", nil, false
	}
	switch x.Member.Name {
	case "OS", "ARCHITECTURE", "ENDIAN", "PAGE_BYTES", "CACHE_LINE_BYTES", "MAX_PATH_BYTES", "PATH_SEPARATOR",
		"LINE_ENDING", "FILENAME_CASE_SENSITIVE", "HAS_AVX2", "HAS_AVX512", "HAS_NEON", "HAS_AES_NI":
	default:
		return "", nil, false // (lowerPlatformMember's members)
	}
	return x.Member.Name, ms[0].Type, true
}

// platformRead stores the folded Platform member src names into t.
func (e *oirEmitter) platformRead(t int, src parse.Node) bool {
	name, _, ok := e.l.platformMember(src)
	if !ok {
		return false
	}
	v, _ := e.l.lowerPlatformMember(name)
	if v.ty != e.ll[t] {
		e.refuse("platform-type-%s-%s", v.ty, e.ll[t])
	}
	e.store(t, v)
	return true
}

// hwOp is the Hardware fixed-width integer operation a call names
// (`bit_or(a, b)` on Uint8 operands, lowerHardwareOpCall's recognition)
// and its result type: the operand's type, a Boolean for `bit`, an
// Integral for the bit counts.
func (e *oirEmitter) hwOp(call *parse.CallExpr) (string, *check.TypeInfo, bool) {
	var op string
	switch f := call.Func.(type) {
	case *parse.MemberExpr:
		obj, ok := f.Object.(*parse.IdentExpr)
		if !ok || obj.Name.Name != "Hardware" {
			return "", nil, false
		}
		op = f.Member.Name
	case *parse.IdentExpr:
		op = f.Name.Name
	default:
		return "", nil, false
	}
	if !hardwareOps[op] || len(call.Args) == 0 {
		return "", nil, false
	}
	for _, a := range call.Args {
		if a.Name.Name != "" || a.Mutable {
			return "", nil, false
		}
	}
	ti := e.l.hwOperandType(call.Args[0].Value)
	if ti == nil || ti.HwBits == 0 {
		return "", nil, false
	}
	switch op {
	case "bit":
		return op, boolTI, true
	case "count_ones", "count_zeros", "count_leading_zeros", "count_trailing_zeros":
		return op, integralTI, true
	}
	return op, ti, true
}

// hwOpCall emits a Hardware operation by lowerHardwareOpCall on the
// OIR's operands (every one a scalar, read through exprOverride: nothing
// is counted).
func (e *oirEmitter) hwOpCall(in *oir.Instr, call *parse.CallExpr) {
	l := e.l
	if len(in.Pos) != len(call.Args) || len(in.T) != 1 {
		e.refuse("hw-op-form")
	}
	if l.exprOverride == nil {
		l.exprOverride = map[parse.Expr]value{}
	}
	for i, a := range call.Args {
		if in.Pos[i] < 0 {
			e.refuse("hw-op-operand")
		}
		v, _ := e.plain(in.Pos[i])
		if v.ty == "i128" {
			v = e.hwOperandNarrow(in.Pos[i], a.Value, v)
		}
		if !isIntType(v.ty) || v.ty == "i128" {
			e.refuse("hw-op-operand-%s", v.ty)
		}
		l.exprOverride[a.Value] = v
	}
	r, ok := l.lowerHardwareOpCall(call)
	for _, a := range call.Args {
		delete(l.exprOverride, a.Value)
	}
	if !ok {
		e.refuse("hw-op")
	}
	if r.ty != e.ll[in.T[0]] {
		if !isIntType(r.ty) || !isIntType(e.ll[in.T[0]]) {
			e.refuse("hw-op-result-%s-%s", r.ty, e.ll[in.T[0]])
		}
		r = value{reg: coerce(l.b, r, e.ll[in.T[0]]), ty: e.ll[in.T[0]]}
	}
	e.store(in.T[0], r)
}

// hwOperandNarrow carries a Hardware operand the OIR holds as an exact
// 128-bit intermediate (`bit_xor(seed, Word64(s) * SHIFT)`: checked word
// arithmetic is evaluated at 128 bits) at the operand's own fixed width:
// range-checked against its type as a binding is (R-02-ARITH-4, a
// RangeOverflow past it), then truncated (finding #2231). An operand whose
// own type is 128 bits wide stays as it is (hwOpCall refuses it). An
// intermediate read unsigned (the product of two Word64 values, past the
// signed 128-bit word) is checked by its own reading at 136 bits, as a
// binding's narrow checks it (#722).
func (e *oirEmitter) hwOperandNarrow(pos int, arg parse.Expr, v value) value {
	ht := e.l.hwOperandType(arg)
	if ht == nil || ht.HwBits == 0 {
		return v
	}
	to := e.llOf(ht)
	if !isIntType(to) || to == "i128" {
		return v
	}
	lo, hi, ok := boundsI128(ht)
	if !ok {
		return v
	}
	if e.readsWideUnsigned(pos) {
		e.l.emitI136BoundCheck(v.reg, true, lo, hi, "RangeOverflow")
	} else {
		e.l.emitI128BoundCheck(v.reg, lo, hi, "RangeOverflow")
	}
	r := e.reg()
	e.emit("%s = trunc i128 %s to %s", r, v.reg, to)
	return value{reg: r, ty: to}
}

// fillOf is `List(T).fill(count, v)` / `Map(K, V).fill(v)` (§7.8.3): the
// collection type its receiver instantiates.
func (e *oirEmitter) fillOf(call *parse.CallExpr) *check.TypeInfo {
	me, ok := call.Func.(*parse.MemberExpr)
	if !ok || me.Member.Name != "fill" || !oir.TypeInstantiationIn(e.l.cr, me.Object, e.l.instSubst != nil) {
		return nil
	}
	rt := e.l.fillReceiver(me.Object)
	if rt == nil || !isCollKind(rt.Kind) {
		return nil
	}
	rc := me.Object.(*parse.CallExpr)
	arg := func(i int) *check.TypeInfo {
		if i >= len(rc.Args) {
			return nil
		}
		return e.l.fillTypeArg(rc.Args[i].Value)
	}
	switch rt.Kind {
	case check.TkSequence, check.TkSet:
		if setElemType(rt) == nil && arg(0) != nil {
			rt = &check.TypeInfo{Kind: rt.Kind, Elem: arg(0)} // the receiver's type argument
		}
	case check.TkCollection:
		if (collKeyType(rt) == nil || collValueType(rt) == nil) && arg(0) != nil && arg(1) != nil {
			rt = &check.TypeInfo{Kind: check.TkCollection, Key: arg(0), Value: arg(1)}
		}
	}
	return e.l.builtinCollection(rt)
}

// fillTypeArg is the type a `List(...)` / `Map(...)` instantiation's
// argument names: a type's, or in an instance of a generic body a type
// parameter's through the instance's substitution.
func (l *lowerer) fillTypeArg(a parse.Expr) *check.TypeInfo {
	if ts := oir.TypeNamed(l.cr, a); ts != nil {
		return ts.Type
	}
	if id, ok := a.(*parse.IdentExpr); ok && l.instSubst != nil {
		if sym := l.cr.Refs[id]; sym != nil && sym.Kind == check.SymTypeParam && sym.Type != nil {
			return l.substInstance(sym.Type, l.instSubst, 0)
		}
	}
	return nil
}

// fillReceiver is the collection type the receiver of a `.fill` call
// instantiates (`List(Score)`, `List(T)` in an instance of a generic body,
// where the checker leaves the receiver untyped and the written arguments
// give it).
func (l *lowerer) fillReceiver(obj parse.Expr) *check.TypeInfo {
	rt := l.cr.TypeOf[obj]
	if l.instSubst == nil {
		return rt
	}
	if rt != nil && hasTypeParam(rt) {
		rt = l.substInstance(rt, l.instSubst, 0)
	}
	if rt != nil && isCollKind(rt.Kind) {
		return rt
	}
	rc, ok := obj.(*parse.CallExpr)
	if !ok {
		return rt
	}
	id, ok := rc.Func.(*parse.IdentExpr)
	if !ok {
		return rt
	}
	arg := func(i int) *check.TypeInfo {
		if i >= len(rc.Args) {
			return nil
		}
		return l.fillTypeArg(rc.Args[i].Value)
	}
	switch id.Name.Name {
	case "List":
		if el := arg(0); el != nil {
			return &check.TypeInfo{Kind: check.TkSequence, Elem: el}
		}
	case "Set":
		if el := arg(0); el != nil {
			return &check.TypeInfo{Kind: check.TkSet, Elem: el}
		}
	case "Map":
		if k, v := arg(0), arg(1); k != nil && v != nil {
			return &check.TypeInfo{Kind: check.TkCollection, Key: k, Value: v}
		}
	}
	return rt
}

// fillCall emits a fill by lowerCollFill on the OIR's operands, for
// elements / values that own nothing (a counted value's references are
// lowerCollFill's own count decisions).
func (e *oirEmitter) fillCall(in *oir.Instr, call *parse.CallExpr) {
	l := e.l
	if len(in.Pos) != len(call.Args) || len(in.T) != 1 || len(in.Args) != len(in.Pos) {
		e.refuse("fill-form")
	}
	if l.exprOverride == nil {
		l.exprOverride = map[parse.Expr]value{}
	}
	ft := e.fillOf(call)
	for i, a := range call.Args {
		v, vt := e.plain(in.Pos[i])
		if t := e.ti[in.Pos[i]]; t != nil && t.Kind == check.TkRef {
			// an optional scalar element keeps its present flag: the slot
			// holds the option's box (slotEncode), a NONE its absent one
			if raw := e.load(in.Pos[i]); isInlineOpt(raw.ty) {
				v = raw
			}
		}
		if strings.HasPrefix(v.ty, "{") && !isInlineOpt(v.ty) {
			e.refuse("fill-counted")
		}
		if e.countedTI(vt) {
			// `List(T).fill(n, v)` / `Map(K, V).fill(v)` of a counted v
			// (R-07-FILL-1): the fill moves v in, each slot taking its
			// reference and v giving back its own (seq_fill_desc; a Map's
			// seq_dup_all and seq_drop_slot); the call borrows v
			// (D-RC-12), so the move takes a reference of its own
			if ft == nil || (ft.Kind != check.TkSequence && ft.Kind != check.TkCollection) || i != len(call.Args)-1 || v.ty != "ptr" {
				e.refuse("fill-counted")
			}
			e.dup(v, vt)
		}
		l.exprOverride[a.Value] = v
	}
	r, ok := l.lowerCollFill(call)
	for _, a := range call.Args {
		delete(l.exprOverride, a.Value)
	}
	if !ok || r.ty != "ptr" {
		e.refuse("fill")
	}
	e.store(in.T[0], r)
}

// oldCore runs one of the old path's value-level lowerings on the OIR's
// operands: each argument expression of call reads the OIR value given
// for it (exprOverride, borrowed), and the core emits only its own
// computation, its result fresh and owned. A core that reaches a form it
// does not lower is a refusal of the function, never a decision taken
// outside the OIR.
func (e *oirEmitter) oldCore(call *parse.CallExpr, vals map[parse.Expr]value, core func() (value, bool)) (v value, ok bool) {
	l := e.l
	if l.exprOverride == nil {
		l.exprOverride = map[parse.Expr]value{}
	}
	for x, val := range vals {
		l.exprOverride[x] = val
	}
	defer func() {
		for x := range vals {
			delete(l.exprOverride, x)
		}
		if r := recover(); r != nil {
			if _, isRef := r.(oirRefusal); isRef {
				panic(r)
			}
			if s, isStr := r.(string); isStr && strings.Contains(s, "is not lowered yet") {
				v, ok = value{}, false
				return
			}
			panic(r)
		}
	}()
	return core()
}

// layoutCall is `Layout.decode(T, bytes)` / `Layout.encode(v)` (§17.32,
// R-16-LAYOUT-11) by lyCodecCall on the OIR's operands: the operands
// borrowed, the bytes or the decode's Result fresh and owned.
func (e *oirEmitter) layoutCall(in *oir.Instr, call *parse.CallExpr, op string) {
	if len(in.T) != 1 || len(in.Pos) != len(call.Args) {
		e.refuse("layout-form")
	}
	vals := map[parse.Expr]value{}
	for i, a := range call.Args {
		if in.Pos[i] < 0 || a.Name.Name != "" {
			e.refuse("layout-operand")
		}
		if e.witness[in.Pos[i]] != nil {
			vals[a.Value] = value{reg: "0", ty: "i64"} // the type named: no value read
			continue
		}
		v, _ := e.plain(in.Pos[i])
		vals[a.Value] = v
	}
	r, ok := e.oldCore(call, vals, func() (value, bool) { return e.l.lyCodecCall(call, op, false) })
	if !ok || r.ty != e.ll[in.T[0]] {
		e.refuse("layout-%s", op)
	}
	e.joinSlot(r) // (a decode's Result: lyResult's join slot)
	e.store(in.T[0], r)
}

// jsonCall is one of Json's private intrinsics (§17.25, finding #2320) by
// lowerJsonCall on the OIR's operands: the operands borrowed; the result
// (the schema String, a decoded value, a tape) fresh and owned.
func (e *oirEmitter) jsonCall(in *oir.Instr, call *parse.CallExpr, op string) {
	if len(in.T) != 1 || len(in.Pos) != len(call.Args) {
		e.refuse("json-form")
	}
	vals := map[parse.Expr]value{}
	for i, a := range call.Args {
		if in.Pos[i] < 0 || a.Name.Name != "" {
			e.refuse("json-operand")
		}
		if e.witness[in.Pos[i]] != nil {
			vals[a.Value] = value{reg: "0", ty: "i64"} // the type named: no value read
			continue
		}
		v, _ := e.plain(in.Pos[i])
		vals[a.Value] = v
	}
	r, ok := e.oldCore(call, vals, func() (value, bool) { return e.l.lowerJsonCall(call) })
	if !ok || r.ty != e.ll[in.T[0]] {
		e.refuse("json-%s", op)
	}
	e.store(in.T[0], r)
}

// kernelCall is one of Kernel's primitives (§17.48) by
// lowerKernelPrimitive on the OIR's operands: the operands borrowed; the
// result (a List of words or of Rasters, a decoded input) fresh and owned.
func (e *oirEmitter) kernelCall(in *oir.Instr, call *parse.CallExpr, op string) {
	if len(in.T) != 1 || len(in.Pos) != len(call.Args) {
		e.refuse("kernel-form")
	}
	vals := map[parse.Expr]value{}
	for i, a := range call.Args {
		if in.Pos[i] < 0 || a.Name.Name != "" {
			e.refuse("kernel-operand")
		}
		v, _ := e.plain(in.Pos[i])
		vals[a.Value] = v
	}
	r, ok := e.oldCore(call, vals, func() (value, bool) { return e.l.lowerKernelPrimitive(call, op) })
	if !ok || r.ty != e.ll[in.T[0]] {
		e.refuse("kernel-%s", op)
	}
	e.store(in.T[0], r)
}

// hwRawCall is a Hardware.Raw constructor or operation (§17.21,
// R-17-HW-13/14) by lowerHardwareRawCall on the OIR's operands: the
// operands borrowed; a Raw (a counted raw seq), its bytes or a decode's
// Result fresh and owned.
func (e *oirEmitter) hwRawCall(in *oir.Instr, call *parse.CallExpr, op string) {
	if len(in.T) != 1 || len(in.Pos) != len(call.Args) {
		e.refuse("hw-raw-form")
	}
	vals := map[parse.Expr]value{}
	for i, a := range call.Args {
		if in.Pos[i] < 0 || a.Name.Name != "" {
			e.refuse("hw-raw-operand")
		}
		if e.witness[in.Pos[i]] != nil {
			vals[a.Value] = value{reg: "0", ty: "i64"} // the type named: no value read
			continue
		}
		v, _ := e.plain(in.Pos[i])
		vals[a.Value] = v
	}
	r, ok := e.oldCore(call, vals, func() (value, bool) { return e.l.lowerHardwareRawCall(call) })
	if !ok || r.ty != e.ll[in.T[0]] {
		e.refuse("hw-raw-%s", op)
	}
	if op == "decode" {
		e.joinSlot(r)
	}
	e.store(in.T[0], r)
}

// joinSlot: a Result an old value core builds on two paths (Ok, Err)
// joins through a frame slot of its own, from which the result r was just
// loaded (lyResult, parseV's try form): to W3 it is a counted slot the
// fresh object moves through (each path stores its own there).
func (e *oirEmitter) joinSlot(r value) {
	lines := e.l.b.Block.Lines
	if len(lines) == 0 || r.ty != "ptr" {
		return
	}
	last := strings.TrimSpace(lines[len(lines)-1])
	if pre := r.reg + " = load ptr, ptr "; strings.HasPrefix(last, pre) {
		if e.counted == nil {
			e.counted = map[string]bool{}
		}
		e.counted[strings.TrimPrefix(last, pre)] = true
	}
}
