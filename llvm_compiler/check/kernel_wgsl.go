package check

import (
	"fmt"
	"math/big"
	"sort"
	"strings"

	"bravac/diag"
	"bravac/parse"
	"bravac/scan"
)

// The kernel compiler (§11.9 R-11-KERNEL-2..7, §16.13 R-16-KERNEL-10):
// one walk over the kernel function and every function it reaches that
// checks each construct against the kernel rules and translates it to
// WGSL. A construct the rules reject is reported with its E_KERNEL_*
// code; the translation is then abandoned (the constant is not folded).
//
// Representation (R-16-KERNEL-10): every integer, enumeration and delta
// value is an i32 holding its value's 32 bits, two's complement; a value
// placed in 0 .. 2**32 - 1 by R-11-KERNEL-5 is read as u32 (bitcast)
// where the interpretation matters (comparisons, quotient, remainder,
// min, max, clamp, abs). `+ - *` are the same operation on the bits
// either way. A Boolean is a bool; a group a struct; a union a struct of
// its 0-based variant ordinal and every variant's members; a
// BoundedList(T, N) the u32 index of its count word in the input buffer
// (K's lists are read in place; a constant table's words follow the
// input's, R-17-KERNEL-9); a Raster member of K the texture it became.

const (
	kMaxTextures = 8
	kMaxTable    = 65_536
	kMaxSteps    = 1_048_576
)

var (
	kI32Lo = big.NewInt(-1 << 31)
	kI32Hi = big.NewInt(1<<31 - 1)
	kU32Hi = big.NewInt(1<<32 - 1)
)

// kAbort stops the translation after a diagnostic.
type kAbort struct{}

type kFunc struct {
	fd   *parse.FunctionDecl
	name string
	work *big.Int
	text string
}

type kernelCompiler struct {
	c       *checker
	k       *KernelCompiled
	site    parse.Node // the Kernel.shader argument (diagnostics of other units)
	constOf func(cd *parse.ConstDecl, cr *CheckResult) (cteValue, bool)

	funcs    map[*parse.FunctionDecl]*kFunc
	order    []*kFunc
	visiting map[*parse.FunctionDecl]bool
	chain    []string

	structs     map[string]bool
	structDefs  []string
	decoders    map[string]bool
	decoderDefs []string
	helpers     map[string]string

	inputWords int64
	tables     []uint32
	tableAt    map[*parse.ConstDecl]int64
	textures   []string // the Raster members of K, in declaration order
	names      map[*TypeInfo]string
	litTypes   map[parse.Expr]*TypeInfo // a real literal read in a delta type
}

// kCtx is the translation state of one function.
type kCtx struct {
	cr     *CheckResult
	fd     *parse.FunctionDecl
	out    *strings.Builder
	indent int
	tmp    int
	narrow []kNarrow
	work   *big.Int
}

type kNarrow struct {
	subject string
	variant int
}

func (kc *kernelCompiler) fail(cx *kCtx, n parse.Node, code, format string, args ...any) {
	msg := fmt.Sprintf(format, args...)
	if len(kc.chain) > 1 {
		msg += " (kernel " + strings.Join(kc.chain, " -> ") + ")"
	} else {
		msg += fmt.Sprintf(" (kernel %s)", kc.k.Name)
	}
	span := parse.NodeSpan(kc.site)
	if cx != nil && cx.cr == kc.c.cr && n != nil {
		span = parse.NodeSpan(n)
	}
	kc.c.errorf(span, code, "%s", msg)
	kc.k.Failed = true
	panic(kAbort{})
}

// compile checks and translates the kernel; false when it was rejected.
func (kc *kernelCompiler) compile() (ok bool) {
	defer func() {
		if r := recover(); r != nil {
			if _, is := r.(kAbort); is {
				ok = false
				return
			}
			panic(r)
		}
	}()
	fd := kc.k.Fn
	sym := kc.k.Sym
	// R-11-KERNEL-2: (PixelPoint, K) return Pixel, neither mutable
	ft := sym.Type
	if ft == nil || ft.Kind != TkFunc || len(fd.Params) != 2 || len(ft.Params) != 2 || len(ft.Returns) != 1 ||
		kc.typeName(ft.Params[0]) != "PixelPoint" || kc.typeName(ft.Returns[0]) != "Pixel" {
		kc.fail(nil, fd, "E_KERNEL_SIGNATURE", "a kernel function has exactly two parameters (PixelPoint, K) and returns Pixel; %s does not (R-11-KERNEL-2)", fd.Name.Name)
	}
	for _, p := range fd.Params {
		if p.Mutable {
			kc.fail(nil, fd, "E_KERNEL_SIGNATURE", "a kernel function's parameters are not mutable; %s's %s is (R-11-KERNEL-2)", fd.Name.Name, p.Name.Name)
		}
	}
	if ft.FnImpure || ft.FnPanicsAny || len(ft.FnPanics) > 0 {
		kc.fail(nil, fd, "E_KERNEL_SIGNATURE", "a kernel function is pure and `panics none`; %s is not (R-11-KERNEL-2)", fd.Name.Name)
	}
	kt := ft.Params[1]
	kc.k.Input = kt
	kc.checkInputType(kt)
	kc.inputWords = kWordCount(kt)
	main := kc.function(fd, nil)
	var work = new(big.Int).Set(main.work)
	if work.Cmp(big.NewInt(kMaxSteps)) > 0 {
		kc.fail(nil, fd, "E_KERNEL_WORK", "the static bound on one call of the kernel %s is %s operations, above MAX_STEPS = %d (R-11-KERNEL_WORK-6)", fd.Name.Name, work.String(), kMaxSteps)
	}
	kc.k.WGSL = kc.module(main, kt)
	kc.k.Tables = kc.tables
	return true
}

// typeName is the declared name of a named type ("" for none).
func (kc *kernelCompiler) typeName(ti *TypeInfo) string {
	if ti == nil {
		return ""
	}
	if ti.Kind == TkClass && ti.ClassName != "" {
		return ti.ClassName
	}
	if n, ok := kc.names[ti]; ok {
		return n
	}
	crs := []*CheckResult{kc.c.cr}
	seen := map[*CheckResult]bool{kc.c.cr: true}
	if e := kc.c.cr.Effects; e != nil {
		for _, o := range e.FuncCR {
			if o != nil && !seen[o] {
				seen[o] = true
				crs = append(crs, o)
			}
		}
		for _, o := range e.ConstCR {
			if o != nil && !seen[o] {
				seen[o] = true
				crs = append(crs, o)
			}
		}
	}
	n := ""
	for _, cr := range crs {
		if s := cr.DeclaringSymbolForType(ti); s != nil && s.Kind == SymType && s.Name != "" {
			n = s.Name
			break
		}
	}
	if n == "" {
		n = DisplayName(kc.c.cr, ti)
	}
	if kc.names == nil {
		kc.names = map[*TypeInfo]string{}
	}
	kc.names[ti] = n
	return n
}

func kIsRaster(ti *TypeInfo) bool {
	return ti != nil && ti.Kind == TkClass && ti.ClassName == "Raster"
}

// checkInputType checks K (R-11-KERNEL-3): eligible, its Raster members
// direct and at most MAX_TEXTURES.
func (kc *kernelCompiler) checkInputType(kt *TypeInfo) {
	if kt != nil && kt.Kind == TkGroup {
		for _, f := range kt.Fields {
			if kIsRaster(f.Type) {
				kc.textures = append(kc.textures, f.Name)
				continue
			}
			kc.eligible(nil, kc.k.Fn, f.Type, "the input member "+f.Name)
		}
		if len(kc.textures) > kMaxTextures {
			kc.fail(nil, kc.k.Fn, "E_KERNEL_TYPE", "the input type has %d Raster members, above MAX_TEXTURES = %d (R-11-KERNEL-3)", len(kc.textures), kMaxTextures)
		}
		return
	}
	kc.eligible(nil, kc.k.Fn, kt, "the input type")
}

// eligible reports an ineligible type (R-11-KERNEL-3, -5).
func (kc *kernelCompiler) eligible(cx *kCtx, n parse.Node, ti *TypeInfo, what string) {
	if ti != nil && kc.k.Input != nil && ti.Kind == TkGroup && kc.typeName(ti) == kc.typeName(kc.k.Input) {
		// the input type: its Raster members are its textures
		for _, f := range ti.Fields {
			if !kIsRaster(f.Type) {
				kc.eligibleIn(cx, n, f.Type, what+"."+f.Name, map[*TypeInfo]bool{})
			}
		}
		return
	}
	kc.eligibleIn(cx, n, ti, what, map[*TypeInfo]bool{})
}

// declType is the declared type of a local declaration.
func kDeclType(cr *CheckResult, n parse.Node, init parse.Expr) *TypeInfo {
	if t := cr.LocalTypes[n]; t != nil {
		return t
	}
	if s := cr.Symbols[n]; s != nil && s.Type != nil {
		return s.Type
	}
	return cr.TypeOf[init]
}

func (kc *kernelCompiler) eligibleIn(cx *kCtx, n parse.Node, ti *TypeInfo, what string, seen map[*TypeInfo]bool) {
	ti = AsList(ti)
	reject := func(why string) {
		kc.fail(cx, n, "E_KERNEL_TYPE", "%s has the type %s, not eligible in a kernel: %s (R-11-KERNEL-3)", what, DisplayName(kc.c.cr, ti), why)
	}
	if ti == nil {
		reject("its type is unknown")
	}
	switch ti.Kind {
	case TkBoolean:
		return
	case TkByte, TkChar, TkRange, TkCountable, TkIntegral, TkDecimal, TkEnum:
		lo, hi, ok := kTypeBounds(ti)
		if !ok {
			reject("Integral has no storage; bind the value to a named range type")
		}
		if !kFits(lo, hi) {
			kc.fail(cx, n, "E_KERNEL_WIDTH", "%s has the type %s, whose values %s .. %s lie neither within -2**31 .. 2**31 - 1 nor within 0 .. 2**32 - 1 (R-11-KERNEL-5)", what, DisplayName(kc.c.cr, ti), lo, hi)
		}
		return
	case TkGroup:
		if seen[ti] {
			reject("a group that contains itself")
		}
		seen[ti] = true
		for _, f := range ti.Fields {
			if kIsRaster(f.Type) {
				reject("a Raster is eligible only as a direct member of the kernel's input")
			}
			kc.eligibleIn(cx, n, f.Type, what+"."+f.Name, seen)
		}
		delete(seen, ti)
		return
	case TkUnion:
		if seen[ti] {
			reject("a union that contains itself")
		}
		seen[ti] = true
		for _, c := range ti.Cases {
			if c.Member || c.Type != nil {
				reject("a union of existing types is not translated yet (finding #2170)")
			}
			for _, f := range c.Fields {
				kc.eligibleIn(cx, n, f.Type, what+"."+c.Name+"."+f.Name, seen)
			}
		}
		delete(seen, ti)
		return
	case TkSequence:
		if ti.BoundedCap > 0 {
			if ti.BoundedCap > kMaxTable {
				reject(fmt.Sprintf("a BoundedList's capacity is at most MAX_TABLE = %d", kMaxTable))
			}
			elem := ti.Elem
			if elem == nil && len(ti.Params) > 0 {
				elem = ti.Params[0]
			}
			if IsText(ti) {
				reject("a String allocates")
			}
			if kIsRaster(elem) {
				reject("a Raster is eligible only as a direct member of the kernel's input")
			}
			kc.eligibleIn(cx, n, elem, what+"'s elements", seen)
			return
		}
		if IsText(ti) {
			reject("a String allocates")
		}
		reject("a growable collection allocates")
	case TkSet, TkCollection:
		reject("a growable collection allocates")
	case TkReal:
		reject("GPU floating point is not correctly rounded")
	case TkRef:
		reject("references are counted")
	case TkFunc:
		reject("a function value is not callable on a GPU")
	case TkChannel:
		reject("channel ends are counted")
	case TkClass:
		if kIsRaster(ti) {
			reject("a Raster is eligible only as a direct member of the kernel's input")
		}
		reject("classes other than Raster are not eligible")
	}
	reject("it is not one of the eligible types")
}

// kTypeBounds is the interval of a scalar type's values (a delta's in its
// scaled integer; an enumeration's ordinal).
func kTypeBounds(ti *TypeInfo) (*big.Int, *big.Int, bool) {
	switch ti.Kind {
	case TkEnum:
		n := len(ti.EnumNames)
		if n == 0 {
			return nil, nil, false
		}
		return big.NewInt(0), big.NewInt(int64(n - 1)), true
	case TkDecimal:
		lo, hi := ti.DecimalUnits()
		return lo, hi, lo != nil && hi != nil
	case TkBoolean:
		return big.NewInt(0), big.NewInt(1), true
	case TkIntegral:
		if ti.WideLow == nil && ti.WordHigh == 0 && ti.HwBits == 0 {
			return nil, nil, false
		}
	}
	if lo, hi, ok := ExactBounds(ti); ok {
		return lo, hi, true
	}
	return LayoutScalarBounds(ti)
}

// kFits: an interval within i32 or within u32 (R-11-KERNEL-5).
func kFits(lo, hi *big.Int) bool {
	return (lo.Cmp(kI32Lo) >= 0 && hi.Cmp(kI32Hi) <= 0) || (lo.Sign() >= 0 && hi.Cmp(kU32Hi) <= 0)
}

// kSigned: an interval read as i32 (else as u32).
func kSigned(lo, hi *big.Int) bool {
	return lo.Cmp(kI32Lo) >= 0 && hi.Cmp(kI32Hi) <= 0
}

// kWordCount is R-17-KERNEL-9's word count of a type.
func kWordCount(ti *TypeInfo) int64 {
	ti = AsList(ti)
	switch {
	case ti == nil, kIsRaster(ti):
		return 0
	case ti.Kind == TkGroup:
		var n int64
		for _, f := range ti.Fields {
			n += kWordCount(f.Type)
		}
		return n
	case ti.Kind == TkUnion:
		var most int64
		for _, c := range ti.Cases {
			var n int64
			for _, f := range c.Fields {
				n += kWordCount(f.Type)
			}
			if n > most {
				most = n
			}
		}
		return 1 + most
	case ti.Kind == TkSequence && ti.BoundedCap > 0:
		return 1 + ti.BoundedCap*kWordCount(kElem(ti))
	}
	return 1
}

func kElem(ti *TypeInfo) *TypeInfo {
	if ti.Elem != nil {
		return ti.Elem
	}
	if len(ti.Params) > 0 {
		return ti.Params[0]
	}
	return nil
}

// ---- WGSL types ---------------------------------------------------------

func kIdent(s string) string {
	var b strings.Builder
	for _, r := range s {
		if r == '_' || r >= 'a' && r <= 'z' || r >= 'A' && r <= 'Z' || r >= '0' && r <= '9' {
			b.WriteRune(r)
		} else {
			b.WriteString("_")
		}
	}
	return b.String()
}

// wtype is the WGSL type of a value of type ti ("" for a Raster).
func (kc *kernelCompiler) wtype(ti *TypeInfo) string {
	ti = AsList(ti)
	switch {
	case kIsRaster(ti):
		return ""
	case ti.Kind == TkBoolean:
		return "bool"
	case ti.Kind == TkGroup:
		return kc.structOf(ti)
	case ti.Kind == TkUnion:
		return kc.structOf(ti)
	case ti.Kind == TkSequence:
		return "u32"
	}
	return "i32"
}

// structOf emits (once) the struct of a group or union.
func (kc *kernelCompiler) structOf(ti *TypeInfo) string {
	name := "S_" + kIdent(kc.typeName(ti))
	if ti.Kind == TkUnion {
		name = "U_" + kIdent(kc.typeName(ti))
	}
	if kc.structs[name] {
		return name
	}
	kc.structs[name] = true
	var b strings.Builder
	fmt.Fprintf(&b, "struct %s {\n", name)
	if ti.Kind == TkGroup {
		for _, f := range ti.Fields {
			if kIsRaster(f.Type) {
				continue
			}
			fmt.Fprintf(&b, "  f_%s: %s,\n", kIdent(f.Name), kc.wtype(f.Type))
		}
		if len(kc.wfields(ti)) == 0 {
			b.WriteString("  unused: u32,\n")
		}
	} else {
		b.WriteString("  tag: i32,\n")
		for i, c := range ti.Cases {
			for _, f := range c.Fields {
				fmt.Fprintf(&b, "  v%d_%s: %s,\n", i, kIdent(f.Name), kc.wtype(f.Type))
			}
		}
	}
	b.WriteString("}\n")
	kc.structDefs = append(kc.structDefs, b.String())
	return name
}

// wfields are a group's fields that the struct holds (Rasters are not).
func (kc *kernelCompiler) wfields(ti *TypeInfo) []Field {
	var out []Field
	for _, f := range ti.Fields {
		if !kIsRaster(f.Type) {
			out = append(out, f)
		}
	}
	return out
}

// zero is the WGSL zero value of a type.
func (kc *kernelCompiler) zero(ti *TypeInfo) string {
	switch w := kc.wtype(ti); w {
	case "bool":
		return "false"
	case "i32":
		return "0i"
	case "u32":
		return "0u"
	default:
		return w + "()"
	}
}

// decoder emits (once) the WGSL function reading a value of type ti from
// the input buffer at a word index (R-17-KERNEL-9).
func (kc *kernelCompiler) decoder(ti *TypeInfo) string {
	ti = AsList(ti)
	w := kc.wtype(ti)
	switch {
	case ti.Kind == TkBoolean:
		return ""
	case ti.Kind == TkSequence:
		return ""
	case w == "i32":
		return ""
	}
	name := "decode_" + w
	if kc.decoders[name] {
		return name
	}
	kc.decoders[name] = true
	var b strings.Builder
	fmt.Fprintf(&b, "fn %s(at: u32) -> %s {\n", name, w)
	if ti.Kind == TkGroup {
		var parts []string
		var off int64
		for _, f := range ti.Fields {
			if kIsRaster(f.Type) {
				continue
			}
			parts = append(parts, kc.readAt(f.Type, fmt.Sprintf("at + %du", off)))
			off += kWordCount(f.Type)
		}
		if len(parts) == 0 {
			parts = append(parts, "0u")
		}
		fmt.Fprintf(&b, "  return %s(%s);\n", w, strings.Join(parts, ", "))
	} else {
		fmt.Fprintf(&b, "  var v: %s;\n  v.tag = bitcast<i32>(input[at]);\n", w)
		for i, c := range ti.Cases {
			if len(c.Fields) == 0 {
				continue
			}
			fmt.Fprintf(&b, "  if (v.tag == %di) {\n", i)
			off := int64(1)
			for _, f := range c.Fields {
				fmt.Fprintf(&b, "    v.v%d_%s = %s;\n", i, kIdent(f.Name), kc.readAt(f.Type, fmt.Sprintf("at + %du", off)))
				off += kWordCount(f.Type)
			}
			b.WriteString("  }\n")
		}
		b.WriteString("  return v;\n")
	}
	b.WriteString("}\n")
	kc.decoderDefs = append(kc.decoderDefs, b.String())
	return name
}

// readAt is the WGSL expression of the value of type ti at word index at.
func (kc *kernelCompiler) readAt(ti *TypeInfo, at string) string {
	ti = AsList(ti)
	switch {
	case ti.Kind == TkBoolean:
		return fmt.Sprintf("(input[%s] != 0u)", at)
	case ti.Kind == TkSequence:
		return "(" + at + ")"
	case kc.wtype(ti) == "i32":
		return fmt.Sprintf("bitcast<i32>(input[%s])", at)
	}
	return fmt.Sprintf("%s(%s)", kc.decoder(ti), at)
}

// ---- the module ---------------------------------------------------------

func (kc *kernelCompiler) module(main *kFunc, kt *TypeInfo) string {
	var b strings.Builder
	fmt.Fprintf(&b, "// Brava kernel %s (R-16-KERNEL-10). Generated by bravac; do not edit.\n", kc.k.Name)
	b.WriteString("@group(0) @binding(0) var<storage, read> input: array<u32>;\n")
	b.WriteString("@group(0) @binding(1) var output: texture_storage_2d<rgba8uint, write>;\n")
	for i, t := range kc.textures {
		fmt.Fprintf(&b, "@group(0) @binding(%d) var tex_%d: texture_2d<u32>; // input member %s\n", 2+i, i, t)
	}
	kIn := kc.readAt(kt, "0u")
	pp := kc.structOf(kc.k.Sym.Type.Params[0])
	for _, s := range kc.structDefs {
		b.WriteString(s)
	}
	for _, d := range kc.decoderDefs {
		b.WriteString(d)
	}
	keys := make([]string, 0, len(kc.helpers))
	for k := range kc.helpers {
		keys = append(keys, k)
	}
	sort.Strings(keys)
	for _, k := range keys {
		b.WriteString(kc.helpers[k])
	}
	for _, f := range kc.order {
		b.WriteString(f.text)
	}
	b.WriteString("@compute @workgroup_size(8, 8)\n")
	b.WriteString("fn brava_main(@builtin(global_invocation_id) id: vec3<u32>) {\n")
	b.WriteString("  let size = textureDimensions(output);\n")
	b.WriteString("  if (id.x >= size.x || id.y >= size.y) {\n    return;\n  }\n")
	fmt.Fprintf(&b, "  let at = %s(bitcast<i32>(id.x) + 1i, bitcast<i32>(id.y) + 1i);\n", pp)
	if kc.wtype(kt) == "" {
		fmt.Fprintf(&b, "  let p = %s(at);\n", main.name)
	} else {
		fmt.Fprintf(&b, "  let p = %s(at, %s);\n", main.name, kIn)
	}
	b.WriteString("  textureStore(output, vec2<u32>(id.x, id.y), vec4<u32>(bitcast<u32>(p.f_red), bitcast<u32>(p.f_green), bitcast<u32>(p.f_blue), bitcast<u32>(p.f_alpha)));\n")
	b.WriteString("}\n")
	return b.String()
}

// helper registers a WGSL helper function.
func (kc *kernelCompiler) helper(name, text string) string {
	kc.helpers[name] = text
	return name
}

// ---- functions ----------------------------------------------------------

// function translates fd (once), checking the call graph is acyclic.
func (kc *kernelCompiler) function(fd *parse.FunctionDecl, from *kCtx) *kFunc {
	if f, ok := kc.funcs[fd]; ok {
		return f
	}
	if kc.visiting[fd] {
		kc.fail(from, fd, "E_KERNEL_RECURSION", "the call graph of a kernel is acyclic; %s calls itself through %s (R-11-KERNEL_ACYCLIC-4)", fd.Name.Name, strings.Join(kc.chain, " -> "))
	}
	cr := ownerCR(kc.c.cr, fd)
	sym := cr.Symbols[fd]
	if sym == nil || sym.Type == nil || fd.Body == nil || fd.IsExternal || fd.IsSeparate || fd.IntrinsicName != "" {
		kc.fail(from, fd, "E_KERNEL_CALL", "a kernel calls only top-level Brava functions with bodies and the kernel library; %s is not one (R-11-KERNEL-4)", fd.Name.Name)
	}
	if mentionsTypeParamFn(sym.Type) {
		kc.fail(from, fd, "E_KERNEL_CALL", "a kernel does not call the generic function %s (R-11-KERNEL-4)", fd.Name.Name)
	}
	kc.visiting[fd] = true
	kc.chain = append(kc.chain, fd.Name.Name)
	defer func() {
		delete(kc.visiting, fd)
		kc.chain = kc.chain[:len(kc.chain)-1]
	}()
	cx := &kCtx{cr: cr, fd: fd, out: &strings.Builder{}, indent: 1, work: big.NewInt(1)}
	name := "k_" + kIdent(fd.Name.Name)
	for taken := true; taken; {
		taken = false
		for _, o := range kc.order {
			if o.name == name {
				name += "_"
				taken = true
			}
		}
	}
	var params []string
	for i, p := range fd.Params {
		pt := sym.Type.Params[i]
		if kIsRaster(pt) {
			kc.fail(cx, fd, "E_KERNEL_TYPE", "the parameter %s of %s is a Raster: a Raster is eligible only as a direct member of the kernel's input (R-11-KERNEL-3)", p.Name.Name, fd.Name.Name)
		}
		kc.eligible(cx, fd, pt, "the parameter "+p.Name.Name)
		params = append(params, fmt.Sprintf("p_%s: %s", kIdent(p.Name.Name), kc.wtype(pt)))
	}
	if len(sym.Type.Returns) != 1 {
		kc.fail(cx, fd, "E_KERNEL_TYPE", "%s returns %d results; a kernel function returns one value (R-11-KERNEL-3)", fd.Name.Name, len(sym.Type.Returns))
	}
	rt := sym.Type.Returns[0]
	kc.eligible(cx, fd, rt, "the result of "+fd.Name.Name)
	f := &kFunc{fd: fd, name: name}
	kc.block(cx, fd.Body)
	f.work = cx.work
	f.text = fmt.Sprintf("fn %s(%s) -> %s {\n%s}\n", name, strings.Join(params, ", "), kc.wtype(rt), cx.out.String())
	kc.funcs[fd] = f
	kc.order = append(kc.order, f)
	return f
}

func (cx *kCtx) line(format string, args ...any) {
	cx.out.WriteString(strings.Repeat("  ", cx.indent))
	fmt.Fprintf(cx.out, format, args...)
	cx.out.WriteString("\n")
}

func (cx *kCtx) addWork(n *big.Int) {
	cx.work.Add(cx.work, n)
}

func kLocal(name string) string { return "v_" + kIdent(name) }

func (kc *kernelCompiler) block(cx *kCtx, b *parse.Block) {
	if b == nil {
		return
	}
	for _, s := range b.Stmts {
		kc.stmt(cx, s)
	}
}

// sub translates a block into its own work counter, returned.
func (kc *kernelCompiler) sub(cx *kCtx, b *parse.Block) *big.Int {
	saved := cx.work
	cx.work = big.NewInt(0)
	cx.indent++
	kc.block(cx, b)
	cx.indent--
	w := cx.work
	cx.work = saved
	return w
}

func (kc *kernelCompiler) stmt(cx *kCtx, s parse.Stmt) {
	cx.addWork(big.NewInt(1))
	switch x := s.(type) {
	case *parse.TypedVarDecl:
		kc.declare(cx, x, x.Name, x.Init)
	case *parse.MutableVarDecl:
		kc.declare(cx, x, x.Name, x.Init)
	case *parse.NameBindStmt:
		id, ok := x.LHS.(*parse.IdentExpr)
		if !ok {
			kc.fail(cx, x, "E_KERNEL_CALL", "an assignment to a member or an element has no kernel translation (R-11-KERNEL-4)")
		}
		sym := cx.cr.Refs[id]
		if sym == nil || cx.cr.Symbols[x] != nil {
			// a first binding declares the name
			ti := kDeclType(cx.cr, x, x.RHS)
			kc.eligible(cx, x, ti, "the local "+id.Name.Name)
			cx.line("var %s: %s = %s;", kLocal(id.Name.Name), kc.wtype(ti), kc.valueAs(cx, x.RHS, ti))
			return
		}
		cx.line("%s = %s;", kLocal(id.Name.Name), kc.valueAs(cx, x.RHS, sym.Type))
	case *parse.CompoundAssignStmt:
		id, ok := x.LHS.(*parse.IdentExpr)
		if !ok {
			kc.fail(cx, x, "E_KERNEL_CALL", "an assignment to a member or an element has no kernel translation (R-11-KERNEL-4)")
		}
		op := map[scan.TokenKind]scan.TokenKind{scan.PLUS_EQ: scan.PLUS, scan.MINUS_EQ: scan.MINUS, scan.STAR_EQ: scan.STAR}[x.Op]
		if op == 0 {
			kc.fail(cx, x, "E_KERNEL_CALL", "this compound assignment has no kernel translation (R-17-KERNEL-8)")
		}
		be := &parse.BinaryExpr{Span: x.Span, Op: op, Left: x.LHS, Right: x.RHS}
		ti := cx.cr.TypeOf[x.LHS]
		lo, hi := kc.interval(cx, be, x.LHS, x.RHS, op)
		kc.width(cx, x, lo, hi, "the compound assignment's value")
		l := kc.expr(cx, x.LHS)
		r := kc.expr(cx, x.RHS)
		sym := map[scan.TokenKind]string{scan.PLUS: "+", scan.MINUS: "-", scan.STAR: "*"}[op]
		cx.line("%s = %s;", kLocal(id.Name.Name), kc.coerceInt(fmt.Sprintf("(%s %s %s)", l, sym, r), ti))
	case *parse.IfStmt:
		cond := kc.boolExpr(cx, x.Cond)
		cx.line("if (%s) {", cond)
		most := kc.sub(cx, x.Then)
		for _, e := range x.Elsifs {
			c := kc.boolExpr(cx, e.Cond)
			cx.line("} else if (%s) {", c)
			most = kMax(most, kc.sub(cx, e.Body))
		}
		if x.Else != nil {
			cx.line("} else {")
			most = kMax(most, kc.sub(cx, x.Else))
		}
		cx.line("}")
		cx.addWork(most)
	case *parse.CaseStmt:
		kc.caseStmt(cx, x)
	case *parse.ForStmt:
		kc.forStmt(cx, x)
	case *parse.WhileStmt, *parse.LoopStmt:
		kc.fail(cx, s, "E_KERNEL_LOOP", "a kernel's loops are `for` loops over a bounded range or a BoundedList; `while` and `loop` are not allowed (R-11-KERNEL-6)")
	case *parse.ExitWhenStmt:
		if x.Label.Name != "" {
			kc.fail(cx, x, "E_KERNEL_LOOP", "a labelled exit has no kernel translation (R-11-KERNEL-6)")
		}
		if x.Cond == nil {
			cx.line("break;")
		} else {
			cx.line("if (%s) {", kc.boolExpr(cx, x.Cond))
			cx.line("  break;")
			cx.line("}")
		}
	case *parse.NextWhenStmt:
		if x.Cond == nil {
			cx.line("continue;")
		} else {
			cx.line("if (%s) {", kc.boolExpr(cx, x.Cond))
			cx.line("  continue;")
			cx.line("}")
		}
	case *parse.ReturnStmt:
		if len(x.Values) != 1 {
			kc.fail(cx, x, "E_KERNEL_TYPE", "a kernel function returns one value (R-11-KERNEL-3)")
		}
		rt := cx.cr.Symbols[cx.fd].Type.Returns[0]
		cx.line("return %s;", kc.valueAs(cx, x.Values[0], rt))
	case *parse.AssertStmt:
		// proven when the unit was accepted (R-00-VERIFY-4): nothing runs
	case *parse.ExprStmt:
		if call, ok := x.Expr.(*parse.CallExpr); ok {
			if id, ok := call.Func.(*parse.IdentExpr); ok && id.Name.Name == "say" {
				kc.fail(cx, x, "E_KERNEL_CALL", "say has no kernel translation (R-11-KERNEL-7)")
			}
		}
		kc.fail(cx, x, "E_KERNEL_CALL", "a call statement has no kernel translation: a kernel function has no effects (R-11-KERNEL-4)")
	case *parse.NestedFuncStmt:
		kc.fail(cx, s, "E_KERNEL_CALL", "a kernel calls top-level functions; a nested function has no kernel translation (R-11-KERNEL-4)")
	default:
		kc.fail(cx, s, "E_KERNEL_CALL", "this statement has no kernel translation (R-11-KERNEL-4)")
	}
}

func kMax(a, b *big.Int) *big.Int {
	if a.Cmp(b) >= 0 {
		return a
	}
	return b
}

func (kc *kernelCompiler) declare(cx *kCtx, n parse.Node, name parse.Ident, init parse.Expr) {
	ti := kDeclType(cx.cr, n, init)
	if init == nil {
		kc.fail(cx, n, "E_KERNEL_CALL", "an uninitialised local has no kernel translation (R-11-KERNEL-3)")
	}
	kc.eligible(cx, n, ti, "the local "+name.Name)
	cx.line("var %s: %s = %s;", kLocal(name.Name), kc.wtype(ti), kc.valueAs(cx, init, ti))
}

// valueAs is e's value stored as type ti: the width checked.
func (kc *kernelCompiler) valueAs(cx *kCtx, e parse.Expr, ti *TypeInfo) string {
	v := kc.expr(cx, e)
	if kc.wtype(ti) == "i32" {
		return kc.coerceInt(v, ti)
	}
	return v
}

// coerceInt: an integer value is already i32 bits.
func (kc *kernelCompiler) coerceInt(v string, _ *TypeInfo) string { return v }

func (kc *kernelCompiler) caseStmt(cx *kCtx, x *parse.CaseStmt) {
	st := AsList(cx.cr.TypeOf[x.Subject])
	subj := kc.expr(cx, x.Subject)
	tmp := fmt.Sprintf("c%d", cx.tmp)
	cx.tmp++
	cx.line("let %s = %s;", tmp, subj)
	var most = big.NewInt(0)
	first := true
	for wi, w := range x.Whens {
		// the last arm of a case (complete, R-10-CASE) is the else: WGSL's
		// behaviour analysis then sees every path return
		lastArm := wi == len(x.Whens)-1 && wi > 0
		var cond string
		variant := -1
		switch {
		case w.Pattern.Others:
			cond = ""
		case st != nil && st.Kind == TkUnion:
			name := ""
			if w.Pattern.TypeName != nil {
				if nt, ok := w.Pattern.TypeName.(*parse.NamedType); ok && len(nt.Name) > 0 {
					name = nt.Name[len(nt.Name)-1].Name
				}
			}
			if name == "" && len(w.Pattern.Values) == 1 {
				if id, ok := w.Pattern.Values[0].(*parse.IdentExpr); ok {
					name = id.Name.Name
				}
			}
			for i, c := range st.Cases {
				if c.Name == name {
					variant = i
				}
			}
			if variant < 0 {
				kc.fail(cx, x, "E_KERNEL_CALL", "this `when` over a union has no kernel translation (R-11-KERNEL-4)")
			}
			cond = fmt.Sprintf("%s.tag == %di", tmp, variant)
		default:
			var alts []string
			for _, v := range w.Pattern.Values {
				if r, ok := v.(*parse.RangeExpr); ok {
					lo, hi := kc.expr(cx, r.Low), kc.expr(cx, r.High)
					alts = append(alts, kc.compare(cx, x.Subject, r.Low, tmp, lo, ">=")+" && "+kc.compare(cx, x.Subject, r.High, tmp, hi, "<="))
					continue
				}
				val := kc.expr(cx, v)
				if st != nil && st.Kind == TkBoolean {
					alts = append(alts, fmt.Sprintf("(%s == %s)", tmp, val))
				} else {
					alts = append(alts, kc.compare(cx, x.Subject, v, tmp, val, "=="))
				}
			}
			cond = strings.Join(alts, " || ")
		}
		if lastArm && cond != "" {
			cx.line("} else { // %s", strings.ReplaceAll(cond, "\n", " "))
			cond = "-"
		}
		switch {
		case cond == "-":
		case cond == "" && first:
			cx.line("{")
		case cond == "":
			cx.line("} else {")
		case first:
			cx.line("if (%s) {", cond)
		default:
			cx.line("} else if (%s) {", cond)
		}
		first = false
		if variant >= 0 {
			cx.narrow = append(cx.narrow, kNarrow{subject: subj, variant: variant})
		}
		most = kMax(most, kc.sub(cx, w.Body))
		if variant >= 0 {
			cx.narrow = cx.narrow[:len(cx.narrow)-1]
		}
	}
	if !first {
		cx.line("}")
	}
	cx.addWork(most)
}

func (kc *kernelCompiler) forStmt(cx *kCtx, x *parse.ForStmt) {
	if x.Label.Name != "" || x.Var2.Name != "" || len(x.More) > 0 {
		kc.fail(cx, x, "E_KERNEL_LOOP", "a labelled loop or a loop over several variables has no kernel translation (R-11-KERNEL-6)")
	}
	v := kLocal(x.Var.Name)
	if r, ok := x.Iter.(*parse.RangeExpr); ok {
		llo, _ := kc.ivOf(cx, r.Low)
		_, hhi := kc.ivOf(cx, r.High)
		trips := new(big.Int).Sub(hhi, llo)
		trips.Add(trips, big.NewInt(1))
		if trips.Sign() < 0 {
			trips.SetInt64(0)
		}
		step := int64(1)
		if x.Step != nil {
			slo, shi := kc.ivOf(cx, x.Step)
			if slo.Cmp(shi) != 0 || slo.Sign() == 0 || !slo.IsInt64() {
				kc.fail(cx, x.Step, "E_KERNEL_LOOP", "a kernel loop's step is a static non-zero integer (R-11-KERNEL-6)")
			}
			step = slo.Int64()
		}
		as := step
		if as < 0 {
			as = -as
		}
		trips.Add(trips, big.NewInt(as-1))
		trips.Quo(trips, big.NewInt(as))
		kc.width(cx, r.Low, llo, hhi, "the loop's range")
		lo, hi := kc.expr(cx, r.Low), kc.expr(cx, r.High)
		n := cx.tmp
		cx.tmp++
		signed := kSigned(llo, hhi)
		cmp := func(a, op, b string) string {
			if signed {
				return fmt.Sprintf("(%s %s %s)", a, op, b)
			}
			return fmt.Sprintf("(bitcast<u32>(%s) %s bitcast<u32>(%s))", a, op, b)
		}
		cx.line("{")
		cx.indent++
		cx.line("let lo%d = %s;", n, lo)
		cx.line("let hi%d = %s;", n, hi)
		cx.line("if %s {", cmp(fmt.Sprintf("lo%d", n), "<=", fmt.Sprintf("hi%d", n)))
		cx.indent++
		if step > 0 {
			cx.line("var %s: i32 = lo%d;", v, n)
		} else {
			cx.line("var %s: i32 = hi%d;", v, n)
		}
		cx.line("loop {")
		body := kc.sub(cx, x.Body)
		// the distance to the far bound, exact in u32 whatever the
		// representation (hi >= v >= lo); the step is taken only when
		// it stays within the range, so the variable never leaves it
		cx.line("  continuing {")
		if step > 0 {
			cx.line("    let done%d = bitcast<u32>(hi%d - %s) < %du;", n, n, v, step)
			cx.line("    %s = select(%s + %di, %s, done%d);", v, v, step, v, n)
		} else {
			cx.line("    let done%d = bitcast<u32>(%s - lo%d) < %du;", n, v, n, -step)
			cx.line("    %s = select(%s - %di, %s, done%d);", v, v, -step, v, n)
		}
		cx.line("    break if done%d;", n)
		cx.line("  }")
		cx.line("}")
		cx.indent--
		cx.line("}")
		cx.indent--
		cx.line("}")
		w := new(big.Int).Add(body, big.NewInt(2))
		cx.addWork(w.Mul(w, trips))
		return
	}
	it := AsList(cx.cr.TypeOf[x.Iter])
	if it == nil || it.Kind != TkSequence || it.BoundedCap <= 0 || x.Step != nil {
		kc.fail(cx, x.Iter, "E_KERNEL_LOOP", "a kernel's loops are `for` loops over a bounded range or a BoundedList (R-11-KERNEL-6)")
	}
	elem := kElem(it)
	base := kc.expr(cx, x.Iter)
	n := cx.tmp
	cx.tmp++
	cx.line("{")
	cx.indent++
	cx.line("let base%d = %s;", n, base)
	cx.line("for (var j%d: u32 = 0u; j%d < input[base%d]; j%d = j%d + 1u) {", n, n, n, n, n)
	cx.line("  let %s = %s;", v, kc.readAt(elem, fmt.Sprintf("base%d + 1u + j%d * %du", n, n, kWordCount(elem))))
	body := kc.sub(cx, x.Body)
	cx.line("}")
	cx.indent--
	cx.line("}")
	w := new(big.Int).Add(body, big.NewInt(2))
	cx.addWork(w.Mul(w, big.NewInt(it.BoundedCap)))
}

// ---- intervals (R-11-KERNEL-5) ---------------------------------------------

// ivOf is the worst-case interval of an integer expression; a failure to
// bound it is E_KERNEL_WIDTH.
func (kc *kernelCompiler) ivOf(cx *kCtx, e parse.Expr) (*big.Int, *big.Int) {
	lo, hi, ok := kc.iv(cx, e)
	if !ok {
		kc.fail(cx, e, "E_KERNEL_WIDTH", "the value of this expression has no static bound within 32 bits (R-11-KERNEL-5)")
	}
	return lo, hi
}

func (kc *kernelCompiler) iv(cx *kCtx, e parse.Expr) (*big.Int, *big.Int, bool) {
	switch x := e.(type) {
	case *parse.IntLiteral:
		v, ok := new(big.Int).SetString(strings.ReplaceAll(x.Text, "_", ""), 0)
		return v, v, ok
	case *parse.RealLiteral:
		if t := kc.realAs(cx, x); t != nil {
			if v, ok := kRealUnits(x.Text, t); ok {
				return v, v, true
			}
		}
		return nil, nil, false
	case *parse.UnaryExpr:
		if x.Op == scan.MINUS {
			lo, hi, ok := kc.iv(cx, x.X)
			if !ok {
				return nil, nil, false
			}
			return new(big.Int).Neg(hi), new(big.Int).Neg(lo), true
		}
	case *parse.BinaryExpr:
		switch x.Op {
		case scan.PLUS, scan.MINUS, scan.STAR:
			lo, hi := kc.interval(cx, x, x.Left, x.Right, x.Op)
			return lo, hi, lo != nil
		case scan.STARSTAR:
			// a static power only (R-11-KERNEL-5)
			if kc.staticInt(cx, x) {
				b1, b2, ok1 := kc.iv(cx, x.Left)
				e1, e2, ok2 := kc.iv(cx, x.Right)
				if ok1 && ok2 && b1.Cmp(b2) == 0 && e1.Cmp(e2) == 0 && e1.Sign() >= 0 && e1.Cmp(big.NewInt(128)) <= 0 {
					v := new(big.Int).Exp(b1, e1, nil)
					return v, v, true
				}
			}
		}
	case *parse.CallExpr:
		if lo, hi, ok := kc.libInterval(cx, x); ok {
			return lo, hi, true
		}
	case *parse.AttrExpr:
		if a, ok := IntIntervalOf(cx.cr, x); ok {
			return a.Lo, a.Hi, true
		}
	}
	ti := AsList(cx.cr.TypeOf[e])
	if ti == nil {
		return nil, nil, false
	}
	return kTypeBounds(ti)
}

// interval of l op r for + - *.
func (kc *kernelCompiler) interval(cx *kCtx, at parse.Node, l, r parse.Expr, op scan.TokenKind) (*big.Int, *big.Int) {
	a1, a2 := kc.ivOf(cx, l)
	b1, b2 := kc.ivOf(cx, r)
	switch op {
	case scan.PLUS:
		return new(big.Int).Add(a1, b1), new(big.Int).Add(a2, b2)
	case scan.MINUS:
		return new(big.Int).Sub(a1, b2), new(big.Int).Sub(a2, b1)
	}
	ps := []*big.Int{new(big.Int).Mul(a1, b1), new(big.Int).Mul(a1, b2), new(big.Int).Mul(a2, b1), new(big.Int).Mul(a2, b2)}
	lo, hi := ps[0], ps[0]
	for _, p := range ps[1:] {
		if p.Cmp(lo) < 0 {
			lo = p
		}
		if p.Cmp(hi) > 0 {
			hi = p
		}
	}
	return lo, hi
}

func (kc *kernelCompiler) width(cx *kCtx, n parse.Node, lo, hi *big.Int, what string) {
	if !kFits(lo, hi) {
		kc.fail(cx, n, "E_KERNEL_WIDTH", "%s lies in %s .. %s, neither within -2**31 .. 2**31 - 1 nor within 0 .. 2**32 - 1 (R-11-KERNEL-5)", what, lo, hi)
	}
}

// ---- expressions --------------------------------------------------------

// boolExpr translates a Boolean condition.
func (kc *kernelCompiler) boolExpr(cx *kCtx, e parse.Expr) string {
	return kc.expr(cx, e)
}

// intLit is the WGSL literal of an integer value (its i32 bits).
func kIntLit(v *big.Int) string {
	if v.Cmp(kI32Lo) >= 0 && v.Cmp(kI32Hi) <= 0 {
		if v.Cmp(kI32Lo) == 0 {
			return "(-2147483647i - 1i)"
		}
		return v.String() + "i"
	}
	return "bitcast<i32>(" + v.String() + "u)"
}

// compare translates a comparison of l and r (values a and b), signed or
// unsigned as their intervals place them.
func (kc *kernelCompiler) compare(cx *kCtx, l, r parse.Expr, a, b, op string) string {
	lt := AsList(cx.cr.TypeOf[l])
	if lt != nil && lt.Kind == TkReal {
		lt = AsList(cx.cr.TypeOf[r])
	}
	if lt != nil && (lt.Kind == TkBoolean) {
		return fmt.Sprintf("(%s %s %s)", a, op, b)
	}
	if lt != nil && (lt.Kind == TkGroup || lt.Kind == TkUnion || lt.Kind == TkSequence) {
		kc.fail(cx, l, "E_KERNEL_CALL", "a comparison of groups, unions or lists has no kernel translation yet (finding #2171) (R-17-KERNEL-8)")
	}
	l1, l2 := kc.ivOf(cx, l)
	r1, r2 := kc.ivOf(cx, r)
	lo, hi := l1, l2
	if r1.Cmp(lo) < 0 {
		lo = r1
	}
	if r2.Cmp(hi) > 0 {
		hi = r2
	}
	if kSigned(lo, hi) {
		return fmt.Sprintf("(%s %s %s)", a, op, b)
	}
	if lo.Sign() >= 0 && hi.Cmp(kU32Hi) <= 0 {
		return fmt.Sprintf("(bitcast<u32>(%s) %s bitcast<u32>(%s))", a, op, b)
	}
	kc.fail(cx, l, "E_KERNEL_WIDTH", "the operands of this comparison lie in %s .. %s, not within one 32-bit range (R-11-KERNEL-5)", lo, hi)
	return ""
}

var kCmpOps = map[scan.TokenKind]string{scan.EQEQ: "==", scan.SLASHEQ: "!=", scan.LT: "<", scan.GT: ">", scan.LTEQ: "<=", scan.GTEQ: ">="}

func (kc *kernelCompiler) expr(cx *kCtx, e parse.Expr) string {
	ti := AsList(cx.cr.TypeOf[e])
	// a static integer: its value (no const-expression overflow in WGSL)
	if ti != nil && kc.wtypeSafe(ti) == "i32" {
		if _, isCall := e.(*parse.CallExpr); !isCall || kc.pureStatic(cx, e) {
			if lo, hi, ok := kc.iv(cx, e); ok && lo.Cmp(hi) == 0 && kc.staticInt(cx, e) {
				return kIntLit(lo)
			}
		}
	}
	switch x := e.(type) {
	case *parse.IntLiteral:
		lo, _ := kc.ivOf(cx, x)
		return kIntLit(lo)
	case *parse.RealLiteral:
		if t := kc.realAs(cx, x); t != nil {
			if v, ok := kRealUnits(x.Text, t); ok {
				return kIntLit(v)
			}
		}
		kc.fail(cx, x, "E_KERNEL_TYPE", "this real literal is not a value of a delta type, not eligible in a kernel: GPU floating point is not correctly rounded (R-11-KERNEL-3)")
	case *parse.BoolLit:
		if x.Val {
			return "true"
		}
		return "false"
	case *parse.IdentExpr:
		return kc.ident(cx, x)
	case *parse.UnaryExpr:
		switch x.Op {
		case scan.KW_NOT:
			return "!(" + kc.expr(cx, x.X) + ")"
		case scan.MINUS:
			lo, hi := kc.ivOf(cx, x)
			kc.width(cx, x, lo, hi, "this negation")
			return "(-" + kc.expr(cx, x.X) + ")"
		}
	case *parse.BinaryExpr:
		return kc.binary(cx, x)
	case *parse.MemberExpr:
		return kc.member(cx, x)
	case *parse.CallExpr:
		return kc.call(cx, x)
	case *parse.IndexExpr:
		at := AsList(cx.cr.TypeOf[x.Array])
		if x.Via != "" || at == nil || at.Kind != TkSequence || at.BoundedCap <= 0 {
			kc.fail(cx, x, "E_KERNEL_CALL", "only a single element of a BoundedList is read by index in a kernel (R-17-KERNEL-8)")
		}
		base := kc.expr(cx, x.Array)
		idx := kc.expr(cx, x.Index)
		elem := kElem(at)
		return kc.readAt(elem, fmt.Sprintf("%s + 1u + bitcast<u32>(%s - 1i) * %du", base, idx, kWordCount(elem)))
	case *parse.AttrExpr:
		if lo, hi, ok := kc.iv(cx, x); ok && lo.Cmp(hi) == 0 {
			return kIntLit(lo)
		}
	}
	if ti != nil {
		kc.eligible(cx, e, ti, "this expression")
	}
	kc.fail(cx, e, "E_KERNEL_CALL", "this expression has no kernel translation (R-11-KERNEL-4)")
	return ""
}

// wtypeSafe is wtype without emitting structs.
func (kc *kernelCompiler) wtypeSafe(ti *TypeInfo) string {
	switch {
	case kIsRaster(ti):
		return ""
	case ti.Kind == TkBoolean:
		return "bool"
	case ti.Kind == TkGroup, ti.Kind == TkUnion:
		return "struct"
	case ti.Kind == TkSequence:
		return "u32"
	case ti.Kind == TkReal:
		return "real"
	}
	return "i32"
}

// staticInt reports an integer expression whose value is fixed at compile
// time: a literal, a constant, an attribute, or an operation over those.
func (kc *kernelCompiler) staticInt(cx *kCtx, e parse.Expr) bool {
	switch x := e.(type) {
	case *parse.IntLiteral:
		return true
	case *parse.AttrExpr:
		return true
	case *parse.UnaryExpr:
		return x.Op == scan.MINUS && kc.staticInt(cx, x.X)
	case *parse.BinaryExpr:
		return (x.Op == scan.PLUS || x.Op == scan.MINUS || x.Op == scan.STAR || x.Op == scan.STARSTAR) && kc.staticInt(cx, x.Left) && kc.staticInt(cx, x.Right)
	case *parse.IdentExpr:
		if s := cx.cr.Refs[x]; s != nil && s.Kind == SymConstant {
			_, ok := s.Decl.(*parse.ConstDecl)
			return ok
		}
	case *parse.MemberExpr:
		if s := kc.memberSym(cx, x); s != nil && s.Kind == SymConstant {
			_, ok := s.Decl.(*parse.ConstDecl)
			return ok
		}
	}
	return false
}

func (kc *kernelCompiler) pureStatic(cx *kCtx, e parse.Expr) bool { return false }

func (kc *kernelCompiler) binary(cx *kCtx, x *parse.BinaryExpr) string {
	kc.pairLiteral(cx, x.Left, x.Right)
	switch x.Op {
	case scan.KW_AND:
		return "(" + kc.expr(cx, x.Left) + " && " + kc.expr(cx, x.Right) + ")"
	case scan.KW_OR:
		return "(" + kc.expr(cx, x.Left) + " || " + kc.expr(cx, x.Right) + ")"
	case scan.KW_XOR:
		return "(" + kc.expr(cx, x.Left) + " != " + kc.expr(cx, x.Right) + ")"
	case scan.PLUS, scan.MINUS, scan.STAR:
		lt := AsList(cx.cr.TypeOf[x])
		if lt != nil && lt.Kind == TkDecimal && x.Op == scan.STAR {
			kc.fail(cx, x, "E_KERNEL_CALL", "a delta product has no kernel translation yet (finding #2172) (R-17-KERNEL-8)")
		}
		lo, hi := kc.interval(cx, x, x.Left, x.Right, x.Op)
		kc.width(cx, x, lo, hi, "this arithmetic")
		// every operand's own interval is checked where it is translated
		l, r := kc.expr(cx, x.Left), kc.expr(cx, x.Right)
		op := map[scan.TokenKind]string{scan.PLUS: "+", scan.MINUS: "-", scan.STAR: "*"}[x.Op]
		return fmt.Sprintf("(%s %s %s)", l, op, r)
	}
	if op, ok := kCmpOps[x.Op]; ok {
		return kc.compare(cx, x.Left, x.Right, kc.expr(cx, x.Left), kc.expr(cx, x.Right), op)
	}
	kc.fail(cx, x, "E_KERNEL_CALL", "this operator has no kernel translation (R-17-KERNEL-8)")
	return ""
}

// pairLiteral reads a real literal operand in the delta type of the other.
func (kc *kernelCompiler) pairLiteral(cx *kCtx, l, r parse.Expr) {
	if kc.litTypes == nil {
		kc.litTypes = map[parse.Expr]*TypeInfo{}
	}
	lt, rt := AsList(cx.cr.TypeOf[l]), AsList(cx.cr.TypeOf[r])
	if _, ok := r.(*parse.RealLiteral); ok && lt != nil && lt.Kind == TkDecimal {
		kc.litTypes[r] = lt
	}
	if _, ok := l.(*parse.RealLiteral); ok && rt != nil && rt.Kind == TkDecimal {
		kc.litTypes[l] = rt
	}
}

func (kc *kernelCompiler) memberSym(cx *kCtx, x *parse.MemberExpr) *Symbol {
	if obj, ok := x.Object.(*parse.IdentExpr); ok {
		if ps := cx.cr.Refs[obj]; ps != nil && ps.Kind == SymPackage && ps.Members != nil {
			if syms := ps.Members.Symbols[x.Member.Name]; len(syms) == 1 {
				return syms[0]
			}
		}
	}
	return nil
}

func (kc *kernelCompiler) ident(cx *kCtx, x *parse.IdentExpr) string {
	sym := cx.cr.Refs[x]
	ti := AsList(cx.cr.TypeOf[x])
	if sym != nil {
		switch sym.Kind {
		case SymParameter:
			if kIsRaster(sym.Type) {
				kc.fail(cx, x, "E_KERNEL_TYPE", "a Raster is read only as a member of the kernel's input (R-11-KERNEL-3)")
			}
			return "p_" + kIdent(x.Name.Name)
		case SymVariable:
			return kLocal(x.Name.Name)
		case SymConstant:
			if cd, ok := sym.Decl.(*parse.ConstDecl); ok {
				return kc.constant(cx, x, cd)
			}
		case SymFunction:
			if ti != nil && ti.Kind == TkFunc {
				kc.fail(cx, x, "E_KERNEL_TYPE", "a function value is not eligible in a kernel (R-11-KERNEL-3)")
			}
		}
	}
	return kc.literalName(cx, x, x.Name.Name, ti)
}

// literalName is an enumeration member or a nullary union variant.
func (kc *kernelCompiler) literalName(cx *kCtx, at parse.Expr, name string, ti *TypeInfo) string {
	if ti != nil && ti.Kind == TkEnum {
		for i, n := range ti.EnumNames {
			if n == name {
				return kIntLit(big.NewInt(int64(i)))
			}
		}
	}
	if ti != nil && ti.Kind == TkUnion {
		for i, c := range ti.Cases {
			if c.Name == name && len(c.Fields) == 0 {
				return kc.unionValue(cx, ti, i, nil)
			}
		}
	}
	if ti != nil {
		kc.eligible(cx, at, ti, name)
	}
	kc.fail(cx, at, "E_KERNEL_CALL", "%s has no kernel translation (R-11-KERNEL-4)", name)
	return ""
}

// unionValue constructs a union struct: the variant's fields from vals,
// every other field zero.
func (kc *kernelCompiler) unionValue(cx *kCtx, ut *TypeInfo, variant int, vals map[string]string) string {
	parts := []string{fmt.Sprintf("%di", variant)}
	for i, c := range ut.Cases {
		for _, f := range c.Fields {
			if i == variant && vals[f.Name] != "" {
				parts = append(parts, vals[f.Name])
			} else {
				parts = append(parts, kc.zero(f.Type))
			}
		}
	}
	return fmt.Sprintf("%s(%s)", kc.structOf(ut), strings.Join(parts, ", "))
}

func (kc *kernelCompiler) member(cx *kCtx, x *parse.MemberExpr) string {
	if s := kc.memberSym(cx, x); s != nil {
		ti := AsList(cx.cr.TypeOf[x])
		if s.Kind == SymConstant {
			if cd, ok := s.Decl.(*parse.ConstDecl); ok {
				return kc.constant(cx, x, cd)
			}
		}
		return kc.literalName(cx, x, x.Member.Name, ti)
	}
	ot := AsList(cx.cr.TypeOf[x.Object])
	if ot == nil {
		kc.fail(cx, x, "E_KERNEL_CALL", "this member has no kernel translation (R-11-KERNEL-4)")
	}
	ti := AsList(cx.cr.TypeOf[x])
	if ot.Kind == TkEnum || (ot.Kind == TkUnion && ti != nil && ti.Kind == TkUnion && x.Member.Name != "" && kc.isTypeRef(cx, x.Object)) {
		return kc.literalName(cx, x, x.Member.Name, ot)
	}
	if kIsRaster(ti) {
		// a Raster member of the input: its texture
		if ot.Kind == TkGroup && kc.k.Input == ot || kc.typeName(ot) == kc.typeName(kc.k.Input) {
			for i, t := range kc.textures {
				if t == x.Member.Name {
					return fmt.Sprintf("@tex_%d", i)
				}
			}
		}
		kc.fail(cx, x, "E_KERNEL_TYPE", "a Raster is read only as a member of the kernel's input (R-11-KERNEL-3)")
	}
	obj := kc.expr(cx, x.Object)
	switch ot.Kind {
	case TkGroup:
		return fmt.Sprintf("%s.f_%s", obj, kIdent(x.Member.Name))
	case TkUnion:
		for k := len(cx.narrow) - 1; k >= 0; k-- {
			if cx.narrow[k].subject == obj {
				v := cx.narrow[k].variant
				for _, f := range ot.Cases[v].Fields {
					if f.Name == x.Member.Name {
						return fmt.Sprintf("%s.v%d_%s", obj, v, kIdent(f.Name))
					}
				}
			}
		}
	}
	kc.fail(cx, x, "E_KERNEL_CALL", "this member read has no kernel translation (R-11-KERNEL-4)")
	return ""
}

func (kc *kernelCompiler) isTypeRef(cx *kCtx, e parse.Expr) bool {
	if id, ok := e.(*parse.IdentExpr); ok {
		if s := cx.cr.Refs[id]; s != nil && s.Kind == SymType {
			return true
		}
	}
	return false
}

// constant is a package constant read by the kernel: an integer, Boolean
// or enumeration as its value; a BoundedList as a table after the input
// words; a group or union as its struct.
func (kc *kernelCompiler) constant(cx *kCtx, at parse.Expr, cd *parse.ConstDecl) string {
	ti := AsList(cx.cr.TypeOf[at])
	kc.eligible(cx, at, ti, "the constant "+cd.Name.Name)
	v, ok := kc.constOf(cd, cx.cr)
	if !ok {
		kc.fail(cx, at, "E_KERNEL_TYPE", "the constant %s has no compile-time value the kernel can read (R-11-KERNEL-3)", cd.Name.Name)
	}
	if ti.Kind == TkSequence {
		if off, ok := kc.tableAt[cd]; ok {
			return fmt.Sprintf("%du", off)
		}
		off := kc.inputWords + int64(len(kc.tables))
		words := kc.encode(cx, at, ti, v)
		kc.tables = append(kc.tables, words...)
		kc.tableAt[cd] = off
		return fmt.Sprintf("%du", off)
	}
	return kc.staticExpr(cx, at, ti, v)
}

// staticExpr is the WGSL expression of a compile-time value of type ti.
func (kc *kernelCompiler) staticExpr(cx *kCtx, at parse.Node, ti *TypeInfo, v cteValue) string {
	ti = AsList(ti)
	switch ti.Kind {
	case TkBoolean:
		if v.b {
			return "true"
		}
		return "false"
	case TkEnum:
		return kIntLit(big.NewInt(v.i))
	case TkGroup:
		var parts []string
		for _, f := range ti.Fields {
			parts = append(parts, kc.staticExpr(cx, at, f.Type, v.fields[f.Name]))
		}
		return fmt.Sprintf("%s(%s)", kc.structOf(ti), strings.Join(parts, ", "))
	case TkDecimal:
		if v.kind == cvDec && v.dec != nil {
			return kIntLit(kDecUnits(v, ti))
		}
	}
	if v.kind == cvInt {
		if v.n != nil {
			return kIntLit(v.n)
		}
		return kIntLit(big.NewInt(v.i))
	}
	if v.kind == cvChar {
		return kIntLit(big.NewInt(int64(v.c)))
	}
	kc.fail(cx, at, "E_KERNEL_TYPE", "a constant of the type %s is not read by a kernel yet (finding #2170) (R-11-KERNEL-3)", DisplayName(kc.c.cr, ti))
	return ""
}

// kRealUnits is a real literal in units of a delta type's scale; false when
// the literal is not a whole number of units.
func kRealUnits(text string, ti *TypeInfo) (*big.Int, bool) {
	r, ok := new(big.Rat).SetString(strings.ReplaceAll(text, "_", ""))
	if !ok {
		return nil, false
	}
	r.Mul(r, new(big.Rat).SetInt(new(big.Int).Exp(big.NewInt(10), big.NewInt(int64(ti.DecScale)), nil)))
	if !r.IsInt() {
		return nil, false
	}
	return new(big.Int).Set(r.Num()), true
}

// realAs is the delta type a real literal is read in: its own type, or the
// other operand's (a comparison or arithmetic with a delta).
func (kc *kernelCompiler) realAs(cx *kCtx, e parse.Expr) *TypeInfo {
	if t := AsList(cx.cr.TypeOf[e]); t != nil && t.Kind == TkDecimal {
		return t
	}
	return kc.litTypes[e]
}

// kDecUnits is a delta value in units of its type's scale.
func kDecUnits(v cteValue, ti *TypeInfo) *big.Int {
	d := new(big.Int).Set(v.dec)
	for s := v.dscale; s < ti.DecScale; s++ {
		d.Mul(d, big.NewInt(10))
	}
	for s := v.dscale; s > ti.DecScale; s-- {
		d.Quo(d, big.NewInt(10))
	}
	return d
}

// encode is the words of a compile-time value (R-17-KERNEL-9).
func (kc *kernelCompiler) encode(cx *kCtx, at parse.Node, ti *TypeInfo, v cteValue) []uint32 {
	ti = AsList(ti)
	word := func(n *big.Int) uint32 {
		return uint32(new(big.Int).And(n, big.NewInt(0xFFFFFFFF)).Uint64())
	}
	switch ti.Kind {
	case TkBoolean:
		if v.b {
			return []uint32{1}
		}
		return []uint32{0}
	case TkEnum:
		return []uint32{uint32(v.i)}
	case TkGroup:
		var out []uint32
		for _, f := range ti.Fields {
			out = append(out, kc.encode(cx, at, f.Type, v.fields[f.Name])...)
		}
		return out
	case TkSequence:
		elem := kElem(ti)
		out := []uint32{uint32(len(v.items))}
		for _, it := range v.items {
			out = append(out, kc.encode(cx, at, elem, it)...)
		}
		for i := int64(len(v.items)); i < ti.BoundedCap; i++ {
			out = append(out, make([]uint32, kWordCount(elem))...)
		}
		return out
	case TkDecimal:
		if v.kind == cvDec {
			return []uint32{word(kDecUnits(v, ti))}
		}
	}
	switch v.kind {
	case cvInt:
		if v.n != nil {
			return []uint32{word(v.n)}
		}
		return []uint32{word(big.NewInt(v.i))}
	case cvChar:
		return []uint32{uint32(v.c)}
	}
	kc.fail(cx, at, "E_KERNEL_TYPE", "a constant table of the type %s is not read by a kernel yet (finding #2170) (R-11-KERNEL-3)", DisplayName(kc.c.cr, ti))
	return nil
}

// span of a node for diag (kept for the interface of errorf).
var _ = diag.Span{}
