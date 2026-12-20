package check

import (
	"fmt"
	"math/big"
	"strings"

	"bravac/parse"
)

// Calls inside a kernel (R-11-KERNEL-4, R-17-KERNEL-8): a construction, a
// conversion, a kernel-library operation, or a call of a top-level
// function with an eligible body.

// calleeSym is the symbol a call names.
func (kc *kernelCompiler) calleeSym(cx *kCtx, x *parse.CallExpr) *Symbol {
	if s := cx.cr.Overload[x]; s != nil {
		return s
	}
	switch f := x.Func.(type) {
	case *parse.IdentExpr:
		return cx.cr.Refs[f]
	case *parse.MemberExpr:
		return kc.memberSym(cx, f)
	}
	return nil
}

// libName is the package and name of a library call ("" for a program's).
func (kc *kernelCompiler) libName(cx *kCtx, x *parse.CallExpr, sym *Symbol) (string, string) {
	if m, ok := x.Func.(*parse.MemberExpr); ok {
		if obj, ok := m.Object.(*parse.IdentExpr); ok {
			if ps := cx.cr.Refs[obj]; ps != nil && ps.Kind == SymPackage {
				return ps.Name, m.Member.Name
			}
		}
	}
	name := ""
	if id, ok := x.Func.(*parse.IdentExpr); ok {
		name = id.Name.Name
	}
	if sym != nil {
		if sym.File != nil {
			return filePackage(sym.File), sym.Name
		}
		if fd, ok := sym.Decl.(*parse.FunctionDecl); ok {
			if o := ownerCR(kc.c.cr, fd); o != nil && o != kc.c.cr {
				return "?", sym.Name
			}
		}
		if sym.Kind == SymBuiltin {
			return "Core", sym.Name
		}
	}
	return "", name
}

// arg is the i-th argument's value, by name when named.
func kArg(x *parse.CallExpr, i int, name string) parse.Expr {
	for _, a := range x.Args {
		if a.Name.Name == name && name != "" {
			return a.Value
		}
	}
	if i < len(x.Args) && x.Args[i].Name.Name == "" {
		return x.Args[i].Value
	}
	if i < len(x.Args) {
		return x.Args[i].Value
	}
	return nil
}

func (kc *kernelCompiler) call(cx *kCtx, x *parse.CallExpr) string {
	ti := AsList(cx.cr.TypeOf[x])
	sym := kc.calleeSym(cx, x)
	if sym != nil && sym.Kind == SymType {
		return kc.construct(cx, x, sym, ti)
	}
	if ti != nil && ti.Kind == TkUnion {
		name := ""
		switch f := x.Func.(type) {
		case *parse.IdentExpr:
			name = f.Name.Name
		case *parse.MemberExpr:
			name = f.Member.Name
		}
		for i, c := range ti.Cases {
			if c.Name == name && !c.Member {
				vals := map[string]string{}
				for j, f := range c.Fields {
					a := kArg(x, j, f.Name)
					if a == nil {
						kc.fail(cx, x, "E_KERNEL_CALL", "a variant construction with a defaulted member has no kernel translation (R-11-KERNEL-4)")
					}
					vals[f.Name] = kc.valueAs(cx, a, f.Type)
				}
				return kc.unionValue(cx, ti, i, vals)
			}
		}
	}
	if sym != nil && (sym.Kind == SymParameter || sym.Kind == SymVariable || sym.Kind == SymField) {
		kc.fail(cx, x, "E_KERNEL_CALL", "a kernel does not call a function value (R-11-KERNEL-4)")
	}
	pkg, name := kc.libName(cx, x, sym)
	if name == "say" {
		kc.fail(cx, x, "E_KERNEL_CALL", "say has no kernel translation (R-11-KERNEL-7)")
	}
	if v, ok := kc.library(cx, x, pkg, name); ok {
		cx.addWork(big.NewInt(4))
		return v
	}
	var fd *parse.FunctionDecl
	if sym != nil {
		fd, _ = sym.Decl.(*parse.FunctionDecl)
	}
	if fd == nil {
		kc.fail(cx, x, "E_KERNEL_CALL", "%s is not a top-level function nor a kernel-library operation (R-11-KERNEL-4)", name)
	}
	if fd.IsSeparate || fd.IsExternal || fd.Body == nil {
		kc.fail(cx, x, "E_KERNEL_CALL", "a kernel does not call the gateway, separate or external function %s (R-11-KERNEL-4)", fd.Name.Name)
	}
	if kc.c.isNestedDecl(fd) {
		kc.fail(cx, x, "E_KERNEL_CALL", "a kernel does not call the nested function %s (R-11-KERNEL-4)", fd.Name.Name)
	}
	if pkg == "Math" || pkg == "Bits" || pkg == "Discrete" || pkg == "Image" {
		kc.fail(cx, x, "E_KERNEL_CALL", "%s.%s is not in the kernel library (R-17-KERNEL-8)", pkg, name)
	}
	callee := kc.function(fd, cx)
	cx.addWork(new(big.Int).Add(callee.work, big.NewInt(1)))
	fsym := ownerCR(kc.c.cr, fd).Symbols[fd]
	var args []string
	for i, p := range fd.Params {
		a := kArg(x, i, p.Name.Name)
		if a == nil {
			kc.fail(cx, x, "E_KERNEL_CALL", "a call with a defaulted argument has no kernel translation (R-11-KERNEL-4)")
		}
		args = append(args, kc.valueAs(cx, a, fsym.Type.Params[i]))
	}
	return fmt.Sprintf("%s(%s)", callee.name, strings.Join(args, ", "))
}

// construct is a group construction or a scalar conversion T(x).
func (kc *kernelCompiler) construct(cx *kCtx, x *parse.CallExpr, sym *Symbol, ti *TypeInfo) string {
	if ti == nil {
		ti = sym.Type
	}
	ti = AsList(ti)
	kc.eligible(cx, x, ti, "the value constructed")
	if ti.Kind != TkGroup {
		if len(x.Args) != 1 {
			kc.fail(cx, x, "E_KERNEL_CALL", "this construction has no kernel translation (R-11-KERNEL-4)")
		}
		// a conversion: the value, proven within T when the unit was accepted
		return kc.expr(cx, x.Args[0].Value)
	}
	gd, _ := sym.Decl.(*parse.GroupDecl)
	var parts []string
	for i, f := range ti.Fields {
		a := kArg(x, i, f.Name)
		if a == nil && x.Args != nil {
			// positional arguments fill fields in order
			named := false
			for _, ar := range x.Args {
				if ar.Name.Name != "" {
					named = true
				}
			}
			if !named && i < len(x.Args) {
				a = x.Args[i].Value
			}
		}
		if a == nil || (len(x.Args) > 0 && x.Args[0].Name.Name != "" && !kHasArg(x, f.Name)) {
			a = nil
			if gd != nil {
				for _, fdef := range gd.Fields {
					if fdef.Name.Name == f.Name && fdef.Default != nil {
						parts = append(parts, kc.literalDefault(cx, x, fdef.Default, f.Type))
					}
				}
			}
			if len(parts) != i+1 {
				kc.fail(cx, x, "E_KERNEL_CALL", "the construction of %s with the defaulted member %s has no kernel translation (R-11-KERNEL-4)", sym.Name, f.Name)
			}
			continue
		}
		if kIsRaster(f.Type) {
			kc.fail(cx, x, "E_KERNEL_TYPE", "a value holding a Raster is not constructed in a kernel (R-11-KERNEL-3)")
		}
		parts = append(parts, kc.valueAs(cx, a, f.Type))
	}
	return fmt.Sprintf("%s(%s)", kc.structOf(ti), strings.Join(parts, ", "))
}

func kHasArg(x *parse.CallExpr, name string) bool {
	for _, a := range x.Args {
		if a.Name.Name == name {
			return true
		}
	}
	return false
}

// literalDefault is a field default: a literal (a default is checked in
// its own unit; a kernel reads the literal ones).
func (kc *kernelCompiler) literalDefault(cx *kCtx, at parse.Node, e parse.Expr, ti *TypeInfo) string {
	switch d := e.(type) {
	case *parse.IntLiteral:
		v, ok := new(big.Int).SetString(strings.ReplaceAll(d.Text, "_", ""), 0)
		if ok {
			return kIntLit(v)
		}
	case *parse.UnaryExpr:
		if lit, ok := d.X.(*parse.IntLiteral); ok {
			v, ok := new(big.Int).SetString(strings.ReplaceAll(lit.Text, "_", ""), 0)
			if ok {
				return kIntLit(v.Neg(v))
			}
		}
	case *parse.BoolLit:
		if d.Val {
			return "true"
		}
		return "false"
	}
	kc.fail(cx, at, "E_KERNEL_CALL", "a member default that is not a literal has no kernel translation (R-11-KERNEL-4)")
	return ""
}

// texture is the texture index a Raster argument names.
func (kc *kernelCompiler) texture(cx *kCtx, e parse.Expr) string {
	v := kc.expr(cx, e)
	if !strings.HasPrefix(v, "@tex_") {
		kc.fail(cx, e, "E_KERNEL_TYPE", "a Raster is read only as a member of the kernel's input (R-11-KERNEL-3)")
	}
	return strings.TrimPrefix(v, "@")
}

// texel emits (once) the reading of texture t at a place inside it.
func (kc *kernelCompiler) texel(t string) string {
	px := "S_Pixel"
	name := "brava_texel_" + t
	return kc.helper(name, fmt.Sprintf("fn %s(column: i32, row: i32) -> %s {\n"+
		"  let t = textureLoad(%s, vec2<i32>(column - 1i, row - 1i), 0);\n"+
		"  return %s(bitcast<i32>(t.x), bitcast<i32>(t.y), bitcast<i32>(t.z), bitcast<i32>(t.w));\n}\n", name, px, t, px))
}

// unsignedPair reports whether two operands are read as u32 (else i32);
// operands spanning both ranges are E_KERNEL_WIDTH.
func (kc *kernelCompiler) unsignedPair(cx *kCtx, at parse.Node, es ...parse.Expr) bool {
	var lo, hi *big.Int
	for _, e := range es {
		a, b := kc.ivOf(cx, e)
		if lo == nil || a.Cmp(lo) < 0 {
			lo = a
		}
		if hi == nil || b.Cmp(hi) > 0 {
			hi = b
		}
	}
	if kSigned(lo, hi) {
		return false
	}
	if lo.Sign() >= 0 && hi.Cmp(kU32Hi) <= 0 {
		return true
	}
	kc.fail(cx, at, "E_KERNEL_WIDTH", "the operands lie in %s .. %s, not within one 32-bit range (R-11-KERNEL-5)", lo, hi)
	return false
}

// library translates a kernel-library operation (R-17-KERNEL-8).
func (kc *kernelCompiler) library(cx *kCtx, x *parse.CallExpr, pkg, name string) (string, bool) {
	a := func(i int) parse.Expr {
		if i >= len(x.Args) {
			kc.fail(cx, x, "E_KERNEL_CALL", "%s has no kernel translation with these arguments (R-17-KERNEL-8)", name)
		}
		return x.Args[i].Value
	}
	argT := func(i int) *TypeInfo { return AsList(cx.cr.TypeOf[a(i)]) }
	switch pkg {
	case "Math", "Core", "":
		if pkg == "" && cx.cr.Overload[x] != nil {
			return "", false // a program's own function of that name
		}
		switch name {
		case "quotient", "remainder":
			if t := argT(0); t != nil && (t.Kind == TkDecimal || t.Kind == TkReal) {
				break
			}
			lo, hi := kc.ivOf(cx, x)
			kc.width(cx, x, lo, hi, "this "+name)
			l, r := kc.expr(cx, a(0)), kc.expr(cx, a(1))
			if kc.unsignedPair(cx, x, a(0), a(1)) {
				op := "/"
				if name == "remainder" {
					op = "%"
				}
				return fmt.Sprintf("bitcast<i32>(bitcast<u32>(%s) %s bitcast<u32>(%s))", l, op, r), true
			}
			// non-negative over positive: truncating division is Euclidean
			if a1, _, ok := kc.iv(cx, a(0)); ok && a1.Sign() >= 0 {
				if b1, _, ok := kc.iv(cx, a(1)); ok && b1.Sign() > 0 {
					op := "/"
					if name == "remainder" {
						op = "%"
					}
					return fmt.Sprintf("(%s %s %s)", l, op, r), true
				}
			}
			if name == "quotient" {
				return kc.helper("brava_quotient", "fn brava_quotient(a: i32, b: i32) -> i32 {\n  let q = a / b;\n  if (a - q * b < 0i) {\n    if (b > 0i) {\n      return q - 1i;\n    }\n    return q + 1i;\n  }\n  return q;\n}\n") + "(" + l + ", " + r + ")", true
			}
			return kc.helper("brava_remainder", "fn brava_remainder(a: i32, b: i32) -> i32 {\n  let r = a % b;\n  if (r < 0i) {\n    if (b > 0i) {\n      return r + b;\n    }\n    return r - b;\n  }\n  return r;\n}\n") + "(" + l + ", " + r + ")", true
		case "abs":
			if t := argT(0); t != nil && (t.Kind == TkReal) {
				break
			}
			lo, hi := kc.ivOf(cx, x)
			kc.width(cx, x, lo, hi, "this abs")
			return "abs(" + kc.expr(cx, a(0)) + ")", true
		case "min", "max":
			if t := argT(0); t != nil && t.Kind == TkReal {
				break
			}
			l, r := kc.expr(cx, a(0)), kc.expr(cx, a(1))
			if kc.unsignedPair(cx, x, a(0), a(1)) {
				return fmt.Sprintf("bitcast<i32>(%s(bitcast<u32>(%s), bitcast<u32>(%s)))", name, l, r), true
			}
			return fmt.Sprintf("%s(%s, %s)", name, l, r), true
		case "clamp":
			if t := argT(0); t != nil && t.Kind == TkReal {
				break
			}
			v, lo, hi := kc.expr(cx, a(0)), kc.expr(cx, a(1)), kc.expr(cx, a(2))
			if kc.unsignedPair(cx, x, a(0), a(1), a(2)) {
				return fmt.Sprintf("bitcast<i32>(min(max(bitcast<u32>(%s), bitcast<u32>(%s)), bitcast<u32>(%s)))", v, lo, hi), true
			}
			return fmt.Sprintf("min(max(%s, %s), %s)", v, lo, hi), true
		case "sign":
			if t := argT(0); t != nil && t.Kind == TkReal {
				break
			}
			v := kc.expr(cx, a(0))
			return fmt.Sprintf("select(select(0i, 1i, %s > 0i), -1i, %s < 0i)", v, v), true
		case "count":
			if t := argT(0); t != nil && t.Kind == TkSequence && t.BoundedCap > 0 && len(x.Args) == 1 {
				return "bitcast<i32>(input[" + kc.expr(cx, a(0)) + "])", true
			}
		}
	case "Discrete":
		switch name {
		case "ordinal":
			if t := argT(0); t != nil && t.Kind == TkEnum && !t.EnumSubset {
				// 1-based (R-02-ATTR); the stored value is 0-based
				return "(" + kc.expr(cx, a(0)) + " + 1i)", true
			}
			kc.fail(cx, x, "E_KERNEL_CALL", "Discrete.ordinal of a non-enumeration has no kernel translation yet (finding #2173) (R-17-KERNEL-8)")
		case "succ", "pred":
			op := "+"
			if name == "pred" {
				op = "-"
			}
			return "(" + kc.expr(cx, a(0)) + " " + op + " 1i)", true
		case "val":
			t := AsList(cx.cr.TypeOf[x])
			if (t == nil || t.Kind != TkEnum) && len(x.Args) == 2 {
				t = AsList(cx.cr.TypeOf[x.Args[0].Value])
			}
			if t != nil && t.Kind == TkEnum && !t.EnumSubset && len(x.Args) == 2 {
				return "(" + kc.expr(cx, a(1)) + " - 1i)", true
			}
			kc.fail(cx, x, "E_KERNEL_CALL", "Discrete.val of a non-enumeration has no kernel translation yet (finding #2173) (R-17-KERNEL-8)")
		}
	case "Image":
		switch name {
		case "width", "height":
			t := kc.texture(cx, a(0))
			c := "x"
			if name == "height" {
				c = "y"
			}
			return fmt.Sprintf("bitcast<i32>(textureDimensions(%s).%s)", t, c), true
		case "holds":
			t := kc.texture(cx, a(0))
			p := kc.expr(cx, a(1))
			return fmt.Sprintf("(%s.f_column <= bitcast<i32>(textureDimensions(%s).x) && %s.f_row <= bitcast<i32>(textureDimensions(%s).y))", p, t, p, t), true
		case "pixel":
			t := kc.texture(cx, a(0))
			p := kc.expr(cx, a(1))
			kc.structOf(AsList(cx.cr.TypeOf[x]))
			n := cx.tmp
			cx.tmp++
			cx.line("let pt%d = %s;", n, p)
			return fmt.Sprintf("%s(pt%d.f_column, pt%d.f_row)", kc.texel(t), n, n), true
		case "pixel_clamped":
			t := kc.texture(cx, a(0))
			col, row := kc.expr(cx, a(1)), kc.expr(cx, a(2))
			kc.structOf(AsList(cx.cr.TypeOf[x]))
			return fmt.Sprintf("%s(clamp(%s, 1i, bitcast<i32>(textureDimensions(%s).x)), clamp(%s, 1i, bitcast<i32>(textureDimensions(%s).y)))", kc.texel(t), col, t, row, t), true
		case "blend", "linear_to_srgb", "SRGB_TO_LINEAR":
			kc.fail(cx, x, "E_KERNEL_CALL", "Image.%s has no kernel translation yet (finding #2173) (R-17-KERNEL-8)", name)
		}
	case "Bits":
		kc.fail(cx, x, "E_KERNEL_CALL", "Bits.%s has no kernel translation yet (finding #2173) (R-17-KERNEL-8)", name)
	}
	if name == "round" {
		kc.fail(cx, x, "E_KERNEL_CALL", "round has no kernel translation yet (finding #2172) (R-17-KERNEL-8)")
	}
	return "", false
}

// libInterval is the interval of a kernel-library operation's result.
func (kc *kernelCompiler) libInterval(cx *kCtx, x *parse.CallExpr) (*big.Int, *big.Int, bool) {
	sym := kc.calleeSym(cx, x)
	pkg, name := kc.libName(cx, x, sym)
	if pkg == "Discrete" && name == "ordinal" && len(x.Args) == 1 {
		if t := AsList(cx.cr.TypeOf[x.Args[0].Value]); t != nil && t.Kind == TkEnum {
			return big.NewInt(1), big.NewInt(int64(len(t.EnumNames))), true
		}
	}
	if pkg == "Image" && (name == "width" || name == "height") {
		return big.NewInt(1), big.NewInt(65_535), true
	}
	if pkg != "Math" && pkg != "Core" && pkg != "" {
		if sym != nil && sym.Kind == SymType && len(x.Args) == 1 {
			// a conversion T(x): x's interval within T's
			ti := AsList(cx.cr.TypeOf[x])
			lo, hi, ok := kc.iv(cx, x.Args[0].Value)
			tl, th, tok := kTypeBounds(ti)
			if ok && tok {
				return kMaxI(lo, tl), kMinI(hi, th), true
			}
		}
		return nil, nil, false
	}
	if sym != nil && sym.Kind == SymType && len(x.Args) == 1 {
		ti := AsList(cx.cr.TypeOf[x])
		lo, hi, ok := kc.iv(cx, x.Args[0].Value)
		tl, th, tok := kTypeBounds(ti)
		if ok && tok {
			return kMaxI(lo, tl), kMinI(hi, th), true
		}
	}
	arg := func(i int) (*big.Int, *big.Int, bool) {
		if i >= len(x.Args) {
			return nil, nil, false
		}
		return kc.iv(cx, x.Args[i].Value)
	}
	switch name {
	case "remainder":
		b1, b2, ok := arg(1)
		if !ok {
			return nil, nil, false
		}
		m := new(big.Int).Abs(b1)
		if n := new(big.Int).Abs(b2); n.Cmp(m) > 0 {
			m = n
		}
		a1, a2, ok := arg(0)
		if ok && a1.Sign() >= 0 && a2.Cmp(m) < 0 {
			return a1, a2, true
		}
		return big.NewInt(0), m.Sub(m, big.NewInt(1)), true
	case "quotient":
		a1, a2, ok1 := arg(0)
		b1, b2, ok2 := arg(1)
		if !ok1 || !ok2 {
			return nil, nil, false
		}
		// |q| <= |a| / min |b| + 1, the divisor proven non-zero
		mb := new(big.Int)
		if b1.Sign() > 0 {
			mb.Set(b1)
		} else if b2.Sign() < 0 {
			mb.Abs(b2)
		} else {
			mb.SetInt64(1)
		}
		ma := new(big.Int).Abs(a1)
		if n := new(big.Int).Abs(a2); n.Cmp(ma) > 0 {
			ma = n
		}
		q := new(big.Int).Quo(ma, mb)
		q.Add(q, big.NewInt(1))
		if a1.Sign() >= 0 && b1.Sign() > 0 {
			return big.NewInt(0), new(big.Int).Quo(a2, b1), true
		}
		return new(big.Int).Neg(q), q, true
	case "abs":
		a1, a2, ok := arg(0)
		if !ok {
			return nil, nil, false
		}
		if a1.Sign() >= 0 {
			return a1, a2, true
		}
		m := new(big.Int).Abs(a1)
		if a2.Cmp(m) > 0 {
			m = a2
		}
		return big.NewInt(0), m, true
	case "min", "max", "clamp":
		var lo, hi *big.Int
		for i := range x.Args {
			a1, a2, ok := arg(i)
			if !ok {
				return nil, nil, false
			}
			if lo == nil || a1.Cmp(lo) < 0 {
				lo = a1
			}
			if hi == nil || a2.Cmp(hi) > 0 {
				hi = a2
			}
		}
		return lo, hi, lo != nil
	case "sign":
		return big.NewInt(-1), big.NewInt(1), true
	}
	return nil, nil, false
}

func kMaxI(a, b *big.Int) *big.Int {
	if a.Cmp(b) >= 0 {
		return a
	}
	return b
}

func kMinI(a, b *big.Int) *big.Int {
	if a.Cmp(b) <= 0 {
		return a
	}
	return b
}
