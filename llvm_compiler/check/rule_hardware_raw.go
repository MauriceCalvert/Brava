package check

import (
	"bravac/parse"
)

// Hardware.Raw (§17.21, R-17-HW-13/14; finding #572): one message's bits,
// built by a gateway from bytes or from foreign memory and turned back
// into bytes. Raw is opaque: its operations are its three constructors,
// `to_bytes`, `bit_length`, and `decode` / `encode` (the layout codec,
// shared with Layout §17.32).

// IsHardwareRaw reports whether ti is Hardware.Raw.
func IsHardwareRaw(ti *TypeInfo) bool {
	return ti != nil && ti.HardwareName == "Raw"
}

// hardwareRawFns are the Hardware functions over Raw besides its
// constructors.
var hardwareRawFns = map[string]bool{"decode": true, "encode": true, "to_bytes": true, "bit_length": true}

// isHardwareMemberScope reports whether s is the Hardware package's scope.
func isHardwareMemberScope(s *Scope) bool {
	if s == nil {
		return false
	}
	raw := s.Symbols["Raw"]
	return len(raw) > 0 && raw[0] != nil && IsHardwareRaw(raw[0].Type)
}

// HardwareRawOp names the Hardware Raw operation x calls: "Raw" (a
// constructor), "decode", "encode", "to_bytes", "bit_length"; "" for any
// other call.
func HardwareRawOp(cr *CheckResult, x *parse.CallExpr) string {
	var sym *Symbol
	var name string
	switch f := x.Func.(type) {
	case *parse.MemberExpr:
		obj, ok := f.Object.(*parse.IdentExpr)
		if !ok {
			return ""
		}
		pkg := cr.Refs[obj]
		if pkg == nil || pkg.Kind != SymPackage || pkg.Name != "Hardware" || pkg.Members == nil {
			return ""
		}
		name = f.Member.Name
		sym = pkg.Members.Lookup(name)
	case *parse.IdentExpr:
		name = f.Name.Name
		sym = cr.Refs[f]
	default:
		return ""
	}
	if sym == nil {
		return ""
	}
	if sym.Kind == SymType && IsHardwareRaw(sym.Type) && name == "Raw" {
		return "Raw"
	}
	if sym.Kind == SymFunction && sym.Decl == nil && hardwareRawFns[name] && isHardwareMemberScope(sym.Scope) {
		return name
	}
	return ""
}

// hardwareRawType is the Hardware.Raw TypeInfo.
func (c *checker) hardwareRawType() *TypeInfo {
	for s := c.scope; s != nil; s = s.Parent {
		if p := s.Packages["Hardware"]; p != nil && p.Members != nil {
			if r := p.Members.Lookup("Raw"); r != nil {
				return r.Type
			}
		}
	}
	return nil
}

// hardwareRawCall types and checks a call of a Raw operation (E_TYPE on
// a wrong argument shape). nil when x is no such call.
func (c *checker) hardwareRawCall(x *parse.CallExpr) *TypeInfo {
	op := HardwareRawOp(c.cr, x)
	if op == "" {
		return nil
	}
	rawT := c.hardwareRawType()
	argT := func(i int) *TypeInfo {
		if i >= len(x.Args) {
			return nil
		}
		return c.cr.TypeOf[x.Args[i].Value]
	}
	isInt := func(t *TypeInfo) bool {
		return t == nil || t.Kind == TkBad || isNumeric(t.Kind) && t.Kind != TkReal
	}
	isBytes := func(t *TypeInfo) bool {
		return t == nil || t.Kind == TkBad || t.Kind == TkSequence && !IsHardwareRaw(t) && !IsCodePointList(t) // (a List of code points, a String, is no List(Byte))
	}
	isRaw := func(t *TypeInfo) bool {
		return t == nil || t.Kind == TkBad || IsHardwareRaw(t)
	}
	switch op {
	case "Raw":
		ok := false
		switch len(x.Args) {
		case 1:
			ok = isBytes(argT(0))
		case 2:
			// Raw(bytes, bits) or Raw(address, length).
			a := argT(0)
			ok = (isBytes(a) || a != nil && a.Kind == TkIntegral) && isInt(argT(1))
		}
		if !ok {
			c.errorf(x.Span, "E_TYPE",
				"Hardware.Raw takes `(bytes: List(Byte))`, `(bytes: List(Byte), bits: Count)` or `(address: Hardware.Pointer, length: Hardware.Size)` (R-17-HW-14)")
		}
		return rawT
	case "to_bytes", "bit_length":
		if len(x.Args) != 1 || !isRaw(argT(0)) {
			c.errorf(x.Span, "E_TYPE", "Hardware.%s takes one Hardware.Raw (R-17-HW-14)", op)
		}
		if op == "bit_length" {
			if s := c.scope.Lookup("Count"); s != nil && s.Kind == SymType {
				return s.Type
			}
			return nil
		}
		if lb := c.scope.Lookup("List"); lb != nil && lb.Type != nil {
			if bs := c.scope.Lookup("Byte"); bs != nil && bs.Type != nil {
				return instantiate(c.cr, lb.Type, []*TypeInfo{bs.Type})
			}
		}
		return nil
	case "decode":
		if len(x.Args) != 2 || !isRaw(argT(1)) {
			c.errorf(x.Span, "E_TYPE", "Hardware.decode takes a type and a Hardware.Raw: `Hardware.decode(T, raw)` (R-17-HW-13)")
			return nil
		}
	case "encode":
		if len(x.Args) != 1 {
			c.errorf(x.Span, "E_TYPE", "Hardware.encode takes one value: `Hardware.encode(value)` (R-17-HW-13)")
			return nil
		}
	}
	// decode / encode: the Layout codec over Raw.
	t := LayoutCallType(c.cr, x, op)
	if t == nil || t.Kind == TkBad || t.Kind == TkTypeParam {
		return nil
	}
	if what := LayoutMissing(t); what != "" {
		c.errorf(parse.NodeSpan(x), "E_LAYOUT",
			"Hardware.%s of a type containing %s, which has no default layout: give the type an explicit layout (R-16-LAYOUT-7)", op, what)
		return nil
	}
	if op == "encode" && !LayoutEncodeIsPartial(t) {
		return rawT
	}
	errName := "LayoutDecodeError"
	if op == "encode" {
		errName = "LayoutEncodeError"
	}
	var errT *TypeInfo
	if lp := c.scope.Lookup("Layout"); lp != nil && lp.Kind == SymPackage && lp.Members != nil {
		if s := lp.Members.Lookup(errName); s != nil && s.Kind == SymType {
			errT = s.Type
		}
	}
	resultBase := c.scope.Lookup("Result")
	if errT == nil || resultBase == nil || resultBase.Type == nil {
		c.errorf(x.Span, "E_TYPE",
			"Hardware.%s returns a Result over Layout's %s: the gateway needs `use Layout` (R-17-HW-13)", op, errName)
		return nil
	}
	if op == "decode" {
		return instantiate(c.cr, resultBase.Type, []*TypeInfo{t, errT})
	}
	return instantiate(c.cr, resultBase.Type, []*TypeInfo{rawT, errT})
}
