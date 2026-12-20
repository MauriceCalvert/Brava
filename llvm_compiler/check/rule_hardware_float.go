package check

import "bravac/parse"

// hardwareBitwiseOps is the Hardware fixed-width family that operates on
// the *bit pattern* of an integer (§17.21): bitwise, shift, rotate,
// single-bit, and bit-count operations. The modular-arithmetic trio
// (wrap_add / wrap_sub / wrap_mul) is intentionally excluded — those are
// arithmetic, and HW-9 governs the bitwise family specifically.
var hardwareBitwiseOps = map[string]bool{
	"bit_and": true, "bit_or": true, "bit_xor": true, "bit_not": true,
	"shift_left": true, "shift_right": true,
	"rotate_left": true, "rotate_right": true,
	"bit": true, "set_bit": true, "clear_bit": true, "toggle_bit": true,
	"count_ones": true, "count_zeros": true,
	"count_leading_zeros": true, "count_trailing_zeros": true,
}

// ruleHardwareFloatBitwise enforces R-17-HW-9 / §17.21: the Hardware
// bitwise / shift / rotate / single-bit / count operations are not
// defined on the floating-point types Float32 / Float64. Applying one to
// a Float (TkReal) operand is a type error.
//
// Recognises both the qualified `Hardware.bit_or(...)` form and the bare
// `bit_or(...)` form (the runtime/stdlib uses the latter). The bare form
// is only considered when it resolves to a universe builtin (Decl == nil)
// so a user function that happens to share one of these names is not
// clobbered. Reuses the generic E_TYPE code — no new diagnostic.
func (c *checker) ruleHardwareFloatBitwise(call *parse.CallExpr) {
	if call == nil || len(call.Args) == 0 {
		return
	}
	var op string
	switch f := call.Func.(type) {
	case *parse.MemberExpr:
		obj, ok := f.Object.(*parse.IdentExpr)
		// Finding #329: the `Bits.` package qualification is the §17.4a
		// user-facing spelling and was not covered — `Bits.bit_and` on
		// a digits operand was accepted and silently produced 0.
		if !ok || (obj.Name.Name != "Hardware" && obj.Name.Name != "Bits") {
			return
		}
		op = f.Member.Name
	case *parse.IdentExpr:
		// A bare name bound to a USER FunctionDecl (one with a body)
		// is the user's function; the body-less stdlib Bits decl (or
		// an unbound name) is the builtin and is checked (finding #329
		// — `use Bits` binds the bare name to the stdlib decl, whose
		// non-nil Decl used to skip the rule entirely).
		if sym, ok := c.cr.Refs[f]; ok && sym != nil {
			if fd, ok2 := sym.Decl.(*parse.FunctionDecl); ok2 && fd != nil && fd.Body != nil {
				return
			}
		}
		op = f.Name.Name
	default:
		return
	}
	if !hardwareBitwiseOps[op] {
		return
	}
	at := c.cr.TypeOf[call.Args[0].Value]
	if at == nil {
		return
	}
	switch at.Kind {
	case TkReal:
		c.errorf(call.Span, "E_TYPE",
			"bitwise operations are not defined on floating-point types "+
				"(Float32 / Float64 / digits); R-17-HW-9")
	case TkDecimal:
		// Finding #329 (delta facet): §17.4a applies the Bits family to
		// Byte, bounded range subtypes, and Count — a fixed-point real
		// is not a bit-pattern operand.
		c.errorf(call.Span, "E_TYPE",
			"bitwise operations are not defined on delta (fixed-point) types; §17.4a")
	}
}
