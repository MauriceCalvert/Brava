package lower

// Single-precision `digits` values (R-02-FLOAT-1, finding #606).
//
// A `digits 1..6` type (Hardware.Float32 among them) is IEEE binary32.
// The backend keeps its values in the same double registers and slots
// as every other `digits` value, with one invariant: each value is
// exactly a binary32 value. Every operation that produces one — the
// arithmetic operators, a literal, a call result, a conversion — produces
// a binary32 value. Real literals are parsed directly in that format.
// For `+ - * /` and `sqrt`, rounding a binary64 result to binary32
// (`fptrunc` then `fpext`, ties to even) equals the correctly rounded
// binary32 operation: binary64 carries more than 2p + 2 bits of a
// binary32 significand, so rounding the correctly rounded binary64
// result again to binary32 never differs from rounding the exact result
// once. Storage, comparison, the C boundary (where Hardware.Float32 is a
// C float) and conversion to a wider type are then exact.

import (
	"fmt"
	"math"
	"strings"

	"bravac/check"
	"bravac/parse"
)

// realImmediate emits a correctly rounded binary32 literal as the exact double
// that carries it in the generated code. LLVM would first round a decimal
// spelling to binary64, which can land on the wrong side of a binary32 tie.
func realImmediate(text string, single bool) value {
	if single {
		if f, err := check.ParseRealLiteral(text, true); err == nil {
			// The checker retains a wider value on overflow. In the emitter
			// that value rounds to infinity, as it would with LLVM fptrunc.
			f = float64(float32(f))
			return value{reg: fmt.Sprintf("0x%016X", math.Float64bits(f)), ty: "double"}
		}
	}
	return value{reg: normaliseRealLiteral(text), ty: "double"}
}

// roundSingle rounds a double register to the nearest binary32 value
// (ties to even) and returns it widened back to double.
func (l *lowerer) roundSingle(reg string) string {
	f := l.b.FreshReg()
	l.b.Emit("%s = fptrunc double %s to float", f, reg)
	d := l.b.FreshReg()
	l.b.Emit("%s = fpext float %s to double", d, f)
	return d
}

// singleResult applies roundSingle to v when its type ti is a
// digits 1..6 type held in a double.
func (l *lowerer) singleResult(v value, ti *check.TypeInfo) value {
	if v.ty != "double" || !check.IsSingle(ti) {
		return v
	}
	return value{reg: l.roundSingle(v.reg), ty: "double"}
}

// emitRoundSingleMode rounds the double in reg to a binary32 value in
// the Math.Rounding mode held by the i64 register mode
// (`round(x, to = T, mode = m)` with a digits 1..6 T).
func (l *lowerer) emitRoundSingleMode(reg, mode string) string {
	l.ensureRoundSingleHelper()
	r := l.b.FreshReg()
	l.b.Emit("%s = call double @brava_round_single(double %s, i64 %s)", r, reg, mode)
	return r
}

func (l *lowerer) ensureRoundSingleHelper() {
	for _, g := range l.b.Mod.Globals {
		if g == roundSingleHelper {
			return
		}
	}
	l.ensureLLVMDecl("@llvm.fabs.f64", "double @llvm.fabs.f64(double)")
	l.b.Mod.AddGlobal(roundSingleHelper)
}

// roundSingleHelper: d rounded to binary32 in mode m, the Math.Rounding
// ordinal (HalfEven, HalfUp, HalfDown, Floor, Ceiling, Truncate,
// AwayFromZero). n is the nearest binary32 (ties to even); when it is
// not d itself, o is the binary32 neighbour of n on d's other side, so
// d lies strictly between n and o. The differences d - lo and hi - d
// are exact in binary64, so a tie is detected exactly.
var roundSingleHelper = `define private double @brava_round_single(double %d, i64 %m) {
entry:
  %n = fptrunc double %d to float
  %e = fpext float %n to double
  %exact = fcmp oeq double %e, %d
  br i1 %exact, label %same, label %between
same:
  ret double %e
between:
  %ae = call double @llvm.fabs.f64(double %e)
  %ad = call double @llvm.fabs.f64(double %d)
  %inward = fcmp olt double %ae, %ad
  %nb = bitcast float %n to i32
  %up = add i32 %nb, 1
  %down = sub i32 %nb, 1
  %ob = select i1 %inward, i32 %up, i32 %down
  %of = bitcast i32 %ob to float
  %o = fpext float %of to double
  %toward0 = select i1 %inward, double %e, double %o
  %away = select i1 %inward, double %o, double %e
  %below = fcmp olt double %e, %d
  %lo = select i1 %below, double %e, double %o
  %hi = select i1 %below, double %o, double %e
  %dl = fsub double %d, %lo
  %dh = fsub double %hi, %d
  %tie = fcmp oeq double %dl, %dh
  %halfup = select i1 %tie, double %away, double %e
  %halfdown = select i1 %tie, double %toward0, double %e
  switch i64 %m, label %r6 [ i64 0, label %r0
                             i64 1, label %r1
                             i64 2, label %r2
                             i64 3, label %r3
                             i64 4, label %r4
                             i64 5, label %r5 ]
r0:
  ret double %e
r1:
  ret double %halfup
r2:
  ret double %halfdown
r3:
  ret double %lo
r4:
  ret double %hi
r5:
  ret double %toward0
r6:
  ret double %away
}`

// producesSingle reports whether e is an expression whose binary64
// value lowerExprV must round when its type is a digits 1..6 type: a
// literal, a call (Math kernels compute in binary64, a conversion may
// narrow), an attribute or member constant, or a named constant
// (constants inline their initialiser). Operators round in lowerBinary;
// a variable or field read holds an already rounded value.
func producesSingle(l *lowerer, e parse.Expr) bool {
	switch x := e.(type) {
	case *parse.RealLiteral, *parse.CallExpr, *parse.MemberExpr:
		return true
	case *parse.IdentExpr:
		sym := l.cr.Refs[x]
		return sym != nil && sym.Kind == check.SymConstant
	}
	return false
}

// literalOperand reports an operand that is a literal or a named
// constant: inside a digits 1..6 operation it takes the operation's
// type, so its binary64 value is rounded to binary32 first.
func literalOperand(l *lowerer, e parse.Expr) bool {
	switch x := e.(type) {
	case *parse.RealLiteral:
		return true
	case *parse.UnaryExpr:
		return literalOperand(l, x.X)
	case *parse.IdentExpr:
		sym := l.cr.Refs[x]
		return sym != nil && sym.Kind == check.SymConstant
	}
	return false
}

// singleToString formats a digits 1..6 value as the shortest decimal
// that round-trips to the same binary32; ok is false for any other v.
func (l *lowerer) singleToString(v value, ti *check.TypeInfo) (value, bool) {
	if v.ty != "double" || !check.IsSingle(ti) {
		return value{}, false
	}
	r := l.b.FreshReg()
	l.emitRTCallAssign(r, "ptr @brava_rt_real32_to_string(double %s)", v.reg)
	return value{reg: r, ty: "ptr"}, true
}

// mathSingleKernels maps a §17.4 function to its correctly rounded
// binary32 runtime kernel (runtime/realmath32.brava, finding #617).
var mathSingleKernels = map[string]string{
	"exp":   "@brava_rt_real_exp32",
	"ln":    "@brava_rt_real_ln32",
	"log2":  "@brava_rt_real_log2_32",
	"log10": "@brava_rt_real_log10_32",
	"cbrt":  "@brava_rt_real_cbrt32",
	"power": "@brava_rt_real_pow32",
	"sin":   "@brava_rt_real_sin32",
	"cos":   "@brava_rt_real_cos32",
	"tan":   "@brava_rt_real_tan32",
	"asin":  "@brava_rt_real_asin32",
	"acos":  "@brava_rt_real_acos32",
	"atan":  "@brava_rt_real_atan32",
	"atan2": "@brava_rt_real_atan2_32",
}

// lowerMathSingleCall lowers `Math.f(x)` whose result is a digits 1..6
// type to the binary32 kernel, which rounds once, directly to binary32
// (R-02-FLOAT-REPRO-2 item 1, R-17-MATH-14): the binary64 kernel
// rounded again to binary32 can miss the nearest binary32 value.
func (l *lowerer) lowerMathSingleCall(x *parse.CallExpr) (value, bool) {
	fn, ok := l.mathSingleKernel(x)
	if !ok {
		return value{}, false
	}
	args := make([]string, len(x.Args))
	for i, a := range x.Args {
		v := l.lowerExprV(a.Value)
		args[i] = "double " + coerce(l.b, v, "double")
	}
	l.ensureExtern(fn)
	r := l.b.FreshReg()
	l.b.Emit("%s = call double %s(%s)", r, fn, strings.Join(args, ", "))
	l.emitApproxResultChecks(r, l.cr.TypeOf[x])
	return value{reg: r, ty: "double"}, true
}

// mathSingleKernel reports a Math call on binary32 operands (digits 1..6)
// and the binary32 kernel that computes it (#617): the call is that
// kernel's, not the binary64 function's body (plainForeignCall defers to
// it).
func (l *lowerer) mathSingleKernel(x *parse.CallExpr) (string, bool) {
	mem, ok := x.Func.(*parse.MemberExpr)
	if !ok || !check.IsSingle(l.cr.TypeOf[x]) {
		return "", false
	}
	obj, ok := mem.Object.(*parse.IdentExpr)
	if !ok || obj.Name.Name != "Math" {
		return "", false
	}
	fn, ok := mathSingleKernels[mem.Member.Name]
	if !ok {
		return "", false
	}
	arity := 1
	if mem.Member.Name == "power" || mem.Member.Name == "atan2" {
		arity = 2
	}
	if len(x.Args) != arity {
		return "", false
	}
	for _, a := range x.Args {
		if a.Name.Name != "" || !check.IsApproximate(l.cr.TypeOf[a.Value]) {
			return "", false // power(base, n: Integral) keeps its path
		}
	}
	return fn, true
}
