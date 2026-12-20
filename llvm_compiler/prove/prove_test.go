package prove

import (
	"math"
	"math/big"
	"strings"
	"testing"
)

// ---- term builders -----------------------------------------------------------

func rangeTy(name string, lo, hi int64) *Ty {
	return &Ty{K: TRange, Name: name, Lo: bi(lo), Hi: bi(hi)}
}
func intTy() *Ty        { return &Ty{K: TIntegral} }
func listTy(e *Ty) *Ty  { return &Ty{K: TList, Elem: e} }
func lit(n int64) *Expr { return &Expr{K: EVal, V: &Val{K: VInt, N: bi(n)}} }
func blit(b bool) *Expr { return &Expr{K: EVal, V: &Val{K: VBool, B: b}} }
func flit(x float64) *Expr {
	return &Expr{K: EVal, V: &Val{K: VFlt, Bits: math.Float64bits(x)}}
}
func v(x string) *Expr                    { return &Expr{K: EVar, X: x} }
func pr(op string, args ...*Expr) *Expr   { return &Expr{K: EPrim, Op: Prim{Op: op}, Args: args} }
func call(f string, args ...*Expr) *Expr  { return &Expr{K: ECall, X: f, Args: args} }
func decl(x string, t *Ty, e *Expr) *Stmt { return &Stmt{K: SDecl, X: x, Ty: t, E: e} }
func assign(x string, e *Expr) *Stmt      { return &Stmt{K: SAssign, X: x, E: e} }
func ret(e *Expr) *Stmt                   { return &Stmt{K: SRet, E: e} }
func cond(c *Expr, t, f []*Stmt) *Stmt    { return &Stmt{K: SCond, E: c, Then: t, Else: f} }
func while(c *Expr, body ...*Stmt) *Stmt  { return &Stmt{K: SWhile, E: c, Body: body} }
func exit() *Stmt                         { return &Stmt{K: SExit} }
func assert(c *Expr) *Stmt {
	return &Stmt{K: SWhile, E: blit(true), Invs: []*Expr{c}, Body: []*Stmt{exit()}}
}
func block(ss ...*Stmt) []*Stmt { return ss }
func listLit(ns ...int64) *Expr {
	l := &Val{K: VList}
	for _, n := range ns {
		l.Elems = append(l.Elems, &Val{K: VInt, N: bi(n)})
	}
	return &Expr{K: EVal, V: l}
}

// forRange is the translation of `for i in lo..hi` (core/translate.go forRange).
func forRange(i string, t *Ty, lo, hi int64, body ...*Stmt) *Stmt {
	b := append(body, cond(pr("lt", pr("sub", lit(hi), lit(1)), v(i)), block(exit()), nil), assign(i, pr("add", v(i), lit(1))))
	return cond(pr("le", lit(lo), lit(hi)), block(decl(i, t, lit(lo)), while(blit(true), b...)), nil)
}

func mainFn(body ...*Stmt) *Fn { return &Fn{Name: "main", Body: body} }

func proveOne(t *testing.T, p *Program) []Failure {
	t.Helper()
	return ProveProgram(p)
}

func wantProven(t *testing.T, p *Program) {
	t.Helper()
	if fs := proveOne(t, p); len(fs) != 0 {
		t.Fatalf("want proven, got %v", fs)
	}
}

func wantUnproven(t *testing.T, p *Program, substr string) {
	t.Helper()
	fs := proveOne(t, p)
	if len(fs) == 0 {
		t.Fatalf("want E_UNPROVEN containing %q, got proven", substr)
	}
	if !strings.Contains(fs[0].Err.Error(), substr) {
		t.Fatalf("want E_UNPROVEN containing %q, got %v", substr, fs[0])
	}
}

var small = rangeTy("Small", 0, 100)

// ---- intervals ---------------------------------------------------------------------

func TestItvArithmetic(t *testing.T) {
	a, b := rngI(-2, 3), rngI(4, 5)
	if got := a.add(b); !got.eq(rngI(2, 8)) {
		t.Errorf("add = %v", got)
	}
	if got := a.sub(b); !got.eq(rngI(-7, -1)) {
		t.Errorf("sub = %v", got)
	}
	if got := a.mul(b); !got.eq(rngI(-10, 15)) {
		t.Errorf("mul = %v", got)
	}
	if got := a.join(b); !got.eq(rngI(-2, 5)) {
		t.Errorf("join = %v", got)
	}
	if got := a.meet(b); !got.isEmpty() {
		t.Errorf("meet = %v, want empty", got)
	}
	if !rngI(1, 2).subset(itvTop) || itvTop.subset(rngI(1, 2)) || !(Itv{bi(5), bi(4)}).subset(rngI(0, 0)) {
		t.Error("subset")
	}
	if got := (Itv{nil, bi(3)}).add(rngI(1, 1)); got.Lo != nil || got.Hi.Cmp(bi(4)) != 0 {
		t.Errorf("infinite end = %v", got)
	}
	// Euclidean corners: -7 / 2 = -4
	if got := cornerMin(bi(-7), bi(7), bi(2), bi(2)); got.Cmp(bi(-4)) != 0 {
		t.Errorf("ediv corner = %v", got)
	}
	if got := roundDivItv(bi(1), bi(1), bi(3), bi(3)); !got.eq(rngI(0, 1)) {
		t.Errorf("roundDiv 1/3 = %v", got)
	}
	big2 := new(big.Int).Lsh(bi(1), 70)
	if got := (Itv{big2, big2}).mul(rngI(2, 2)); got.Hi.Cmp(new(big.Int).Lsh(bi(1), 71)) != 0 {
		t.Errorf("no overflow: %v", got)
	}
}

func TestDecimalIntegerRoundingProofBounds(t *testing.T) {
	for _, c := range []struct {
		op    Prim
		input Itv
		want  Itv
	}{
		{decPrim(map[string]any{"decInt": map[string]any{"places": 2}}), rngI(250, 350), rngI(2, 4)},
		{Prim{Op: "decInt", PA: 2}, rngI(-350, -250), rngI(-4, -2)},
		{Prim{Op: "decInt", PA: 0}, rngI(-3, 4), rngI(-3, 4)},
		{Prim{Op: "decInt", PA: 2}, itvTop, itvTop},
	} {
		result, err := aprim(c.op, []*AVal{anum(c.input)}, false)
		if err != nil {
			t.Fatal(err)
		}
		if got := result.itv(); !got.eq(c.want) {
			t.Errorf("rounding %s at %d places gives %s, want %s", c.input, c.op.PA, got, c.want)
		}
	}
}

func TestJoinAndTop(t *testing.T) {
	j := anum(rngI(0, 1)).join(anum(rngI(5, 9)))
	if j.K != ANum || !j.I.eq(rngI(0, 9)) {
		t.Errorf("num join = %v", j)
	}
	if abool(true).join(abool(false)).K != ATop {
		t.Error("bool join of two values is top")
	}
	if aBot.join(abool(true)).K != ABool {
		t.Error("bot is the unit of join")
	}
	l := topOf(listTy(small))
	if l.K != AColl || !l.I.eq(itvLen) || !l.Elem.I.eq(rngI(0, 100)) {
		t.Errorf("topOf list = %v", l)
	}
}

func TestBindTo(t *testing.T) {
	if _, err := bindTo("x", small, anum(rngI(0, 100))); err != nil {
		t.Error(err)
	}
	if _, err := bindTo("x", small, anum(rngI(0, 101))); err == nil || !strings.Contains(err.Msg, "RangeOverflow at x: computed 0..101 against 0..100") {
		t.Errorf("want RangeOverflow, got %v", err)
	}
	if _, err := bindTo("xs", listTy(small), acoll(ptI(2), anum(rngI(-1, 3)))); err == nil {
		t.Error("element out of range must fail")
	}
	if _, err := bindTo("x", small, aTop); err == nil {
		t.Error("top into a range must fail")
	}
	// an Integral holds a whole number, never a float: top binds to `ofTy Integral` (finding #906)
	if r, err := bindTo("x", intTy(), aTop); err != nil || r.K != AOfTy || r.Ty.K != TIntegral {
		t.Errorf("top into Integral: %v %v", r, err)
	}
	opt := &Ty{K: TOpt, Elem: small}
	// the core states every promotion (`some`, R-08-PROMOTE-1): a plain number
	// is not a value of an optional (Lean `bindTo`, finding #910)
	if _, err := bindTo("x", opt, anum(rngI(0, 100))); err == nil {
		t.Error("a plain number into @Small must fail (promotion is explicit)")
	}
	if r, err := bindTo("x", opt, apresent(anum(rngI(0, 100)))); err != nil || r.K != APresent {
		t.Errorf("present number into @Small: %v %v", r, err)
	}
	if _, err := bindTo("x", opt, anum(rngI(0, 101))); err == nil {
		t.Error("number out of range into @Small must fail")
	}
}

// ---- path conditions ----------------------------------------------------------------

func TestRefineNarrows(t *testing.T) {
	st := AState{{"x", small, topOf(small)}}
	s, ok := refine(st, pr("lt", v("x"), lit(10)), true)
	if !ok || !s.get("x").I.eq(rngI(0, 9)) {
		t.Errorf("x < 10: %v", s.get("x"))
	}
	s, ok = refine(st, pr("lt", v("x"), lit(10)), false)
	if !ok || !s.get("x").I.eq(rngI(10, 100)) {
		t.Errorf("not x < 10: %v", s.get("x"))
	}
	s, ok = refine(st, pr("ne", v("x"), lit(0)), true)
	if !ok || !s.get("x").I.eq(rngI(1, 100)) {
		t.Errorf("x <> 0: %v", s.get("x"))
	}
	if _, ok := refine(st, pr("lt", v("x"), lit(0)), true); ok {
		t.Error("x < 0 is infeasible for 0..100")
	}
	// and/or
	s, ok = refine(st, pr("and", pr("le", lit(5), v("x")), pr("le", v("x"), lit(7))), true)
	if !ok || !s.get("x").I.eq(rngI(5, 7)) {
		t.Errorf("5 <= x and x <= 7: %v", s.get("x"))
	}
	s, ok = refine(st, pr("or", pr("lt", v("x"), lit(3)), pr("lt", lit(90), v("x"))), false)
	if !ok || !s.get("x").I.eq(rngI(3, 90)) {
		t.Errorf("not (x < 3 or 90 < x): %v", s.get("x"))
	}
	// Booleans (#460)
	bt := AState{{"b", &Ty{K: TBoolean}, aofTy(&Ty{K: TBoolean})}}
	s, _ = refine(bt, v("b"), true)
	if k, ok := s.get("b").known(); !ok || !k {
		t.Error("b known TRUE on its branch")
	}
	// count of a list (#459 compound side)
	lt := AState{{"xs", listTy(small), topOf(listTy(small))}}
	s, ok = refine(lt, pr("le", lit(1), pr("count", v("xs"))), true)
	if !ok || !s.get("xs").I.eq(Itv{bi(1), maxLength}) {
		t.Errorf("1 <= count(xs): %v", s.get("xs"))
	}
	if !proven(AState{{"y", small, anum(rngI(3, 3))}}, pr("eq", pr("add", v("y"), lit(1)), lit(4))) {
		t.Error("y + 1 == 4 with y pinned to 3")
	}
}

// ---- obligations in programs --------------------------------------------------------

func TestGuardedDivision(t *testing.T) {
	p := &Program{Fns: []*Fn{{
		Name: "f", Params: []Param{{Name: "a", Ty: small}, {Name: "b", Ty: small}}, Result: small,
		Body: block(cond(pr("lt", lit(0), v("b")), block(ret(pr("quot", v("a"), v("b")))), block(ret(lit(0))))),
	}}}
	wantProven(t, p)
	p.Fns[0].Body = block(ret(pr("quot", v("a"), v("b"))))
	wantUnproven(t, p, "DivisionByZero: divisor 0..100 may be 0")
}

func TestIndexAndEmpty(t *testing.T) {
	wantProven(t, &Program{Fns: []*Fn{mainFn(decl("xs", listTy(small), listLit(10, 20, 30)), decl("y", small, pr("index", v("xs"), lit(3))))}})
	wantUnproven(t, &Program{Fns: []*Fn{mainFn(decl("xs", listTy(small), listLit(10, 20, 30)), decl("y", small, pr("index", v("xs"), lit(7))))}},
		"IndexOutOfRange: index 7..7 against a length 3..3")
	wantUnproven(t, &Program{Fns: []*Fn{mainFn(decl("xs", listTy(small), listLit()), decl("y", small, pr("first", v("xs"))))}},
		"AssertError: require count(s) >= 1 of first/last")
}

func TestAssertAndOverflow(t *testing.T) {
	wantProven(t, &Program{Fns: []*Fn{mainFn(decl("x", small, lit(60)), assert(pr("eq", pr("add", v("x"), lit(1)), lit(61))))}})
	wantUnproven(t, &Program{Fns: []*Fn{mainFn(decl("x", small, lit(60)), assign("x", pr("add", v("x"), v("x"))))}},
		"RangeOverflow at assignment to x: computed 120..120 against 0..100")
}

func TestCallsUseContracts(t *testing.T) {
	half := &Fn{Name: "half", Params: []Param{{Name: "a", Ty: small}}, Result: small,
		Require: []*Expr{pr("lt", lit(9), v("a"))},
		Ensure:  []*Expr{pr("le", v("result"), lit(50))},
		Body:    block(ret(pr("quot", v("a"), lit(2))))}
	ok := &Program{Fns: []*Fn{half, mainFn(decl("r", rangeTy("Half", 0, 50), call("half", lit(20))))}}
	wantProven(t, ok)
	bad := &Program{Fns: []*Fn{half, mainFn(decl("r", small, call("half", lit(5))))}}
	wantUnproven(t, bad, "AssertError: require (9 < a) of half at this call")
	// the ensure, not the body, bounds the result (R-00-VERIFY-6)
	noEnsure := &Fn{Name: "half", Params: half.Params, Result: small, Require: half.Require, Body: half.Body}
	wantUnproven(t, &Program{Fns: []*Fn{noEnsure, mainFn(decl("r", rangeTy("Half", 0, 50), call("half", lit(20))))}}, "RangeOverflow")
}

func TestTripCount(t *testing.T) {
	// for i in 1..10: acc = acc + 1 -> acc is exactly 10 after the loop (#451, #484)
	idx := rangeTy("I", 1, 10)
	body := forRange("i", idx, 1, 10, assign("acc", pr("add", v("acc"), lit(1))))
	p := &Program{Fns: []*Fn{mainFn(decl("acc", small, lit(0)), body, assert(pr("eq", v("acc"), lit(10))))}}
	wantProven(t, p)
	// a Byte-sized accumulator over 1..1000 overflows
	big := forRange("i", rangeTy("J", 1, 1000), 1, 1000, assign("acc", pr("add", v("acc"), lit(1))))
	wantUnproven(t, &Program{Fns: []*Fn{mainFn(decl("acc", rangeTy("Byte", 0, 255), lit(0)), big)}}, "RangeOverflow")
	// an uncounted loop: the head forgets acc (back to its declared range)
	loop := while(pr("lt", v("acc"), lit(100)), assign("acc", pr("add", v("acc"), lit(1))))
	wantProven(t, &Program{Fns: []*Fn{mainFn(decl("acc", small, lit(0)), loop)}})
	loop2 := while(blit(true), assign("acc", pr("add", v("acc"), lit(1))))
	wantUnproven(t, &Program{Fns: []*Fn{mainFn(decl("acc", small, lit(0)), loop2)}}, "computed 1..101 against 0..100")
}

func TestFloats(t *testing.T) {
	// 1.0 + 2.0 is exactly 3.0; its keys are one point
	a, b := avalOf(flit(1).V), avalOf(flit(2).V)
	r := fltArith("add", a, b)
	if r == nil || r.Lo.Cmp(r.Hi) != 0 || keyBits(r.Lo) != math.Float64bits(3) {
		t.Fatalf("1.0 + 2.0 = %v", r)
	}
	// the rounded corners bound the result: 1.0 / 3.0
	q := fltArith("quot", a, avalOf(flit(3).V))
	if q == nil || keyBits(q.Lo) != math.Float64bits(1.0/3.0) {
		t.Fatalf("1.0 / 3.0 = %v", q)
	}
	// overflow to +inf is the float ceiling
	huge := avalOf(flit(math.MaxFloat64).V)
	if m := fltArith("mul", huge, avalOf(flit(2).V)); m == nil || m.Hi.Cmp(infMag) != 0 {
		t.Fatalf("max * 2 = %v", m)
	}
	coord := &Ty{K: TFloat, Name: "Coord", Digits: 15, FLo: math.Float64bits(-1e300) | 0, FHi: math.Float64bits(1e300)}
	coord.FLo = math.Float64bits(-1e300)
	sq := &Fn{Name: "square", Params: []Param{{Name: "x", Ty: coord}}, Result: coord, Body: block(ret(pr("mul", v("x"), v("x"))))}
	wantUnproven(t, &Program{Fns: []*Fn{sq}}, "")
	div := &Fn{Name: "ratio", Params: []Param{{Name: "x", Ty: coord}, {Name: "y", Ty: coord}}, Result: coord, Body: block(ret(pr("quot", v("x"), v("y"))))}
	wantUnproven(t, &Program{Fns: []*Fn{div}}, "DivisionByZero: float divisor")
	// a float narrowed by a comparison (narrowKey)
	unit := &Ty{K: TFloat, Name: "Unit", Digits: 15, FLo: 0, FHi: math.Float64bits(1)}
	clamp := &Fn{Name: "clamp", Params: []Param{{Name: "x", Ty: coord}}, Result: unit,
		Body: block(cond(pr("and", pr("le", flit(0), v("x")), pr("le", v("x"), flit(1))), block(ret(v("x"))), block(ret(flit(0)))))}
	wantProven(t, &Program{Fns: []*Fn{clamp}})
}

func TestDecodeRoundTrip(t *testing.T) {
	src := `{"fns":[{"name":"main","params":[],"result":null,"require":[],"ensure":[],
	  "body":[{"decl":{"x":"n","ty":{"range":{"name":"S","lo":0,"hi":9}},"e":{"val":{"v":{"int":{"n":9}}}}}},
	          {"assign":{"x":"n","e":{"prim":{"op":"add","args":[{"var":{"x":"n"}},{"val":{"v":{"int":{"n":1}}}}]}}}}]}],
	  "gateways":[],"main":"main"}`
	p, err := DecodeJSON([]byte(src))
	if err != nil {
		t.Fatal(err)
	}
	fs := ProveProgram(p)
	if len(fs) != 1 || Verdict(fs) != "not proven: main: E_UNPROVEN: RangeOverflow at assignment to n: computed 10..10 against 0..9" {
		t.Fatalf("verdict %q", Verdict(fs))
	}
}

func TestDecodeCatalogueRaise(t *testing.T) {
	for _, test := range []struct {
		name string
		body string
		want string
	}{
		{"logic", `{"raise":{"g":"divisionByZero"}}`, "not proven: main: E_UNPROVEN: raise of the logic group DivisionByZero (R-00-VERIFY-5)"},
		{"resource", `{"raise":{"g":"allocationFailure"}}`, "proven (T7 applies)"},
		{"fatal", `{"raise":{"g":"foreignFault"}}`, "proven (T7 applies)"},
		{"unreachable logic", `{"cond":{"c":{"val":{"v":{"bool":{"b":false}}}},"thenBranch":[{"raise":{"g":"assertError"}}],"elseBranch":[]}}`, "proven (T7 applies)"},
	} {
		t.Run(test.name, func(t *testing.T) {
			src := `{"fns":[{"name":"main","params":[],"result":null,"require":[],"ensure":[],"body":[` +
				test.body + `]}],"gateways":[],"main":"main"}`
			program, err := DecodeJSON([]byte(src))
			if err != nil {
				t.Fatal(err)
			}
			if got := Verdict(ProveProgram(program)); got != test.want {
				t.Fatalf("got %q, want %q", got, test.want)
			}
		})
	}
}

// ---- relational facts (finding #701) ------------------------------------------------

func TestRelationalFacts(t *testing.T) {
	ab := []Param{{Name: "a", Ty: small}, {Name: "b", Ty: small}}
	// require a + b <= 100: the sum binds to 0..100
	sum := &Fn{Name: "sum", Params: ab, Result: small,
		Require: []*Expr{pr("le", pr("add", v("a"), v("b")), lit(100))},
		Body:    block(decl("s", small, pr("add", v("a"), v("b"))), ret(v("s")))}
	wantProven(t, &Program{Fns: []*Fn{sum}})
	// require a <= b: b - a binds to 0..100
	diff := &Fn{Name: "diff", Params: ab, Result: small,
		Require: []*Expr{pr("le", v("a"), v("b"))},
		Body:    block(ret(pr("sub", v("b"), v("a"))))}
	wantProven(t, &Program{Fns: []*Fn{diff}})
	// an if condition: b - a in the branch where a < b
	br := &Fn{Name: "br", Params: ab, Result: small,
		Body: block(cond(pr("lt", v("a"), v("b")), block(ret(pr("sub", v("b"), v("a")))), block(ret(lit(0)))))}
	wantProven(t, &Program{Fns: []*Fn{br}})
	// an assignment to an atom drops the facts over it
	mut := []Param{{Name: "a", Ty: small, Mutable: true}, {Name: "b", Ty: small}}
	kill := &Fn{Name: "kill", Params: mut, Result: small,
		Require: []*Expr{pr("le", v("a"), v("b"))},
		Body:    block(assign("a", lit(100)), ret(pr("sub", v("b"), v("a"))))}
	wantUnproven(t, &Program{Fns: []*Fn{kill}}, "RangeOverflow")
	// without the require the difference is unbounded below
	wantUnproven(t, &Program{Fns: []*Fn{{Name: "diff", Params: ab, Result: small, Body: diff.Body}}}, "RangeOverflow")
	// a declaration adds k = a + 1: with a < b, b - k binds to 0..100, k - b does not
	eq := func(e *Expr) *Fn {
		return &Fn{Name: "eq", Params: ab, Result: small,
			Body: block(cond(pr("lt", v("a"), v("b")),
				block(decl("k", small, pr("add", v("a"), lit(1))), ret(e)), block(ret(lit(0)))))}
	}
	wantProven(t, &Program{Fns: []*Fn{eq(pr("sub", v("b"), v("k")))}})
	wantUnproven(t, &Program{Fns: []*Fn{eq(pr("sub", v("k"), v("b")))}}, "RangeOverflow")
	// a while body knows its condition: b - k binds to 1..100
	loop := func(e *Expr) *Fn {
		return &Fn{Name: "loop", Params: ab, Result: small,
			Body: block(decl("k", small, v("a")),
				while(pr("lt", v("k"), v("b")), decl("d", small, e), assign("k", pr("add", v("k"), lit(1)))),
				ret(lit(0)))}
	}
	wantProven(t, &Program{Fns: []*Fn{loop(pr("sub", v("b"), v("k")))}})
	wantUnproven(t, &Program{Fns: []*Fn{loop(pr("sub", v("k"), v("b")))}}, "RangeOverflow")
	// an early return keeps the other branch's facts: b < a returns, then b - a binds
	early := func(t, f []*Stmt) *Fn {
		return &Fn{Name: "early", Params: ab, Result: small,
			Body: block(cond(pr("lt", v("b"), v("a")), t, f), ret(pr("sub", v("b"), v("a"))))}
	}
	wantProven(t, &Program{Fns: []*Fn{early(block(ret(lit(0))), block())}})
	wantUnproven(t, &Program{Fns: []*Fn{early(block(), block())}}, "RangeOverflow")
}

// ---- product atoms (finding #875) ----------------------------------------------------

func TestProductAtoms(t *testing.T) {
	// d: 0..100, n: 0..10**18; the require bounds the product d * n (its
	// interval from the factors, 0..10**20, met with the fact's bound)
	big := rangeTy("Big", 0, 1_000_000_000_000_000_000)
	dn := []Param{{Name: "d", Ty: small}, {Name: "n", Ty: big}}
	req := []*Expr{pr("and", pr("le", lit(0), v("n")), pr("le", pr("mul", v("d"), v("n")), lit(100)))}
	scale := func(r []*Expr, body ...*Stmt) *Fn {
		return &Fn{Name: "scale", Params: dn, Result: small, Require: r, Body: body}
	}
	wantProven(t, &Program{Fns: []*Fn{scale(req, ret(pr("mul", v("d"), v("n"))))}})
	// without the require only the factors' intervals bound it
	wantUnproven(t, &Program{Fns: []*Fn{scale(nil, ret(pr("mul", v("d"), v("n"))))}}, "")
	// an assignment to either factor drops the fact
	mut := []Param{{Name: "d", Ty: small}, {Name: "n", Ty: big, Mutable: true}}
	killed := &Fn{Name: "killed", Params: mut, Result: small, Require: req,
		Body: block(assign("n", lit(1000)), ret(pr("mul", v("d"), v("n"))))}
	wantUnproven(t, &Program{Fns: []*Fn{killed}}, "")
	// a product atom's path is no field path, and its factors' facts are its own
	a := atom{X: "d"}
	b := atom{X: "q", Path: ".us"}
	m := mulA(a, b)
	if x, y, ok := mulDec(m); !ok || x != a || y != b {
		t.Fatalf("mulDec(%v) = %v %v %v", m, x, y, ok)
	}
	if !m.mentionsA("q") || !m.mentionsA("d") || m.mentionsA("e") {
		t.Fatalf("mentionsA of %v", m)
	}
	if _, ok := renAtom(map[string]renEntry{"d": {"e", small}}, m); ok {
		t.Fatalf("a product atom renamed")
	}
}

// ---- relational facts, part 2 (finding #701) -----------------------------------------

func TestRelationalFactsNested(t *testing.T) {
	ab := []Param{{Name: "a", Ty: small}, {Name: "b", Ty: small}}
	id := &Fn{Name: "id", Params: []Param{{Name: "x", Ty: small}}, Result: small, Body: block(ret(v("x")))}
	req := []*Expr{pr("le", pr("add", v("a"), v("b")), lit(100))}
	// a sum nested in a call argument is bounded by the require over it
	nested := func(r []*Expr) *Fn {
		return &Fn{Name: "nested", Params: ab, Result: small, Require: r,
			Body: block(ret(call("id", pr("add", v("a"), v("b")))))}
	}
	wantProven(t, &Program{Fns: []*Fn{id, nested(req)}})
	wantUnproven(t, &Program{Fns: []*Fn{id, nested(nil)}}, "RangeOverflow")
	// a branch whose condition contradicts the facts is never taken
	infeasible := func(r []*Expr) *Fn {
		return &Fn{Name: "inf", Params: ab, Result: small, Require: r,
			Body: block(cond(pr("lt", lit(100), pr("add", v("a"), v("b"))),
				block(ret(pr("sub", v("a"), v("b")))), nil), ret(lit(0)))}
	}
	wantProven(t, &Program{Fns: []*Fn{infeasible(req)}})
	wantUnproven(t, &Program{Fns: []*Fn{infeasible(nil)}}, "RangeOverflow")
}

func TestRelationalFactsLoops(t *testing.T) {
	ab := []Param{{Name: "a", Ty: small}, {Name: "b", Ty: small}}
	// after `while k < b`, left by its condition alone: not (k < b), so k - b is in 0..100
	after := func(body ...*Stmt) *Fn {
		return &Fn{Name: "after", Params: ab, Result: small,
			Body: block(decl("k", small, v("a")), while(pr("lt", v("k"), v("b")), body...),
				ret(pr("sub", v("k"), v("b"))))}
	}
	inc := assign("k", pr("add", v("k"), lit(1)))
	wantProven(t, &Program{Fns: []*Fn{after(inc)}})
	// an exit may leave it anywhere: no facts after the loop
	wantUnproven(t, &Program{Fns: []*Fn{after(cond(pr("lt", lit(49), v("k")), block(exit()), nil), inc)}}, "RangeOverflow")
	// an invariant's facts hold in the body: k <= n makes n - k a Small
	mid := rangeTy("Mid", 50, 100)
	inv := func(invs ...*Expr) *Fn {
		w := while(pr("lt", v("c"), lit(40)),
			decl("d", small, pr("sub", v("n"), v("k"))), assign("k", v("c")), assign("c", pr("add", v("c"), lit(1))))
		w.Invs = invs
		return &Fn{Name: "inv", Params: []Param{{Name: "n", Ty: mid}}, Result: small,
			Body: block(decl("c", small, lit(0)), decl("k", small, lit(0)), w, ret(lit(0)))}
	}
	wantProven(t, &Program{Fns: []*Fn{inv(pr("le", v("k"), v("n")))}})
	wantUnproven(t, &Program{Fns: []*Fn{inv()}}, "RangeOverflow")
}

// `x?` is a fact (R-08-CHECK-1/-3; Proof.lean refineNone, Examples needSome):
// on the path where `x <> NONE` held, x is present and a callee's
// `require x?` is proven there.
func TestPresenceFact(t *testing.T) {
	small := rangeTy("Small", 0, 100)
	opt := &Ty{K: TOpt, Elem: small}
	none := &Expr{K: EVal, V: &Val{K: VNone}}
	need := func(x *Expr) *Stmt { return &Stmt{K: SLoanCall, Fn: "need", Args: []Arg{{E: x}}} }
	prog := func(body ...*Stmt) *Program {
		return &Program{Fns: []*Fn{
			{Name: "need", Params: []Param{{Name: "x", Ty: opt}}, Require: []*Expr{pr("ne", v("x"), none)}},
			{Name: "main", Params: []Param{{Name: "x", Ty: opt}}, Body: body},
		}, Main: "main"}
	}
	wantProven(t, prog(cond(pr("ne", v("x"), none), block(need(v("x"))), nil)))
	wantProven(t, prog(cond(pr("ne", none, v("x")), block(need(v("x"))), nil)))
	wantProven(t, prog(cond(pr("eq", v("x"), none), nil, block(need(v("x"))))))
	wantProven(t, prog(decl("y", opt, &Expr{K: EVal, V: &Val{K: VSome, Payload: &Val{K: VInt, N: bi(3)}}}), need(v("y"))))
	if fs := ProveProgram(prog(need(v("x")))); len(fs) == 0 {
		t.Fatal("unguarded need(x): want unproven")
	}
	if fs := ProveProgram(prog(cond(pr("eq", v("x"), none), block(need(v("x"))), nil))); len(fs) == 0 {
		t.Fatal("need(x) on the NONE path: want unproven")
	}
}

// ---- lengths, products by a literal, and/or operands (finding #756) -------------------

func TestRelationalLengths(t *testing.T) {
	idx := rangeTy("Idx", 1, 100)
	ps := []Param{{Name: "xs", Ty: listTy(idx)}, {Name: "k", Ty: idx}}
	at := pr("index", v("xs"), v("k"))
	cnt := pr("count", v("xs"))
	sub := func(c *Expr) *Program {
		return &Program{Fns: []*Fn{{Name: "at", Params: ps, Result: idx,
			Body: block(cond(c, block(ret(at)), nil), ret(lit(1)))}}}
	}
	// k <= count(xs) (and its negated form) proves xs[k]; k <= count(xs) + 1 does not
	wantProven(t, sub(pr("le", v("k"), cnt)))
	wantProven(t, sub(pr("not", pr("lt", cnt, v("k")))))
	wantUnproven(t, sub(pr("le", v("k"), pr("add", cnt, lit(1)))), "IndexOutOfRange")
	wantUnproven(t, sub(blit(true)), "IndexOutOfRange")
	// the right operand of and / or knows the left one true / false
	eq1 := pr("eq", at, lit(1))
	test := func(c *Expr) *Program {
		return &Program{Fns: []*Fn{{Name: "test", Params: ps, Result: idx,
			Body: block(cond(c, block(ret(lit(2))), nil), ret(lit(1)))}}}
	}
	wantProven(t, test(pr("and", pr("le", v("k"), cnt), eq1)))
	wantProven(t, test(pr("or", pr("lt", cnt, v("k")), eq1)))
	wantUnproven(t, test(pr("or", pr("le", v("k"), cnt), eq1)), "IndexOutOfRange")
	wantUnproven(t, test(pr("and", eq1, pr("le", v("k"), cnt))), "IndexOutOfRange")
	// require a * 2 <= 100: the product with the literal on the right is linear
	twice := func(req []*Expr) *Program {
		return &Program{Fns: []*Fn{{Name: "twice", Params: []Param{{Name: "a", Ty: small}}, Result: small,
			Require: req, Body: block(ret(pr("mul", v("a"), lit(2))))}}}
	}
	wantProven(t, twice([]*Expr{pr("le", pr("mul", v("a"), lit(2)), lit(100))}))
	wantUnproven(t, twice(nil), "RangeOverflow")
	// xs = append(xs, 1) keeps k <= count(xs), shifted: xs[k + 1] is in range, xs[k + 2] is not
	grow := func(req []*Expr, d int64) *Program {
		return &Program{Fns: []*Fn{{Name: "grow", Params: ps, Result: idx, Require: req,
			Body: block(assign("xs", pr("append", v("xs"), lit(1))), ret(pr("index", v("xs"), pr("add", v("k"), lit(d)))))}}}
	}
	wantProven(t, grow([]*Expr{pr("le", v("k"), cnt)}, 1))
	wantUnproven(t, grow([]*Expr{pr("le", v("k"), cnt)}, 2), "IndexOutOfRange")
	wantUnproven(t, grow(nil, 1), "IndexOutOfRange")
	// xs[1] = 1 keeps k <= count(xs) (Lean `keepsLength`, `sameLenFacts`)
	upd := func(e *Expr) *Program {
		return &Program{Fns: []*Fn{{Name: "upd", Params: ps, Result: idx, Require: []*Expr{pr("le", v("k"), cnt), pr("le", lit(1), v("k"))},
			Body: block(assign("xs", e), ret(pr("index", v("xs"), v("k"))))}}}
	}
	wantProven(t, upd(pr("update", v("xs"), v("k"), lit(1))))
	wantUnproven(t, upd(pr("append", listLit(), lit(1))), "IndexOutOfRange")
	// an if both of whose branches fall through keeps the facts both keep
	// (Lean `joinFall`, `factsMeet`); one branch dropping a fact drops it
	join := func(f []*Stmt) *Program {
		return &Program{Fns: []*Fn{{Name: "join", Params: ps, Result: idx, Require: []*Expr{pr("le", v("k"), cnt), pr("le", lit(1), v("k"))},
			Body: block(cond(pr("le", v("k"), lit(3)), block(assign("xs", pr("update", v("xs"), v("k"), lit(1)))), f),
				ret(pr("index", v("xs"), v("k"))))}}}
	}
	wantProven(t, join(nil))
	wantUnproven(t, join(block(assign("xs", listLit()))), "IndexOutOfRange")
}

// A slice's bounds sliceCheck(xs, a, b) (R-17-LIST-13), the same programs as
// Lean's Examples `relSl`: by the facts (relSlice) xs[k..k], xs[k + 1..k] and
// xs[1..k] under k <= count(xs); not xs[k..k + 1], xs[k + 2..k], nor without
// the fact; by intervals alone the empty xs[1..0].
func TestSliceBounds(t *testing.T) {
	idx := rangeTy("Idx", 1, 100)
	ps := []Param{{Name: "xs", Ty: listTy(idx)}, {Name: "k", Ty: idx}}
	cnt := pr("count", v("xs"))
	sl := func(c, a, b *Expr) *Program {
		return &Program{Fns: []*Fn{{Name: "sl", Params: ps, Result: idx,
			Body: block(cond(c, block(cond(pr("sliceCheck", v("xs"), a, b), block(ret(lit(2))), nil)), nil), ret(lit(1)))}}}
	}
	le := pr("le", v("k"), cnt)
	k1, k2 := pr("add", v("k"), lit(1)), pr("add", v("k"), lit(2))
	wantProven(t, sl(le, v("k"), v("k")))
	wantProven(t, sl(le, k1, v("k")))
	wantProven(t, sl(le, lit(1), v("k")))
	wantUnproven(t, sl(le, v("k"), k1), "IndexOutOfRange")
	wantUnproven(t, sl(le, k2, v("k")), "IndexOutOfRange")
	wantUnproven(t, sl(blit(true), v("k"), v("k")), "IndexOutOfRange")
	wantProven(t, sl(blit(true), lit(1), lit(0)))
}

// A list a loop only grows keeps its entry length as a lower bound at the
// head (finding #820, Proof.lean loopHead0; Examples relLoopGrow): cs = [1]
// appended to under an if in the loop still has cs[1] in range; cs[2] is not
// proven, nor cs[1] when the body also reassigns cs.
func TestLoopGrowHead(t *testing.T) {
	idx := rangeTy("Idx", 1, 100)
	grow := assign("cs", pr("append", v("cs"), lit(2)))
	pick := func(step []*Stmt, d int64) *Program {
		return &Program{Fns: []*Fn{{Name: "pick", Params: []Param{{Name: "k", Ty: idx}, {Name: "n", Ty: idx}}, Result: idx,
			Body: block(decl("cs", listTy(idx), listLit(1)),
				while(pr("lt", v("k"), v("n")), cond(pr("lt", v("n"), lit(50)), step, nil)),
				ret(pr("index", v("cs"), lit(d))))}}}
	}
	wantProven(t, pick(block(grow), 1))
	wantUnproven(t, pick(block(grow), 2), "IndexOutOfRange")
	wantUnproven(t, pick(block(grow, assign("cs", listLit())), 1), "IndexOutOfRange")
}

// `k = k ± c` shifts the facts over k, and an invariant after an iteration
// is proven from the facts of the state the iteration ends in (finding #777,
// Proof.lean shiftFacts / aloopTail on outerF; Examples relInvStep).
func TestRelationalShiftAndInvariantAfter(t *testing.T) {
	r := rangeTy("R", 0, 1000)
	step := func(c *Expr, e *Expr) *Program {
		w := while(c, assign("k", e))
		w.Invs = []*Expr{pr("le", v("a"), v("k"))}
		return &Program{Fns: []*Fn{{Name: "step", Params: []Param{{Name: "a", Ty: r}}, Result: r,
			Body: block(decl("k", r, v("a")), w, ret(v("k")))}}}
	}
	wantProven(t, step(pr("lt", v("k"), lit(10)), pr("add", v("k"), lit(1))))
	wantUnproven(t, step(pr("lt", lit(5), v("k")), pr("sub", v("k"), lit(1))), "after an iteration")
	got := Facts{linAtom(atom{X: "a"}).sub(linAtom(atom{X: "k"})), linAtom(atom{X: "k", Path: ".f"})}.shift("k", bi(1))
	if len(got) != 1 || got[0].C.Cmp(bi(1)) != 0 {
		t.Fatalf("shift: got %v", got)
	}
}

// A callee's require is discharged from the caller's facts, renamed through
// the arguments that are caller variables (finding #779, Proof.lean
// proveRequiresAt / reqAt; Examples relReqAt).
func TestCalleeRequireFromCallerFacts(t *testing.T) {
	r := rangeTy("R", 0, 1000)
	ab := []Param{{Name: "a", Ty: r}, {Name: "b", Ty: r}}
	need := &Fn{Name: "need", Params: ab, Result: r, Require: []*Expr{pr("le", v("a"), v("b"))},
		Body: block(ret(pr("sub", v("b"), v("a"))))}
	caller := func(c *Expr, x *Expr) *Program {
		return &Program{Fns: []*Fn{need, {Name: "use", Params: []Param{{Name: "i", Ty: r}, {Name: "j", Ty: r}}, Result: r,
			Body: block(cond(c, block(ret(call("need", x, v("j")))), block(ret(lit(0)))))}}}
	}
	wantProven(t, caller(pr("le", v("i"), v("j")), v("i")))
	wantUnproven(t, caller(pr("le", v("j"), v("i")), v("i")), "AssertError: require")
	wantUnproven(t, caller(pr("le", v("i"), v("j")), pr("add", v("i"), lit(0))), "AssertError: require")
}

// An ensure proven from the facts at the return (finding #814; Lean
// proveEnsures, Examples relEnsRet): require a < b gives a - b + 1 <= 0,
// which proves ensure a < b; the intervals of a and b alone cannot.
func TestEnsureFromReturnFacts(t *testing.T) {
	r := rangeTy("R", 0, 1000)
	ab := []Param{{Name: "a", Ty: r}, {Name: "b", Ty: r}}
	keep := func(ens *Expr) *Program {
		return &Program{Fns: []*Fn{{Name: "keep", Params: ab, Result: r, Require: []*Expr{pr("lt", v("a"), v("b"))},
			Ensure: []*Expr{ens}, Body: block(ret(v("a")))}}}
	}
	wantProven(t, keep(pr("lt", v("a"), v("b"))))
	wantUnproven(t, keep(pr("lt", v("b"), v("a"))), "AssertError: ensure")
}

// A call's ensure at the binding of its result (findings #804, #756;
// Proof.lean callFacts, Examples relEns): low(a) ensures result <= a, so at
// k = low(i) the fact k - i <= 0 proves need(k, i)'s require a <= b.
func TestCallEnsureFacts(t *testing.T) {
	r := rangeTy("R", 0, 1000)
	ab := []Param{{Name: "a", Ty: r}, {Name: "b", Ty: r}}
	need := &Fn{Name: "need", Params: ab, Result: r, Require: []*Expr{pr("le", v("a"), v("b"))},
		Body: block(ret(pr("sub", v("b"), v("a"))))}
	prog := func(ens *Expr, arg *Expr) *Program {
		low := &Fn{Name: "low", Params: []Param{{Name: "a", Ty: r}}, Result: r, Ensure: []*Expr{ens},
			Body: block(decl("t", r, lit(0)), ret(v("t")))}
		return &Program{Fns: []*Fn{low, need, {Name: "use", Params: []Param{{Name: "i", Ty: r}}, Result: r,
			Body: block(decl("k", r, call("low", arg)), ret(call("need", v("k"), v("i"))))}}}
	}
	wantProven(t, prog(pr("le", v("result"), v("a")), v("i")))
	wantUnproven(t, prog(pr("le", v("result"), lit(1000)), v("i")), "AssertError: require")
	wantUnproven(t, prog(pr("le", v("result"), v("a")), pr("add", v("i"), lit(0))), "AssertError: require")
}

// Assignment may use the callee's result and other unchanged arguments, but
// an ensure about the old input does not hold of the replacement value.
func TestSelfAssignmentEnsureFacts(t *testing.T) {
	r := rangeTy("R", 0, 1000)
	ab := []Param{{Name: "a", Ty: r}, {Name: "b", Ty: r}}
	program := func(result, extraEnsure *Expr) *Program {
		f := &Fn{Name: "f", Params: ab, Result: r,
			Require: []*Expr{pr("lt", v("a"), v("b"))},
			Ensure:  []*Expr{pr("lt", v("a"), v("b")), extraEnsure},
			Body:    block(ret(result))}
		use := &Fn{Name: "use", Params: ab, Result: r,
			Require: []*Expr{pr("lt", v("a"), v("b"))},
			Body: block(decl("x", r, v("a")), assign("x", call("f", v("x"), v("b"))),
				assert(pr("lt", v("x"), v("b"))), ret(v("x")))}
		return &Program{Fns: []*Fn{f, use}}
	}
	wantProven(t, program(v("a"), pr("lt", v("result"), v("b"))))
	wantUnproven(t, program(lit(1000), pr("eq", v("result"), lit(1000))), "AssertError")
}

// A pure call is an atom of the facts (findings #814, #819; Proof.lean
// callAtom, PureCall.pure_det, Examples callAtomProg): under if sz(i) < 1000
// the return sz(i) + 1 fits R. Not when sz reads a gateway (impure: no atom),
// nor when the guard is over another call.
func TestCallAtoms(t *testing.T) {
	r := rangeTy("R", 0, 1000)
	prog := func(szBody *Expr, guardArg string) *Program {
		sz := &Fn{Name: "sz", Params: []Param{{Name: "a", Ty: r}}, Result: r, Body: block(ret(szBody))}
		use := &Fn{Name: "use", Params: []Param{{Name: "i", Ty: r}, {Name: "j", Ty: r}}, Result: r,
			Body: block(cond(pr("lt", call("sz", v(guardArg)), lit(1000)),
				block(ret(pr("add", call("sz", v("i")), lit(1)))), nil), ret(lit(0)))}
		return &Program{Fns: []*Fn{sz, use}, Gateways: []*Gateway{{Name: "g", Result: r}}}
	}
	wantProven(t, prog(v("a"), "i"))
	wantUnproven(t, prog(&Expr{K: EGateway, X: "g"}, "i"), "return")
	wantUnproven(t, prog(v("a"), "j"), "return")
}

// TestImportedCallAtoms (finding #814 item 2): another package's function is
// external (not proven here) but carries its body, which decides its purity;
// one with no body here (`is external`) is impure.
func TestImportedCallAtoms(t *testing.T) {
	r := rangeTy("R", 0, 1000)
	prog := func(body []*Stmt) *Program {
		sz := &Fn{Name: "sz'ext1", Params: []Param{{Name: "a", Ty: r}}, Result: r, Body: body, External: true}
		use := &Fn{Name: "use", Params: []Param{{Name: "i", Ty: r}}, Result: r,
			Body: block(cond(pr("lt", call("sz'ext1", v("i")), lit(1000)),
				block(ret(pr("add", call("sz'ext1", v("i")), lit(1)))), nil), ret(lit(0)))}
		return &Program{Fns: []*Fn{sz, use}}
	}
	wantProven(t, prog(block(ret(v("a")))))
	wantUnproven(t, prog(nil), "return")
}

// TestConstCallAtoms (finding #814): a constant read is a call of the
// nullary external function `const'NAME` whose body returns the initialiser,
// so a function reading it stays pure and its call is a call atom; the guard
// must still bound the atom.
func TestConstCallAtoms(t *testing.T) {
	r := rangeTy("R", 0, 1000)
	prog := func(guard int64) *Program {
		c := &Fn{Name: "const'LIMIT", Result: r, Body: block(ret(lit(500))), External: true}
		lim := &Fn{Name: "lim", Params: []Param{{Name: "a", Ty: r}}, Result: r,
			Body: block(cond(pr("lt", v("a"), call("const'LIMIT")), block(ret(call("const'LIMIT"))), nil), ret(v("a")))}
		use := &Fn{Name: "use", Params: []Param{{Name: "i", Ty: r}}, Result: r,
			Body: block(cond(pr("lt", call("lim", v("i")), lit(guard)),
				block(ret(pr("add", call("lim", v("i")), lit(1)))), nil), ret(lit(0)))}
		return &Program{Fns: []*Fn{c, lim, use}}
	}
	wantProven(t, prog(1000))
	wantUnproven(t, prog(1001), "return")
}

// TestRenamedCallAtoms mirrors Examples.lean `renAtomProg` (findings #814,
// #819): a call atom in a callee's require renames to the caller's
// arguments (renAtom, confId), and a Boolean call atom (callAtomB) reads 1
// under its guard.
func TestRenamedCallAtoms(t *testing.T) {
	r := rangeTy("R", 0, 1000)
	boolT := &Ty{K: TBoolean}
	tru := blit(true)
	fls := blit(false)
	prog := func(g string) *Program {
		sz := &Fn{Name: "sz", Params: []Param{{Name: "a", Ty: r}}, Result: r, Body: block(ret(v("a")))}
		need := &Fn{Name: "need", Params: []Param{{Name: "k", Ty: r}}, Result: r,
			Require: []*Expr{pr("lt", call("sz", v("k")), lit(1000))},
			Body:    block(ret(pr("add", call("sz", v("k")), lit(1))))}
		small := &Fn{Name: "small", Params: []Param{{Name: "a", Ty: r}}, Result: boolT,
			Body: block(cond(pr("lt", v("a"), lit(10)), block(ret(tru)), nil), ret(fls))}
		needb := &Fn{Name: "needb", Params: []Param{{Name: "k", Ty: r}}, Result: r,
			Require: []*Expr{call("small", v("k"))}, Body: block(ret(v("k")))}
		use := &Fn{Name: "use", Params: []Param{{Name: "i", Ty: r}, {Name: "j", Ty: r}}, Result: r,
			Body: block(cond(pr("lt", call("sz", v(g)), lit(1000)), block(ret(call("need", v("i")))), nil),
				cond(call("small", v(g)), block(ret(call("needb", v("i")))), nil), ret(lit(0)))}
		return &Program{Fns: []*Fn{sz, need, small, needb, use}}
	}
	wantProven(t, prog("i"))
	wantUnproven(t, prog("j"), "require")
	σ := map[string]renEntry{"k": {"i", r}}
	if b, ok := renAtom(σ, atom{X: "sz", Path: "." + callF + ".k"}); !ok || b.Path != "."+callF+".i" {
		t.Errorf("renAtom of a call atom = %v %v", b, ok)
	}
	σf := map[string]renEntry{"k": {"i", &Ty{K: TFloat}}}
	if _, ok := renAtom(σf, atom{X: "sz", Path: "." + callF + ".k"}); ok {
		t.Error("a float parameter does not rename a call atom (confId)")
	}
	if !confId(&Ty{K: TList, Elem: r}) || !confId(&Ty{K: TRecord, Fields: []NamedTy{{"us", r}}}) ||
		confId(&Ty{K: TList, Elem: &Ty{K: TFloat}}) {
		t.Error("confId mirrors Lean Ty.confId")
	}
}

// TestPow mirrors Examples.lean `PowEx` (R-00-REALPOW-1, finding #693).
func TestPow(t *testing.T) {
	if got := powNItv(2, rngI(-3, 2)); !got.eq(rngI(0, 9)) {
		t.Errorf("(-3..2) ** 2 = %v", got)
	}
	if got := powNItv(3, rngI(-3, 2)); !got.eq(rngI(-27, 27)) {
		t.Errorf("(-3..2) ** 3 = %v", got)
	}
	if got := powNItv(3, rngI(2, 5)); !got.eq(rngI(8, 125)) {
		t.Errorf("(2..5) ** 3 = %v", got)
	}
	a := avalOf(flit(1).V).join(avalOf(flit(2).V))
	r, err := aprim(Prim{Op: "pow", N: 3}, []*AVal{a}, false)
	if err != nil || r.K != AFlt || keyBits(r.Lo) != math.Float64bits(1) || keyBits(r.Hi) != math.Float64bits(8) {
		t.Fatalf("(1.0..2.0) ** 3 = %v %v", r, err)
	}
	z := avalOf(flit(0).V).join(avalOf(flit(2).V))
	if _, err := aprim(Prim{Op: "pow", N: 0}, []*AVal{z}, false); err == nil {
		t.Error("(0.0..2.0) ** 0 must be unproven (R-17-MATH-4)")
	}
	if _, err := aprim(Prim{Op: "powDomainReal"}, []*AVal{z, avalOf(flit(0.5).V)}, false); err != nil {
		t.Errorf("(0.0..2.0) ** 0.5 is in the domain: %v", err)
	}
	m := avalOf(flit(-1).V).join(avalOf(flit(2).V))
	if _, err := aprim(Prim{Op: "powDomainReal"}, []*AVal{m, avalOf(flit(0.5).V)}, false); err == nil {
		t.Error("(-1.0..2.0) ** 0.5 must be unproven")
	}
	if _, err := aprim(Prim{Op: "powDomainInt"}, []*AVal{m, anum(rngI(1, 3))}, false); err != nil {
		t.Errorf("(-1.0..2.0) ** (1..3) is in the domain: %v", err)
	}
	// `powR` (Proof.lean): the same domain, an exponent 0.0 gives 1.0
	if _, err := aprim(Prim{Op: "powR"}, []*AVal{z, avalOf(flit(0.5).V)}, false); err != nil {
		t.Errorf("powR (0.0..2.0) ** 0.5 is in the domain: %v", err)
	}
	if _, err := aprim(Prim{Op: "powR"}, []*AVal{m, avalOf(flit(0.5).V)}, false); err == nil {
		t.Error("powR (-1.0..2.0) ** 0.5 must be unproven")
	}
	if _, err := aprim(Prim{Op: "powR"}, []*AVal{z, avalOf(flit(0).V)}, false); err == nil {
		t.Error("powR (0.0..2.0) ** 0.0 must be unproven")
	}
	r, err = aprim(Prim{Op: "powR"}, []*AVal{a, avalOf(flit(0).V)}, false)
	if err != nil || r.K != AFlt || keyBits(r.Lo) != math.Float64bits(1) || keyBits(r.Hi) != math.Float64bits(1) {
		t.Errorf("powR (1.0..2.0) ** 0.0 = %v %v", r, err)
	}
	if r, err = aprim(Prim{Op: "powR"}, []*AVal{a, avalOf(flit(0.5).V)}, false); err != nil || r.K == AFlt {
		t.Errorf("powR (1.0..2.0) ** 0.5 must be unbounded: %v %v", r, err)
	}
}

// A contract or a condition through a Boolean predicate is read as the
// predicate's condition over the argument variables, and a number field of a
// record variable narrows (finding #803; Proof.lean expandC / narrowTo,
// PredSound.lean; Examples predEx).
func TestPredicateCallsAndFields(t *testing.T) {
	small := rangeTy("Small", 0, 10)
	inst := &Ty{K: TRecord, Name: "Inst", Fields: []NamedTy{{"count", small}}}
	cnt := func(x string) *Expr { return &Expr{K: EField, E: v(x), X: "count"} }
	isOk := func(c *Expr) *Fn {
		return &Fn{Name: "is_ok", Params: []Param{{Name: "i", Ty: inst}}, Result: &Ty{K: TBoolean},
			Body: block(ret(c))}
	}
	inc := &Fn{Name: "inc", Params: []Param{{Name: "i", Ty: inst}}, Result: small,
		Require: []*Expr{call("is_ok", v("i"))}, Body: block(ret(pr("add", cnt("i"), lit(1))))}
	wantProven(t, &Program{Fns: []*Fn{isOk(pr("lt", cnt("i"), lit(10))), inc}})
	wantUnproven(t, &Program{Fns: []*Fn{isOk(pr("le", cnt("i"), lit(10))), inc}}, "RangeOverflow")
	// a body that calls a predicate is read through it (finding #1340)
	other := &Fn{Name: "other", Params: []Param{{Name: "i", Ty: inst}}, Result: &Ty{K: TBoolean},
		Body: block(ret(pr("lt", cnt("i"), lit(10))))}
	wantProven(t, &Program{Fns: []*Fn{other, isOk(call("other", v("i"))), inc}})
	weak := &Fn{Name: "weak", Params: []Param{{Name: "i", Ty: inst}}, Result: &Ty{K: TBoolean},
		Body: block(ret(pr("le", cnt("i"), lit(10))))}
	wantUnproven(t, &Program{Fns: []*Fn{weak, isOk(call("weak", v("i"))), inc}}, "RangeOverflow")
	// a self-calling predicate runs out of depth and gives no facts
	loop := &Fn{Name: "loop", Params: []Param{{Name: "i", Ty: inst}}, Result: &Ty{K: TBoolean},
		Body: block(ret(call("loop", v("i"))))}
	wantUnproven(t, &Program{Fns: []*Fn{loop, isOk(call("loop", v("i"))), inc}}, "RangeOverflow")
	// at a call: the callee's require through the predicate, from the caller's state
	use := func(req *Expr, arg *Expr) *Fn {
		return &Fn{Name: "use", Params: []Param{{Name: "j", Ty: inst}}, Result: small,
			Require: []*Expr{req}, Body: block(ret(call("inc", arg)))}
	}
	ok := isOk(pr("lt", cnt("i"), lit(10)))
	wantProven(t, &Program{Fns: []*Fn{ok, inc, use(pr("le", cnt("j"), lit(5)), v("j"))}})
	wantUnproven(t, &Program{Fns: []*Fn{ok, inc, use(blit(true), v("j"))}}, "AssertError: require")
	// a record argument: the predicate reads its field in the callee's frame
	rec := func(n int64) *Expr { return &Expr{K: ERecord, Name: "Inst", Fields: []NamedExpr{{"count", lit(n)}}} }
	wantProven(t, &Program{Fns: []*Fn{ok, inc, use(blit(true), rec(3))}})
	wantUnproven(t, &Program{Fns: []*Fn{ok, inc, use(blit(true), rec(10))}}, "AssertError: require")
	// a predicate call whose argument is not a variable is not read through
	// the predicate: the condition gives nothing
	nv := &Fn{Name: "nv", Params: []Param{{Name: "j", Ty: inst}}, Result: small,
		Body: block(cond(call("is_ok", rec(3)), block(ret(pr("add", cnt("j"), lit(1)))), block(ret(lit(0)))))}
	wantUnproven(t, &Program{Fns: []*Fn{ok, nv}}, "RangeOverflow")
	// an if condition through the predicate narrows the field
	branch := &Fn{Name: "br", Params: []Param{{Name: "j", Ty: inst}}, Result: small,
		Body: block(cond(call("is_ok", v("j")), block(ret(pr("add", cnt("j"), lit(1)))), block(ret(lit(0)))))}
	wantProven(t, &Program{Fns: []*Fn{ok, branch}})
	// nested in and / not (finding #802); under or it gives nothing
	incR := func(req *Expr) *Fn { f := *inc; f.Require = []*Expr{req}; return &f }
	wantProven(t, &Program{Fns: []*Fn{ok, incR(pr("and", blit(true), call("is_ok", v("i"))))}})
	wantProven(t, &Program{Fns: []*Fn{ok, incR(pr("not", pr("not", call("is_ok", v("i")))))}})
	wantUnproven(t, &Program{Fns: []*Fn{ok, incR(pr("or", call("is_ok", v("i")), blit(true)))}}, "RangeOverflow")
}

// TestKeyedCallAtomArgs (finding #814, Lean `argV`, `argPure`, `isKey`): a
// call atom's argument is a variable, a nullary pure call (#c:g) or an integer
// literal (#i:n); a variable named like a key, or an impure nullary call, has
// no key. A key renames to itself (Lean `renArg`).
func TestKeyedCallAtomArgs(t *testing.T) {
	r := rangeTy("R", 0, 1000)
	c := &Fn{Name: "k", Result: r, Body: block(ret(lit(5)))}
	f := &Fn{Name: "f", Params: []Param{{Name: "a", Ty: r}, {Name: "b", Ty: r}, {Name: "c", Ty: r}}, Result: r,
		Body: block(ret(v("a")))}
	p := &Program{Fns: []*Fn{c, f}}
	a, ok := callAtomAny(p, call("f", v("x"), call("k"), lit(-3)))
	if !ok || a.Path != "."+callF+".x.#c:k.#i:-3" {
		t.Fatalf("keyed atom: %v %v", a, ok)
	}
	if _, ok := callAtomAny(p, call("f", v("#x"), call("k"), lit(1))); ok {
		t.Fatal("a key-named variable has no key")
	}
	if _, ok := callAtomAny(p, call("f", v("x"), call("nope"), lit(1))); ok {
		t.Fatal("an impure nullary call has no key")
	}
	σ := map[string]renEntry{"x": {"y", r}}
	if b, ok := renAtom(σ, a); !ok || b.Path != "."+callF+".y.#c:k.#i:-3" {
		t.Fatalf("renamed keyed atom: %v %v", b, ok)
	}
	if _, ok := renAtom(map[string]renEntry{"x": {"#y", r}}, a); ok {
		t.Fatal("a key-named caller variable does not rename")
	}
}

// A callee's ensure over result holds at every occurrence of its call atom in an
// evaluated condition (finding #814 item 3, Lean `atomEns`, `callEns`).
func TestAtomEnsureFacts(t *testing.T) {
	r := rangeTy("R", 0, 1000)
	g := &Fn{Name: "g", Params: []Param{{Name: "a", Ty: r}}, Result: r,
		Ensure: []*Expr{pr("le", v("result"), lit(50)), pr("le", v("result"), v("a"))}, Body: block(decl("t", r, lit(0)), ret(v("t")))}
	p := &Program{Fns: []*Fn{g}}
	a, ok := callAtomAny(p, call("g", v("x")))
	if !ok {
		t.Fatal("no call atom")
	}
	fs := atomEns(p, a)
	if len(fs) != 2 || len(fs[0].Ts) != 1 || fs[0].Ts[0].A != a || fs[0].C.Int64() != -50 {
		t.Fatalf("ensure facts of the atom: %v", fs)
	}
	// result <= a, the parameter renamed to the argument x (finding #814 (c)(2))
	if len(fs[1].Ts) != 2 || fs[1].C.Sign() != 0 {
		t.Fatalf("the parameter's fact renamed: %v", fs[1])
	}
	for _, q := range fs[1].Ts {
		if q.A != a && q.A != (atom{X: "x"}) {
			t.Fatalf("the parameter's fact renamed: %v", fs[1])
		}
	}
	if fs := atomEns(p, atom{X: "g"}); fs != nil {
		t.Fatal("a variable atom has no ensure facts")
	}
	got := condFacts(p, AState{}, pr("lt", lit(0), call("g", v("x"))), true)
	if len(got) != 3 {
		t.Fatalf("condition facts with the atom's ensure: %v", got)
	}
	// an assigned parameter no longer holds its argument: its fact is dropped
	g.Body = block(&Stmt{K: SAssign, X: "a", E: lit(0)}, ret(lit(0)))
	if fs := atomEns(p, a); len(fs) != 1 {
		t.Fatalf("an assigned parameter's fact kept: %v", fs)
	}
	// a key argument names no variable: only the fact over result
	k, ok := callAtomAny(p, call("g", lit(3)))
	g.Body = block(decl("t", r, lit(0)), ret(v("t")))
	if !ok {
		t.Fatal("no call atom on a literal")
	}
	if fs := atomEns(p, k); len(fs) != 1 {
		t.Fatalf("a key argument renamed: %v", fs)
	}
}

// A pure call evaluated at analysis time (finding #814 (b)(ii), (b)(iii);
// Proof.lean retKnown, callVals, Examples retKnownProg): gran returns mk(1),
// a record whose key(.) reads 1, and key(mk(0)) reads 0, so its ensure
// key(result) > key(mk0()) holds. Not when gran returns mk(0).
func TestEvaluatedCallFacts(t *testing.T) {
	r := rangeTy("R", 0, 1000)
	rec := &Ty{K: TRecord, Name: "D", Fields: []NamedTy{{Name: "us", Ty: r}}}
	prog := func(n int64) *Program {
		mk := &Fn{Name: "mk", Params: []Param{{Name: "a", Ty: r}}, Result: rec,
			Body: block(ret(&Expr{K: ERecord, Name: "D", Fields: []NamedExpr{{Name: "us", E: v("a")}}}))}
		key := &Fn{Name: "key", Params: []Param{{Name: "d", Ty: rec}}, Result: r,
			Body: block(ret(&Expr{K: EField, X: "us", E: v("d")}))}
		mk0 := &Fn{Name: "mk0", Result: rec, Body: block(ret(call("mk", lit(0))))}
		gran := &Fn{Name: "gran", Result: rec,
			Ensure: []*Expr{pr("lt", call("key", call("mk0")), call("key", v("result")))},
			Body:   block(ret(call("mk", lit(n))))}
		return &Program{Fns: []*Fn{mk, key, mk0, gran}}
	}
	wantProven(t, prog(1))
	wantUnproven(t, prog(0), "AssertError: ensure")
}

// TestCondFEq: `l == r` taken true gives both differences (Lean `condF` `.eq`);
// taken false it gives none.
func TestCondFEq(t *testing.T) {
	p := &Program{}
	if fs := condF(p, pr("eq", v("i"), pr("add", v("j"), lit(1))), true); len(fs) != 2 {
		t.Errorf("i == j + 1 true: %d facts", len(fs))
	}
	if fs := condF(p, pr("eq", v("i"), v("j")), false); len(fs) != 0 {
		t.Errorf("i == j false: %d facts", len(fs))
	}
}

// The body `return d.us` of a pure function is the fact tn(d) = d.us at a
// call atom, renamed through a parameter that binds identically, and bounds
// the call's own value as a divisor (finding #856 option (b); Lean
// `bodyFacts`, `selfEns`, `callFs`, EnsCond.bodyFacts_hold).
func TestBodyFactsDivisor(t *testing.T) {
	r := rangeTy("R", 0, 1000)
	rec := &Ty{K: TRecord, Name: "D", Fields: []NamedTy{{Name: "us", Ty: r}}}
	tn := &Fn{Name: "tn", Params: []Param{{Name: "d", Ty: rec}}, Result: r,
		Body: block(ret(&Expr{K: EField, X: "us", E: v("d")}))}
	use := func(req []*Expr) *Program {
		return &Program{Fns: []*Fn{tn, {Name: "use", Params: []Param{{Name: "p", Ty: rec}}, Result: r,
			Require: req, Body: block(ret(pr("quot", lit(100), call("tn", v("p")))))}}}
	}
	wantProven(t, use([]*Expr{pr("le", lit(1), &Expr{K: EField, X: "us", E: v("p")})}))
	wantUnproven(t, use(nil), "DivisionByZero")
}

func TestInsertLiteralIntoEmptyMap(t *testing.T) {
	text := listTy(codePointTy())
	m := &Ty{K: TMap, Key: text, Val: text}
	empty := &Fn{Name: "empty", Result: m,
		Ensure: []*Expr{pr("eq", pr("count", v("result")), lit(0))},
		Body:   block(ret(&Expr{K: EVal, V: &Val{K: VMap}}))}
	main := mainFn(
		decl("m", m, pr("insert", call("empty"), listLit('a'), listLit('b'))),
		assert(pr("eq", pr("count", v("m")), lit(1))),
	)
	wantProven(t, &Program{Fns: []*Fn{empty, main}, Main: "main"})
}

// ---- the map owner steps (Core.lean mapRelease, mapClear, mapPut, mapMerge, mapTake, #811) ------

func mapOwnerFn(body ...*Stmt) *Program {
	mt := &Ty{K: TMap, Key: small, Val: &Ty{K: THandle, Name: "File"}}
	fn := mainFn(&Stmt{K: SWith, X: "m", Ty: mt, E: &Expr{K: EVal, V: &Val{K: VMap}}, Body: body})
	return &Program{Fns: []*Fn{fn}, Main: "main"}
}

func TestMapOwnerSteps(t *testing.T) {
	// a put of an in-range key, a clear, a release and a take, over a map owner
	wantProven(t, mapOwnerFn(
		&Stmt{K: SMapPut, X: "m", E: lit(1), Dst: "f"},
		&Stmt{K: SMapClear, X: "m"},
		&Stmt{K: SMapRelease, X: "m", E: lit(2)},
		&Stmt{K: SMapTake, X: "m", Dst: "t", E: lit(3), Body: block()},
	))
	// a put binds its key to the key type (R-17-MAP-2): 200 is outside 0..100
	wantUnproven(t, mapOwnerFn(&Stmt{K: SMapPut, X: "m", E: lit(200), Dst: "f"}), "put key into m")
	// the key of a release is evaluated: a division by zero is an obligation
	wantUnproven(t, mapOwnerFn(&Stmt{K: SMapRelease, X: "m", E: pr("quot", lit(1), lit(0))}), "DivisionByZero")
}

// ---- a consuming match of a fallible owner (Core.lean withMatch, #2215) ---------------------

func withMatchFn(success, failure []*Stmt) *Program {
	handle := &Ty{K: TOpt, Elem: &Ty{K: THandle, Name: "File"}}
	body := &Stmt{K: SWithMatch, X: "w", Dst: "f", Then: success, Else: failure}
	fn := mainFn(&Stmt{K: SWith, X: "w", Ty: handle, E: &Expr{K: EVal, V: &Val{K: VNone}}, Body: []*Stmt{body}})
	return &Program{Fns: []*Fn{fn}, Main: "main"}
}

func TestWithMatch(t *testing.T) {
	// both arms are analysed: an obligation in either is reported
	wantProven(t, withMatchFn(block(), block()))
	wantUnproven(t, withMatchFn(block(&Stmt{K: SAssert, E: pr("le", lit(2), lit(1))}), block()), "AssertError")
	wantUnproven(t, withMatchFn(block(), block(&Stmt{K: SAssert, E: pr("le", lit(2), lit(1))})), "AssertError")
}

func TestConcatLiteralsKeepCodePoint(t *testing.T) {
	str := listTy(codePointTy())
	program := func(e *Expr) *Program {
		fn := &Fn{
			Name:   "format",
			Params: []Param{{Name: "text", Ty: str}},
			Result: str,
			Body:   block(ret(e)),
		}
		return &Program{Main: "format", Fns: []*Fn{fn}}
	}
	suffix := func(e *Expr) *Expr { return pr("concat", v("text"), e) }
	prefix := func(e *Expr) *Expr { return pr("concat", e, v("text")) }
	ascii := listLit(':', ' ')
	bounds := listLit(0xD7FF, 0xE000, 0x10FFFF)
	wantProven(t, program(suffix(bounds)))
	wantProven(t, program(suffix(pr("cpList", ascii))))
	wantProven(t, program(prefix(bounds)))
	wantProven(t, program(pr("concat", prefix(ascii), bounds)))

	decimal := &Expr{K: EVal, V: &Val{K: VList, Elems: []*Val{{K: VDec, N: bi(58)}}}}
	for _, invalid := range []*Expr{listLit(0xD800), listLit(0x110000), decimal} {
		wantUnproven(t, program(suffix(invalid)), "return: nothing is known")
		wantUnproven(t, program(prefix(invalid)), "return: nothing is known")
	}
}
