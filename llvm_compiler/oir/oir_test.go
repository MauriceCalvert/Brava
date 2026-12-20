package oir

import (
	"strings"
	"testing"
)

// unit returns a unit with a String-like descriptor 0, a Releasable
// descriptor 1 and the panic record descriptor 2.
func testUnit() *Unit {
	u := &Unit{Name: "t"}
	u.Desc("String", false)
	u.Desc("File", true)
	u.Desc("PanicRecord", false)
	return u
}

var (
	kStr = RefTo(0)
	kLin = RefTo(1)
	kPR  = RefTo(2)
)

// fb is a tiny builder for hand-written test functions.
type fb struct {
	f   *Func
	cur int
}

func newFB(name string) *fb {
	f := &Func{Name: name, PanicKind: kPR}
	b := &fb{f: f}
	b.cur = f.NewBlock("entry")
	return b
}

func (b *fb) v(name string, k Kind) int { return b.f.NewVar(name, k) }
func (b *fb) at(blk int)                { b.cur = blk }
func (b *fb) add(in *Instr) *Instr {
	b.f.Blocks[b.cur].Instrs = append(b.f.Blocks[b.cur].Instrs, in)
	return in
}
func (b *fb) term(t Term) { b.f.Blocks[b.cur].Term = t }

func op(what string, ts []int, args ...Arg) *Instr {
	return &Instr{Op: IOp, Class: CPrim, What: what, T: ts, Args: args}
}

// straight: s = concat(p, p); t = get(s); return t  (s dies after get)
func straight() *Func {
	b := newFB("straight")
	p := b.v("p", kStr)
	b.f.Params = []Param{{V: p, Kind: kStr}}
	b.f.Results = []Kind{kStr}
	s := b.v("s", kStr)
	t := b.v("t", kStr)
	b.add(op("concat", []int{s}, Arg{p, Val}, Arg{p, Val}))
	b.add(op("get", []int{t}, Arg{s, Val}))
	b.term(Term{Tag: TRet, Xs: []int{t}})
	return b.f
}

// loop: x = lit; while c: y = op(x); x <- y (move); end; return x — and a
// panic edge from a raising call inside the loop to the function's exit.
func loop() *Func {
	b := newFB("loop")
	b.f.Results = []Kind{kStr}
	x := b.v("x", kStr)
	c := b.v("c", Raw)
	y := b.v("y", kStr)
	pv := b.v("pv", kPR)
	b.add(&Instr{Op: IConst, T: []int{x}, What: "a"})
	head := b.f.NewBlock("head")
	body := b.f.NewBlock("body")
	done := b.f.NewBlock("done")
	exit := b.f.NewBlock("panic.exit")
	b.term(Term{Tag: TGoto, To: []int{head}})
	b.at(head)
	b.add(op("test", []int{c}, Arg{x, Val}))
	b.term(Term{Tag: TCbr, X: c, To: []int{body, done}})
	b.at(body)
	call := op("call", []int{y}, Arg{x, Val})
	call.Raise, call.PV, call.PB = true, pv, exit
	b.add(call)
	b.add(&Instr{Op: IMove, T: []int{x}, Args: []Arg{{y, Consume}}})
	b.term(Term{Tag: TGoto, To: []int{head}})
	b.at(done)
	b.term(Term{Tag: TRet, Xs: []int{x}})
	b.at(exit)
	b.term(Term{Tag: TPanic, X: pv})
	return b.f
}

// loan: mutable q: String; r = op(consume q-dup)…; q is given back at
// both exits; a scalar loan too.
func loan() *Func {
	b := newFB("loan")
	q := b.v("q", kStr)
	n := b.v("n", Raw)
	b.f.Params = []Param{{V: q, Kind: kStr, Loan: true}, {V: n, Kind: Raw, Loan: true}}
	r := b.v("r", kStr)
	pv := b.v("pv", kPR)
	exit := b.f.NewBlock("panic.exit")
	c := op("call", nil, Arg{q, Loan}, Arg{n, Loan})
	c.Raise, c.PV, c.PB = true, pv, exit
	b.add(c)
	b.add(op("new", []int{r}, Arg{q, Consume}))
	b.add(&Instr{Op: IMove, T: []int{q}, Args: []Arg{{r, Consume}}})
	b.term(Term{Tag: TRet})
	b.at(exit)
	b.term(Term{Tag: TPanic, X: pv})
	return b.f
}

func complete(t *testing.T, f *Func) *Func {
	t.Helper()
	u := testUnit()
	if err := Insert(u, f); err != nil {
		t.Fatalf("%s: insert: %v", f.Name, err)
	}
	if errs := Validate(u, f); len(errs) > 0 {
		t.Fatalf("%s: rejected after insertion: %v\n%s", f.Name, errs, f.Dump())
	}
	return f
}

func TestInsertThenValidate(t *testing.T) {
	for _, f := range []*Func{straight(), loop(), loan()} {
		complete(t, f)
	}
	// the loop's raising call has a landing block that drops x
	f := complete(t, loop())
	if !strings.Contains(f.Dump(), "landing") {
		t.Errorf("no landing block on the panic edge:\n%s", f.Dump())
	}
}

// Every mutant obtained by deleting one copy or drop, or by duplicating a
// drop, of a completed function must be rejected (the validator is
// falsifiable, plan 2.7).
func TestValidatorRejectsMutants(t *testing.T) {
	for _, mk := range []func() *Func{straight, loop, loan} {
		base := complete(t, mk())
		for bi, blk := range base.Blocks {
			for k, in := range blk.Instrs {
				if in.Op != IDrop && in.Op != ICopy {
					continue
				}
				for _, dup := range []bool{false, true} {
					f := complete(t, mk())
					b := f.Blocks[bi]
					if dup {
						if in.Op != IDrop {
							continue
						}
						b.Instrs = append(b.Instrs[:k+1], append([]*Instr{b.Instrs[k]}, b.Instrs[k+1:]...)...)
					} else {
						b.Instrs = append(b.Instrs[:k:k], b.Instrs[k+1:]...)
					}
					if !dup && in.Op == IDrop && loanToPanicExit(f, bi, in.Args[0].V) {
						continue // (rule L: a loan goes back owned or dropped, both valid)
					}
					if errs := Validate(testUnit(), f); len(errs) == 0 {
						t.Errorf("%s: mutant (block %d instr %d %s, dup=%v) accepted:\n%s", f.Name, bi, k, in.Op, dup, f.Dump())
					}
				}
			}
		}
	}
}

// loanToPanicExit: v is a loan parameter of f and block bi goes on to the
// panic exit (a landing): there the loan may be given back owned or dropped.
func loanToPanicExit(f *Func, bi, v int) bool {
	loan := false
	for _, p := range f.Params {
		if p.V == v && p.Loan {
			loan = true
		}
	}
	if !loan {
		return false
	}
	t := f.Blocks[bi].Term
	return t.Tag == TPanic || (t.Tag == TGoto && len(t.To) == 1 && f.Blocks[t.To[0]].Term.Tag == TPanic && len(f.Blocks[t.To[0]].Instrs) == 0)
}

func TestValidatorChecks(t *testing.T) {
	u := testUnit()
	// a consumed borrow
	b := newFB("borrow")
	p := b.v("p", kStr)
	r := b.v("r", kStr)
	b.f.Params = []Param{{V: p, Kind: kStr}}
	b.f.Results = []Kind{kStr}
	b.add(op("new", []int{r}, Arg{p, Consume}))
	b.term(Term{Tag: TRet, Xs: []int{r}})
	if errs := Validate(u, b.f); len(errs) == 0 || !strings.Contains(errs[0].Msg, "borrowed") {
		t.Errorf("consumed borrow accepted: %v", errs)
	}
	// a copied Releasable
	b = newFB("linear")
	h := b.v("h", kLin)
	h2 := b.v("h2", kLin)
	b.add(op("open", []int{h}))
	b.add(&Instr{Op: ICopy, T: []int{h2}, Args: []Arg{{h, Val}}})
	b.add(&Instr{Op: IDrop, Args: []Arg{{h, Consume}}})
	b.add(&Instr{Op: IDrop, Args: []Arg{{h2, Consume}}})
	b.term(Term{Tag: TRet})
	if errs := Validate(u, b.f); len(errs) == 0 || !strings.Contains(errs[0].Msg, "Releasable") {
		t.Errorf("copied Releasable accepted: %v", errs)
	}
	// a lent variable read by the same call
	b = newFB("loanread")
	x := b.v("x", kStr)
	b.add(&Instr{Op: IConst, T: []int{x}})
	b.add(op("f", nil, Arg{x, Val}, Arg{x, Loan}))
	b.add(&Instr{Op: IDrop, Args: []Arg{{x, Consume}}})
	b.term(Term{Tag: TRet})
	if errs := Validate(u, b.f); len(errs) == 0 {
		t.Errorf("a loan read by its own call accepted")
	}
	// a panic edge that leaks: the raising call's owned value is not
	// dropped before the exit
	b = newFB("leak")
	y := b.v("y", kStr)
	pv := b.v("pv", kPR)
	exit := b.f.NewBlock("exit")
	b.add(&Instr{Op: IConst, T: []int{y}})
	c := op("call", nil, Arg{y, Val})
	c.Raise, c.PV, c.PB = true, pv, exit
	b.add(c)
	b.add(&Instr{Op: IDrop, Args: []Arg{{y, Consume}}})
	b.term(Term{Tag: TRet})
	b.at(exit)
	b.term(Term{Tag: TPanic, X: pv})
	if errs := Validate(u, b.f); len(errs) == 0 {
		t.Errorf("a leaking panic edge accepted")
	}
	// insertion repairs it
	if err := Insert(u, b.f); err != nil {
		t.Fatal(err)
	}
	// (the drop the test wrote stays; insertion adds the landing)
	if errs := Validate(u, b.f); len(errs) > 0 {
		t.Errorf("after insertion: %v\n%s", errs, b.f.Dump())
	}
}
