package oir

import (
	"strings"
	"testing"
)

// storeChain: a = store(consume p); [r = copy a, kept to the end, when
// share]; b = store(consume a); return b (and r).
func storeChain(share bool) *Func {
	b := newFB("chain")
	p := b.v("p", kStr)
	i := b.v("i", Raw)
	b.f.Params = []Param{{V: p, Kind: kStr, Own: true}, {V: i, Kind: Raw}}
	b.f.Results = []Kind{kStr}
	a := b.v("a", kStr)
	c := b.v("c", kStr)
	b.add(&Instr{Op: IOp, Class: CUpdate, What: "store-element", T: []int{a}, Args: []Arg{{p, Consume}, {i, Val}, {i, Val}}})
	if share {
		r := b.v("r", kStr)
		b.add(&Instr{Op: IOp, Class: CCall, What: "keep", T: []int{r}, Args: []Arg{{a, Val}}})
		b.add(&Instr{Op: IOp, Class: CUpdate, What: "store-element", T: []int{c}, Args: []Arg{{a, Consume}, {i, Val}, {i, Val}}})
		b.add(&Instr{Op: IDrop, Args: []Arg{{r, Consume}}})
	} else {
		n := b.v("n", Raw)
		b.add(op("count", []int{n}, Arg{a, Val}))
		b.add(&Instr{Op: IOp, Class: CUpdate, What: "store-element", T: []int{c}, Args: []Arg{{a, Consume}, {n, Val}, {i, Val}}})
	}
	b.term(Term{Tag: TRet, Xs: []int{c}})
	return b.f
}

func uniqueStores(f *Func) []bool {
	var out []bool
	for _, bb := range f.Blocks {
		for _, in := range bb.Instrs {
			if in.Class == CUpdate && in.What == "store-element" {
				out = append(out, in.Unique)
			}
		}
	}
	return out
}

// TestRuleUStoreChain: the second of two element stores is on the sole
// holder the first one made (rule U); the first, on an owned parameter of
// unknown holding, keeps its test. A read of the length between them keeps
// the fact.
func TestRuleUStoreChain(t *testing.T) {
	f := complete(t, storeChain(false))
	RuleU(f)
	if got := uniqueStores(f); len(got) != 2 || got[0] || !got[1] {
		t.Errorf("want [false true], got %v:\n%s", got, f.Dump())
	}
}

// TestRuleUShareEnds: a call given the List may keep it: the fact ends,
// and the second store keeps its test.
func TestRuleUShareEnds(t *testing.T) {
	f := complete(t, storeChain(true))
	RuleU(f)
	if got := uniqueStores(f); len(got) != 2 || got[0] || got[1] {
		t.Errorf("want [false false], got %v:\n%s", got, f.Dump())
	}
}

// TestRuleUJoin: the fact is a must-fact: a store reached from a path
// where the List was shared keeps its test.
func TestRuleUJoin(t *testing.T) {
	b := newFB("join")
	p := b.v("p", kStr)
	i := b.v("i", Raw)
	b.f.Params = []Param{{V: p, Kind: kStr, Own: true}, {V: i, Kind: Raw}}
	b.f.Results = []Kind{kStr}
	a := b.v("a", kStr)
	c := b.v("c", kStr)
	r := b.v("r", kStr)
	b.add(&Instr{Op: IOp, Class: CUpdate, What: "store-element", T: []int{a}, Args: []Arg{{p, Consume}, {i, Val}, {i, Val}}})
	th, el, jn := b.f.NewBlock("then"), b.f.NewBlock("else"), b.f.NewBlock("join")
	b.term(Term{Tag: TCbr, X: i, To: []int{th, el}})
	b.at(th)
	b.add(&Instr{Op: IOp, Class: CCall, What: "keep", T: []int{r}, Args: []Arg{{a, Val}}})
	b.add(&Instr{Op: IDrop, Args: []Arg{{r, Consume}}})
	b.term(Term{Tag: TGoto, To: []int{jn}})
	b.at(el)
	b.term(Term{Tag: TGoto, To: []int{jn}})
	b.at(jn)
	b.add(&Instr{Op: IOp, Class: CUpdate, What: "store-element", T: []int{c}, Args: []Arg{{a, Consume}, {i, Val}, {i, Val}}})
	b.term(Term{Tag: TRet, Xs: []int{c}})
	f := complete(t, b.f)
	RuleU(f)
	if got := uniqueStores(f); len(got) != 2 || got[1] {
		t.Errorf("want the joined store tested, got %v:\n%s", got, f.Dump())
	}
}

// takeUnit is testUnit with a class and the token.
func takeUnit() (*Unit, Kind, Kind) {
	u := testUnit()
	cls := RefTo(u.Desc("Box", false))
	tok := RefTo(u.Desc(TokenDesc, false))
	return u, cls, tok
}

// takeRebuild: f1, tok = take-apart(consume x); [the token used wrongly];
// y = reuse(consume tok, consume f1); return y; a raise between the take
// and the rebuild when raise.
func takeRebuild(u *Unit, cls, tok Kind, misuse string, raise bool) *Func {
	b := newFB("take")
	x := b.v("x", cls)
	b.f.Params = []Param{{V: x, Kind: cls, Own: true}}
	b.f.Results = []Kind{cls}
	f1 := b.v("items", kStr)
	tk := b.v("token", tok)
	y := b.v("y", cls)
	b.add(&Instr{Op: IOp, Class: CGet, What: "take-apart", T: []int{f1, tk}, Args: []Arg{{x, Consume}}, Fields: []string{"items"}})
	switch misuse {
	case "copy":
		t2 := b.v("t2", tok)
		b.add(&Instr{Op: ICopy, T: []int{t2}, Args: []Arg{{tk, Val}}})
		b.add(&Instr{Op: IDrop, Args: []Arg{{t2, Consume}}})
	case "read":
		r := b.v("r", Raw)
		b.add(op("count", []int{r}, Arg{tk, Val}))
	}
	if raise {
		pv := b.v("pv", kPR)
		h := b.f.NewBlock("handler")
		c := &Instr{Op: IOp, Class: CCall, What: "f", Args: []Arg{{f1, Val}}}
		c.Raise, c.PV, c.PB = true, pv, h
		b.add(c)
		cont := b.f.NewBlock("cont")
		b.term(Term{Tag: TGoto, To: []int{cont}})
		b.at(h)
		b.term(Term{Tag: TPanic, X: pv})
		b.at(cont)
	}
	b.add(&Instr{Op: IOp, Class: CNew, What: "reuse", T: []int{y}, Args: []Arg{{tk, Consume}, {f1, Consume}}, Fields: []string{"items"}})
	b.term(Term{Tag: TRet, Xs: []int{y}})
	return b.f
}

// TestTakeTokenBalanced: a take and its rebuild complete and validate; on
// a panic edge between them the landing drops both the taken field and the
// token (T3).
func TestTakeTokenBalanced(t *testing.T) {
	u, cls, tok := takeUnit()
	for _, raise := range []bool{false, true} {
		f := takeRebuild(u, cls, tok, "", raise)
		if err := Insert(u, f); err != nil {
			t.Fatalf("insert: %v", err)
		}
		if errs := Validate(u, f); len(errs) > 0 {
			t.Fatalf("validate: %v\n%s", errs, f.Dump())
		}
		if raise {
			d := f.Dump()
			if !strings.Contains(d, "drop consume %4.token") && !strings.Contains(d, "drop consume %2.token") {
				t.Errorf("want the token dropped on the panic edge:\n%s", d)
			}
		}
	}
}

// TestValidatorTokenDiscipline: the validator rejects a token copied or
// read: a cell has one holder, and only a rebuild or its drop uses it.
func TestValidatorTokenDiscipline(t *testing.T) {
	u, cls, tok := takeUnit()
	for _, m := range []string{"copy", "read"} {
		f := takeRebuild(u, cls, tok, m, false)
		if err := Insert(u, f); err != nil {
			continue // (rejected before the validator: also a rejection)
		}
		if errs := Validate(u, f); len(errs) == 0 {
			t.Errorf("%s: want the token's misuse rejected:\n%s", m, f.Dump())
		}
	}
}
