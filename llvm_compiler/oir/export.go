package oir

import (
	"encoding/json"
	"fmt"
)

// The Lean export (W4 of docs/spec/design/rc_reliability.md 3): a function's OIR in the
// JSON shape of Lean's derived encoding of `Counted.Prog`
// (lean/featherweight/COUNTED.md, "The JSON shape the Go side produces"),
// so `counted check prog.json` can judge it and the agreement test can
// compare that verdict with Validate's.
//
// The Lean fragment is narrower than the Go OIR. The mapping:
//
//   - const, copy, move, drop: the same instructions (a scalar const is
//     `raw t 0`; a reference const is `const t k` of the descriptor's
//     immortal literal);
//   - an IOp is a call of a stub function whose parameters have the
//     operands' kinds (a Val operand borrowed, a Loan of a reference lent,
//     a scalar passed by value) and whose results are the IOp's: D-RC-12's
//     one convention. A Consume operand is passed borrowed and dropped
//     right after the call (the callee took its own reference): the same
//     ownership effect. The stub's body raises, so it type-checks with any
//     signature;
//   - an IOp's panic edge is the call's (pv, pb); an IOp that does not
//     raise gets a synthesized edge to a block that drops what the Go
//     state says is owned there and raises: if the Go state is wrong, Lean
//     rejects the synthesized block;
//   - TSwitch is a read of its subject (copy, then drop when a reference)
//     and a chain of cbr on fresh scalars;
//   - a program is the function, its stubs and a trivial main.
//
// Outside the fragment (counted by ExportLean's reason): a function with a
// Releasable variable (Lean has no linear kind), an owned parameter, a call
// that takes its operands on its panic edge, or a
// scalar loan parameter.

type jsonObj = map[string]any

func jkind(k Kind) any {
	if !k.Ref {
		return "raw"
	}
	return jsonObj{"ref": jsonObj{"d": k.D}}
}

// LeanFragment reports why f is outside the Lean fragment ("" when inside).
func LeanFragment(u *Unit, f *Func) string {
	for _, p := range f.Params {
		if p.Own {
			return "owned-param"
		}
		if p.Loan && !p.Kind.Ref {
			return "scalar-loan-param"
		}
	}
	for _, v := range f.Vars {
		if u.Linear(v.Kind) {
			return "releasable"
		}
	}
	// a call that takes its operands on the panic edge too (an owned
	// parameter, finding #1277): the export passes a Consume operand
	// borrowed and drops it after the call, which the edge does not see
	for _, b := range f.Blocks {
		for _, in := range b.Instrs {
			if in.Takes {
				return "takes-owned"
			}
		}
	}
	return ""
}

type sig struct {
	params  string
	results string
}

type exporter struct {
	u     *Unit
	f     *Func
	fns   []any // the program's functions after the exported one
	stubs map[sig]int
	nvars int
	pvSyn int
	extra []any // blocks appended after the function's own
	nb    int   // the function's block count, then the next free index
	pre   [][]astate
}

// ExportProgram returns the Lean program of the single function f.
func ExportProgram(u *Unit, f *Func) ([]byte, error) {
	if why := LeanFragment(u, f); why != "" {
		return nil, fmt.Errorf("outside the Lean fragment: %s", why)
	}
	e := &exporter{u: u, f: f, stubs: map[sig]int{}, nvars: len(f.Vars), nb: len(f.Blocks)}
	e.pvSyn = e.nvars
	e.nvars++
	e.states()
	fn := e.function()
	fns := []any{fn}
	fns = append(fns, e.fns...)
	mainIdx := len(fns)
	fns = append(fns, jsonObj{"params": []any{}, "results": []any{}, "nvars": 1,
		"blocks": []any{jsonObj{"instrs": []any{}, "term": jsonObj{"ret": jsonObj{"xs": []any{}}}}}})
	var descs []any
	var lits []any
	for d := range u.Descs {
		descs = append(descs, []any{})
		lits = append(lits, jsonObj{"desc": d, "fields": []any{}})
	}
	prog := jsonObj{"descs": descs, "lits": lits, "fns": fns, "main": mainIdx, "panicKind": jkind(f.PanicKind)}
	return json.Marshal(prog)
}

// ExportCase is one program of the agreement test: a function (or a
// mutant of one) in the Lean shape, with the Go validator's verdict.
type ExportCase struct {
	Name string          `json:"name"`
	Go   string          `json:"go"` // "accepted" or "rejected"
	Prog json.RawMessage `json:"prog"`
}

// ExportLean returns the agreement-test cases of the functions of fs
// inside the Lean fragment, as a JSON array: each function, and up to
// mutants of it obtained by deleting one copy or drop or duplicating one
// drop (the falsifiability of plan 2.7), each with Go's verdict; how many
// functions were exported, and the others by the reason they are outside.
func ExportLean(u *Unit, fs []*Func, mutants int) ([]byte, int, map[string]int) {
	outside := map[string]int{}
	var cases []ExportCase
	n := 0
	for _, f := range fs {
		if why := LeanFragment(u, f); why != "" {
			outside[why]++
			continue
		}
		add := func(name string, g *Func) {
			data, err := ExportProgram(u, g)
			if err != nil {
				return
			}
			verdict := "accepted"
			if len(Validate(u, g)) > 0 {
				verdict = "rejected"
			}
			cases = append(cases, ExportCase{Name: name, Go: verdict, Prog: data})
		}
		add(f.Name, f)
		n++
		k := 0
		for bi, blk := range f.Blocks {
			for ii, in := range blk.Instrs {
				if k >= mutants || (in.Op != IDrop && in.Op != ICopy) {
					continue
				}
				g := cloneFunc(f)
				gb := g.Blocks[bi]
				gb.Instrs = append(gb.Instrs[:ii:ii], gb.Instrs[ii+1:]...)
				add(fmt.Sprintf("%s#del%d.%d", f.Name, bi, ii), g)
				k++
				if in.Op == IDrop && k < mutants {
					g := cloneFunc(f)
					gb := g.Blocks[bi]
					gb.Instrs = append(gb.Instrs[:ii+1:ii+1], gb.Instrs[ii:]...)
					add(fmt.Sprintf("%s#dup%d.%d", f.Name, bi, ii), g)
					k++
				}
			}
		}
	}
	out, _ := json.Marshal(cases)
	return out, n, outside
}

// cloneFunc copies f's blocks and instruction lists (the instructions
// themselves are shared: mutants only delete or repeat them).
func cloneFunc(f *Func) *Func {
	g := *f
	g.Blocks = make([]*Block, len(f.Blocks))
	for i, b := range f.Blocks {
		nb := *b
		nb.Instrs = append([]*Instr(nil), b.Instrs...)
		g.Blocks[i] = &nb
	}
	return &g
}

// states computes the Go validator's state before each instruction (for
// the synthesized panic edges).
func (e *exporter) states() {
	v := &validator{u: e.u, f: e.f, n: len(e.f.Vars)}
	entry, err := v.entry()
	if err != nil {
		return
	}
	v.infer(entry)
	e.pre = make([][]astate, len(e.f.Blocks))
	for bi, blk := range e.f.Blocks {
		a := v.annOf(bi).clone()
		for _, in := range blk.Instrs {
			e.pre[bi] = append(e.pre[bi], a.clone())
			if err := v.xfer(a, in, false); err != nil {
				break
			}
		}
	}
}

func (e *exporter) stub(params []any, results []any) int {
	pk, _ := json.Marshal(params)
	rk, _ := json.Marshal(results)
	key := sig{string(pk), string(rk)}
	if i, ok := e.stubs[key]; ok {
		return i
	}
	n := len(params) + 1
	ps := make([]any, len(params))
	for i, p := range params {
		pp := p.(jsonObj)
		ps[i] = jsonObj{"v": i, "kind": pp["kind"], "loan": pp["loan"]}
	}
	t := len(params)
	body := jsonObj{
		"instrs": []any{jsonObj{"new": jsonObj{"t": t, "d": e.f.PanicKind.D, "xs": []any{}}}},
		"term":   jsonObj{"panic": jsonObj{"x": t}},
	}
	e.fns = append(e.fns, jsonObj{"params": ps, "results": results, "nvars": n, "blocks": []any{body}})
	idx := len(e.fns) // the exported function is index 0
	e.stubs[key] = idx
	return idx
}

func (e *exporter) fresh() int {
	e.nvars++
	return e.nvars - 1
}

func (e *exporter) function() jsonObj {
	f := e.f
	var params []any
	for _, p := range f.Params {
		params = append(params, jsonObj{"v": p.V, "kind": jkind(p.Kind), "loan": p.Loan})
	}
	var results []any
	for _, r := range f.Results {
		results = append(results, jkind(r))
	}
	var blocks []any
	for bi, blk := range f.Blocks {
		var instrs []any
		for k, in := range blk.Instrs {
			instrs = append(instrs, e.instr(bi, k, in)...)
		}
		instrs, term := e.term(instrs, &blk.Term)
		blocks = append(blocks, jsonObj{"instrs": instrs, "term": term})
	}
	blocks = append(blocks, e.extra...)
	if params == nil {
		params = []any{}
	}
	if results == nil {
		results = []any{}
	}
	return jsonObj{"params": params, "results": results, "nvars": e.nvars, "blocks": blocks}
}

func ints(xs []int) []any {
	out := make([]any, len(xs))
	for i, x := range xs {
		out[i] = x
	}
	return out
}

func (e *exporter) instr(bi, k int, in *Instr) []any {
	switch in.Op {
	case IConst:
		t := in.T[0]
		if !e.f.Vars[t].Kind.Ref {
			return []any{jsonObj{"raw": jsonObj{"t": t, "n": 0}}}
		}
		return []any{jsonObj{"const": jsonObj{"t": t, "k": e.f.Vars[t].Kind.D}}}
	case ICopy:
		return []any{jsonObj{"copy": jsonObj{"t": in.T[0], "x": in.Args[0].V}}}
	case IMove:
		return []any{jsonObj{"move": jsonObj{"t": in.T[0], "x": in.Args[0].V}}}
	case IDrop:
		return []any{jsonObj{"drop": jsonObj{"x": in.Args[0].V}}}
	}
	// IOp: a stub call
	var sparams, args []any
	var drops []any
	for _, a := range in.Args {
		k := Raw
		if a.V >= 0 && a.V < len(e.f.Vars) {
			k = e.f.Vars[a.V].Kind
		}
		switch {
		case a.M == Loan && k.Ref:
			sparams = append(sparams, jsonObj{"kind": jkind(k), "loan": true})
			args = append(args, jsonObj{"loan": jsonObj{"v": a.V}})
		default:
			sparams = append(sparams, jsonObj{"kind": jkind(k), "loan": false})
			args = append(args, jsonObj{"val": jsonObj{"v": a.V}})
			if a.M == Consume && k.Ref {
				drops = append(drops, jsonObj{"drop": jsonObj{"x": a.V}})
			}
		}
	}
	var results []any
	for _, t := range in.T {
		results = append(results, jkind(e.f.Vars[t].Kind))
	}
	if sparams == nil {
		sparams = []any{}
	}
	if results == nil {
		results = []any{}
	}
	fi := e.stub(sparams, results)
	pv, pb := in.PV, in.PB
	if !in.Raise {
		pv, pb = e.pvSyn, e.landing(bi, k)
	}
	if args == nil {
		args = []any{}
	}
	call := jsonObj{"call": jsonObj{"ts": ints(in.T), "f": fi, "args": args, "pv": pv, "pb": pb}}
	return append([]any{call}, drops...)
}

// landing synthesizes the panic edge of a non-raising IOp: drop what the
// Go state owns before it (the loans go back), raise.
func (e *exporter) landing(bi, k int) int {
	var instrs []any
	loan := map[int]bool{}
	for _, p := range e.f.Params {
		if p.Loan {
			loan[p.V] = true
		}
	}
	if bi < len(e.pre) && k < len(e.pre[bi]) {
		for x, s := range e.pre[bi][k] {
			if s.s == aOwn && !loan[x] {
				instrs = append(instrs, jsonObj{"drop": jsonObj{"x": x}})
			}
		}
	}
	if instrs == nil {
		instrs = []any{}
	}
	e.extra = append(e.extra, jsonObj{"instrs": instrs, "term": jsonObj{"panic": jsonObj{"x": e.pvSyn}}})
	e.nb++
	return e.nb - 1
}

func (e *exporter) term(instrs []any, t *Term) ([]any, any) {
	if instrs == nil {
		instrs = []any{}
	}
	switch t.Tag {
	case TGoto:
		return instrs, jsonObj{"goto": jsonObj{"b": t.To[0]}}
	case TCbr:
		return instrs, jsonObj{"cbr": jsonObj{"x": t.X, "b1": t.To[0], "b2": t.To[1]}}
	case TRet:
		return instrs, jsonObj{"ret": jsonObj{"xs": ints(t.Xs)}}
	case TPanic:
		return instrs, jsonObj{"panic": jsonObj{"x": t.X}}
	}
	// TSwitch: read the subject, then a chain of cbr
	s := e.fresh()
	instrs = append(instrs, jsonObj{"copy": jsonObj{"t": s, "x": t.X}})
	if t.X >= 0 && t.X < len(e.f.Vars) && e.f.Vars[t.X].Kind.Ref {
		instrs = append(instrs, jsonObj{"drop": jsonObj{"x": s}})
	}
	if len(t.To) == 1 {
		return instrs, jsonObj{"goto": jsonObj{"b": t.To[0]}}
	}
	c := e.fresh()
	next := func() int { e.nb++; return e.nb - 1 }
	var chain []int
	for i := 0; i < len(t.To)-2; i++ {
		chain = append(chain, next())
	}
	instrs = append(instrs, jsonObj{"raw": jsonObj{"t": c, "n": 0}})
	first := len(t.To) - 1
	if len(chain) > 0 {
		first = chain[0]
	}
	term := jsonObj{"cbr": jsonObj{"x": c, "b1": t.To[0], "b2": first}}
	for i := range chain {
		b2 := t.To[len(t.To)-1]
		if i+1 < len(chain) {
			b2 = chain[i+1]
		}
		e.extra = append(e.extra, jsonObj{
			"instrs": []any{jsonObj{"raw": jsonObj{"t": c, "n": 0}}},
			"term":   jsonObj{"cbr": jsonObj{"x": c, "b1": t.To[i+1], "b2": b2}},
		})
	}
	if len(chain) == 0 {
		term = jsonObj{"cbr": jsonObj{"x": c, "b1": t.To[0], "b2": t.To[1]}}
	}
	return instrs, term
}
