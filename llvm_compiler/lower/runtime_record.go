package lower

import (
	"fmt"
	"sort"
	"strings"

	"bravac/lower/facts"
	"bravac/lower/ir"
)

// The runtime facts record (docs/spec/design/llvm_facts_design.md 2.4) and the facts it
// carries: C4 (a function raises nothing), C5 (a raise entry), C6 (it
// never returns). The runtime unit derives them from its own module after
// the status pass and writes them for every other unit, which reads them
// in place of any table of runtime names (p6ExternKind, p6Quiet, declSig).
// The emitter's own statements about a call (p6RaiseMark: this call
// raises; p6ClaimMark: this call raises nothing) are checked here
// against them.

// plainSig is a signature's plain form: its result and parameter types
// under sym, without linkage, attributes or names (the record's, and what
// the lowerer's declarations are compared with).
func plainSig(s ir.Signature, sym string) string {
	var ps []string
	for _, p := range s.Params {
		ps = append(ps, p.Type)
	}
	return s.Ret + " " + sym + "(" + strings.Join(ps, ", ") + ")"
}

// runtimePlainSigs is, in the runtime unit before the status pass, the
// plain signature of each function the runtime exports: its own
// (`@brava_rt_`) and its gateway's bodied functions (`@brava_Kernel32_`),
// which another unit of the runtime calls (docs/implement/runtime_units_plan.md).
func (l *lowerer) runtimePlainSigs() map[string]string {
	out := map[string]string{}
	for _, fn := range l.b.Mod.Funcs {
		sym := p6Sym(fn)
		if fn.Sig.Internal() || !strings.HasPrefix(sym, "@brava_") {
			continue
		}
		out[sym] = plainSig(fn.Sig, sym)
	}
	return out
}

// bodyGraph is one function's blocks as the derivations read them.
type bodyGraph struct {
	name   string
	blocks map[string][]string
	order  []string
}

func graphOf(fn *ir.Function) bodyGraph {
	g := bodyGraph{name: fn.Sig.Name, blocks: map[string][]string{}}
	for _, b := range fn.Blocks {
		var lines []string
		for _, ln := range b.Lines {
			lines = append(lines, strings.TrimSpace(ir.Plain(ln)))
		}
		g.blocks[b.Label] = lines
		g.order = append(g.order, b.Label)
	}
	return g
}

// textGraphs reads the functions the module defines as text.
func textGraphs(globals []string) []bodyGraph {
	var out []bodyGraph
	for _, gl := range globals {
		var g *bodyGraph
		label := ""
		for _, ln := range strings.Split(gl, "\n") {
			t := strings.TrimSpace(ir.Plain(ln))
			if g == nil {
				if m := p6DefineRe.FindStringSubmatch(t); m != nil {
					g = &bodyGraph{name: m[1], blocks: map[string][]string{}}
					label = "entry"
					g.order = append(g.order, label)
				}
				continue
			}
			if t == "}" {
				out = append(out, *g)
				g = nil
				continue
			}
			if lab := p6Label(ln); lab != "" {
				if len(g.blocks[label]) == 0 && label == "entry" && len(g.order) == 1 {
					g.order = nil
				}
				label = lab
				g.order = append(g.order, label)
				continue
			}
			if strings.TrimSpace(ln) == pUnreachNaked {
				// a naked function's terminator: its asm ends every path,
				// its asm may return (brava.stack_switch returns when the
				// fiber resumes), so for C6 it is a return
				t = "ret"
			}
			if t != "" {
				g.blocks[label] = append(g.blocks[label], t)
			}
		}
	}
	return out
}

// successors are the labels a terminator line names.
func successors(t string) []string {
	var out []string
	for rest := t; ; {
		i := strings.Index(rest, "label %")
		if i < 0 {
			return out
		}
		rest = rest[i+len("label %"):]
		j := 0
		for j < len(rest) && rest[j] != ',' && rest[j] != ' ' && rest[j] != ']' {
			j++
		}
		out = append(out, strings.Trim(rest[:j], `"`))
		rest = rest[j:]
	}
}

// walk visits g's reachable lines from its entry. at is called on each
// line, with the registers known to hold the status 1 (calls of a raise
// entry in this block); it returns stop (the path ends: a call that never
// returns) and, on a branch on a known status, the only successor taken
// ("" for every successor).
func (g bodyGraph) walk(at func(t string, one map[string]bool) (stop bool, only string)) {
	if len(g.order) == 0 {
		return
	}
	seen := map[string]bool{}
	work := []string{g.order[0]}
	for len(work) > 0 {
		lab := work[len(work)-1]
		work = work[:len(work)-1]
		if seen[lab] {
			continue
		}
		seen[lab] = true
		one := map[string]bool{}
		for _, t := range g.blocks[lab] {
			stop, only := at(t, one)
			if stop {
				break
			}
			if strings.HasPrefix(t, "br ") || strings.HasPrefix(t, "switch ") || strings.HasPrefix(t, "indirectbr ") {
				if only != "" {
					work = append(work, only)
				} else {
					work = append(work, successors(t)...)
				}
				break
			}
			if strings.HasPrefix(t, "ret") || t == "unreachable" {
				break
			}
		}
	}
}

// deriveNoReturn is C6 over the module: the least set of functions whose
// every path from the entry ends in a call of one of them or of a C8
// foreign entry (or in `unreachable` after such a call), and which raise
// nothing (C4: a no-raise kind, or a text definition, whose calls p6Infer
// read). seed: the callees known to never return before the module's
// own (C8, and the runtime's C6 functions from the record).
func deriveNoReturn(graphs []bodyGraph, noRaise func(string) bool, seed map[string]bool) map[string]bool {
	nr := map[string]bool{}
	for s := range seed {
		nr[s] = true
	}
	for changed := true; changed; {
		changed = false
		for _, g := range graphs {
			if nr[g.name] || !noRaise(g.name) {
				continue
			}
			returns := false
			g.walk(func(t string, _ map[string]bool) (bool, string) {
				if c := p6Callee(t); c != "" && nr[c] {
					return true, ""
				}
				if strings.HasPrefix(t, "ret") {
					returns = true
				}
				return false, ""
			})
			if !returns {
				nr[g.name] = true
				changed = true
			}
		}
	}
	return nr
}

// deriveRaise is C5 over the module: the least set of status functions
// (`i1` status form) every reachable `ret` of which returns the status 1,
// where the continuation of a tested call of a raise entry is not taken
// and a path ends at a call that never returns. seed: the raise entries
// known before the module's own (the runtime's, from the record).
func deriveRaise(graphs []bodyGraph, status func(string) bool, noRet, seed map[string]bool) map[string]bool {
	rs := map[string]bool{}
	for s := range seed {
		rs[s] = true
	}
	for changed := true; changed; {
		changed = false
		for _, g := range graphs {
			if rs[g.name] || !status(g.name) {
				continue
			}
			ok := true
			g.walk(func(t string, one map[string]bool) (bool, string) {
				if c := p6Callee(t); c != "" {
					if noRet[c] {
						return true, ""
					}
					if rs[c] {
						if eq := strings.Index(t, " = "); eq > 0 && strings.HasPrefix(t, "%") {
							one[t[:eq]] = true
						}
					}
				}
				if strings.HasPrefix(t, "br i1 ") {
					f := strings.Fields(strings.TrimPrefix(t, "br i1 "))
					if len(f) > 0 && one[strings.TrimSuffix(f[0], ",")] {
						if s := successors(t); len(s) > 0 {
							return false, s[0]
						}
					}
				}
				if strings.HasPrefix(t, "ret ") {
					v := strings.TrimSpace(strings.TrimPrefix(t, "ret i1 "))
					if k := strings.Index(v, ";"); k >= 0 {
						v = strings.TrimSpace(v[:k])
					}
					if !strings.HasPrefix(t, "ret i1 ") || (v != "1" && v != "true" && !one[v]) {
						ok = false
					}
				}
				return false, ""
			})
			if ok {
				rs[g.name] = true
				changed = true
			}
		}
	}
	return rs
}

// runtimeFacts derives, after the status pass, C5 and C6 over the module
// and checks the emitter's raise marks against them; in the runtime unit
// it fills the record (plain: runtimePlainSigs before the pass).
func (l *lowerer) runtimeFacts(plain map[string]string) {
	var graphs []bodyGraph
	for _, fn := range l.b.Mod.Funcs {
		graphs = append(graphs, graphOf(fn))
	}
	graphs = append(graphs, textGraphs(l.b.Mod.Globals)...)
	// the facts other units give: C8, and the runtime's record
	seedNR, seedRaise := map[string]bool{}, map[string]bool{}
	for s := range facts.ForeignNoReturn {
		seedNR[s] = true
	}
	defined := map[string]bool{}
	for _, fn := range l.b.Mod.Funcs {
		defined[fn.Sig.Name] = true
	}
	for s := range facts.EmittedRaise {
		if !defined[s] {
			seedRaise[s] = true
		}
	}
	if l.rtFacts != nil {
		for _, s := range l.rtFacts.Syms {
			if s.NoReturn {
				seedNR[s.Sym], seedNR[p6NRSym(s.Sym)] = true, true
			}
			if s.Raise {
				seedRaise[s.Sym] = true
			}
		}
	}
	kind := func(name string) p6Kind {
		if k, ok := l.p6Kinds[name]; ok {
			return k
		}
		if strings.HasSuffix(strings.TrimSuffix(name, `"`), SuffixNR) {
			return p6KNoRaise
		}
		return p6KForeign // (a text definition)
	}
	noRet := deriveNoReturn(graphs, func(n string) bool { return kind(n) != p6KStatus }, seedNR)
	raise := deriveRaise(graphs, func(n string) bool { return kind(n) == p6KStatus }, noRet, seedRaise)
	l.b.Mod.NoReturn = noRet
	// the emitter's raises: each callee is a raise entry
	var bad []string
	check := func(where string, lines []string) {
		for _, ln := range lines {
			t := strings.TrimSpace(ln)
			if !strings.HasSuffix(t, p6RaiseMark) {
				continue
			}
			if c := p6Callee(t); !raise[c] {
				bad = append(bad, fmt.Sprintf("%s raises through %s", where, c))
			}
		}
	}
	for _, fn := range l.b.Mod.Funcs {
		for _, b := range fn.Blocks {
			check(fn.Sig.Name, b.Lines)
		}
	}
	for _, g := range l.b.Mod.Globals {
		check("a text definition", strings.Split(g, "\n"))
	}
	for s := range facts.EmittedRaise {
		if defined[s] && !raise[s] {
			bad = append(bad, fmt.Sprintf("the seeded raise entry %s is not one (facts.EmittedRaise)", s))
		}
	}
	if len(bad) > 0 {
		sort.Strings(bad)
		panic("oir: status ABI: the lowering raises through functions that are not raise entries (C5): " + strings.Join(bad, ", "))
	}
	if !l.runtime || l.recordOut == nil {
		return
	}
	l.recordOut.Syms = map[string]facts.RuntimeSym{}
	for sym, sig := range plain {
		final := sym
		k := l.p6Kinds[sym]
		if k == p6KNoRaise {
			final = p6NRSym(sym)
		}
		l.recordOut.Syms[sym] = facts.RuntimeSym{
			Sym:      sym,
			Sig:      sig,
			NoRaise:  k == p6KNoRaise,
			Raise:    k == p6KStatus && raise[final],
			NoReturn: k == p6KNoRaise && noRet[final],
		}
	}
}
