package parse

import (
	"strings"
	"testing"
)

// clauseKeys spells each generated clause as the argument key of its invariant call.
func clauseKeys(cs []Expr) []string {
	var out []string
	for _, c := range cs {
		if call, ok := c.(*CallExpr); ok && len(call.Args) == 1 {
			name := ""
			switch f := call.Func.(type) {
			case *IdentExpr:
				name = f.Name.Name
			case *MemberExpr:
				name = f.Member.Name
			}
			out = append(out, name+"("+argKey(call.Args[0].Value)+")")
		}
	}
	return out
}

const invariantSrc = `
type Level is 0..100
type Gate is group
    low: Level
    high: Level
    invariant low < high
end Gate

function plain(g: Gate) return Gate require none ensure none is
    return g
end plain

function twin(g: Gate, h: Gate) return Gate, Level require none ensure none is
    return g, g.low
end twin

function gaps(g: Gate) yield Level require none ensure none is
    yield g.high
end gaps

function slot(g: Gate) return Gate panics none require none ensure none is separate

function edit(mutable g: Gate) require none ensure none is
    g = Gate(from g, high = g.high)
end edit

function main() require none ensure none is
end main
`

// TestInvariantClauseShapes: R-04-INV-3 / R-04-INV-5 (finding #1343 item 4): which clauses each kind of
// function takes.
func TestInvariantClauseShapes(t *testing.T) {
	f := mustParse(t, invariantSrc)
	fns := map[string]*FunctionDecl{}
	for _, d := range f.Decls {
		if fn, ok := d.(*FunctionDecl); ok {
			fns[fn.Name.Name] = fn
		}
	}
	cases := []struct {
		fn   string
		req  string
		ens  string
		note string
	}{
		{"plain", "group_invariant_of_gate(g)", "group_invariant_of_gate(plain'result)", "single result"},
		{"twin", "group_invariant_of_gate(g) group_invariant_of_gate(h)", "group_invariant_of_gate(twin'result(1))", "several results"},
		{"gaps", "group_invariant_of_gate(g)", "", "a generator has no ensure"},
		{"slot", "group_invariant_of_gate(g)", "", "a bodyless function proves nothing of its result"},
		{"edit", "group_invariant_of_gate(g)", "group_invariant_of_gate(g)", "a mutable parameter"},
	}
	for _, c := range cases {
		fn := fns[c.fn]
		if fn == nil {
			t.Fatalf("%s: not parsed", c.fn)
		}
		if got := strings.Join(clauseKeys(fn.Requires), " "); got != c.req {
			t.Errorf("%s (%s): require = %q, want %q", c.fn, c.note, got, c.req)
		}
		if got := strings.Join(clauseKeys(fn.Ensures), " "); got != c.ens {
			t.Errorf("%s (%s): ensure = %q, want %q", c.fn, c.note, got, c.ens)
		}
	}
}

// TestInvariantClausesIdempotent: a function that already carries a clause is not given it twice.
func TestInvariantClausesIdempotent(t *testing.T) {
	f := mustParse(t, invariantSrc)
	var fn *FunctionDecl
	groups := map[string]*GroupDecl{}
	for _, d := range f.Decls {
		switch x := d.(type) {
		case *GroupDecl:
			groups[x.Name.Name] = x
		case *FunctionDecl:
			if x.Name.Name == "plain" {
				fn = x
			}
		}
	}
	before := len(fn.Requires) + len(fn.Ensures)
	AddInvariantClauses(fn, ownGroups(groups))
	if after := len(fn.Requires) + len(fn.Ensures); after != before {
		t.Errorf("clauses after a second pass: %d, want %d", after, before)
	}
}
