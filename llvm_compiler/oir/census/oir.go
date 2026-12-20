// Package census is the ownership-only census (formerly package oir), the vertical-slice SPIKE of the ownership IR (docs/spec/design/rc_decisions.md
// D-RC-5, docs/implement/rc_migration_plan.md section 5.2, full-ANF granularity). It builds a
// typed A-normal-form IR for a subset of Brava functions, inserts dup / drop
// by the all-borrowed convention (D-RC-7: parameters borrowed, results owned,
// bindings own), and re-checks linearity with an independent validator. It
// generates no code and changes nothing in the compiler's output; its job is
// to measure how much of the language the ownership side of a full ANF covers
// and what the builder costs per construct (archive/root_2026-12/rc_spike_report.md).
//
// Ownership model of the slice:
//   - a heap value is Owned (fresh: call result, f-string, concatenation,
//     constructor, dup) or Borrowed (a read of a local / parameter / field /
//     element, a string literal);
//   - a binding or a store consumes: an Owned value moves in, a Borrowed one
//     is dup'd first;
//   - an Owned temporary not consumed is dropped at the end of its statement;
//   - an owned local is dropped at the end of its scope, and on every early
//     exit (return, exit, next) unless it was moved out by `return`.
package census

import (
	"bravac/check"
	"bravac/parse"
	"fmt"
	"os"
)

// Mode of a value.
type Mode uint8

const (
	Scalar Mode = iota
	Borrowed
	Owned
)

// Val is an SSA-like value of the IR.
type Val struct {
	ID   int
	Mode Mode
	Loc  *Local // the local a Borrowed value reads, if any
}

// Local is a named binding or parameter.
type Local struct {
	ID    int
	Name  string
	Heap  bool
	Owned bool // false for parameters (borrowed by convention)
	Moved bool // builder state: moved out by return
	Depth int
}

// Node kinds of the structured IR.
type Node interface{ isNode() }

type (
	// Op is one ANF instruction: Dst = Kind(Args). Consumes lists the
	// arguments whose ownership the instruction takes.
	Op struct {
		Kind     string
		Dst      *Val
		Args     []*Val
		Consumes []*Val
		Panics   bool // has a panic edge
	}
	Dup  struct{ Src, Dst *Val }
	Drop struct {
		V   *Val
		Loc *Local
	}
	// Bind makes Local own V (V is Owned or scalar).
	Bind struct {
		Loc *Local
		V   *Val
	}
	If struct {
		Cond       *Val
		Then, Else *Block
	}
	Loop struct {
		Cond *Block // for while: evaluated each iteration
		Test *Val
		Body *Block
		Kind string // loop | while | for
		Src  *Val   // for: the iterated value (borrowed for the loop)
	}
	Return struct {
		Vals  []*Val
		Moved []*Local // locals moved out
		Drops []*Local // locals dropped before the return
	}
	Exit struct {
		Next  bool
		Drops []*Local // locals of the enclosing loop scopes
		Cond  *Val
	}
)

func (*Op) isNode()     {}
func (*Dup) isNode()    {}
func (*Drop) isNode()   {}
func (*Bind) isNode()   {}
func (*If) isNode()     {}
func (*Loop) isNode()   {}
func (*Return) isNode() {}
func (*Exit) isNode()   {}

// Block is a statement list with the locals it declares.
type Block struct {
	Nodes  []Node
	Locals []*Local
}

// Func is the IR of one function.
type Func struct {
	Name   string
	Params []*Local
	Body   *Block
}

// Metrics is the per-function spike record.
type Metrics struct {
	Name       string
	Accepted   bool
	Refused    string
	Ops        int
	Dups       int
	Drops      int
	Binds      int
	Heap       int // heap-typed values
	PanicEdges int
	Violations []string
}

// Analyze builds, inserts and validates each function of pkg.
func Analyze(pkg *parse.Package, cr *check.CheckResult) []*Metrics {
	var out []*Metrics
	for _, f := range pkg.Files {
		var fds []*parse.FunctionDecl
		parse.Walk(f, func(n parse.Node) {
			if fd, ok := n.(*parse.FunctionDecl); ok {
				fds = append(fds, fd)
			}
		})
		for _, fd := range fds {
			if fd.Body == nil && len(fd.Locals) == 0 {
				continue
			}
			m := &Metrics{Name: fd.Name.Name}
			b := &builder{cr: cr, m: m}
			fn, reason := b.function(fd)
			if reason != "" {
				m.Refused = reason
				out = append(out, m)
				continue
			}
			m.Accepted = true
			count(fn.Body, m)
			m.Violations = Validate(fn)
			if os.Getenv("OIR_DUMP") == fd.Name.Name {
				fmt.Fprint(os.Stderr, Dump(fn))
			}
			out = append(out, m)
		}
	}
	return out
}

func count(b *Block, m *Metrics) {
	if b == nil {
		return
	}
	for _, n := range b.Nodes {
		switch x := n.(type) {
		case *Op:
			m.Ops++
			if x.Panics {
				m.PanicEdges++
			}
		case *Dup:
			m.Dups++
		case *Drop:
			m.Drops++
		case *Bind:
			m.Binds++
		case *If:
			count(x.Then, m)
			count(x.Else, m)
		case *Loop:
			count(x.Cond, m)
			count(x.Body, m)
		case *Return:
			m.Drops += len(x.Drops)
		case *Exit:
			m.Drops += len(x.Drops)
		}
	}
}
