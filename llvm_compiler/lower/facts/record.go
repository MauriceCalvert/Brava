package facts

import (
	"bufio"
	"crypto/sha256"
	"encoding/hex"
	"fmt"
	"sort"
	"strings"
)

// The runtime facts record (docs/spec/design/llvm_facts_design.md 2.4): what a unit that
// calls the runtime knows about each runtime function, written by the
// runtime's own build from its module (C4 and C5 from p6Infer and the
// status pass, C6 from the finished bodies) beside the runtime's object
// (`runtime.facts` beside `runtime.obj`, `runtime_debug.facts` beside
// `runtime_debug.obj`). A consumer reads the record of the runtime it
// links, and nothing else: the compiler keeps no table of runtime facts.

// RuntimeSym is one runtime function's facts.
type RuntimeSym struct {
	// Sym is the function's Brava symbol (`@brava_rt_panic`), the name a
	// consumer's lowering calls it by before the status pass.
	Sym string
	// Sig is its plain signature (`void @brava_rt_panic(ptr, i64)`): the
	// types the lowerer calls it with, before the status ABI.
	Sig string
	// NoRaise is C4: the function raises no panic, so it has the plain
	// signature (`@f.nr`); otherwise it has the status ABI.
	NoRaise bool
	// Raise is C5: every path of the function ends in a raise (or a C6
	// call): a call of it returns the status 1.
	Raise bool
	// NoReturn is C6: the function never returns (it is C4, and every path
	// ends in a C6 call or a C8 foreign call).
	NoReturn bool
}

// RuntimeRecord is one runtime build's record.
type RuntimeRecord struct {
	Mode string
	// Set: the instruction set the runtime was built for (B2); a program
	// links only the runtime of its own.
	Set  InstructionSet
	Syms map[string]RuntimeSym
}

// ForeignNoReturn is C8: the foreign entries that never return, a closed
// list the runtime's gateway declarations bind (trusted). `ExitProcess` is
// Kernel32's on Windows and, on Linux, the runtime's definition over the
// exit_group system call (lower.go emitLinuxStart).
var ForeignNoReturn = map[string]bool{"@ExitProcess": true}

// EmittedRaise is the raise entry the lowering itself calls for every
// failure a unit's code detects (the run-time checks, R-15): the runtime's
// `panic`. A runtime unit below the one that defines it lowers before that
// unit's facts exist (docs/implement/runtime_units_plan.md), so the fact
// is seeded; the unit that defines it derives it and must agree
// (runtimeFacts).
var EmittedRaise = map[string]bool{"@brava_rt_panic": true}

// Lookup is sym's facts; ok is false for a symbol the record does not
// name (unknown: it may raise, it may return).
func (r *RuntimeRecord) Lookup(sym string) (RuntimeSym, bool) {
	if r == nil {
		return RuntimeSym{}, false
	}
	s, ok := r.Syms[sym]
	return s, ok
}

const recordHeader = "# the runtime facts record (docs/spec/design/llvm_facts_design.md 2.4): per function, its\n" +
	"# Brava symbol, c4 (raises nothing), c5 (a raise entry), c6 (never\n" +
	"# returns), and its plain signature after `:`\n"

// Format is the record's text, symbols in order.
func (r *RuntimeRecord) Format() string {
	var b strings.Builder
	b.WriteString(recordHeader)
	b.WriteString("mode " + r.Mode + "\n")
	b.WriteString("instruction_set " + string(r.Set) + "\n")
	b.WriteString(r.body())
	return b.String()
}

// body is the per-symbol lines (what a consumer's object depends on).
func (r *RuntimeRecord) body() string {
	var names []string
	for n := range r.Syms {
		names = append(names, n)
	}
	sort.Strings(names)
	var b strings.Builder
	for _, n := range names {
		s := r.Syms[n]
		b.WriteString("fn " + s.Sym)
		for _, f := range []struct {
			on   bool
			word string
		}{{s.NoRaise, "c4"}, {s.Raise, "c5"}, {s.NoReturn, "c6"}} {
			if f.on {
				b.WriteString(" " + f.word)
			}
		}
		b.WriteString(" : " + s.Sig + "\n")
	}
	return b.String()
}

// Digest is the hash of the record's mode and symbols: part of every
// consumer object's source hash (a runtime whose facts changed rebuilds
// its consumers).
func (r *RuntimeRecord) Digest() string {
	if r == nil {
		return ""
	}
	sum := sha256.Sum256([]byte("mode " + r.Mode + "\ninstruction_set " + string(r.Set) + "\n" + r.body()))
	return hex.EncodeToString(sum[:])
}

// ParseRuntimeRecord reads a record's text.
func ParseRuntimeRecord(text string) (*RuntimeRecord, error) {
	r := &RuntimeRecord{Syms: map[string]RuntimeSym{}}
	sc := bufio.NewScanner(strings.NewReader(strings.ReplaceAll(text, "\r\n", "\n")))
	sc.Buffer(make([]byte, 64*1024), 1<<20)
	n := 0
	for sc.Scan() {
		n++
		ln := strings.TrimSpace(sc.Text())
		switch {
		case ln == "" || strings.HasPrefix(ln, "#"):
		case strings.HasPrefix(ln, "mode "):
			r.Mode = strings.TrimSpace(ln[len("mode "):])
		case strings.HasPrefix(ln, "instruction_set "):
			set, err := ParseInstructionSet(strings.TrimSpace(ln[len("instruction_set "):]))
			if err != nil {
				return nil, fmt.Errorf("runtime facts: %v", err)
			}
			r.Set = set
		case strings.HasPrefix(ln, "fn "):
			head, sig, ok := strings.Cut(ln[len("fn "):], " : ")
			if !ok {
				return nil, fmt.Errorf("runtime facts line %d: no signature: %s", n, ln)
			}
			words := strings.Fields(head)
			if len(words) == 0 || !strings.HasPrefix(words[0], "@") {
				return nil, fmt.Errorf("runtime facts line %d: no symbol: %s", n, ln)
			}
			s := RuntimeSym{Sym: words[0], Sig: strings.TrimSpace(sig)}
			for _, w := range words[1:] {
				switch w {
				case "c4":
					s.NoRaise = true
				case "c5":
					s.Raise = true
				case "c6":
					s.NoReturn = true
				default:
					return nil, fmt.Errorf("runtime facts line %d: unknown fact %q", n, w)
				}
			}
			if s.NoReturn && !s.NoRaise {
				return nil, fmt.Errorf("runtime facts line %d: c6 without c4: %s", n, ln)
			}
			if s.Raise && s.NoRaise {
				return nil, fmt.Errorf("runtime facts line %d: c5 with c4: %s", n, ln)
			}
			if _, dup := r.Syms[s.Sym]; dup {
				return nil, fmt.Errorf("runtime facts line %d: %s twice", n, s.Sym)
			}
			r.Syms[s.Sym] = s
		default:
			return nil, fmt.Errorf("runtime facts line %d: %s", n, ln)
		}
	}
	if err := sc.Err(); err != nil {
		return nil, err
	}
	if r.Set == "" {
		return nil, fmt.Errorf("runtime facts: no instruction set (a record from before F5: rebuild the runtime)")
	}
	if r.Mode == "" {
		return nil, fmt.Errorf("runtime facts: no mode")
	}
	return r, nil
}
