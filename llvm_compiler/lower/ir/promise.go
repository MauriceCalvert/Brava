package ir

import (
	"fmt"
	"strings"

	"bravac/lower/facts"
)

// Mode is the program's `-promises` mode (docs/spec/design/llvm_facts_design.md 5.4).
type Mode int

const (
	// ModeNormal: every promise of the design's section 3.
	ModeNormal Mode = iota
	// ModeNone: only the irreducible promises (facts.Promise.Irreducible).
	ModeNone
	// ModeCheck: every promise, each checkable one asserted (5.3).
	ModeCheck
)

// ParseMode reads a `-promises` value.
func ParseMode(s string) (Mode, error) {
	switch s {
	case "", "normal":
		return ModeNormal, nil
	case "none":
		return ModeNone, nil
	case "check":
		return ModeCheck, nil
	}
	return ModeNormal, fmt.Errorf("-promises: %q is not normal, none or check", s)
}

func (m Mode) String() string {
	return [...]string{"normal", "none", "check"}[m]
}

// A promise on an instruction is carried in the line's text as a
// reference: markOpen, the fact it rests on, markText, its spelling,
// markClose. None of the three bytes occurs in IR text (a string's bytes
// below 32 are written as \XX escapes), so a pass that copies or rewrites
// lines keeps the reference; a pass that reads a line for its shape reads
// Plain(line); the printer resolves each reference, for the module's
// mode, into its spelling or nothing; the validator reads the fact beside
// the spelling.
const (
	markOpen  = '\x01'
	markText  = '\x1f'
	markClose = '\x02'
)

// Mark is the reference a line carries for a promise: the builder accepts
// an instruction's promises only so.
func Mark(p facts.Promise) string {
	if p.Zero() {
		panic("ir: a zero promise")
	}
	return string(markOpen) + string(p.Why()) + string(markText) + p.Text() + string(markClose)
}

// P is Mark, for a site holding a builder.
func (b *Builder) P(p facts.Promise) string { return Mark(p) }

// Ref is one promise reference found in a line.
type Ref struct {
	Why  facts.Fact
	Text string
}

// Refs is the promise references a line carries, in order.
func Refs(line string) []Ref {
	var out []Ref
	for i := strings.IndexByte(line, markOpen); i >= 0; {
		t := strings.IndexByte(line[i:], markText)
		j := strings.IndexByte(line[i:], markClose)
		if t < 0 || j < 0 || t > j {
			panic("ir: an unclosed promise reference in " + line)
		}
		out = append(out, Ref{facts.Fact(line[i+1 : i+t]), line[i+t+1 : i+j]})
		k := strings.IndexByte(line[i+j:], markOpen)
		if k < 0 {
			break
		}
		i += j + k
	}
	return out
}

// Plain is a line with each promise reference replaced by its spelling:
// the text a pass matches a line's shape against.
func Plain(line string) string {
	if strings.IndexByte(line, markOpen) < 0 {
		return line
	}
	var out strings.Builder
	for i := 0; i < len(line); i++ {
		c := line[i]
		if c == markOpen {
			j := strings.IndexByte(line[i:], markText)
			if j < 0 {
				panic("ir: a bad promise reference in " + line)
			}
			i += j
			continue
		}
		if c != markClose {
			out.WriteByte(c)
		}
	}
	return out.String()
}

// keeps reports whether a promise is printed in the module's mode.
func (m *Module) keeps(why facts.Fact, text string) bool {
	return m.Mode != ModeNone || facts.Irreducible(why, text)
}

// resolve prints a line: each reference becomes its promise's spelling,
// or nothing (with the comma before a trailing operand, or the space
// after) when the mode drops it. Under Lint, a promise spelled in the
// line's own text, outside any reference, is a lowerer defect: it panics
// naming the line. An undef or poison operand panics always (L2).
func (m *Module) resolve(line string) string {
	if facts.Undefined(line) {
		panic("ir: an undef or poison operand (L2, docs/spec/design/llvm_facts_design.md 3.2): " + strings.TrimSpace(line))
	}
	if strings.IndexByte(line, markOpen) < 0 {
		if m.Lint {
			m.lintText(line)
		}
		return line
	}
	var raw, out strings.Builder
	for i := 0; i < len(line); i++ {
		c := line[i]
		if c != markOpen {
			raw.WriteByte(c)
			out.WriteByte(c)
			continue
		}
		t := strings.IndexByte(line[i:], markText)
		j := strings.IndexByte(line[i:], markClose)
		if t < 0 || j < 0 || t > j {
			panic("ir: an unclosed promise reference in " + line)
		}
		why, text := facts.Fact(line[i+1:i+t]), line[i+t+1:i+j]
		i += j
		switch {
		case text == "unreachable" && (why == facts.C7 || why == facts.V1) && m.Mode != ModeNormal:
			// a point the lowering proves unreachable, or a discharged
			// check's failure edge with @brava.proven taken as true, in
			// mode none or check: the process ends there (5.3), and the
			// `unreachable` that follows rests on C6 (the helper never
			// returns)
			if m.CheckUnreachable == "" {
				panic("ir: an unreachable resting on " + string(why) + " in mode " + m.Mode.String() + " without the helper that ends the process")
			}
			out.WriteString("call void " + m.CheckUnreachable + "()\n  unreachable")
			raw.WriteString("_")
		case m.keeps(why, text):
			out.WriteString(text)
			raw.WriteString("_")
		case strings.HasSuffix(out.String(), ", "):
			// a trailing operand (`, align 8`): its comma goes with it
			o := strings.TrimSuffix(out.String(), ", ")
			out.Reset()
			out.WriteString(o)
		case i+1 < len(line) && line[i+1] == ' ':
			i++ // the space that followed the dropped promise
		}
	}
	if m.Lint {
		m.lintText(raw.String())
	}
	return out.String()
}

func (m *Module) lintText(line string) {
	if w := facts.Words(line); len(w) > 0 {
		panic(fmt.Sprintf("ir: promise %v spelled outside facts (docs/spec/design/llvm_facts_design.md section 4): %s", w, strings.TrimSpace(line)))
	}
}

// promiseTexts prints the promises of a signature part kept in the mode.
func (m *Module) promiseTexts(ps []facts.Promise) []string {
	var out []string
	for _, p := range ps {
		if p.Zero() {
			panic("ir: a zero promise in a signature")
		}
		if m.keeps(p.Why(), p.Text()) {
			out = append(out, p.Text())
		}
	}
	return out
}

// lintSig refuses, under Lint, a promise among a signature's raw
// attributes.
func (m *Module) lintSig(s Signature) {
	if !m.Lint {
		return
	}
	if err := s.lint(); err != nil {
		panic(err.Error())
	}
}
