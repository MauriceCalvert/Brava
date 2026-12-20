package ir

import (
	"fmt"
	"sort"
	"strings"

	"bravac/lower/facts"
)

// Signature is a function's signature as structured values
// (docs/spec/design/llvm_facts_design.md 5.1): what a `define` or `declare` line carries
// between the keyword and the body or the end of the line. Promises are
// attached to its parts (a parameter's attributes, the function's
// attributes), never spliced into its text.
type Signature struct {
	// Linkage: the words before the result's attributes (`internal`,
	// `private`, `dso_local`, a calling convention), in their order.
	Linkage []string
	// RetAttrs: the result's attributes that are not promises (`zeroext`).
	RetAttrs []string
	// RetPromises: the result's promises (`noalias` on acquire's).
	RetPromises []facts.Promise
	// Ret: the result type (`void`, `i64`, `{ i1, i64 }`).
	Ret string
	// Name: the symbol, with its `@` (`@f`, `@"tag::f"`).
	Name string
	// Params: the parameters in order; a variadic tail is a Param whose
	// Type is `...`.
	Params []Param
	// Attrs: the function's attributes after the parameter list that are
	// not promises (`noinline`, `naked`). The printer groups them (#N), with
	// Promises and the attributes every definition of the module carries.
	Attrs []string
	// Promises: the function's promises (`nounwind`, `noreturn`).
	Promises []facts.Promise
}

// Param is one parameter: its type, its attributes and its register (""
// in a declaration that names none).
type Param struct {
	Type     string
	Promises []facts.Promise // its promises (`noalias`, `captures(none)`)
	Attrs    []string        // its other attributes (`nest`, `zeroext`)
	Name     string
}

// linkageWords are the words that may come before a result type and are
// not attributes of the result.
var linkageWords = map[string]bool{
	"internal": true, "private": true, "external": true, "dso_local": true, "dso_preemptable": true,
	"linkonce": true, "linkonce_odr": true, "weak": true, "weak_odr": true, "available_externally": true,
	"extern_weak": true, "dllexport": true, "dllimport": true, "hidden": true, "protected": true, "default": true,
	"unnamed_addr": true, "local_unnamed_addr": true,
	"ccc": true, "fastcc": true, "coldcc": true, "win64cc": true, "x86_64_sysvcc": true, "preserve_allcc": true,
}

// ParseSignature reads a signature written as text (`internal i64 @f(i64
// %x) noinline`). It refuses text it would not print back unchanged, so a
// structured signature always prints as the text it came from.
func ParseSignature(text string) (Signature, error) {
	var s Signature
	at := nameStart(text)
	if at < 0 {
		return s, fmt.Errorf("ir: no symbol in signature %q", text)
	}
	open := nameEnd(text, at)
	if open >= len(text) || text[open] != '(' {
		return s, fmt.Errorf("ir: no parameter list in signature %q", text)
	}
	close := matching(text, open)
	if close < 0 {
		return s, fmt.Errorf("ir: unbalanced parameter list in signature %q", text)
	}
	s.Name = text[at:open]
	head := groups(strings.TrimSpace(text[:at]))
	if len(head) == 0 {
		return s, fmt.Errorf("ir: no result type in signature %q", text)
	}
	s.Ret = head[len(head)-1]
	words := head[:len(head)-1]
	for len(words) > 0 && linkageWords[words[0]] {
		s.Linkage = append(s.Linkage, words[0])
		words = words[1:]
	}
	s.RetAttrs = append([]string(nil), words...)
	if inner := strings.TrimSpace(text[open+1 : close]); inner != "" {
		for _, p := range splitTop(inner) {
			g := groups(strings.TrimSpace(p))
			if len(g) == 0 {
				return s, fmt.Errorf("ir: empty parameter in signature %q", text)
			}
			prm := Param{Type: g[0]}
			rest := g[1:]
			if n := len(rest); n > 0 && strings.HasPrefix(rest[n-1], "%") {
				prm.Name = rest[n-1]
				rest = rest[:n-1]
			}
			prm.Attrs = append([]string(nil), rest...)
			s.Params = append(s.Params, prm)
		}
	}
	s.Attrs = groups(strings.TrimSpace(text[close+1:]))
	if s.String() != text {
		return s, fmt.Errorf("ir: signature %q prints as %q", text, s.String())
	}
	return s, nil
}

// MustSignature is ParseSignature for a signature the lowerer wrote
// itself: text it cannot read is a lowerer defect.
func MustSignature(text string) Signature {
	s, err := ParseSignature(text)
	if err != nil {
		panic(err.Error())
	}
	return s
}

// String prints the signature as a `define` or `declare` line carries it,
// its function attributes included.
func (s Signature) String() string {
	return s.text(true, all)
}

// Head prints the signature without its function attributes: what a
// line whose attributes are a group (#N) carries.
func (s Signature) Head() string {
	return s.text(false, all)
}

func all(ps []facts.Promise) []string {
	var out []string
	for _, p := range ps {
		out = append(out, p.Text())
	}
	return out
}

func (s Signature) text(attrs bool, kept func([]facts.Promise) []string) string {
	var b strings.Builder
	for _, w := range s.Linkage {
		b.WriteString(w)
		b.WriteByte(' ')
	}
	for _, w := range append(append([]string(nil), s.RetAttrs...), kept(s.RetPromises)...) {
		b.WriteString(w)
		b.WriteByte(' ')
	}
	b.WriteString(s.Ret)
	b.WriteByte(' ')
	b.WriteString(s.Name)
	b.WriteByte('(')
	for i, p := range s.Params {
		if i > 0 {
			b.WriteString(", ")
		}
		b.WriteString(p.text(kept))
	}
	b.WriteByte(')')
	if attrs {
		for _, a := range append(append([]string(nil), s.Attrs...), kept(s.Promises)...) {
			b.WriteByte(' ')
			b.WriteString(a)
		}
	}
	return b.String()
}

// String prints the parameter: type, promises, other attributes, register.
func (p Param) String() string {
	return p.text(all)
}

func (p Param) text(kept func([]facts.Promise) []string) string {
	parts := append([]string{p.Type}, kept(p.Promises)...)
	parts = append(parts, p.Attrs...)
	if p.Name != "" {
		parts = append(parts, p.Name)
	}
	return strings.Join(parts, " ")
}

// FnAttrs is every function attribute the signature carries, its
// promises (kept in the mode) included: what the printer groups.
func (s Signature) fnAttrs(kept func([]facts.Promise) []string) []string {
	return append(append([]string(nil), s.Attrs...), kept(s.Promises)...)
}

// lint refuses a promise among the signature's raw attributes: a
// promise is attached as a facts value only (docs/spec/design/llvm_facts_design.md 4).
func (s Signature) lint() error {
	raw := append(append([]string(nil), s.RetAttrs...), s.Attrs...)
	for _, p := range s.Params {
		raw = append(raw, p.Attrs...)
	}
	if w := facts.Words(strings.Join(raw, " ")); len(w) > 0 {
		return fmt.Errorf("ir: promise %v spelled outside facts in the signature %s", w, s.String())
	}
	return nil
}

// Internal reports whether the symbol is local to its module.
func (s Signature) Internal() bool {
	for _, w := range s.Linkage {
		if w == "internal" || w == "private" {
			return true
		}
	}
	return false
}

// SetInternal makes the symbol local to its module (a leading `internal`)
// or not.
func (s *Signature) SetInternal(on bool) {
	var keep []string
	for _, w := range s.Linkage {
		if w != "internal" {
			keep = append(keep, w)
		}
	}
	if on && !s.Internal() {
		keep = append([]string{"internal"}, keep...)
	}
	s.Linkage = keep
}

// HasAttr reports whether the function carries the attribute a.
func (s Signature) HasAttr(a string) bool {
	for _, x := range s.Attrs {
		if x == a {
			return true
		}
	}
	return false
}

// AddAttr adds the function attribute a once.
func (s *Signature) AddAttr(a string) {
	if !s.HasAttr(a) {
		s.Attrs = append(s.Attrs, a)
	}
}

// RemoveAttr removes the function attribute a.
func (s *Signature) RemoveAttr(a string) {
	var keep []string
	for _, x := range s.Attrs {
		if x != a {
			keep = append(keep, x)
		}
	}
	s.Attrs = keep
}

// Clone copies the signature, its slices included.
func (s Signature) Clone() Signature {
	c := s
	c.Linkage = append([]string(nil), s.Linkage...)
	c.RetAttrs = append([]string(nil), s.RetAttrs...)
	c.RetPromises = append([]facts.Promise(nil), s.RetPromises...)
	c.Attrs = append([]string(nil), s.Attrs...)
	c.Promises = append([]facts.Promise(nil), s.Promises...)
	c.Params = make([]Param, len(s.Params))
	for i, p := range s.Params {
		c.Params[i] = Param{Type: p.Type, Promises: append([]facts.Promise(nil), p.Promises...),
			Attrs: append([]string(nil), p.Attrs...), Name: p.Name}
	}
	return c
}

// nameStart is the index of the symbol's `@` (outside quoted text and
// brackets), or -1.
func nameStart(text string) int {
	depth := 0
	for i := 0; i < len(text); i++ {
		switch text[i] {
		case '"':
			j := strings.IndexByte(text[i+1:], '"')
			if j < 0 {
				return -1
			}
			i += j + 1
		case '{', '[', '<', '(':
			depth++
		case '}', ']', '>', ')':
			depth--
		case '@':
			if depth == 0 {
				return i
			}
		}
	}
	return -1
}

// nameEnd is the index just past the symbol that starts at `@` (a quoted
// name included).
func nameEnd(text string, at int) int {
	i := at + 1
	if i < len(text) && text[i] == '"' {
		j := strings.IndexByte(text[i+1:], '"')
		if j < 0 {
			return len(text)
		}
		return i + j + 2
	}
	for i < len(text) && text[i] != '(' && text[i] != ' ' {
		i++
	}
	return i
}

// matching is the index of the bracket closing the one at open, or -1.
func matching(text string, open int) int {
	depth := 0
	for i := open; i < len(text); i++ {
		switch text[i] {
		case '"':
			j := strings.IndexByte(text[i+1:], '"')
			if j < 0 {
				return -1
			}
			i += j + 1
		case '(', '{', '[', '<':
			depth++
		case ')', '}', ']', '>':
			depth--
			if depth == 0 {
				return i
			}
		}
	}
	return -1
}

// groups splits text at its top-level spaces: `{ i1, i64 }`, `captures(none)`
// and a quoted word each stay one group; `align 8` is two.
func groups(text string) []string {
	var out []string
	start, depth := -1, 0
	for i := 0; i < len(text); i++ {
		c := text[i]
		if c == '"' {
			if start < 0 {
				start = i
			}
			j := strings.IndexByte(text[i+1:], '"')
			if j < 0 {
				i = len(text) - 1
			} else {
				i += j + 1
			}
			continue
		}
		switch c {
		case '{', '[', '<', '(':
			depth++
		case '}', ']', '>', ')':
			depth--
		}
		if c == ' ' && depth == 0 {
			if start >= 0 {
				out = append(out, text[start:i])
				start = -1
			}
			continue
		}
		if start < 0 {
			start = i
		}
	}
	if start >= 0 {
		out = append(out, text[start:])
	}
	return out
}

// splitTop splits a parameter list at its top-level commas.
func splitTop(text string) []string {
	var out []string
	depth, start := 0, 0
	for i := 0; i < len(text); i++ {
		switch text[i] {
		case '"':
			if j := strings.IndexByte(text[i+1:], '"'); j >= 0 {
				i += j + 1
			}
		case '(', '{', '[', '<':
			depth++
		case ')', '}', ']', '>':
			depth--
		case ',':
			if depth == 0 {
				out = append(out, text[start:i])
				start = i + 1
			}
		}
	}
	return append(out, text[start:])
}

// attrGroups interns a module's function attribute sets as `#N` groups,
// numbered by first use; the printed attributes of a group are sorted, so
// equal sets print as one group whatever their order.
type attrGroups struct {
	ids  map[string]int
	sets []string
}

func (g *attrGroups) ref(attrs []string) string {
	if len(attrs) == 0 {
		return ""
	}
	sorted := append([]string(nil), attrs...)
	sort.Strings(sorted)
	key := strings.Join(sorted, " ")
	if g.ids == nil {
		g.ids = map[string]int{}
	}
	id, ok := g.ids[key]
	if !ok {
		id = len(g.sets)
		g.ids[key] = id
		g.sets = append(g.sets, key)
	}
	return fmt.Sprintf("#%d", id)
}

func (g *attrGroups) lines() []string {
	var out []string
	for i, s := range g.sets {
		out = append(out, fmt.Sprintf("attributes #%d = { %s }", i, s))
	}
	return out
}
