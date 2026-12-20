package ir

import (
	"fmt"
	"strings"

	"bravac/lower/facts"
)

// Mode `check` (docs/spec/design/llvm_facts_design.md 5.3, check 3): each checkable promise
// becomes an assertion, inserted here at print time, after every pass
// (p6Infer among them), so C4 and the status ABI are unchanged. An
// assertion is a call of a helper the lowerer defines (CheckAlign,
// CheckDistinct, CheckNonNull), which ends the process through
// brava_rt_fatal when the promise is broken. Checkable:
//   - an explicit alignment on a load or store: the address's low bits;
//   - C1 `noalias` on two `mutable` parameters: the two cells differ
//     (R-00-MUTABLE-11);
//   - `!nonnull` on a field load (L1): the loaded pointer, after the load;
//   - a parameter's `nonnull` and `align` (L1 on a Box, C1 on a `mutable`
//     parameter's cell): at entry.
// The others (inbounds, nounwind, the status slot, acquire's noalias)
// rest on derivation and the validator; `unreachable` becomes `fatal` in
// F1c.

// checksAt is the assertion lines to print before line i of blk.
func (m *Module) checksAt(fn *Function, blk *BasicBlock, i int, line string) []string {
	if m.Mode != ModeCheck || m.CheckAlign == "" || isNaked(fn) {
		return nil
	}
	var out []string
	if blk == fn.Blocks[0] && i == 0 {
		var loans []string
		for _, p := range fn.Sig.Params {
			for _, pr := range p.Promises {
				if pr.Why() == facts.C1 && p.Name != "" && pr.Text() == "noalias" {
					loans = append(loans, p.Name)
				}
				// a parameter's `nonnull` and alignment (3.1: L1, C1),
				// asserted at entry
				if p.Name == "" || (pr.Why() != facts.L1 && pr.Why() != facts.C1) {
					continue
				}
				if pr.Text() == "nonnull" && m.CheckNonNull != "" {
					out = append(out, fmt.Sprintf("  call void %s(ptr %s)", m.CheckNonNull, p.Name))
				}
				if n, ok := strings.CutPrefix(pr.Text(), "align "); ok {
					out = append(out, fmt.Sprintf("  call void %s(ptr %s, i64 %s)", m.CheckAlign, p.Name, n))
				}
			}
		}
		for a := 0; a < len(loans); a++ {
			for b := a + 1; b < len(loans); b++ {
				out = append(out, fmt.Sprintf("  call void %s(ptr %s, ptr %s)", m.CheckDistinct, loans[a], loans[b]))
			}
		}
	}
	if m.CheckNonNull != "" && strings.HasPrefix(strings.TrimSpace(Plain(line)), "ret ptr ") {
		// a Box result's `nonnull` (3.2), asserted before the return
		for _, pr := range fn.Sig.RetPromises {
			if pr.Text() == "nonnull" {
				out = append(out, fmt.Sprintf("  call void %s(ptr %s)", m.CheckNonNull, strings.TrimPrefix(strings.TrimSpace(Plain(line)), "ret ptr ")))
				break
			}
		}
	}
	return append(out, m.textChecks(line)...)
}

// textChecks is the alignment assertions for one line, in a built or a
// text-defined function.
func (m *Module) textChecks(line string) []string {
	if m.Mode != ModeCheck || m.CheckAlign == "" {
		return nil
	}
	var out []string
	for _, r := range Refs(line) {
		if !strings.HasPrefix(r.Text, "align ") {
			continue
		}
		if p := accessPointer(Plain(line)); p != "" {
			out = append(out, fmt.Sprintf("  call void %s(ptr %s, i64 %s)", m.CheckAlign, p, strings.TrimPrefix(r.Text, "align ")))
		}
	}
	return out
}

// accessPointer is the address operand of a load or store when it is a
// register or a global ("" otherwise: an atomic or a constant expression
// is not checked).
func accessPointer(line string) string {
	code := strings.TrimSpace(line)
	mm := vAccess.FindStringSubmatch(code)
	if mm == nil || (mm[1] != "load" && mm[1] != "store") {
		return ""
	}
	// the operands at top-level commas: `load T, ptr P, …` and
	// `store T V, ptr P, …` both give the address second
	var fields []string
	depth, start := 0, 0
	for i, c := range code {
		switch c {
		case '(', '{', '[', '<':
			depth++
		case ')', '}', ']', '>':
			depth--
		case ',':
			if depth == 0 {
				fields = append(fields, code[start:i])
				start = i + 1
			}
		}
	}
	fields = append(fields, code[start:])
	if len(fields) < 2 {
		return ""
	}
	op, ok := strings.CutPrefix(strings.TrimSpace(fields[1]), "ptr ")
	if !ok || strings.ContainsAny(op, "()") {
		return ""
	}
	// (an atomic's ordering follows the address: `ptr %p acquire`)
	op = strings.Fields(op)[0]
	if !(strings.HasPrefix(op, "%") || strings.HasPrefix(op, "@")) {
		return ""
	}
	return op
}

func isNaked(fn *Function) bool {
	for _, a := range fn.Sig.Attrs {
		if a == "naked" {
			return true
		}
	}
	return false
}

// checksAfter is the assertion lines to print after a line: a load that
// promises `!nonnull` (L1) asserts the pointer it loaded.
func (m *Module) checksAfter(fn *Function, line string) []string {
	if m.Mode != ModeCheck || m.CheckNonNull == "" || isNaked(fn) {
		return nil
	}
	for _, r := range Refs(line) {
		if !strings.HasPrefix(r.Text, "!nonnull ") {
			continue
		}
		code := strings.TrimSpace(Plain(line))
		if dst, _, ok := strings.Cut(code, " = load "); ok {
			return []string{fmt.Sprintf("  call void %s(ptr %s)", m.CheckNonNull, dst)}
		}
	}
	return nil
}

