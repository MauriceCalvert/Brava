package lower

import (
	"regexp"
	"strings"

	"bravac/lower/ir"
)

// One landing per scope (#1165, the panic edges' own cost; docs/spec/design/decisions.md
// "orchestrator -- after R7w-a"). The OIR gives each instruction that may
// raise a panic edge of its own: a landing block that drops what the frame
// holds at that point, then goes to the innermost handler or the panic
// exit. Inside one scope every raising instruction holds the same values,
// so their landings are the same code (the same slots loaded and dropped,
// the same successor), and p6Text adds one more stub per call (the word's
// clear, then the landing). p6ShareLandings keeps one block of each such
// group and points every edge at it: the drops are exactly the drops they
// were (D-RC-12: nothing released is skipped, nothing released twice; every
// path runs the same lines it ran before), only the copies go. Fewer
// landing blocks are fewer edges out of the hot loop for the register
// allocator to keep values live across, and less cold code beside it.
//
// Two blocks are merged when their lines are equal once the registers each
// defines are renamed in order of definition, none of those registers is
// read outside its block, neither is the function's entry, and no phi
// names either block or opens it (a phi's incoming list would have to be
// merged too). Repeated until nothing merges (a stub group becomes equal
// once the landings it went to are one).

var p6RegTokRe = regexp.MustCompile(`%[-\w.]+`)

// p6ShareLandings merges the equal blocks of fn (see above).
func p6ShareLandings(fn *ir.Function, preserveLocations bool) {
	if len(fn.Blocks) < 3 {
		return
	}
	for {
		// labels named by a phi, and the registers read in each block
		inPhi := map[string]bool{}
		readIn := map[string]map[string]bool{} // register -> blocks reading it
		for _, b := range fn.Blocks {
			for _, ln := range b.Lines {
				t := strings.TrimSpace(ln)
				body := t
				if k := strings.Index(t, " = "); k > 0 && strings.HasPrefix(t, "%") {
					body = t[k+3:]
				}
				if strings.HasPrefix(body, "phi ") {
					for _, m := range p6RegTokRe.FindAllString(body, -1) {
						inPhi[m[1:]] = true
					}
				}
				for _, m := range p6RegTokRe.FindAllString(body, -1) {
					if readIn[m] == nil {
						readIn[m] = map[string]bool{}
					}
					readIn[m][b.Label] = true
				}
			}
		}
		canon := map[string]string{} // block key -> first label
		repl := map[string]string{}
		for bi, b := range fn.Blocks {
			if bi == 0 || inPhi[b.Label] || len(b.Lines) == 0 {
				continue
			}
			key, ok := p6BlockKey(b, readIn, preserveLocations)
			if !ok {
				continue
			}
			if first, seen := canon[key]; seen {
				repl[b.Label] = first
			} else {
				canon[key] = b.Label
			}
		}
		if len(repl) == 0 {
			return
		}
		var out []*ir.BasicBlock
		for _, b := range fn.Blocks {
			if _, gone := repl[b.Label]; gone {
				continue
			}
			for i, ln := range b.Lines {
				if !strings.Contains(ln, "label %") {
					continue
				}
				t := strings.TrimSpace(ln)
				if !(strings.HasPrefix(t, "br ") || strings.HasPrefix(t, "switch ") || strings.HasPrefix(t, "[") || strings.HasPrefix(t, "i64 ") || strings.HasPrefix(t, "i32 ") || strings.HasPrefix(t, "i8 ") || strings.HasPrefix(t, "i1 ")) {
					continue
				}
				b.Lines[i] = p6RegTokRe.ReplaceAllStringFunc(ln, func(m string) string {
					if to, ok := repl[m[1:]]; ok && strings.Contains(ln, "label "+m) {
						return "%" + to
					}
					return m
				})
			}
			out = append(out, b)
		}
		fn.Blocks = out
	}
}

// p6BlockKey is b's text with the registers it defines renamed in order
// (false when one of them is read in another block, or the block opens
// with a phi).
func p6BlockKey(b *ir.BasicBlock, readIn map[string]map[string]bool, preserveLocations bool) (string, bool) {
	local := map[string]string{}
	var sb strings.Builder
	for i, ln := range b.Lines {
		t := strings.TrimSpace(ln)
		if strings.HasPrefix(t, ";") {
			continue
		}
		if k := strings.Index(t, " = "); k > 0 && strings.HasPrefix(t, "%") {
			r := t[:k]
			if strings.HasPrefix(t[k+3:], "phi ") {
				return "", false
			}
			for lab := range readIn[r] {
				if lab != b.Label {
					return "", false
				}
			}
			local[r] = "%.t" + string(rune('a'+len(local)%26)) + strings.Repeat("'", len(local)/26)
		}
		sb.WriteString(p6RegTokRe.ReplaceAllStringFunc(t, func(m string) string {
			if c, ok := local[m]; ok {
				return c
			}
			return m
		}))
		if preserveLocations {
			// Two checks at different source locations must stop on
			// their own raising lines in a check-preserving debug build.
			sb.WriteByte('\t')
			sb.WriteString(b.Location(i))
		}
		sb.WriteByte('\n')
	}
	return sb.String(), true
}
