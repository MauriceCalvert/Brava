package main

// Narrowing inlay hints (docs/spec/design/language_server_m6_design.md section 3): after a
// `x?` guard that narrows a `@T` variable, a hint shows the T and a tooltip
// says how far the narrowing holds.

import (
	"fmt"
	"sort"

	"bravac/check"
	"bravac/parse"
)

type narrowHint struct {
	Position lspPos `json:"position"`
	Label    string `json:"label"`
	Tooltip  string `json:"tooltip"`
	EndLine  int    `json:"end_line"`
}

// blockEnd is the end of the innermost block of file that holds offset off.
func blockEnd(file *parse.File, off int) int {
	best, bestLen := -1, -1
	parse.Walk(file, func(n parse.Node) {
		b, ok := n.(*parse.Block)
		if !ok {
			return
		}
		sp := parse.Span(b.Span)
		if off >= sp.Start && off <= sp.End {
			if l := sp.End - sp.Start; bestLen < 0 || l < bestLen {
				best, bestLen = sp.End, l
			}
		}
	})
	return best
}

// withRegions lists the line ranges of the bodies of `with` statements, ok
// false when the document has no current clean tree (the editor then keeps
// what it shows).
func (s *server) withRegions(uri string) ([]serveFold, bool) {
	path, ok := uriToPath(uri)
	if !ok {
		return nil, false
	}
	cu := s.units[pathKey(path)]
	if cu == nil || cu.cr == nil || cu.pkg == nil || cu.parseErrs {
		return nil, false
	}
	file := unitFile(cu, path)
	text := s.fileText(path)
	if file == nil || cu.texts[pathKey(path)] != text {
		return nil, false
	}
	li := newLineIndex(text)
	out := []serveFold{}
	parse.Walk(file, func(n parse.Node) {
		w, ok := n.(*parse.WithStmt)
		if !ok || w.Body == nil {
			return
		}
		sp := parse.Span(w.Body.Span)
		a, b := li.offsetToPos(sp.Start).Line, li.offsetToPos(sp.End).Line
		if len(w.Body.Stmts) > 0 {
			a = li.offsetToPos(parse.Span(parse.NodeSpan(w.Body.Stmts[0])).Start).Line
			b = li.offsetToPos(parse.Span(parse.NodeSpan(w.Body.Stmts[len(w.Body.Stmts)-1])).End).Line
		}
		if b >= a {
			out = append(out, serveFold{StartLine: a, EndLine: b})
		}
	})
	sort.Slice(out, func(i, j int) bool { return out[i].StartLine < out[j].StartLine })
	return out, true
}

func (s *server) narrowingHints(uri string) []narrowHint {
	out := []narrowHint{}
	path, ok := uriToPath(uri)
	if !ok {
		return out
	}
	cu := s.units[pathKey(path)]
	if cu == nil || cu.cr == nil || cu.pkg == nil || cu.parseErrs {
		return out
	}
	file := unitFile(cu, path)
	text := s.fileText(path)
	if file == nil || cu.texts[pathKey(path)] != text {
		return out
	}
	li := newLineIndex(text)
	parse.Walk(file, func(n parse.Node) {
		ex, ok := n.(*parse.ExistenceExpr)
		if !ok {
			return
		}
		reg, ok := cu.cr.NarrowedRegions[ex.X]
		if !ok || reg.Sym == nil {
			return
		}
		end := reg.End
		if reg.ToBlockEnd {
			if e := blockEnd(file, reg.Start); e >= 0 {
				end = e
			}
		}
		sp := parse.Span(ex.Span)
		endLine := li.offsetToPos(end).Line
		ty := check.DisplayName(cu.cr, reg.Type)
		out = append(out, narrowHint{
			Position: li.offsetToPos(sp.End),
			Label:    ": " + ty,
			Tooltip:  fmt.Sprintf("`%s` is narrowed from `@%s` to `%s` until line %d", reg.Sym.Name, ty, ty, endLine+1),
			EndLine:  endLine,
		})
	})
	sort.Slice(out, func(i, j int) bool {
		a, b := out[i].Position, out[j].Position
		return a.Line < b.Line || a.Line == b.Line && a.Character < b.Character
	})
	return out
}
