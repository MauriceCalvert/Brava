package main

// Formatting of the language-server loop (docs/spec/design/language_server_m7_design.md):
// re-indent every line from the block structure of the syntax tree and never
// touch anything else on it (no wrapping, spacing, trailing whitespace or
// comment text).

import (
	"strings"

	"bravac/parse"
)

const indentWidth = 4

type fmtContainer struct {
	start, end int
	block      bool // a statement block: its first statement may start at start
}

// formatter holds what one pass over a document needs.
type formatter struct {
	text       string
	li         *lineIndex
	containers []fmtContainer
	nodes      []parse.Node // structural nodes: declarations and statements
	nodeStart  map[int][]parse.Node
	inString   []fmtContainer // multi-line string literals
}

func newFormatter(file *parse.File, text string) *formatter {
	f := &formatter{text: text, li: newLineIndex(text), nodeStart: map[int][]parse.Node{}}
	bodies := map[*parse.Block]bool{}
	parse.Walk(file, func(n parse.Node) {
		if fd, ok := n.(*parse.FunctionDecl); ok && fd.Body != nil {
			bodies[fd.Body] = true
		}
	})
	parse.Walk(file, func(n parse.Node) {
		sp := parse.Span(parse.NodeSpan(n))
		switch x := n.(type) {
		case *parse.Block:
			if !bodies[x] {
				f.containers = append(f.containers, fmtContainer{sp.Start, sp.End, true})
			}
		case *parse.PackageDecl, *parse.GatewayDecl, *parse.ClassDecl, *parse.GroupDecl,
			*parse.ContractDecl, *parse.FunctionDecl, *parse.CaseStmt, *parse.SelectStmt:
			f.containers = append(f.containers, fmtContainer{sp.Start, sp.End, false})
		case *parse.StringLiteral:
			if strings.Contains(clip(text, sp), "\n") {
				f.inString = append(f.inString, fmtContainer{sp.Start, sp.End, false})
			}
		}
		_, isStmt := n.(parse.Stmt)
		_, isDecl := n.(parse.Decl)
		if (isStmt || isDecl) && sp.End > sp.Start {
			f.nodes = append(f.nodes, n)
			f.nodeStart[sp.Start] = append(f.nodeStart[sp.Start], n)
		}
	})
	return f
}

// depthAt counts the containers that hold offset off.
func (f *formatter) depthAt(off int) int {
	d := 0
	for _, c := range f.containers {
		if c.block && off >= c.start && off < c.end || !c.block && off > c.start && off < c.end {
			d++
		}
	}
	return d
}

// ownerOf is the innermost declaration or statement that holds off and
// does not start there.
func (f *formatter) ownerOf(off int) parse.Node {
	var best parse.Node
	bestLen := -1
	for _, n := range f.nodes {
		sp := parse.Span(parse.NodeSpan(n))
		if off > sp.Start && off < sp.End {
			if l := sp.End - sp.Start; bestLen < 0 || l < bestLen {
				best, bestLen = n, l
			}
		}
	}
	return best
}

func (f *formatter) insideString(off int) bool {
	for _, s := range f.inString {
		if off > s.start && off < s.end {
			return true
		}
	}
	return false
}

func firstWord(s string) string {
	i := 0
	for i < len(s) && (s[i] == '_' || s[i] >= 'a' && s[i] <= 'z' || s[i] >= 'A' && s[i] <= 'Z' || s[i] >= '0' && s[i] <= '9') {
		i++
	}
	return s[:i]
}

func indentOf(line string) (width int, bytes int) {
	for bytes < len(line) {
		switch line[bytes] {
		case ' ':
			width++
		case '\t':
			width += indentWidth
		default:
			return
		}
		bytes++
	}
	return
}

type fmtLine struct {
	start, text0 int // line start offset, first non-blank offset
	oldWidth     int
	kind         int // 0 blank, 1 code, 2 comment, 3 skipped
	newWidth     int
	closer       bool
}

const (
	lkBlank = iota
	lkCode
	lkComment
	lkSkip
)

// edits returns the indentation changes for the whole document.
func (f *formatter) edits() []serveEdit {
	lines := strings.Split(f.text, "\n")
	ls := make([]fmtLine, len(lines))
	off := 0
	for i, raw := range lines {
		line := strings.TrimRight(raw, "\r")
		w, b := indentOf(line)
		fl := fmtLine{start: off, text0: off + b, oldWidth: w}
		rest := line[b:]
		switch {
		case rest == "":
			fl.kind = lkBlank
		case f.insideString(fl.text0) || f.insideString(fl.start+1):
			fl.kind = lkSkip
		case strings.HasPrefix(rest, "#"):
			fl.kind = lkComment
		default:
			fl.kind = lkCode
		}
		ls[i] = fl
		off += len(raw) + 1
	}
	// pass 1: code lines
	anchorDelta := 0
	funcWidth := -1
	for i, fl := range ls {
		if fl.kind != lkCode {
			continue
		}
		rest := strings.TrimRight(lines[i], "\r")[fl.text0-fl.start:]
		w := firstWord(rest)
		depth, classified := -1, true
		switch {
		case len(f.nodeStart[fl.text0]) > 0 && w != "end" && w != "else" && w != "elsif" && w != "when" && w != "is":
			depth = f.depthAt(fl.text0)
		default:
			owner := f.ownerOf(fl.text0)
			ownerDepth := 0
			if owner != nil {
				ownerDepth = f.depthAt(parse.NodeSpan(owner).Start + 0)
			}
			switch w {
			case "is":
				// `is`, `is external ...`, `is separate`: at the function's own depth
				if funcWidth >= 0 {
					depth = funcWidth / indentWidth
					// a bodyless binding hangs one level under its header
					switch firstWord(strings.TrimLeft(rest[len(w):], " \t")) {
					case "external", "separate", "intrinsic":
						depth++
					}
				}
			case "end", "else", "elsif", "public", "private":
				if owner != nil {
					depth = ownerDepth
					ls[i].closer = true
				}
			case "when":
				if owner != nil {
					depth = ownerDepth
					switch owner.(type) {
					case *parse.CaseStmt, *parse.SelectStmt:
						depth++ // the when clauses sit inside the case
					}
					ls[i].closer = true
				}
			}
			if depth < 0 {
				classified = false
			}
		}
		if classified {
			for _, n := range f.nodeStart[fl.text0] {
				if _, ok := n.(*parse.FunctionDecl); ok {
					funcWidth = depth * indentWidth
				}
			}
			ls[i].newWidth = depth * indentWidth
			anchorDelta = ls[i].newWidth - fl.oldWidth
		} else {
			nw := fl.oldWidth + anchorDelta
			if nw < 0 {
				nw = 0
			}
			ls[i].newWidth = nw
		}
	}
	// pass 2: a comment line moves with the code line after it (by the
	// same amount), so its place relative to that code is kept
	next := -1
	for i := len(ls) - 1; i >= 0; i-- {
		switch ls[i].kind {
		case lkCode:
			next = i
		case lkComment:
			delta := 0
			w := ls[i].oldWidth
			if next >= 0 {
				delta = ls[next].newWidth - ls[next].oldWidth
				inner := 0
				if ls[next].closer {
					inner = indentWidth
				}
				if w == ls[next].oldWidth || w == ls[next].oldWidth+inner && inner > 0 {
					// the comment sits where the code after it sits: it follows that code
					w = ls[next].newWidth + (w - ls[next].oldWidth)
					delta = 0
				}
			}
			w += delta
			if w < 0 {
				w = 0
			}
			ls[i].newWidth = w
		}
	}
	var out []serveEdit
	for i, fl := range ls {
		if fl.kind != lkCode && fl.kind != lkComment {
			continue
		}
		if fl.newWidth == fl.oldWidth && !strings.Contains(lines[i][:fl.text0-fl.start], "\t") {
			continue
		}
		out = append(out, serveEdit{
			Range:   lspRange{f.li.offsetToPos(fl.start), f.li.offsetToPos(fl.text0)},
			NewText: strings.Repeat(" ", fl.newWidth),
		})
	}
	return out
}

// format returns the edits that re-indent the document, or why it cannot:
// the tree must be current and clean.
func (s *server) format(uri string) ([]serveEdit, string) {
	path, ok := uriToPath(uri)
	if !ok {
		return nil, "not a file"
	}
	cu := s.units[pathKey(path)]
	if cu == nil || cu.pkg == nil || cu.parseErrs {
		return nil, "the file has syntax errors; fix them first"
	}
	file := unitFile(cu, path)
	text := s.fileText(path)
	if file == nil || cu.texts[pathKey(path)] != text {
		return nil, "the file changed since its last check; try again"
	}
	return newFormatter(file, text).edits(), ""
}
