package main

// Queries over a checked unit for the language-server loop
// (docs/spec/design/language_server_design.md sections 5.6, 5.7, 6.2): the symbol at a
// position and the structured hover data brava_ls renders.

import (
	"fmt"
	"strings"
	"unicode"

	"bravac/check"
	"bravac/parse"
)

type declaredIn struct {
	Package string `json:"package"`
	Class   string `json:"class,omitempty"`
	Zone    string `json:"zone,omitempty"`
}

type hoverLocation struct {
	URI  string `json:"uri"`
	Line int    `json:"line"`
}

// hoverInfo is the `hover` object of the reply (design 6.2).
type hoverInfo struct {
	Name         string         `json:"name"`
	Qualified    string         `json:"qualified"`
	Kind         string         `json:"kind"`
	Signature    string         `json:"signature"`
	Body         string         `json:"body,omitempty"`
	Purity       string         `json:"purity,omitempty"`
	Panics       []string       `json:"panics,omitempty"`
	Bounds       string         `json:"bounds,omitempty"`
	Require      []string       `json:"require,omitempty"`
	Ensure       []string       `json:"ensure,omitempty"`
	DeclaredIn   *declaredIn    `json:"declared_in,omitempty"`
	Location     *hoverLocation `json:"location,omitempty"`
	Doc          string         `json:"doc,omitempty"`
	NarrowedType string         `json:"narrowed_type,omitempty"`
}

// candidate is one place a hover can land: a span and what it names.
type candidate struct {
	span  parse.Span
	ident *parse.IdentExpr
	named *parse.NamedType
	memb  *parse.MemberExpr
	decl  parse.Node // a declaration whose own name is the span
	param *parse.Parameter
	owner *parse.FunctionDecl // the function a parameter belongs to
}

// unitFile finds the parsed file of the unit that has path.
func unitFile(cu *checkedUnit, path string) *parse.File {
	if cu == nil || cu.pkg == nil {
		return nil
	}
	for _, f := range cu.pkg.Files {
		if pathKey(f.Name) == pathKey(path) {
			return f
		}
	}
	return nil
}

func declNameIdent(n parse.Node) (parse.Ident, bool) {
	switch d := n.(type) {
	case *parse.FunctionDecl:
		return d.Name, true
	case *parse.ClassDecl:
		return d.Name, true
	case *parse.GroupDecl:
		return d.Name, true
	case *parse.TypeDecl:
		return d.Name, true
	case *parse.SubtypeDecl:
		return d.Name, true
	case *parse.ContractDecl:
		return d.Name, true
	case *parse.ConstDecl:
		return d.Name, true
	case *parse.TypedVarDecl:
		return d.Name, true
	case *parse.MutableVarDecl:
		return d.Name, true
	}
	return parse.Ident{}, false
}

// innermostAt finds the narrowest hoverable place covering off.
func innermostAt(file *parse.File, off int) (best *candidate, calleeOf map[*parse.IdentExpr]*parse.CallExpr, memberCall map[*parse.MemberExpr]*parse.CallExpr) {
	calleeOf = map[*parse.IdentExpr]*parse.CallExpr{}
	memberCall = map[*parse.MemberExpr]*parse.CallExpr{}
	consider := func(c candidate) {
		if off < c.span.Start || off > c.span.End || c.span.End <= c.span.Start {
			return
		}
		if best != nil {
			bw, cw := best.span.End-best.span.Start, c.span.End-c.span.Start
			// narrower wins; an end-of-word hit loses to a hit inside a word
			if cw > bw || cw == bw && off == c.span.End {
				return
			}
		}
		cc := c
		best = &cc
	}
	parse.Walk(file, func(n parse.Node) {
		switch x := n.(type) {
		case *parse.CallExpr:
			switch f := x.Func.(type) {
			case *parse.IdentExpr:
				calleeOf[f] = x
			case *parse.MemberExpr:
				memberCall[f] = x
			}
		case *parse.IdentExpr:
			consider(candidate{span: parse.Span(x.Span), ident: x})
		case *parse.NamedType:
			consider(candidate{span: parse.Span(x.Span), named: x})
		case *parse.MemberExpr:
			consider(candidate{span: parse.Span(x.Member.Span), memb: x})
		case *parse.FunctionDecl:
			consider(candidate{span: parse.Span(x.Name.Span), decl: x})
			for i := range x.Params {
				p := &x.Params[i]
				consider(candidate{span: parse.Span(p.Name.Span), param: p, owner: x})
			}
		default:
			if id, ok := declNameIdent(n); ok {
				consider(candidate{span: parse.Span(id.Span), decl: n})
			}
		}
	})
	return
}

// callSymbol is the function a call resolved to, through the map that
// covers its shape (check/result.go); an overloaded name is only right
// through these maps.
func callSymbol(cr *check.CheckResult, call *parse.CallExpr) *check.Symbol {
	if s := cr.CoreMethodOverload[call]; s != nil {
		return s
	}
	if s := cr.MethodOverload[call]; s != nil {
		return s
	}
	if s := cr.Overload[call]; s != nil {
		return s
	}
	if s := cr.ForeignMethods[call]; s != nil {
		return s
	}
	if id, ok := call.Func.(*parse.IdentExpr); ok {
		return cr.Refs[id]
	}
	return nil
}

// fileRecord is a parsed file with its package, for declarations found
// outside the unit being edited.
type fileRecord struct {
	file *parse.File
	pkg  *parse.Package
	path string
}

// recordOf finds the file a symbol's declaration lives in: the unit's own
// files first, then every cached unit.
func (s *server) recordOf(cu *checkedUnit, sym *check.Symbol, current string) *fileRecord {
	if sym.File != nil {
		if cu != nil && cu.pkg != nil {
			for _, f := range cu.pkg.Files {
				if f == sym.File {
					return &fileRecord{f, cu.pkg, f.Name}
				}
			}
		}
		if s.ctx != nil {
			for _, cf := range s.ctx.compiledFiles {
				if cf == nil || cf.pkg == nil {
					continue
				}
				for _, f := range cf.pkg.Files {
					if f == sym.File {
						return &fileRecord{f, cf.pkg, f.Name}
					}
				}
			}
		}
		return nil
	}
	if f := unitFile(cu, current); f != nil {
		return &fileRecord{f, cu.pkg, current}
	}
	return nil
}

// headerEnd is the end of a function header in text from start: the first
// `require`, `ensure` or `is` at parenthesis depth 0.
func headerEnd(text string, start int) int {
	depth := 0
	isWord := func(i int, w string) bool {
		if !strings.HasPrefix(text[i:], w) {
			return false
		}
		before := i == 0 || !(unicode.IsLetter(rune(text[i-1])) || unicode.IsDigit(rune(text[i-1])) || text[i-1] == '_')
		after := i+len(w) >= len(text) || !(unicode.IsLetter(rune(text[i+len(w)])) || unicode.IsDigit(rune(text[i+len(w)])) || text[i+len(w)] == '_')
		return before && after
	}
	for i := start; i < len(text); i++ {
		switch c := text[i]; {
		case c == '"':
			for i++; i < len(text) && text[i] != '"'; i++ {
			}
		case c == '#':
			for i < len(text) && text[i] != '\n' {
				i++
			}
		case c == '(':
			depth++
		case c == ')':
			depth--
		case depth == 0 && (c == 'r' || c == 'e' || c == 'i'):
			if isWord(i, "require") || isWord(i, "ensure") || isWord(i, "is") {
				return i
			}
		}
	}
	return len(text)
}

func collapse(s string) string { return strings.Join(strings.Fields(s), " ") }

// docAbove returns the contiguous `#` comment lines directly above the
// line that holds offset start, `#` and one following space stripped.
func docAbove(text string, start int) string {
	lineStart := strings.LastIndexByte(text[:start], '\n') + 1
	var lines []string
	for lineStart > 0 {
		prevEnd := lineStart - 1
		prevStart := strings.LastIndexByte(text[:prevEnd], '\n') + 1
		line := strings.TrimRight(text[prevStart:prevEnd], "\r")
		trimmed := strings.TrimLeft(line, " \t")
		if !strings.HasPrefix(trimmed, "#") {
			break
		}
		trimmed = strings.TrimPrefix(trimmed, "#")
		trimmed = strings.TrimPrefix(trimmed, " ")
		lines = append([]string{trimmed}, lines...)
		lineStart = prevStart
	}
	return strings.Join(lines, "\n")
}

func firstLine(text string, start int) string {
	end := strings.IndexByte(text[start:], '\n')
	if end < 0 {
		end = len(text) - start
	}
	return collapse(text[start : start+end])
}

// maxBodyLines caps the source a hover shows for a multi-line declaration.
const maxBodyLines = 10

// sourceBlock returns text[start:end] as written, each line after the first
// stripped of the indentation of the line the declaration starts on (so the
// block reads from the declaration's own column), prefixed by lead, and cut
// after maxBodyLines lines with a final "…" line.
func sourceBlock(text string, start, end, declStart int, lead string) string {
	if start < 0 || end > len(text) || end <= start {
		return ""
	}
	lineStart := strings.LastIndexByte(text[:declStart], '\n') + 1
	indent := text[lineStart:declStart]
	if strings.TrimSpace(indent) != "" {
		indent = ""
	}
	lines := strings.Split(strings.ReplaceAll(text[start:end], "\r\n", "\n"), "\n")
	var out []string
	for i, l := range lines {
		if i == 0 {
			l = lead + strings.TrimLeft(l, " \t")
		} else {
			l = strings.TrimRight(strings.TrimPrefix(l, indent), " \t\r")
		}
		out = append(out, l)
	}
	if len(out) > maxBodyLines {
		out = append(out[:maxBodyLines], "…")
	}
	return strings.Join(out, "\n")
}

func clip(text string, sp parse.Span) string {
	if sp.Start < 0 || sp.End > len(text) || sp.End < sp.Start {
		return ""
	}
	return text[sp.Start:sp.End]
}

// fileText is the text of a file of the unit as checked, else the overlay
// or the disk.
func (s *server) fileText(path string) string {
	b, err := s.ov.readSource(path)
	if err != nil {
		return ""
	}
	return string(b)
}

// zoneOf names the visibility zone a package-level declaration sits in.
func zoneOf(pkg *parse.Package, decl parse.Node) string {
	for _, e := range pkg.Public {
		if e.Decl == decl {
			return "public"
		}
	}
	for _, e := range pkg.Internal {
		if e.Decl == decl {
			return "internal"
		}
	}
	for _, e := range pkg.Private {
		if e.Decl == decl {
			return "private"
		}
	}
	return ""
}

// classOf finds the class a function is a member of, and its zone there.
func classOf(file *parse.File, fn *parse.FunctionDecl) (string, string) {
	var cls, zone string
	parse.Walk(file, func(n parse.Node) {
		c, ok := n.(*parse.ClassDecl)
		if !ok || cls != "" {
			return
		}
		for _, m := range c.Public {
			if m == parse.Node(fn) {
				cls, zone = c.Name.Name, "public"
			}
		}
		for _, m := range c.Private {
			if m == parse.Node(fn) {
				cls, zone = c.Name.Name, "private"
			}
		}
	})
	return cls, zone
}

// describeSymbol builds the hover data of a declared symbol.
func (s *server) describeSymbol(cu *checkedUnit, sym *check.Symbol, current string, use *parse.IdentExpr) *hoverInfo {
	h := &hoverInfo{Name: sym.Name, Qualified: sym.Name}
	if sym.Decl == nil {
		h.Kind = "builtin"
		h.Signature = sym.Name
		return h
	}
	rec := s.recordOf(cu, sym, current)
	if rec == nil {
		h.Kind = "builtin"
		h.Signature = sym.Name
		return h
	}
	text := s.fileText(rec.path)
	li := newLineIndex(text)
	span := parse.NodeSpan(sym.Decl)
	h.Location = &hoverLocation{URI: s.uriFor(rec.path), Line: li.offsetToPos(span.Start).Line}
	switch d := sym.Decl.(type) {
	case *parse.FunctionDecl:
		if sym.Kind == check.SymParameter {
			for i := range d.Params {
				p := &d.Params[i]
				if p.Name.Name == sym.Name {
					h.Kind = "parameter"
					h.Signature = sym.Name + ": " + collapse(clip(text, parse.Span(parse.NodeSpan(p.Typ))))
					h.Location.Line = li.offsetToPos(p.Name.Span.Start).Line
					break
				}
			}
			break
		}
		h.Kind = "function"
		if pure, known := s.purityOf(cu, d); known {
			h.Purity = "impure"
			if pure {
				h.Purity = "pure"
			}
		}
		h.Panics = s.panicsOf(cu, d)
		end := headerEnd(text, span.Start)
		h.Signature = collapse(text[span.Start:end])
		for _, r := range d.Requires {
			if t := collapse(clip(text, parse.Span(parse.NodeSpan(r)))); t != "none" {
				h.Require = append(h.Require, t)
			}
		}
		for _, r := range d.Ensures {
			if t := collapse(clip(text, parse.Span(parse.NodeSpan(r)))); t != "none" {
				h.Ensure = append(h.Ensure, t)
			}
		}
		h.Doc = docAbove(text, span.Start)
		if rec.pkg.IsProgramUnit {
			// a program file has no package a caller could name
			break
		}
		pkgName := rec.pkg.Name
		h.Qualified = pkgName + "." + sym.Name
		h.DeclaredIn = &declaredIn{Package: pkgName}
		if cls, zone := classOf(rec.file, d); cls != "" {
			h.DeclaredIn.Class, h.DeclaredIn.Zone = cls, zone
		} else {
			h.DeclaredIn.Zone = zoneOf(rec.pkg, d)
		}
	case *parse.TypedVarDecl:
		h.Kind = "variable"
		h.Signature = d.Name.Name + ": " + collapse(clip(text, parse.Span(parse.NodeSpan(d.Typ))))
	case *parse.MutableVarDecl:
		h.Kind = "variable"
		h.Signature = "mutable " + d.Name.Name + ": " + collapse(clip(text, parse.Span(parse.NodeSpan(d.Typ))))
	case *parse.ConstDecl:
		h.Kind = "constant"
		h.Signature = d.Name.Name + ": " + collapse(clip(text, parse.Span(parse.NodeSpan(d.Typ))))
		if d.Init != nil {
			init := parse.Span(parse.NodeSpan(d.Init))
			h.Body = sourceBlock(text, init.Start, init.End, span.Start, "= ")
		}
		h.DeclaredIn = &declaredIn{Package: rec.pkg.Name, Zone: zoneOf(rec.pkg, sym.Decl)}
		h.Doc = docAbove(text, span.Start)
		h.Qualified = rec.pkg.Name + "." + sym.Name
	default:
		h.Kind = "type"
		h.Signature = firstLine(text, span.Start)
		// a class body is its whole API, too much for a hover
		_, isClass := sym.Decl.(*parse.ClassDecl)
		if end := strings.IndexByte(text[span.Start:], '\n'); end >= 0 && span.Start+end < span.End && !isClass {
			h.Body = sourceBlock(text, span.Start+end+1, span.End, span.Start, "")
		}
		h.Doc = docAbove(text, span.Start)
		h.Qualified = rec.pkg.Name + "." + sym.Name
		h.DeclaredIn = &declaredIn{Package: rec.pkg.Name, Zone: zoneOf(rec.pkg, sym.Decl)}
	}
	if use != nil && h.Kind == "variable" || use != nil && h.Kind == "parameter" {
		if _, narrowed := cu.cr.NarrowedReads[use]; narrowed && strings.Contains(h.Signature, ": @") {
			i := strings.Index(h.Signature, ": @")
			h.NarrowedType = strings.TrimSpace(h.Signature[i+3:])
		}
	}
	switch h.Kind {
	case "variable", "parameter", "constant":
		t := sym.Type
		if t == nil {
			// a declaration site: the type written there
			var te parse.TypeExpr
			switch d := sym.Decl.(type) {
			case *parse.TypedVarDecl:
				te = d.Typ
			case *parse.MutableVarDecl:
				te = d.Typ
			case *parse.ConstDecl:
				te = d.Typ
			case *parse.FunctionDecl:
				for i := range d.Params {
					if d.Params[i].Name.Name == sym.Name {
						te = d.Params[i].Typ
					}
				}
			}
			if nt, ok := te.(*parse.NamedType); ok {
				if ts := cu.cr.TypeRefs[nt]; ts != nil {
					t = ts.Type
				}
			}
		}
		h.Bounds = boundsOf(cu.cr, t)
	}
	return h
}

// resolved is the symbol under a position and where it was found.
type resolved struct {
	sym  *check.Symbol
	use  *parse.IdentExpr
	span parse.Span
	cu   *checkedUnit
	path string
	text string // the current text of path
	li   *lineIndex
}

// resolveAt finds the symbol at a position of the document at path, or nil
// when nothing resolvable is there. The text at the found span must still
// spell the symbol's name: this guards a stale result.
func (s *server) resolveAt(cu *checkedUnit, path string, pos lspPos) *resolved {
	current := s.fileText(path)
	li := newLineIndex(current)
	off := li.posToOffset(pos)
	file := unitFile(cu, path)
	if file == nil || cu.cr == nil {
		return nil
	}
	c, calleeOf, memberCall := innermostAt(file, off)
	if c == nil {
		return nil
	}
	var sym *check.Symbol
	var use *parse.IdentExpr
	switch {
	case c.ident != nil:
		if call := calleeOf[c.ident]; call != nil {
			sym = callSymbol(cu.cr, call)
		} else {
			sym = cu.cr.Refs[c.ident]
			use = c.ident
		}
	case c.named != nil:
		sym = cu.cr.TypeRefs[c.named]
	case c.memb != nil:
		sym = memberSymbol(cu.cr, c.memb, memberCall[c.memb])
	case c.param != nil:
		sym = &check.Symbol{Name: c.param.Name.Name, Kind: check.SymParameter, Decl: c.owner}
	case c.decl != nil:
		if fd, ok := c.decl.(*parse.FunctionDecl); ok {
			sym = &check.Symbol{Name: fd.Name.Name, Kind: check.SymFunction, Decl: fd}
		} else if id, ok := declNameIdent(c.decl); ok {
			sym = &check.Symbol{Name: id.Name, Decl: c.decl}
		}
	}
	if sym == nil {
		return nil
	}
	if got := clip(current, c.span); got != sym.Name && !(c.named != nil && strings.HasSuffix(got, sym.Name)) {
		return nil
	}
	return &resolved{sym: sym, use: use, span: c.span, cu: cu, path: path, text: current, li: li}
}

// memberSymbol is what a `x.name` member names: the function of a method
// call, or a member of a package.
func memberSymbol(cr *check.CheckResult, m *parse.MemberExpr, call *parse.CallExpr) *check.Symbol {
	var sym *check.Symbol
	if call != nil {
		sym = callSymbol(cr, call)
	}
	if sym == nil {
		if id, ok := m.Object.(*parse.IdentExpr); ok {
			if ps := cr.Refs[id]; ps != nil && ps.Kind == check.SymPackage && ps.Members != nil {
				if found := ps.Members.Symbols[m.Member.Name]; len(found) > 0 {
					sym = found[0]
				}
			}
		}
	}
	return sym
}

// hoverAt answers a hover request: the data and the range of the name, or
// nil when nothing hoverable is there.
func (s *server) hoverAt(cu *checkedUnit, path string, pos lspPos) (*hoverInfo, *lspRange) {
	r := s.resolveAt(cu, path, pos)
	if r == nil {
		return nil, nil
	}
	info := s.describeSymbol(cu, r.sym, path, r.use)
	rng := lspRange{Start: r.li.offsetToPos(r.span.Start), End: r.li.offsetToPos(r.span.End)}
	return info, &rng
}

// boundsOf renders the bounds the checker knows for a value of type t: a
// range type reads `Small = 0..10`, otherwise "". These are the type's
// bounds, not what a proof can show about the value.
func boundsOf(cr *check.CheckResult, t *check.TypeInfo) string {
	for t != nil && t.Kind == check.TkRef && t.Elem != nil {
		t = t.Elem
	}
	if t == nil || t.Kind != check.TkRange || !t.BoundsExact {
		return ""
	}
	return fmt.Sprintf("%s = %d..%d", check.DisplayName(cr, t), t.Low, t.High)
}

// exprBounds answers a hover on an expression that names nothing: the
// narrowest non-literal expression under the cursor whose type is a range.
func (s *server) exprBounds(cu *checkedUnit, path string, pos lspPos) (*hoverInfo, *lspRange) {
	file := unitFile(cu, path)
	if file == nil || cu.cr == nil {
		return nil, nil
	}
	text := s.fileText(path)
	li := newLineIndex(text)
	off := li.posToOffset(pos)
	var best parse.Expr
	var bestSpan parse.Span
	var bestType *check.TypeInfo
	parse.Walk(file, func(n parse.Node) {
		e, ok := n.(parse.Expr)
		if !ok {
			return
		}
		switch e.(type) {
		case *parse.IntLiteral, *parse.CharLiteral, *parse.StringLiteral, *parse.BoolLit:
			return
		}
		sp := parse.Span(parse.NodeSpan(n))
		if off < sp.Start || off > sp.End || sp.End <= sp.Start {
			return
		}
		t := cu.cr.ExprTypes[e]
		if t == nil {
			t = cu.cr.TypeOf[n]
		}
		if boundsOf(cu.cr, t) == "" {
			return
		}
		if best == nil || sp.End-sp.Start < bestSpan.End-bestSpan.Start {
			best, bestSpan, bestType = e, sp, t
		}
	})
	if best == nil {
		return nil, nil
	}
	src := collapse(clip(text, bestSpan))
	if len(src) > 60 {
		src = src[:57] + "..."
	}
	rng := lspRange{Start: li.offsetToPos(bestSpan.Start), End: li.offsetToPos(bestSpan.End)}
	return &hoverInfo{Kind: "expression", Name: src, Qualified: src, Signature: src,
		Bounds: boundsOf(cu.cr, bestType)}, &rng
}
