package main

// Navigation queries of the language-server loop (docs/spec/design/language_server_design.md
// section 6.3): definition, references, document symbols and folding.

import (
	"sort"

	"bravac/check"
	"bravac/parse"
)

type serveLocation struct {
	URI   string   `json:"uri"`
	Range lspRange `json:"range"`
}

// unitFor returns the result navigation queries read for the document at
// uri: the current one when the unit produced a tree, else the last clean
// one (resolveAt then checks the text still spells the symbol).
func (s *server) unitFor(uri string) (*checkedUnit, string, bool) {
	path, ok := uriToPath(uri)
	if !ok {
		return nil, "", false
	}
	k := pathKey(path)
	cu := s.units[k]
	if cu == nil {
		cu = s.checkDoc(path)
	}
	if cu.cr == nil || cu.pkg == nil {
		if g := s.good[k]; g != nil {
			cu = g
		}
	}
	return cu, path, cu.cr != nil && cu.pkg != nil
}

// nameSpan is the span of the name a symbol's declaration introduces.
func nameSpan(sym *check.Symbol) (parse.Span, bool) {
	if fd, ok := sym.Decl.(*parse.FunctionDecl); ok && sym.Kind == check.SymParameter {
		for i := range fd.Params {
			if fd.Params[i].Name.Name == sym.Name {
				return parse.Span(fd.Params[i].Name.Span), true
			}
		}
		return parse.Span{}, false
	}
	if id, ok := declNameIdent(sym.Decl); ok {
		return parse.Span(id.Span), true
	}
	return parse.Span{}, false
}

// declLocation is where a symbol is declared; false for a built-in.
func (s *server) declLocation(cu *checkedUnit, sym *check.Symbol, current string) (serveLocation, bool) {
	if sym.Decl == nil {
		return serveLocation{}, false
	}
	rec := s.recordOf(cu, sym, current)
	if rec == nil {
		return serveLocation{}, false
	}
	sp, ok := nameSpan(sym)
	if !ok {
		return serveLocation{}, false
	}
	li := newLineIndex(s.fileText(rec.path))
	return serveLocation{URI: s.uriFor(rec.path), Range: lspRange{li.offsetToPos(sp.Start), li.offsetToPos(sp.End)}}, true
}

func (s *server) definition(uri string, pos lspPos) []serveLocation {
	out := []serveLocation{}
	cu, path, ok := s.unitFor(uri)
	if !ok {
		return out
	}
	r := s.resolveAt(cu, path, pos)
	if r == nil {
		return out
	}
	if loc, ok := s.declLocation(cu, r.sym, path); ok {
		out = append(out, loc)
	}
	return out
}

// refKey identifies a declaration across re-checks of the same text: the
// declaring file, the span of its name and the name.
type refKey struct {
	name  string
	start int
	file  string
}

func keyOfSymbol(sym *check.Symbol, current string) (refKey, bool) {
	if sym == nil || sym.Decl == nil {
		return refKey{}, false
	}
	sp, ok := nameSpan(sym)
	if !ok {
		return refKey{}, false
	}
	k := refKey{name: sym.Name, start: sp.Start}
	if sym.File != nil {
		k.file = pathKey(sym.File.Name)
	} else {
		// a local, a parameter or a member declared in the file it is used in
		k.file = pathKey(current)
	}
	return k, true
}

// referenceUnits are the checked units to scan: every open document's unit
// and every non-Core unit the loader holds, each once.
func (s *server) referenceUnits() []*checkedUnit {
	seen := map[*parse.Package]bool{}
	var out []*checkedUnit
	add := func(cu *checkedUnit) {
		if cu == nil || cu.pkg == nil || cu.cr == nil || seen[cu.pkg] {
			return
		}
		seen[cu.pkg] = true
		out = append(out, cu)
	}
	for _, cu := range s.units {
		add(cu)
	}
	if s.ctx != nil {
		for k, cf := range s.ctx.compiledFiles {
			if cf == nil || s.isCore(k) || cf.pkg == nil || cf.cr == nil {
				continue
			}
			add(&checkedUnit{pkg: cf.pkg, cr: cf.cr})
		}
	}
	return out
}

// scanUses calls emit for every use of the symbol with key in file.
func scanUses(cr *check.CheckResult, file *parse.File, key refKey, emit func(parse.Span)) {
	calleeOf := map[*parse.IdentExpr]*parse.CallExpr{}
	memberCall := map[*parse.MemberExpr]*parse.CallExpr{}
	parse.Walk(file, func(n parse.Node) {
		if c, ok := n.(*parse.CallExpr); ok {
			switch f := c.Func.(type) {
			case *parse.IdentExpr:
				calleeOf[f] = c
			case *parse.MemberExpr:
				memberCall[f] = c
			}
		}
	})
	match := func(sym *check.Symbol) bool {
		k, ok := keyOfSymbol(sym, file.Name)
		return ok && k == key
	}
	parse.Walk(file, func(n parse.Node) {
		switch x := n.(type) {
		case *parse.IdentExpr:
			var sym *check.Symbol
			if call := calleeOf[x]; call != nil {
				sym = callSymbol(cr, call)
			} else {
				sym = cr.Refs[x]
			}
			if match(sym) {
				emit(parse.Span(x.Span))
			}
		case *parse.NamedType:
			if match(cr.TypeRefs[x]) {
				// the last segment is the type's own name
				sp := parse.Span(x.Span)
				if len(x.Name) > 0 {
					sp = parse.Span(x.Name[len(x.Name)-1].Span)
				}
				emit(sp)
			}
		case *parse.MemberExpr:
			if match(memberSymbol(cr, x, memberCall[x])) {
				emit(parse.Span(x.Member.Span))
			}
		}
	})
}

func (s *server) references(uri string, pos lspPos, includeDecl bool) []serveLocation {
	out := []serveLocation{}
	cu, path, ok := s.unitFor(uri)
	if !ok {
		return out
	}
	r := s.resolveAt(cu, path, pos)
	if r == nil {
		return out
	}
	key, ok := keyOfSymbol(r.sym, path)
	if !ok {
		return out
	}
	// a local or a parameter is used only in the file that declares it
	local := r.sym.Kind == check.SymVariable || r.sym.Kind == check.SymParameter
	seen := map[serveLocation]bool{}
	add := func(loc serveLocation) {
		if !seen[loc] {
			seen[loc] = true
			out = append(out, loc)
		}
	}
	if includeDecl {
		if loc, ok := s.declLocation(cu, r.sym, path); ok {
			add(loc)
		}
	}
	for _, u := range s.referenceUnits() {
		for _, f := range u.pkg.Files {
			if local && pathKey(f.Name) != pathKey(path) {
				continue
			}
			text := s.fileText(f.Name)
			li := newLineIndex(text)
			uriOf := s.uriFor(f.Name)
			scanUses(u.cr, f, key, func(sp parse.Span) {
				add(serveLocation{URI: uriOf, Range: lspRange{li.offsetToPos(sp.Start), li.offsetToPos(sp.End)}})
			})
		}
	}
	sort.SliceStable(out, func(i, j int) bool {
		a, b := out[i], out[j]
		if a.URI != b.URI {
			return a.URI < b.URI
		}
		return a.Range.Start.Line < b.Range.Start.Line ||
			a.Range.Start.Line == b.Range.Start.Line && a.Range.Start.Character < b.Range.Start.Character
	})
	return out
}

// --- document symbols ------------------------------------------------------

// LSP SymbolKind numbers.
const (
	skNamespace   = 3
	skPackage     = 4
	skClass       = 5
	skMethod      = 6
	skField       = 8
	skConstructor = 9
	skEnum        = 10
	skInterface   = 11
	skFunction    = 12
	skVariable    = 13
	skConstant    = 14
	skEnumMember  = 22
	skStruct      = 23
)

type serveSymbol struct {
	Name           string        `json:"name"`
	Kind           int           `json:"kind"`
	Detail         string        `json:"detail,omitempty"`
	Range          lspRange      `json:"range"`
	SelectionRange lspRange      `json:"selection_range"`
	Children       []serveSymbol `json:"children"`
}

type symbolBuilder struct {
	text string
	li   *lineIndex
}

func (b *symbolBuilder) rng(sp parse.Span) lspRange {
	return lspRange{b.li.offsetToPos(sp.Start), b.li.offsetToPos(sp.End)}
}

func (b *symbolBuilder) node(name string, kind int, detail string, span, sel parse.Span, children []serveSymbol) serveSymbol {
	if sel.Start < span.Start || sel.End > span.End {
		sel = span
	}
	if children == nil {
		children = []serveSymbol{}
	}
	return serveSymbol{Name: name, Kind: kind, Detail: detail, Range: b.rng(span), SelectionRange: b.rng(sel), Children: children}
}

func (b *symbolBuilder) idents(ids []parse.Ident, kind int) []serveSymbol {
	var out []serveSymbol
	for _, id := range ids {
		sp := parse.Span(id.Span)
		out = append(out, b.node(id.Name, kind, "", sp, sp, nil))
	}
	return out
}

func (b *symbolBuilder) decls(nodes []parse.Node, owner string) []serveSymbol {
	var out []serveSymbol
	for _, n := range nodes {
		out = append(out, b.decl(n, owner)...)
	}
	return out
}

func (b *symbolBuilder) decl(n parse.Node, owner string) []serveSymbol {
	span := parse.Span(parse.NodeSpan(n))
	switch d := n.(type) {
	case *parse.PackageDecl:
		return []serveSymbol{b.node(identsDotted(d.Name), skPackage, "", span, parse.Span(d.Name[0].Span), b.decls(d.Decls, ""))}
	case *parse.GatewayDecl:
		sel := span
		if len(d.Name) > 0 {
			sel = parse.Span(d.Name[0].Span)
		}
		return []serveSymbol{b.node(identsDotted(d.Name), skNamespace, "gateway", span, sel, b.decls(d.Decls, ""))}
	case *parse.ClassDecl:
		members := append(append([]parse.Node{}, d.Public...), d.Private...)
		return []serveSymbol{b.node(d.Name.Name, skClass, "", span, parse.Span(d.Name.Span), b.decls(members, d.Name.Name))}
	case *parse.GroupDecl:
		var fields []serveSymbol
		for _, f := range d.Fields {
			fields = append(fields, b.node(f.Name.Name, skField, collapse(clip(b.text, parse.Span(parse.NodeSpan(f.Typ)))), parse.Span(f.Span), parse.Span(f.Name.Span), nil))
		}
		return []serveSymbol{b.node(d.Name.Name, skStruct, "group", span, parse.Span(d.Name.Span), fields)}
	case *parse.ContractDecl:
		var fns []serveSymbol
		for _, f := range d.Funcs {
			fns = append(fns, b.decl(f, "")...)
		}
		return []serveSymbol{b.node(d.Name.Name, skInterface, "contract", span, parse.Span(d.Name.Span), fns)}
	case *parse.TypeDecl:
		switch body := d.Body.(type) {
		case *parse.EnumType:
			return []serveSymbol{b.node(d.Name.Name, skEnum, "type", span, parse.Span(d.Name.Span), b.idents(body.Variants, skEnumMember))}
		case *parse.UnionTypeBody:
			var vs []serveSymbol
			for _, m := range body.Members {
				var fields []serveSymbol
				for _, f := range m.Fields {
					fields = append(fields, b.node(f.Name.Name, skField, "", parse.Span(f.Span), parse.Span(f.Name.Span), nil))
				}
				vs = append(vs, b.node(m.Name.Name, skEnumMember, "", parse.Span(m.Span), parse.Span(m.Name.Span), fields))
			}
			return []serveSymbol{b.node(d.Name.Name, skEnum, "union", span, parse.Span(d.Name.Span), vs)}
		}
		return []serveSymbol{b.node(d.Name.Name, skStruct, firstLine(b.text, span.Start), span, parse.Span(d.Name.Span), nil)}
	case *parse.SubtypeDecl:
		return []serveSymbol{b.node(d.Name.Name, skStruct, "subtype", span, parse.Span(d.Name.Span), nil)}
	case *parse.FunctionDecl:
		kind := skFunction
		if owner != "" {
			kind = skMethod
			if d.Name.Name == owner {
				kind = skConstructor
			}
		}
		end := headerEnd(b.text, span.Start)
		detail := ""
		if end > span.Start && end <= len(b.text) {
			detail = collapse(b.text[span.Start:end])
		}
		return []serveSymbol{b.node(d.Name.Name, kind, detail, span, parse.Span(d.Name.Span), nil)}
	case *parse.ConstDecl:
		return []serveSymbol{b.node(d.Name.Name, skConstant, firstLine(b.text, span.Start), span, parse.Span(d.Name.Span), nil)}
	}
	return nil
}

func (s *server) symbols(uri string) []serveSymbol {
	out := []serveSymbol{}
	cu, path, ok := s.unitFor(uri)
	if !ok {
		return out
	}
	file := unitFile(cu, path)
	if file == nil {
		return out
	}
	text := s.fileText(path)
	b := &symbolBuilder{text: text, li: newLineIndex(text)}
	for _, n := range file.Decls {
		out = append(out, b.decl(n, "")...)
	}
	return out
}

// --- folding ---------------------------------------------------------------

type serveFold struct {
	StartLine int `json:"start_line"`
	EndLine   int `json:"end_line"`
}

// folding returns, for every declaration and block with an `end`, the
// lines from its start to the line before its `end`, so the `end` stays
// visible.
func (s *server) folding(uri string) []serveFold {
	out := []serveFold{}
	cu, path, ok := s.unitFor(uri)
	if !ok {
		return out
	}
	file := unitFile(cu, path)
	if file == nil {
		return out
	}
	text := s.fileText(path)
	li := newLineIndex(text)
	seen := map[serveFold]bool{}
	add := func(sp parse.Span) {
		if sp.End <= sp.Start || sp.End > len(text) {
			return
		}
		start := li.offsetToPos(sp.Start).Line
		end := li.offsetToPos(sp.End).Line - 1
		if end <= start {
			return
		}
		f := serveFold{start, end}
		if !seen[f] {
			seen[f] = true
			out = append(out, f)
		}
	}
	parse.Walk(file, func(n parse.Node) {
		switch n.(type) {
		case *parse.PackageDecl, *parse.GatewayDecl, *parse.ClassDecl, *parse.GroupDecl,
			*parse.ContractDecl, *parse.FunctionDecl, *parse.TypeDecl,
			*parse.IfStmt, *parse.CaseStmt, *parse.LoopStmt, *parse.WhileStmt, *parse.ForStmt,
			*parse.TryStmt, *parse.WithStmt, *parse.SelectStmt:
			add(parse.Span(parse.NodeSpan(n)))
		}
	})
	sort.Slice(out, func(i, j int) bool {
		return out[i].StartLine < out[j].StartLine || out[i].StartLine == out[j].StartLine && out[i].EndLine > out[j].EndLine
	})
	return out
}
