package main

// Semantic tokens of the language-server loop (docs/spec/design/language_server_m6_design.md
// section 2 and 7): calls of impure functions carry the `impure` modifier
// and `mutable` bindings the `mutable` modifier. Only these tokens are
// returned; lexical colouring stays with the TextMate grammar.

import (
	"slices"
	"sort"

	"bravac/check"
	"bravac/parse"
)

// The legend brava_ls advertises: token types by index, modifiers by bit.
const (
	tokFunction   = 0
	tokVariable   = 1
	tokType       = 2
	tokNamespace  = 3
	tokEnumMember = 4
	modImpure     = 1 << 0
	modMutable    = 1 << 1
)

type semToken struct {
	line, start, length, typ, mods int
}

// purityOf looks a function declaration up in the unit's result and in the
// cached Core units'. known is false when no pass recorded it.
func (s *server) purityOf(cu *checkedUnit, fd *parse.FunctionDecl) (pure, known bool) {
	// an external or separate body is an impure leaf (R-00-PURITY-1, -3);
	// the Core unit that declares it does not itself record that
	if fd.IsExternal || fd.IsSeparate {
		return false, true
	}
	if p, ok := cu.cr.PurityOf[fd]; ok {
		return p, true
	}
	if s.ctx != nil {
		for _, cf := range s.ctx.compiledFiles {
			if cf != nil && cf.cr != nil {
				if p, ok := cf.cr.PurityOf[fd]; ok {
					return p, true
				}
			}
		}
	}
	return false, false
}

// panicsOf lists the payload types a function can raise (PanicOf, from the
// unit's result or the Core unit that declares it), by display name. Empty
// when it raises none.
func (s *server) panicsOf(cu *checkedUnit, fd *parse.FunctionDecl) []string {
	owner := cu.cr
	set, ok := owner.PanicOf[fd]
	if !ok && s.ctx != nil {
		for _, cf := range s.ctx.compiledFiles {
			if cf != nil && cf.cr != nil {
				if v, found := cf.cr.PanicOf[fd]; found {
					owner, set, ok = cf.cr, v, true
					break
				}
			}
		}
	}
	var out []string
	for _, t := range set {
		out = append(out, check.DisplayName(owner, t))
	}
	return out
}

func isMutableSymbol(sym *check.Symbol) bool {
	if sym == nil {
		return false
	}
	if _, ok := sym.Decl.(*parse.MutableVarDecl); ok {
		return true
	}
	return sym.Mutable && (sym.Kind == check.SymVariable || sym.Kind == check.SymParameter)
}

// tokens returns the delta-encoded token data of the document, empty when
// the unit has no current clean tree.
func (s *server) tokens(uri string) []int {
	out := []int{}
	k, ok := uriToPath(uri)
	if !ok {
		return out
	}
	cu := s.units[pathKey(k)]
	if cu == nil || cu.cr == nil || cu.pkg == nil || cu.parseErrs {
		return out
	}
	path := k
	file := unitFile(cu, path)
	text := s.fileText(path)
	if file == nil || cu.texts[pathKey(path)] != text {
		return out
	}
	li := newLineIndex(text)
	var toks []semToken
	add := func(sp parse.Span, typ, mods int) {
		if (mods == 0 && typ < tokType) || sp.End <= sp.Start {
			return
		}
		a, b := li.offsetToPos(sp.Start), li.offsetToPos(sp.End)
		if a.Line != b.Line {
			return
		}
		toks = append(toks, semToken{a.Line, a.Character, b.Character - a.Character, typ, mods})
	}
	calleeIdent := map[*parse.IdentExpr]bool{}
	parse.Walk(file, func(n parse.Node) {
		switch x := n.(type) {
		case *parse.CallExpr:
			var name parse.Span
			switch f := x.Func.(type) {
			case *parse.IdentExpr:
				name = parse.Span(f.Span)
				calleeIdent[f] = true
			case *parse.MemberExpr:
				name = parse.Span(f.Member.Span)
			default:
				return
			}
			sym := callSymbol(cu.cr, x)
			if sym == nil {
				return
			}
			if fd, ok := sym.Decl.(*parse.FunctionDecl); ok {
				if pure, known := s.purityOf(cu, fd); known && !pure {
					add(name, tokFunction, modImpure)
				}
			}
		case *parse.MemberExpr:
			if id, ok := x.Object.(*parse.IdentExpr); ok {
				sym := cu.cr.Refs[id]
				if sym != nil && sym.Kind == check.SymType && sym.Type != nil &&
					sym.Type.Kind == check.TkEnum && !sym.Type.EnumSubset &&
					slices.Contains(sym.Type.EnumNames, x.Member.Name) {
					add(parse.Span(x.Member.Span), tokEnumMember, 0)
				}
			}
		case *parse.NamedType:
			sym := cu.cr.TypeRefs[x]
			if sym == nil || len(x.Name) == 0 {
				return
			}
			switch sym.Kind {
			case check.SymType, check.SymContract, check.SymTypeParam:
				last := len(x.Name) - 1
				add(parse.Span(x.Name[last].Span), tokType, 0)
				for _, q := range x.Name[:last] {
					add(parse.Span(q.Span), tokNamespace, 0)
				}
			}
		case *parse.MutableVarDecl:
			add(parse.Span(x.Name.Span), tokVariable, modMutable)
		case *parse.FunctionDecl:
			for _, p := range x.Params {
				if p.Mutable {
					add(parse.Span(p.Name.Span), tokVariable, modMutable)
				}
			}
		}
	})
	parse.Walk(file, func(n parse.Node) {
		id, ok := n.(*parse.IdentExpr)
		if !ok {
			return
		}
		sym := cu.cr.Refs[id]
		switch {
		case !calleeIdent[id] && isMutableSymbol(sym):
			add(parse.Span(id.Span), tokVariable, modMutable)
		case sym != nil && (sym.Kind == check.SymType || sym.Kind == check.SymContract):
			add(parse.Span(id.Span), tokType, 0)
		case sym != nil && (sym.Kind == check.SymPackage || sym.Kind == check.SymGateway):
			add(parse.Span(id.Span), tokNamespace, 0)
		}
	})
	sort.Slice(toks, func(i, j int) bool {
		if toks[i].line != toks[j].line {
			return toks[i].line < toks[j].line
		}
		return toks[i].start < toks[j].start
	})
	pl, ps := 0, 0
	for i, t := range toks {
		if i > 0 && t == toks[i-1] {
			continue
		}
		dl, ds := t.line-pl, t.start
		if dl == 0 {
			ds = t.start - ps
		}
		out = append(out, dl, ds, t.length, t.typ, t.mods)
		pl, ps = t.line, t.start
	}
	return out
}
