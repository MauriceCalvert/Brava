package main

// Type hierarchy of the language-server loop: the contracts a class
// implements (`class C is A, B`) and the contracts a contract composes are
// its supertypes; the classes and contracts that name it are its subtypes.
// Names resolve through the checker's TypeRefs. Items are stateless: uri and
// the range of the type's name.

import (
	"sort"
	"strconv"

	"bravac/parse"
)

// typeEntry is one class or contract declaration of a checked unit.
type typeEntry struct {
	decl parse.Decl
	name parse.Ident
	path string
	cu   *checkedUnit
}

func (e typeEntry) key() string {
	return pathKey(e.path) + ":" + strconv.Itoa(parse.Span(e.name.Span).Start)
}

func (s *server) item(e typeEntry) serveCallItem {
	li := newLineIndex(s.fileText(e.path))
	sp := parse.Span(e.name.Span)
	return serveCallItem{Name: e.name.Name, URI: s.uriFor(e.path),
		Range: lspRange{li.offsetToPos(sp.Start), li.offsetToPos(sp.End)}}
}

// typeIndex lists every class and contract of the checked units, the unit
// of the document first, so a name resolves to the declaration in scope
// before one elsewhere.
func (s *server) typeIndex(first *checkedUnit) []typeEntry {
	var out []typeEntry
	seen := map[*checkedUnit]bool{}
	var units []*checkedUnit
	if first != nil {
		units = append(units, first)
	}
	var keys []string
	for k := range s.units {
		keys = append(keys, k)
	}
	sort.Strings(keys)
	for _, k := range keys {
		units = append(units, s.units[k])
	}
	for _, u := range units {
		if u == nil || seen[u] || u.pkg == nil {
			continue
		}
		seen[u] = true
		for _, f := range u.pkg.Files {
			parse.Walk(f, func(n parse.Node) {
				switch d := n.(type) {
				case *parse.ClassDecl:
					out = append(out, typeEntry{d, d.Name, f.Name, u})
				case *parse.ContractDecl:
					out = append(out, typeEntry{d, d.Name, f.Name, u})
				}
			})
		}
	}
	return out
}

// resolveParent finds the declaration a parent type expression names.
func resolveParent(index []typeEntry, te parse.TypeExpr) (typeEntry, bool) {
	nt, ok := te.(*parse.NamedType)
	if !ok || len(nt.Name) == 0 {
		return typeEntry{}, false
	}
	name := nt.Name[len(nt.Name)-1].Name
	for _, e := range index {
		if e.name.Name == name {
			return e, true
		}
	}
	return typeEntry{}, false
}

// entryAt is the declaration whose name holds pos in the document.
func (s *server) entryAt(uri string, pos lspPos) (typeEntry, []typeEntry, bool) {
	cu, path, ok := s.unitFor(uri)
	if !ok {
		return typeEntry{}, nil, false
	}
	off := newLineIndex(s.fileText(path)).posToOffset(pos)
	index := s.typeIndex(cu)
	for _, e := range index {
		sp := parse.Span(e.name.Span)
		if pathKey(e.path) == pathKey(path) && off >= sp.Start && off <= sp.End {
			return e, index, true
		}
	}
	// a use of the name elsewhere in the file: resolve it by name
	if r := s.resolveAt(cu, path, pos); r != nil {
		for _, e := range index {
			if e.name.Name == r.sym.Name {
				return e, index, true
			}
		}
	}
	return typeEntry{}, nil, false
}

func (s *server) typePrepare(uri string, pos lspPos) []serveCallItem {
	out := []serveCallItem{}
	if e, _, ok := s.entryAt(uri, pos); ok {
		out = append(out, s.item(e))
	}
	return out
}

func parentsOf(d parse.Decl) []parse.TypeExpr {
	switch x := d.(type) {
	case *parse.ClassDecl:
		return x.Impls
	case *parse.ContractDecl:
		return x.Bases
	}
	return nil
}

func (s *server) typeSupers(uri string, pos lspPos) []serveCallItem {
	out := []serveCallItem{}
	e, index, ok := s.entryAt(uri, pos)
	if !ok {
		return out
	}
	for _, te := range parentsOf(e.decl) {
		if p, ok := resolveParent([]typeEntry(withFirst(index, e.cu)), te); ok {
			out = append(out, s.item(p))
		}
	}
	return out
}

// withFirst reorders the index so e's unit comes first.
func withFirst(index []typeEntry, cu *checkedUnit) []typeEntry {
	var a, b []typeEntry
	for _, e := range index {
		if e.cu == cu {
			a = append(a, e)
		} else {
			b = append(b, e)
		}
	}
	return append(a, b...)
}

func (s *server) typeSubs(uri string, pos lspPos) []serveCallItem {
	out := []serveCallItem{}
	target, index, ok := s.entryAt(uri, pos)
	if !ok {
		return out
	}
	got := map[string]serveCallItem{}
	var keys []string
	for _, e := range index {
		for _, te := range parentsOf(e.decl) {
			p, ok := resolveParent(withFirst(index, e.cu), te)
			if !ok || p.key() != target.key() {
				continue
			}
			it := s.item(e)
			k := it.URI + ":" + it.Name
			if _, dup := got[k]; !dup {
				got[k] = it
				keys = append(keys, k)
			}
		}
	}
	sort.Strings(keys)
	for _, k := range keys {
		out = append(out, got[k])
	}
	return out
}
