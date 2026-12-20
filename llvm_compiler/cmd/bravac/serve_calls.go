package main

// Call hierarchy of the language-server loop: prepare, incoming and
// outgoing calls, all derived from the checker's resolution of each call
// (callSymbol) and the reference search. The items are stateless: each
// carries the uri and the position of the function's name.

import (
	"sort"
	"strconv"

	"bravac/check"
	"bravac/parse"
)

type serveCallItem struct {
	Name   string   `json:"name"`
	Detail string   `json:"detail,omitempty"`
	URI    string   `json:"uri"`
	Range  lspRange `json:"range"` // the function's name
}

type serveCall struct {
	Item       serveCallItem `json:"item"`
	FromRanges []lspRange    `json:"from_ranges"`
}

func (s *server) callItem(cu *checkedUnit, sym *check.Symbol, current string) (serveCallItem, bool) {
	if sym == nil || sym.Kind != check.SymFunction {
		return serveCallItem{}, false
	}
	if _, ok := sym.Decl.(*parse.FunctionDecl); !ok {
		return serveCallItem{}, false
	}
	loc, ok := s.declLocation(cu, sym, current)
	if !ok {
		return serveCallItem{}, false
	}
	return serveCallItem{Name: sym.Name, URI: loc.URI, Range: loc.Range}, true
}

func (s *server) callPrepare(uri string, pos lspPos) []serveCallItem {
	out := []serveCallItem{}
	cu, path, ok := s.unitFor(uri)
	if !ok {
		return out
	}
	if r := s.resolveAt(cu, path, pos); r != nil {
		if it, ok := s.callItem(cu, r.sym, path); ok {
			out = append(out, it)
		}
	}
	return out
}

// functionAt finds the function declaration of the file at uri whose name
// contains pos (an item's range start), or the innermost one holding off.
func functionAt(file *parse.File, off int, byName bool) *parse.FunctionDecl {
	var best *parse.FunctionDecl
	parse.Walk(file, func(n parse.Node) {
		fd, ok := n.(*parse.FunctionDecl)
		if !ok {
			return
		}
		sp := parse.Span(fd.Span)
		if byName {
			ns := parse.Span(fd.Name.Span)
			if off >= ns.Start && off <= ns.End {
				best = fd
			}
			return
		}
		if off >= sp.Start && off <= sp.End && (best == nil || sp.End-sp.Start < parse.Span(best.Span).End-parse.Span(best.Span).Start) {
			best = fd
		}
	})
	return best
}

func (s *server) callsIn(uri string, pos lspPos) []serveCall {
	out := []serveCall{}
	cu, path, ok := s.unitFor(uri)
	if !ok {
		return out
	}
	r := s.resolveAt(cu, path, pos)
	if r == nil || r.sym.Kind != check.SymFunction {
		return out
	}
	groups := map[string]*serveCall{}
	var order []string
	for _, ref := range s.references(uri, pos, false) {
		rcu, rpath, ok := s.unitFor(ref.URI)
		if !ok {
			continue
		}
		file := unitFile(rcu, rpath)
		if file == nil {
			continue
		}
		li := newLineIndex(s.fileText(rpath))
		fd := functionAt(file, li.posToOffset(ref.Range.Start), false)
		if fd == nil {
			continue
		}
		ns := parse.Span(fd.Name.Span)
		key := ref.URI + ":" + strconv.Itoa(ns.Start)
		g := groups[key]
		if g == nil {
			g = &serveCall{Item: serveCallItem{Name: fd.Name.Name, URI: ref.URI,
				Range: lspRange{li.offsetToPos(ns.Start), li.offsetToPos(ns.End)}}}
			groups[key] = g
			order = append(order, key)
		}
		g.FromRanges = append(g.FromRanges, ref.Range)
	}
	for _, k := range order {
		out = append(out, *groups[k])
	}
	return out
}

func (s *server) callsOut(uri string, pos lspPos) []serveCall {
	out := []serveCall{}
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
	fd := functionAt(file, li.posToOffset(pos), true)
	if fd == nil {
		return out
	}
	groups := map[string]*serveCall{}
	var order []string
	parse.Walk(fd, func(n parse.Node) {
		c, ok := n.(*parse.CallExpr)
		if !ok {
			return
		}
		var name parse.Span
		switch f := c.Func.(type) {
		case *parse.IdentExpr:
			name = parse.Span(f.Span)
		case *parse.MemberExpr:
			name = parse.Span(f.Member.Span)
		default:
			return
		}
		it, ok := s.callItem(cu, callSymbol(cu.cr, c), path)
		if !ok {
			return
		}
		key := it.URI + ":" + strconv.Itoa(li.posToOffset(it.Range.Start)) + it.Name
		g := groups[key]
		if g == nil {
			g = &serveCall{Item: it}
			groups[key] = g
			order = append(order, key)
		}
		g.FromRanges = append(g.FromRanges, lspRange{li.offsetToPos(name.Start), li.offsetToPos(name.End)})
	})
	sort.Strings(order)
	for _, k := range order {
		out = append(out, *groups[k])
	}
	return out
}
