package main

// Completion and signature help of the language-server loop
// (docs/spec/design/language_server_design.md section 6.4). Half-typed code is the norm, so
// the context is read from the current text and the scopes from the last
// result that produced a tree, with the cursor mapped between the two.

import (
	"sort"
	"strings"

	"bravac/check"
	"bravac/parse"
	"bravac/scan"
)

// LSP CompletionItemKind numbers.
const (
	ckMethod   = 2
	ckFunction = 3
	ckField    = 5
	ckVariable = 6
	ckClass    = 7
	ckModule   = 9
	ckEnum     = 13
	ckKeyword  = 14
	ckConstant = 21
	ckEnumMem  = 20
	ckStruct   = 22
	ckTypeParm = 25
)

type completionItem struct {
	Label      string `json:"label"`
	Kind       int    `json:"kind"`
	Detail     string `json:"detail,omitempty"`
	InsertText string `json:"insert_text,omitempty"`
}

type paramInfo struct {
	Label string `json:"label"`
}

type signatureInfo struct {
	Label      string      `json:"label"`
	Doc        string      `json:"doc,omitempty"`
	Parameters []paramInfo `json:"parameters"`
}

type signatureReply struct {
	Signatures      []signatureInfo `json:"signatures"`
	ActiveSignature int             `json:"active_signature"`
	ActiveParameter int             `json:"active_parameter"`
}

// cursorView is the last usable result for a document with the cursor
// mapped into the text that result was computed from.
type cursorView struct {
	cu      *checkedUnit
	path    string
	cr      *check.CheckResult
	file    *parse.File
	oldText string
	newText string
	off     int // cursor offset in newText
	oldOff  int // the same place in oldText
}

// mapOffset maps off in the new text to the old one: unchanged before the
// edit, shifted after it, and the start of the edit inside it.
func mapOffset(oldText, newText string, off int) int {
	p := 0
	for p < len(oldText) && p < len(newText) && oldText[p] == newText[p] {
		p++
	}
	q := 0
	for q < len(oldText)-p && q < len(newText)-p && oldText[len(oldText)-1-q] == newText[len(newText)-1-q] {
		q++
	}
	switch {
	case off <= p:
		return off
	case off >= len(newText)-q:
		return off + len(oldText) - len(newText)
	}
	return p
}

func (s *server) viewAt(uri string, pos lspPos) *cursorView {
	cu, path, ok := s.unitFor(uri)
	if !ok {
		return nil
	}
	file := unitFile(cu, path)
	if file == nil {
		return nil
	}
	newText := s.fileText(path)
	oldText, have := cu.texts[pathKey(path)]
	if !have {
		oldText = newText
	}
	off := newLineIndex(newText).posToOffset(pos)
	return &cursorView{cu: cu, path: path, cr: cu.cr, file: file, oldText: oldText, newText: newText,
		off: off, oldOff: mapOffset(oldText, newText, off)}
}

// scopeAt is the innermost scope whose owner spans the cursor.
func (v *cursorView) scopeAt() *check.Scope {
	var best *check.Scope
	bestLen := -1
	for n, sc := range v.cr.Scopes {
		if n == nil || sc == nil {
			continue
		}
		sp := parse.Span(parse.NodeSpan(n))
		if sp.End <= sp.Start || v.oldOff < sp.Start || v.oldOff > sp.End {
			continue
		}
		if !v.inFile(n) {
			continue
		}
		if l := sp.End - sp.Start; bestLen < 0 || l < bestLen {
			best, bestLen = sc, l
		}
	}
	return best
}

// inFile reports whether a scope owner belongs to this document: scope
// owners of the other files of the package would otherwise match by offset.
func (v *cursorView) inFile(n parse.Node) bool {
	found := false
	parse.Walk(v.file, func(m parse.Node) {
		if m == n {
			found = true
		}
	})
	return found
}

// visible lists the symbols a bare name at the cursor can mean, by name.
func (v *cursorView) visible() map[string][]*check.Symbol {
	out := map[string][]*check.Symbol{}
	seen := map[*check.Symbol]bool{}
	var add func(sym *check.Symbol, foreign bool)
	add = func(sym *check.Symbol, foreign bool) {
		if sym == nil || seen[sym] {
			return
		}
		if foreign && sym.Visibility != check.Public {
			return
		}
		if sym.Kind == check.SymVariable && sym.Decl != nil && sym.File == nil {
			if _, isDecl := sym.Decl.(*parse.TypedVarDecl); isDecl && parse.NodeSpan(sym.Decl).Start >= v.oldOff {
				return // declared after the cursor
			}
		}
		seen[sym] = true
		out[sym.Name] = append(out[sym.Name], sym)
		for _, o := range sym.Overloads {
			add(o, foreign)
		}
	}
	for sc := v.scopeAt(); sc != nil; sc = sc.Parent {
		for _, syms := range sc.Symbols {
			for _, sym := range syms {
				add(sym, false)
			}
		}
		for _, imp := range sc.Imports {
			if imp == nil {
				continue
			}
			for _, syms := range imp.Symbols {
				for _, sym := range syms {
					add(sym, true)
				}
			}
		}
	}
	return out
}

func kindOfSymbol(sym *check.Symbol) int {
	switch sym.Kind {
	case check.SymFunction:
		return ckFunction
	case check.SymConstant:
		return ckConstant
	case check.SymType:
		if sym.Type != nil {
			switch sym.Type.Kind {
			case check.TkEnum:
				return ckEnum
			case check.TkClass:
				return ckClass
			}
		}
		return ckStruct
	case check.SymPackage, check.SymGateway:
		return ckModule
	case check.SymField:
		return ckField
	case check.SymTypeParam:
		return ckTypeParm
	case check.SymContract:
		return 8
	case check.SymBuiltin:
		return ckFunction
	}
	return ckVariable
}

// header is the declaration header of a function symbol and its parameter
// texts, read from the declaring file's current text.
func (s *server) header(cu *checkedUnit, sym *check.Symbol, current string) (string, []string, string) {
	fd, ok := sym.Decl.(*parse.FunctionDecl)
	if !ok {
		return "", nil, ""
	}
	rec := s.recordOf(cu, sym, current)
	if rec == nil {
		return "", nil, ""
	}
	text := s.fileText(rec.path)
	sp := parse.Span(parse.NodeSpan(fd))
	end := headerEnd(text, sp.Start)
	if end <= sp.Start || end > len(text) {
		return "", nil, ""
	}
	var params []string
	for _, p := range fd.Params {
		params = append(params, collapse(clip(text, parse.Span(p.Span))))
	}
	return collapse(text[sp.Start:end]), params, docAbove(text, sp.Start)
}

// typeHead reduces a displayed type to the name that identifies it:
// `@Parse.Match` and `Match(T)` both give `Match`.
func typeHead(display string) string {
	d := strings.TrimSpace(strings.TrimPrefix(strings.TrimSpace(display), "@"))
	if i := strings.IndexByte(d, '('); i >= 0 {
		d = d[:i]
	}
	if i := strings.LastIndexByte(d, '.'); i >= 0 {
		d = d[i+1:]
	}
	return d
}

// firstParamHead is the type name a function's first parameter is written
// with, "" when it has none.
func (s *server) firstParamHead(cu *checkedUnit, sym *check.Symbol, current string) string {
	fd, ok := sym.Decl.(*parse.FunctionDecl)
	if !ok || len(fd.Params) == 0 || fd.Params[0].Typ == nil {
		return ""
	}
	rec := s.recordOf(cu, sym, current)
	if rec == nil {
		return ""
	}
	return typeHead(clip(s.fileText(rec.path), parse.Span(parse.NodeSpan(fd.Params[0].Typ))))
}

// nameOfType is the name a value's type is written with: the class or
// generic name it carries, else its display name.
func nameOfType(cr *check.CheckResult, t *check.TypeInfo) string {
	for t != nil && t.Kind == check.TkRef && t.Elem != nil {
		t = t.Elem
	}
	if t == nil {
		return ""
	}
	if t.ClassName != "" {
		return t.ClassName
	}
	if t.GenericName != "" {
		return t.GenericName
	}
	return typeHead(check.DisplayName(cr, t))
}

// isWordName: operators (`&`) are not called with a dot.
func isWordName(n string) bool { return n != "" && isIdentByte(n[0]) }

func isIdentByte(b byte) bool {
	return b == '_' || b >= '0' && b <= '9' || b >= 'a' && b <= 'z' || b >= 'A' && b <= 'Z' || b >= 0x80
}

// dotContext finds `receiver.prefix` ending at the cursor: the receiver
// text and where the typed prefix starts, ok false when the cursor is not
// after a member dot.
func dotContext(text string, off int) (recv string, prefixStart int, ok bool) {
	if off > len(text) {
		off = len(text)
	}
	i := off
	for i > 0 && isIdentByte(text[i-1]) {
		i--
	}
	prefixStart = i
	if i == 0 || text[i-1] != '.' || i >= 2 && text[i-2] == '.' {
		return "", prefixStart, false
	}
	end := i - 1
	j := end
	depth := 0
	for j > 0 {
		c := text[j-1]
		switch {
		case c == ')' || c == ']':
			depth++
		case c == '(' || c == '[':
			if depth == 0 {
				goto done
			}
			depth--
		case depth > 0:
		case isIdentByte(c) || c == '.' || c == '?':
		default:
			goto done
		}
		j--
	}
done:
	r := strings.TrimSpace(text[j:end])
	if r == "" {
		return "", prefixStart, false
	}
	return r, prefixStart, true
}

// receiverType finds what `recv` is: a package, or a value of some type.
func (v *cursorView) receiver(recv string, vis map[string][]*check.Symbol) (pkg *check.Symbol, typ *check.TypeInfo, typeSym *check.Symbol) {
	recv = strings.TrimSuffix(recv, "?")
	simple := true
	for i := 0; i < len(recv); i++ {
		if !isIdentByte(recv[i]) {
			simple = false
		}
	}
	if simple {
		for _, sym := range vis[recv] {
			switch sym.Kind {
			case check.SymPackage:
				return sym, nil, nil
			case check.SymType:
				return nil, nil, sym
			}
			if sym.Type != nil {
				return nil, sym.Type, nil
			}
		}
		return nil, nil, nil
	}
	// an expression: find the same text in the last good tree
	bestDist := -1
	parse.Walk(v.file, func(n parse.Node) {
		e, ok := n.(parse.Expr)
		if !ok {
			return
		}
		sp := parse.Span(parse.NodeSpan(n))
		if clip(v.oldText, sp) != recv {
			return
		}
		t := v.cr.ExprTypes[e]
		if t == nil {
			t = v.cr.TypeOf[n]
		}
		if t == nil {
			return
		}
		d := v.oldOff - sp.End
		if d < 0 {
			d = -d
		}
		if bestDist < 0 || d < bestDist {
			bestDist, typ = d, t
		}
	})
	return nil, typ, nil
}

func (s *server) completion(uri string, pos lspPos) []completionItem {
	out := []completionItem{}
	v := s.viewAt(uri, pos)
	if v == nil || v.cr == nil {
		return out
	}
	vis := v.visible()
	items := map[string]bool{}
	add := func(it completionItem) {
		k := it.Label + "\x00" + it.Detail
		if !items[k] {
			items[k] = true
			out = append(out, it)
		}
	}
	describe := func(sym *check.Symbol) (string, string) {
		if sym.Kind == check.SymFunction {
			if h, _, _ := s.header(v.cu, sym, v.path); h != "" {
				return h, sym.Name + "("
			}
			return "", sym.Name + "("
		}
		if sym.Type != nil {
			return check.DisplayName(v.cr, sym.Type), ""
		}
		return "", ""
	}

	if recv, _, ok := dotContext(v.newText, v.off); ok {
		pkg, typ, typeSym := v.receiver(recv, vis)
		switch {
		case pkg != nil && pkg.Members != nil:
			for _, syms := range pkg.Members.Symbols {
				for _, sym := range syms {
					if sym.Visibility != check.Public {
						continue
					}
					d, ins := describe(sym)
					add(completionItem{Label: sym.Name, Kind: kindOfSymbol(sym), Detail: d, InsertText: ins})
				}
			}
		case typeSym != nil && typeSym.Type != nil:
			for _, n := range typeSym.Type.EnumNames {
				add(completionItem{Label: n, Kind: ckEnumMem})
			}
			for _, c := range typeSym.Type.Cases {
				add(completionItem{Label: c.Name, Kind: ckEnumMem})
			}
		case typ != nil:
			head := nameOfType(v.cr, typ)
			for _, c := range typ.Cases {
				add(completionItem{Label: c.Name, Kind: ckEnumMem})
			}
			for _, syms := range vis {
				for _, sym := range syms {
					if sym.Kind != check.SymFunction || head == "" || !isWordName(sym.Name) {
						continue
					}
					if s.firstParamHead(v.cu, sym, v.path) != head {
						continue
					}
					d, ins := describe(sym)
					add(completionItem{Label: sym.Name, Kind: ckMethod, Detail: d, InsertText: ins})
				}
			}
		}
		sortItems(out)
		return out
	}

	for _, syms := range vis {
		for _, sym := range syms {
			d, _ := describe(sym)
			add(completionItem{Label: sym.Name, Kind: kindOfSymbol(sym), Detail: d})
		}
	}
	for _, k := range scan.Keywords() {
		add(completionItem{Label: k, Kind: ckKeyword})
	}
	sortItems(out)
	return out
}

func sortItems(items []completionItem) {
	sort.SliceStable(items, func(i, j int) bool { return items[i].Label < items[j].Label })
}

// callContext finds the call the cursor is inside: its callee name, the
// receiver text for `x.f(`, the qualifier for `P.f(`, the index of the
// argument under the cursor and the name when that argument is `name = ...`.
type callCtx struct {
	name     string
	receiver string
	arg      int
	namedArg string
}

func callContext(text string, off int) (callCtx, bool) {
	if off > len(text) {
		off = len(text)
	}
	depth := 0
	commas := 0
	for i := off; i > 0; i-- {
		c := text[i-1]
		switch c {
		case ')', ']':
			depth++
		case '[':
			if depth > 0 {
				depth--
			}
		case ',':
			if depth == 0 {
				commas++
			}
		case '\n':
			// a call may span lines; keep scanning
		case '(':
			if depth > 0 {
				depth--
				continue
			}
			j := i - 1
			for j > 0 && text[j-1] == ' ' {
				j--
			}
			k := j
			for k > 0 && isIdentByte(text[k-1]) {
				k--
			}
			if k == j {
				return callCtx{}, false
			}
			cc := callCtx{name: text[k:j], arg: commas}
			if k > 0 && text[k-1] == '.' && !(k > 1 && text[k-2] == '.') {
				if recv, _, ok := dotContext(text, k); ok {
					cc.receiver = recv
				} else if r, _, ok2 := dotContext(text[:k]+"x", k); ok2 {
					cc.receiver = r
				}
			}
			// `name = value` under the cursor
			segStart := i
			for p := i; p < off; p++ {
				if text[p] == ',' {
					segStart = p + 1
				}
			}
			seg := strings.TrimLeft(text[segStart:off], " \t\r\n")
			n := 0
			for n < len(seg) && isIdentByte(seg[n]) {
				n++
			}
			rest := strings.TrimLeft(seg[n:], " \t")
			if n > 0 && strings.HasPrefix(rest, "=") && !strings.HasPrefix(rest, "==") {
				cc.namedArg = seg[:n]
			}
			return cc, true
		}
	}
	return callCtx{}, false
}

func (s *server) signature(uri string, pos lspPos) *signatureReply {
	v := s.viewAt(uri, pos)
	if v == nil || v.cr == nil {
		return nil
	}
	cc, ok := callContext(v.newText, v.off)
	if !ok {
		return nil
	}
	vis := v.visible()
	var cands []*check.Symbol
	method := false
	if cc.receiver != "" {
		pkg, typ, _ := v.receiver(cc.receiver, vis)
		switch {
		case pkg != nil && pkg.Members != nil:
			for _, sym := range pkg.Members.Symbols[cc.name] {
				if sym.Visibility == check.Public {
					cands = append(cands, append([]*check.Symbol{sym}, sym.Overloads...)...)
				}
			}
		default:
			head := ""
			if typ != nil {
				head = nameOfType(v.cr, typ)
			}
			for _, sym := range vis[cc.name] {
				if sym.Kind == check.SymFunction && (head == "" || s.firstParamHead(v.cu, sym, v.path) == head) {
					cands = append(cands, sym)
				}
			}
			method = true
		}
	} else {
		for _, sym := range vis[cc.name] {
			if sym.Kind == check.SymFunction {
				cands = append(cands, sym)
			}
		}
	}
	if len(cands) == 0 {
		return nil
	}
	sort.SliceStable(cands, func(i, j int) bool {
		a, b := cands[i].Decl, cands[j].Decl
		if a == nil || b == nil {
			return false
		}
		return parse.NodeSpan(a).Start < parse.NodeSpan(b).Start
	})
	reply := &signatureReply{}
	arg := cc.arg
	if method {
		arg++ // the receiver is the first argument
	}
	best := -1
	for _, sym := range cands {
		label, params, doc := s.header(v.cu, sym, v.path)
		if label == "" {
			continue
		}
		info := signatureInfo{Label: label, Doc: doc, Parameters: []paramInfo{}}
		for _, p := range params {
			info.Parameters = append(info.Parameters, paramInfo{Label: p})
		}
		idx := len(reply.Signatures)
		reply.Signatures = append(reply.Signatures, info)
		if best < 0 {
			if cc.namedArg != "" {
				for _, p := range params {
					if strings.HasPrefix(p, cc.namedArg+":") {
						best = idx
					}
				}
			} else if arg < len(params) {
				best = idx
			}
		}
	}
	if len(reply.Signatures) == 0 {
		return nil
	}
	if best < 0 {
		best = 0
	}
	reply.ActiveSignature = best
	reply.ActiveParameter = arg
	if cc.namedArg != "" {
		for i, p := range reply.Signatures[best].Parameters {
			if strings.HasPrefix(p.Label, cc.namedArg+":") {
				reply.ActiveParameter = i
			}
		}
	}
	return reply
}
