package pkg

// source.go — the source texts of format version 2 (R-12-MULTIFILE-9,
// R-00-VERIFY-5, R-00-VERIFY-6): the writer takes contract clauses, `return e`
// expressions, generic declarations and the non-public declarations they
// name from the unit's source text, and Source() turns an interface back
// into Brava source that the driver parses and checks like any package.

import (
	"regexp"
	"sort"
	"strconv"
	"strings"

	"bravac/check"
	"bravac/diag"
	"bravac/parse"
	"bravac/scan"
)

// Unit is what the writer reads beyond the checked file: the source text of
// each declaration, and the proof layer's pure set of the unit's functions
// (nil when the proof did not run).
type Unit struct {
	// Source gives the name and the bytes of the file that declares n.
	Source    func(n parse.Node) (file string, src []byte, ok bool)
	ProofPure map[*parse.FunctionDecl]bool
}

// LinkageSource marks a function whose interface entry lacks a text a
// consumer reads (no source was given, or a text could not be taken): the
// unit compiles from source, never from its interface.
const LinkageSource = "source"

// writer carries the state of one FromUnit call.
type writer struct {
	cr   *check.CheckResult
	unit *Unit
	toks map[string][]scan.Token
	// hidden: the package's non-public declarations by name
	hidden map[string][]hiddenDecl
	// private: the non-public declarations recorded so far
	private []SourceDecl
	taken   map[parse.Node]bool
	// takenFile: per name, the file of each private declaration recorded
	takenFile map[string]map[string]bool
	// public: the public type and group declarations recorded as text;
	// publicFailed when one could not be taken
	public       []SourceDecl
	publicFailed bool
	// names: the declared name of each type of the unit, for rendering a
	// static value (typeName)
	names map[*check.TypeInfo]string
}

// recordPublicDecl records the public declaration d (a type, subtype or
// group) as source text, with the non-public declarations it names.
func (w *writer) recordPublicDecl(d parse.Node) {
	if w.unit == nil {
		w.publicFailed = true
		return
	}
	lines, origin, ok := w.declLines(d)
	if ok {
		file, _, _ := w.source(d)
		ok = w.closeOver(strings.Join(lines, "\n"), file)
	}
	if !ok {
		w.publicFailed = true
		return
	}
	w.public = append(w.public, SourceDecl{Origin: origin, Lines: lines})
}

// typeName is the name the unit declares ti by, for a type of its own.
func (w *writer) typeName(ti *check.TypeInfo) (string, bool) {
	if w.names == nil {
		w.names = map[*check.TypeInfo]string{}
		if w.cr != nil {
			for _, sym := range w.cr.Symbols {
				if sym != nil && sym.Kind == check.SymType && sym.Type != nil && sym.Name != "" {
					if _, dup := w.names[sym.Type]; !dup {
						w.names[sym.Type] = sym.Name
					}
				}
			}
		}
	}
	n, ok := w.names[ti]
	return n, ok
}

type hiddenDecl struct {
	node parse.Node
	vis  parse.Visibility
}

func newWriter(f *parse.File, cr *check.CheckResult, u *Unit) *writer {
	w := &writer{cr: cr, unit: u, toks: map[string][]scan.Token{},
		hidden: map[string][]hiddenDecl{}, taken: map[parse.Node]bool{},
		takenFile: map[string]map[string]bool{}}
	for _, d := range f.Decls {
		pd, ok := d.(*parse.PackageDecl)
		if !ok {
			continue
		}
		for i, m := range pd.Decls {
			if i >= len(pd.Visibilities) || pd.Visibilities[i] == parse.VisPublic {
				continue
			}
			if n := declName(m); n != "" {
				w.hidden[n] = append(w.hidden[n], hiddenDecl{m, pd.Visibilities[i]})
			}
		}
	}
	return w
}

// declName: the name a declaration introduces, "" for one with none.
func declName(n parse.Node) string {
	switch d := n.(type) {
	case *parse.FunctionDecl:
		return d.Name.Name
	case *parse.TypeDecl:
		return d.Name.Name
	case *parse.SubtypeDecl:
		return d.Name.Name
	case *parse.GroupDecl:
		return d.Name.Name
	case *parse.ClassDecl:
		return d.Name.Name
	case *parse.ContractDecl:
		return d.Name.Name
	case *parse.ConstDecl:
		return d.Name.Name
	case *parse.YieldFunctionDecl:
		return d.Name.Name
	case *parse.UnitDecl:
		return d.Name.Name
	case *parse.ScaleDecl:
		return d.Name.Name
	}
	return ""
}

func (w *writer) source(n parse.Node) (string, []byte, bool) {
	if w.unit == nil || w.unit.Source == nil {
		return "", nil, false
	}
	return w.unit.Source(n)
}

func (w *writer) tokens(file string, src []byte) []scan.Token {
	if t, ok := w.toks[file]; ok {
		return t
	}
	t, _ := scan.Scan(src, file)
	w.toks[file] = t
	return t
}

// exprText: the source text of the expression e of the declaration owner,
// on one line. The parser's span of an expression leaves out parentheses
// around an operand at either end, so the token range is widened to balance
// them. Whitespace inside one line is kept; a line break or a comment
// becomes a space. ok is false when the text cannot be taken (no source, a
// multi-line string).
func (w *writer) exprText(owner parse.Node, e parse.Expr) (string, string, bool) {
	file, src, ok := w.source(owner)
	if !ok || e == nil {
		return "", "", false
	}
	sp := check.UnitWrittenSpan(w.cr, e) // the text as written, its units with it (R-02-UNIT-5)
	toks := w.tokens(file, src)
	lo, hi := -1, -1
	for i := sort.Search(len(toks), func(i int) bool { return toks[i].Span.Start >= sp.Start }); i < len(toks) && toks[i].Span.End <= sp.End; i++ {
		if t := toks[i]; t.Kind == scan.TERM || t.Kind == scan.EOF {
			continue
		}
		if lo < 0 {
			lo = i
		}
		hi = i
	}
	if lo < 0 {
		return "", "", false
	}
	depth, low := 0, 0
	for i := lo; i <= hi; i++ {
		switch toks[i].Kind {
		case scan.LPAREN, scan.LBRACKET:
			depth++
		case scan.RPAREN, scan.RBRACKET:
			depth--
			if depth < low {
				low = depth
			}
		}
	}
	for need := -low; need > 0; need-- {
		k := lo - 1
		for k >= 0 && toks[k].Kind == scan.TERM {
			k--
		}
		if k < 0 || toks[k].Kind != scan.LPAREN {
			return "", "", false
		}
		lo = k
	}
	for open := depth - low; open > 0; open-- {
		k := hi + 1
		for k < len(toks) && toks[k].Kind == scan.TERM {
			k++
		}
		if k >= len(toks) || toks[k].Kind != scan.RPAREN {
			return "", "", false
		}
		hi = k
	}
	var b strings.Builder
	for i := lo; i <= hi; i++ {
		t := toks[i]
		if t.Kind == scan.TERM {
			continue
		}
		if strings.ContainsAny(t.Text, "\n\r") {
			return "", "", false
		}
		if b.Len() > 0 {
			gap := string(src[toks[prevTok(toks, i, lo)].Span.End:t.Span.Start])
			if strings.ContainsAny(gap, "\n#") {
				gap = " "
			}
			b.WriteString(gap)
		}
		b.WriteString(string(src[t.Span.Start:t.Span.End]))
	}
	return b.String(), file, true
}

// prevTok: the index of the token before i in lo..i that is not a TERM.
func prevTok(toks []scan.Token, i, lo int) int {
	k := i - 1
	for k > lo && toks[k].Kind == scan.TERM {
		k--
	}
	return k
}

// declLines: the source lines of the declaration n, from the start of its
// first line, and where it starts ("<file>:<line>"). ok is false when there
// is no source or other text precedes it on its first line.
func (w *writer) declLines(n parse.Node) ([]string, string, bool) {
	file, src, ok := w.source(n)
	if !ok {
		return nil, "", false
	}
	sp := parse.NodeSpan(n)
	if sp.Start < 0 || sp.End > len(src) || sp.Start >= sp.End {
		return nil, "", false
	}
	ls := sp.Start
	for ls > 0 && src[ls-1] != '\n' {
		ls--
	}
	if strings.TrimLeft(string(src[ls:sp.Start]), " \t") != "" {
		return nil, "", false
	}
	line := 1 + strings.Count(string(src[:ls]), "\n")
	text := strings.ReplaceAll(string(src[ls:sp.End]), "\r", "")
	return strings.Split(text, "\n"), file + ":" + strconv.Itoa(line), true
}

// closeOver records the non-public declarations the text names, read from
// file, and those their texts name in turn. ok is false when two recorded
// private declarations of one name come from different files (one source
// file of the reconstruction could not hold both) or one has no text.
func (w *writer) closeOver(text, file string) bool {
	toks, _ := scan.Scan([]byte(text), "")
	for _, t := range toks {
		if t.Kind != scan.IDENT {
			continue
		}
		for _, h := range w.hidden[t.Text] {
			hfile, _, ok := w.source(h.node)
			if !ok {
				return false
			}
			if h.vis == parse.VisPrivate && hfile != file {
				continue // another file's private: not visible here
			}
			if w.taken[h.node] {
				continue
			}
			lines, origin, ok := w.declLines(h.node)
			if !ok {
				return false
			}
			w.taken[h.node] = true
			if w.takenFile[t.Text] == nil {
				w.takenFile[t.Text] = map[string]bool{}
			}
			w.takenFile[t.Text][hfile] = true
			if len(w.takenFile[t.Text]) > 1 && h.vis == parse.VisPrivate {
				return false
			}
			w.private = append(w.private, SourceDecl{Origin: origin, Lines: lines})
			if !w.closeOver(strings.Join(lines, "\n"), hfile) {
				return false
			}
		}
	}
	return true
}

// typeParamRe: a single capital letter as a whole word is a type parameter
// (R-01-IDENT_CASE-13, ruling R50).
var typeParamRe = regexp.MustCompile(`\b[A-Z]\b`)

// isGenericDecl: d has a type parameter in its signature (R-11-TYPEPARAM-3).
func isGenericDecl(d *parse.FunctionDecl) bool {
	for _, p := range d.Params {
		if p.TypeParam != nil || typeParamRe.MatchString(renderTypeExpr(p.Typ)) {
			return true
		}
	}
	for _, r := range d.Returns {
		if typeParamRe.MatchString(renderTypeExpr(r)) {
			return true
		}
	}
	return false
}

// returnExpr: e when d's body is the single statement `return e`.
func returnExpr(d *parse.FunctionDecl) parse.Expr {
	if d.Body == nil || len(d.Body.Stmts) != 1 || len(d.Locals) != 0 {
		return nil
	}
	r, ok := d.Body.Stmts[0].(*parse.ReturnStmt)
	if !ok || len(r.Values) != 1 {
		return nil
	}
	return r.Values[0]
}

// recordTexts fills the format-version-2 texts of fd's entry: its contract
// clauses, its `return e` expression, a generic's declaration, and the
// non-public declarations they name. A text that cannot be taken marks the
// entry LinkageSource.
func (w *writer) recordTexts(d *parse.FunctionDecl, fd *FuncDef) {
	needs := realClause(d.Requires) || realClause(d.Ensures) || returnExpr(d) != nil || isGenericDecl(d)
	if d.Yields {
		fd.Linkage = LinkageSource // the entry has no yield form
		return
	}
	ok := true
	clause := func(c parse.Expr) string {
		if _, isNone := c.(*parse.NoneLit); isNone {
			return "none"
		}
		text, file, good := w.exprText(d, c)
		if !good || !w.closeOver(text, file) {
			ok = false
		}
		return text
	}
	for _, r := range d.Requires {
		fd.Requires = append(fd.Requires, clause(r))
	}
	for _, e := range d.Ensures {
		fd.Ensures = append(fd.Ensures, clause(e))
	}
	switch {
	case isGenericDecl(d) && d.Body != nil && d.IntrinsicName == "" && !d.IsExternal && !d.IsSeparate:
		lines, origin, good := w.declLines(d)
		if good {
			file, _, _ := w.source(d)
			good = w.closeOver(strings.Join(lines, "\n"), file)
		}
		if !good {
			ok = false
		}
		fd.Body, fd.Origin = lines, origin
	case returnExpr(d) != nil:
		fd.Expr = clause(returnExpr(d))
	}
	if strings.Contains(formatFuncSig(*fd), "?") {
		ok = false // a type the entry cannot state
	}
	if needs && !ok {
		fd.Linkage = LinkageSource
	}
	if !ok {
		fd.Requires, fd.Ensures, fd.Expr, fd.Body, fd.Origin = nil, nil, "", nil, ""
	}
}

// Origin maps a block of Source()'s text to the unit's source: the Lines
// lines from line Line (1-based) of the text are the lines from FileLine of
// File.
type Origin struct {
	Line     int
	Lines    int
	File     string
	FileLine int
}

// Source renders the interface as Brava source: the package, its `use`
// clauses, each public function — its signature, its contract, as its body
// `return e` when the entry records `is e`, and a generic's declaration as
// recorded — and the recorded non-public declarations in the private zone.
// A function with neither body nor `is` text has no body: the driver marks
// it as read from an interface (parse.FunctionDecl.Interface). Origins map
// the recorded declarations back to the unit's source.
func (iface *Interface) Source() (string, []Origin) {
	var b strings.Builder
	line := 1
	put := func(s string) {
		b.WriteString(s)
		b.WriteString("\n")
		line++
	}
	var origins []Origin
	block := func(origin string, lines []string) {
		o := Origin{Line: line, Lines: len(lines)}
		if i := strings.LastIndex(origin, ":"); i >= 0 {
			o.File = origin[:i]
			o.FileLine, _ = strconv.Atoi(origin[i+1:])
		}
		origins = append(origins, o)
		for _, l := range lines {
			put(l)
		}
	}
	put("package " + iface.Package + " is")
	for _, u := range iface.Uses {
		put("    use " + u)
	}
	put("public")
	for _, p := range iface.Public {
		block(p.Origin, p.Lines)
	}
	for _, f := range iface.Funcs {
		if len(f.Body) > 0 {
			block(f.Origin, f.Body)
			continue
		}
		put("    function " + formatFuncSig(f))
		for _, r := range f.Requires {
			put("        require " + r)
		}
		for _, e := range f.Ensures {
			put("        ensure " + e)
		}
		if f.Expr != "" {
			put("    is")
			put("        return " + f.Expr)
			put("    end " + quoteIfOp(f.Name))
		}
	}
	for _, c := range iface.Constants {
		if c.Static && c.Literal != "" {
			put("    " + c.Name + ": " + c.Type + " = " + c.Literal)
		}
	}
	if len(iface.Private) > 0 {
		put("private")
		for _, p := range iface.Private {
			block(p.Origin, p.Lines)
		}
	}
	put("end " + lastSegment(iface.Package))
	return b.String(), origins
}

func lastSegment(dotted string) string {
	if i := strings.LastIndex(dotted, "."); i >= 0 {
		return dotted[i+1:]
	}
	return dotted
}

// fileUses: the dotted names of the `use` clauses among the declarations of
// f, in first-seen order.
func fileUses(f *parse.File) []string {
	var out []string
	seen := map[string]bool{}
	add := func(u *parse.UseDecl) {
		parts := make([]string, len(u.Path))
		for i, id := range u.Path {
			parts[i] = id.Name
		}
		n := strings.Join(parts, ".")
		if n != "" && !seen[n] {
			seen[n] = true
			out = append(out, n)
		}
	}
	for _, d := range f.Decls {
		switch n := d.(type) {
		case *parse.UseDecl:
			add(n)
		case *parse.PackageDecl:
			for _, m := range n.Decls {
				if u, ok := m.(*parse.UseDecl); ok {
					add(u)
				}
			}
		}
	}
	return out
}

// checkSource parses iface.Source(): an interface whose texts do not read
// back as Brava is not usable, and every entry is marked LinkageSource.
func checkSource(iface *Interface) {
	text, _ := iface.Source()
	if _, ds := parse.Parse([]byte(text), "<bravai>"); diag.HasErrors(ds) {
		for i := range iface.Funcs {
			if iface.Funcs[i].Linkage == "" {
				iface.Funcs[i].Linkage = LinkageSource
			}
		}
		iface.Private = nil
		iface.Public = nil
		for i := range iface.Constants {
			iface.Constants[i].Literal, iface.Constants[i].Digest = "", ""
		}
	}
}
