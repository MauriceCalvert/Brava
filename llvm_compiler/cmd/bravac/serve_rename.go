package main

// Rename and quick fixes of the language-server loop
// (docs/spec/design/language_server_design.md section 6.5).

import (
	"fmt"
	"path/filepath"
	"regexp"
	"sort"
	"strings"
	"unicode"

	"bravac/check"
	"bravac/diag"
	"bravac/parse"
	"bravac/scan"
)

type serveEdit struct {
	Range   lspRange `json:"range"`
	NewText string   `json:"new_text"`
}

// serveFileEdits is one file's edits; the edits of a reply are a list of
// these, sorted by uri, so brava_ls need not iterate a JSON object.
type serveFileEdits struct {
	URI   string      `json:"uri"`
	Edits []serveEdit `json:"edits"`
}

func fileEdits(m map[string][]serveEdit) []serveFileEdits {
	out := []serveFileEdits{}
	for u, es := range m {
		out = append(out, serveFileEdits{u, es})
	}
	sort.Slice(out, func(i, j int) bool { return out[i].URI < out[j].URI })
	return out
}

type serveAction struct {
	Title string           `json:"title"`
	Kind  string           `json:"kind"`
	Code  string           `json:"code,omitempty"`
	Files []serveFileEdits `json:"files"`
}

var identRE = regexp.MustCompile(`^[A-Za-z][A-Za-z0-9_]*$`)

// nameCategory is the case shape of a name: a rename keeps it, so a type
// stays MixedCase, a value stays lowercase, a constant stays UPPER_CASE.
func nameCategory(n string) string {
	if n == "" {
		return ""
	}
	r := rune(n[0])
	if !unicode.IsUpper(r) {
		return "lower"
	}
	if strings.ToUpper(n) == n && len(n) > 1 {
		return "upper"
	}
	return "mixed"
}

// checkNewName reports why newName cannot replace oldName, "" when it can.
func checkNewName(oldName, newName string) string {
	if !identRE.MatchString(newName) {
		return fmt.Sprintf("%q is not a valid identifier", newName)
	}
	if newName == oldName {
		return "the new name is the old name"
	}
	for _, k := range scan.Keywords() {
		if k == newName {
			return fmt.Sprintf("%q is a keyword", newName)
		}
	}
	o, n := nameCategory(oldName), nameCategory(newName)
	// "Ab" reads as mixed, "A" alone as a type or constant: accept either
	if o != n && !(o != "lower" && n != "lower" && (len(oldName) == 1 || len(newName) == 1)) {
		want := map[string]string{"lower": "a lowercase name", "mixed": "a MixedCase name", "upper": "an UPPER_CASE name"}[o]
		return fmt.Sprintf("%q is %s; the new name must be %s too", oldName, want, want)
	}
	return ""
}

// renameTarget resolves the symbol to rename at pos, with the refusal when
// there is none or it is not renameable.
func (s *server) renameTarget(uri string, pos lspPos) (*resolved, *checkedUnit, string, string) {
	cu, path, ok := s.unitFor(uri)
	if !ok {
		return nil, nil, "", "nothing to rename here"
	}
	r := s.resolveAt(cu, path, pos)
	if r == nil {
		return nil, nil, "", "nothing to rename here"
	}
	if r.sym.Decl == nil {
		return nil, nil, "", fmt.Sprintf("%q is built in and cannot be renamed", r.sym.Name)
	}
	if _, ok := nameSpan(r.sym); !ok {
		return nil, nil, "", fmt.Sprintf("%q cannot be renamed", r.sym.Name)
	}
	rec := s.recordOf(cu, r.sym, path)
	if rec == nil {
		return nil, nil, "", fmt.Sprintf("the declaration of %q was not found", r.sym.Name)
	}
	if s.isCore(rec.path) {
		return nil, nil, "", fmt.Sprintf("%q belongs to Core and cannot be renamed", r.sym.Name)
	}
	if r.span.End-r.span.Start != len(r.sym.Name) && clip(r.text, r.span) != r.sym.Name {
		return nil, nil, "", "put the cursor on the name"
	}
	return r, cu, rec.path, ""
}

func (s *server) prepareRename(reply *serveReply, uri string, pos lspPos) {
	r, _, _, why := s.renameTarget(uri, pos)
	if r == nil {
		reply.Error = why
		return
	}
	rng := lspRange{Start: r.li.offsetToPos(r.span.Start), End: r.li.offsetToPos(r.span.End)}
	reply.OK, reply.Found, reply.Range, reply.Placeholder = true, boolPtr(true), &rng, r.sym.Name
}

func boolPtr(b bool) *bool { return &b }

var endLabelRE = regexp.MustCompile(`(?s)\bend[ \t]+([A-Za-z][A-Za-z0-9_]*)[ \t]*$`)

// endLabelEdit finds the `end name` that closes the declaration of sym.
func (s *server) endLabelEdit(cu *checkedUnit, sym *check.Symbol, current string) (string, serveEdit, bool) {
	switch sym.Decl.(type) {
	case *parse.FunctionDecl, *parse.ClassDecl, *parse.GroupDecl, *parse.ContractDecl, *parse.PackageDecl:
	default:
		return "", serveEdit{}, false
	}
	rec := s.recordOf(cu, sym, current)
	if rec == nil {
		return "", serveEdit{}, false
	}
	text := s.fileText(rec.path)
	sp := parse.Span(parse.NodeSpan(sym.Decl))
	if sp.Start < 0 || sp.End > len(text) || sp.End <= sp.Start {
		return "", serveEdit{}, false
	}
	body := text[sp.Start:sp.End]
	m := endLabelRE.FindStringSubmatchIndex(body)
	if m == nil || body[m[2]:m[3]] != sym.Name {
		return "", serveEdit{}, false
	}
	li := newLineIndex(text)
	a, b := sp.Start+m[2], sp.Start+m[3]
	return s.uriFor(rec.path), serveEdit{Range: lspRange{li.offsetToPos(a), li.offsetToPos(b)}}, true
}

func errorCounts(cu *checkedUnit) map[string]int {
	out := map[string]int{}
	for f, ds := range cu.diags {
		for _, d := range ds {
			if d.Severity == diag.Error {
				out[f+"\x00"+d.Code]++
			}
		}
	}
	return out
}

func applyEdits(text string, edits []serveEdit) string {
	li := newLineIndex(text)
	type span struct {
		a, b int
		t    string
	}
	var sp []span
	for _, e := range edits {
		sp = append(sp, span{li.posToOffset(e.Range.Start), li.posToOffset(e.Range.End), e.NewText})
	}
	sort.Slice(sp, func(i, j int) bool { return sp[i].a > sp[j].a })
	for _, e := range sp {
		text = text[:e.a] + e.t + text[e.b:]
	}
	return text
}

// trial applies edits to the overlay, re-checks the units they touch and
// reports a new error; the overlay and the caches are restored afterwards.
func (s *server) trial(edits map[string][]serveEdit) string {
	type saved struct {
		uri  string
		prev *serveDoc
		path string
	}
	var restore []saved
	units := map[string]*checkedUnit{}
	good := map[string]*checkedUnit{}
	for k, v := range s.units {
		units[k] = v
	}
	for k, v := range s.good {
		good[k] = v
	}
	defer func() {
		for _, r := range restore {
			if r.prev != nil {
				s.ov.set(r.prev.uri, r.prev.version, r.prev.text)
			} else {
				s.ov.remove(r.uri)
			}
			s.invalidate(r.path)
		}
		s.units, s.good = units, good
	}()

	uris := make([]string, 0, len(edits))
	for u := range edits {
		uris = append(uris, u)
	}
	sort.Strings(uris)
	before := map[*checkedUnit]map[string]int{}
	for _, u := range uris {
		path, ok := uriToPath(u)
		if !ok {
			return "cannot edit " + u
		}
		cu := s.units[pathKey(path)]
		if cu == nil {
			cu = s.checkDoc(path)
		}
		if _, seen := before[cu]; !seen {
			before[cu] = errorCounts(cu)
		}
	}
	for _, u := range uris {
		path, _ := uriToPath(u)
		b, err := s.ov.readSource(path)
		if err != nil {
			return "cannot read " + path
		}
		prev := s.ov.get(u)
		var cp *serveDoc
		version := int64(0)
		if prev != nil {
			c := *prev
			cp, version = &c, prev.version
		}
		restore = append(restore, saved{u, cp, path})
		s.ov.set(u, version, applyEdits(string(b), edits[u]))
		s.invalidate(path)
	}
	checked := map[string]bool{}
	for _, u := range uris {
		path, _ := uriToPath(u)
		if checked[pathKey(path)] {
			continue
		}
		cu := s.checkDoc(path)
		for _, f := range cu.files {
			checked[pathKey(f)] = true
		}
		old := map[string]int{}
		for b, counts := range before {
			for _, f := range b.files {
				if pathKey(f) == pathKey(path) {
					old = counts
				}
			}
		}
		for f, ds := range cu.diags {
			for _, d := range ds {
				if d.Severity != diag.Error {
					continue
				}
				key := f + "\x00" + d.Code
				if errorCounts(cu)[key] > old[key] {
					li := newLineIndex(s.fileText(d.File))
					return fmt.Sprintf("it would cause %s in %s:%d: %s", d.Code, filepath.Base(d.File), li.offsetToPos(d.Span.Start).Line+1, d.Message)
				}
			}
		}
	}
	return ""
}

func (s *server) rename(reply *serveReply, uri string, pos lspPos, newName string) {
	r, cu, _, why := s.renameTarget(uri, pos)
	if r == nil {
		reply.Error = why
		return
	}
	if bad := checkNewName(r.sym.Name, newName); bad != "" {
		reply.Error = bad
		return
	}
	edits := map[string][]serveEdit{}
	seen := map[string]bool{}
	add := func(u string, e serveEdit) {
		k := fmt.Sprint(u, e.Range)
		if !seen[k] {
			seen[k] = true
			e.NewText = newName
			edits[u] = append(edits[u], e)
		}
	}
	for _, loc := range s.references(uri, pos, true) {
		add(loc.URI, serveEdit{Range: loc.Range})
	}
	if u, e, ok := s.endLabelEdit(cu, r.sym, r.path); ok {
		add(u, e)
	}
	if len(edits) == 0 {
		reply.Error = "no references found"
		return
	}
	if why := s.trial(edits); why != "" {
		reply.Error = "rename to " + newName + " refused: " + why
		return
	}
	reply.OK = true
	reply.Files = fileEdits(edits)
}

// --- quick fixes -----------------------------------------------------------

var useLineRE = regexp.MustCompile(`^([ \t]*)use[ \t]+([A-Za-z][A-Za-z0-9_.]*)[ \t]*$`)
var packageHeadRE = regexp.MustCompile(`^[ \t]*(package|gateway)\b.*\bis[ \t]*$`)

// useInsertion builds the edit that adds `use pkg` to text, in sorted
// position among the file's use lines.
func useInsertion(text, pkg string) (serveEdit, bool) {
	lines := strings.Split(text, "\n")
	type use struct {
		line   int
		indent string
		name   string
	}
	var uses []use
	for i, l := range lines {
		if m := useLineRE.FindStringSubmatch(strings.TrimRight(l, "\r")); m != nil {
			if m[2] == pkg {
				return serveEdit{}, false
			}
			uses = append(uses, use{i, m[1], m[2]})
		}
	}
	at := func(line int, text string) serveEdit {
		p := lspPos{Line: line, Character: 0}
		return serveEdit{Range: lspRange{p, p}, NewText: text}
	}
	nl := "\n"
	if strings.Contains(text, "\r\n") {
		nl = "\r\n"
	}
	if len(uses) > 0 {
		for _, u := range uses {
			if u.name > pkg {
				return at(u.line, u.indent+"use "+pkg+nl), true
			}
		}
		last := uses[len(uses)-1]
		return at(last.line+1, last.indent+"use "+pkg+nl), true
	}
	for i, l := range lines {
		if packageHeadRE.MatchString(strings.TrimRight(l, "\r")) {
			return at(i+1, "    use "+pkg+nl+nl), true
		}
	}
	for i, l := range lines {
		t := strings.TrimSpace(l)
		if t != "" && !strings.HasPrefix(t, "#") {
			return at(i, "use "+pkg+nl+nl), true
		}
	}
	return at(len(lines)-1, "use "+pkg+nl), true
}

func rangesTouch(a, b lspRange) bool {
	before := func(x, y lspPos) bool {
		return x.Line < y.Line || x.Line == y.Line && x.Character <= y.Character
	}
	return before(a.Start, b.End) && before(b.Start, a.End)
}

func (s *server) actions(uri string, want lspRange) []serveAction {
	out := []serveAction{}
	path, ok := uriToPath(uri)
	if !ok {
		return out
	}
	cu := s.units[pathKey(path)]
	if cu == nil {
		return out
	}
	text := s.fileText(path)
	li := newLineIndex(text)
	done := map[string]bool{}
	for _, d := range cu.diags[pathKey(path)] {
		if d.AddUse == "" || done[d.AddUse] {
			continue
		}
		r := lspRange{li.offsetToPos(d.Span.Start), li.offsetToPos(d.Span.End)}
		if !rangesTouch(r, want) {
			continue
		}
		e, ok := useInsertion(text, d.AddUse)
		if !ok {
			continue
		}
		done[d.AddUse] = true
		out = append(out, serveAction{
			Title: "Add `use " + d.AddUse + "`",
			Kind:  "quickfix",
			Code:  d.Code,
			Files: []serveFileEdits{{uri, []serveEdit{e}}},
		})
	}
	return out
}
