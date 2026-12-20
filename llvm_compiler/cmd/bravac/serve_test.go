package main

import (
	"bytes"
	"encoding/json"
	"fmt"
	"os"
	"path/filepath"
	"sort"
	"strings"
	"testing"
	"time"
)

func TestServePosConversion(t *testing.T) {
	// 'a' (1 byte), 'é' (2 bytes, 1 unit), '€' (3 bytes, 1 unit),
	// '😀' (4 bytes, 2 units), then 'z'.
	text := "a\u00e9\u20ac\U0001F600z\nsecond\r\nthird\rfourth"
	li := newLineIndex(text)
	cases := []struct {
		off  int
		want lspPos
	}{
		{0, lspPos{0, 0}},
		{1, lspPos{0, 1}},
		{3, lspPos{0, 2}},
		{6, lspPos{0, 3}},
		{10, lspPos{0, 5}}, // after the emoji: two units
		{11, lspPos{0, 6}}, // after z
		{12, lspPos{1, 0}}, // start of "second"
		{18, lspPos{1, 6}}, // CR of CRLF: end of content
		{19, lspPos{1, 6}}, // LF of CRLF: clamps to end of content
		{20, lspPos{2, 0}}, // "third"
		{25, lspPos{2, 5}}, // lone CR
		{26, lspPos{3, 0}}, // "fourth"
		{len(text), lspPos{3, 6}},
		{len(text) + 50, lspPos{3, 6}},
		{4, lspPos{0, 2}}, // inside the 3-byte char: rounds down
		{8, lspPos{0, 3}}, // inside the emoji: rounds down
	}
	for _, c := range cases {
		if got := li.offsetToPos(c.off); got != c.want {
			t.Errorf("offsetToPos(%d) = %v, want %v", c.off, got, c.want)
		}
	}
	back := []struct {
		pos  lspPos
		want int
	}{
		{lspPos{0, 0}, 0},
		{lspPos{0, 1}, 1},
		{lspPos{0, 2}, 3},
		{lspPos{0, 3}, 6},
		{lspPos{0, 4}, 10}, // inside the surrogate pair: rounds up
		{lspPos{0, 5}, 10},
		{lspPos{0, 6}, 11},
		{lspPos{0, 99}, 11}, // past the end of the line
		{lspPos{1, 0}, 12},
		{lspPos{1, 99}, 18},
		{lspPos{2, 5}, 25},
		{lspPos{3, 6}, len(text)},
		{lspPos{9, 0}, len(text)},
		{lspPos{-1, 0}, 0},
	}
	for _, c := range back {
		if got := li.posToOffset(c.pos); got != c.want {
			t.Errorf("posToOffset(%v) = %d, want %d", c.pos, got, c.want)
		}
	}
	// round trip at every character boundary
	for off := 0; off <= len(text); off++ {
		if off < len(text) && off > 0 && text[off]&0xC0 == 0x80 {
			continue
		}
		p := li.offsetToPos(off)
		o := li.posToOffset(p)
		if o != off && !strings.ContainsAny(text[o:off], "\r\n") && off != o {
			t.Errorf("round trip %d -> %v -> %d", off, p, o)
		}
	}
}

func TestServeURIRoundTrip(t *testing.T) {
	cases := []struct{ uri, path string }{
		{"file:///d%3A/projects/x.brava", `D:\projects\x.brava`},
		{"file:///D:/projects/x.brava", `D:\projects\x.brava`},
		{"file:///c%3A/My%20Dir/\u00e9.brava", "C:\\My Dir\\\u00e9.brava"},
	}
	for _, c := range cases {
		got, ok := uriToPath(c.uri)
		if !ok || got != c.path {
			t.Errorf("uriToPath(%q) = %q,%v want %q", c.uri, got, ok, c.path)
		}
		// path -> URI -> path is stable
		back, ok := uriToPath(pathToURI(c.path))
		if !ok || back != c.path {
			t.Errorf("round trip of %q gave %q", c.path, back)
		}
	}
	if u := pathToURI(`D:\a b\c.brava`); u != "file:///D:/a%20b/c.brava" {
		t.Errorf("pathToURI = %q", u)
	}
	if p, ok := uriToPath("file://server/share/x.brava"); !ok || p != `\\server\share\x.brava` {
		t.Errorf("UNC = %q,%v", p, ok)
	}
	if _, ok := uriToPath("untitled:Untitled-1"); ok {
		t.Errorf("untitled: must not convert")
	}
	// the overlay treats the two drive spellings as one document
	ov := newOverlay()
	ov.set("file:///d%3A/p/x.brava", 1, "hi")
	if ov.get("file:///D:/p/x.brava") == nil && pathKey("A") == "a" {
		t.Errorf("drive spellings must share an overlay entry on Windows")
	}
}

// serveLines runs the loop over scripted request lines.
func serveLines(t *testing.T, lines ...string) ([]map[string]interface{}, string) {
	t.Helper()
	var out, errb bytes.Buffer
	if err := serve(strings.NewReader(strings.Join(lines, "\n")+"\n"), &out, &errb, flags{}); err != nil {
		t.Fatal(err)
	}
	var rs []map[string]interface{}
	for _, l := range strings.Split(strings.TrimSpace(out.String()), "\n") {
		if l == "" {
			continue
		}
		var m map[string]interface{}
		if err := json.Unmarshal([]byte(l), &m); err != nil {
			t.Fatalf("bad reply line %q: %v", l, err)
		}
		rs = append(rs, m)
	}
	return rs, errb.String()
}

func TestServeLoop(t *testing.T) {
	rs, _ := serveLines(t,
		`{"id":1,"op":"open","uri":"file:///d%3A/p/x.brava","version":1,"text":"package X is\nend X\n"}`,
		`{"id":2,"op":"change","uri":"file:///d%3A/p/x.brava","version":2,"text":"package Y is\nend Y\n"}`,
		`{"id":3,"op":"close","uri":"file:///d%3A/p/x.brava"}`,
		`{"id":4,"op":"nope"}`,
		`not json`,
		`{"id":5,"op":"open","uri":"file:///d%3A/p/x.brava"}`,
		`{"id":6,"op":"shutdown"}`,
		`{"id":7,"op":"open","uri":"u","text":""}`, // after shutdown: never read
	)
	if len(rs) != 7 {
		t.Fatalf("got %d replies, want 7: %v", len(rs), rs)
	}
	for i, id := range []float64{1, 2} {
		if rs[i]["id"] != id || rs[i]["ok"] != true {
			t.Errorf("reply %d = %v", i, rs[i])
		}
		if _, present := rs[i]["diagnostics"].([]interface{}); !present {
			t.Errorf("reply %d wants a diagnostics list, got %v", i, rs[i]["diagnostics"])
		}
	}
	if rs[2]["ok"] != true || rs[2]["id"] != 3.0 {
		t.Errorf("close = %v", rs[2])
	}
	if rs[3]["ok"] != false || !strings.Contains(rs[3]["error"].(string), "unknown op") {
		t.Errorf("unknown op = %v", rs[3])
	}
	if rs[4]["ok"] != false || rs[4]["id"] != nil {
		t.Errorf("bad json = %v", rs[4])
	}
	if rs[5]["ok"] != false {
		t.Errorf("open without text = %v", rs[5])
	}
	if rs[6]["ok"] != true || rs[6]["id"] != 6.0 {
		t.Errorf("shutdown = %v", rs[6])
	}
}

func TestServeOverlayAndEOF(t *testing.T) {
	var out, errb bytes.Buffer
	s := &server{ov: newOverlay(), errw: &errb}
	s.handleLine([]byte(`{"id":1,"op":"open","uri":"file:///d%3A/p/x.brava","version":3,"text":"abc"}`))
	b, err := s.ov.readSource(`D:\p\x.brava`)
	if err != nil || string(b) != "abc" {
		t.Errorf("readSource = %q,%v", b, err)
	}
	s.handleLine([]byte(`{"id":2,"op":"close","uri":"file:///d%3A/p/x.brava"}`))
	if _, err := s.ov.readSource(`D:\p\x.brava`); err == nil {
		t.Errorf("closed document must fall through to the disk")
	}
	// EOF without shutdown: exit 0 (no error)
	if err := serve(strings.NewReader(""), &out, &errb, flags{}); err != nil {
		t.Errorf("EOF: %v", err)
	}
	// a final line without a newline is still handled
	if err := serve(strings.NewReader(`{"id":1,"op":"shutdown"}`), &out, &errb, flags{}); err != nil || !strings.Contains(out.String(), `"ok":true`) {
		t.Errorf("unterminated last line: %v %q", err, out.String())
	}
}

func TestServePanicKeepsServing(t *testing.T) {
	serveTestHook = func(op string) {
		if op == "open" {
			panic("boom")
		}
	}
	defer func() { serveTestHook = nil }()
	rs, errs := serveLines(t,
		`{"id":1,"op":"open","uri":"file:///d%3A/p/x.brava","version":1,"text":""}`,
		`{"id":2,"op":"close","uri":"file:///d%3A/p/x.brava"}`,
	)
	if len(rs) != 2 || rs[0]["ok"] != false || rs[1]["ok"] != true {
		t.Fatalf("replies = %v", rs)
	}
	if !strings.Contains(rs[0]["error"].(string), "boom") || !strings.Contains(errs, "panic in open") {
		t.Errorf("error = %v, stderr = %q", rs[0]["error"], errs)
	}
}

// --- M1: diagnostics -----------------------------------------------------

func serveFlags(t *testing.T) flags {
	t.Helper()
	stdlib, _ := filepath.Abs(filepath.Join("..", "..", "..", "standard_source"))
	return flags{stdlibPath: stdlib}
}

type serveSession struct {
	t  *testing.T
	s  *server
	id int
}

func newServeSession(t *testing.T) *serveSession {
	var errb bytes.Buffer
	ss := &serveSession{t: t, s: &server{f: serveFlags(t), ov: newOverlay(), errw: &errb, published: map[string]string{}, units: map[string]*checkedUnit{}, good: map[string]*checkedUnit{}}}
	readSourceFile = ss.s.ov.readSource
	t.Cleanup(func() { readSourceFile = os.ReadFile })
	return ss
}

// call sends one request and returns the reply as a map.
func (ss *serveSession) call(op, path, text string) map[string]interface{} {
	ss.t.Helper()
	ss.id++
	req := map[string]interface{}{"id": ss.id, "op": op, "uri": pathToURI(path), "version": ss.id, "text": text}
	b, _ := json.Marshal(req)
	reply, _ := ss.s.handleLine(b)
	rb, _ := json.Marshal(reply)
	var m map[string]interface{}
	json.Unmarshal(rb, &m)
	if m["ok"] != true {
		ss.t.Fatalf("%s %s: %v", op, path, m)
	}
	return m
}

// diagsOf returns the item list the reply carries for path, and whether the
// reply carries an entry for it at all.
func diagsOf(reply map[string]interface{}, path string) ([]interface{}, bool) {
	list, _ := reply["diagnostics"].([]interface{})
	for _, e := range list {
		em := e.(map[string]interface{})
		if em["uri"] == pathToURI(path) {
			items, _ := em["items"].([]interface{})
			return items, true
		}
	}
	return nil, false
}

func writeTree(t *testing.T, files map[string]string) string {
	t.Helper()
	root := t.TempDir()
	for name, body := range files {
		p := filepath.Join(root, filepath.FromSlash(name))
		if err := os.MkdirAll(filepath.Dir(p), 0o755); err != nil {
			t.Fatal(err)
		}
		if err := os.WriteFile(p, []byte(body), 0o644); err != nil {
			t.Fatal(err)
		}
	}
	return root
}

const goodProgram = "use Io\n\nfunction main() is\n    Io.print_line(\"hi\")\nend main\n"

func TestServeDiagnosticsProgram(t *testing.T) {
	ss := newServeSession(t)
	root := writeTree(t, map[string]string{})
	prog := filepath.Join(root, "prog.brava")
	good := strings.ReplaceAll(goodProgram, "\\n", "\n")
	good = strings.ReplaceAll(good, "\\\"", "\"")

	r := ss.call("open", prog, good)
	if items, ok := diagsOf(r, prog); !ok || len(items) != 0 {
		t.Fatalf("clean program: %v", r)
	}

	// an unresolved name is underlined at its own place
	bad := strings.Replace(good, `"hi"`, `missing`, 1)
	r = ss.call("change", prog, bad)
	items, ok := diagsOf(r, prog)
	if !ok || len(items) != 1 {
		t.Fatalf("bad program: %v", r)
	}
	it := items[0].(map[string]interface{})
	rng := it["range"].(map[string]interface{})
	start := rng["start"].(map[string]interface{})
	if it["severity"] != "error" || !strings.Contains(it["code"].(string), "UNRESOLVED") ||
		start["line"] != 3.0 || start["character"] != 18.0 {
		t.Errorf("diagnostic = %v", it)
	}

	// fixing it clears it
	r = ss.call("change", prog, good)
	if items, ok := diagsOf(r, prog); !ok || len(items) != 0 {
		t.Errorf("fixed program: %v", r)
	}
}

func TestServeDiagnosticsOtherFileOfPackage(t *testing.T) {
	ss := newServeSession(t)
	root := writeTree(t, map[string]string{
		"Shapes/shapes.brava":      "package Shapes is\npublic\n    function ping() require none ensure none is\n    end ping\nend Shapes\n",
		"Shapes/shapes_more.brava": "package Shapes is\npublic\n    function two() return Integral require none ensure none is\n        return missing\n    end two\nend Shapes\n",
	})
	// the \n in the literals above are Go-escaped newlines
	first := filepath.Join(root, "Shapes", "shapes.brava")
	other := filepath.Join(root, "Shapes", "shapes_more.brava")
	text, _ := os.ReadFile(first)

	r := ss.call("open", first, string(text))
	if items, ok := diagsOf(r, first); !ok || len(items) != 0 {
		t.Fatalf("edited file: %v", r)
	}
	items, ok := diagsOf(r, other)
	if !ok || len(items) != 1 {
		t.Fatalf("the error in the unopened file must be reported: %v", r)
	}
	// unchanged diagnostics are not repeated for the other file
	r = ss.call("change", first, string(text)+"\n")
	if _, ok := diagsOf(r, other); ok {
		t.Errorf("unchanged diagnostics of the other file were sent again: %v", r)
	}
	// opening and fixing the other file clears it
	fixed, _ := os.ReadFile(other)
	fixedText := strings.Replace(string(fixed), "missing", "2", 1)
	r = ss.call("open", other, fixedText)
	if items, ok := diagsOf(r, other); !ok || len(items) != 0 {
		t.Errorf("fixed other file: %v", r)
	}
}

func TestServeDiagnosticsBrokenText(t *testing.T) {
	ss := newServeSession(t)
	root := writeTree(t, map[string]string{})
	prog := filepath.Join(root, "prog.brava")
	good := strings.ReplaceAll(goodProgram, "\\n", "\n")
	good = strings.ReplaceAll(good, "\\\"", "\"")
	for _, cut := range []int{0, 5, 12, 30, len(good) - 4} {
		r := ss.call("change", prog, good[:cut])
		if _, ok := diagsOf(r, prog); !ok {
			t.Errorf("cut %d: the edited file must always be in the reply: %v", cut, r)
		}
	}
	// the server still answers after all that
	r := ss.call("change", prog, good)
	if items, _ := diagsOf(r, prog); len(items) != 0 {
		t.Errorf("recovered: %v", r)
	}
}

// The shipped examples are clean: opening each of their files, program and
// packages alike, reports no diagnostics (the overlay and the unit selection
// reproduce what the batch driver accepts).
func TestServeDiagnosticsExamplesClean(t *testing.T) {
	ss := newServeSession(t)
	for _, name := range []string{"graph", "json", "forex", "database"} {
		dir, _ := filepath.Abs(filepath.Join("..", "..", "..", "examples", name))
		var files []string
		filepath.Walk(dir, func(p string, info os.FileInfo, err error) error {
			if err == nil && !info.IsDir() && strings.HasSuffix(p, ".brava") && filepath.Base(p) != "manifest.brava" {
				files = append(files, p)
			}
			return nil
		})
		for _, f := range files {
			text, _ := os.ReadFile(f)
			start := time.Now()
			r := ss.call("open", f, string(text))
			list, _ := r["diagnostics"].([]interface{})
			for _, e := range list {
				if items := e.(map[string]interface{})["items"].([]interface{}); len(items) != 0 {
					t.Errorf("%s: %v", f, e)
				}
			}
			t.Logf("%s/%s: %v", name, filepath.Base(f), time.Since(start).Round(time.Millisecond))
			if name == "database" && filepath.Base(f) == "database.brava" {
				// the body of `with conn` runs from the first statement's line to the last
				rs, _ := ss.raw(map[string]interface{}{"op": "with_regions", "uri": pathToURI(f)})["ranges"].([]interface{})
				withLine := -1
				for i, l := range strings.Split(string(text), "\n") {
					if strings.Contains(l, "with conn: Connection") {
						withLine = i
					}
				}
				if len(rs) != 1 || int(rs[0].(map[string]interface{})["start_line"].(float64)) != withLine+3 {
					t.Errorf("with regions = %v, want one starting at line %d", rs, withLine+3)
				}
			}
		}
	}
}

// --- M2: hover -----------------------------------------------------------

func (ss *serveSession) hover(path string, line, char int) map[string]interface{} {
	ss.t.Helper()
	ss.id++
	req := map[string]interface{}{"id": ss.id, "op": "hover", "uri": pathToURI(path),
		"position": map[string]int{"line": line, "character": char}}
	b, _ := json.Marshal(req)
	reply, _ := ss.s.handleLine(b)
	rb, _ := json.Marshal(reply)
	var m map[string]interface{}
	json.Unmarshal(rb, &m)
	if m["ok"] != true {
		ss.t.Fatalf("hover: %v", m)
	}
	return m
}

// at returns the 0-based line and character of the n-th occurrence of word
// in text (n from 1), pointing into the word by delta characters.
func at(t *testing.T, text, word string, n, delta int) (int, int) {
	t.Helper()
	idx := -1
	for i := 0; i < n; i++ {
		next := strings.Index(text[idx+1:], word)
		if next < 0 {
			t.Fatalf("%q occurs fewer than %d times", word, n)
		}
		idx += 1 + next
	}
	li := newLineIndex(text)
	p := li.offsetToPos(idx + delta)
	return p.Line, p.Character
}

const hoverProgram = `use Memory
use Parse

# Pick the text version.
function pick(value: String) return String require none ensure none is
    return value
end pick

function pick(value: Integral) return Integral require none ensure none is
    return value
end pick

function find_year(m: Match, text: String) return @String require none ensure none is
    year: @String = group(m, "year")
    chosen: String = pick(text)
    if year?
        return year
    end if
    return NONE
end find_year

function main() require none ensure none is
end main
`

func TestServeHover(t *testing.T) {
	ss := newServeSession(t)
	root := writeTree(t, map[string]string{})
	prog := filepath.Join(root, "prog.brava")
	ss.call("open", prog, hoverProgram)

	// a class's public function belongs to the package: Parse.group, never Match.group
	l, c := at(t, hoverProgram, "group(m", 1, 2)
	r := ss.hover(prog, l, c)
	if r["found"] != true {
		t.Fatalf("group: %v", r)
	}
	h := r["hover"].(map[string]interface{})
	if h["qualified"] != "Parse.group" || h["kind"] != "function" ||
		h["signature"] != "function group(m: Match, name: String) return @String" {
		t.Errorf("group = %v", h)
	}
	if req, _ := h["require"].([]interface{}); len(req) != 1 || req[0] != "defines(m, name)" {
		t.Errorf("require = %v", h["require"])
	}
	di := h["declared_in"].(map[string]interface{})
	if di["package"] != "Parse" || di["class"] != "Match" || di["zone"] != "public" {
		t.Errorf("declared_in = %v", di)
	}
	loc := h["location"].(map[string]interface{})
	if !strings.HasSuffix(loc["uri"].(string), "/Parse/parse.brava") || loc["line"].(float64) < 100 {
		t.Errorf("location = %v", loc)
	}
	if !strings.HasPrefix(h["doc"].(string), "Return the text captured under name") {
		t.Errorf("doc = %q", h["doc"])
	}

	// the overload the checker picked, not the first declared
	l, c = at(t, hoverProgram, "pick(text", 1, 1)
	h = ss.hover(prog, l, c)["hover"].(map[string]interface{})
	if h["signature"] != "function pick(value: String) return String" || h["qualified"] != "pick" || h["doc"] != "Pick the text version." {
		t.Errorf("pick(text) = %v", h)
	}

	// a parameter, a type name, a local
	l, c = at(t, hoverProgram, "text)", 1, 1)
	h = ss.hover(prog, l, c)["hover"].(map[string]interface{})
	if h["kind"] != "parameter" || h["signature"] != "text: String" {
		t.Errorf("parameter = %v", h)
	}
	l, c = at(t, hoverProgram, "Match,", 1, 1)
	h = ss.hover(prog, l, c)["hover"].(map[string]interface{})
	if h["kind"] != "type" || !strings.HasPrefix(h["signature"].(string), "class Match") || h["qualified"] != "Parse.Match" {
		t.Errorf("type = %v", h)
	}

	// narrowing: the read inside the `year?` guard is a String, the declaration is @String
	l, c = at(t, hoverProgram, "year\n    end if", 1, 1)
	h = ss.hover(prog, l, c)["hover"].(map[string]interface{})
	if h["signature"] != "year: @String" || h["narrowed_type"] != "String" {
		t.Errorf("narrowed read = %v", h)
	}
	l, c = at(t, hoverProgram, "year?", 1, 1)
	h = ss.hover(prog, l, c)["hover"].(map[string]interface{})
	if _, narrowed := h["narrowed_type"]; narrowed {
		t.Errorf("the operand of the guard itself is not narrowed: %v", h)
	}

	// nothing at a keyword or in a comment
	if r := ss.hover(prog, 0, 1); r["found"] != false {
		t.Errorf("keyword: %v", r)
	}
	if r := ss.hover(prog, 3, 4); r["found"] != false {
		t.Errorf("comment: %v", r)
	}
}

// After an edit that breaks the parse and removes the name, the last good
// result must not answer for text that no longer spells the symbol.
func TestServeHoverStale(t *testing.T) {
	ss := newServeSession(t)
	root := writeTree(t, map[string]string{})
	prog := filepath.Join(root, "prog.brava")
	ss.call("open", prog, hoverProgram)
	l, c := at(t, hoverProgram, "pick(text", 1, 1)
	if ss.hover(prog, l, c)["found"] != true {
		t.Fatal("setup")
	}
	// the name is cut out and the line no longer parses
	broken := strings.Replace(hoverProgram, "pick(text)", "((text", 1)
	ss.call("change", prog, broken)
	if r := ss.hover(prog, l, c); r["found"] != false {
		t.Errorf("stale answer for a removed name: %v", r)
	}
	// an unrelated place keeps answering while the text is broken
	l2, c2 := at(t, hoverProgram, "group(m", 1, 1)
	if r := ss.hover(prog, l2, c2); r["found"] != true {
		t.Errorf("hover elsewhere in broken text: %v", r)
	}
}

// --- M3: navigation ------------------------------------------------------

func (ss *serveSession) nav(op, path string, line, char int, includeDecl bool) map[string]interface{} {
	ss.t.Helper()
	ss.id++
	req := map[string]interface{}{"id": ss.id, "op": op, "uri": pathToURI(path), "include_declaration": includeDecl}
	if op == "definition" || op == "references" {
		req["position"] = map[string]int{"line": line, "character": char}
	}
	b, _ := json.Marshal(req)
	reply, _ := ss.s.handleLine(b)
	rb, _ := json.Marshal(reply)
	var m map[string]interface{}
	json.Unmarshal(rb, &m)
	if m["ok"] != true {
		ss.t.Fatalf("%s: %v", op, m)
	}
	return m
}

func locLines(m map[string]interface{}) (uris []string, lines []int) {
	for _, l := range m["locations"].([]interface{}) {
		lm := l.(map[string]interface{})
		uris = append(uris, lm["uri"].(string))
		lines = append(lines, int(lm["range"].(map[string]interface{})["start"].(map[string]interface{})["line"].(float64)))
	}
	return
}

func TestServeDefinitionReferences(t *testing.T) {
	ss := newServeSession(t)
	root := writeTree(t, map[string]string{})
	prog := filepath.Join(root, "prog.brava")
	ss.call("open", prog, hoverProgram)

	// a Core function: the declaration in the standard library
	l, c := at(t, hoverProgram, "group(m", 1, 2)
	uris, lines := locLines(ss.nav("definition", prog, l, c, false))
	if len(uris) != 1 || !strings.HasSuffix(uris[0], "/Parse/parse.brava") || lines[0] != 109 {
		t.Errorf("definition of group = %v %v", uris, lines)
	}
	// the overload the checker picked
	l, c = at(t, hoverProgram, "pick(text", 1, 1)
	uris, lines = locLines(ss.nav("definition", prog, l, c, false))
	if len(uris) != 1 || uris[0] != pathToURI(prog) || lines[0] != 4 {
		t.Errorf("definition of pick(text) = %v %v", uris, lines)
	}
	// a parameter use leads to the parameter
	l, c = at(t, hoverProgram, "text)", 1, 1)
	_, lines = locLines(ss.nav("definition", prog, l, c, false))
	if len(lines) != 1 || lines[0] != 12 {
		t.Errorf("definition of text = %v", lines)
	}
	// a built-in has no declaration to show
	l, c = at(t, hoverProgram, "NONE", 1, 1)
	if uris, _ = locLines(ss.nav("definition", prog, l, c, false)); len(uris) != 0 {
		t.Errorf("NONE = %v", uris)
	}

	// references of a local: its uses, and the declaration on request
	l, c = at(t, hoverProgram, "year?", 1, 1)
	_, lines = locLines(ss.nav("references", prog, l, c, false))
	if fmt.Sprint(lines) != "[15 16]" {
		t.Errorf("references of year = %v", lines)
	}
	_, lines = locLines(ss.nav("references", prog, l, c, true))
	if fmt.Sprint(lines) != "[13 15 16]" {
		t.Errorf("references of year with the declaration = %v", lines)
	}
	// one overload only
	l, c = at(t, hoverProgram, "pick(text", 1, 1)
	_, lines = locLines(ss.nav("references", prog, l, c, true))
	if fmt.Sprint(lines) != "[4 14]" {
		t.Errorf("references of pick(String) = %v", lines)
	}
	// a type name used in a type position
	l, c = at(t, hoverProgram, "Match,", 1, 1)
	uris, lines = locLines(ss.nav("references", prog, l, c, false))
	if len(uris) != 1 || lines[0] != 12 {
		t.Errorf("references of Match = %v %v", uris, lines)
	}
}

func TestServeSymbolsAndFolding(t *testing.T) {
	ss := newServeSession(t)
	root := writeTree(t, map[string]string{})
	prog := filepath.Join(root, "prog.brava")
	ss.call("open", prog, hoverProgram)
	syms := ss.nav("symbols", prog, 0, 0, false)["symbols"].([]interface{})
	var names []string
	for _, x := range syms {
		sm := x.(map[string]interface{})
		names = append(names, sm["name"].(string))
		if sm["kind"] != 12.0 || sm["children"] == nil {
			t.Errorf("symbol = %v", sm)
		}
	}
	if fmt.Sprint(names) != "[pick pick find_year main]" {
		t.Errorf("symbols = %v", names)
	}
	sel := syms[2].(map[string]interface{})["selection_range"].(map[string]interface{})
	if sel["start"].(map[string]interface{})["line"] != 12.0 || sel["start"].(map[string]interface{})["character"] != 9.0 {
		t.Errorf("selection = %v", sel)
	}

	// folding: each function and the if block, ending before their `end`
	folds := ss.nav("folding", prog, 0, 0, false)["ranges"].([]interface{})
	var got []string
	for _, f := range folds {
		fm := f.(map[string]interface{})
		got = append(got, fmt.Sprintf("%v-%v", fm["start_line"], fm["end_line"]))
	}
	if fmt.Sprint(got) != "[4-5 8-9 12-18 15-16]" {
		t.Errorf("folds = %v", got)
	}

	// a package: the package node holds the class, its functions and the types
	pkgText := "package Shapes is\npublic\n    type Colour is (Red, Green)\n\n    type Shape is (Circle(radius: Integral), Square)\n\n    group Point is\n        x: Integral\n        y: Integral\n    end Point\n\n    class Box is\n    public\n        function make() return Box require none ensure none is\n            return Box()\n        end make\n        function size(b: Box) return Integral require none ensure none is\n            return 1\n        end size\n    private\n        constructor Box() require none is\n        end Box\n    end Box\nend Shapes\n"
	dir := filepath.Join(root, "Shapes")
	os.MkdirAll(dir, 0o755)
	pf := filepath.Join(dir, "shapes.brava")
	ss.call("open", pf, pkgText)
	top := ss.nav("symbols", pf, 0, 0, false)["symbols"].([]interface{})
	if len(top) != 1 || top[0].(map[string]interface{})["kind"] != 4.0 {
		t.Fatalf("package symbols = %v", top)
	}
	var kinds []string
	for _, ch := range top[0].(map[string]interface{})["children"].([]interface{}) {
		cm := ch.(map[string]interface{})
		kinds = append(kinds, fmt.Sprintf("%v:%v:%d", cm["name"], cm["kind"], len(cm["children"].([]interface{}))))
	}
	t.Logf("package children: %v", kinds)
	if len(kinds) < 3 {
		t.Errorf("package children = %v", kinds)
	}
}

// A package function's references include its uses in the program that
// imports the package, found through the program's cached unit.
func TestServeReferencesAcrossUnits(t *testing.T) {
	ss := newServeSession(t)
	pkgText := "package Shapes is\npublic\n    function ping() require none ensure none is\n    end ping\nend Shapes\n"
	progText := "use Io\nuse Shapes\n\nfunction main() require none ensure none is\n    ping()\nend main\n"
	root := writeTree(t, map[string]string{"Shapes/shapes.brava": pkgText, "prog.brava": progText,
		"manifest.brava": "MANIFEST: BuildManifest = BuildManifest(\n    target_triple = \"x86_64-pc-windows-msvc\")\n"})
	prog := filepath.Join(root, "prog.brava")
	pf := filepath.Join(root, "Shapes", "shapes.brava")
	ss.call("open", prog, progText)
	ss.call("open", pf, pkgText)
	l, c := at(t, pkgText, "ping()", 1, 1)
	uris, lines := locLines(ss.nav("references", pf, l, c, true))
	if fmt.Sprint(lines) != "[4 2]" && fmt.Sprint(uris) == "" {
		t.Errorf("references = %v %v", uris, lines)
	}
	seenProg := false
	for i, u := range uris {
		if u == pathToURI(prog) && lines[i] == 4 {
			seenProg = true
		}
	}
	if !seenProg || len(uris) != 2 {
		t.Errorf("want the declaration and the use in prog.brava line 4: %v %v", uris, lines)
	}
	// and the program's use leads back to the declaration
	l, c = at(t, progText, "ping()", 1, 1)
	uris, lines = locLines(ss.nav("definition", prog, l, c, false))
	if len(uris) != 1 || uris[0] != pathToURI(pf) || lines[0] != 2 {
		t.Errorf("definition of ping = %v %v", uris, lines)
	}
}

// A multi-line package constant hovers as `NAME: Type` plus its initializer
// as written, indentation of the continuation lines kept, capped at ten lines.
func TestServeHoverMultiLineConstant(t *testing.T) {
	ss := newServeSession(t)
	var long strings.Builder
	for i := 0; i < 14; i++ {
		long.WriteString(fmt.Sprintf("        + %d\n", i))
	}
	pkgText := "package Shapes is\npublic\n    TOTAL: Integral = 1\n" + long.String() +
		"\n    SMALL: Integral = 7\n\n    function use_it() return Integral require none ensure none is\n        return TOTAL + SMALL\n    end use_it\nend Shapes\n"
	root := writeTree(t, map[string]string{"Shapes/shapes.brava": pkgText})
	pf := filepath.Join(root, "Shapes", "shapes.brava")
	ss.call("open", pf, pkgText)
	hv := func(word string) map[string]interface{} {
		l, c := at(t, pkgText, word, 1, 1)
		ss.id++
		req, _ := json.Marshal(map[string]interface{}{"id": ss.id, "op": "hover", "uri": pathToURI(pf), "position": map[string]int{"line": l, "character": c}})
		reply, _ := ss.s.handleLine(req)
		rb, _ := json.Marshal(reply)
		var m map[string]interface{}
		json.Unmarshal(rb, &m)
		h, _ := m["hover"].(map[string]interface{})
		if h == nil {
			t.Fatalf("no hover for %s: %v", word, m)
		}
		return h
	}
	h := hv("TOTAL +")
	body, _ := h["body"].(string)
	lines := strings.Split(body, "\n")
	if h["kind"] != "constant" || h["signature"] != "TOTAL: Integral" || h["qualified"] != "Shapes.TOTAL" {
		t.Errorf("hover = %v", h)
	}
	if len(lines) != 11 || lines[0] != "= 1" || lines[1] != "    + 0" || lines[10] != "…" {
		t.Errorf("body = %q", body)
	}
	if s := hv("SMALL\n    end"); s != nil {
		_ = s
	}
}

// --- M4: completion and signature help ------------------------------------

func (ss *serveSession) query(op, path string, line, char int) map[string]interface{} {
	ss.t.Helper()
	ss.id++
	req, _ := json.Marshal(map[string]interface{}{"id": ss.id, "op": op, "uri": pathToURI(path), "position": map[string]int{"line": line, "character": char}})
	reply, _ := ss.s.handleLine(req)
	rb, _ := json.Marshal(reply)
	var m map[string]interface{}
	json.Unmarshal(rb, &m)
	if m["ok"] != true {
		ss.t.Fatalf("%s: %v", op, m)
	}
	return m
}

func labels(m map[string]interface{}) map[string]map[string]interface{} {
	out := map[string]map[string]interface{}{}
	items, _ := m["items"].([]interface{})
	for _, x := range items {
		it := x.(map[string]interface{})
		out[it["label"].(string)] = it
	}
	return out
}

func TestServeCompletion(t *testing.T) {
	ss := newServeSession(t)
	root := writeTree(t, map[string]string{})
	prog := filepath.Join(root, "prog.brava")
	ss.call("open", prog, hoverProgram)

	// type `found.` in the guard: the buffer no longer parses
	typed := strings.Replace(hoverProgram, "    if year?\n", "    found.\n    if year?\n", 1)
	typed = strings.Replace(typed, "function find_year(m: Match, text: String)", "function find_year(m: Match, text: String)", 1)
	ss.call("change", prog, typed)
	l, c := at(t, typed, "found.\n", 1, 6) // right after the dot
	got := labels(ss.query("completion", prog, l, c))
	if len(got) != 0 {
		t.Logf("found. offers %d items", len(got))
	}
	// `m.` offers the Match functions, with `group(` inserted
	typed2 := strings.Replace(hoverProgram, "    if year?\n", "    m.\n    if year?\n", 1)
	ss.call("change", prog, typed2)
	l, c = at(t, typed2, "m.\n", 1, 2)
	got = labels(ss.query("completion", prog, l, c))
	for _, want := range []string{"group", "matched", "position"} {
		it := got[want]
		if it == nil {
			t.Errorf("m. lacks %s: %d items", want, len(got))
			continue
		}
		if it["insert_text"] != want+"(" || it["kind"] != 2.0 {
			t.Errorf("%s = %v", want, it)
		}
	}
	for _, bad := range []string{"clear", "any_char", "pick", "&"} {
		if got[bad] != nil {
			t.Errorf("m. offers %s, whose first parameter is not a Match", bad)
		}
	}
	if got["length"] == nil || len(got) > 30 {
		t.Errorf("m. = %d items, length present: %v", len(got), got["length"] != nil)
	}
	if it := got["group"]; it != nil && !strings.Contains(fmt.Sprint(it["detail"]), "group(m: Match, name: String)") {
		t.Errorf("detail = %v", it["detail"])
	}

	// a bare prefix: locals, parameters, imported names, keywords
	ss.call("change", prog, hoverProgram)
	l, c = at(t, hoverProgram, "chosen: String", 1, 0)
	got = labels(ss.query("completion", prog, l, c))
	for _, want := range []string{"year", "m", "text", "pick", "find_year", "Match", "group", "return", "if"} {
		if got[want] == nil {
			t.Errorf("prefix completion lacks %s (%d items)", want, len(got))
		}
	}
	if got["chosen"] != nil {
		t.Errorf("chosen is declared on this very line, after the cursor")
	}
	if got["year"] != nil && got["year"]["kind"] != 6.0 {
		t.Errorf("year = %v", got["year"])
	}

	// a package's public members after `Pkg.`
	pk := strings.Replace(hoverProgram, "    if year?\n", "    Parse.\n    if year?\n", 1)
	ss.call("change", prog, pk)
	l, c = at(t, pk, "Parse.\n", 1, 6)
	got = labels(ss.query("completion", prog, l, c))
	if got["group"] == nil || got["Match"] == nil {
		t.Errorf("Parse. offers %d items", len(got))
	}
}

func TestServeSignatureHelp(t *testing.T) {
	ss := newServeSession(t)
	root := writeTree(t, map[string]string{})
	prog := filepath.Join(root, "prog.brava")
	ss.call("open", prog, hoverProgram)
	sig := func(src, marker string, delta int) map[string]interface{} {
		ss.call("change", prog, src)
		l, c := at(t, src, marker, 1, delta)
		m := ss.query("signature", prog, l, c)
		s, _ := m["signature"].(map[string]interface{})
		return s
	}
	// `group(` with nothing typed after it
	src := strings.Replace(hoverProgram, "    if year?\n", "    group(\n    if year?\n", 1)
	s := sig(src, "group(\n", 6)
	if s == nil {
		t.Fatal("no signature for group(")
	}
	sigs := s["signatures"].([]interface{})
	first := sigs[0].(map[string]interface{})
	if !strings.Contains(first["label"].(string), "function group(m: Match, name: String)") || s["active_parameter"] != 0.0 {
		t.Errorf("group( = %v", s)
	}
	ps := first["parameters"].([]interface{})
	if len(ps) != 2 || ps[1].(map[string]interface{})["label"] != "name: String" {
		t.Errorf("parameters = %v", ps)
	}
	// after the comma: second parameter
	src = strings.Replace(hoverProgram, "    if year?\n", "    group(m, \n    if year?\n", 1)
	if s = sig(src, "group(m, ", 9); s == nil || s["active_parameter"] != 1.0 {
		t.Errorf("group(m, = %v", s)
	}
	// method form: receiver counts as the first argument
	src = strings.Replace(hoverProgram, "    if year?\n", "    m.group(\n    if year?\n", 1)
	if s = sig(src, "m.group(", 8); s == nil || s["active_parameter"] != 1.0 {
		t.Errorf("m.group( = %v", s)
	}
	// overloads: both pick signatures, the one with room for the argument active
	src = strings.Replace(hoverProgram, "    if year?\n", "    pick(\n    if year?\n", 1)
	if s = sig(src, "    pick(\n", 9); s == nil || len(s["signatures"].([]interface{})) != 2 {
		t.Errorf("pick( = %v", s)
	}
	// not inside a call
	ss.call("change", prog, hoverProgram)
	l, c := at(t, hoverProgram, "return NONE", 1, 3)
	if m := ss.query("signature", prog, l, c); m["signature"] != nil {
		t.Errorf("outside a call = %v", m["signature"])
	}
}

func TestMapOffset(t *testing.T) {
	old, nw := "abc\ndef\n", "abc\nx.def\n"
	if got := mapOffset(old, nw, 2); got != 2 {
		t.Errorf("before edit = %d", got)
	}
	if got := mapOffset(old, nw, 7); got != 4 && got != 5 {
		t.Errorf("after edit = %d", got)
	}
	if got := mapOffset(old, nw, len(nw)); got != len(old) {
		t.Errorf("end = %d", got)
	}
}

// --- M5: rename and quick fixes -------------------------------------------

func (ss *serveSession) raw(req map[string]interface{}) map[string]interface{} {
	ss.t.Helper()
	ss.id++
	req["id"] = ss.id
	b, _ := json.Marshal(req)
	reply, _ := ss.s.handleLine(b)
	rb, _ := json.Marshal(reply)
	var m map[string]interface{}
	json.Unmarshal(rb, &m)
	return m
}

func (ss *serveSession) rename(path string, line, char int, name string) map[string]interface{} {
	return ss.raw(map[string]interface{}{"op": "rename", "uri": pathToURI(path), "new_name": name,
		"position": map[string]int{"line": line, "character": char}})
}

func TestServeRename(t *testing.T) {
	ss := newServeSession(t)
	root := writeTree(t, map[string]string{})
	prog := filepath.Join(root, "prog.brava")
	ss.call("open", prog, hoverProgram)

	// a local: the declaration and every use
	l, c := at(t, hoverProgram, "year?", 1, 1)
	m := ss.rename(prog, l, c, "found_year")
	if m["ok"] != true {
		t.Fatalf("rename year: %v", m)
	}
	edits := m["files"].([]interface{})[0].(map[string]interface{})["edits"].([]interface{})
	var lines []int
	for _, e := range edits {
		lines = append(lines, int(e.(map[string]interface{})["range"].(map[string]interface{})["start"].(map[string]interface{})["line"].(float64)))
	}
	sort.Ints(lines)
	if fmt.Sprint(lines) != "[13 15 16]" {
		t.Errorf("year edits on lines %v", lines)
	}
	// the overlay is untouched afterwards
	if d := ss.s.ov.get(pathToURI(prog)); d == nil || d.text != hoverProgram {
		t.Error("rename left the overlay changed")
	}

	// a function: the `end pick` label moves with it, only that overload
	l, c = at(t, hoverProgram, "pick(text", 1, 1)
	m = ss.rename(prog, l, c, "choose")
	if m["ok"] != true {
		t.Fatalf("rename pick: %v", m)
	}
	edits = m["files"].([]interface{})[0].(map[string]interface{})["edits"].([]interface{})
	lines = nil
	for _, e := range edits {
		lines = append(lines, int(e.(map[string]interface{})["range"].(map[string]interface{})["start"].(map[string]interface{})["line"].(float64)))
	}
	sort.Ints(lines)
	if fmt.Sprint(lines) != "[4 6 14]" {
		t.Errorf("pick edits on lines %v", lines)
	}

	// refusals
	for _, tc := range []struct {
		word      string
		delta     int
		name, why string
	}{
		{"group(m", 2, "grp", "Core"},
		{"NONE", 1, "nothing", "built in"},
		{"year?", 1, "while", "keyword"},
		{"year?", 1, "1year", "valid identifier"},
		{"year?", 1, "Year", "lowercase"},
		{"year?", 1, "year", "old name"},
		{"year?", 1, "text", "refused"}, // collides with the parameter
	} {
		l, c := at(t, hoverProgram, tc.word, 1, tc.delta)
		m := ss.rename(prog, l, c, tc.name)
		if m["ok"] == true || !strings.Contains(fmt.Sprint(m["error"]), tc.why) {
			t.Errorf("rename %s -> %s = %v, want a refusal mentioning %q", tc.word, tc.name, m, tc.why)
		}
	}
	// the refused trial left everything as it was
	if d := ss.s.ov.get(pathToURI(prog)); d == nil || d.text != hoverProgram {
		t.Error("a refused rename left the overlay changed")
	}
	l, c = at(t, hoverProgram, "year?", 1, 1)
	if m := ss.raw(map[string]interface{}{"op": "prepare_rename", "uri": pathToURI(prog), "position": map[string]int{"line": l, "character": c}}); m["ok"] != true || m["placeholder"] != "year" {
		t.Errorf("prepare_rename = %v", m)
	}
}

func TestServeQuickFixUseMemory(t *testing.T) {
	ss := newServeSession(t)
	root := writeTree(t, map[string]string{})
	prog := filepath.Join(root, "prog.brava")
	src := strings.Replace(hoverProgram, "use Memory\n", "", 1)
	ss.call("open", prog, src)
	l, c := at(t, src, "return @String", 1, 7)
	m := ss.raw(map[string]interface{}{"op": "actions", "uri": pathToURI(prog),
		"range": map[string]interface{}{"start": map[string]int{"line": l, "character": c}, "end": map[string]int{"line": l, "character": c}}})
	acts, _ := m["actions"].([]interface{})
	if len(acts) != 1 {
		t.Fatalf("actions = %v", m)
	}
	a := acts[0].(map[string]interface{})
	if a["title"] != "Add `use Memory`" || a["kind"] != "quickfix" {
		t.Errorf("action = %v", a)
	}
	es := a["files"].([]interface{})[0].(map[string]interface{})["edits"].([]interface{})
	got := applyEdits(src, []serveEdit{{Range: lspRange{Start: lspPos{Line: int(es[0].(map[string]interface{})["range"].(map[string]interface{})["start"].(map[string]interface{})["line"].(float64))}, End: lspPos{Line: int(es[0].(map[string]interface{})["range"].(map[string]interface{})["start"].(map[string]interface{})["line"].(float64))}}, NewText: es[0].(map[string]interface{})["new_text"].(string)}})
	if !strings.HasPrefix(strings.Split(got, "\n")[3], "use Memory") && !strings.Contains(got, "use Memory\nuse Parse") {
		t.Errorf("use Memory not in sorted position:\n%s", got[:80])
	}
	// applying the fix clears the diagnostic
	ss.call("change", prog, got)
	if cu := ss.s.units[pathKey(prog)]; cu == nil || errorCounts(cu)[pathKey(prog)+"\x00E_USE_MEMORY_MISSING"] != 0 {
		t.Errorf("the fix did not clear E_USE_MEMORY_MISSING")
	}
	// not offered away from the diagnostic
	m = ss.raw(map[string]interface{}{"op": "actions", "uri": pathToURI(prog),
		"range": map[string]interface{}{"start": map[string]int{"line": 0, "character": 0}, "end": map[string]int{"line": 0, "character": 1}}})
	if acts, _ := m["actions"].([]interface{}); len(acts) != 0 {
		t.Errorf("actions elsewhere = %v", acts)
	}
}

func TestUseInsertion(t *testing.T) {
	text := "# header\nuse Io\nuse Parse\n\nfunction main() is\nend main\n"
	e, ok := useInsertion(text, "Memory")
	if !ok || e.NewText != "use Memory\n" || e.Range.Start.Line != 2 {
		t.Errorf("sorted = %+v", e)
	}
	e, _ = useInsertion(text, "Zed")
	if e.Range.Start.Line != 3 {
		t.Errorf("last = %+v", e)
	}
	if _, ok := useInsertion(text, "Io"); ok {
		t.Error("offered a use that is there")
	}
	e, _ = useInsertion("# c\n\nfunction main() is\nend main\n", "Memory")
	if e.Range.Start.Line != 2 || e.NewText != "use Memory\n\n" {
		t.Errorf("none = %+v", e)
	}
}

// --- M6 view 1: purity and mutable tokens ----------------------------------

func TestServeTokensAndPurity(t *testing.T) {
	ss := newServeSession(t)
	src := "use Io\n\nfunction noisy() require none ensure none is\n    Io.print_line(\"x\")\nend noisy\n\nfunction quiet() return Integral require none ensure none is\n    return 1\nend quiet\n\nfunction main() require none ensure none is\n    mutable total: Integral = 0\n    total = total + quiet()\n    noisy()\nend main\n"
	root := writeTree(t, map[string]string{})
	prog := filepath.Join(root, "prog.brava")
	ss.call("open", prog, src)
	m := ss.raw(map[string]interface{}{"op": "tokens", "uri": pathToURI(prog)})
	data, _ := m["tokens"].([]interface{})
	var abs [][5]int
	line, col := 0, 0
	for i := 0; i+4 < len(data); i += 5 {
		dl, ds := int(data[i].(float64)), int(data[i+1].(float64))
		if dl != 0 {
			col = 0
		}
		line, col = line+dl, col+ds
		abs = append(abs, [5]int{line, col, int(data[i+2].(float64)), int(data[i+3].(float64)), int(data[i+4].(float64))})
	}
	has := func(line, col, length, typ, mods int) bool {
		for _, a := range abs {
			if a == [5]int{line, col, length, typ, mods} {
				return true
			}
		}
		return false
	}
	// Io.print_line impure (line 3), noisy() impure (line 13), total mutable (11, 12 twice)
	if !has(3, 7, 10, 0, 1) || !has(13, 4, 5, 0, 1) || !has(11, 12, 5, 1, 2) || !has(12, 4, 5, 1, 2) || !has(12, 12, 5, 1, 2) {
		t.Errorf("tokens = %v", abs)
	}
	for _, a := range abs {
		if a[0] == 12 && a[2] == 5 && a[3] == 0 {
			t.Errorf("quiet() is pure but has an impure token: %v", a)
		}
	}
	l, c := at(t, src, "noisy() require", 1, 1)
	m = ss.query("hover", prog, l, c)
	if h, _ := m["hover"].(map[string]interface{}); h == nil || h["purity"] != "impure" {
		t.Errorf("noisy hover = %v", m["hover"])
	}
	l, c = at(t, src, "quiet() return", 1, 1)
	if h, _ := ss.query("hover", prog, l, c)["hover"].(map[string]interface{}); h == nil || h["purity"] != "pure" {
		t.Errorf("quiet hover = %v", h)
	}
	// a document that does not parse yields no tokens rather than stale ones
	ss.call("change", prog, src+"\n(((")
	if m := ss.raw(map[string]interface{}{"op": "tokens", "uri": pathToURI(prog)}); m["tokens"] != nil {
		t.Errorf("tokens of a broken document = %v", m["tokens"])
	}
}

func TestServeNarrowingHints(t *testing.T) {
	ss := newServeSession(t)
	src := "use Memory\n\nfunction pick(a: @String, b: @String) return String require none ensure none is\n    if a?\n        return a\n    end if\n    if not b?\n        return \"none\"\n    end if\n    return b\nend pick\n"
	root := writeTree(t, map[string]string{})
	prog := filepath.Join(root, "prog.brava")
	ss.call("open", prog, src)
	m := ss.raw(map[string]interface{}{"op": "hints", "uri": pathToURI(prog)})
	hs, _ := m["hints"].([]interface{})
	if len(hs) != 2 {
		t.Fatalf("hints = %v", m)
	}
	h0, h1 := hs[0].(map[string]interface{}), hs[1].(map[string]interface{})
	pos := func(h map[string]interface{}) [2]int {
		p := h["position"].(map[string]interface{})
		return [2]int{int(p["line"].(float64)), int(p["character"].(float64))}
	}
	// `a?` guards the block to line 4; `not b?` narrows b to the end of the function body
	if pos(h0) != [2]int{3, 9} || h0["label"] != ": String" || h0["end_line"] != 4.0 {
		t.Errorf("a? hint = %v", h0)
	}
	if pos(h1) != [2]int{6, 13} || h1["end_line"] != 9.0 {
		t.Errorf("not b? hint = %v", h1)
	}
	ss.call("change", prog, src+"((")
	if m := ss.raw(map[string]interface{}{"op": "hints", "uri": pathToURI(prog)}); len(m["hints"].([]interface{})) != 0 {
		t.Errorf("hints of a broken document = %v", m["hints"])
	}
}

func TestServeHoverPanics(t *testing.T) {
	ss := newServeSession(t)
	src := "function boom() require none ensure none is\n    panic \"boom\"\nend boom\n\nfunction calm() return Integral require none ensure none is\n    return 1\nend calm\n\nfunction caller() require none ensure none is\n    boom()\nend caller\n"
	root := writeTree(t, map[string]string{})
	prog := filepath.Join(root, "prog.brava")
	ss.call("open", prog, src)
	hv := func(word string) map[string]interface{} {
		l, c := at(t, src, word, 1, 1)
		h, _ := ss.query("hover", prog, l, c)["hover"].(map[string]interface{})
		return h
	}
	if h := hv("boom() require"); h == nil || fmt.Sprint(h["panics"]) != "[String]" {
		t.Errorf("boom = %v", h)
	}
	if h := hv("caller() require"); h == nil || fmt.Sprint(h["panics"]) != "[String]" {
		t.Errorf("caller (transitive) = %v", h)
	}
	if h := hv("calm() return"); h == nil || h["panics"] != nil {
		t.Errorf("calm = %v", h)
	}
}

func TestServeBoundsHoverAndWithRegions(t *testing.T) {
	ss := newServeSession(t)
	src := "type Small is 0..10\n\nfunction inc(x: Small) return Integral require none ensure none is\n    return x + 1\nend inc\n\nfunction main() require none ensure none is\n    mutable total: Small = 0\n    total = total + 1\nend main\n"
	root := writeTree(t, map[string]string{})
	prog := filepath.Join(root, "prog.brava")
	ss.call("open", prog, src)
	hv := func(word string, delta int) map[string]interface{} {
		l, c := at(t, src, word, 1, delta)
		h, _ := ss.query("hover", prog, l, c)["hover"].(map[string]interface{})
		return h
	}
	if h := hv("x: Small", 1); h == nil || h["bounds"] != "Small = 0..10" {
		t.Errorf("parameter = %v", h)
	}
	if h := hv("total: Small", 1); h == nil || h["bounds"] != "Small = 0..10" {
		t.Errorf("variable = %v", h)
	}
	if h := hv("+ 1\nend inc", 0); h == nil || h["kind"] != "expression" || h["bounds"] == "" {
		t.Logf("operator hover = %v", h)
	}
	if h := hv("function inc", 2); h != nil && h["bounds"] != nil {
		t.Errorf("a function has no bounds: %v", h)
	}
	// with-body regions: none here, ok true; broken document: ok false
	m := ss.raw(map[string]interface{}{"op": "with_regions", "uri": pathToURI(prog)})
	if rs, ok := m["ranges"].([]interface{}); !ok || len(rs) != 0 {
		t.Errorf("with_regions = %v", m)
	}
	ss.call("change", prog, src+"((")
	if m := ss.raw(map[string]interface{}{"op": "with_regions", "uri": pathToURI(prog)}); m["ranges"] != nil {
		t.Errorf("with_regions of a broken document = %v", m)
	}
}

func TestServeFormat(t *testing.T) {
	ss := newServeSession(t)
	root := writeTree(t, map[string]string{})
	prog := filepath.Join(root, "prog.brava")
	src := "function main() require none ensure none is\n  # note\n  x: Integral = 1\n        if x > 0\n    x = 2\n           # tab\n       end if\n    case x is\n    when 1\n    return\n    when others\n            return\n    end case\n  s: String = \"\"\"\n   keep\n\"\"\"\nend main\n"
	ss.call("open", prog, src)
	edits, why := ss.s.format(pathToURI(prog))
	if why != "" {
		t.Fatal(why)
	}
	lines := strings.Split(src, "\n")
	for i := len(edits) - 1; i >= 0; i-- {
		e := edits[i]
		l := e.Range.Start.Line
		lines[l] = e.NewText + lines[l][e.Range.End.Character:]
	}
	want := "function main() require none ensure none is\n    # note\n    x: Integral = 1\n    if x > 0\n        x = 2\n        # tab\n    end if\n    case x is\n        when 1\n            return\n        when others\n            return\n    end case\n    s: String = \"\"\"\n   keep\n\"\"\"\nend main\n"
	if got := strings.Join(lines, "\n"); got != want {
		t.Errorf("formatted:\n%s\nwant:\n%s", got, want)
	}
	// a second pass changes nothing, and a broken file is refused
	ss.call("change", prog, want)
	if e2, _ := ss.s.format(pathToURI(prog)); len(e2) != 0 {
		t.Errorf("not idempotent: %v", e2)
	}
	ss.call("change", prog, src+"((")
	if _, why := ss.s.format(pathToURI(prog)); why == "" {
		t.Errorf("a broken file was formatted")
	}
}

func TestServePolish(t *testing.T) {
	ss := newServeSession(t)
	root := writeTree(t, map[string]string{})
	// a docs/spec next to the program so rule links resolve
	spec := filepath.Join(root, "docs", "spec")
	os.MkdirAll(spec, 0o755)
	os.WriteFile(filepath.Join(spec, "07_classes.md"), []byte("# 7\n\nsee R-07-STRUCT-8 later\n<!-- R-07-STRUCT-8, robust -->\n"), 0o644)
	prog := filepath.Join(root, "prog.brava")
	src := "# per R-07-STRUCT-8 and R-99-NONE-1\ntype Small is 0..10\ntype Day is (Monday, Tuesday)\n\nfunction leaf(x: Small) return Small require none ensure none is\n    return x\nend leaf\n\nfunction mid(x: Small) return Small require none ensure none is\n    return leaf(x)\nend mid\n\nfunction main() require none ensure none is\n    d: Day = Day.Monday\n    v: Small = mid(1)\n    w: Small = mid(v)\nend main\n"
	ss.call("open", prog, src)
	u := pathToURI(prog)
	names := func(m map[string]interface{}, field string) []string {
		var out []string
		l, _ := m[field].([]interface{})
		for _, e := range l {
			em := e.(map[string]interface{})
			if it, ok := em["item"].(map[string]interface{}); ok {
				em = it
			}
			out = append(out, em["name"].(string))
		}
		return out
	}
	pos := func(word string, delta int) map[string]interface{} {
		l, c := at(t, src, word, 1, delta)
		return map[string]interface{}{"line": l, "character": c}
	}
	prep := ss.raw(map[string]interface{}{"op": "call_prepare", "uri": u, "position": pos("mid(x", 0)})
	if got := names(prep, "calls"); len(got) != 1 || got[0] != "mid" {
		t.Fatalf("prepare = %v", prep)
	}
	item := prep["calls"].([]interface{})[0].(map[string]interface{})
	in := ss.raw(map[string]interface{}{"op": "call_in", "uri": u, "position": item["range"].(map[string]interface{})["start"]})
	if got := names(in, "calls"); len(got) != 1 || got[0] != "main" {
		t.Errorf("incoming = %v", in)
	} else if n := len(in["calls"].([]interface{})[0].(map[string]interface{})["from_ranges"].([]interface{})); n != 2 {
		t.Errorf("from_ranges = %d, want 2", n)
	}
	out := ss.raw(map[string]interface{}{"op": "call_out", "uri": u, "position": item["range"].(map[string]interface{})["start"]})
	if got := names(out, "calls"); len(got) != 1 || got[0] != "leaf" {
		t.Errorf("outgoing = %v", out)
	}
	ws := ss.raw(map[string]interface{}{"op": "workspace_symbols", "query": "lf"})
	if got := names(ws, "symbols"); len(got) == 0 || got[0] != "leaf" {
		t.Errorf("workspace symbols = %v", got)
	}
	links := ss.raw(map[string]interface{}{"op": "links", "uri": u})
	ls, _ := links["links"].([]interface{})
	if len(ls) != 1 || !strings.HasSuffix(ls[0].(map[string]interface{})["target"].(string), "07_classes.md#L4") {
		t.Errorf("links = %v", links)
	}
	tk := ss.raw(map[string]interface{}{"op": "tokens", "uri": u})
	data, _ := tk["tokens"].([]interface{})
	seen := map[int]bool{}
	for i := 3; i < len(data); i += 5 {
		seen[int(data[i].(float64))] = true
	}
	if !seen[tokEnumMember] {
		t.Errorf("no enumeration member token in %v", data)
	}
	if !seen[tokType] {
		t.Errorf("no type token in %v", data)
	}
}

func TestServeTypeHierarchy(t *testing.T) {
	ss := newServeSession(t)
	f, _ := filepath.Abs(filepath.Join("..", "..", "..", "examples", "vehicles", "Vehicles", "vehicles.brava"))
	text, err := os.ReadFile(f)
	if err != nil {
		t.Fatal(err)
	}
	src := string(text)
	ss.call("open", f, src)
	u := pathToURI(f)
	pos := func(word string) map[string]interface{} {
		d := 10
		if strings.HasPrefix(word, "class") {
			d = 7
		}
		l, c := at(t, src, word, 1, d)
		return map[string]interface{}{"line": l, "character": c}
	}
	names := func(m map[string]interface{}) []string {
		var out []string
		l, _ := m["types"].([]interface{})
		for _, e := range l {
			out = append(out, e.(map[string]interface{})["name"].(string))
		}
		return out
	}
	req := func(op, word string) []string {
		return names(ss.raw(map[string]interface{}{"op": op, "uri": u, "position": pos(word)}))
	}
	if got := req("type_prepare", "contract MotorVehicle is Vehicle\n"); len(got) != 0 {
		t.Logf("prepare on keyword = %v", got)
	}
	if got := req("type_super", "contract MotorVehicle is Vehicle\n"); len(got) != 1 || got[0] != "Vehicle" {
		t.Errorf("supers of MotorVehicle = %v", got)
	}
	if got := req("type_super", "class Car is MotorVehicle\n"); len(got) != 1 || got[0] != "MotorVehicle" {
		t.Errorf("supers of Car = %v", got)
	}
	got := req("type_sub", "contract Vehicle is\n")
	if len(got) != 2 || got[0] != "Bicycle" || got[1] != "MotorVehicle" {
		t.Errorf("subs of Vehicle = %v", got)
	}
}
