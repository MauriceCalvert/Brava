package main

// Position and URI helpers for the language-server query loop
// (docs/spec/design/language_server_design.md section 4). The checker's spans are byte
// offsets into one file; LSP positions are 0-based lines and 0-based
// UTF-16 code-unit columns. Every conversion happens here, over the
// overlay text.

import (
	"net/url"
	"path/filepath"
	"runtime"
	"sort"
	"strings"
	"unicode/utf8"
)

// lspPos is an LSP position: 0-based line, 0-based UTF-16 character.
type lspPos struct {
	Line      int `json:"line"`
	Character int `json:"character"`
}

// lspRange is an LSP range on the private protocol.
type lspRange struct {
	Start lspPos `json:"start"`
	End   lspPos `json:"end"`
}

// lineIndex holds the byte offset at which each line of a text starts.
// A line ends at LF, CR LF or a lone CR (LSP 3.17, "Text Documents").
type lineIndex struct {
	text   string
	starts []int
}

func newLineIndex(text string) *lineIndex {
	starts := []int{0}
	for i := 0; i < len(text); i++ {
		switch text[i] {
		case '\n':
			starts = append(starts, i+1)
		case '\r':
			if i+1 < len(text) && text[i+1] == '\n' {
				i++
			}
			starts = append(starts, i+1)
		}
	}
	return &lineIndex{text: text, starts: starts}
}

// contentEnd is the byte offset at which line l's content ends (before
// its terminator).
func (li *lineIndex) contentEnd(l int) int {
	end := len(li.text)
	if l+1 < len(li.starts) {
		end = li.starts[l+1]
	}
	for end > li.starts[l] && (li.text[end-1] == '\n' || li.text[end-1] == '\r') {
		end--
	}
	return end
}

// utf16Len is the number of UTF-16 code units of s. An invalid byte
// counts as one unit (U+FFFD).
func utf16Len(s string) int {
	n := 0
	for i := 0; i < len(s); {
		r, w := utf8.DecodeRuneInString(s[i:])
		i += w
		if r >= 0x10000 {
			n += 2
		} else {
			n++
		}
	}
	return n
}

// offsetToPos converts a byte offset to an LSP position. An offset past
// the end clamps to the end of the text; an offset inside a multi-byte
// character rounds down to its start; an offset inside a line terminator
// reports the end of the line's content.
func (li *lineIndex) offsetToPos(off int) lspPos {
	if off < 0 {
		off = 0
	}
	if off > len(li.text) {
		off = len(li.text)
	}
	l := sort.Search(len(li.starts), func(i int) bool { return li.starts[i] > off }) - 1
	end := li.contentEnd(l)
	if off > end {
		off = end
	}
	for off > li.starts[l] && off < len(li.text) && !utf8.RuneStart(li.text[off]) {
		off--
	}
	return lspPos{Line: l, Character: utf16Len(li.text[li.starts[l]:off])}
}

// posToOffset converts an LSP position to a byte offset. A line past the
// end clamps to the end of the text; a character past the end of the line
// clamps to the end of its content; a character inside a surrogate pair
// rounds up to the next character.
func (li *lineIndex) posToOffset(p lspPos) int {
	if p.Line < 0 {
		return 0
	}
	if p.Line >= len(li.starts) {
		return len(li.text)
	}
	i := li.starts[p.Line]
	end := li.contentEnd(p.Line)
	units := 0
	for i < end && units < p.Character {
		r, w := utf8.DecodeRuneInString(li.text[i:end])
		i += w
		if r >= 0x10000 {
			units += 2
		} else {
			units++
		}
	}
	return i
}

// isDrivePath reports whether a URI path has the form /d:/...
func isDrivePath(p string) bool {
	return len(p) >= 3 && p[0] == '/' && p[2] == ':' &&
		(p[1] >= 'a' && p[1] <= 'z' || p[1] >= 'A' && p[1] <= 'Z') &&
		(len(p) == 3 || p[3] == '/')
}

// uriToPath converts a file: URI to a file system path. The Windows
// forms (file:///d%3A/x, file:///D:/x) become D:\x; a UNC authority
// becomes \\host\share. ok is false for other schemes.
func uriToPath(uri string) (string, bool) {
	u, err := url.Parse(uri)
	if err != nil || u.Scheme != "file" {
		return "", false
	}
	p := u.Path
	switch {
	case isDrivePath(p):
		rest := strings.ReplaceAll(p[3:], "/", `\`)
		if rest == "" {
			rest = `\`
		}
		return strings.ToUpper(p[1:2]) + ":" + rest, true
	case u.Host != "" && u.Host != "localhost":
		return `\\` + u.Host + strings.ReplaceAll(p, "/", `\`), true
	}
	return filepath.FromSlash(p), true
}

// pathToURI converts a file system path to a file: URI (file:///D:/x).
func pathToURI(path string) string {
	p := strings.ReplaceAll(path, `\`, "/")
	if strings.HasPrefix(p, "//") {
		rest := p[2:]
		host, tail := rest, ""
		if i := strings.IndexByte(rest, '/'); i >= 0 {
			host, tail = rest[:i], rest[i:]
		}
		return (&url.URL{Scheme: "file", Host: host, Path: tail}).String()
	}
	if !strings.HasPrefix(p, "/") {
		p = "/" + p
	}
	return (&url.URL{Scheme: "file", Path: p}).String()
}

// pathKey normalises a path for use as an overlay key: cleaned, and
// case-folded on Windows (R-12-DISK case rules aside, the file system is
// case-insensitive there).
func pathKey(path string) string {
	k := filepath.Clean(path)
	if runtime.GOOS == "windows" {
		k = strings.ToLower(k)
	}
	return k
}
