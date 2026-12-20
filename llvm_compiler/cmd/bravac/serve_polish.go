package main

// Workspace symbols and rule-id links of the language-server loop
// (docs/spec/design/language_server_m8_design.md).

import (
	"os"
	"path/filepath"
	"regexp"
	"sort"
	"strconv"
	"strings"
)

type serveWorkspaceSymbol struct {
	Name      string   `json:"name"`
	Kind      int      `json:"kind"`
	Container string   `json:"container,omitempty"`
	URI       string   `json:"uri"`
	Range     lspRange `json:"range"`
}

// subsequence reports whether the letters of q occur in order in name,
// ignoring case: the usual symbol-picker match.
func subsequence(q, name string) bool {
	q, name = strings.ToLower(q), strings.ToLower(name)
	i := 0
	for j := 0; j < len(name) && i < len(q); j++ {
		if name[j] == q[i] {
			i++
		}
	}
	return i == len(q)
}

// workspaceSymbols lists the declarations of every unit the server has
// checked so far (the files that were opened and the packages they use
// from the same tree) whose name matches the query, at most 200.
func (s *server) workspaceSymbols(query string) []serveWorkspaceSymbol {
	out := []serveWorkspaceSymbol{}
	seen := map[*checkedUnit]bool{}
	var keys []string
	for k := range s.units {
		keys = append(keys, k)
	}
	sort.Strings(keys)
	for _, k := range keys {
		cu := s.units[k]
		if cu == nil || seen[cu] {
			continue
		}
		seen[cu] = true
		for _, f := range cu.files {
			uri := s.uriFor(f)
			var walk func(list []serveSymbol, container string)
			walk = func(list []serveSymbol, container string) {
				for _, sym := range list {
					if query == "" || subsequence(query, sym.Name) {
						out = append(out, serveWorkspaceSymbol{sym.Name, sym.Kind, container, uri, sym.SelectionRange})
					}
					walk(sym.Children, sym.Name)
				}
			}
			walk(s.symbols(uri), "")
		}
	}
	// exact and prefix matches first, then by name
	lq := strings.ToLower(query)
	rank := func(n string) int {
		l := strings.ToLower(n)
		switch {
		case l == lq:
			return 0
		case strings.HasPrefix(l, lq):
			return 1
		}
		return 2
	}
	sort.SliceStable(out, func(i, j int) bool { return rank(out[i].Name) < rank(out[j].Name) })
	if len(out) > 200 {
		out = out[:200]
	}
	return out
}

type serveLink struct {
	Range  lspRange `json:"range"`
	Target string   `json:"target"`
	Tip    string   `json:"tip"`
}

var ruleIDRe = regexp.MustCompile(`R-[0-9]{2}-[A-Za-z0-9_]+-[0-9]+`)

// specDir finds docs/spec above a source file.
func specDir(from string) string {
	dir := filepath.Dir(from)
	for i := 0; i < 12; i++ {
		d := filepath.Join(dir, "docs", "spec")
		if st, err := os.Stat(d); err == nil && st.IsDir() {
			return d
		}
		parent := filepath.Dir(dir)
		if parent == dir {
			break
		}
		dir = parent
	}
	return ""
}

// ruleLocation returns the spec file and 1-based line where rule id is
// stated: the `<!-- R-.. -->` marker, else the first mention.
func ruleLocation(spec, id string) (string, int) {
	chapter := id[2:4]
	matches, _ := filepath.Glob(filepath.Join(spec, chapter+"_*.md"))
	for _, m := range matches {
		b, err := os.ReadFile(m)
		if err != nil {
			continue
		}
		first := 0
		for i, l := range strings.Split(string(b), "\n") {
			if !strings.Contains(l, id) {
				continue
			}
			if strings.Contains(l, "<!-- "+id) {
				return m, i + 1
			}
			if first == 0 {
				first = i + 1
			}
		}
		if first > 0 {
			return m, first
		}
	}
	return "", 0
}

// ruleLinks makes every rule id (R-07-STRUCT-8) in a comment a link to its
// statement in docs/spec.
func (s *server) ruleLinks(uri string) []serveLink {
	out := []serveLink{}
	path, ok := uriToPath(uri)
	if !ok {
		return out
	}
	spec := specDir(path)
	if spec == "" {
		return out
	}
	text := s.fileText(path)
	li := newLineIndex(text)
	cache := map[string]string{}
	off := 0
	for _, line := range strings.SplitAfter(text, "\n") {
		hash := strings.Index(line, "#")
		if hash >= 0 {
			for _, m := range ruleIDRe.FindAllStringIndex(line, -1) {
				if m[0] < hash {
					continue
				}
				id := line[m[0]:m[1]]
				target, ok := cache[id]
				if !ok {
					if file, n := ruleLocation(spec, id); file != "" {
						target = pathToURI(file) + "#L" + strconv.Itoa(n)
					}
					cache[id] = target
				}
				if target == "" {
					continue
				}
				out = append(out, serveLink{
					Range:  lspRange{li.offsetToPos(off + m[0]), li.offsetToPos(off + m[1])},
					Target: target, Tip: "Open " + id + " in the specification"})
			}
		}
		off += len(line)
	}
	return out
}
