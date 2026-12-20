package main

import (
	"fmt"
	"os"
	"regexp"
	"sort"
	"strings"

	"bravac/lower/ir"
)

// checkAgreement is the declaration agreement check before the whole-program
// link (docs/spec/design/llvm_facts_design.md 6.5): every function a module declares and
// another defines must have the same result and parameter types in both. The
// link would merge a disagreeing pair without a word (IR linking takes the
// definition and rewrites the calls through it), and a call that passes the
// wrong types is undefined, so a mismatch is a build error naming both
// modules. The runtime's module is one of the inputs, so a unit's runtime
// declarations are held to the runtime's definitions here (their promises
// are held to runtime.facts where the lowerer declares them, declSig).
// Attributes are not compared: a declaration may carry fewer, and the link
// keeps the definition's. A module whose text is missing is refused by the
// seal check before this runs.
func checkAgreement(inputs []string) error {
	type site struct {
		sig    string
		module string
	}
	defs := map[string]site{}
	decls := map[string][]site{}
	gdefs := map[string]site{}    // a defined global: the text after `global `/`constant `
	gdecls := map[string][]site{} // an external global: its type
	for _, in := range inputs {
		mod := sealedModuleOf(in)
		data, err := os.ReadFile(mod)
		if err != nil {
			return fmt.Errorf("agreement: %w", err)
		}
		for _, line := range strings.Split(string(data), "\n") {
			line = strings.TrimRight(line, "\r")
			var head string
			isDef := false
			switch {
			case strings.HasPrefix(line, "define "):
				head, isDef = strings.TrimPrefix(line, "define "), true
				if i := strings.LastIndex(head, " {"); i >= 0 {
					head = head[:i]
				}
			case strings.HasPrefix(line, "declare "):
				head = strings.TrimPrefix(line, "declare ")
			default:
				if m := globalRe.FindStringSubmatch(line); m != nil && !strings.HasPrefix(m[1], "llvm.") {
					words := " " + m[2] + " "
					switch {
					case strings.Contains(words, " external "):
						gdecls[m[1]] = append(gdecls[m[1]], site{leadingType(m[4]), mod})
					case !strings.Contains(words, " internal ") && !strings.Contains(words, " private "):
						gdefs[m[1]] = site{m[4], mod}
					}
				}
				continue
			}
			sig, err := ir.ParseSignature(head)
			if err != nil || strings.HasPrefix(sig.Name, "@llvm.") {
				continue
			}
			if isDef && sig.Internal() {
				continue
			}
			s := site{typesOf(sig), mod}
			if isDef {
				defs[sig.Name] = s
			} else {
				decls[sig.Name] = append(decls[sig.Name], s)
			}
		}
	}
	var bad []string
	for name, ds := range decls {
		def, ok := defs[name]
		if !ok {
			continue
		}
		for _, d := range ds {
			if d.sig != def.sig {
				bad = append(bad, fmt.Sprintf("%s: declared %s in %s, defined %s in %s",
					name, d.sig, d.module, def.sig, def.module))
			}
		}
	}
	for name, ds := range gdecls {
		def, ok := gdefs[name]
		if !ok {
			continue
		}
		for _, d := range ds {
			if !strings.HasPrefix(def.sig, d.sig+" ") && def.sig != d.sig {
				bad = append(bad, fmt.Sprintf("@%s: declared global %s in %s, defined %s in %s",
					name, d.sig, d.module, def.sig, def.module))
			}
		}
	}
	if len(bad) > 0 {
		sort.Strings(bad)
		return fmt.Errorf("link: E_LINK_AGREEMENT: %d declaration(s) disagree with their definition: %s",
			len(bad), strings.Join(bad, "; "))
	}
	return nil
}

// globalRe reads a global's line: its name, the words before `global` or
// `constant` (linkage, thread_local, ...), the keyword, and the rest (the
// type, then the initialiser of a definition).
var globalRe = regexp.MustCompile(`^@([A-Za-z0-9_.$]+) = (.*?)\b(global|constant) (.+)$`)

// typesOf is a signature's result and parameter types, without names or
// attributes.
func typesOf(s ir.Signature) string {
	ps := make([]string, len(s.Params))
	for i, p := range s.Params {
		ps[i] = p.Type
	}
	return s.Ret + " (" + strings.Join(ps, ", ") + ")"
}

// leadingType is the type a global's declaration starts with: the text up
// to its first comma outside the type's brackets (`{ ptr, ptr }, align 8`).
func leadingType(s string) string {
	depth := 0
	for i := 0; i < len(s); i++ {
		switch s[i] {
		case '{', '[', '<', '(':
			depth++
		case '}', ']', '>', ')':
			depth--
		case ',':
			if depth == 0 {
				return s[:i]
			}
		}
	}
	return s
}
