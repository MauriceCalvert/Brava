package pkg

import (
	"bufio"
	"fmt"
	"sort"
	"strings"

	"bravac/check"
	"bravac/parse"
)

// RefDef is one entry of an interface's reference list (format version 5,
// R-12-MULTIFILE-13): a function or a constant the unit declares, named by
// its package, name and parameter types, and what it references.
type RefDef struct {
	Name  string
	Const bool
	Refs  []RefEdge
}

// RefEdge is one reference: Kind is `call`, `value` or `const`, Target the
// referenced function's or constant's name, Contract whether the name stands
// in a contract.
type RefEdge struct {
	Kind     string
	Target   string
	Contract bool
}

// RefName is the name a reference list gives the function or constant n:
// `Package.name(T1, T2)` for a function (its parameter types as written) and
// `Package.NAME` for a constant. ok is false for a declaration of no unit the
// table knows (a nested function, a gateway's function).
func RefName(t *check.EffectTable, n parse.Node) (string, bool) {
	if t == nil {
		return "", false
	}
	pkg, ok := t.DeclPkg[n]
	if !ok {
		return "", false
	}
	switch d := n.(type) {
	case *parse.ConstDecl:
		return qualified(pkg, d.Name.Name), true
	case *parse.FunctionDecl:
		ps := make([]string, len(d.Params))
		for i, p := range d.Params {
			ps[i] = renderTypeExpr(p.Typ)
			if p.TypeParam != nil {
				ps[i] = "type " + p.TypeParam.Name.Name
			}
		}
		return qualified(pkg, d.Name.Name) + "(" + strings.Join(ps, ", ") + ")", true
	}
	return "", false
}

// qualified is name under its package; a program file with no package
// names its functions bare.
func qualified(pkg, name string) string {
	if pkg == "" {
		return name
	}
	return pkg + "." + name
}

// recordReferences fills iface.Refs from the unit's reference lists.
func recordReferences(cr *check.CheckResult, iface *Interface) {
	iface.Refs = ReferenceList(cr)
}

// ReferenceList is the reference list of a checked unit, sorted by name so
// it does not depend on the order the checker met the declarations in.
func ReferenceList(cr *check.CheckResult) []RefDef {
	if cr == nil || cr.Effects == nil {
		return nil
	}
	var out []RefDef
	for n, refs := range cr.References {
		name, ok := RefName(cr.Effects, n)
		if !ok {
			continue
		}
		_, isConst := n.(*parse.ConstDecl)
		def := RefDef{Name: name, Const: isConst}
		seen := map[RefEdge]bool{}
		for _, r := range refs {
			target, ok := RefName(cr.Effects, r.Target)
			if r.Named != "" {
				target, ok = "*."+r.Named, true
			}
			if !ok {
				continue
			}
			e := RefEdge{Kind: r.Kind.String(), Target: target, Contract: r.Contract}
			if !seen[e] {
				seen[e] = true
				def.Refs = append(def.Refs, e)
			}
		}
		sort.Slice(def.Refs, func(i, j int) bool {
			a, b := def.Refs[i], def.Refs[j]
			if a.Target != b.Target {
				return a.Target < b.Target
			}
			if a.Kind != b.Kind {
				return a.Kind < b.Kind
			}
			return !a.Contract && b.Contract
		})
		out = append(out, def)
	}
	sort.Slice(out, func(i, j int) bool {
		a, b := out[i], out[j]
		if a.Const != b.Const {
			return !a.Const
		}
		return a.Name < b.Name
	})
	return out
}

// wildcard is the pattern a by-name reference holds: `*.enqueue(PriorityQueue`
// matches every function of that name whose first parameter's type has that
// head.
const wildcard = "*."

// matchesNamed reports whether the function name fn (`Pkg.enqueue(q:
// PriorityQueue(T), ...)` as RefName renders it) answers the pattern.
func matchesNamed(fn, pattern string) bool {
	open := strings.Index(fn, "(")
	if open < 0 {
		return false
	}
	head := fn[:open]
	if i := strings.LastIndex(head, "."); i >= 0 {
		head = head[i+1:]
	}
	if strings.HasSuffix(pattern, "(") {
		return head+"(" == pattern // no head known: any function of the name
	}
	return head+"("+firstParamTypeHead(fn[open+1:]) == pattern
}

// firstParamTypeHead is the type name a parameter list starts with, up to a
// `(`, a `,` or the closing `)`.
func firstParamTypeHead(params string) string {
	if i := strings.IndexAny(params, "(,)"); i >= 0 {
		return params[:i]
	}
	return params
}

// Reachable is every function and constant the lists reach from roots: the
// roots, and the target of every edge of a name reached, whatever the kind
// of the edge and whether it stands in a contract (a proof reads a contract's
// names as it reads a body's). A by-name edge (`*.name(Head`) reaches every
// function it matches. A name no list defines (a function the compiler
// provides) is reached and has no edges.
func Reachable(roots []string, lists ...[]RefDef) map[string]bool {
	edges := map[string][]RefEdge{}
	var funcs []string
	for _, l := range lists {
		for _, d := range l {
			// a consumer's slot and its provider's function share a name
			if _, defined := edges[d.Name]; !defined && !d.Const {
				funcs = append(funcs, d.Name)
			}
			edges[d.Name] = append(edges[d.Name], d.Refs...)
		}
	}
	seen := map[string]bool{}
	work := append([]string(nil), roots...)
	for len(work) > 0 {
		n := work[len(work)-1]
		work = work[:len(work)-1]
		if seen[n] {
			continue
		}
		seen[n] = true
		for _, e := range edges[n] {
			if strings.HasPrefix(e.Target, wildcard) {
				for _, fn := range funcs {
					if matchesNamed(fn, e.Target[len(wildcard):]) && !seen[fn] {
						work = append(work, fn)
					}
				}
			} else if !seen[e.Target] {
				work = append(work, e.Target)
			}
		}
	}
	return seen
}

// writeRefs writes the reference list: `refs function NAME` or
// `refs constant NAME`, then one indented line per edge, `call TARGET`,
// `value TARGET` or `const TARGET`, with `contract ` before the kind of an
// edge a contract holds.
func writeRefs(bw *bufio.Writer, refs []RefDef) {
	for _, r := range refs {
		word := "function"
		if r.Const {
			word = "constant"
		}
		fmt.Fprintf(bw, "refs %s %s\n", word, r.Name)
		for _, e := range r.Refs {
			prefix := ""
			if e.Contract {
				prefix = "contract "
			}
			fmt.Fprintf(bw, "    %s%s %s\n", prefix, e.Kind, e.Target)
		}
	}
	if len(refs) > 0 {
		fmt.Fprintln(bw)
	}
}

// readRefs reads the `refs` entry that starts at lines[i]; it returns the
// entry and the index of the first line after it.
func readRefs(lines []string, i int) (RefDef, int, error) {
	head := strings.TrimSpace(lines[i])
	rest := strings.TrimPrefix(head, "refs ")
	var def RefDef
	switch {
	case strings.HasPrefix(rest, "function "):
		def.Name = strings.TrimSpace(strings.TrimPrefix(rest, "function "))
	case strings.HasPrefix(rest, "constant "):
		def.Name, def.Const = strings.TrimSpace(strings.TrimPrefix(rest, "constant ")), true
	default:
		return def, i, fmt.Errorf("pkg: bad `refs` line %d %q", i+1, head)
	}
	if def.Name == "" {
		return def, i, fmt.Errorf("pkg: `refs` line %d names nothing", i+1)
	}
	i++
	for i < len(lines) {
		line := lines[i]
		if !strings.HasPrefix(line, "    ") && !strings.HasPrefix(line, "\t") {
			break
		}
		t := strings.TrimSpace(line)
		e := RefEdge{}
		if strings.HasPrefix(t, "contract ") {
			e.Contract, t = true, strings.TrimSpace(strings.TrimPrefix(t, "contract "))
		}
		kind, target := splitOnceSpace(t, " ")
		target = strings.TrimSpace(target)
		if (kind != "call" && kind != "value" && kind != "const") || target == "" {
			return def, i, fmt.Errorf("pkg: bad reference line %d %q", i+1, t)
		}
		e.Kind, e.Target = kind, target
		def.Refs = append(def.Refs, e)
		i++
	}
	return def, i, nil
}
