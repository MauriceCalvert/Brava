// astenumerate scans parse/ast.go for all concrete AST node types and
// cross-references each against three coverage sources:
//
//	Lowerer  — does a case branch for this type exist in lower/stmt.go,
//	           lower/expr.go, or lower/decl.go?
//	Spec     — does the type name (or a prose equivalent) appear in
//	           specs/07_lowering.md?
//	IR test  — does at least one file in test/ir/ relate to this node?
//
// Nodes are classified into five categories:
//
//	decl      — top-level declaration
//	stmt      — statement
//	expr      — expression
//	typeexpr  — type expression
//	internal  — dual-role, error placeholder, or implementation helper
//
// Structural declaration nodes (containers whose children are lowered
// individually, or type-system nodes consumed by the checker) are
// annotated STRUCT rather than flagged as gaps.
//
// Usage (from llvm_compiler directory):
//
//	go run ./cmd/astenumerate
package main

import (
	"fmt"
	"go/ast"
	"go/parser"
	"go/token"
	"os"
	"path/filepath"
	"sort"
	"strings"
)

const (
	catDecl     = "decl"
	catStmt     = "stmt"
	catExpr     = "expr"
	catTypeExpr = "typeexpr"
	catInternal = "internal"
)

type nodeInfo struct {
	name         string
	category     string
	structural   bool // decl container or checker-only node — not flagged
	proseAliases []string
	lowerer      string // YES | STUB | NO
	spec         string // YES | NO
	irtest       string // YES | NO
	t2           string // YES | NO — has irvalidate Tier-2 structural check
	flagged      bool
}

func main() {
	nodes, err := extractNodes("parse/ast.go")
	if err != nil {
		fmt.Fprintf(os.Stderr, "parse error: %v\n", err)
		os.Exit(1)
	}

	lowererSrc := readAll("lower/stmt.go", "lower/expr.go", "lower/decl.go")
	checkerSrc := readAll("check/resolve.go")
	specSrc := readAll("specs/07_lowering.md")
	irFiles := listFiles("test/ir")
	e2eFiles := listFiles("test/e2e")
	t2Files := extractT2Files("cmd/irvalidate/checks.go")

	for i := range nodes {
		n := &nodes[i]
		// TypeExpr nodes are resolved by the checker (resolve.go), not the
		// lowerer. Use the checker source for their coverage check.
		src := lowererSrc
		if n.category == catTypeExpr {
			src = checkerSrc
		}
		n.lowerer = checkLowerer(n.name, src)
		n.spec = checkSpecWithAliases(n.name, specSrc, n.proseAliases)
		n.irtest = checkIRTest(n.name, irFiles, e2eFiles)
		n.t2 = checkT2(n.name, irFiles, t2Files)
		if n.category != catInternal && !n.structural {
			n.flagged = n.lowerer == "NO" || n.spec == "NO"
		}
	}

	order := map[string]int{catDecl: 0, catStmt: 1, catExpr: 2, catTypeExpr: 3, catInternal: 4}
	sort.Slice(nodes, func(i, j int) bool {
		oi, oj := order[nodes[i].category], order[nodes[j].category]
		if oi != oj {
			return oi < oj
		}
		return nodes[i].name < nodes[j].name
	})

	const hdr = "%-30s %-10s %-8s %-7s %-6s %-6s %-5s %s\n"
	const row = "%-30s %-10s %-8s %-7s %-6s %-6s %-5s %s\n"
	fmt.Printf(hdr, "Node", "Category", "Notes", "Impl", "Spec", "IRTest", "T2", "Flag")
	fmt.Println(strings.Repeat("-", 90))

	var total, gaps, stubs, structural int
	for _, n := range nodes {
		notes := ""
		if n.structural {
			notes = "STRUCT"
		}
		flag := ""
		if n.flagged {
			flag = "*"
		}
		fmt.Printf(row, n.name, n.category, notes, n.lowerer, n.spec, n.irtest, n.t2, flag)

		if n.category != catInternal {
			if n.structural {
				structural++
			} else {
				total++
				if n.flagged {
					gaps++
				}
				if n.lowerer == "STUB" {
					stubs++
				}
			}
		}
	}

	fmt.Println(strings.Repeat("-", 90))
	fmt.Printf("Structural (not flagged): %d   Non-structural: %d   Gaps (*): %d   Stubs: %d\n",
		structural, total, gaps, stubs)
}

func extractNodes(path string) ([]nodeInfo, error) {
	fset := token.NewFileSet()
	f, err := parser.ParseFile(fset, path, nil, 0)
	if err != nil {
		return nil, err
	}

	marks := map[string]string{
		"declMark": catDecl,
		"stmtMark": catStmt,
		"exprMark": catExpr,
		"typeMark": catTypeExpr,
	}

	// internal: error placeholders and implementation helpers.
	internal := map[string]bool{
		"BadExpr":           true,
		"BadDecl":           true,
		"StringLiteralDecl": true,
		// TypedVarDecl and MutableVarDecl embed both declMark and stmtMark
		// → classified as internal to avoid double-reporting.
	}

	// structuralDecls: declaration nodes the lowerer intentionally does not
	// switch on.  Either the node is a container whose children are lowered
	// individually (PackageDecl, ClassDecl, GroupDecl, GatewayDecl) or it is
	// a type-system or deferred node consumed entirely by the checker and
	// producing no IR today.
	structuralDecls := map[string]bool{
		"ClassDecl":         true, // methods lowered individually as FunctionDecls
		"GroupDecl":         true, // constructor emitted on demand; no struct IR
		"PackageDecl":       true, // namespace wrapper; children lowered individually
		"UseDecl":           true, // resolved at import time; no IR
		"SubtypeDecl":       true, // type-checker only; no IR
		"ContractDecl":      true, // erased by monomorphisation; no IR
		"CallbackDecl":      true, // phase 4: ring-buffer trampoline
		"YieldFunctionDecl": true, // phase 4: state-machine transform
	}

	// specProseAliases maps AST node names to prose keywords that appear in
	// 07_lowering.md even when the Go type name does not.  This eliminates
	// the false-positive "spec=NO" readings for well-documented constructs
	// whose spec entry uses the Brava keyword rather than the Go struct name.
	specProseAliases := map[string][]string{
		"NameBindStmt":       {"assignment", "name bind", "lowerAssign"},
		"CompoundAssignStmt": {"compound assign", "compound-assign", "+=", "compoundOp"},
		"DestructureStmt":    {"destructure", "DestructureStmt"},
		"IfStmt":             {"if statement", "if/else", "lowerIf"},
		"WhileStmt":          {"while loop", "while statement", "lowerWhile"},
		"ExprStmt":           {"expression statement", "ExprStmt", "lowerExpr"},
		"AssertStmt":         {"assert", "assertion", "lowerAssert"},
		"ExitWhenStmt":       {"exit when", "exit_when", "ExitWhen"},
		"NextWhenStmt":       {"next when", "next_when", "NextWhen"},
		"YieldFromStmt":      {"yield from", "yield_from", "YieldFrom"},
		"BinaryExpr":         {"binary", "arithmetic", "comparison"},
		"UnaryExpr":          {"unary", "negation", "lowerUnary"},
		"BoolLit":            {"boolean", "bool literal", "BoolLit"},
		"NoneLit":            {"none", "null", "NoneLit"},
		"CharLiteral":        {"char", "character", "charLiteral"},
		"RealLiteral":        {"real", "float", "double", "RealLiteral"},
		"StringLiteral":      {"string literal", "string_new", "f-string", "lowerString"},
		"SafeNavExpr":        {"safe navigation", "safe nav", "x?."},
		"ExternalFunction":   {"external function", "gateway function", "is external", "ExternalFunction"},
		"EnumType":           {"enum", "enumeration", "i8 ordinal"},
		"NamedType":          {"named type", "NamedType", "type name"},
		"RefType":            {"reference", "@T", "nullable"},
		"ParamType":          {"parameterised", "parameterized", "List(", "Map("},
		"RangeType":          {"range type", "subrange", "bounded range"},
		"ApproxType":         {"approximate", "approx", "float", "double", "Real"},
		"ExactType":          {"exact decimal", "exact type", "i128", "digits"},
		"FuncType":           {"function type", "FuncType", "func type"},
		"ConstrainedType":    {"constrained type", "ConstrainedType", "constraint"},
		"UnionTypeBody":      {"union type", "tagged union", "discriminant"},
	}

	var nodes []nodeInfo
	for _, decl := range f.Decls {
		gd, ok := decl.(*ast.GenDecl)
		if !ok {
			continue
		}
		for _, spec := range gd.Specs {
			ts, ok := spec.(*ast.TypeSpec)
			if !ok {
				continue
			}
			st, ok := ts.Type.(*ast.StructType)
			if !ok {
				continue
			}
			name := ts.Name.Name

			cats := map[string]bool{}
			for _, field := range st.Fields.List {
				if len(field.Names) != 0 {
					continue
				}
				var typeName string
				if id, ok := field.Type.(*ast.Ident); ok {
					typeName = id.Name
				}
				if cat, ok := marks[typeName]; ok {
					cats[cat] = true
				}
			}
			if len(cats) == 0 {
				continue
			}

			cat := catDecl
			for _, c := range []string{catStmt, catExpr, catTypeExpr, catDecl} {
				if cats[c] {
					cat = c
					break
				}
			}
			if len(cats) > 1 {
				cat = catInternal
			}
			if internal[name] {
				cat = catInternal
			}

			ni := nodeInfo{
				name:         name,
				category:     cat,
				structural:   structuralDecls[name],
				proseAliases: specProseAliases[name],
			}
			nodes = append(nodes, ni)
		}
	}
	return nodes, nil
}

func checkLowerer(name, src string) string {
	if !strings.Contains(src, name) {
		return "NO"
	}
	idx := strings.Index(src, "*parse."+name)
	if idx < 0 {
		idx = strings.Index(src, name)
	}
	if idx < 0 {
		return "NO"
	}
	window := src[idx:]
	if end := 300; end < len(window) {
		window = window[:end]
	}
	hasTODO := strings.Contains(window, "TODO")
	hasEmit := strings.Contains(window, ".Emit(") || strings.Contains(window, "emitRT")
	if hasTODO && !hasEmit {
		return "STUB"
	}
	return "YES"
}

func checkSpec(name, src string) string {
	return checkSpecWithAliases(name, src, nil)
}

func checkSpecWithAliases(name, src string, aliases []string) string {
	if strings.Contains(src, name) {
		return "YES"
	}
	stripped := strings.TrimSuffix(strings.TrimSuffix(strings.TrimSuffix(name, "Stmt"), "Expr"), "Decl")
	if stripped != "" && strings.Contains(strings.ToLower(src), strings.ToLower(stripped)) {
		return "YES"
	}
	srcLow := strings.ToLower(src)
	for _, alias := range aliases {
		if strings.Contains(srcLow, strings.ToLower(alias)) {
			return "YES"
		}
	}
	return "NO"
}

// checkIRTest looks for a file in test/ir or test/e2e whose name
// contains a recognisable substring derived from the node name.
// ir files are preferred (more precise); e2e files are a fallback.
// Separate keyword prefixes are tried so compound names like "ExitWhenStmt"
// match files named "exit_when" (keyword "exit") as well as "exitwhen".
func checkIRTest(name string, irFiles, e2eFiles []string) string {
	keyword := nodeKeyword(name)
	if len(keyword) < 2 {
		return "NO"
	}
	candidates := keywordCandidates(keyword)
	for _, set := range [][]string{irFiles, e2eFiles} {
		for _, f := range set {
			base := filepath.Base(f)
			for _, c := range candidates {
				if strings.Contains(base, c) {
					return "YES"
				}
			}
		}
	}
	return "NO"
}

// checkT2 reports whether any IR test file that matches the node also
// has a Tier-2 structural assertion registered in cmd/irvalidate/checks.go.
func checkT2(name string, irFiles []string, t2Files map[string]bool) string {
	keyword := nodeKeyword(name)
	if len(keyword) < 2 {
		return "NO"
	}
	candidates := keywordCandidates(keyword)
	for _, f := range irFiles {
		base := filepath.Base(f)
		for _, c := range candidates {
			if strings.Contains(base, c) && t2Files[base] {
				return "YES"
			}
		}
	}
	return "NO"
}

// nodeKeyword strips exactly ONE of the standard node-name suffixes
// (Stmt, Expr, Decl) from name and lowercases the result. Stripping
// only one suffix prevents "ExprStmt" from double-stripping to "".
// The "type" suffix is stripped as a second pass only when the result
// is at least 4 characters — this converts "rangetype"→"range" while
// preventing "subtype"→"sub" (which would create spurious matches).
func nodeKeyword(name string) string {
	kw := name
	for _, suf := range []string{"Stmt", "Expr", "Decl"} {
		if s := strings.TrimSuffix(kw, suf); s != kw {
			kw = s
			break
		}
	}
	kw = strings.ToLower(kw)
	kw = strings.TrimSuffix(kw, "literal")
	kw = strings.TrimSuffix(kw, "lit")
	kw = strings.TrimSuffix(kw, "body")
	preFinal := kw
	kw = strings.TrimSuffix(kw, "type")
	if len(kw) < 4 { // "sub", "ref", "func" etc. are too short to be useful
		kw = preFinal
	}
	return kw
}

// keywordCandidates returns the keyword plus useful shorter forms.
// "compoundassign" → ["compoundassign", "compound"]
// "exitwhen"       → ["exitwhen", "exit"]
// "yieldfrom"      → ["yieldfrom", "yield"]
// "namebind"       → ["namebind", "name"]
// "externalfunction" → ["externalfunction", "external"]
func keywordCandidates(kw string) []string {
	out := []string{kw}
	// Split at common compound boundaries (hardcoded for the AST names
	// that appear in this project).
	splits := map[string]string{
		"compoundassign":   "compound",
		"exitwhen":         "exit",
		"nextwhen":         "next",
		"yieldfrom":        "yield",
		"namebind":         "name",
		"externalfunction": "external",
		"mutablevar":       "mutable", // MutableVarDecl → mutable_var / mutable_assign
		"reftype":          "ref",     // RefType → type_ref_byte (kept explicit since "ref" is 3 chars)
		"approx":           "real",    // ApproxType → type_real64
		"named":            "type",    // NamedType → type_* files
		"union":            "union",   // UnionTypeBody → type_union
		"exact":            "exact",   // ExactType → type_exact
		"constrained":      "type",    // ConstrainedType → type_* files
		// "safenav" intentionally has no short alias: "safe" would match
		// t103_integral_safe_arith.brava which is unrelated. SafeNavExpr
		// has no dedicated test yet and should correctly report NO.
	}
	if short, ok := splits[kw]; ok {
		out = append(out, short)
	}
	return out
}

func readAll(paths ...string) string {
	var sb strings.Builder
	for _, p := range paths {
		if b, err := os.ReadFile(p); err == nil {
			sb.Write(b)
		}
	}
	return sb.String()
}

// extractT2Files reads cmd/irvalidate/checks.go and returns a set of
// IR test filenames that have Tier-2 structural assertions registered.
// It looks for lines of the form `"filename.brava": {`.
func extractT2Files(path string) map[string]bool {
	set := make(map[string]bool)
	b, err := os.ReadFile(path)
	if err != nil {
		return set
	}
	for _, line := range strings.Split(string(b), "\n") {
		line = strings.TrimSpace(line)
		if !strings.Contains(line, ".brava") {
			continue
		}
		// Extract the quoted filename: `"stmt_if_else.brava":` → "stmt_if_else.brava"
		start := strings.Index(line, `"`)
		if start < 0 {
			continue
		}
		rest := line[start+1:]
		end := strings.Index(rest, `"`)
		if end < 0 {
			continue
		}
		name := rest[:end]
		if strings.HasSuffix(name, ".brava") {
			set[name] = true
		}
	}
	return set
}

func listFiles(dir string) []string {
	var out []string
	_ = filepath.Walk(dir, func(p string, info os.FileInfo, err error) error {
		if err == nil && !info.IsDir() {
			out = append(out, p)
		}
		return nil
	})
	return out
}
