package lower

import (
	"go/ast"
	"go/parser"
	"go/token"
	"os"
	"path/filepath"
	"regexp"
	"sort"
	"strings"
	"testing"
)

// W5 of docs/spec/design/rc_reliability.md section 3: no ownership decision keyed by a
// callee's name. The compiler decides every copy, drop and in-place update
// by the form of an expression and the kind of its callee symbol (the
// OIR's one calling convention: every callable borrows its arguments and
// returns its result owned, D-RC-12; an in-place update is the run-time
// count's, D-RC-4), never by a table of callee names. docs/implement/rc_migration_plan.md
// P11 deleted the old lowering's thirteen name-keyed tables and rules and
// the checker's sharing analysis; this test pins the count at zero.
//
// It fails when
//   - one of the deleted tables or predicates is declared again anywhere in
//     the lowerer, the OIR or the checker (closed list: their names);
//   - the lowerer or the OIR declares a package-level table keyed by a
//     string whose name speaks of ownership (own, borrow, retain, held,
//     keep, dup, drop, clone, consume, fresh);
//   - a function of the lowerer or the OIR whose name speaks of ownership
//     compares a callee's name with a string literal.
//
// The checker's legality rules about retention (R-00-MUTABLE-21's
// parameterRetains, R-16's callback rule) are language rules, not
// reference-count decisions, and the Static profile's allocation tables
// (alloc.go) say what allocates (docs/implement/rc_migration_plan.md 6.3): neither is in
// scope.

// w5Deleted are the name-keyed ownership tables and predicates P11 deleted.
var w5Deleted = []string{
	// lower/chan_holders.go (now held.go), lower/chan_ends.go: the old lowering's
	// classification of reads, results and temporaries
	"ownedHeld", "ownedHeldCall", "ownedEndCall", "libraryCall", "readOnlyCoreOps",
	"freshCollResult", "retainRead", "ownValue", "ownLibResult", "markHolderBorrows",
	"markHolderBorrowsIn", "markHolderArgBorrows", "markCtorFieldBorrows", "markHeld",
	"holdBorrow", "heldRef", "retainStoredBorrows", "storesElements", "preLowerLibTemps",
	"lowerCallDroppingTemps", "lowerComparingTemps", "lowerReadOfTemp", "cloneHeld",
	"trackHolder", "assignHeld", "holderFollowed", "markEndBorrows", "trackEnd",
	"sendHeld", "oirNoOldOwnership",
	// check/liveness.go, check/store_unique.go: the dead-value and
	// sharing analyses and their tables
	"AnalyzeDeadValue", "LivenessResult", "analyzeSharing", "collectionMutationOps",
	"libraryQueries", "keepsBeyondResult", "InPlaceEligible", "StoreInPlace",
	"InitClone", "ForSnapshot", "LoopClone", "DestructureClone", "collInPlace",
}

// w5Vocab: the words of a reference-count decision. (A Releasable's
// `release` is a language protocol, R-15-WITH-1, and a releasing map
// update the operation's own meaning, R-15-WITH-10: which operation a
// call is may be read from its name; what the call owns may not.)
var w5Vocab = regexp.MustCompile(`(?i)(own|borrow|retain|held|keep|dup|drop|clone|consum|fresh)`)

func w5Files(t *testing.T, dirs ...string) map[string]*ast.File {
	t.Helper()
	fs := token.NewFileSet()
	out := map[string]*ast.File{}
	for _, d := range dirs {
		ents, err := os.ReadDir(d)
		if err != nil {
			t.Fatal(err)
		}
		for _, e := range ents {
			n := e.Name()
			if !strings.HasSuffix(n, ".go") || strings.HasSuffix(n, "_test.go") {
				continue
			}
			p := filepath.Join(d, n)
			f, err := parser.ParseFile(fs, p, nil, 0)
			if err != nil {
				t.Fatal(err)
			}
			out[p] = f
		}
	}
	return out
}

// declaredNames lists every top-level function, type, variable and
// constant, every method and every struct field of f.
func declaredNames(f *ast.File) []string {
	var names []string
	for _, d := range f.Decls {
		switch x := d.(type) {
		case *ast.FuncDecl:
			names = append(names, x.Name.Name)
		case *ast.GenDecl:
			for _, s := range x.Specs {
				switch y := s.(type) {
				case *ast.TypeSpec:
					names = append(names, y.Name.Name)
					if st, ok := y.Type.(*ast.StructType); ok {
						for _, fl := range st.Fields.List {
							for _, n := range fl.Names {
								names = append(names, n.Name)
							}
						}
					}
				case *ast.ValueSpec:
					for _, n := range y.Names {
						names = append(names, n.Name)
					}
				}
			}
		}
	}
	return names
}

func TestW5NoOwnershipByCalleeName(t *testing.T) {
	var found []string
	deleted := map[string]bool{}
	for _, n := range w5Deleted {
		deleted[n] = true
	}
	for p, f := range w5Files(t, ".", "../oir", "../check") {
		for _, n := range declaredNames(f) {
			if deleted[n] {
				found = append(found, p+": "+n+" (a deleted name-keyed ownership table or predicate)")
			}
		}
	}
	for p, f := range w5Files(t, ".", "../oir") {
		for _, d := range f.Decls {
			switch x := d.(type) {
			case *ast.GenDecl:
				for _, s := range x.Specs {
					vs, ok := s.(*ast.ValueSpec)
					if !ok {
						continue
					}
					for i, n := range vs.Names {
						if i >= len(vs.Values) || !w5Vocab.MatchString(n.Name) {
							continue
						}
						if cl, ok := vs.Values[i].(*ast.CompositeLit); ok {
							if mt, ok := cl.Type.(*ast.MapType); ok {
								if id, ok := mt.Key.(*ast.Ident); ok && id.Name == "string" {
									found = append(found, p+": "+n.Name+" (a table keyed by name, of ownership)")
								}
							}
						}
					}
				}
			case *ast.FuncDecl:
				if x.Body == nil || !w5Vocab.MatchString(x.Name.Name) {
					continue
				}
				if comparesCalleeName(x.Body) {
					found = append(found, p+": "+x.Name.Name+" (an ownership decision by a callee's name)")
				}
			}
		}
	}
	sort.Strings(found)
	if len(found) > 0 {
		t.Errorf("W5: %d ownership decisions keyed by a callee's name (the expected count is zero):\n%s",
			len(found), strings.Join(found, "\n"))
	}
}

// comparesCalleeName reports a body that compares a call's callee name
// (a `.Name.Name` / `.Member.Name` selector, or the result of
// callNameAndPkg / calleeIdent / calleeName) with a string literal, in an
// `==` / `!=` or a `switch` with string-literal cases.
func comparesCalleeName(body *ast.BlockStmt) bool {
	nameExpr := func(e ast.Expr) bool {
		switch x := e.(type) {
		case *ast.SelectorExpr:
			if x.Sel.Name == "Name" {
				if inner, ok := x.X.(*ast.SelectorExpr); ok && (inner.Sel.Name == "Name" || inner.Sel.Name == "Member") {
					return true
				}
			}
		case *ast.CallExpr:
			if id, ok := x.Fun.(*ast.Ident); ok && (id.Name == "calleeIdent" || id.Name == "calleeName") {
				return true
			}
		}
		return false
	}
	namesFromCall := map[string]bool{}
	strLit := func(e ast.Expr) bool {
		bl, ok := e.(*ast.BasicLit)
		return ok && bl.Kind == token.STRING
	}
	isName := func(e ast.Expr) bool {
		if nameExpr(e) {
			return true
		}
		id, ok := e.(*ast.Ident)
		return ok && namesFromCall[id.Name]
	}
	hit := false
	ast.Inspect(body, func(n ast.Node) bool {
		switch x := n.(type) {
		case *ast.AssignStmt:
			// `name, pkg := l.callNameAndPkg(x)`
			if len(x.Rhs) == 1 {
				if c, ok := x.Rhs[0].(*ast.CallExpr); ok {
					if sel, ok := c.Fun.(*ast.SelectorExpr); ok && sel.Sel.Name == "callNameAndPkg" && len(x.Lhs) > 0 {
						if id, ok := x.Lhs[0].(*ast.Ident); ok {
							namesFromCall[id.Name] = true
						}
					}
				}
			}
		case *ast.BinaryExpr:
			if (x.Op == token.EQL || x.Op == token.NEQ) &&
				((isName(x.X) && strLit(x.Y)) || (isName(x.Y) && strLit(x.X))) {
				hit = true
			}
		case *ast.SwitchStmt:
			if x.Tag != nil && isName(x.Tag) {
				for _, s := range x.Body.List {
					if cc, ok := s.(*ast.CaseClause); ok {
						for _, e := range cc.List {
							if strLit(e) {
								hit = true
							}
						}
					}
				}
			}
		}
		return !hit
	})
	return hit
}

// TestW5Falsifiable: the scan finds a decision keyed by a callee's name
// (the project's rule: a validator is falsifiable).
func TestW5Falsifiable(t *testing.T) {
	src := `package p
func ownedResult(x *CallExpr) bool {
	name, _ := l.callNameAndPkg(x)
	switch name {
	case "append", "put":
		return true
	}
	return false
}
func keepsArg(c *CallExpr) bool { return c.Func.(*MemberExpr).Member.Name == "send" }
func emitAdd(c *CallExpr) bool { return c.Func.(*MemberExpr).Member.Name == "add" }
`
	f, err := parser.ParseFile(token.NewFileSet(), "p.go", src, 0)
	if err != nil {
		t.Fatal(err)
	}
	var hits []string
	for _, d := range f.Decls {
		if fd, ok := d.(*ast.FuncDecl); ok && w5Vocab.MatchString(fd.Name.Name) && comparesCalleeName(fd.Body) {
			hits = append(hits, fd.Name.Name)
		}
	}
	if strings.Join(hits, ",") != "ownedResult,keepsArg" {
		t.Errorf("W5 scan: got %v, want ownedResult and keepsArg (emitAdd names no ownership)", hits)
	}
}
