package lower

import (
	"go/ast"
	"go/parser"
	"go/token"
	"os"
	"path/filepath"
	"sort"
	"strings"
	"testing"

	"bravac/lower/facts"
	"bravac/lower/ir"
)

// raisers are the lowerer's ways to fail at run time, and the functions
// that may use each (docs/spec/design/llvm_facts_design.md 5.2): a check fails only through
// emitCheckFailure, which checkBranch, emitCheck and emitCheckNot reach;
// every other use is not a check, and says why.
var raisers = map[string]map[string]string{
	"emitPanicMsg": {
		"emitCheckFailure": "the check emitter",
		"emitPanicStub":    "a path the lowering does not implement: no condition is tested",
	},
	"emitRaise": {
		"emitCheckFailure":   "the check emitter",
		"emitPanicMsg":       "a catalogue panic, for the check emitter and the stubs",
		"raiseStmt":          "a `panic` statement",
		"raiseTyped":         "a `panic` statement with a typed payload",
		"lowerFunctionNamed": "the stub of a body-less function: no condition is tested",
		"lazyRaise":          "a lazy generator's reported panic: an allocation, or the body's panic resumed",
	},
	"emitFatal": {
		"emitCheckFailure": "the check emitter (an external's ensure)",
	},
	// a raise written as text: the stack check, whose branch is
	// checkBrLine's, and the passes that read the mark
	"p6RaiseMark": {
		"emitRaise":       "the raise call itself",
		"emitStackChecks": "the stack check's failure block (its branch is checkBrLine's)",
		"p6Text":          "reads the mark",
		"scan":            "reads the mark",
		"rewriteBody":     "reads the mark",
		"statusDef":       "reads the mark",
		"runtimeFacts":    "reads the mark",
	},
}

// TestNoFailureBranchOutsideEmitCheck is F4's test (docs/spec/design/llvm_facts_design.md
// section 9): no code of the lowerer fails at run time but the check
// emitter and the named non-checks.
func TestNoFailureBranchOutsideEmitCheck(t *testing.T) {
	files, err := filepath.Glob("*.go")
	if err != nil {
		t.Fatal(err)
	}
	fset := token.NewFileSet()
	var bad []string
	for _, name := range files {
		if strings.HasSuffix(name, "_test.go") {
			continue
		}
		src, err := os.ReadFile(name)
		if err != nil {
			t.Fatal(err)
		}
		f, err := parser.ParseFile(fset, name, src, 0)
		if err != nil {
			t.Fatal(err)
		}
		for _, d := range f.Decls {
			fd, ok := d.(*ast.FuncDecl)
			if !ok || fd.Body == nil {
				continue
			}
			ast.Inspect(fd.Body, func(n ast.Node) bool {
				var used string
				switch x := n.(type) {
				case *ast.SelectorExpr:
					used = x.Sel.Name
				case *ast.Ident:
					if x.Name == "p6RaiseMark" {
						used = x.Name
					}
				}
				allowed, watched := raisers[used]
				if watched && allowed[fd.Name.Name] == "" {
					bad = append(bad, fset.Position(n.Pos()).String()+": "+used+" in "+fd.Name.Name)
				}
				return true
			})
		}
	}
	sort.Strings(bad)
	for _, b := range bad {
		t.Errorf("a failure outside the check emitter (docs/spec/design/llvm_facts_design.md 5.2): %s", b)
	}
}

// TestCheckForms checks the two forms of a check's failure edge (7.3)
// through the validator: Keep raises; ProofGuarded reads @brava.proven and
// goes to an unreachable resting on V1, which modes none and check turn
// into the process's end.
func TestCheckForms(t *testing.T) {
	saved := facts.TestProofGuard(facts.CheckIndex)
	defer saved()
	for _, mode := range []ir.Mode{ir.ModeNormal, ir.ModeNone, ir.ModeCheck} {
		for _, kind := range []facts.CheckKind{facts.CheckIndex, facts.CheckRange} {
			l := p6StatusLowerer(nil, nil)
			l.declaredExterns = map[string]bool{}
			l.b.Mod.Mode = mode
			l.b.Mod.CheckUnreachable = "@brava_check_unreachable"
			l.b.NewFunctionSig(ir.Signature{Ret: "void", Name: "@f", Params: []ir.Param{{Type: "i1", Name: "%c"}}}, "@f")
			l.b.StartBlock("entry")
			l.emitCheck(kind, "%c", failIndex)
			l.b.Emit("ret void")
			text := l.b.Mod.String()
			guarded := kind == facts.CheckIndex && mode != ir.ModeNone
			if got := strings.Contains(text, "load i1, ptr @brava.proven"); got != guarded {
				t.Errorf("%s, %s: reads @brava.proven = %v, want %v:\n%s", mode, kind, got, guarded, text)
			}
			if !strings.Contains(text, "!prof") {
				t.Errorf("%s, %s: no failure-weight hint:\n%s", mode, kind, text)
			}
			if guarded && mode == ir.ModeCheck && !strings.Contains(text, "call void @brava_check_unreachable()") {
				t.Errorf("%s: the discharged edge does not end the process:\n%s", mode, text)
			}
		}
	}
}
