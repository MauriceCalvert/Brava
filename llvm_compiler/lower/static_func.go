package lower

import (
	"fmt"
	"strings"

	"bravac/check"
	"bravac/parse"
)

// staticFuncRecord is the constant closure record a static function value
// is: the record of the top-level function (functionValueV), or, for a
// function Parse's map wraps (sv.Adapt), the constant adapter record taking
// and giving a ParsedValue (valueAdapterOf). A function of a consumed
// package is lowered under that package's CheckResult (foreignExtern), as a
// constant's initialiser is (lowerConstGetter). Finding #1474.
func (l *lowerer) staticFuncRecord(sv *check.StaticValue) string {
	sym := sv.Func
	fd, ok := sym.Decl.(*parse.FunctionDecl)
	if !ok {
		panic("lower: a static function value without a declaration (finding #1474)")
	}
	if l.cr.Symbols[fd] != sym {
		found := false
		for _, ext := range l.externs {
			if ext.CR != nil && ext.CR.Symbols[fd] == sym {
				savedCR, savedForeign, savedHome, savedPkg := l.cr, l.foreignInstCR, l.homeCR, l.pkg
				if l.homeCR == nil {
					l.homeCR = l.cr
				}
				l.cr, l.foreignInstCR, l.pkg = ext.CR, ext.CR, ext.Pkg.Name
				defer func() { l.cr, l.foreignInstCR, l.homeCR, l.pkg = savedCR, savedForeign, savedHome, savedPkg }()
				found = true
				break
			}
		}
		if !found {
			panic(fmt.Sprintf("lower: the function %s of a static value is in no unit of this build (finding #1474)", sym.Name))
		}
	}
	v, ok := l.functionValueV(sym)
	if !ok || !strings.HasPrefix(v.reg, "@") {
		panic(fmt.Sprintf("lower: the function %s has no constant closure record (finding #1474)", sym.Name))
	}
	if sv.Kernel {
		// Kernel's CPU runner of the kernel f (§17.48, R-17-KERNEL-11)
		return l.kernelRunnerRecord(sym, v.reg)
	}
	if sv.Adapt {
		return l.valueAdapterOf(v, sym.Type, nil)
	}
	return v.reg
}
