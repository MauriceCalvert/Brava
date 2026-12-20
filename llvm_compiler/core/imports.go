package core

import (
	"fmt"

	"bravac/check"
	"bravac/parse"
)

// Functions of the other units a program loads (findings #1390, #1392). A call of a
// function of the Core or of a loaded package that has a Brava body is a call of a
// function of the program: its body is translated in its own unit's scope
// (`inUnitOf`), named `Package.function`. A bodiless function is a library intrinsic
// that library.go gives its meaning, or the call is outside the translation.

// crOf: the check result of the unit that declares fd.
func (t *translator) crOf(fd *parse.FunctionDecl) *check.CheckResult {
	if o := t.others[fd]; o != nil {
		return o
	}
	return t.cr
}

// importName names the function fd of another unit, once: `Package.name`, an
// overload with a `__k` suffix. ok is false for a function the translation cannot
// take: one of this unit, or one with no Brava body.
func (t *translator) importName(fd *parse.FunctionDecl) (string, bool) {
	if t.proof || fd == nil || t.others[fd] == nil || fd.Body == nil || fd.IsExternal || fd.IsSeparate {
		return "", false
	}
	if t.impNames == nil {
		t.impNames = map[string]bool{}
	}
	base := fd.Name.Name
	pkg := t.libPkg[fd]
	if pkg == "" {
		pkg = fd.Gateway
	}
	if pkg != "" {
		base = pkg + "." + base
	}
	name := base
	for k := 2; t.impNames[name]; k++ {
		name = fmt.Sprintf("%s__%d", base, k)
	}
	t.impNames[name] = true
	t.fnName[fd] = name
	return name, true
}

// inUnitOf runs f with the translator reading the unit that declares fd.
func (t *translator) inUnitOf(fd *parse.FunctionDecl, f func()) {
	t.withCR(t.others[fd], f)
}

// withCR runs f with the translator reading the unit cr (nil: the current one).
func (t *translator) withCR(cr *check.CheckResult, f func()) {
	if cr == nil || cr == t.cr {
		f()
		return
	}
	saved := t.cr
	t.cr = cr
	if t.unitSeen == nil {
		t.unitSeen = map[*check.CheckResult]bool{}
	}
	if !t.unitSeen[cr] {
		t.unitSeen[cr] = true
		for _, sc := range cr.Scopes {
			for _, syms := range sc.Symbols {
				for _, s := range syms {
					if s != nil && s.Decl != nil {
						t.declSym[s.Decl] = append(t.declSym[s.Decl], s)
					}
				}
			}
		}
	}
	f()
	t.cr = saved
}
