package main

import (
	"unicode"

	"bravac/parse"
)

// Evaluation does not depend on build state (R-12-CONST-13, finding #1474).
// A unit read from its interface has no function bodies, so a package
// constant of a reading unit that calls a function can be evaluated only if
// every package it uses is read from its source. Whether a unit is read from
// its interface depends on what an earlier build left in the output
// directory, so the driver decides by the unit's text alone: a unit one of
// whose package constants may call a function reads every package it uses
// from source, and the packages those read in turn (ctx.forceSource).

// operationsEvaluatedInPlace are the universe operations the compile-time
// evaluator performs itself, so a constant using only them calls no
// function body.
var operationsEvaluatedInPlace = map[string]bool{"count": true, "append": true, "say": true}

// unitConstantsMayCall reports whether a package constant of pkg may call a
// function body: a call of a lower-case name or of a member (a package
// function or a method form) that is not evaluated in place, or, in a unit
// declaring a class, any construction (a constructor body is a function).
func unitConstantsMayCall(pkg *parse.Package) bool {
	hasClass := false
	var consts []*parse.ConstDecl
	note := func(n parse.Node) {
		switch d := n.(type) {
		case *parse.ConstDecl:
			consts = append(consts, d)
		case *parse.ClassDecl:
			hasClass = true
		}
	}
	for _, f := range pkg.Files {
		for _, d := range f.Decls {
			if pd, ok := d.(*parse.PackageDecl); ok {
				for _, m := range pd.Decls {
					note(m)
				}
				continue
			}
			note(d) // a program unit's top level
		}
	}
	for _, cd := range consts {
		if cd.Init == nil {
			continue
		}
		found := false
		parse.Walk(cd.Init, func(n parse.Node) {
			call, ok := n.(*parse.CallExpr)
			if !ok || found {
				return
			}
			switch f := call.Func.(type) {
			case *parse.IdentExpr:
				name := f.Name.Name
				if operationsEvaluatedInPlace[name] {
					return
				}
				if unicode.IsLower(rune(name[0])) || (hasClass && name != "List" && name != "Set" && name != "Map") {
					found = true
				}
			case *parse.MemberExpr:
				if !operationsEvaluatedInPlace[f.Member.Name] {
					found = true
				}
			}
		})
		if found {
			return true
		}
	}
	return false
}
