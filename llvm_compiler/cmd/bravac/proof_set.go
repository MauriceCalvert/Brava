package main

// proof_set.go — the functions and constants a program proves. R-00-VERIFY-9
// proves the program of R-00-VERIFY-2, which is what an executable holds
// (R-14-REACH-1) and what its contracts name; the set is walked over the
// units' reference lists (R-12-MULTIFILE-13), from the program's entry.

import (
	"fmt"
	"os"
	"sort"
	"strings"

	"bravac/parse"
	pkgiface "bravac/pkg"
)

// proofSetHook, when set (tests), is told the set a link wrote and every name
// the units' lists declare.
var proofSetHook func(set, declared map[string]bool)

// proofSetPath is where the set is written: beside the image.
func proofSetPath(image string) string { return image + ".proof" }

// referenceList is the unit's reference list: the one its interface states,
// else the one its checker recorded.
func (cf *compiledFile) referenceList() []pkgiface.RefDef {
	if cf.fromInterface {
		return cf.refs
	}
	return pkgiface.ReferenceList(cf.cr)
}

// proofRoots are the names a proof starts from in the unit cf: its `main`,
// and, for a unit with none (a library build), every public function.
func proofRoots(cf *compiledFile) []string {
	if cf == nil || cf.cr == nil || cf.cr.Effects == nil {
		return nil
	}
	var mains, public []string
	visit := func(fd *parse.FunctionDecl, public_ bool) {
		name, ok := pkgiface.RefName(cf.cr.Effects, fd)
		if !ok {
			return
		}
		if fd.Name.Name == "main" && len(fd.Params) == 0 {
			mains = append(mains, name)
		}
		if public_ {
			public = append(public, name)
		}
	}
	for _, d := range cf.file.Decls {
		switch n := d.(type) {
		case *parse.FunctionDecl:
			visit(n, true)
		case *parse.PackageDecl:
			for i, m := range n.Decls {
				if fd, ok := m.(*parse.FunctionDecl); ok {
					visit(fd, i < len(n.Visibilities) && n.Visibilities[i] == parse.VisPublic)
				}
			}
		}
	}
	if len(mains) > 0 {
		return mains
	}
	return public
}

// programProofSet is the set the program rooted at user proves: every name
// reached from its roots over the reference lists of all the units the
// invocation holds.
func programProofSet(user *compiledFile, ctx *compileContext) map[string]bool {
	var lists [][]pkgiface.RefDef
	for _, cf := range ctx.compiledFiles {
		if cf != nil && cf.cr != nil {
			lists = append(lists, cf.referenceList())
		}
	}
	set := pkgiface.Reachable(proofRoots(user), lists...)
	if proofSetHook != nil {
		declared := map[string]bool{}
		for _, l := range lists {
			for _, d := range l {
				declared[d.Name] = true
			}
		}
		proofSetHook(set, declared)
	}
	return set
}

// writeProofSet writes the set beside the image, one name per line in name
// order after a header, the way the reachability report is written.
func writeProofSet(user *compiledFile, ctx *compileContext, image string) error {
	set := programProofSet(user, ctx)
	names := make([]string, 0, len(set))
	for n := range set {
		names = append(names, n)
	}
	sort.Strings(names)
	var b strings.Builder
	fmt.Fprintf(&b, "brava-proof-set 1\nroots %s\nnames %d\n", strings.Join(proofRoots(user), " "), len(names))
	for _, n := range names {
		b.WriteString(n + "\n")
	}
	return os.WriteFile(proofSetPath(image), []byte(b.String()), 0o644)
}
