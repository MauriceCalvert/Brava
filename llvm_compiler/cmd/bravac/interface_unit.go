package main

// interface_unit.go — a unit compiled from its interface file
// (R-12-MULTIFILE-9, R-00-VERIFY-5, R-00-VERIFY-6). A consumer compiles
// against a used unit's records; when the unit's cached artefacts are
// current, the driver reads the unit from its .bravai instead of its source
// (tryCacheHitSkip). The interface is turned back into Brava source
// (pkg Interface.Source: the public functions' signatures and contracts,
// the `return e` expressions and generic bodies it records, the non-public
// declarations those name), which is parsed, resolved and checked like any
// package, so the proof of a consumer reads a callee's contract, an
// expression-bodied predicate and a generic's body from the interface
// exactly as it reads them from the source.

import (
	"fmt"
	"os"
	"path/filepath"
	"strconv"
	"strings"

	"bravac/check"
	"bravac/diag"
	"bravac/parse"
	pkgiface "bravac/pkg"
)

// unitName is the name a unit's interface records: the package's dotted
// name, or the stem of a program unit.
func unitName(pkg *parse.Package, stem string) string {
	for _, f := range pkg.Files {
		if pd := filePackageDecl(f); pd != nil && len(pd.Name) > 0 {
			parts := make([]string, len(pd.Name))
			for i, id := range pd.Name {
				parts[i] = id.Name
			}
			return strings.Join(parts, ".")
		}
	}
	return stem
}

// declSources gives the interface writer the file and source bytes of each
// declaration of pkg (pkg.Unit.Source); a declaration of no known file has
// none, and its entry is marked to compile from source.
func declSources(pkg *parse.Package) func(parse.Node) (string, []byte, bool) {
	fileOf := map[parse.Node]*parse.File{}
	for _, zone := range [][]parse.PackageEntry{pkg.Public, pkg.Internal, pkg.Private} {
		for _, e := range zone {
			fileOf[e.Decl] = e.File
		}
	}
	if pkg.IsProgramUnit && len(pkg.Files) == 1 {
		for _, d := range pkg.Files[0].Decls {
			fileOf[d] = pkg.Files[0]
		}
	}
	read := map[string][]byte{}
	return func(n parse.Node) (string, []byte, bool) {
		f := fileOf[n]
		if f == nil || f.Name == "" {
			return "", nil, false
		}
		b, ok := read[f.Name]
		if !ok {
			var err error
			if b, err = os.ReadFile(f.Name); err != nil {
				b = nil
			}
			read[f.Name] = b
		}
		return f.Name, b, b != nil
	}
}

// interfaceCacheable reports why the unit iface describes cannot be read
// from its interface, "" when it can. Its public surface must be functions
// only (the reconstruction states no type, group, class, contract or
// constant), each one an ordinary Brava function whose entry carries every
// text a consumer reads (no linkage mark), with no overloaded name (an
// overload's symbol depends on declarations the interface does not hold).
// Under the proof, the unit must have been proven by this language version:
// its interface then carries the proof's records too (R-00-VERIFY-9).
func interfaceCacheable(iface *pkgiface.Interface, prove bool) string {
	if len(iface.Classes) > 0 || len(iface.Contracts) > 0 || len(iface.Instantiations) > 0 {
		return "its public surface has classes, contracts or instantiations"
	}
	// the public types, groups, units and scales are stated by their
	// recorded texts (finding #1090, item B; format version 3); a unit
	// whose texts could not be taken is read from source
	if len(iface.Public) != len(iface.Types)+len(iface.Groups)+len(iface.Units) {
		return "its public types, groups, units or scales have no recorded source text"
	}
	// each constant is stated by its static value; one with none (a
	// value the compiler evaluates at its read) needs the unit's source
	for _, c := range iface.Constants {
		if !c.Static || c.Literal == "" || c.Digest == "" || c.Type == "" {
			return fmt.Sprintf("constant %s has no static value its interface states", c.Name)
		}
	}
	seen := map[string]bool{}
	for _, f := range iface.Funcs {
		if f.Linkage != "" {
			return fmt.Sprintf("function %s has linkage %s", f.Name, f.Linkage)
		}
		if seen[f.Name] {
			return fmt.Sprintf("function %s is overloaded", f.Name)
		}
		seen[f.Name] = true
		if len(f.PanicTypes) == 1 && f.PanicTypes[0] == "any" {
			return fmt.Sprintf("function %s has a panic set the interface does not name", f.Name)
		}
	}
	if prove && !iface.ProvenUnder(languageVersion) {
		return "the unit was not proven by this language version against the interfaces it uses"
	}
	return ""
}

// interfaceUnit compiles the unit cached at bravaiPath from its interface
// iface alone. dir is the unit's directory, stem its artefact stem. The
// interface's Brava text is parsed (its file name is bravaiPath), the public
// functions with no recorded body are marked parse.FunctionDecl.Interface,
// the package is resolved and checked, and the records its text does not
// state — purity, panic set, allocation summary, the proof's pure set and
// the parameters each function retains — are taken from the interface.
func interfaceUnit(iface *pkgiface.Interface, bravaiPath, cacheKey, dir, stem string, ctx *compileContext) (*compiledFile, error) {
	if why := interfaceCacheable(iface, ctx.flags.prove); why != "" {
		return nil, fmt.Errorf("%s: %s", bravaiPath, why)
	}
	text, origins := iface.Source()
	file, pdiags := parse.Parse([]byte(text), bravaiPath)
	if diag.HasErrors(pdiags) {
		return nil, fmt.Errorf("%s: the interface's text does not parse: %s", bravaiPath, diag.Report(pdiags, []byte(text)))
	}
	pkg, err := wrapAsPackage(file, filepath.Join(dir, filepath.Base(bravaiPath)), stem)
	if err != nil {
		return nil, err
	}
	var fds []*parse.FunctionDecl
	for _, e := range pkg.Public {
		if fd, ok := e.Decl.(*parse.FunctionDecl); ok {
			fd.Interface = fd.Body == nil
			fds = append(fds, fd)
		}
	}
	if len(fds) != len(iface.Funcs) {
		return nil, fmt.Errorf("%s: the interface's text declares %d public functions, its entries %d", bravaiPath, len(fds), len(iface.Funcs))
	}
	cr := check.NewCheckResult()
	cr.RuntimeUnit = ctx.isRuntimeUnit(cacheKey, pkg.Name, false)
	cr.Effects = ctx.effectTable()
	cr.ProofPure = map[*parse.FunctionDecl]bool{}
	for i, fd := range fds {
		cr.Effects.Facts[fd] = recordedEffects(iface.Package, iface.Funcs[i])
	}
	scope, rdiags := check.ResolveWithLoader(pkg, check.BuildUniverse(), cr, &driverLoader{ctx: ctx})
	if diag.HasErrors(rdiags) {
		return nil, fmt.Errorf("%s: %s", bravaiPath, diag.Report(rdiags, []byte(text)))
	}
	if cdiags := check.CheckWithOptions(pkg, scope, cr, true); diag.HasErrors(cdiags) {
		return nil, fmt.Errorf("%s: %s", bravaiPath, diag.Report(cdiags, []byte(text)))
	}
	// each constant's rebuilt value is the recorded one: the digest of the
	// value the literal folds to must be the producer's, else the unit's
	// layout may differ and it is read from source
	cds := map[string]*parse.ConstDecl{}
	for _, e := range pkg.Public {
		if cd, ok := e.Decl.(*parse.ConstDecl); ok {
			cds[cd.Name.Name] = cd
		}
	}
	if len(cds) != len(iface.Constants) {
		return nil, fmt.Errorf("%s: the interface's text declares %d constants, its entries %d", bravaiPath, len(cds), len(iface.Constants))
	}
	for _, c := range iface.Constants {
		sv := check.StaticConst(cr, cds[c.Name])
		if sv == nil {
			return nil, fmt.Errorf("%s: constant %s is not static data in the interface's text", bravaiPath, c.Name)
		}
		if got := check.StaticDigest(sv); got != c.Digest {
			return nil, fmt.Errorf("%s: constant %s rebuilds to a different static value than the interface recorded", bravaiPath, c.Name)
		}
	}
	// each type's layout, recomputed from the restated declarations, is
	// the recorded one (value representation design, section 9)
	if err := checkRecordedLayouts(bravaiPath, iface, pkg, cr); err != nil {
		return nil, err
	}
	inner := packageScope(pkg, cr)
	for i, fd := range fds {
		f := iface.Funcs[i]
		if fd.Name.Name != f.Name {
			return nil, fmt.Errorf("%s: public function %d is %s in the text, %s in the entries", bravaiPath, i+1, fd.Name.Name, f.Name)
		}
		cr.PurityOf[fd] = f.Pure
		var panics []*check.TypeInfo
		for _, n := range f.PanicTypes {
			sym := (*check.Symbol)(nil)
			if inner != nil {
				sym = inner.Lookup(n)
			}
			if sym == nil || sym.Kind != check.SymType || sym.Type == nil {
				return nil, fmt.Errorf("%s: panic type %s of %s does not resolve in the package", bravaiPath, n, f.Name)
			}
			panics = append(panics, sym.Type)
		}
		cr.PanicOf[fd] = panics
		cr.Effects.Facts[fd] = recordedEffects(iface.Package, f)
		// The parameters it retains, as its interface records them, in
		// place of the body it may not have (R-00-MUTABLE-22, #901).
		mask := f.RetainsMask()
		if !f.RetentionChecked {
			// Older source-less interfaces could miss indirect calls.
			// They can be consumed with conservative retention.
			for i := range mask {
				mask[i] = true
			}
		}
		cr.Effects.Retains[fd] = mask
		delete(cr.Effects.RetentionDependencies, fd)
		delete(cr.Effects.BorrowDependencies, fd)
		if len(f.BorrowsIf) != 0 {
			sym := cr.Symbols[fd]
			if sym == nil || sym.Type == nil {
				return nil, fmt.Errorf("%s: function %s has no resolved signature for borrows_if", bravaiPath, f.Name)
			}
			for _, dep := range f.BorrowsIf {
				if dep.Callback >= len(sym.Type.Params) {
					return nil, fmt.Errorf("%s: function %s has a borrows_if dependency outside its signature", bravaiPath, f.Name)
				}
				callback := sym.Type.Params[dep.Callback]
				if callback == nil || callback.Kind != check.TkFunc || dep.Argument >= len(callback.Params) {
					return nil, fmt.Errorf("%s: function %s has a borrows_if dependency outside its callback signature", bravaiPath, f.Name)
				}
			}
			if cr.Effects.BorrowDependencies == nil {
				cr.Effects.BorrowDependencies = make(map[*parse.FunctionDecl][]check.RetentionDependency)
			}
			cr.Effects.BorrowDependencies[fd] = f.BorrowsIf
		}
		if len(f.RetainsIf) != 0 {
			sym := cr.Symbols[fd]
			if sym == nil || sym.Type == nil {
				return nil, fmt.Errorf("%s: function %s has no resolved signature for retains_if", bravaiPath, f.Name)
			}
			for _, dep := range f.RetainsIf {
				if dep.Parameter >= len(sym.Type.Params) || dep.Callback >= len(sym.Type.Params) {
					return nil, fmt.Errorf("%s: function %s has a retains_if dependency outside its signature", bravaiPath, f.Name)
				}
				callback := sym.Type.Params[dep.Callback]
				if callback == nil || callback.Kind != check.TkFunc || dep.Argument >= len(callback.Params) {
					return nil, fmt.Errorf("%s: function %s has a retains_if dependency outside its callback signature", bravaiPath, f.Name)
				}
			}
			if cr.Effects.RetentionDependencies == nil {
				cr.Effects.RetentionDependencies = make(map[*parse.FunctionDecl][]check.RetentionDependency)
			}
			cr.Effects.RetentionDependencies[fd] = f.RetainsIf
		}
		// The parameters it takes by move (finding #1277), when stated.
		if len(f.Owns) > 0 {
			if cr.Effects.Owned == nil {
				cr.Effects.Owned = map[*parse.FunctionDecl][]bool{}
			}
			cr.Effects.Owned[fd] = f.OwnsMask()
		}
		// The fact that it raises nothing (finding #1072), when stated.
		if f.NoRaise {
			if cr.Effects.NoRaise == nil {
				cr.Effects.NoRaise = map[*parse.FunctionDecl]bool{}
			}
			cr.Effects.NoRaise[fd] = true
		}
		if fd.Interface {
			cr.ProofPure[fd] = f.ProofPure
		}
	}
	if ctx.interfaceTexts == nil {
		ctx.interfaceTexts = map[string]interfaceText{}
	}
	ctx.interfaceTexts[bravaiPath] = interfaceText{text: text, origins: origins}
	return &compiledFile{
		proved:        iface.ProvenUnder(languageVersion),
		srcPath:       cacheKey,
		stem:          stem,
		pkg:           pkg,
		file:          pkg.Synthesize(),
		cr:            cr,
		bravaiPath:    bravaiPath,
		isStdlib:      true,
		publicSymbols: extractPublicSymbols(scope, cr),
		fromInterface: true,
		refs:          iface.Refs,
	}, nil
}

// layoutMismatchError: a type's layout recomputed from the declarations an
// interface restates differs from the layout the interface records. It is
// a build error, never a reason to read the unit from source: either
// layout used silently would be wrong for some unit already compiled
// against the other (value representation design, section 9).
type layoutMismatchError struct {
	msg string
}

func (e *layoutMismatchError) Error() string { return e.msg }

// checkRecordedLayouts recomputes, for each layout iface records, the
// layout of the type of that name the restated package declares, and
// compares the records. A recorded type the text does not declare, or
// declares twice, is not checked. Classes are not checked: a unit with a
// public class is read from source (interfaceCacheable).
func checkRecordedLayouts(bravaiPath string, iface *pkgiface.Interface, pkg *parse.Package, cr *check.CheckResult) error {
	byName := map[string][]*check.TypeInfo{}
	publicGroup := map[*check.TypeInfo]bool{}
	for zi, zone := range [][]parse.PackageEntry{pkg.Public, pkg.Internal, pkg.Private} {
		for _, e := range zone {
			var name string
			switch d := e.Decl.(type) {
			case *parse.TypeDecl:
				name = d.Name.Name
			case *parse.SubtypeDecl:
				name = d.Name.Name
			case *parse.GroupDecl:
				name = d.Name.Name
			case *parse.ClassDecl:
				name = d.Name.Name
			default:
				continue
			}
			sym := cr.Symbols[e.Decl]
			if sym == nil || sym.Kind != check.SymType || sym.Type == nil {
				continue
			}
			byName[name] = append(byName[name], sym.Type)
			if _, ok := e.Decl.(*parse.GroupDecl); ok && zi == 0 {
				publicGroup[sym.Type] = true
			}
		}
	}
	lz := check.NewLayouter(check.DefaultTarget)
	for _, rec := range iface.Layouts {
		ts := byName[rec.Name]
		if len(ts) != 1 || ts[0].Kind == check.TkClass {
			continue
		}
		got := pkgiface.LayoutDefOf(rec.Name, lz.LayoutOf(ts[0]), publicGroup[ts[0]])
		if got.Line() != rec.Line() {
			return &layoutMismatchError{fmt.Sprintf(
				"%s: the layout of type %s differs from the one its interface records:\n  recorded:   %s\n  recomputed: %s",
				bravaiPath, rec.Name, rec.Line(), got.Line())}
		}
	}
	return nil
}

// recordedEffects: the allocation summary an interface entry records
// (R-12-MULTIFILE-9, R-14-NOALLOC-3): a consumer's steady-state walk reads
// it in place of the body.
func recordedEffects(pkgName string, f pkgiface.FuncDef) *check.AllocFact {
	ef := &check.AllocFact{}
	chain := []string{pkgName + "." + f.Name}
	if f.Allocates {
		ef.Alloc = &check.Witness{Op: "an operation that may allocate (its interface marks it allocating)", Chain: chain}
	}
	if f.Indirect {
		ef.Indirect = &check.Witness{Op: "a call through a function value (its interface marks it indirect)", Chain: chain}
	}
	if f.Recursive {
		ef.Cycle = pkgName + "." + f.Name + " (its interface marks it recursive)"
	}
	if f.LibraryAxiom {
		ef.Axiom = &check.Witness{Op: "an operation whose proof rests on a library axiom (its interface marks it)", Chain: chain}
	}
	return ef
}

// packageScope: the scope of the package declaration of pkg's synthesized
// file, where the package's own and imported names resolve.
func packageScope(pkg *parse.Package, cr *check.CheckResult) *check.Scope {
	for _, d := range pkg.Synthesize().Decls {
		if pd, ok := d.(*parse.PackageDecl); ok {
			return cr.Scopes[pd]
		}
	}
	return nil
}

// place renders the position "<file>:<offset>" as "<file>:<line>:<column>".
// A position in the Brava text a unit was read from its interface with
// names the line of the unit's source the recorded block came from
// (interfaceText); otherwise the file is read.
func (ctx *compileContext) place(s string) string {
	i := strings.LastIndex(s, ":")
	if i < 0 {
		return s
	}
	path := s[:i]
	off, err := strconv.Atoi(s[i+1:])
	if err != nil {
		return s
	}
	if it, ok := ctx.interfaceTexts[path]; ok {
		if file, line, col, ok := it.origin(off); ok {
			return file + ":" + strconv.Itoa(line) + ":" + strconv.Itoa(col)
		}
		return s
	}
	b, err := os.ReadFile(path)
	if err != nil || off > len(b) {
		return s
	}
	line, col := lineCol(b, off)
	return path + ":" + strconv.Itoa(line) + ":" + strconv.Itoa(col)
}

// sourceFile: the file of the unit's source a position "<file>:<offset>"
// lies in, the recorded block's origin for an interface text.
func (ctx *compileContext) sourceFile(s string) string {
	i := strings.LastIndex(s, ":")
	if i < 0 {
		return s
	}
	path := s[:i]
	if it, ok := ctx.interfaceTexts[path]; ok {
		if off, err := strconv.Atoi(s[i+1:]); err == nil {
			if file, _, _, ok := it.origin(off); ok {
				return file
			}
		}
	}
	return path
}

// origin maps an offset of the text to the unit's source file, line and
// column; ok is false outside the recorded blocks.
func (it interfaceText) origin(off int) (string, int, int, bool) {
	if off > len(it.text) {
		return "", 0, 0, false
	}
	line, col := lineCol([]byte(it.text), off)
	for _, o := range it.origins {
		if line >= o.Line && line < o.Line+o.Lines && o.File != "" {
			return o.File, o.FileLine + line - o.Line, col, true
		}
	}
	return "", 0, 0, false
}

// lineCol: the 1-based line and column of offset off in b.
func lineCol(b []byte, off int) (int, int) {
	line, col := 1, 1
	for _, c := range b[:off] {
		if c == '\n' {
			line++
			col = 1
		} else {
			col++
		}
	}
	return line, col
}
