package main

import (
	"fmt"
	"hash/crc32"
	"os"
	"path/filepath"
	"regexp"
	"strconv"
	"strings"

	"bravac/check"
	"bravac/core"
	"bravac/diag"
	"bravac/parse"
	"bravac/prove"
)

// proofRunHook, when set (tests), is told each unit the proof runs on.
var proofRunHook func(stem string)

// proveUnit runs the proof layer (finding #427 phase 1) over one checked
// unit: the unit is translated to Featherweight core terms in proof mode
// (core.TranslateForProof: every function, the surface constructs the core
// does not have as opaque terms) and each function is proven by package
// prove, the Go port of lean/featherweight Proof.lean. Each function's first
// undischarged obligation is an E_UNPROVEN (or E_FLOAT_CEILING) error.
func proveUnit(cf *compiledFile, ctx *compileContext) error {
	if proofRunHook != nil {
		proofRunHook(cf.stem)
	}
	var src []byte
	file := cf.srcPath
	if info, err := os.Stat(cf.srcPath); err == nil && !info.IsDir() {
		src, _ = os.ReadFile(cf.srcPath)
	}
	// a function of another unit has its contract translated in that unit's scope
	owner := map[*parse.FunctionDecl]*check.CheckResult{}
	// a standard-library function's package (core sumContract, #837)
	libPkg := map[*parse.FunctionDecl]string{}
	// each function's source file, this unit's and the others': an obligation
	// of a generic instance names the line of its body (R-00-VERIFY-6)
	srcOf := map[*parse.FunctionDecl]string{}
	for _, other := range ctx.compiledFiles {
		if other != nil && other.file != nil {
			unitSources(other, srcOf)
		}
		if other == nil || other.file == nil || other == cf {
			continue
		}
		pkg := ""
		if other.isStdlib || underStdlibRoot(other.srcPath, []string{ctx.flags.stdlibPath}) {
			pkg = unitPackage(other.file)
		}
		owner[core.UnitKey()] = other.cr // its constants (core declaringScope)
		parse.Walk(other.file, func(n parse.Node) {
			if fd, ok := n.(*parse.FunctionDecl); ok {
				owner[fd] = other.cr
				if pkg != "" {
					libPkg[fd] = pkg
				}
			}
		})
	}
	// each function's file in the package, so a position names its file (#895)
	fileOf := map[*parse.FunctionDecl]int{}
	if cf.pkg != nil {
		for i, pf := range cf.pkg.Files {
			parse.Walk(pf, func(n parse.Node) {
				if fd, ok := n.(*parse.FunctionDecl); ok {
					fileOf[fd] = i
				}
			})
		}
	}
	// a standard-library unit's own package: its functions of the trusted
	// base are marked (R-17-MATH-15)
	ownPkg := ""
	if cf.isStdlib || underStdlibRoot(cf.srcPath, []string{ctx.flags.stdlibPath}) {
		ownPkg = unitPackage(cf.file)
	}
	term, names := core.TranslateForProofUnit(cf.file, cf.cr, owner, libPkg, fileOf, srcOf, core.ProofOpts{OwnLibPkg: ownPkg})
	if ctx.flags.proveDump {
		if b, err := core.Encode(term); err == nil {
			os.Stdout.Write(b)
		}
	}
	if dir := ctx.flags.emitProofCore; dir != "" {
		b, err := core.Encode(term)
		if err != nil {
			return fmt.Errorf("%s: internal error [E_PROVE_INTERNAL]: encoding the proof-mode core term: %v", file, err)
		}
		if err := os.MkdirAll(dir, 0o755); err != nil {
			return err
		}
		name := fmt.Sprintf("%s.%08x.proof.json", cf.stem, crc32.ChecksumIEEE([]byte(cf.srcPath)))
		if err := os.WriteFile(filepath.Join(dir, name), b, 0o644); err != nil {
			return err
		}
	}
	prog, err := prove.Decode(term)
	if err != nil {
		return fmt.Errorf("%s: internal error [E_PROVE_INTERNAL]: decoding the proof-mode core term: %v", file, err)
	}
	// the proof layer's pure set over the unit's functions: the interface
	// records it (`proof_pure`), so a consumer reading the interface in
	// place of the source sees the same verdict (R-12-MULTIFILE-9)
	pure := prog.PureSet()
	cf.proofPure = map[*parse.FunctionDecl]bool{}
	for fd, n := range names {
		cf.proofPure[fd] = pure[n]
	}
	attempted, fails := prove.ProveProgramReport(prog)
	if ctx.flags.proveReport {
		reportProof(cf, names, attempted, fails)
	}
	if len(fails) == 0 {
		cf.proved = true
		return nil
	}
	unitPending := isProvePending(cf.srcPath, ctx.flags.provePending)
	pending := true // every failure a warning
	var ds []diag.Diagnostic
	multi := false
	for _, f := range fails {
		code := "E_UNPROVEN"
		if f.Err.Ceiling {
			code = "E_FLOAT_CEILING"
		}
		sp := diag.NoSpan
		dfile := file
		at := f.Err.At
		msg := displayMsg(f.Err.Msg)
		sev := diag.Error
		if unitPending {
			sev = diag.Warning
		}
		if i := strings.Index(at, "|"); i >= 0 {
			// an obligation of a generic instance: reported at the call that
			// created it, naming the operation's line in the body
			// (R-00-VERIFY-6); pending when the unit declaring the generic is
			body := at[i+1:]
			msg += " (in the generic body, at " + ctx.place(body) + ")"
			if isProvePending(ctx.sourceFile(body), ctx.flags.provePending) {
				sev = diag.Warning
			}
			at = at[:i]
			multi = true
		}
		if sev == diag.Error {
			pending = false
		}
		if i := strings.Index(at, ":"); i >= 0 {
			idx, err := strconv.Atoi(at[:i])
			at = at[i+1:]
			if err == nil && cf.pkg != nil && idx >= 0 && idx < len(cf.pkg.Files) {
				dfile = cf.pkg.Files[idx].Name
				multi = true
			} else {
				at = ""
			}
		}
		if n, err := strconv.Atoi(at); err == nil {
			sp = diag.Span{Start: n, End: n}
		}
		ds = append(ds, diag.Diagnostic{File: dfile, Span: sp, Severity: sev, Code: code,
			Message: "in " + displayFn(f.Fn) + ": " + msg})
	}
	if multi {
		src = nil // the diagnostics name their own files
	}
	text := strings.TrimRight(diag.Report(ds, src), "\n")
	if pending {
		fmt.Fprintln(os.Stderr, text)
		return nil
	}
	return fmt.Errorf("%s", text)
}

// unitSources records the source file of each function of the unit cf: the
// file of the package that declares it, or the unit's own file.
func unitSources(cf *compiledFile, srcOf map[*parse.FunctionDecl]string) {
	if cf.pkg != nil && len(cf.pkg.Files) > 0 {
		for _, pf := range cf.pkg.Files {
			name := pf.Name
			parse.Walk(pf, func(n parse.Node) {
				if fd, ok := n.(*parse.FunctionDecl); ok {
					srcOf[fd] = name
				}
			})
		}
		return
	}
	if info, err := os.Stat(cf.srcPath); err != nil || info.IsDir() {
		return
	}
	parse.Walk(cf.file, func(n parse.Node) {
		if fd, ok := n.(*parse.FunctionDecl); ok {
			srcOf[fd] = cf.srcPath
		}
	})
}

// isProvePending: the unit at path lies in a directory listed in the pending
// file (one directory per line, relative to the repository root, `#` starts a
// comment; the repository root is the parent of the file's directory).
func isProvePending(path, listFile string) bool {
	if listFile == "" {
		return false
	}
	b, err := os.ReadFile(listFile)
	if err != nil {
		return false
	}
	absList, err := filepath.Abs(listFile)
	if err != nil {
		return false
	}
	root := filepath.Dir(filepath.Dir(absList))
	for _, line := range strings.Split(string(b), "\n") {
		if i := strings.Index(line, "#"); i >= 0 {
			line = line[:i]
		}
		line = strings.TrimSpace(line)
		if line == "" {
			continue
		}
		dir := filepath.Join(root, filepath.FromSlash(line))
		if sameAbsDir(path, dir) || underStdlibRoot(path, []string{dir}) {
			return true
		}
	}
	return false
}

func sameAbsDir(a, b string) bool {
	aa, err1 := filepath.Abs(a)
	bb, err2 := filepath.Abs(b)
	return err1 == nil && err2 == nil && strings.EqualFold(filepath.Clean(aa), filepath.Clean(bb))
}

// unitPackage: the name of the package a unit declares, or "".
func unitPackage(f *parse.File) string {
	for _, d := range f.Decls {
		if pd, ok := d.(*parse.PackageDecl); ok && len(pd.Name) > 0 {
			return pd.Name[len(pd.Name)-1].Name
		}
	}
	return ""
}

// extInstance matches the suffix the proof layer gives each call of a
// function whose body it does not see (`group'ext1`).
var extInstance = regexp.MustCompile(`'ext[0-9]+`)

// displayMsg: an obligation message with the proof layer's instance
// suffixes removed, so it names functions as the programmer wrote them.
func displayMsg(m string) string {
	m = extInstance.ReplaceAllString(m, "")
	m = sigArgument.ReplaceAllString(m, "argument $1 of $2")
	return sigCallee.ReplaceAllString(m, "$1")
}

// sigArgument, sigCallee match the proof layer's name for a callee known by
// its signature only (`sig'gv'1a2b3c4d`, a call through the function value
// gv), whose parameters are p1, p2, ...: shown as `argument 1 of gv`.
var (
	sigArgument = regexp.MustCompile(`argument p([0-9]+) of sig'([^' ]+)'[0-9a-f]+`)
	sigCallee   = regexp.MustCompile(`sig'([^' ]+)'[0-9a-f]+`)
)

// displayFn: a core function name as the programmer wrote it.
func displayFn(n string) string {
	if i := strings.Index(n, "__"); i > 0 {
		return n[:i]
	}
	return n
}

// proveCoreFile proves a core JSON file and prints the verdict line as
// `featherweight run` prints its "proof:" line, then every function's
// first undischarged obligation.
func proveCoreFile(path string) error {
	b, err := os.ReadFile(path)
	if err != nil {
		return err
	}
	prog, err := prove.DecodeJSON(b)
	if err != nil {
		return fmt.Errorf("%s: %v", path, err)
	}
	fails := prove.ProveProgram(prog)
	fmt.Println("proof: " + prove.Verdict(fails))
	for _, f := range fails {
		fmt.Println("failure: " + f.String())
	}
	return nil
}

// reportProof prints the verdict of every function the prover attempted in
// cf (--prove-report), at the function's name: `brava-prove: file:line:col:
// proven|unproven fn`. A function counts as unproven when it has a failure.
func reportProof(cf *compiledFile, names map[*parse.FunctionDecl]string, attempted []string, fails []prove.Failure) {
	failed := map[string]bool{}
	for _, f := range fails {
		failed[f.Fn] = true
	}
	byName := map[string]*parse.FunctionDecl{}
	for fd, n := range names {
		byName[n] = fd
	}
	texts := map[string][]byte{}
	for _, name := range attempted {
		fd := byName[name]
		if fd == nil || cf.pkg == nil {
			continue
		}
		var file *parse.File
		for _, pf := range cf.pkg.Files {
			parse.Walk(pf, func(n parse.Node) {
				if n == parse.Node(fd) {
					file = pf
				}
			})
			if file != nil {
				break
			}
		}
		if file == nil {
			continue
		}
		b, ok := texts[file.Name]
		if !ok {
			b, _ = os.ReadFile(file.Name)
			texts[file.Name] = b
		}
		off := fd.Name.Span.Start
		if off > len(b) {
			continue
		}
		line, col := 1, 1
		for _, c := range string(b[:off]) {
			if c == '\n' {
				line++
				col = 1
			} else {
				col++
			}
		}
		verdict := "proven"
		if failed[name] {
			verdict = "unproven"
		}
		fmt.Printf("brava-prove: %s:%d:%d: %s %s\n", file.Name, line, col, verdict, displayFn(name))
	}
}
