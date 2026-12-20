package main

// Checking for the language-server query loop (docs/spec/design/language_server_design.md
// sections 5.3-5.5): which unit a document belongs to, the cache of Core
// units, and the diagnostics of a unit as LSP items.

import (
	"fmt"
	"os"
	"path/filepath"
	"runtime/debug"
	"sort"
	"strings"
	"time"
	"unicode/utf8"

	"bravac/check"
	"bravac/diag"
	"bravac/lower"
	"bravac/parse"
)

// serveItem is one diagnostic on the private protocol.
type serveItem struct {
	Range    lspRange `json:"range"`
	Severity string   `json:"severity"`
	Code     string   `json:"code"`
	Message  string   `json:"message"`
}

// checkedUnit is the outcome of checking one unit.
type checkedUnit struct {
	key   string                       // absolute directory (package) or file (program)
	files []string                     // absolute paths of the unit's files
	diags map[string][]diag.Diagnostic // by pathKey of the file
	cr    *check.CheckResult
	pkg   *parse.Package
	// parseErrs: some file of the unit did not parse cleanly, so cr and pkg
	// describe a partial tree
	parseErrs bool
	// texts: the source each file of the unit was checked from, by pathKey
	texts map[string]string
}

// ensureContext creates the long-lived compile context on first use. The
// manifest is the one found for the first document, as compile() finds it.
func (s *server) ensureContext(path string) error {
	if s.ctx != nil {
		return nil
	}
	f := s.f
	f.checkOnly = true
	f.prove = false
	if f.stdlibPath == "" {
		f.stdlibPath = defaultStdlibPath(os.Args[0])
	}
	if abs, err := filepath.Abs(f.stdlibPath); err == nil {
		f.stdlibPath = abs
	}
	manifest, err := resolveManifest(f, path)
	if err != nil {
		return err
	}
	libRoots, err := manifestRoots(manifest, path)
	if err != nil {
		return err
	}
	if len(libRoots) > 0 {
		f.extraStdlibPaths = append(append([]string{}, f.extraStdlibPaths...), libRoots...)
	}
	if manifest != nil && manifest.CteStepLimit > 0 && f.cteStepLimit == 0 {
		f.cteStepLimit = manifest.CteStepLimit
	}
	s.ctx = &compileContext{
		stdlibPath:    f.stdlibPath,
		stdlibRoots:   buildStdlibRoots(f),
		flags:         f,
		compiledFiles: make(map[string]*compiledFile),
		inProgress:    make(map[string]bool),
		Manifest:      manifest,
	}
	return nil
}

// isCore tells the standard library from the program by path (not by
// compiledFile.isStdlib, which the driver also sets on the program's own
// used packages).
func (s *server) isCore(path string) bool {
	return underStdlibRoot(path, s.ctx.stdlibRoots[len(s.ctx.flags.extraStdlibPaths):])
}

// invalidate drops the cache entries an edit of path can change: the whole
// cache for a Core file, every non-Core unit otherwise (re-checking one is
// 0-32 ms).
func (s *server) invalidate(path string) {
	if s.ctx == nil {
		return
	}
	if s.isCore(path) {
		s.ctx.compiledFiles = make(map[string]*compiledFile)
		s.ctx.roots = nil
		return
	}
	for k := range s.ctx.compiledFiles {
		if !s.isCore(k) {
			delete(s.ctx.compiledFiles, k)
		}
	}
}

func fileStart(path, msg, code string) diag.Diagnostic {
	return diag.Diagnostic{File: path, Severity: diag.Error, Code: code, Message: msg}
}

// checkDoc checks the unit of the document at path. It runs parse, resolve
// and check whatever the earlier pass reported, under recover(): a panic
// becomes the diagnostics collected so far plus E_SERVE_INTERNAL.
func (s *server) checkDoc(path string) *checkedUnit {
	cu := s.checkUnit(path)
	for _, f := range cu.files {
		k := pathKey(f)
		s.units[k] = cu
		if !cu.parseErrs && cu.cr != nil {
			s.good[k] = cu
		}
	}
	return cu
}

func (s *server) checkUnit(path string) (out *checkedUnit) {
	out = &checkedUnit{key: path, files: []string{path}, diags: map[string][]diag.Diagnostic{}, texts: map[string]string{}}
	add := func(ds ...diag.Diagnostic) {
		for _, d := range ds {
			if d.File == "" {
				d.File = path
			}
			k := pathKey(d.File)
			out.diags[k] = append(out.diags[k], d)
		}
	}
	defer func() {
		if r := recover(); r != nil {
			fmt.Fprintf(s.errw, "serve: panic checking %s: %v\n%s", path, r, debug.Stack())
			add(fileStart(path, fmt.Sprintf("internal error in the checker: %v", r), "E_SERVE_INTERNAL"))
		}
	}()
	if err := s.ensureContext(path); err != nil {
		add(fileStart(path, err.Error(), "E_SERVE_SETUP"))
		return
	}
	ctx := s.ctx
	text, err := s.ov.readSource(path)
	if err != nil {
		add(fileStart(path, err.Error(), "E_SERVE_READ"))
		return
	}
	out.texts[pathKey(path)] = string(text)
	file, pdiags := parse.Parse(text, path)
	add(pdiags...)
	if diag.HasErrors(pdiags) {
		out.parseErrs = true
	}

	var pkg *parse.Package
	isCore := s.isCore(path)
	isLib := isCore
	cacheKey := path
	if filePackageDecl(file) != nil || fileGatewayDecl(file) != nil {
		dir := filepath.Dir(path)
		sources, lerr := enumerateBravaSources(dir)
		if lerr != nil {
			add(fileStart(path, lerr.Error(), "E_SERVE_UNIT"))
			return
		}
		has := false
		for _, src := range sources {
			if pathKey(src) == pathKey(path) {
				has = true
			}
		}
		if !has {
			sources = append(sources, path)
			sort.Strings(sources)
		}
		files := make([]*parse.File, 0, len(sources))
		out.files = nil
		expected := filepath.Base(dir)
		for _, src := range sources {
			var f *parse.File
			if pathKey(src) == pathKey(path) {
				f = file
			} else {
				b, rerr := s.ov.readSource(src)
				if rerr != nil {
					add(fileStart(src, rerr.Error(), "E_SERVE_READ"))
					continue
				}
				out.texts[pathKey(src)] = string(b)
				var ds []diag.Diagnostic
				f, ds = parse.Parse(b, src)
				add(ds...)
				if diag.HasErrors(ds) {
					out.parseErrs = true
				}
			}
			out.files = append(out.files, src)
			files = append(files, f)
			if pd := filePackageDecl(f); pd != nil && len(pd.Name) > 0 {
				expected = identsDotted(pd.Name)
			}
		}
		cacheKey = dir
		out.key = dir
		if !isCore {
			// a package of the program: its source root is the directory
			// above its path (R-12-HIER-4), as when the loader finds it
			root := dir
			for range strings.Split(expected, ".") {
				root = filepath.Dir(root)
			}
			if pathKey(ctx.programRoot) != pathKey(root) || ctx.entryFile != "" {
				ctx.programRoot = root
				ctx.entryFile = ""
				ctx.roots = nil
				s.invalidate(path)
			}
			if rs := ctx.rootSet(); rs.err != nil {
				add(fileStart(path, rs.err.Error(), "E_SERVE_ROOTS"))
				return
			}
			// the loader compiles every used package as library code
			// (isStdlib), the program's own packages included
			isLib = true
		}
		if len(files) == 1 && fileGatewayDecl(files[0]) != nil {
			stem := strings.TrimSuffix(filepath.Base(path), filepath.Ext(path))
			p, werr := wrapAsPackage(files[0], path, stem)
			if werr != nil {
				add(fileStart(path, werr.Error(), "E_SERVE_UNIT"))
				return
			}
			pkg = p
		} else {
			p, mErr := parse.MergePackage(files, dir, expected)
			if mErr != nil {
				add(fileStart(path, mErr.Error(), "E_SERVE_UNIT"))
				return
			}
			pkg = p
		}
	} else {
		stem := strings.TrimSuffix(filepath.Base(path), filepath.Ext(path))
		p, werr := wrapAsPackage(file, path, stem)
		if werr != nil {
			add(fileStart(path, werr.Error(), "E_SERVE_UNIT"))
			return
		}
		pkg = p
		if !isCore {
			// a program file: its directory is the source root
			if root := filepath.Dir(path); pathKey(ctx.programRoot) != pathKey(root) {
				ctx.programRoot = root
				ctx.entryFile = path
				ctx.roots = nil
				s.invalidate(path)
			}
			if rs := ctx.rootSet(); rs.err != nil {
				add(fileStart(path, rs.err.Error(), "E_SERVE_ROOTS"))
				return
			}
		}
	}
	out.pkg = pkg

	if unitConstantsMayCall(pkg) {
		ctx.forceSource++
		defer func() { ctx.forceSource-- }()
	}
	cr := check.NewCheckResult()
	out.cr = cr
	cr.RuntimeUnit = ctx.isRuntimeUnit(cacheKey, pkg.Name, !isLib)
	cr.Effects = ctx.effectTable()
	cr.CTEStepLimit = ctx.flags.cteStepLimit
	if ctx.Manifest != nil {
		triple := ctx.Manifest.TargetTriple
		cr.PlatformFact = platformFactFor(triple)
		cr.CTEAllocationLimit = ctx.Manifest.CteAllocationLimit
		if !isLib {
			cr.SteadyStateFunction = ctx.Manifest.SteadyStateFunction
			cr.LibraryAxiomsRefused = ctx.Manifest.LibraryAxiomsRefused
		}
	}
	if !isLib {
		if err := checkNoManifestContent(pkg); err != nil {
			add(fileStart(path, err.Error(), "E_SERVE_MANIFEST"))
		}
	}
	universe := check.BuildUniverse()
	scope, rdiags := check.ResolveWithLoader(pkg, universe, cr, &driverLoader{ctx: ctx})
	add(rdiags...)
	cdiags := check.CheckWithOptions(pkg, scope, cr, isLib)
	add(cdiags...)
	return
}

// toItems converts one file's diagnostics to protocol items over the text
// the spans index.
func toItems(text string, ds []diag.Diagnostic) []serveItem {
	li := newLineIndex(text)
	items := make([]serveItem, 0, len(ds))
	for _, d := range ds {
		start, end := d.Span.Start, d.Span.End
		if start > len(text) {
			start = len(text)
		}
		if end <= start {
			end = start
			if start < len(text) && text[start] != '\n' && text[start] != '\r' {
				_, w := utf8.DecodeRuneInString(text[start:])
				end = start + w
			}
		}
		sev := "error"
		if d.Severity == diag.Warning {
			sev = "warning"
		}
		items = append(items, serveItem{
			Range:    lspRange{Start: li.offsetToPos(start), End: li.offsetToPos(end)},
			Severity: sev, Code: d.Code, Message: d.Message,
		})
	}
	sort.SliceStable(items, func(i, j int) bool {
		a, b := items[i].Range.Start, items[j].Range.Start
		return a.Line < b.Line || a.Line == b.Line && a.Character < b.Character
	})
	return items
}

// uriFor names a file on the protocol: the URI the editor sent when the
// document is open, else file:/// plus the path.
func (s *server) uriFor(path string) string {
	if d := s.ov.docs[pathKey(path)]; d != nil {
		return d.uri
	}
	return pathToURI(path)
}

// recheck checks the unit of the edited document (and, when it is a package,
// the units of the other open documents that may use it) and returns the
// diagnostics to publish: the edited document always, every other file only
// when its diagnostics changed since they were last sent.
func (s *server) recheck(edited string) []serveDiagnostics {
	start := time.Now()
	var out []serveDiagnostics
	seen := map[string]bool{}
	emit := func(cu *checkedUnit, force string) {
		for _, f := range cu.files {
			k := pathKey(f)
			text, err := s.ov.readSource(f)
			if err != nil {
				text = nil
			}
			items := toItems(string(text), cu.diags[k])
			stamp := fmt.Sprint(items)
			if k != force && s.published[k] == stamp {
				continue
			}
			s.published[k] = stamp
			out = append(out, serveDiagnostics{URI: s.uriFor(f), Items: itemsAsAny(items)})
		}
	}
	editedPath, ok := uriToPath(edited)
	if !ok || !strings.EqualFold(filepath.Ext(editedPath), ".brava") {
		return []serveDiagnostics{}
	}
	s.invalidate(editedPath)
	cu := s.checkDoc(editedPath)
	seen[cu.key] = true
	emit(cu, pathKey(editedPath))
	if s.ctx != nil && !s.isCore(editedPath) && cu.pkg != nil && !cu.pkg.IsProgramUnit {
		for _, d := range s.ov.docs {
			p, ok := uriToPath(d.uri)
			if !ok || pathKey(p) == pathKey(editedPath) || !strings.EqualFold(filepath.Ext(p), ".brava") || s.isCore(p) {
				continue
			}
			other := s.checkDoc(p)
			if seen[other.key] {
				continue
			}
			seen[other.key] = true
			emit(other, "")
		}
	}
	if s.trace {
		fmt.Fprintf(s.errw, "serve: check %s %.1fms\n", filepath.Base(editedPath), float64(time.Since(start).Microseconds())/1000)
	}
	if out == nil {
		out = []serveDiagnostics{}
	}
	return out
}

func itemsAsAny(items []serveItem) []interface{} {
	out := make([]interface{}, len(items))
	for i, it := range items {
		out[i] = it
	}
	return out
}

func platformFactFor(triple string) func(member string) (check.PlatformValue, bool) {
	return func(member string) (check.PlatformValue, bool) { return lower.PlatformFact(triple, member) }
}
