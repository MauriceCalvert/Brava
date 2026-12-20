package main

import (
	"bufio"
	"crypto/sha256"
	"encoding/hex"
	"fmt"
	"os"
	"path/filepath"
	"sort"
	"strings"

	"bravac/parse"
	pkgiface "bravac/pkg"
)

// The proof cache (docs/implement/runtime_units_plan.md step 5): a used
// unit whose proof found nothing keeps, beside its interface, the key it was
// proven under and its proof-pure functions (<stem>.proof). A later build
// whose key is the same reads them back instead of proving the unit again.
// The key is the freshness test of the object (needsRecompile) with the
// unit's `proved` record in place of the object's: the compiler binary, the
// unit's sources, the build's configuration (writeObjectConfig: the proof
// flags among it), and pkgiface.ProofRecord over the interfaces of the
// packages it uses, each of which states the digests of its own (so a
// change anywhere below the unit changes the key). Only a proof that found
// nothing is kept: a failure is proven again, and reported, every time.

const proofCacheHeader = "brava-proof-cache 1"

// proofCacheUsable: the unit's proof may be read from, and written to, the
// cache: a used unit with an output directory, in a build that asks nothing
// of the proof beyond its verdict (no dump, report or core file).
func proofCacheUsable(ctx *compileContext, isStdlib bool) bool {
	f := ctx.flags
	return isStdlib && f.out != "" && !f.proveDump && !f.proveReport && f.emitProofCore == "" && compilerHash() != ""
}

func proofCachePath(ctx *compileContext, stem string) string {
	return filepath.Join(stdlibOutDir(ctx), stem+".proof")
}

// proofCacheKey is the key cf is proven under (see the file comment).
func proofCacheKey(cf *compiledFile, ctx *compileContext) (string, error) {
	deps, err := collectDeps(cf.pkg, ctx)
	if err != nil {
		return "", err
	}
	h := sha256.New()
	fmt.Fprintf(h, "compiler:%s\x00source:%s\x00proved:%s\x00", compilerHash(), computeSourceSetHash(cf.pkg), pkgiface.ProofRecord(languageVersion, deps))
	writeObjectConfig(h, ctx)
	return hex.EncodeToString(h.Sum(nil)), nil
}

// proofFuncKeys names each function of cf's package by its file, its offset
// and its name: the same source gives the same names. A name two functions
// share is left out (ambiguous).
func proofFuncKeys(cf *compiledFile) (map[*parse.FunctionDecl]string, map[string]*parse.FunctionDecl) {
	byDecl := map[*parse.FunctionDecl]string{}
	byKey := map[string]*parse.FunctionDecl{}
	twice := map[string]bool{}
	for i, pf := range cf.pkg.Files {
		parse.Walk(pf, func(n parse.Node) {
			fd, ok := n.(*parse.FunctionDecl)
			if !ok {
				return
			}
			k := fmt.Sprintf("%d:%d:%s", i, fd.Span.Start, fd.Name.Name)
			if _, seen := byKey[k]; seen {
				twice[k] = true
			}
			byKey[k] = fd
			byDecl[fd] = k
		})
	}
	for k := range twice {
		delete(byKey, k)
	}
	for fd, k := range byDecl {
		if twice[k] {
			delete(byDecl, fd)
		}
	}
	return byDecl, byKey
}

// readProofCache sets cf proven, with its proof-pure functions, when the
// cache holds its proof under the key it would be proven under now; it
// reports whether it did.
func readProofCache(cf *compiledFile, ctx *compileContext) bool {
	data, err := os.ReadFile(proofCachePath(ctx, cf.stem))
	if err != nil {
		return false
	}
	key, err := proofCacheKey(cf, ctx)
	if err != nil {
		return false
	}
	lines := strings.Split(strings.ReplaceAll(string(data), "\r\n", "\n"), "\n")
	if len(lines) < 2 || lines[0] != proofCacheHeader || lines[1] != "key "+key {
		return false
	}
	_, byKey := proofFuncKeys(cf)
	pure := map[*parse.FunctionDecl]bool{}
	for _, ln := range lines[2:] {
		if ln == "" {
			continue
		}
		k, ok := strings.CutPrefix(ln, "pure ")
		fd := byKey[k]
		if !ok || fd == nil {
			return false // not a line this source would give: prove again
		}
		pure[fd] = true
	}
	cf.proofPure = pure
	cf.proved = true
	return true
}

// writeProofCache keeps cf's proof, which found nothing; a proof-pure
// function the cache cannot name leaves the unit uncached.
func writeProofCache(cf *compiledFile, ctx *compileContext) error {
	key, err := proofCacheKey(cf, ctx)
	if err != nil {
		return nil // (no key: nothing to keep)
	}
	byDecl, _ := proofFuncKeys(cf)
	var pure []string
	for fd, p := range cf.proofPure {
		if !p {
			continue
		}
		k, ok := byDecl[fd]
		if !ok {
			return nil
		}
		pure = append(pure, k)
	}
	sort.Strings(pure)
	path := proofCachePath(ctx, cf.stem)
	if err := os.MkdirAll(filepath.Dir(path), 0o755); err != nil {
		return err
	}
	tmp := path + ".tmp"
	fh, err := os.Create(tmp)
	if err != nil {
		return err
	}
	w := bufio.NewWriter(fh)
	fmt.Fprintf(w, "%s\nkey %s\n", proofCacheHeader, key)
	for _, k := range pure {
		fmt.Fprintf(w, "pure %s\n", k)
	}
	if err := w.Flush(); err != nil {
		fh.Close()
		return err
	}
	if err := fh.Close(); err != nil {
		return err
	}
	return os.Rename(tmp, path)
}
