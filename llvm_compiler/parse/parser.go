package parse

import (
	"crypto/sha256"
	"fmt"

	"bravac/diag"
	"bravac/scan"
)

// Parse runs Pass 1 (scanner) and Pass 2 (recursive-descent parser) on a
// source buffer and returns the resulting File together with all
// diagnostics from both passes. The returned *File is non-nil even on
// errors; downstream passes can rely on the structural skeleton.
func Parse(src []byte, filename string) (*File, []diag.Diagnostic) {
	tokens, diags := scan.Scan(src, filename)
	p := &Parser{
		tokens: tokens,
		file:   filename,
		src:    src,
		diags:  diags,
	}
	f := p.parseFile()
	if f != nil {
		f.sourceDigest = sha256.Sum256(src)
		f.Decls = expandUseLists(f.Decls)
		f.Decls, _ = expandGroupInvariants(f.Decls, nil)
		for _, d := range f.Decls {
			if pd, ok := d.(*PackageDecl); ok {
				pd.Decls, pd.Visibilities = expandGroupInvariants(pd.Decls, pd.Visibilities)
			}
		}
	}
	return f, p.diags
}

// ParseExpression reads a complete Brava expression for debugger evaluation.
func ParseExpression(src []byte, filename string) (Expr, []diag.Diagnostic) {
	tokens, diags := scan.Scan(src, filename)
	p := &Parser{tokens: tokens, file: filename, src: src, diags: diags}
	p.skipTerms()
	expr := p.parseExpr()
	p.skipTerms()
	p.expect(scan.EOF)
	return expr, p.diags
}

// ParseAssignment reads a single statement for debugger validation.
func ParseAssignment(src []byte, filename string) (Stmt, []diag.Diagnostic) {
	tokens, diags := scan.Scan(src, filename)
	p := &Parser{tokens: tokens, file: filename, src: src, diags: diags}
	p.skipTerms()
	stmt := p.parseStmt()
	p.skipTerms()
	p.expect(scan.EOF)
	return stmt, p.diags
}

// expandUseLists replaces each `use A, B, ...` (R-12-USE-2: shorthand for
// one `use` per name) by one UseDecl per path, in place, through package
// and gateway bodies. A package's Visibilities stay parallel to Decls:
// each spliced UseDecl takes its clause's visibility.
func expandUseLists(decls []Node) []Node {
	var out []Node
	for i, d := range decls {
		switch x := d.(type) {
		case *UseDecl:
			if len(x.extra) > 0 {
				if out == nil {
					out = append([]Node{}, decls[:i]...)
				}
				out = append(out, x)
				for _, e := range x.extra {
					out = append(out, e)
				}
				x.extra = nil
				continue
			}
		case *PackageDecl:
			x.Decls, x.Visibilities = expandUseListsVis(x.Decls, x.Visibilities)
		case *GatewayDecl:
			x.Decls = expandUseLists(x.Decls)
		}
		if out != nil {
			out = append(out, d)
		}
	}
	if out == nil {
		return decls
	}
	return out
}

// expandUseListsVis is expandUseLists for a package body, keeping the
// parallel Visibilities slice aligned.
func expandUseListsVis(decls []Node, vis []Visibility) ([]Node, []Visibility) {
	var outD []Node
	var outV []Visibility
	split := false
	for i, d := range decls {
		var v Visibility
		if i < len(vis) {
			v = vis[i]
		}
		switch x := d.(type) {
		case *UseDecl:
			if len(x.extra) > 0 {
				split = true
				outD = append(outD, x)
				outV = append(outV, v)
				for _, e := range x.extra {
					outD = append(outD, e)
					outV = append(outV, v)
				}
				x.extra = nil
				continue
			}
		case *PackageDecl:
			x.Decls, x.Visibilities = expandUseListsVis(x.Decls, x.Visibilities)
		case *GatewayDecl:
			x.Decls = expandUseLists(x.Decls)
		}
		outD = append(outD, d)
		outV = append(outV, v)
	}
	if !split {
		return decls, vis
	}
	if len(vis) < len(decls) {
		// Visibilities was shorter than Decls: keep it no longer than
		// the original proportion would give (callers index defensively).
		return outD, outV[:len(outV)-(len(decls)-len(vis))]
	}
	return outD, outV
}

// Parser is the recursive-descent parser state. tokens always ends in EOF
// (the scanner guarantees this), so peek() is unconditionally safe.
type Parser struct {
	tokens []scan.Token
	pos    int
	file   string
	src    []byte
	diags  []diag.Diagnostic
}

// peek returns the current token without consuming it.
func (p *Parser) peek() scan.Token { return p.tokens[p.pos] }

// peek2 returns the token after the current one. Used in the small set of
// places where one token of lookahead is insufficient (e.g. distinguishing
// `x: T = expr` from a bare expression). Safe even at EOF: scanner appends
// EOF, so we just return EOF if pos+1 is past the slice.
func (p *Parser) peek2() scan.Token {
	if p.pos+1 < len(p.tokens) {
		return p.tokens[p.pos+1]
	}
	return p.tokens[len(p.tokens)-1]
}

// peek3 returns the token two ahead of the cursor, for the bare
// subtype-narrowing detector (which looks for `Base CONST..`). Same
// EOF-safety contract as peek2.
func (p *Parser) peek3() scan.Token {
	if p.pos+2 < len(p.tokens) {
		return p.tokens[p.pos+2]
	}
	return p.tokens[len(p.tokens)-1]
}

// peekAt returns the token n ahead of the cursor (peekAt(0) is peek),
// EOF past the end.
func (p *Parser) peekAt(n int) scan.Token {
	if p.pos+n < len(p.tokens) {
		return p.tokens[p.pos+n]
	}
	return p.tokens[len(p.tokens)-1]
}

// advance consumes and returns the current token.
func (p *Parser) advance() scan.Token {
	t := p.tokens[p.pos]
	if t.Kind != scan.EOF {
		p.pos++
	}
	return t
}

// eat advances over the current token if it matches k and returns true.
// Otherwise it returns false and does not advance.
func (p *Parser) eat(k scan.TokenKind) bool {
	if p.peek().Kind == k {
		p.advance()
		return true
	}
	return false
}

// expect demands a token of kind k. If the current token matches it is
// consumed and returned. Otherwise an error is recorded and a synthetic
// zero-Text token at the current position is returned (so callers can
// safely use the returned span).
//
// As a special case, expect(TERM) accepts EOF and any of the block-
// closing or block-separator keywords (`end`, `else`, `elsif`, `when`,
// `|`) without consuming them. Brava's line-based TERM insertion does not
// emit a TERM after every line (operators like `?` are not in the
// terminates set), so a strict expect(TERM) would reject many legal
// programs. The block parser will see the unconsumed token and finalise
// the surrounding construct.
func (p *Parser) expect(k scan.TokenKind) scan.Token {
	if p.peek().Kind == k {
		return p.advance()
	}
	if k == scan.TERM && isStmtEnd(p.peek().Kind) {
		got := p.peek()
		return scan.Token{Kind: scan.TERM, Span: diag.Span{Start: got.Span.Start, End: got.Span.Start}}
	}
	got := p.peek()
	p.errorf(got.Span, "E1000", "expected %s, got %s", k, got.Kind)
	return scan.Token{Kind: k, Span: diag.Span{Start: got.Span.Start, End: got.Span.Start}}
}

// isStmtEnd reports whether a token of kind k can validly stand in for a
// missing TERM at the end of a statement. EOF and the structural
// keywords that close enclosing blocks are accepted; the caller leaves
// them unconsumed for the enclosing parser to handle.
func isStmtEnd(k scan.TokenKind) bool {
	switch k {
	case scan.EOF, scan.KW_END, scan.KW_ELSE, scan.KW_ELSIF, scan.KW_WHEN:
		return true
	}
	return false
}

// errorf records an Error-severity diagnostic at the given span.
func (p *Parser) errorf(span diag.Span, code, format string, args ...any) {
	p.diags = append(p.diags, diag.Diagnostic{
		File:     p.file,
		Span:     span,
		Severity: diag.Error,
		Code:     code,
		Message:  fmt.Sprintf(format, args...),
	})
}

// recoveryTokens are the kinds the synchroniser will stop at after an
// error. The set keeps the parser productive even in the face of cascading
// failures: every recovery point is a known declaration or block boundary.
var recoveryTokens = map[scan.TokenKind]bool{
	scan.TERM:           true,
	scan.EOF:            true,
	scan.KW_END:         true,
	scan.KW_BEGIN:       true,
	scan.KW_PUBLIC:      true,
	scan.KW_PRIVATE:     true,
	scan.KW_INTERNAL:    true,
	scan.KW_PACKAGE:     true,
	scan.KW_USE:         true,
	scan.KW_TYPE:        true,
	scan.KW_SUBTYPE:     true,
	scan.KW_GROUP:       true,
	scan.KW_CLASS:       true,
	scan.KW_CONTRACT:    true,
	scan.KW_CONSTRUCTOR: true,
	scan.KW_GATEWAY:     true,
	scan.KW_FUNCTION:    true,
	scan.KW_MUTABLE:     true,
}

// syncToNextDecl advances to the next plausible top-level declaration
// boundary or to EOF. The loop stops at any recovery token other than
// TERM; TERMs are consumed transparently so we always land at a real
// declaration starter.
func (p *Parser) syncToNextDecl() {
	for {
		k := p.peek().Kind
		if k == scan.EOF {
			return
		}
		if recoveryTokens[k] && k != scan.TERM {
			return
		}
		p.advance()
	}
}

// skipTerms eats any number of TERM tokens. Brava lets blank lines appear
// between declarations and statements; the scanner emits a TERM only after
// a line that ends in a terminator, but consecutive TERMs can still appear
// (multiple statements on consecutive non-blank lines).
func (p *Parser) skipTerms() {
	for p.peek().Kind == scan.TERM {
		p.advance()
	}
}

// parseFile is the entry to the recursive descent. It loops over top-level
// declarations until EOF and returns the populated *File node. The
// progress check guards against an internal bug where a parser fails to
// consume any tokens and would otherwise spin forever.
//
// Post-parse: if the file contains a *PackageDecl, any other top-level
// declaration is a free-standing decl outside the package envelope and
// is rejected per R-12-FILE-1 (E_PACKAGE_FREE_DECL). Program-unit files
// (no PackageDecl, typically containing `function main`) are exempt.
func (p *Parser) parseFile() *File {
	f := &File{Name: p.file}
	p.skipTerms()
	for p.peek().Kind != scan.EOF {
		startPos := p.pos
		d := p.parseTopLevel()
		if d != nil {
			f.Decls = append(f.Decls, d)
		}
		p.skipTerms()
		if p.pos == startPos {
			p.advance()
		}
	}
	p.checkPackageFreeDecls(f)
	return f
}

// checkPackageFreeDecls enforces R-12-FILE-1: a file that contains a
// *PackageDecl must contain ONLY that PackageDecl at top level. Any
// other top-level decl (free use clause, function, type, constant…)
// is reported as E_PACKAGE_FREE_DECL at its own span.
func (p *Parser) checkPackageFreeDecls(f *File) {
	hasPackage := false
	for _, d := range f.Decls {
		if _, ok := d.(*PackageDecl); ok {
			hasPackage = true
			break
		}
	}
	if !hasPackage {
		return
	}
	for _, d := range f.Decls {
		if _, ok := d.(*PackageDecl); ok {
			continue
		}
		p.errorf(NodeSpan(d), "E_PACKAGE_FREE_DECL",
			"declaration outside the package envelope is not allowed")
	}
}

// parseTopLevel dispatches on the current token to the right declaration
// parser. Unknown tokens produce a diagnostic and are skipped over so the
// parser can recover and report further errors in the same file.
func (p *Parser) parseTopLevel() Node {
	switch p.peek().Kind {
	case scan.KW_USE:
		return p.parseUseDecl()
	case scan.KW_TYPE:
		return p.parseTypeDecl()
	case scan.KW_SUBTYPE:
		return p.parseSubtypeDecl()
	case scan.KW_PACKAGE:
		return p.parsePackageDecl()
	case scan.KW_GROUP:
		return p.parseGroupDecl()
	case scan.KW_CLASS:
		return p.parseClassDecl()
	case scan.KW_CONTRACT:
		return p.parseContractDecl()
	case scan.KW_GATEWAY:
		return p.parseGatewayDecl()
	case scan.KW_FUNCTION:
		return p.parseFunctionDecl()
	case scan.KW_CALLBACK:
		return p.parseCallbackDecl()
	case scan.KW_LAYOUT:
		return p.parseLayoutDecl()
	case scan.IDENT:
		if p.atUnitDecl() {
			return p.parseUnitOrScaleDecl() // R-02-UNIT-1, R-02-SCALE-1
		}
		// Top-level constant: NAME : Type = expr, or a named number
		// NAME = <static numeric expr> (finding #232, no type mark).
		// We require an UPPERCASE-style or Initial_cap name; the type
		// checker validates the convention and the named-number rules later.
		if p.peek2().Kind == scan.COLON || p.peek2().Kind == scan.EQ {
			return p.parseConstDecl()
		}
	}
	tok := p.peek()
	p.errorf(tok.Span, "E_TYPE", "unexpected token at top level: %s", tok.Kind)
	p.syncToNextDecl()
	return nil
}

// parseIdent expects an IDENT token and returns it as an Ident value. On
// failure it returns a zero Ident and the parser is left at the offending
// token; callers should still consume what they need afterwards.
func (p *Parser) parseIdent() Ident {
	tok := p.expect(scan.IDENT)
	return Ident{Name: tok.Text, Span: tok.Span}
}

// parseFlexIdent accepts an identifier OR a keyword that can stand in
// for an identifier in unambiguous name positions (loop variables, enum
// variants, field names, parameter names). This is needed because
// programs in the wild use names like `step`, `spawn`, `assert`, `then`
// as ordinary identifiers in those positions.
func (p *Parser) parseFlexIdent() Ident {
	tok := p.peek()
	if tok.Kind == scan.IDENT {
		p.advance()
		return Ident{Name: tok.Text, Span: tok.Span}
	}
	if isKeywordIdentish(tok.Kind) {
		p.advance()
		return Ident{Name: tok.Text, Span: tok.Span}
	}
	return p.parseIdent()
}

// isKeywordIdentish reports whether a keyword token can serve as an
// identifier in name positions. The set is conservative — control-flow
// and structural keywords are excluded so the parser can still
// distinguish them.
func isKeywordIdentish(k scan.TokenKind) bool {
	switch k {
	case scan.KW_ASSERT, scan.KW_STEP, scan.KW_SPAWN, scan.KW_DO,
		scan.KW_FROM, scan.KW_RESPOND, scan.KW_PANIC, scan.KW_YIELD,
		scan.KW_RETURN, scan.KW_EXIT, scan.KW_WITH,
		scan.KW_THEN, scan.KW_SELECT, scan.KW_GROUP,
		scan.KW_NONE, scan.KW_TRUE, scan.KW_FALSE,
		scan.KW_BAND, scan.KW_BOR, scan.KW_BXOR, scan.KW_BNOT,
		scan.KW_SHL, scan.KW_SHR:
		return true
	}
	return false
}

// parseQualIdent parses a dotted identifier path: Name | Name.Name | …
// At least one segment is required.
func (p *Parser) parseQualIdent() []Ident {
	first := p.parseIdent()
	path := []Ident{first}
	for p.peek().Kind == scan.DOT {
		p.advance()
		path = append(path, p.parseIdent())
	}
	return path
}
