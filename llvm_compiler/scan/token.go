// Package scan implements Pass 1 of the Brava LLVM compiler: lexical
// analysis. It converts a UTF-8 byte slice into a flat []Token, including
// virtual TERM tokens at statement boundaries (Brava's semicolon-insertion
// model). See llvm_compiler/02_scanner.md for the chapter spec.
package scan

import (
	"sort"

	"bravac/diag"
)

// TokenKind enumerates every category of token the scanner emits.
//
// The numeric ordering matches the spec's listing order. New kinds must be
// appended at the end of their section to keep the diagnostic codes that
// reference token kinds (rare, but they exist) stable.
type TokenKind uint8

const (
	// Literals.
	INT    TokenKind = iota // 42  0xFF  0b1010  1_000
	REAL                    // 3.14  1_000.5
	CHAR                    // 'A'  ''''
	STRING                  // "..."  f"..."
	TRISTR                  // """..."""  f"""..."""

	// Identifiers.
	IDENT // any name not in the keyword table

	// Keywords (kept in spec order; corresponding strings are in keywords).
	KW_AND
	KW_APPROXIMATE // retired 2026-05 (decimal/i128-representation M0); kept as
	// a token kind only so existing parser arms compile during
	// the rename. No source spelling now maps to it: see
	// keywords and removedKeywords.
	KW_ASSERT
	KW_BEGIN
	KW_CALLBACK
	KW_CASE
	KW_CLASS
	KW_CONSTRUCTOR
	KW_CONTRACT
	KW_DELTA
	KW_DERIVES
	KW_DO
	KW_ELSE
	KW_ELSIF
	KW_END
	KW_EXIT
	KW_EXTERNAL
	KW_FALSE
	KW_FOR
	KW_FROM
	KW_FUNCTION
	KW_GATEWAY
	KW_GROUP
	KW_IF
	KW_IMPLEMENTS
	KW_IN
	KW_INTERNAL
	KW_IS
	KW_LOOP
	KW_MOD
	KW_MUTABLE
	KW_NONE
	KW_NOT
	KW_OR
	KW_PACKAGE
	KW_PANIC
	KW_PRIVATE
	KW_PUBLIC
	KW_REQUIRE
	KW_ENSURE
	KW_XOR
	KW_RESPOND
	KW_RETURN
	KW_SELECT
	KW_SPAWN
	KW_STEP
	KW_SUBTYPE
	KW_THEN
	KW_TRUE
	KW_TRY
	KW_TYPE
	KW_USE
	KW_WHEN
	KW_WHILE
	KW_WITH
	KW_YIELD
	KW_IMPLIES // implies (boolean implication, R-09-IMPLIES-1)
	KW_BAND // band
	KW_BOR  // bor
	KW_BXOR // bxor
	KW_BNOT // bnot
	KW_SHL  // shl
	KW_SHR  // shr
	// KW_LAYOUT introduces a layout declaration (§16.11, R-16-LAYOUT-1);
	// `layout` is reserved (R-01-RESERVED-1).
	KW_LAYOUT

	// Operators.
	PLUS        // +
	MINUS       // -
	STAR        // *
	SLASH       // /
	STARSTAR    // **
	AMP         // &
	FAT_ARROW   // =>  (case clause separator)
	PLUS_EQ     // +=
	MINUS_EQ    // -=
	STAR_EQ     // *=
	SLASH_EQ    // /=  (compound divide-assign; not an inequality operator)
	STARSTAR_EQ // **=
	AMP_EQ      // &=
	BAND_EQ     // band=
	BOR_EQ      // bor=
	BXOR_EQ     // bxor=
	SHL_EQ      // shl=
	SHR_EQ      // shr=
	EQ          // =
	EQEQ        // ==
	SLASHEQ     // <>  (inequality; the sole not-equal operator)
	LT          // <
	GT          // >
	LTEQ        // <=
	GTEQ        // >=

	// Delimiters.
	LPAREN      // (
	RPAREN      // )
	LBRACKET    // [
	RBRACKET    // ]
	COMMA       // ,
	DOT         // .
	DOTDOT      // ..
	COLON       // :
	TICK        // '
	AT          // @
	PIPE        // |
	QUESTION    // ?
	DOTQUESTION // ?.

	// Virtual.
	TERM // implicit statement terminator inserted by the scanner
	EOF  // end of input
)

// Token is one lexical unit produced by the scanner.
//
// Text holds the exact source slice (including delimiters for literals); the
// parser strips delimiters when it interprets the token. For TERM and EOF
// the Text field is empty and Span is a zero-length span at the insertion
// point.
type Token struct {
	Kind TokenKind
	Text string
	Span diag.Span
}

// Keywords lists the keyword spellings, sorted, for editor tooling.
func Keywords() []string {
	out := make([]string, 0, len(keywords))
	for k := range keywords {
		out = append(out, k)
	}
	sort.Strings(out)
	return out
}

// keywords maps source spellings to their keyword TokenKind. Identifiers
// not present in this table are emitted as IDENT.
var keywords = map[string]TokenKind{
	"and":         KW_AND,
	"assert":      KW_ASSERT,
	"callback":    KW_CALLBACK,
	"case":        KW_CASE,
	"class":       KW_CLASS,
	"constructor": KW_CONSTRUCTOR,
	"contract":    KW_CONTRACT,
	"delta":       KW_DELTA,
	"else":        KW_ELSE,
	"elsif":       KW_ELSIF,
	"end":         KW_END,
	"exit":        KW_EXIT,
	"external":    KW_EXTERNAL,
	"false":       KW_FALSE,
	"for":         KW_FOR,
	"from":        KW_FROM,
	"function":    KW_FUNCTION,
	"gateway":     KW_GATEWAY,
	"group":       KW_GROUP,
	"if":          KW_IF,
	"in":          KW_IN,
	"internal":    KW_INTERNAL,
	"is":          KW_IS,
	"mod":         KW_MOD,
	"mutable":     KW_MUTABLE,
	"not":         KW_NOT,
	"or":          KW_OR,
	"package":     KW_PACKAGE,
	"panic":       KW_PANIC,
	"private":     KW_PRIVATE,
	"public":      KW_PUBLIC,
	"require":     KW_REQUIRE,
	"ensure":      KW_ENSURE,
	"xor":         KW_XOR,
	"implies":     KW_IMPLIES,
	"respond":     KW_RESPOND,
	"return":      KW_RETURN,
	"select":      KW_SELECT,
	"spawn":       KW_SPAWN,
	"step":        KW_STEP,
	"subtype":     KW_SUBTYPE,
	"true":        KW_TRUE,
	"try":         KW_TRY,
	"type":        KW_TYPE,
	"use":         KW_USE,
	"when":        KW_WHEN,
	"while":       KW_WHILE,
	"with":        KW_WITH,
	"yield":       KW_YIELD,
	"band":        KW_BAND,
	"bor":         KW_BOR,
	"bxor":        KW_BXOR,
	"bnot":        KW_BNOT,
	"shl":         KW_SHL,
	"shr":         KW_SHR,
	"layout":      KW_LAYOUT,
}

// classify returns the keyword kind for an identifier text, or IDENT if the
// text is not a keyword. Brava keywords are case-sensitive lowercase: a
// name like "End" is an IDENT, not KW_END.
func classify(text string) TokenKind {
	if k, ok := keywords[text]; ok {
		return k
	}
	return IDENT
}

// removedKeywords maps source spellings of removed-by-F.b words to a short
// hint pointing to the replacement form. The scanner emits
// E_LEX_REMOVED_KEYWORD when it encounters any of these names. The token
// itself is still tokenised normally (as keyword or IDENT) so downstream
// passes do not crash; the diagnostic is the surface signal.
var removedKeywords = map[string]string{
	// Bitwise / shift operators -> Bits.bit_and / bit_or / bit_xor / not /
	// shift_left / shift_right.
	"band": "Bits.bit_and",
	"bor":  "Bits.bit_or",
	"bxor": "Bits.bit_xor",
	"bnot": "Bits.not",
	"shl":  "Bits.shift_left",
	"shr":  "Bits.shift_right",
	// mod / div / rem -> Math.quotient / Math.remainder.
	"mod": "Math.remainder",
	"div": "Math.quotient",
	"rem": "Math.remainder",
	// Concurrency / type forms.
	"spawn":   "Task.start (or Task.detach)",
	"subtype": "type X is ...",
	"range":   "named subtype declaration",
	"derives": "is base + override",
	// `implements` was removed with the old contract-conformance syntax
	// (R-01-REMOVED-1). Brief 80 had re-used it for the provider-unit
	// header; the spec spells that clause with the contextual `provides`
	// (`package X provides P` / `gateway X provides P`, §12.14,
	// R-01-CONTEXTUAL-1), so `implements` is removed again (#438 sweep).
	"implements": "`is <contract>` for contract satisfaction, or `provides P` in a provider unit's header (§12.14)",
	// Ada-style decimal-syntax shift (decimal/i128-representation M0,
	// 2026-05): `digits N a..b` now means the IEEE-float surface (was
	// `approximate digits N a..b`); the fixed-point surface is
	// `delta D a..b` where D = 10^-K.
	"approximate": "`digits N a..b` (the `approximate` qualifier is dropped; the fixed-point form is now `delta D a..b`)",
	// Function-section / loop legacy separators.
	"begin": "function body starts after is",
	"loop":  "while or for",
	"do":    "while or for",
	"then":  "case ... when X then ...",
}

// terminatesStatement reports whether a token of kind k can end a statement
// (and therefore triggers TERM insertion when it is the last token on a
// physical line). The set follows §5 of chapter 2 plus QUESTION (the
// existence operator), which is a value-completing postfix and naturally
// ends a statement when at line end.
func terminatesStatement(k TokenKind) bool {
	switch k {
	case IDENT,
		INT, REAL, CHAR, STRING, TRISTR,
		RPAREN, RBRACKET,
		QUESTION,
		KW_END, KW_TRUE, KW_FALSE, KW_NONE,
		KW_RETURN, KW_YIELD, KW_EXIT:
		return true
	}
	return false
}

// String returns a short readable name for k, suitable for diagnostics and
// test failures. The names match the constant identifiers exactly so a test
// failure can be grepped against the source.
func (k TokenKind) String() string {
	if int(k) < len(tokenNames) && tokenNames[k] != "" {
		return tokenNames[k]
	}
	return "TokenKind(?)"
}

// tokenNames is filled in init() so adding a new TokenKind is a
// single-place change in the const block above.
var tokenNames [int(EOF) + 1]string

func init() {
	tokenNames[INT] = "INT"
	tokenNames[REAL] = "REAL"
	tokenNames[CHAR] = "CHAR"
	tokenNames[STRING] = "STRING"
	tokenNames[TRISTR] = "TRISTR"
	tokenNames[IDENT] = "IDENT"

	tokenNames[KW_AND] = "KW_AND"
	tokenNames[KW_APPROXIMATE] = "KW_APPROXIMATE"
	tokenNames[KW_ASSERT] = "KW_ASSERT"
	tokenNames[KW_BEGIN] = "KW_BEGIN"
	tokenNames[KW_CALLBACK] = "KW_CALLBACK"
	tokenNames[KW_CASE] = "KW_CASE"
	tokenNames[KW_CLASS] = "KW_CLASS"
	tokenNames[KW_CONSTRUCTOR] = "KW_CONSTRUCTOR"
	tokenNames[KW_CONTRACT] = "KW_CONTRACT"
	tokenNames[KW_DELTA] = "KW_DELTA"
	tokenNames[KW_DERIVES] = "KW_DERIVES"
	tokenNames[KW_DO] = "KW_DO"
	tokenNames[KW_ELSE] = "KW_ELSE"
	tokenNames[KW_ELSIF] = "KW_ELSIF"
	tokenNames[KW_END] = "KW_END"
	tokenNames[KW_EXIT] = "KW_EXIT"
	tokenNames[KW_EXTERNAL] = "KW_EXTERNAL"
	tokenNames[KW_FALSE] = "KW_FALSE"
	tokenNames[KW_FOR] = "KW_FOR"
	tokenNames[KW_FROM] = "KW_FROM"
	tokenNames[KW_FUNCTION] = "KW_FUNCTION"
	tokenNames[KW_GATEWAY] = "KW_GATEWAY"
	tokenNames[KW_GROUP] = "KW_GROUP"
	tokenNames[KW_IF] = "KW_IF"
	tokenNames[KW_IMPLEMENTS] = "KW_IMPLEMENTS"
	tokenNames[KW_IN] = "KW_IN"
	tokenNames[KW_INTERNAL] = "KW_INTERNAL"
	tokenNames[KW_IS] = "KW_IS"
	tokenNames[KW_LAYOUT] = "KW_LAYOUT"
	tokenNames[KW_LOOP] = "KW_LOOP"
	tokenNames[KW_MOD] = "KW_MOD"
	tokenNames[KW_MUTABLE] = "KW_MUTABLE"
	tokenNames[KW_NONE] = "KW_NONE"
	tokenNames[KW_NOT] = "KW_NOT"
	tokenNames[KW_OR] = "KW_OR"
	tokenNames[KW_PACKAGE] = "KW_PACKAGE"
	tokenNames[KW_PANIC] = "KW_PANIC"
	tokenNames[KW_PRIVATE] = "KW_PRIVATE"
	tokenNames[KW_PUBLIC] = "KW_PUBLIC"
	tokenNames[KW_REQUIRE] = "KW_REQUIRE"
	tokenNames[KW_ENSURE] = "KW_ENSURE"
	tokenNames[KW_XOR] = "KW_XOR"
	tokenNames[KW_IMPLIES] = "KW_IMPLIES"
	tokenNames[KW_RESPOND] = "KW_RESPOND"
	tokenNames[KW_RETURN] = "KW_RETURN"
	tokenNames[KW_SELECT] = "KW_SELECT"
	tokenNames[KW_SPAWN] = "KW_SPAWN"
	tokenNames[KW_STEP] = "KW_STEP"
	tokenNames[KW_SUBTYPE] = "KW_SUBTYPE"
	tokenNames[KW_THEN] = "KW_THEN"
	tokenNames[KW_TRUE] = "KW_TRUE"
	tokenNames[KW_TRY] = "KW_TRY"
	tokenNames[KW_TYPE] = "KW_TYPE"
	tokenNames[KW_USE] = "KW_USE"
	tokenNames[KW_WHEN] = "KW_WHEN"
	tokenNames[KW_WHILE] = "KW_WHILE"
	tokenNames[KW_WITH] = "KW_WITH"
	tokenNames[KW_YIELD] = "KW_YIELD"
	tokenNames[KW_BAND] = "KW_BAND"
	tokenNames[KW_BOR] = "KW_BOR"
	tokenNames[KW_BXOR] = "KW_BXOR"
	tokenNames[KW_BNOT] = "KW_BNOT"
	tokenNames[KW_SHL] = "KW_SHL"
	tokenNames[KW_SHR] = "KW_SHR"

	tokenNames[PLUS] = "PLUS"
	tokenNames[MINUS] = "MINUS"
	tokenNames[STAR] = "STAR"
	tokenNames[SLASH] = "SLASH"
	tokenNames[STARSTAR] = "STARSTAR"
	tokenNames[AMP] = "AMP"
	tokenNames[FAT_ARROW] = "FAT_ARROW"
	tokenNames[PLUS_EQ] = "PLUS_EQ"
	tokenNames[MINUS_EQ] = "MINUS_EQ"
	tokenNames[STAR_EQ] = "STAR_EQ"
	tokenNames[SLASH_EQ] = "SLASH_EQ"
	tokenNames[STARSTAR_EQ] = "STARSTAR_EQ"
	tokenNames[AMP_EQ] = "AMP_EQ"
	tokenNames[BAND_EQ] = "BAND_EQ"
	tokenNames[BOR_EQ] = "BOR_EQ"
	tokenNames[BXOR_EQ] = "BXOR_EQ"
	tokenNames[SHL_EQ] = "SHL_EQ"
	tokenNames[SHR_EQ] = "SHR_EQ"
	tokenNames[EQ] = "EQ"
	tokenNames[EQEQ] = "EQEQ"
	tokenNames[SLASHEQ] = "SLASHEQ"
	tokenNames[LT] = "LT"
	tokenNames[GT] = "GT"
	tokenNames[LTEQ] = "LTEQ"
	tokenNames[GTEQ] = "GTEQ"

	tokenNames[LPAREN] = "LPAREN"
	tokenNames[RPAREN] = "RPAREN"
	tokenNames[LBRACKET] = "LBRACKET"
	tokenNames[RBRACKET] = "RBRACKET"
	tokenNames[COMMA] = "COMMA"
	tokenNames[DOT] = "DOT"
	tokenNames[DOTDOT] = "DOTDOT"
	tokenNames[COLON] = "COLON"
	tokenNames[TICK] = "TICK"
	tokenNames[AT] = "AT"
	tokenNames[PIPE] = "PIPE"
	tokenNames[QUESTION] = "QUESTION"
	tokenNames[DOTQUESTION] = "DOTQUESTION"

	tokenNames[TERM] = "TERM"
	tokenNames[EOF] = "EOF"
}
