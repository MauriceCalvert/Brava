# ebnfparser.brava — parsers generated from W3C EBNF, at work

## Contents

1. [What this example is](#what-this-example-is)
2. [Layout](#layout)
3. [Making a parser for a language](#making-a-parser-for-a-language)
4. [Using it](#using-it)
5. [The deliberate errors](#the-deliberate-errors)
6. [Expected output](#expected-output)

## What this example is

Each language here is a grammar `x.ebnf` in W3C EBNF and an example
text. The parser for the language is a package generated once by
`examples/ebnfparse` and compiled into this program like any other
package. The program parses each example, then makes deliberate edits to
it, one at a time, and shows where the parser refuses each edited text.

## Layout

| Path | What it holds |
|------|---------------|
| `ebnfparser.brava` | the program |
| `languages/json.ebnf`, `languages/example.json` | JSON (RFC 8259) and an example |
| `languages/xml.ebnf`, `languages/example.xml` | the core of XML 1.0 and an example |
| `JsonParser/json_parser.brava` | generated from `json.ebnf` |
| `XmlParser/xml_parser.brava` | generated from `xml.ebnf` |

## Making a parser for a language

Generation is one step, run once per grammar change:

```
ebnfparse languages/json.ebnf JsonParser/json_parser.brava JsonParser
ebnfparse languages/xml.ebnf XmlParser/xml_parser.brava XmlParser
```

`ebnfparse` is the program of `examples/ebnfparse`. The package goes in
a directory named like it (R-12-DISK-6). It is generated source, so it
is regenerated rather than edited; it proves clean like any example.

A Parse rule is a named function compiled into the program
(R-17-GRAMMAR-2), so the parser cannot be generated and loaded by the
program that uses it: generation and use are two programs, the second
compiled after the first has run.

## Using it

```brava
use Parse
use JsonParser

got: Result(Match, ParseError) = Parse.parse(text, JsonParser.GRAMMAR)
```

`ebnfparser json <file>` or `ebnfparser xml <file>` checks one file and
prints `parses` or the error. With no argument it runs the
demonstration below.

## The deliberate errors

Each edit replaces the first occurrence of a piece of the example. The
error is reported at the end of the longest viable prefix
(R-17-PARSEERR-4): the first character no continuation of the text can
accept.

- JSON: a missing or trailing comma, an unquoted key, `True` for `true`,
  a leading zero, an exponent without digits and an unclosed object are
  each refused at the character that breaks the grammar; the unclosed
  object at the end of the input.
- XML, `--` inside a comment and a processing instruction named `xml`
  are refused by the exclusions of the Recommendation's productions 15
  and 17 (`except`, R-17-PARSE-28); an unquoted attribute, `<` in an
  attribute value and a bare `&` by the plain productions.
- `]]>` in character data is refused by the exclusion of production 14,
  at the `>` that completes `]]>`: the excluded operand
  `[^<&]* ']]>' [^<&]*` ends in a repetition of the class the first
  operand reads, so once it matches, no longer text can escape it
  (R-17-PARSE-28).
- The processing instruction named `xml` is refused at the space after
  `<?xml`, although the CDATA section before it leaves a
  `Char* - (Char* ']]>' Char*)` exclusion open: that exclusion is
  closed from its first `]]>` on, so it does not carry the error to the
  end of the input.
- An end tag that names another element parses. Matching start and end
  tags is a well-formedness constraint (`[ wfc: Element Type Match ]`),
  not a context-free property: the grammar keeps it as a note, and a
  program checks it after the parse, from the match.

## Expected output

```
ebnfparser: parsers generated from W3C EBNF

== json: languages/example.json
example: parses
  a missing comma: refused at 4:19: Error: unexpected character U+0022 """
  a trailing comma: refused at 4:29: Error: unexpected character U+005D "]"
  an unquoted key: refused at 7:14: Error: unexpected character U+0064 "d"
  a capitalised literal: refused at 5:15: Error: unexpected character U+0054 "T"
  a leading zero: refused at 7:24: Error: unexpected character U+0031 "1"
  an exponent without digits: refused at 7:44: Error: unexpected character U+007D "}"
  an unclosed object: refused at 9:1: Error: unexpected end of input

== xml: languages/example.xml
example: parses
  -- inside a comment: refused at 2:16: Error: unexpected character U+0020 " "
  an unquoted attribute: refused at 4:12: Error: unexpected character U+0062 "b"
  < in an attribute value: refused at 4:23: Error: unexpected character U+003C "<"
  a bare &: refused at 5:21: Error: unexpected character U+0020 " "
  ]]> in character data: refused at 5:35: Error: unexpected character U+003E ">"
  a processing instruction named xml: refused at 9:8: Error: unexpected character U+0020 " "
  an end tag that names another element: parses
```
