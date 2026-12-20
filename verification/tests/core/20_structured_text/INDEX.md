# 20. Structured text parsing: fixture index

One row per normative rule `R-20-*` of the specification, in document order. The chapter is [`docs/spec/20_structured_text.md`](../../../../docs/spec/20_structured_text.md); rules of this chapter that live in a library reference page link to that page.

- **Category** is the rule's kind as tagged in the specification: `normal` (a program must be accepted and behave as stated), `robust` (a program must be rejected with the named diagnostic), `runtime` (a program must panic as stated), and `boundary` or `structural` where the rule says so.
- **Diagnostic** is the code or panic group the rule names, if any. Codes are listed in [`diagnostic_codes.md`](../../../diagnostic_codes.md).
- **Fixtures** are the files in the rule's directory. By convention `pos.brava` must be accepted and `neg.brava` must be rejected; each file's `#@` header states exactly what is expected of it. A trailing `/` marks a directory of packages or data the fixtures use.
- **Rule** is the first sentence of the rule's text; the specification is authoritative.

27 rules; 27 have a fixture directory here.

| Rule | Category | Diagnostic | Fixtures | Rule text |
|---|---|---|---|---|
| [R-20-DEF-1](R-20-DEF-1/README.md) | normal | — | `neg_bare_parse.brava`, `pos.brava` | Brava provides three standard library packages for parsing structured text. |
| [R-20-ARCH-1](R-20-ARCH-1/README.md) | normal | — | `pos.brava` | Every parser has two layers. |
| [R-20-ERROR_TYPES-1](R-20-ERROR_TYPES-1/README.md) | normal | — | `neg_no_use_parse.brava`, `pos.brava` | All three parsers share the error-reporting types defined in the Parse package (§17.22.5). |
| [R-20-ERROR-1](R-20-ERROR-1/README.md) | normal | — | `pos.brava` | **Design rules for error messages:** |
| [R-20-RESULT-1](R-20-RESULT-1/README.md) | normal | — | `pos.brava` | **Parse result:** |
| [R-20-RESULT-2](R-20-RESULT-2/README.md) | normal | — | `pos.brava` | The caller checks `is_empty(result.errors)` to determine whether the input was valid. |
| [R-20-RECOVERY-1](R-20-RECOVERY-1/README.md) | robust | — | `pos.brava` | Each parser uses format-appropriate recovery when it encounters an error. |
| [R-20-HTML-1](R-20-HTML-1/README.md) | normal | — | `pos.brava` | The Html parser handles well-formed HTML5. |
| [R-20-HTML_MODEL-1](R-20-HTML_MODEL-1/README.md) | structural | — | `pos.brava` | `HtmlElement` is a class with tag name, attributes (as a `Map(String, String)`), child nodes, and source position. |
| [R-20-HTML_VOID-1](R-20-HTML_VOID-1/README.md) | normal | — | `pos.brava` | The following HTML elements are self-closing and must not have a close tag. |
| [R-20-HTML_AUTOCLOSE-1](R-20-HTML_AUTOCLOSE-1/README.md) | normal | — | `pos.brava` | Certain elements automatically close their preceding sibling when opened. |
| [R-20-HTML_ERRORS-1](R-20-HTML_ERRORS-1/README.md) | robust | — | `pos.brava` | \| Error \| Severity \| Message example \| \|-------\|----------\|----------------\| \| Unterminated comment \| Error \| `unterminated comment. |
| [R-20-HTML_QUERY-1](R-20-HTML_QUERY-1/README.md) | normal | — | `pos.brava` | All query functions search recursively through the subtree rooted at `e`. |
| [R-20-XML-1](R-20-XML-1/README.md) | normal | — | `pos.brava` | The Xml parser handles well-formed XML 1.0. |
| [R-20-XML_MODEL-1](R-20-XML_MODEL-1/README.md) | structural | — | `pos.brava` | `XmlElement` has the fields of `HtmlElement` (§20.4.2) plus `namespace_uri. |
| [R-20-XML_DIFF-1](R-20-XML_DIFF-1/README.md) | normal | — | `pos.brava` | \| Property \| Html \| Xml \| \|----------\|------\|-----\| \| Case sensitivity \| Tags lower-cased \| Case-sensitive \| \| Void elements \| 14 predefined \| None — use `<br/>` \| \| Auto-close \| Yes (p, li, ...) \| No \| \| Unquoted … |
| [R-20-XML_PROLOG-1](R-20-XML_PROLOG-1/README.md) | normal | — | `pos.brava` | The `<?xml version="1.0" encoding="UTF-8"?>` declaration is parsed using Parse patterns. |
| [R-20-XML_ERRORS-1](R-20-XML_ERRORS-1/README.md) | robust | — | `pos.brava` | All errors from §20.4.6, plus. |
| [R-20-JSON-1](R-20-JSON-1/README.md) | normal | — | `pos.brava` | The Json parser implements RFC 8259. It accepts any JSON text whose top-level value is an object, array, string, number, `true`, `false`, or `null`. |
| [R-20-JSON-2](R-20-JSON-2/README.md) | normal | — | `pos.brava` | **Numbers are strings.** `JsonNumber` stores the number's textual representation, not a parsed numeric value. |
| [R-20-JSON-8](R-20-JSON-8/README.md) | robust | `E_UNPROVEN` | `neg_literal_not_number.brava`, `neg_non_literal.brava`, `pos_literal_constant.brava`, `pos_literal_number.brava`, `pos_number_function.brava` | `JsonNumber(value = s)` is accepted only where `s` is proven to match the JSON number grammar (RFC 8259 §6). |
| [R-20-JSON_ESCAPE-1](R-20-JSON_ESCAPE-1/README.md) | normal | — | `pos.brava` | JSON strings use backslash escapes (`\"`, `\\`, `\/`, `\b`, `\f`, `\n`, `\r`, `\t`, `\uXXXX`). |
| [R-20-JSON_ESCAPE-2](R-20-JSON_ESCAPE-2/README.md) | normal | — | `pos.brava` | Conversely, `to_json` and `to_json_pretty` apply JSON escaping when serialising brava strings back to JSON. |
| [R-20-JSON_ACCESS-1](R-20-JSON_ACCESS-1/README.md) | normal | — | `pos.brava` | All access helpers return `@T` (optional reference). |
| [R-20-JSON_SERIALISE-1](R-20-JSON_SERIALISE-1/README.md) | normal | — | `pos.brava` | `to_json` produces compact JSON with no whitespace. |
| [R-20-JSON_ERRORS-1](R-20-JSON_ERRORS-1/README.md) | robust | — | `pos.brava` | \| Error \| Severity \| Message example \| \|-------\|----------\|----------------\| \| Unterminated string \| Error \| `unterminated string. |
| [R-20-NOTDO-1](R-20-NOTDO-1/README.md) | boundary | — | `pos.brava` | **DTD/Schema validation (Xml).** The parser checks syntactic well-formedness only. |
