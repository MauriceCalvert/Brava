# 20. Structured text parsing

*Normative specification. For design rationale, see [`rationale/14_structured_text.md`](../rationale/14_structured_text.md).*

<!-- R-20-DEF-1, normal -->
Brava provides three standard library packages for parsing
structured text: Html, Xml, and Json. All three share a
common architecture, error model, and design philosophy.

## 20.1 Architecture

<!-- R-20-ARCH-1, normal -->
Every parser has two layers:

**Layer 1 — Tokeniser.** Parse patterns (§17.22) recognise the flat
lexical elements of the format: tags, strings, numbers, keywords,
comments, entities. The tokeniser walks the input with `find_after`,
advancing a position cursor. Output: a `List(Token)`.

**Layer 2 — Structure builder.** Plain brava code consumes the token
sequence and builds a tree. For markup languages (Html, Xml) this is
a stack-based algorithm: open tags push, close tags pop. For Json this
is recursive descent. The builder handles nesting, validates structure,
and reports errors.

This separation follows from what each layer is good at. Parse
(and DFAs in general) can recognise flat patterns efficiently but
cannot count — they cannot match a `<div>` to its `</div>` across
arbitrary nesting. Plain brava code can count, recurse, and maintain
state, but is verbose for character-level pattern matching. Each
layer does what it does well.

## 20.2 Error model

<!-- R-20-ERROR_TYPES-1, normal -->
All three parsers share the error-reporting types defined in the Parse
package (§17.22.5): `TextPosition`, `Severity`, `ParseError`, and
`format_error`. The structured text parsers `use Parse` to import
these types.

```brava
# From Parse (§17.22.5) — not redefined here.
# TextPosition: line, column, offset
# Severity: Error | Warning
# ParseError: severity, position, message
# format_error: "line:column: severity: message"
```

<!-- R-20-ERROR-1, normal -->
**Design rules for error messages:**

- Every error includes the exact source position (line, column, byte
  offset) where the problem was detected.
- The message explains what was expected and what was found.
  Example: `expected tag name after </, found ">"`.
- The message includes relevant context from the source (the tag name,
  the attribute name, the unclosed element's position).
- The parser never panics on malformed input. It records the error,
  applies a recovery strategy, and continues to collect further errors.
  The caller receives both the (partial) tree and the complete error
  list.
- Severity is `Error` for structural violations and `Warning` for
  recoverable issues (e.g. duplicate HTML attributes, implicitly
  closed elements, misplaced DOCTYPE).

<!-- R-20-RESULT-1, normal -->
**Parse result:**

Each parser returns a result group containing the parsed structure and
the error list:

```brava
# Html
group ParseResult is
    document: Document
    errors: List(ParseError)
end ParseResult

# Json
group ParseResult is
    value: JsonValue
    errors: List(ParseError)
end ParseResult
```

<!-- R-20-RESULT-2, normal -->
The caller checks `is_empty(result.errors)` to determine whether the
input was valid. If errors are present, the parsed structure is partial
but still usable — elements parsed before the first error are intact.

## 20.3 Recovery strategies

<!-- R-20-RECOVERY-1, robust -->
Each parser uses format-appropriate recovery when it encounters an
error:

| Error | Recovery |
|-------|----------|
| Unterminated comment/CDATA | Treat rest of input as comment/CDATA |
| Unterminated tag | Self-close and continue |
| Malformed close tag | Skip the `</` and continue |
| Unrecognised markup | Skip the character and continue |
| Unterminated string (Json) | Skip to next `"` or end of input |
| Unexpected token | Skip one token and continue |
| Misnested elements | Close intervening elements (Html) or report (Xml) |
| Unclosed elements at EOF | Close all and report each |
| Trailing content after value (Json) | Report and stop |

The goal is to maximise the number of errors reported in a single
parse, so the programmer can fix them all at once rather than
iterating one error at a time.

## 20.4 Html

### 20.4.1 Scope

<!-- R-20-HTML-1, normal -->
The Html parser handles well-formed HTML5. It is not a browser-grade
error-recovery engine — it does not implement the HTML5 adoption agency
algorithm, foster parenting, or the dozens of special-case rules that
browsers use to interpret malformed markup. It parses correct HTML
correctly and reports clear errors for incorrect HTML.

### 20.4.2 Document model

```brava
group Document is
    root: HtmlElement
end Document

type Node is
    (ElementNode(element: HtmlElement),
     TextNode(text: String),
     CommentNode(text: String))
```

<!-- R-20-HTML_MODEL-1, structural -->
`HtmlElement` is a class with tag name, attributes (as a
`Map(String, String)`), child nodes, and source position. The class
names carry their package (`HtmlElement`, `XmlElement`).

### 20.4.3 Tokeniser patterns

The tokeniser uses these Parse patterns:

- `TAG_NAME`: word characters and hyphens (for custom elements)
- `ATTR_NAME`: word characters, hyphens, colons, dots
- `DOUBLE_QUOTED`, `SINGLE_QUOTED`, `UNQUOTED_VAL`: attribute values
- `COMMENT_START`, `COMMENT_END`: `<!--` and `-->`
- `DOCTYPE_PAT`: `<!DOCTYPE ...>`
- `NAMED_ENTITY`, `NUMERIC_ENTITY`, `HEX_ENTITY`: character references

### 20.4.4 Void elements

<!-- R-20-HTML_VOID-1, normal -->
The following HTML elements are self-closing and must not
have a close tag: `area`, `base`, `br`, `col`, `embed`,
`hr`, `img`, `input`, `link`, `meta`, `param`, `source`,
`track`, `wbr`. A close tag for a void element is reported
as an error and ignored.

### 20.4.5 Auto-closing

<!-- R-20-HTML_AUTOCLOSE-1, normal -->
Certain elements automatically close their preceding sibling when
opened. For example, `<p><p>` closes the first `<p>` before opening
the second. The parser implements auto-close rules for: `p`, `li`,
`dt`/`dd`, `th`/`td`, `tr`, `thead`/`tbody`/`tfoot`, `option`,
`optgroup`.

### 20.4.6 Errors detected

<!-- R-20-HTML_ERRORS-1, robust -->
| Error | Severity | Message example |
|-------|----------|----------------|
| Unterminated comment | Error | `unterminated comment: found <!-- but no matching -->` |
| Malformed close tag | Error | `malformed close tag: expected tag name after </` |
| Junk in close tag | Warning | `unexpected character in </div>: expected >` |
| Unterminated close tag | Error | `unterminated close tag: </div is missing >` |
| Malformed open tag | Error | `malformed open tag: expected tag name after <` |
| Unexpected attr char | Error | `unexpected character in <div> attributes: "{"` |
| Duplicate attribute | Warning | `duplicate attribute 'class' in <div>` |
| Unterminated attr value | Error | `unterminated attribute value for 'href' in <a>` |
| Invalid attr value | Error | `invalid attribute value for 'href' in <a>` |
| Unterminated open tag | Error | `unterminated tag: <div is missing >` |
| Stray `<!` | Error | `unrecognised markup: '<!' followed by "x"` |
| Close tag for void | Error | `</br> is a void element and must not have a close tag` |
| No matching open tag | Error | `</span> has no matching open tag` |
| Implicit close | Warning | `</div> implicitly closes <p> opened at line 3, column 5` |
| Misplaced DOCTYPE | Warning | `DOCTYPE should appear at the start of the document` |
| Unclosed element | Warning | `<div> opened here is never closed` |

### 20.4.7 Query functions

```brava
function find_first(e: HtmlElement, tag: String) return @HtmlElement
    require none
    ensure  none
function find_all_elements(e: HtmlElement, tag: String) return List(HtmlElement)
    require none
    ensure  none
function find_by_attribute(e: HtmlElement, attr: String) return List(HtmlElement)
    require none
    ensure  none
function find_by_class(e: HtmlElement, cls: String) return List(HtmlElement)
    require none
    ensure  none
function text_of(e: @HtmlElement) return String
    require none
    ensure  none
```

<!-- R-20-HTML_QUERY-1, normal -->
All query functions search recursively through the subtree rooted at
`e`. `text_of` concatenates all text nodes in document order.


## 20.5 Xml

### 20.5.1 Scope

<!-- R-20-XML-1, normal -->
The Xml parser handles well-formed XML 1.0. It does not
validate against a DTD or schema — it checks syntactic
well-formedness only.

### 20.5.2 Document model

```brava
group XmlDocument is
    prolog: @Prolog
    root: XmlElement
end XmlDocument

group Prolog is
    version: String
    encoding: @String
    standalone: @String
end Prolog

type Node is
    (ElementNode(element: XmlElement),
     TextNode(text: String),
     CdataNode(text: String),
     CommentNode(text: String),
     PiNode(target: String, data: String))
```

<!-- R-20-XML_MODEL-1, structural -->
`XmlElement` has the fields of `HtmlElement` (§20.4.2) plus
`namespace_uri: @String`, extracted from `xmlns`.

### 20.5.3 Differences from Html

<!-- R-20-XML_DIFF-1, normal -->
| Property | Html | Xml |
|----------|------|-----|
| Case sensitivity | Tags lower-cased | Case-sensitive |
| Void elements | 14 predefined | None — use `<br/>` |
| Auto-close | Yes (p, li, ...) | No |
| Unquoted attributes | Permitted | Error |
| Boolean attributes | Permitted | Error |
| Duplicate attributes | Warning | Error |
| Misnested elements | Warning | Error |
| CDATA sections | No | Yes |
| Processing instructions | No | Yes |
| Root element count | Lenient | Exactly one required |
| `--` in comments | Permitted | Error |

### 20.5.4 Tokeniser additions

Beyond the patterns shared with Html, the Xml tokeniser adds:

- `CDATA_START`, `CDATA_END`: `<![CDATA[` and `]]>`
- `PI_START`, `PI_END`: `<?` and `?>`
- `DOUBLE_HYPHEN`: `--` (to detect the XML comment violation)
- `XML_NAME`: XML name production (letter or underscore start,
  letters, digits, hyphens, dots, underscores, colons)

### 20.5.5 Prolog parsing

<!-- R-20-XML_PROLOG-1, normal -->
The `<?xml version="1.0" encoding="UTF-8"?>` declaration is parsed
using Parse patterns. The parser extracts `version`, `encoding`, and
`standalone` attributes. Other processing instructions are preserved
as `PiNode` in the tree.

### 20.5.6 Errors detected

<!-- R-20-XML_ERRORS-1, robust -->
All errors from §20.4.6, plus:

| Error | Severity | Message example |
|-------|----------|----------------|
| `--` inside comment | Error | `illegal -- inside XML comment` |
| Unterminated CDATA | Error | `unterminated CDATA section` |
| Unterminated PI | Error | `unterminated processing instruction` |
| Unquoted attribute | Error | `attribute 'id' has an unquoted value: XML requires quotes` |
| Missing attribute value | Error | `attribute 'id' has no value: XML requires name="value"` |
| Duplicate attribute | Error | `duplicate attribute 'id': XML forbids duplicate attributes` |
| Misnested elements | Error | `</b> closes <i>: XML requires proper nesting` |
| Unclosed element | Error | `<root> is never closed: XML requires a matching close tag` |
| No root element | Error | `XML document has no root element` |
| Multiple roots | Error | `XML document has 2 root elements: only one is permitted` |


## 20.6 Json

### 20.6.1 Scope

<!-- R-20-JSON-1, normal -->
The Json parser implements RFC 8259. It accepts any JSON
text whose top-level value is an object, array, string,
number, `true`, `false`, or `null`.

### 20.6.2 Value model

```brava
type JsonValue is
    (JsonObject(members: Map(String, JsonValue)),
     JsonArray(elements: List(JsonValue)),
     JsonString(value: String),
     JsonNumber(value: String),
     JsonBool(value: Boolean),
     JsonNull)
```

<!-- R-20-JSON-2, normal -->
**Numbers are strings.** `JsonNumber` stores the number's
textual representation, not a parsed numeric value. The
caller converts to the desired brava numeric type, choosing
the precision and range appropriate for their use case.
This avoids precision loss from premature conversion (a
20-digit integer cannot be represented exactly in IEEE
float64).

<!-- R-20-JSON-8, robust, E_UNPROVEN -->
`JsonNumber(value = s)` is accepted only where `s` is proven to match the JSON
number grammar (RFC 8259 §6): a literal is checked statically, any other text
goes through `Json.number(text)`, which returns `Result(JsonValue, ParseError)`.
A `JsonValue` therefore never holds an invalid number and both serialisers stay
total (`require none`). The package's own parser constructs `JsonNumber` from a
lexed number token, which satisfies the grammar by construction. The checker
proves a string literal (or a constant initialised by one) against the grammar;
any other text is `E_UNPROVEN`, because the proof layer has no string-pattern
fact, so non-literal text takes the `Json.number` route. `examples/json/MiniJson`
declares its own `JsonValue`, a separate type that this rule does not govern.

### 20.6.3 Parser structure

Unlike the markup parsers, Json uses recursive descent rather than a
stack. The grammar is LL(1):

```
value   = object | array | string | number | "true" | "false" | "null"
object  = "{" [ member { "," member } ] "}"
member  = string ":" value
array   = "[" [ value { "," value } ] "]"
```

Three mutually recursive functions (`parse_value`, `parse_object`,
`parse_array`) implement this directly.

### 20.6.4 String escaping

<!-- R-20-JSON_ESCAPE-1, normal -->
JSON strings use backslash escapes (`\"`, `\\`, `\/`, `\b`, `\f`,
`\n`, `\r`, `\t`, `\uXXXX`). This differs from brava's own string
syntax (which has no escapes). The Json parser handles the unescaping
internally: the `value` field of a `JsonString` contains the decoded
text, not the raw JSON representation.

<!-- R-20-JSON_ESCAPE-2, normal -->
Conversely, `to_json` and `to_json_pretty` apply JSON escaping when
serialising brava strings back to JSON.

### 20.6.5 Access helpers

```brava
function get_member(v: JsonValue, key: String) return @JsonValue
    require none
    ensure  none
function get_string(v: JsonValue, key: String) return @String
    require none
    ensure  none
function get_number(v: JsonValue, key: String) return @String
    require none
    ensure  none
function get_bool(v: JsonValue, key: String) return @Boolean
    require none
    ensure  none
function get_element(v: JsonValue, index: Integral) return @JsonValue
    require none
    ensure  none
function json_count(v: JsonValue) return Integral
    require none
    ensure  none
function is_null(v: JsonValue) return Boolean
    require none
    ensure  none
```

<!-- R-20-JSON_ACCESS-1, normal -->
All access helpers return `@T` (optional reference). They return `NONE`
when the value is not the expected type or when the key/index does not
exist. This allows safe chaining:

```brava
result: ParseResult = parse(text)
name: @String = get_string(result.value, "name")
if name?
    process(name)
end if
```

### 20.6.6 Serialisation

```brava
function to_json(v: JsonValue) return String
    require none
    ensure  none
function to_json_pretty(v: JsonValue) return String
    require none
    ensure  none
```

<!-- R-20-JSON_SERIALISE-1, normal -->
`to_json` produces compact JSON with no whitespace. `to_json_pretty`
produces indented JSON (2-space indent). Both handle all JSON escaping
correctly.

### 20.6.7 Errors detected

<!-- R-20-JSON_ERRORS-1, robust -->
| Error | Severity | Message example |
|-------|----------|----------------|
| Unterminated string | Error | `unterminated string: opening quote has no matching close` |
| Unexpected character | Error | `unexpected character: "{" (JSON values must be ...)` |
| Non-string key | Error | `object key must be a string, found number_tok '42'` |
| Missing colon | Error | `expected ":" after object key 'name', found string_tok` |
| Trailing comma | Error | `trailing comma in object: JSON does not permit comma before }` |
| Duplicate key | Warning | `duplicate object key 'name': previous value overwritten` |
| Missing separator | Error | `expected "," or "}" after object member` |
| Unterminated object | Error | `unterminated object: expected } before end of input` |
| Unterminated array | Error | `unterminated array: expected ] before end of input` |
| Trailing content | Error | `unexpected content after JSON value` |
| Empty input | Error | `empty input: expected a JSON value` |
| Nesting over 256 | Error | `nesting deeper than 256` (parsing stops, R-17-JSON-6) |
| Number over 4096 characters | Error | `number longer than 4096 characters` |
| More than 100 errors | Error | `too many errors: further errors are not recorded` (parsing stops) |


## 20.7 Usage patterns

### 20.7.1 Parse and check

The standard usage pattern for all three parsers:

```brava
use Json
use Parse     # format_error; with it in use, `parse` is written `Json.parse`

result: ParseResult = Json.parse(input)
if not is_empty(result.errors)
    for e in result.errors
        Io.print_line(format_error(e))
    end for
    # Decide: reject or use partial result
end if
# Use result.value (Json) or result.document (Html, Xml)
```

### 20.7.2 Extract data from HTML

```brava
use Html

result: ParseResult = parse(page_source)
links: List(HtmlElement) = find_all_elements(result.document.root, "a")
for link in links
    href: @String = attribute(link, "href")
    if href?
        process_url(href)
    end if
end for
```

### 20.7.3 Read configuration from XML

```brava
use Xml

result: ParseResult = parse(config_text)
db: @XmlElement = find_first(result.document.root, "database")
if db?
    host: String = text_of(find_first(db, "host"))
    port: String = text_of(find_first(db, "port"))
end if
```

### 20.7.4 Parse and transform JSON

```brava
use Json

result: ParseResult = parse(api_response)
items: @JsonValue = get_member(result.value, "items")
if items?
    case items is
        when JsonArray
            for i in 1..json_count(items)
                item: @JsonValue = get_element(items, i)
                next when not item?
                name: @String = get_string(item, "name")
                if name?
                    process(name)
                end if
            end for
        when JsonObject | JsonString | JsonNumber | JsonBool | JsonNull
            # not an array; ignore
    end case
end if
```

### 20.7.5 Round-trip JSON

```brava
use Json

# Parse
result: ParseResult = parse(original)
# Modify (would require building a new tree)
# Serialise
output: String = to_json_pretty(result.value)
```


## 20.8 What the parsers do not do

<!-- R-20-NOTDO-1, boundary -->
- **DTD/Schema validation (Xml).** The parser checks syntactic
  well-formedness only. Schema validation is a separate concern that
  belongs in a dedicated package.
- **CSS selectors (Html).** The query functions search by tag name,
  attribute, and class. Full CSS selector support (combinators,
  pseudo-classes) would be a separate package.
- **XPath/XQuery (Xml).** Query chains (§9.5) provide a brava-native
  alternative for most tree traversals.
- **JSON Pointer/JSONPath.** Use `get_member` and `get_element` for
  navigation, or write a path-walking function.
- **Streaming/SAX-style parsing.** All three parsers load the entire
  input into memory. For very large documents, a streaming parser
  would be a separate package.
- **Browser-grade error recovery (Html).** The parser reports errors
  clearly but does not implement the full HTML5 error-recovery
  algorithm. It is a parser, not a browser.
