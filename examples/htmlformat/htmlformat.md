# htmlformat.brava — HTML Formatter

## What this example is

A pretty-printer for HTML. It takes messy, poorly-indented HTML, parses it with brava's built-in Html parser, normalises the tree, and emits clean, consistently formatted output. Think of it as a lightweight `prettier --parser html` — not a replacement for HTML Tidy's 70,000 lines of C, but a practical tool for the HTML developers actually write.

## Status

The example checks, links and runs against the standard `Html` package (§20.4, `standard_source/Html/html.brava`); CI diffs its output with the block under "Expected output". The `HtmlElement` accessors it uses — `tag_name`, `attributes`, `attribute`, `children`, `source_position` — are the class's public functions in that package. `parse` is written `Html.parse` because `Parse` exports a `parse` too (R-12-COLL-2).

## Layout

```
htmlformat/
  htmlformat.brava                       # program: use clauses and main
  manifest.brava
  FormatConfig/format_config.brava       # package FormatConfig
  FormatDiagnostics/format_diagnostics.brava  # package FormatDiagnostics
  HtmlFormatter/html_formatter.brava     # package HtmlFormatter
```

## Why this example exists

It demonstrates the full **parse → transform → emit** cycle for structured text. The previous examples that use parsers (json.brava, gps.brava) focus on parsing and data extraction. This example goes further: it consumes a tree, walks it recursively, transforms it, and produces formatted output. That cycle is central to compilers, transpilers, linters, and code formatters.

It was also written to cover language features that no other example demonstrates: union types, `flat_map`, `reduce`, `first_or`, multiple return values, and `internal` visibility.

## How it handles messy HTML

The formatter itself is simple — the heavy lifting is done by `Html.parse()` (§20.4), which already handles common problems in the input:

| Problem | What the parser does |
|---------|---------------------|
| Missing close tags (`<p>one<p>two`) | Auto-closes `<p>` per HTML5 rules |
| Misnested elements (`<b><i></b></i>`) | Implicitly closes inner element, reports warning |
| Void element with close tag (`<br></br>`) | Ignores the close tag, reports error |
| Duplicate attributes | Keeps first, reports warning |
| Unquoted attributes (`href=foo`) | Accepts, the formatter re-quotes on output |
| Missing DOCTYPE | Parses normally, formatter adds one |
| Unclosed elements at EOF | Closes all, reports each |

The formatter receives a clean tree regardless of how messy the input was. It then applies its own checks (inline elements containing block elements, images without alt, anchors without href) and emits normalised HTML.

Where it falls down: the pathological cases that §20.4 explicitly disclaims — the adoption agency algorithm, foster parenting, and the truly bizarre recovery rules that only browsers implement. For the kind of HTML a developer writes in practice, it produces clean, readable output.

## Structure

| Section | Name | Pure? | Purpose |
|---------|------|-------|---------|
| 1 | `FormatConfig` | Yes | Configuration group with range-typed and enumeration options |
| 2 | `FormatDiagnostics` | Yes | Diagnostic union type and formatter |
| 3 | `HtmlFormatter` | Yes | Parse, check, emit — the entire pipeline |
| 4 | `main` | Yes | Format sample HTML in default and compact modes |

The entire programme is pure. No gateway, no I/O beyond printing.

## brava features demonstrated

### Union types (§5)

Two union types:

```
type Node is
    (ElementNode(element: HtmlElement),
     TextNode(text: String),
     CommentNode(text: String))

type Diagnostic is (
    ParserError(error: ParseError),
    FormatWarning(line: LineNumber, message: String))
```

Every `case` on `Node` in the emitter must handle all three variants. Every `case` on `Diagnostic` must handle both. The compiler enforces exhaustiveness — adding a fourth node kind (e.g. for CDATA) would be a compile error in every `case` until handled.

### Query operations: flat_map, reduce, first_or (§17.2)

`flat_map` appears in `check_tree`: each child node may produce zero or more warnings (a nested function `child_warnings` recurses into elements), and the results from all descendants are flattened into a single list.

`reduce` appears in `count_diagnostics`: it folds the diagnostic list into an error/warning count with the pure accumulator `tally`, which copies the running `DiagCounts` group with one member bumped (`DiagCounts(from acc, errors = acc.errors + 1)`).

`first_or` appears in `check_element` (finding the first block-level child inside an inline element) and in `is_void`/`is_block` (membership testing against a list, with a nested predicate that captures the tag, §11.6). It returns `@T`, tested with `?`.

### Multiple return values (§11)

`format()` returns two values:

```
function format_html(source: String, config: Config)
    return String, List(Diagnostic)
```

The caller destructures: `html: String, diagnostics: List(Diagnostic) = format_html(MESSY_HTML, DEFAULT)`. The unused diagnostic list in compact mode is discarded with `_`. (The function is `format_html`, not `format`, because `format` is the `Formattable` contract's function name and is already exported by the imported packages.)

### internal visibility (§12)

All emit and check helpers are in the `internal` zone — visible within the package (and therefore testable) but hidden from external callers. The public API is `format_html`, `format_html_default` and the `count_diagnostics` summary.

### Parse combinators (§17.22)

`WHITESPACE_RUN` is a compile-time-constant pattern used (with `replace_all`) to collapse runs of whitespace in text nodes to a single space. Built from `one_or_more(whitespace())` — no regex.

### Configuration with enumerations and range types

Four enumerations (`VoidStyle`, `QuoteStyle`, `AttrOrder`, `CommentHandling`) control output style. Each is dispatched with exhaustive `case`. `IndentWidth` is `0..8` — an indent of 100 is a type error. Two preset configurations (`DEFAULT` and `COMPACT`) demonstrate sensible defaults. Attributes live in a `Map`, which always iterates in ascending key order, so `AttrOrder.Preserve` emits that order and `Alphabetical` sorts explicitly.

### Defaults for absent values (§8.4)

Brava has one mechanism for absent values, the `?` guard (`value_or` was removed). Attribute values go through a small user function, `text_or(get(attrs, key), "")`, which supplies a default when the attribute is missing.

## Relationship to other examples

| Example | Role |
|---------|------|
| json.brava | Shows how a structured text parser is *built* (tokeniser + recursive descent) |
| htmlformat.brava | Shows how a structured text parser is *consumed* (parse → transform → emit) |
| ccsds.brava (planned) | Shows how the Xml parser loads configuration data |

Together these three cover all of §20's structured text parsers (Html, Xml, Json) and both sides of the architecture (building parsers and using them).


## Expected output

Six parser diagnostics (the duplicate `class`, the misnested `<b>`/`<i>`, the `<li>` closed by `</ul>`, the `</br>`, the `<p>` closed by `</div>`) and three format warnings; the summary line counts parser diagnostics as errors and format warnings as warnings.

```
=== Formatted HTML ===
<!DOCTYPE html>
<html>
  <head>
    <title>My Page</title>
    <link href="/css/main.css" rel="stylesheet">
    <script src="/js/app.js"></script>
  </head>
  <body>
    <div class="header">
      <h1>Welcome</h1>
      <p>
        This is a
        <b>
          bold
          <i>and italic</i>
        </b>
        paragraph.
      </p>
      <p>
        Second paragraph with
        <img src="logo.png">
        and no alt.
        <ul>
          <li>First item</li>
          <li>Second item</li>
          <li>Third item</li>
        </ul>
        <!-- old navigation -->
        <a>link with no href</a>
        <br>
      </p>
    </div>
  </body>
</html>

=== Diagnostics: 6 errors, 3 warnings ===
  parse: 5:21: Warning: duplicate attribute 'class' in <div>
  parse: 6:35: Warning: </b> implicitly closes <i> opened at line 6, column 22
  parse: 6:49: Error: </i> has no matching open tag
  parse: 9:15: Warning: </ul> implicitly closes <li> opened at line 9, column 1
  parse: 12:5: Error: </br> is a void element and must not have a close tag
  parse: 13:1: Warning: </div> implicitly closes <p> opened at line 7, column 1
  format: line 4: inline <body> contains block element
  format: line 7: img missing alt attribute
  format: line 11: anchor missing href attribute

=== Compact ===
<!DOCTYPE html>
<html>
<head>
<title>My Page</title>
<link href="/css/main.css" rel="stylesheet" />
<script src="/js/app.js"></script>
</head>
<body>
<div class="header">
<h1>Welcome</h1>
<p>
This is a
<b>
bold
<i>and italic</i>
</b>
paragraph.
</p>
<p>
Second paragraph with
<img src="logo.png" />
and no alt.
<ul>
<li>First item</li>
<li>Second item</li>
<li>Third item</li>
</ul>
<a>link with no href</a>
<br />
</p>
</div>
</body>
</html>
```
