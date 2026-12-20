## 17.23 Html

HTML parser for well-formed HTML5. Built on Parse (tokeniser) and
plain brava (tree builder). See §20 for the full specification and
architecture.

```brava
package Html is
public
    # Error reporting: TextPosition, Severity, ParseError and format_error
    # come from Parse (§17.22.5); a program that names them says
    # `use Parse` itself (no re-exports, R-12-HIER-5).
    use Parse

    # Document model
    group Document is root: HtmlElement end Document
    type Node is (ElementNode(...), TextNode(...), CommentNode(...))
    class HtmlElement is ... end HtmlElement
    group ParseResult is document: Document, errors: List(ParseError)

    # Parsing
    function parse(source: String) return ParseResult
        require none
        ensure  none

    # Querying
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
end Html
```

<!-- R-17-HTML-1, normal -->
- The tokeniser recognises open/close/self-closing tags, attributes
  (double-quoted, single-quoted, unquoted, boolean), comments, DOCTYPE,
  text runs, and character entities (`&amp;`, `&#65;`, `&#x41;`).
<!-- R-17-HTML-2, normal -->
- The tree builder uses a stack of open elements. It handles void
  elements (br, img, ...), auto-closing siblings (p, li, td, ...),
  and reports mismatched or unclosed tags with line:column positions.
<!-- R-17-HTML-3, normal -->
- Every error includes a human-readable message and source position.
  The parser continues after each error to collect as many diagnostics
  as possible. The caller receives both the (partial) tree and the
  error list.
<!-- R-17-HTML-4, normal -->
- Hostile input (R-00-INPUT-3, R-00-INPUT-4). `parse` runs in time linear
  in `count(source)`. The package constants `MAX_HTML_DEPTH = 256` (element
  nesting), `MAX_HTML_ATTRIBUTES = 256` (attributes on one element) and
  `MAX_HTML_NAME_LENGTH = 1024` are checked while the tree is built: an
  element opened at a nesting deeper than the limit is kept as a leaf
  with the error `nesting deeper than 256: the element is kept as a leaf`,
  and an element over the other limits records an error. The error list
  holds at most `Parse.MAX_RECORDED_ERRORS = 100` errors, followed by one
  `too many errors: further errors are not recorded`.
