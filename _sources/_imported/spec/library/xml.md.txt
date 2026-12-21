## 17.24 Xml

<!-- R-17-XML-1, normal -->
Well-formed XML 1.0 parser. Stricter than Html: case-sensitive tags,
mandatory quoted attributes, no void elements, no auto-close. See §20.

```brava
package Xml is
public
    use Parse  # TextPosition, Severity, ParseError (not re-exported, R-12-HIER-5)

    group XmlDocument is prolog: @Prolog, root: XmlElement
    group Prolog is version: String, encoding: @String, standalone: @String
    type Node is (ElementNode(...), TextNode(...), CdataNode(...),
                  CommentNode(...), PiNode(...))
    class XmlElement is ... end XmlElement
    group ParseResult is document: XmlDocument, errors: List(ParseError)

    function parse(source: String) return ParseResult
        require none
        ensure  none

    function find_first(e: XmlElement, tag: String) return @XmlElement
        require none
        ensure  none
    function find_all_elements(e: XmlElement, tag: String) return List(XmlElement)
        require none
        ensure  none
    function find_by_attribute(e: XmlElement, attr: String) return List(XmlElement)
        require none
        ensure  none
    function text_of(e: @XmlElement) return String
        require none
        ensure  none
end Xml
```

<!-- R-17-XML-2, normal -->
- Tokeniser handles CDATA sections, processing instructions (`<?...?>`),
  comments (rejecting `--` inside them per XML spec), and the five
  predefined entities.
<!-- R-17-XML-3, robust -->
- Tree builder enforces XML strictness: duplicate attributes are errors,
  unquoted values are errors, misnested elements are errors (not
  warnings), unclosed elements are errors, and exactly one root element
  is required.
<!-- R-17-XML-4, normal -->
- `<?xml?>` prolog is parsed for version, encoding, and standalone
  attributes.
<!-- R-17-XML-5, normal -->
- Namespaces are extracted from `xmlns` attributes.
<!-- R-17-XML-6, normal -->
- Hostile input (R-00-INPUT-3, R-00-INPUT-4). `parse` runs in time linear
  in `count(source)`; no document type declaration is read, so no entity
  is ever expanded beyond the five predefined and the numeric references.
  The package constants `MAX_XML_DEPTH = 256` (element nesting),
  `MAX_XML_ATTRIBUTES = 256` and `MAX_XML_NAME_LENGTH = 1024` bound a
  document: an element opened deeper than the nesting limit records the
  error `nesting deeper than 256` and stops building the tree (the
  elements built so far are kept); the other limits record an error. The
  error list holds at most `Parse.MAX_RECORDED_ERRORS = 100` errors,
  followed by one `too many errors: further errors are not recorded`.
