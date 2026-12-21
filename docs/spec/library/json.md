## 17.25 Json

JSON parser (RFC 8259). Tokeniser + recursive descent. See §20.

```brava
package Json is
public
    use Parse  # TextPosition, Severity, ParseError (not re-exported, R-12-HIER-5)

    type JsonValue is
        (JsonObject(members: Map(String, JsonValue)),
         JsonArray(elements: List(JsonValue)),
         JsonString(value: String),
         JsonNumber(value: String),
         JsonBool(value: Boolean),
         JsonNull)
    group ParseResult is value: JsonValue, errors: List(ParseError)

    # Parsing
    function parse(source: String) return ParseResult
        require none
        ensure  none

    # A JsonNumber for text that is the whole of an RFC 8259 number
    # (R-20-JSON-8); an error otherwise
    function number(text: String) return Result(JsonValue, ParseError)
        require none
        ensure  none

    # Access helpers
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

    # Serialisation
    function to_json(v: JsonValue) return String
        require none
        ensure  none
    function to_json_pretty(v: JsonValue) return String
        require none
        ensure  none
    # The JSON mapping of a bounded type (§17.25.1)
    type JsonMisfit is (Malformed, MissingMember, UnknownMember, OutsideType)
    group JsonTypeError is Equatable, Formattable
        misfit: JsonMisfit
        path:   String       # member path, e.g. items[2].price; "" for the whole value
        detail: String
    end JsonTypeError
    function decode_as(of: type T, source: String) return Result(T, JsonTypeError)
        require none
        ensure  none
    function encode_as(value: T) return String
        require none
        ensure  none
end Json
```

<!-- R-17-JSON-1, normal -->
- Tokeniser recognises strings (with JSON backslash escapes including
  `\uXXXX`), numbers (integer, fractional, exponential), keywords
  (true, false, null), and structural characters.
<!-- R-17-JSON-2, normal -->
- Parser is LL(1) recursive descent: `parse_value`, `parse_object`,
  `parse_array`.
<!-- R-17-JSON-3, robust -->
- Errors detected: unterminated strings, unexpected characters,
  non-string object keys, missing colons, trailing commas, duplicate
  keys, unterminated objects/arrays, trailing content, empty input.
<!-- R-17-JSON-4, structural -->
- Numbers are stored as their string representation — the caller
  converts to the desired numeric type, avoiding precision loss.
<!-- R-17-JSON-5, normal -->
- `to_json` and `to_json_pretty` serialise a value tree back to JSON.
<!-- R-17-JSON-6, normal -->
- Hostile input (R-00-INPUT-3, R-00-INPUT-4). `parse` runs in time and
  space linear in `count(source)`. Its limits are named constants of the
  package: `MAX_JSON_DEPTH = 256` (nesting of arrays and objects),
  `MAX_JSON_NUMBER_LENGTH = 4096` (characters of one number), and
  `Parse.MAX_RECORDED_ERRORS = 100` (recorded errors). Nesting deeper than
  the limit records the error `nesting deeper than 256` and stops the
  parse, leaving the partial value; a longer number is a recorded error
  (from `parse`) or an `Err` (from `number`); the 101st error is replaced
  by the one error `too many errors: further errors are not recorded` and
  the parse stops. A duplicate object key keeps the later value (R-17-JSON-3).
  No error text repeats input text beyond one token.

### 17.25.1 The JSON mapping of a bounded type

A bounded type has one JSON form, derived from its declaration. `decode_as`
reads a value of a type from JSON text and `encode_as` writes one; HTTP
services use them through `HttpServer.decode` and `HttpServer.reply`
(§17.50). The mapping is strict: a text has one reading or none, and the
reason for none is named.

<!-- R-17-JSON-7, normal -->
**The mapping.** `T` in `decode_as(T, source)` and `encode_as(value)` maps
to JSON by its declared type, kind by kind:

| Brava type | JSON |
|---|---|
| group | object with one member per field, keyed by the field's name |
| enumeration | string: the literal's name (a glyph literal: its glyph) |
| integer range type | number written as an integer |
| `delta` type | number, written at the type's scale (`1.50` for `delta 0.01`) |
| `digits` type | number, the shortest text that reads back as the same value |
| `Boolean` | `true` or `false` |
| a `CodePoint` subtype | string of one character |
| `@T` | the form of `T`, or `null`; a group member that is `NONE` is absent |
| bounded list | array of at most `Capacity` elements |
| bounded string | string of at most `Capacity` characters |
| union | object of one member, `{"<variant>": <payload>}`: a variant's fields form an object (`{}` for a fieldless variant); a member type `A` of `A \| B` is its own form |

A type with an explicit `Layout` maps by its declared type all the same;
the layout governs bytes, not JSON.

A type on a unit or a scale (§2.14) maps as the same type without the
clause: the number alone, no symbol. A type on a modular scale holds the
residues of its scale (R-02-MOD-2), so a number that is not a residue is
`OutsideType` and is not reduced (R-02-MOD-7): `360` for `0..359`, `-180`
for a centred `-179..180`, `24.0` for a `delta 0.001` hour of the day. A
cyclic enumeration (R-02-CYCLIC-1) maps as an enumeration.

<!-- R-17-JSON-8, normal -->
**Reading is strict.** `decode_as` is `Err(JsonTypeError)` when `source`
is not a value of `T`, with the misfit, the member path where it was found
(`items[2].price`: members by name, elements by 1-based index, a union's
variant as a member; empty for the whole value) and a short detail:

- `Malformed`: `source` is not one JSON text (R-17-JSON-3), and an object
  with a duplicate key is malformed too.
- `MissingMember`: a group member is absent. Only a member of type `@T`
  may be absent; a field with a default value is still required. A union
  object with no member is missing its variant.
- `UnknownMember`: an object has a member that the group does not declare,
  or a union object names no variant of the union. Members are checked
  for unknown names before any field is read.
- `OutsideType`: the JSON value has the wrong kind (a string for a number,
  `null` for a member that is not `@T`, and so on); a number outside the
  type's range; an integer range value written with a fraction or an
  exponent (`5.0`, `5e0`); a `delta` value whose exact decimal value is not
  a multiple of the type's delta; a name that is no literal of the
  enumeration; a character outside a `CodePoint` subtype; an array or a
  string longer than its bound; a union object with more than one member.

<!-- R-17-JSON-9, normal -->
**Numbers are read exactly.** A number is read as the exact decimal value
its text spells. An integer range or `delta` value is that exact value
checked against the type; `0.10` and `1e-1` are the same `delta 0.01`
value, and `0.105` is no `delta 0.01` value. A `digits` value is that
exact value rounded once to the nearest value of the type's
representation, ties to even (binary32 for `digits` 1..6, binary64
above), then checked against the type's range; a value that rounds past
the representation's largest finite value is outside the type.

<!-- R-17-JSON-10, normal -->
**Hostile input.** `decode_as` is total: every text is `Ok` or `Err`, and
none panics. It parses with `parse` and its limits (R-17-JSON-6), then
walks the type, so its time and space are linear in `count(source)` and
its depth is the type's. The detail of an error repeats no input text
beyond one token, cut to `MAX_ERROR_EXCERPT` characters.

<!-- R-17-JSON-11, normal -->
**Writing.** `encode_as` writes compact JSON (no whitespace), group
members in declaration order. An integer is written plainly, a `delta`
value exactly at its scale (a scale of 0 writes `.0`, as an f-string
does), a `digits` value in the shortest form that reads back as the same
value, all as the f-string forms of R-17-FORMAT-3. A `NONE` group member
is left out; `NONE` elsewhere is `null`. A string is escaped as `to_json`
escapes it. `decode_as(T, encode_as(v))` is `Ok(v)` for every value `v`
of `T`.

<!-- R-17-JSON-12, structural, E_JSON_MAPPING -->
**Only bounded types map.** `T` has a JSON mapping when it is one of the
kinds of R-17-JSON-7 (a `Byte` is an integer range) and every type it
holds has one. A `Map`, a `Set`, an unbounded `List` or `String`, a class
(a `PriorityQueue` among them), an optional of an optional, a function
value, a channel, a `Hardware` type or float, an integer range wider than
the signed 128-bit word, and a recursive type have none. A call of `decode_as`, `encode_as`, `HttpServer.decode` or
`HttpServer.reply` whose `T` has none is rejected at compile time with
`E_JSON_MAPPING`, naming the type and what it holds.
