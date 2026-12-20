# json.brava — JSON Parser (RFC 8259)

## What this example is

A complete JSON parser with two layers: a tokeniser built on brava's `Parse` pattern combinators, and a recursive descent parser that builds a `JsonValue` tree. The package also includes access helpers, serialisation (compact and pretty-printed), and error recovery with line:column reporting.


## Why this example exists

JSON parsing exercises several brava features in combination: union types for the value model, pattern matching with `case`, mutable locals for building sequences, string manipulation, and the `Parse` combinator library for tokenising. The parser is pure — no I/O, no gateway calls — and demonstrates how a real-world parser is structured in brava.

The standard library has its own `Json` package (§20.6, `standard_source/Json/json.brava`), which grew out of this one. This example builds the same thing by hand, so its package is called `MiniJson` and does not clash with the library name.


## Layout

```
json/
  json.brava                # program: use clauses and main
  manifest.brava
  MiniJson/mini_json.brava  # package MiniJson (a package is a directory, §12.6)
```


## Structure

The entire implementation is a single `MiniJson` package:

| Section | Purpose |
|---------|---------|
| 1. Counting and indexing types | `CharPos`, `ItemCount`, `ElementIndex`, `Depth` named ranges |
| 2. Value model | `JsonValue` union type (object, array, string, number, bool, null), `ParseResult` |
| 3. Access helpers | `get_member`, `get_string`, `get_number`, `get_bool`, `get_element`, `json_count`, `is_null` |
| 4. Tokens | `TokenKind`, `Token` |
| 5. Public entry point | `parse(source: String) return ParseResult` |
| 6. Serialisation | `to_json` (compact) and `to_json_pretty` (indented) |
| 7. Tokeniser (private) | Parse patterns for JSON tokens; position tracking; `\` unescaping |
| 8. Parser (private) | `ParserState` class; recursive descent `parse_value`, `parse_object`, `parse_array` |
| 9. Serialisation helpers (private) | escaping, compact and pretty printers |

Errors use the shared types of the `Parse` package (§20.2): `Position` (line, column, byte offset), `Severity` (`Error`, `Warning`), `ParseError` and `format_error`.


## brava features demonstrated

### Union types (§5)

```
type JsonValue is (
    JsonObject(members: Map(String, JsonValue)),
    JsonArray(elements: List(JsonValue)),
    JsonString(value: String),
    JsonNumber(value: String),
    JsonBool(value: Boolean),
    JsonNull)
```

A JSON value is one of six variants. The `case` statement on `JsonValue` forces exhaustive handling — every variant must be addressed.

### Exhaustive case matching (§10)

Every function that processes a `JsonValue` uses `case v is when JsonObject ... when JsonArray ... end case` with one branch per variant (`when others` is not allowed on a union). Adding a new variant would require updating every `case`.

### Parse combinator library (§17.22)

The tokeniser uses `Parse` patterns for JSON lexical grammar:

```
JSON_STRING: Parser(Match) = char(QUOTE) &
    capture(
        zero_or_more(
            either(
                none_of(QUOTE & "\"),
                char("\") & any_char())),
        "body") &
    char(QUOTE)
```

Brava strings have no escapes, so `"\"` is simply the one backslash character, and a quote inside a literal is written twice (`QUOTE: String = """"`). Pattern combinators (`char`, `zero_or_more`, `either`, `one_of`, `digit`, `char_range`, `whitespace`) compose into the full JSON tokeniser without handwritten character-by-character loops.

### Error recovery with position tracking

The parser tracks line:column positions and attempts to recover after errors (skipping to the next `}` or `]`). Diagnostics are accumulated in a `List(ParseError)` — multiple errors can be reported from a single parse. A duplicate object key is a `Warning`; everything else is an `Error`.

### Parser state as an immutable class (§7.4)

The `ParserState` class carries the token list, cursor position, and accumulated diagnostics. Its fields are private and immutable after construction; every update builds a new instance with a template constructor (`ParserState(from ps, at)`, `ParserState(from ps, errors)`). The parse functions take the current state and return the next one beside their result — `return ParserState, JsonValue` — and the caller rebinds its local (`after_value: ParserState, value: JsonValue = parse_value(ps)`). A `mutable` loan of the class is not used: updating it copies its collection fields, which would retain the borrowed value (`E_MUTABLE_ESCAPE`, R-00-MUTABLE-21), and R-00-MUTABLE-17 makes the two forms equivalent in meaning.

### Mutable locals for building sequences (§0.3.1)

`tokens`, `errors`, `members` and `elements` are `mutable` locals: every `append`/`put` rebinding happens in place. Each is moved out once, into a plain local, before it is returned.

### Recursive descent

JSON grammar is trivially LL(1). The parser is three mutually recursive functions: `parse_value`, `parse_object`, `parse_array`. Each peeks at the current token to decide which production to use.

### String escaping and unescaping

JSON uses backslash escapes (`\"`, `\\`, `\n`, `\uXXXX`). The tokeniser captures raw strings; `unescape_string` converts them (a `case` over the `CodePoint` after the backslash, with `when others` — legal on a `code` enumeration). `escape_string` reverses the process for serialisation. `\uXXXX` builds the character with `CodePoint'code(n)`, which yields `@CodePoint` (NONE for a lone surrogate half, replaced by U+FFFD).

### Map for object members

Object members are stored in `Map(String, JsonValue)`, which iterates in ascending key order, so serialised objects come out sorted by key. Duplicate keys produce a warning and `put` replaces the previous value.


## Usage

```
use MiniJson
use Collections
use Memory

result: ParseResult = MiniJson.parse("{""name"": ""Alice"", ""age"": 30}")
if is_empty(result.errors)
    val: JsonValue = result.value
    name: @String = get_string(val, "name")    # "Alice"
end if
```

`parse` is qualified because `Parse` also exports a `parse` function.


## Expected output

The duplicate key is a warning; every other problem in the last document is an error, with its line and column (the misspelt keyword `tru` is reported one character at a time).

```
name=Alice
age=30
first score=95
members=5
address is null
{"active":true,"address":null,"age":30,"name":"Alice","scores":[95,87,92]}
{
  "active": true,
  "address": null,
  "age": 30,
  "name": "Alice",
  "scores": [
    95,
    87,
    92
  ]
}
{"text":"café\t\"ok\""}
1:36: Error: unexpected character: 't' (JSON values must be strings, numbers, objects, arrays, true, false, or null)
1:37: Error: unexpected character: 'r' (JSON values must be strings, numbers, objects, arrays, true, false, or null)
1:38: Error: unexpected character: 'u' (JSON values must be strings, numbers, objects, arrays, true, false, or null)
1:13: Warning: duplicate object key 'a': previous value will be overwritten
1:21: Error: trailing comma in array: JSON does not permit a comma before ]
1:28: Error: expected ':' after object key 'b', found NumberTok '3'
1:39: Error: expected a value but found RBrace '}'
1:40: Error: expected ',' or '}' after object member, found EofTok ''
1:40: Error: unterminated object: expected } before end of input
```
