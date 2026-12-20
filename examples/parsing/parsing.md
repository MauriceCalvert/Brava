# parsing.brava — Text parsing with Parse

## Contents

1. [What this example is](#what-this-example-is)
2. [Layout](#layout)
3. [Recipes](#recipes)
   1. [Date parsing](#1-date-parsing)
   2. [Email address](#2-email-address)
   3. [URL extraction](#3-url-extraction)
   4. [IPv4 address](#4-ipv4-address)
   5. [Phone number (international)](#5-phone-number-international)
   6. [CSV field splitting (simplified)](#6-csv-field-splitting-simplified)
   7. [Log line parsing](#7-log-line-parsing)
   8. [HTML tag stripping](#8-html-tag-stripping)
   9. [Whitespace normalisation](#9-whitespace-normalisation)
   10. [Word extraction](#10-word-extraction)
   11. [Replacing with captures](#11-replacing-with-captures)
   12. [Password policy](#12-password-policy)
   13. [Hex colour codes](#13-hex-colour-codes)
   14. [Key-value pairs](#14-key-value-pairs)
   15. [Version number](#15-version-number)
   16. [Splitting on several delimiters](#16-splitting-on-several-delimiters)
   17. [Bracketed content, not nested](#17-bracketed-content-not-nested)
   18. [Identifier validation](#18-identifier-validation)
   19. [Numbers in text](#19-numbers-in-text)
   20. [File name from a path](#20-file-name-from-a-path)
   21. [Repeated words](#21-repeated-words)
   22. [Multi-line records](#22-multi-line-records)
   23. [A small lexer](#23-a-small-lexer)
   24. [Redacting](#24-redacting)
   25. [Conditional replacement](#25-conditional-replacement)
4. [Real-world formats](#real-world-formats)
   26. [CSV, RFC 4180](#26-csv-rfc-4180)
   27. [INI files](#27-ini-files)
   28. [HTTP request head, RFC 9112](#28-http-request-head-rfc-9112)
   29. [URI components, RFC 3986](#29-uri-components-rfc-3986)
   30. [Timestamps, RFC 3339](#30-timestamps-rfc-3339)
   31. [Apache combined log](#31-apache-combined-log)
   32. [Semantic Versioning precedence](#32-semantic-versioning-precedence)
   33. [Brava numeric literals](#33-brava-numeric-literals)
5. [Grammars](#grammars)
   34. [Arithmetic, with left recursion](#34-arithmetic-with-left-recursion)
   35. [JSON, RFC 8259](#35-json-rfc-8259)
   36. [HTML elements](#36-html-elements)
   37. [XML 1.0](#37-xml-10)
   38. [TOML 1.0](#38-toml-10)
   39. [Sampling a grammar](#39-sampling-a-grammar)
6. [Expected output](#expected-output)

## What this example is

Worked examples of the Parse package (`docs/spec/library/parse.md`,
§17.22). The program runs every example on sample input and prints what
it finds; the example checker in CI builds it, runs it and
compares its output with the last section of this file.

- **Recipes 1–25** are everyday text tasks, each with the regular
  expression it replaces. The regex is shown in a comment for
  comparison only; it is never part of Brava code.
- **Formats 26–33** parse real formats from their published grammars:
  CSV, INI, an HTTP request head, URIs, RFC 3339 timestamps, the Apache
  access log, Semantic Versioning and Brava's own numeric literals.
- **Grammars 34–39** parse nested languages with named rules: an
  arithmetic evaluator, a JSON reader, HTML and XML element trees, the
  keys of a TOML file, and `sample` drawing test input from a
  grammar's own language.

Features shown: parsers as typed constant values; atoms, quantifiers,
sequence, alternation, anchors and named captures; `find`, `find_all`,
`contains`, `matches`, `replace_all` with a literal or a named function,
`split`, and `match_in` to walk a text from a position; grammars with
`rule`, left recursion and `combine`, the error `parse` reports, and
`sample`. What regular
expressions do with lookahead, backreferences and mode flags is done
with ordinary code after the match.

## Layout

```
parsing/
  parsing.brava          # program: runs every example, prints results
  manifest.brava
  Glyphs/glyphs.brava    # the character classes (glyph subsets)
  Recipes/recipes.brava  # recipes 1-25
  Formats/formats.brava  # formats 26-33
  Grammars/grammars.brava # grammars 34-39
  parsing.md             # this file
```

Parse classifies no characters (R-17-PARSE-7). The examples use these
glyph subsets, declared in package `Glyphs`:

```brava
type Digit     is "0".."9"
type Uppercase is "A".."Z"
type Lowercase is "a".."z"
type Letter    is "A".."z" except "[".."`"                       # ASCII letters
type WordGlyph is "0".."z" except (":".."@", "[".."^", "`")      # letters, digits, "_"
```

Every function reads a capture through `groups` and `get`, which give
`NONE` for a capture that did not take part in the match
(R-17-MATCH-4):

```brava
# A capture's text, or "" when the parser has no capture of that
# name or the capture did not take part in the match (R-17-MATCH-4).
function group_or_empty(found: Match, name: String) return String
    require none
    ensure  none
is
    # groups holds the captures that took part; get gives NONE for
    # any other name, so this needs no proof that `name` exists.
    captured: @String = get(groups(found), name)
    if captured?
        return captured
    end if
    return ""
end group_or_empty
```

## Recipes

### 1. Date parsing

```brava
# 1. Date parsing.  Regex: (\d{4})-(\d{2})-(\d{2})

DATE: Parser(Match) = member_of(Digit).repeat(4).capture("year") &
      char("-") &
      member_of(Digit).repeat(2).capture("month") &
      char("-") &
      member_of(Digit).repeat(2).capture("day")

function date_year(s: String) return String
    require none
    ensure  none
is
    found: @Match = find(s, DATE)
    if found?
        return group_or_empty(found, "year")
    end if
    return "(none)"
end date_year
```

### 2. Email address

```brava
# 2. Email address.
#    Regex: ^[a-zA-Z0-9._%+-]+@[a-zA-Z0-9.-]+\.[a-zA-Z]{2,63}$

LOCAL_CHAR: Parser(Match) = either(member_of(WordGlyph), one_of("._%+-"))
DOMAIN_CHAR: Parser(Match) = either(member_of(WordGlyph), one_of("-"))
DOMAIN_LABEL: Parser(Match) = one_or_more(DOMAIN_CHAR)

EMAIL: Parser(Match) = one_or_more(LOCAL_CHAR).capture("local") &
      char("@") &
      (DOMAIN_LABEL & zero_or_more(char(".") & DOMAIN_LABEL)).capture("domain") &
      char(".") &
      member_of(Letter).between(2, 63).capture("tld")

function is_valid_email(s: String) return Boolean
    require none
    ensure  none
is
    return matches(s, EMAIL)
end is_valid_email
```

### 3. URL extraction

```brava
# 3. URL extraction.  Regex: https?://[^\s]+

SCHEME: Parser(Match) = text("http") & optional(char("s")) & text("://")
URL_CHAR: Parser(Match) = none_of(" " & Tab & LineFeed & CarriageReturn)
URL: Parser(Match) = SCHEME & one_or_more(URL_CHAR)

function extract_urls(s: String) return List(String)
    require none
    ensure  none
is
    return texts(find_all(s, URL))
end extract_urls
```

### 4. IPv4 address

```brava
# 4. IPv4 address.  Regex: (\d{1,3})\.(\d{1,3})\.(\d{1,3})\.(\d{1,3})
#    The parser checks the shape; the range 0..255 is ordinary code.

OCTET: Parser(Match) = member_of(Digit).between(1, 3)

IPV4: Parser(Match) = OCTET.capture("a") & char(".") &
      OCTET.capture("b") & char(".") &
      OCTET.capture("c") & char(".") &
      OCTET.capture("d")

# TRUE when a run of one to three decimal digits exceeds 255. Digit
# strings of equal length compare like their values, so no
# conversion to a number is needed.
function above_255(digits: String) return Boolean
    require none
    ensure  none
is
    return count(digits) == 3 and digits > "255"
end above_255

function is_valid_ipv4(s: String) return Boolean
    require none
    ensure  none
is
    if not matches(s, IPV4)
        return FALSE
    end if
    for found in find_all(s, OCTET)
        if above_255(matched(found))
            return FALSE
        end if
    end for
    return TRUE
end is_valid_ipv4
```

### 5. Phone number (international)

```brava
# 5. Phone number (international).
#    Regex: \+?\d{1,3}[-.\s]?\d{1,4}[-.\s]?\d{1,4}[-.\s]?\d{1,9}

COUNTRY: Parser(Match) = optional(char("+")) & member_of(Digit).between(1, 3)
PHONE_SEP: Parser(Match) = optional(one_of("-. "))
BLOCK: Parser(Match) = member_of(Digit).between(1, 4)

PHONE: Parser(Match) = COUNTRY.capture("country") &
      PHONE_SEP & BLOCK.capture("area") &
      PHONE_SEP & BLOCK.capture("exchange") &
      PHONE_SEP & member_of(Digit).between(1, 9).capture("number")

function phone_area(s: String) return String
    require none
    ensure  none
is
    found: @Match = find(s, PHONE)
    if found?
        return group_or_empty(found, "area")
    end if
    return "(none)"
end phone_area
```

### 6. CSV field splitting (simplified)

```brava
# 6. CSV field splitting (simplified; see Formats.csv_record for
#    RFC 4180).  Regex: "[^"]*"|[^,]*

QUOTED: Parser(Match) = char("""") & zero_or_more(none_of("""")) & char("""")
PLAIN: Parser(Match) = one_or_more(none_of(","""))
CSV_FIELD: Parser(Match) = either(QUOTED, PLAIN)

function csv_split(line: String) return List(String)
    require none
    ensure  none
is
    return split(line, char(","))
end csv_split

function csv_fields(line: String) return List(String)
    require none
    ensure  none
is
    return texts(find_all(line, CSV_FIELD))
end csv_fields
```

### 7. Log line parsing

```brava
# 7. Log line parsing.
#    Regex: (\d{4}-\d{2}-\d{2} \d{2}:\d{2}:\d{2}) \[(\w+)\] (.+)

TWO_DIGITS: Parser(Match) = member_of(Digit).repeat(2)

TIMESTAMP: Parser(Match) = member_of(Digit).repeat(4) & char("-") &
      TWO_DIGITS & char("-") & TWO_DIGITS & char(" ") &
      TWO_DIGITS & char(":") & TWO_DIGITS & char(":") & TWO_DIGITS

LOG_ENTRY: Parser(Match) = TIMESTAMP.capture("time") &
      text(" [") &
      one_or_more(member_of(WordGlyph)).capture("level") &
      text("] ") &
      one_or_more(any_char()).capture("message")

function log_level(line: String) return String
    require none
    ensure  none
is
    found: @Match = find(line, LOG_ENTRY)
    if found?
        return group_or_empty(found, "level")
    end if
    return "(none)"
end log_level
```

### 8. HTML tag stripping

```brava
# 8. HTML tag stripping.  Regex: <[^>]+>

TAG: Parser(Match) = char("<") & one_or_more(none_of(">")) & char(">")

function strip_tags(html: String) return String
    require none
    ensure  none
is
    return replace_all(html, TAG, "")
end strip_tags
```

### 9. Whitespace normalisation

```brava
# 9. Whitespace normalisation.  Regex: \s+ replaced by one space

function normalise_spaces(s: String) return String
    require none
    ensure  none
is
    return replace_all(s, SPACES, " ")
end normalise_spaces
```

### 10. Word extraction

```brava
# 10. Word extraction.  Regex: \b\w+\b

WORD_TOKEN: Parser(Match) = boundary_of(WordGlyph) &
      one_or_more(member_of(WordGlyph)) &
      boundary_of(WordGlyph)

function words(s: String) return List(String)
    require none
    ensure  none
is
    return texts(find_all(s, WORD_TOKEN))
end words
```

### 11. Replacing with captures

```brava
# 11. Replacing with captures.  Regex: (\w+), (\w+) -> $2 $1
#     The replacement is a named function passed by value
#     (R-11-NOLAMBDA-1).

COMMA_NAME: Parser(Match) = one_or_more(member_of(Letter)).capture("last") &
      text(", ") &
      one_or_more(member_of(Letter)).capture("first")

function first_last(found: Match) return String
    require none
    ensure  none
is
    return group_or_empty(found, "first") & " " & group_or_empty(found, "last")
end first_last

function reorder_names(s: String) return String
    require none
    ensure  none
is
    return replace_all(s, COMMA_NAME, first_last)
end reorder_names
```

### 12. Password policy

```brava
# 12. Password policy.
#     Regex: ^(?=.*[a-z])(?=.*[A-Z])(?=.*\d)(?=.*[!@#$%]).{8,}$
#     Each lookahead is its own contains check, with its own message.

MIN_PASSWORD_LENGTH = 8

function password_problems(pw: String) return List(String)
    require none
    ensure  none
is
    problems: List(String) = List()
    if count(pw) < MIN_PASSWORD_LENGTH
        problems = append(problems, "too short")
    end if
    if not contains(pw, member_of(Lowercase))
        problems = append(problems, "needs a lowercase letter")
    end if
    if not contains(pw, member_of(Uppercase))
        problems = append(problems, "needs an uppercase letter")
    end if
    if not contains(pw, member_of(Digit))
        problems = append(problems, "needs a digit")
    end if
    if not contains(pw, one_of("!@#$%"))
        problems = append(problems, "needs one of !@#$%")
    end if
    return problems
end password_problems
```

### 13. Hex colour codes

```brava
# 13. Hex colour codes.  Regex: #([0-9a-fA-F]{6}|[0-9a-fA-F]{3})

HEX: Parser(Match) = one_of("0123456789abcdefABCDEF")
COLOUR: Parser(Match) = char("#") &
      either(HEX.repeat(6), HEX.repeat(3)).capture("hex") &
      boundary_of(WordGlyph)

function extract_colours(css: String) return List(String)
    require none
    ensure  none
is
    return texts(find_all(css, COLOUR))
end extract_colours
```

### 14. Key-value pairs

```brava
# 14. Key-value pairs.  Regex: (\w+)\s*=\s*"([^"]*)"

KEY_VALUE: Parser(Match) = one_or_more(member_of(WordGlyph)).capture("key") &
      zero_or_more(whitespace()) &
      char("=") &
      zero_or_more(whitespace()) &
      char("""") &
      zero_or_more(none_of("""")).capture("value") &
      char("""")

function key_values(s: String) return List(String)
    require none
    ensure  none
is
    pairs: List(String) = List()
    for found in find_all(s, KEY_VALUE)
        pairs = append(pairs, group_or_empty(found, "key") & "=" &
            group_or_empty(found, "value"))
    end for
    return pairs
end key_values
```

### 15. Version number

```brava
# 15. Version number.  Regex: v?(\d+)\.(\d+)\.(\d+)(?:-(.+))?
#     Formats.semver_compare implements full Semantic Versioning.

VERSION: Parser(Match) = optional(char("v")) &
      DIGITS.capture("major") & char(".") &
      DIGITS.capture("minor") & char(".") &
      DIGITS.capture("patch") &
      optional(char("-") &
          one_or_more(either(member_of(WordGlyph), char("."))).capture("pre"))

function version_parts(s: String) return String
    require none
    ensure  none
is
    found: @Match = find(s, VERSION)
    if found?
        return group_or_empty(found, "major") & "/" &
            group_or_empty(found, "minor") & "/" &
            group_or_empty(found, "patch") & "/" &
            group_or_empty(found, "pre")
    end if
    return "(none)"
end version_parts
```

### 16. Splitting on several delimiters

```brava
# 16. Splitting on several delimiters.  Regex: [,;\t]+

DELIMITERS: Parser(Match) = one_or_more(one_of(",;" & Tab))

function split_fields(line: String) return List(String)
    require none
    ensure  none
is
    return split(line, DELIMITERS)
end split_fields
```

### 17. Bracketed content, not nested

```brava
# 17. Bracketed content, not nested.  Regex: \{[^}]*\}
#     Nested brackets need a grammar (§17.22.3).

BRACED: Parser(Match) = char("{") &
      zero_or_more(none_of("}")).capture("content") &
      char("}")

function braced_contents(s: String) return List(String)
    require none
    ensure  none
is
    contents: List(String) = List()
    for found in find_all(s, BRACED)
        contents = append(contents, group_or_empty(found, "content"))
    end for
    return contents
end braced_contents
```

### 18. Identifier validation

```brava
# 18. Identifier validation, for Brava's three naming forms.
#     Regex: ^[a-z][a-z0-9_]*$ and two variants

NAME_TAIL: Parser(Match) = either(member_of(Lowercase),
                                  either(member_of(Digit), char("_")))

VALUE_NAME: Parser(Match) = member_of(Lowercase) & zero_or_more(NAME_TAIL)
TYPE_NAME: Parser(Match) = member_of(Uppercase) &
      zero_or_more(either(member_of(Letter), member_of(Digit)))
CONSTANT_NAME: Parser(Match) = member_of(Uppercase) &
      zero_or_more(either(member_of(Uppercase),
                          either(member_of(Digit), char("_"))))

function name_kind(s: String) return String
    require none
    ensure  none
is
    if matches(s, CONSTANT_NAME)
        return "constant"
    elsif matches(s, TYPE_NAME)
        return "type"
    elsif matches(s, VALUE_NAME)
        return "value"
    else
        return "invalid"
    end if
end name_kind
```

### 19. Numbers in text

```brava
# 19. Numbers in text.  Regex: -?\d+(\.\d+)?

NUMBER: Parser(Match) = optional(char("-")) &
      one_or_more(member_of(Digit)) &
      optional(char(".") & one_or_more(member_of(Digit)))

function extract_numbers(s: String) return List(String)
    require none
    ensure  none
is
    return texts(find_all(s, NUMBER))
end extract_numbers
```

### 20. File name from a path

```brava
# 20. File name from a path.  Regex: ([^/\\]+)$

FILENAME: Parser(Match) = one_or_more(none_of("/\")).capture("name") & finish()

function basename(path: String) return String
    require none
    ensure  none
is
    found: @Match = find(path, FILENAME)
    if found?
        return group_or_empty(found, "name")
    end if
    return ""
end basename
```

### 21. Repeated words

```brava
# 21. Repeated words.  Regex: \b(\w+)\s+\1\b (a backreference)
#     Two passes: extract the words, then compare them.

function repeated_words(s: String) return List(String)
    require none
    ensure  none
is
    found: List(String) = List()
    previous: String = ""
    for word in words(s)
        if word == previous
            found = append(found, word)
        end if
        previous = word
    end for
    return found
end repeated_words
```

### 22. Multi-line records

```brava
# 22. Multi-line records.  Regex: (?m)^(\w+): (.*)$
#     Multi-line mode is a choice of atom: line_start and line_end.

RECORD_FIELD: Parser(Match) = line_start() &
      one_or_more(member_of(Letter)).capture("key") &
      text(": ") &
      zero_or_more(any_char()).capture("value") &
      line_end()

function record_fields(block: String) return List(String)
    require none
    ensure  none
is
    fields: List(String) = List()
    for found in find_all(block, RECORD_FIELD)
        fields = append(fields, group_or_empty(found, "key") & "=" &
            group_or_empty(found, "value"))
    end for
    return fields
end record_fields
```

### 23. A small lexer

```brava
# 23. A small lexer.  Regex: an alternation of named groups.
#     Exactly one capture takes part in each token.

NUMBER_TOKEN: Parser(Match) = one_or_more(member_of(Digit)).capture("number")
NAME_TOKEN: Parser(Match) =
    one_or_more(either(member_of(Letter), char("_"))).capture("name")
OPERATOR_TOKEN: Parser(Match) = one_of("+-*/=<>").capture("operator")

TOKEN: Parser(Match) = choice(List(NUMBER_TOKEN, NAME_TOKEN, OPERATOR_TOKEN))

# The capture that took part in the match names the token's kind.
# (defines would say only that the parser has such a capture.)
function token_kind(found: Match) return String
    require none
    ensure  none
is
    if group_or_empty(found, "number") <> ""
        return "number"
    elsif group_or_empty(found, "name") <> ""
        return "name"
    else
        return "operator"
    end if
end token_kind

function tokens(source: String) return List(String)
    require none
    ensure  none
is
    result: List(String) = List()
    for found in find_all(source, TOKEN)
        result = append(result, token_kind(found) & ":" & matched(found))
    end for
    return result
end tokens
```

### 24. Redacting

```brava
# 24. Redacting.  Regex: \d{3}-\d{2}-\d{4}

ID_NUMBER: Parser(Match) = member_of(Digit).repeat(3) & char("-") &
      member_of(Digit).repeat(2) & char("-") &
      member_of(Digit).repeat(4)

function redact(s: String) return String
    require none
    ensure  none
is
    return replace_all(s, ID_NUMBER, "***-**-****")
end redact
```

### 25. Conditional replacement

```brava
# 25. Conditional replacement: censor words of five or more
#     characters.  Regex: \b\w{5,}\b with a callback

LONG_WORD: Parser(Match) = boundary_of(WordGlyph) &
      member_of(WordGlyph).between(5, 999) &
      boundary_of(WordGlyph)

function stars(found: Match) return String
    require none
    ensure  none
is
    return repeat("*", length(found))
end stars

function censor_long_words(s: String) return String
    require none
    ensure  none
is
    return replace_all(s, LONG_WORD, stars)
end censor_long_words
```

## Real-world formats

### 26. CSV, RFC 4180

Function `csv_record`.

```brava
# ---- CSV, RFC 4180 §2 -------------------------------------------
#
#   field   = escaped / non-escaped
#   escaped = DQUOTE *(TEXTDATA / COMMA / CR / LF / 2DQUOTE) DQUOTE
#
# Each field is followed by a comma or by the end of the record, so
# find_all over FIELD_THEN_END visits the fields left to right, empty
# fields included.

DQUOTE: Parser(Match) = char("""")
ESCAPED: Parser(Match) = DQUOTE &
      zero_or_more(either(none_of(""""), text(""""""))).capture("escaped") &
      DQUOTE
NON_ESCAPED: Parser(Match) =
    zero_or_more(none_of("," & """" & CarriageReturn & LineFeed)).capture("plain")
FIELD_THEN_END: Parser(Match) = either(ESCAPED, NON_ESCAPED) &
      either(char(","), finish())

# A field's value: the escaped text with each doubled quote made
# single, or the plain text as written.
function field_value(found: Match) return String
    require none
    ensure  none
is
    captures: Map(String, String) = groups(found)
    escaped: @String = get(captures, "escaped")
    if escaped?
        return replace_all(escaped, text(""""""), """")
    end if
    plain: @String = get(captures, "plain")
    if plain?
        return plain
    end if
    return ""
end field_value

function csv_record(line: String) return List(String)
    require none
    ensure  none
is
    fields: List(String) = List()
    for found in find_all(line, FIELD_THEN_END)
        fields = append(fields, field_value(found))
    end for
    return fields
end csv_record
```

### 27. INI files

Function `ini_entries`.

```brava
# ---- INI files ---------------------------------------------------
#
#   [section]
#   key = value      ; comments start with ; or #

BLANKS: Parser(Match) = zero_or_more(one_of(" " & Tab))
SECTION_LINE: Parser(Match) = BLANKS & char("[") &
      one_or_more(none_of("]")).capture("section") &
      char("]") & BLANKS
ENTRY_LINE: Parser(Match) = BLANKS &
      one_or_more(either(member_of(WordGlyph), char("."))).capture("key") &
      BLANKS & char("=") & BLANKS &
      zero_or_more(none_of(";#")).capture("value") &
      optional(one_of(";#") & zero_or_more(any_char()))
INI_LINE_BREAK: Parser(Match) = optional(char("" & CarriageReturn)) & char("" & LineFeed)

# The text without trailing spaces and tabs.
TRAILING_BLANKS: Parser(Match) = one_or_more(one_of(" " & Tab)) & finish()

function trimmed(s: String) return String
    require none
    ensure  none
is
    return replace_all(s, TRAILING_BLANKS, "")
end trimmed

# Each entry as "section.key=value". Blank lines, comment lines and
# lines of any other form are skipped.
function ini_entries(document: String) return List(String)
    require none
    ensure  none
is
    entries: List(String) = List()
    section: String = ""
    for line in split(document, INI_LINE_BREAK)
        if matches(line, SECTION_LINE)
            found: @Match = find(line, SECTION_LINE)
            if found?
                section = get_or_empty(found, "section")
            end if
        elsif matches(line, ENTRY_LINE)
            found: @Match = find(line, ENTRY_LINE)
            if found?
                entries = append(entries, section & "." &
                    get_or_empty(found, "key") & "=" &
                    trimmed(get_or_empty(found, "value")))
            end if
        else
            # a blank line, a comment, or a line of no known form
        end if
    end for
    return entries
end ini_entries

# A capture's text, or "" when it did not take part in the match.
function get_or_empty(found: Match, name: String) return String
    require none
    ensure  none
is
    captured: @String = get(groups(found), name)
    if captured?
        return captured
    end if
    return ""
end get_or_empty
```

### 28. HTTP request head, RFC 9112

Function `http_request`.

```brava
# ---- HTTP/1.1 request head, RFC 9112 §3 and §5 -------------------
#
#   request-line = method SP request-target SP HTTP-version CRLF
#   field-line   = field-name ":" OWS field-value OWS

TCHAR: Parser(Match) = either(member_of(WordGlyph), one_of("!#$%&'*+-.^`|~"))
TOKEN: Parser(Match) = one_or_more(TCHAR)
CRLF: Parser(Match) = char("" & CarriageReturn) & char("" & LineFeed)

REQUEST_LINE: Parser(Match) = start() &
      TOKEN.capture("method") & char(" ") &
      one_or_more(none_of(" ")).capture("target") & char(" ") &
      (text("HTTP/") & member_of(Digit) & char(".") & member_of(Digit)).capture("version") &
      CRLF

FIELD_LINE: Parser(Match) = TOKEN.capture("name") & char(":") & BLANKS &
      zero_or_more(none_of("" & CarriageReturn & LineFeed)).capture("value") &
      CRLF

# The header lines that follow one another from position `at`, each
# as "name: value". Each header line holds at least a name, a colon
# and CRLF, so every call moves forward.
function header_lines(subject: Subject, at: Integral) return List(String)
    require none
    ensure  none
is
    field: @Match = match_in(subject, FIELD_LINE, at)
    if field?
        return List(get_or_empty(field, "name") & ": " &
                    trimmed(get_or_empty(field, "value"))) &
               header_lines(subject, position(field) + length(field))
    end if
    return List()
end header_lines

# The request line as "method target version", then each header as
# "name: value". An input that does not start with a request line
# gives "malformed request line".
function http_request(head: String) return List(String)
    require none
    ensure  none
is
    lines: List(String) = List()
    request: @Match = find(head, REQUEST_LINE)
    if request?
        lines = append(lines, get_or_empty(request, "method") & " " &
            get_or_empty(request, "target") & " " &
            get_or_empty(request, "version"))
        return lines & header_lines(subject_of(head),
            position(request) + length(request))
    end if
    return append(lines, "malformed request line")
end http_request
```

### 29. URI components, RFC 3986

Function `uri_parts`.

```brava
# ---- URI components, RFC 3986 Appendix B ------------------------
#
#   ^(([^:/?#]+):)?(//([^/?#]*))?([^?#]*)(\?([^#]*))?(#(.*))?
#
# The RFC's own regular expression, which splits any URI reference
# into its five components.

URI: Parser(Match) =
    optional(one_or_more(none_of(":/?#")).capture("scheme") & char(":")) &
    optional(text("//") & zero_or_more(none_of("/?#")).capture("authority")) &
    zero_or_more(none_of("?#")).capture("path") &
    optional(char("?") & zero_or_more(none_of("#")).capture("query")) &
    optional(char("#") & zero_or_more(any_char_all()).capture("fragment"))

# The components as "name=value", for those present.
function uri_parts(reference: String) return List(String)
    require none
    ensure  none
is
    parts: List(String) = List()
    found: @Match = find(reference, URI)
    if not found?
        return parts
    end if
    captures: Map(String, String) = groups(found)
    for name in List("scheme", "authority", "path", "query", "fragment")
        value: @String = get(captures, name)
        if value?
            parts = append(parts, name & "=" & value)
        end if
    end for
    return parts
end uri_parts
```

### 30. Timestamps, RFC 3339

Function `iso_timestamp`.

```brava
# ---- ISO 8601 / RFC 3339 date-time -------------------------------
#
#   date-time = full-date "T" full-time
#   full-date = date-fullyear "-" date-month "-" date-mday
#   full-time = partial-time time-offset
#   time-offset = "Z" / time-numoffset
#
# The parser checks the shape. The ranges (month 01-12, hour 00-23)
# are checked afterwards on the captured text: digit strings of equal
# length compare like their values.

TWO: Parser(Match) = member_of(Digit).repeat(2)
TIME_OFFSET: Parser(Match) = either(one_of("Zz"),
      one_of("+-") & TWO.capture("offset_hour") & char(":") &
      TWO.capture("offset_minute"))

TIMESTAMP: Parser(Match) =
    member_of(Digit).repeat(4).capture("year") & char("-") &
    TWO.capture("month") & char("-") & TWO.capture("day") &
    one_of("Tt") &
    TWO.capture("hour") & char(":") & TWO.capture("minute") & char(":") &
    TWO.capture("second") &
    optional(char(".") & one_or_more(member_of(Digit))).capture("fraction") &
    TIME_OFFSET

# TRUE when a two-digit capture lies from low to high.
function field_in(found: Match, name: String, low: String, high: String)
    return Boolean
    require none
    ensure  none
is
    value: String = get_or_empty(found, name)
    return value >= low and value <= high
end field_in

# "valid", or the first field out of range, or "malformed".
function iso_timestamp(s: String) return String
    require none
    ensure  none
is
    found: @Match = find(s, TIMESTAMP)
    if not found? or not matches(s, TIMESTAMP)
        return "malformed"
    end if
    if not field_in(found, "month", "01", "12")
        return "month out of range"
    end if
    if not field_in(found, "day", "01", "31")
        return "day out of range"
    end if
    if not field_in(found, "hour", "00", "23")
        return "hour out of range"
    end if
    if not field_in(found, "minute", "00", "59")
        return "minute out of range"
    end if
    if not field_in(found, "second", "00", "60")      # 60: a leap second
        return "second out of range"
    end if
    return "valid"
end iso_timestamp
```

### 31. Apache combined log

Function `access_log`.

```brava
# ---- Apache combined log format ----------------------------------
#
#   %h %l %u [%t] "%r" %>s %b "%{Referer}i" "%{User-agent}i"

FIELD: Parser(Match) = one_or_more(none_of(" "))
QUOTED_TEXT: Parser(Match) = zero_or_more(none_of(""""))

ACCESS_LINE: Parser(Match) = start() &
      FIELD.capture("host") & char(" ") &
      FIELD & char(" ") &
      FIELD.capture("user") & text(" [") &
      one_or_more(none_of("]")).capture("time") & text("] """) &
      QUOTED_TEXT.capture("request") & text(""" ") &
      member_of(Digit).repeat(3).capture("status") & char(" ") &
      either(DIGITS, char("-")).capture("bytes") & text(" """) &
      QUOTED_TEXT.capture("referer") & text(""" """) &
      QUOTED_TEXT.capture("agent") & char("""") &
      finish()

function access_log(line: String) return List(String)
    require none
    ensure  none
is
    fields: List(String) = List()
    found: @Match = find(line, ACCESS_LINE)
    if not found?
        return append(fields, "malformed")
    end if
    for name in List("host", "user", "time", "request", "status", "bytes", "agent")
        fields = append(fields, name & "=" & get_or_empty(found, name))
    end for
    return fields
end access_log
```

### 32. Semantic Versioning precedence

Function `semver_compare`.

```brava
# ---- Semantic Versioning 2.0.0 -----------------------------------
#
#   <valid semver> ::= <version core> [ "-" <pre-release> ] [ "+" <build> ]
#   numeric identifiers have no leading zeros.

NUMERIC_ID: Parser(Match) = either(char("0"),
      char_range("1", "9") & zero_or_more(member_of(Digit)))
ALPHANUMERIC_ID: Parser(Match) =
    one_or_more(either(member_of(Letter), either(member_of(Digit), char("-"))))
IDENTIFIER: Parser(Match) = ALPHANUMERIC_ID
DOT_SEPARATED: Parser(Match) = IDENTIFIER & zero_or_more(char(".") & IDENTIFIER)

SEMVER: Parser(Match) =
    NUMERIC_ID.capture("major") & char(".") &
    NUMERIC_ID.capture("minor") & char(".") &
    NUMERIC_ID.capture("patch") &
    optional(char("-") & DOT_SEPARATED.capture("pre")) &
    optional(char("+") & DOT_SEPARATED.capture("build"))

# The order of two numeric identifiers without leading zeros: a
# longer one is larger, and equal lengths compare as text.
function compare_numbers(left: String, right: String) return Order
    require none
    ensure  none
is
    if count(left) < count(right)
        return -1
    elsif count(left) > count(right)
        return 1
    elsif left < right
        return -1
    elsif left > right
        return 1
    else
        return 0
    end if
end compare_numbers

# §11.4.1-3: numeric identifiers compare numerically and are lower
# than alphanumeric ones, which compare in ASCII order.
function compare_identifiers(left: String, right: String) return Order
    require none
    ensure  none
is
    left_numeric: Boolean = matches(left, NUMERIC_ID)
    right_numeric: Boolean = matches(right, NUMERIC_ID)
    if left_numeric and right_numeric
        return compare_numbers(left, right)
    elsif left_numeric
        return -1
    elsif right_numeric
        return 1
    elsif left < right
        return -1
    elsif left > right
        return 1
    else
        return 0
    end if
end compare_identifiers

# §11.3-4: a version without a pre-release is higher; otherwise the
# identifiers compare left to right, and a shorter list is lower.
function compare_pre_releases(left: String, right: String) return Order
    require none
    ensure  none
is
    if left == right
        return 0
    elsif left == ""
        return 1
    elsif right == ""
        return -1
    else
        # both have a pre-release: compare identifiers below
    end if
    left_ids: List(String) = split(left, char("."))
    right_ids: List(String) = split(right, char("."))
    for index in 1..count(left_ids)
        left_id: @String = get(left_ids, index)
        right_id: @String = get(right_ids, index)
        if not right_id?
            return 1
        end if
        if left_id?
            order: Order = compare_identifiers(left_id, right_id)
            if order <> 0
                return order
            end if
        end if
    end for
    if count(left_ids) < count(right_ids)
        return -1
    end if
    return 0
end compare_pre_releases

# The precedence of two versions (§11); build metadata is ignored.
# A string that is not a valid version orders as "0.0.0-invalid".
function semver_compare(left: String, right: String) return Order
    require none
    ensure  none
is
    left_found: @Match = find(left, SEMVER)
    right_found: @Match = find(right, SEMVER)
    if not left_found? or not right_found?
        return 0
    end if
    for name in List("major", "minor", "patch")
        order: Order = compare_numbers(get_or_empty(left_found, name),
                                       get_or_empty(right_found, name))
        if order <> 0
            return order
        end if
    end for
    return compare_pre_releases(get_or_empty(left_found, "pre"),
                                get_or_empty(right_found, "pre"))
end semver_compare
```

### 33. Brava numeric literals

Function `number_literal`.

```brava
# ---- Brava numeric literals, §1.3 --------------------------------
#
# Decimal digits group in threes from the units (and from the point
# on each side); hexadecimal and binary digits in fours. Only the
# outermost group may be shorter.

THREE: Parser(Match) = member_of(Digit).repeat(3)
INTEGER_PART: Parser(Match) = either(
    member_of(Digit).between(1, 3) & one_or_more(char("_") & THREE),
    DIGITS)
FRACTION_PART: Parser(Match) = either(
    zero_or_more(THREE & char("_")) & member_of(Digit).between(1, 3),
    DIGITS)
HEX_DIGIT: Parser(Match) = one_of("0123456789abcdefABCDEF")
HEX_LITERAL: Parser(Match) = text("0x") & either(
    HEX_DIGIT.between(1, 4) & one_or_more(char("_") & HEX_DIGIT.repeat(4)),
    one_or_more(HEX_DIGIT))
BINARY_LITERAL: Parser(Match) = text("0b") & either(
    one_of("01").between(1, 4) & one_or_more(char("_") & one_of("01").repeat(4)),
    one_or_more(one_of("01")))

REAL_LITERAL: Parser(Match) = INTEGER_PART & char(".") & FRACTION_PART

function number_literal(s: String) return String
    require none
    ensure  none
is
    if matches(s, HEX_LITERAL)
        return "hexadecimal"
    elsif matches(s, BINARY_LITERAL)
        return "binary"
    elsif matches(s, REAL_LITERAL)
        return "real"
    elsif matches(s, INTEGER_PART)
        return "integer"
    else
        return "rejected"
    end if
end number_literal
```

## Grammars

Every parser of the formats above is rule-free: each format is a
regular language. A nested language needs a grammar: named rules that
refer to each other and to themselves (§17.22.3). A rule is a top-level
function with no parameters that returns a parser, and `rule(f)` refers
to it. A grammar matches like any parser — leftmost-longest, the same
`find`, `parse` and `matches` — and the compiler checks the whole
closure of a constant grammar: a rule that derives only itself
(cyclic) or derives no finite text (unproductive) is a compile error.

### 34. Arithmetic, with left recursion

Functions `evaluate` and the rules `sum`, `product`, `factor`.

`sum` and `product` call themselves as their first element. Left recursion gives left
associativity (`9-3-2` is `(9-3)-2`), the rule layering gives
precedence, and `combine(a, b, f)` gives `f` of the two values. Nothing
is rewritten into a right-recursive form.

```brava
# ---- Arithmetic ----------------------------------------------------
#
#   sum     = sum "+" product | sum "-" product | product
#   product = product "*" factor | factor
#   factor  = number | "(" sum ")"

function digit_of(c: CodePoint) return DigitValue
    require none
    ensure  none
is
    at: DigitValue = 0
    for g in "0123456789"
        if g == c
            return at
        end if
        if at < 9
            at = at + 1
        end if
    end for
    return 0
end digit_of

function number_value(found: Match) return Value
    require none
    ensure  none
is
    total: Value = 0
    for c in matched(found)
        if total > 99_999
            return Value'last
        end if
        total = total * 10 + digit_of(c)
    end for
    return total
end number_value

function add(left: Value, right: Value) return Value
    require none
    ensure  none
is
    if left > Value'last - right
        return Value'last
    end if
    return left + right
end add

function subtract(left: Value, right: Value) return Value
    require none
    ensure  none
is
    if right > left
        return 0
    end if
    return left - right
end subtract

function multiply(left: Value, right: Value) return Value
    require none
    ensure  none
is
    whole: Wide = left * right
    if whole > Value'last
        return Value'last
    end if
    return Value(whole)
end multiply

NUMBER: Parser(Value) = map(one_or_more(member_of(Digit)), number_value)

function sum() return Parser(Value)
    require none
    ensure  none
is
    return either(combine(rule(sum), skip_left(char("+"), rule(product)), add),
                  either(combine(rule(sum), skip_left(char("-"), rule(product)), subtract),
                         rule(product)))
end sum

function product() return Parser(Value)
    require none
    ensure  none
is
    return either(combine(rule(product), skip_left(char("*"), rule(factor)), multiply),
                  rule(factor))
end product

function factor() return Parser(Value)
    require none
    ensure  none
is
    return either(NUMBER, skip_left(char("("), skip_right(rule(sum), char(")"))))
end factor

EXPRESSION: Parser(Value) = rule(sum)
```

`parse` reports one error, at the first character no continuation of
the grammar accepts, or one past the end when the text is a viable but
unfinished expression (R-17-PARSEERR-4):

```brava
# The value of an expression, or the error parse reports: the first
# character no continuation of the grammar accepts.
function evaluate(text_in: String) return String
    require none
    ensure  none
is
    got: Result(Value, ParseError) = Parse.parse(text_in, EXPRESSION)
    case got is
        when Ok
            return f"{got.value}"
        when Err
            return format_error(got.error)
    end case
end evaluate
```

### 35. JSON, RFC 8259

Function `json_values`.

Objects and arrays nest to any depth; the parser's value is the number
of scalars the text holds. `separated_by` gives the list of the
members' counts, and `map` sums it.

```brava
# ---- JSON, RFC 8259 --------------------------------------------------
#
#   value  = ws (object / array / string / number / literal) ws
#   object = "{" ws [ member *( "," member ) ] "}"
#   member = ws string ws ":" value
#   array  = "[" ws [ value *( "," value ) ] "]"
#
# The parser's value is the number of scalars (strings, numbers,
# true, false, null) the text holds.

type Scalars is 0..1_000_000

WS: Parser(Match) = zero_or_more(one_of(" " & Tab & CarriageReturn & LineFeed))
JSON_STRING: Parser(Match) = char("""") &
    zero_or_more(either(none_of("""\"), char("\") & any_char())) & char("""")
JSON_NUMBER: Parser(Match) = optional(char("-")) &
    either(char("0"), member_of(NonZeroDigit) & zero_or_more(member_of(Digit))) &
    optional(char(".") & one_or_more(member_of(Digit))) &
    optional(one_of("eE") & optional(one_of("+-")) & one_or_more(member_of(Digit)))
SCALAR: Parser(Match) = either(JSON_STRING, either(JSON_NUMBER,
    either(text("true"), either(text("false"), text("null")))))

function one_scalar(found: Match) return Scalars
    require none
    ensure  none
is
    _ = found
    return 1
end one_scalar

function total(counts: List(Scalars)) return Scalars
    require none
    ensure  none
is
    sum_so_far: Scalars = 0
    for c in counts
        if sum_so_far > Scalars'last - c
            return Scalars'last
        end if
        sum_so_far = sum_so_far + c
    end for
    return sum_so_far
end total

function json_value() return Parser(Scalars)
    require none
    ensure  none
is
    return skip_left(WS, skip_right(either(rule(json_object), either(rule(json_array),
                                                 map(SCALAR, one_scalar))), WS))
end json_value

function json_member() return Parser(Scalars)
    require none
    ensure  none
is
    return skip_left(WS & JSON_STRING & WS & char(":"), rule(json_value))
end json_member

function json_object() return Parser(Scalars)
    require none
    ensure  none
is
    return skip_left(char("{") & WS,
                     skip_right(map(separated_by(rule(json_member), char(",")), total), char("}")))
end json_object

function json_array() return Parser(Scalars)
    require none
    ensure  none
is
    return skip_left(char("[") & WS,
                     skip_right(map(separated_by(rule(json_value), char(",")), total), char("]")))
end json_array

JSON: Parser(Scalars) = rule(json_value)
```

### 36. HTML elements

Function `html_outline`.

Elements nest to any depth, with attributes (double-quoted,
single-quoted or unquoted), void elements such as `<br>` and `<img>`,
comments and a doctype. The parser's value is the outline of the element
tree. An end tag may name any element, so a grammar cannot pair it with
its start tag; `combine` compares the two names after the match, and an
outline marks an end tag that names another element. Markup that leaves
an element open is not in the grammar's language, so `parse` reports
the first character the grammar cannot accept.

This grammar reads well-formed markup. Real-world HTML needs the HTML5
algorithm: implied end tags, error recovery and character references.
Package `Html` (§17.23) implements it.

`lower` comes from package `Ascii`, which also exports a `parse`, so the
package's calls of Parse's `parse` name it `Parse.parse`
(R-12-COLL-2).

```brava
# ---- HTML elements ---------------------------------------------------
#
#   document  = [ doctype ] *node
#   node      = element / comment / text
#   element   = void-tag / start-tag *node end-tag
#   start-tag = "<" name *attribute ws ">"
#   void-tag  = "<" void-name *attribute ws [ "/" ] ">"
#   end-tag   = "</" name ws ">"
#   attribute = 1*space attr-name [ ws "=" ws attr-value ]
#   comment   = "<!--" text without "--" "-->"
#   text      = 1*( any character but "<" )
#
# The parser's value is the outline of the element tree: each
# element's name, with its child elements in parentheses. An end tag
# names any element, so no grammar of finite size can pair it with
# its start tag; combine compares the two names, the way recipe 21
# compares words after the match. Names compare case-insensitively,
# as HTML names do. This reads well-formed markup only: package Html
# (§17.23) follows HTML5, closing a <p> or <li> its sibling implies
# and recovering from errors.

# A start tag's name and the outline of the element so far.
group Opened is
    name: String
    outline: String
end Opened

SPACE: Parser(Match) = one_of(" " & Tab & CarriageReturn & LineFeed)
TAG_NAME: Parser(Match) = member_of(Letter) & zero_or_more(member_of(WordGlyph))
VOID_NAME: Parser(Match) = either(text("br"), either(text("hr"), either(text("img"),
    either(text("input"), either(text("link"), text("meta"))))))
ATTRIBUTE_VALUE: Parser(Match) = either(char("""") & zero_or_more(none_of("""")) & char(""""),
    either(char("'") & zero_or_more(none_of("'")) & char("'"),
           one_or_more(none_of(" " & Tab & CarriageReturn & LineFeed & """'=<>`"))))
ATTRIBUTE: Parser(Match) = one_or_more(SPACE) &
    one_or_more(either(member_of(WordGlyph), char("-"))) &
    optional(WS & char("=") & WS & ATTRIBUTE_VALUE)
ATTRIBUTES: Parser(Match) = zero_or_more(ATTRIBUTE) & WS
COMMENT: Parser(Match) = text("<!--") &
    zero_or_more(either(none_of("-"), char("-") & none_of("-"))) & text("-->")
TEXT: Parser(Match) = one_or_more(none_of("<"))
DOCTYPE: Parser(Match) = text("<!") & either(text("DOCTYPE"), text("doctype")) &
    zero_or_more(none_of(">")) & char(">")

# A tag name in lower case. The name is ASCII by its grammar, so
# the Err case is a guard only.
function tag_name(found: Match) return String
    require none
    ensure  none
is
    got: Result(Ascii.Ascii, NotAscii) = Ascii.parse(matched(found))
    case got is
        when Ok
            lowered: String = lower(got.value)
            return lowered
        when Err
            return matched(found)
    end case
end tag_name

# The outline of comments and text: nothing.
function no_outline(found: Match) return String
    require none
    ensure  none
is
    _ = found
    return ""
end no_outline

# The children's outlines, comments and text left out.
function join_outlines(children: List(String)) return String
    require none
    ensure  none
is
    joined: String = ""
    for child in children
        if child <> ""
            if joined <> ""
                joined = joined & " "
            end if
            joined = joined & child
        end if
    end for
    return joined
end join_outlines

function open_element(name: String, children: List(String)) return Opened
    require none
    ensure  none
is
    inside: String = join_outlines(children)
    if inside == ""
        return Opened(name = name, outline = name)
    end if
    return Opened(name = name, outline = name & "(" & inside & ")")
end open_element

# The element's outline; an end tag that names another element is
# marked where it stands.
function close_element(opened: Opened, closing: String) return String
    require none
    ensure  none
is
    if closing == opened.name
        return opened.outline
    end if
    return opened.outline & " closed by /" & closing
end close_element

START_TAG: Parser(String) = skip_left(char("<"), skip_right(map(TAG_NAME, tag_name), ATTRIBUTES & char(">")))
VOID_TAG: Parser(String) = skip_left(char("<"),
    skip_right(map(VOID_NAME, tag_name), ATTRIBUTES & optional(char("/")) & char(">")))
END_TAG: Parser(String) = skip_left(text("</"), skip_right(map(TAG_NAME, tag_name), WS & char(">")))

function html_element() return Parser(String)
    require none
    ensure  none
is
    return either(VOID_TAG,
                  combine(combine(START_TAG, separated_by(rule(html_node), text("")), open_element),
                          END_TAG, close_element))
end html_element

function html_node() return Parser(String)
    require none
    ensure  none
is
    return either(rule(html_element), either(map(COMMENT, no_outline), map(TEXT, no_outline)))
end html_node

HTML: Parser(String) = skip_left(optional(DOCTYPE),
                                 map(separated_by(rule(html_node), text("")), join_outlines))
```

### 37. XML 1.0

Function `xml_outline`.

XML's own specification is a grammar, so the parser follows it closely:
the prolog, elements, empty-element tags, attributes, entity and
character references, CDATA sections, processing instructions and
comments. The value is the outline of the element tree, built with the
same `open_element` and `close_element` as the HTML grammar. XML names
are case-sensitive, so `<Note>` is not closed by `</note>`, and a
document has exactly one root element.

The parser checks well-formedness only. It does not decode references,
check that entities are declared, read a DTD or resolve namespaces;
package `Xml` (§17.24) is the full reader.

```brava
# ---- XML 1.0 -------------------------------------------------------
#
#   document  = prolog element *misc
#   prolog    = [ pi ] *misc                  ; the XML declaration is a pi
#   misc      = comment / pi / space
#   element   = empty-tag / start-tag content end-tag
#   content   = *( element / chardata / reference / cdata / pi / comment )
#   empty-tag = "<" name *attribute ws "/>"
#   start-tag = "<" name *attribute ws ">"
#   end-tag   = "</" name ws ">"
#   attribute = 1*space name ws "=" ws ( '"' *( char / reference ) '"'
#                                     / "'" *( char / reference ) "'" )
#   reference = "&" name ";" / "&#" 1*digit ";" / "&#x" 1*hexdig ";"
#   cdata     = "<![CDATA[" text without "]]>" "]]>"
#   pi        = "<?" name [ space text without "?>" ] "?>"
#
# Names are the ASCII subset of XML's: a letter, "_" or ":", then
# letters, digits and "_-.:". The value is the outline of the element
# tree, as for HTML, but every element has an end tag or is empty,
# and names compare as written: XML is case-sensitive.

type HexDigit is "0".."f" except (":".."@", "G".."`")

XML_NAME: Parser(Match) = either(member_of(Letter), one_of("_:")) &
    zero_or_more(either(member_of(WordGlyph), one_of("-.:")))
REFERENCE: Parser(Match) = char("&") & either(XML_NAME,
    char("#") & either(one_or_more(member_of(Digit)), char("x") & one_or_more(member_of(HexDigit)))) &
    char(";")
XML_ATTRIBUTE: Parser(Match) = one_or_more(SPACE) & XML_NAME & WS & char("=") & WS &
    either(char("""") & zero_or_more(either(none_of("<&"""), REFERENCE)) & char(""""),
           char("'") & zero_or_more(either(none_of("<&'"), REFERENCE)) & char("'"))
XML_ATTRIBUTES: Parser(Match) = zero_or_more(XML_ATTRIBUTE) & WS
# Each piece of the body ends in a character that cannot start the
# terminator, so the body never holds "]]>" or "?>"; the brackets or
# question marks just before the terminator are matched apart.
CDATA: Parser(Match) = text("<![CDATA[") &
    zero_or_more(either(none_of("]"), char("]") & either(none_of("]"), char("]") & none_of("]>")))) &
    zero_or_more(char("]")) & text("]]>")
PI: Parser(Match) = text("<?") & XML_NAME &
    optional(one_or_more(SPACE) & zero_or_more(either(none_of("?"), char("?") & none_of("?>")))) &
    zero_or_more(char("?")) & text("?>")
CHARDATA: Parser(Match) = one_or_more(none_of("<&"))
MISC: Parser(Match) = zero_or_more(either(COMMENT, either(PI, SPACE)))

# A name as written.
function name_text(found: Match) return String
    require none
    ensure  none
is
    return matched(found)
end name_text

XML_START_TAG: Parser(String) = skip_left(char("<"), skip_right(map(XML_NAME, name_text), XML_ATTRIBUTES & char(">")))
XML_EMPTY_TAG: Parser(String) = skip_left(char("<"), skip_right(map(XML_NAME, name_text), XML_ATTRIBUTES & text("/>")))
XML_END_TAG: Parser(String) = skip_left(text("</"), skip_right(map(XML_NAME, name_text), WS & char(">")))

function xml_element() return Parser(String)
    require none
    ensure  none
is
    return either(XML_EMPTY_TAG,
                  combine(combine(XML_START_TAG, separated_by(rule(xml_content), text("")), open_element),
                          XML_END_TAG, close_element))
end xml_element

function xml_content() return Parser(String)
    require none
    ensure  none
is
    return either(rule(xml_element),
                  map(either(CHARDATA, either(REFERENCE, either(CDATA, either(PI, COMMENT)))), no_outline))
end xml_content

XML: Parser(String) = skip_left(optional(PI) & MISC, skip_right(rule(xml_element), MISC))
```

### 38. TOML 1.0

Function `toml_keys`.

A TOML file is a list of lines: key-value pairs, table headers and
arrays of tables. Arrays and inline tables nest to any depth, which
needs the rules `toml_value`, `toml_array`, `toml_keyval` and
`toml_inline_table`. The value is each key with its table's name in
front, and the kind of its value. Multi-line strings are left out, and
the grammar does not check that each key is defined once: that is
ordinary code over the list of keys.

Every rule's value is a `List(String)` of entries: `map` and `combine`
build Lists as readily as single values.

```brava
# ---- TOML 1.0 ------------------------------------------------------
#
#   toml     = *keyval-line *( header-line *keyval-line ) *blank
#   keyval   = key ws "=" ws value
#   key      = simple *( ws "." ws simple )   ; simple = bare / quoted
#   header   = "[" ws key ws "]" / "[[" ws key ws "]]"
#   value    = string / boolean / date-time / float / integer
#            / array / inline-table
#   array    = "[" *( wsc value wsc "," ) [ wsc value wsc ] wsc "]"
#   inline-table = "{" ws [ keyval *( ws "," ws keyval ) ] ws "}"
#
# A line ends in an optional comment and a line feed. Strings are the
# one-line forms. The value is each key, with its table's name in
# front, and the kind of its value: an inline table gives one key
# per member. The grammar does not check that a key is defined only
# once; that is ordinary code over this list.

INLINE_SPACE: Parser(Match) = zero_or_more(one_of(" " & Tab))
TOML_COMMENT: Parser(Match) = char("#") & zero_or_more(none_of("" & CarriageReturn & LineFeed))
LINE_END: Parser(Match) = INLINE_SPACE & optional(TOML_COMMENT) & optional(one_of("" & CarriageReturn)) & one_of("" & LineFeed)
BLANK_LINES: Parser(Match) = zero_or_more(LINE_END)
# White space, line ends and comments, inside an array.
WSC: Parser(Match) = zero_or_more(either(SPACE, TOML_COMMENT))

BASIC_STRING: Parser(Match) = char("""") &
    zero_or_more(either(none_of("""\" & LineFeed), char("\") & any_char())) & char("""")
LITERAL_STRING: Parser(Match) = char("'") & zero_or_more(none_of("'" & LineFeed)) & char("'")
SIMPLE_KEY: Parser(Match) = either(one_or_more(either(member_of(WordGlyph), char("-"))), BASIC_STRING)
KEY: Parser(Match) = SIMPLE_KEY & zero_or_more(INLINE_SPACE & char(".") & INLINE_SPACE & SIMPLE_KEY)
DIGIT_RUN: Parser(Match) = member_of(Digit) & zero_or_more(optional(char("_")) & member_of(Digit))
TOML_DECIMAL: Parser(Match) = optional(one_of("+-")) &
    either(char("0"), member_of(NonZeroDigit) & zero_or_more(optional(char("_")) & member_of(Digit)))
TOML_INTEGER: Parser(Match) = either(TOML_DECIMAL,
    text("0x") & member_of(HexDigit) & zero_or_more(optional(char("_")) & member_of(HexDigit)))
TOML_FLOAT: Parser(Match) = either(TOML_DECIMAL & either(char(".") & DIGIT_RUN & optional(one_of("eE") & optional(one_of("+-")) & DIGIT_RUN),
                                                    one_of("eE") & optional(one_of("+-")) & DIGIT_RUN),
                                   optional(one_of("+-")) & either(text("inf"), text("nan")))
TWO_DIGITS: Parser(Match) = repeat(member_of(Digit), 2)
LOCAL_TIME: Parser(Match) = TWO_DIGITS & char(":") & TWO_DIGITS & char(":") & TWO_DIGITS &
    optional(char(".") & one_or_more(member_of(Digit)))
DATE_TIME: Parser(Match) = either(repeat(member_of(Digit), 4) & char("-") & TWO_DIGITS & char("-") & TWO_DIGITS &
    optional(one_of("Tt ") & LOCAL_TIME & optional(either(one_of("Zz"), one_of("+-") & TWO_DIGITS & char(":") & TWO_DIGITS))),
    LOCAL_TIME)

# One entry, for the key in front of it: "=" and the value's kind.
function kind_entry(kind: String) return List(String)
    require none
    ensure  none
is
    entries: List(String) = List()
    return append(entries, "=" & kind)
end kind_entry

function string_kind(found: Match) return List(String)
    require none
    ensure  none
is
    _ = found
    return kind_entry("string")
end string_kind

function integer_kind(found: Match) return List(String)
    require none
    ensure  none
is
    _ = found
    return kind_entry("integer")
end integer_kind

function float_kind(found: Match) return List(String)
    require none
    ensure  none
is
    _ = found
    return kind_entry("float")
end float_kind

function boolean_kind(found: Match) return List(String)
    require none
    ensure  none
is
    _ = found
    return kind_entry("boolean")
end boolean_kind

function date_time_kind(found: Match) return List(String)
    require none
    ensure  none
is
    _ = found
    return kind_entry("date-time")
end date_time_kind

function array_kind(items: List(List(String))) return List(String)
    require none
    ensure  none
is
    return kind_entry(f"array of {count(items)}")
end array_kind

# The entries of each list, in order.
function all_entries(lists: List(List(String))) return List(String)
    require none
    ensure  none
is
    entries: List(String) = List()
    for one in lists
        for entry in one
            entries = append(entries, entry)
        end for
    end for
    return entries
end all_entries

# Each entry with `prefix` in front.
function prefixed(prefix: String, entries: List(String)) return List(String)
    require none
    ensure  none
is
    named: List(String) = List()
    for entry in entries
        named = append(named, prefix & entry)
    end for
    return named
end prefixed

# The members of an inline table, each as a key below its own.
function member_entries(members: List(List(String))) return List(String)
    require none
    ensure  none
is
    return prefixed(".", all_entries(members))
end member_entries

# The entries with the key in front of each.
function keyed(key: Match, entries: List(String)) return List(String)
    require none
    ensure  none
is
    return prefixed(matched(key), entries)
end keyed

function toml_value() return Parser(List(String))
    require none
    ensure  none
is
    return choice(List(map(either(BASIC_STRING, LITERAL_STRING), string_kind),
                       map(either(text("true"), text("false")), boolean_kind),
                       map(DATE_TIME, date_time_kind),
                       map(TOML_FLOAT, float_kind),
                       map(TOML_INTEGER, integer_kind),
                       rule(toml_array),
                       rule(toml_inline_table)))
end toml_value

function toml_array() return Parser(List(String))
    require none
    ensure  none
is
    return skip_left(char("["),
                     skip_right(map(separated_by(skip_left(WSC, skip_right(rule(toml_value), WSC)), char(",")),
                                    array_kind),
                                optional(char(",")) & WSC & char("]")))
end toml_array

function toml_keyval() return Parser(List(String))
    require none
    ensure  none
is
    return combine(KEY, skip_left(INLINE_SPACE & char("=") & INLINE_SPACE, rule(toml_value)), keyed)
end toml_keyval

function toml_inline_table() return Parser(List(String))
    require none
    ensure  none
is
    return skip_left(char("{") & INLINE_SPACE,
                     skip_right(map(separated_by(skip_right(rule(toml_keyval), INLINE_SPACE),
                                                 char(",") & INLINE_SPACE),
                                    member_entries),
                                char("}")))
end toml_inline_table

# A table's entries, each with the table's name and a dot in front.
# The name of an array of tables ends in "[]".
function in_table(name: String, entries: List(String)) return List(String)
    require none
    ensure  none
is
    return prefixed(name & ".", entries)
end in_table

function array_table_name(found: Match) return String
    require none
    ensure  none
is
    return matched(found) & "[]"
end array_table_name

KEYVAL_LINES: Parser(List(String)) = map(separated_by(
    skip_left(BLANK_LINES & INLINE_SPACE, skip_right(rule(toml_keyval), LINE_END)), text("")), all_entries)
HEADER: Parser(String) = skip_left(BLANK_LINES & INLINE_SPACE, skip_right(
    either(skip_left(text("[[") & INLINE_SPACE, skip_right(map(KEY, array_table_name), INLINE_SPACE & text("]]"))),
           skip_left(char("[") & INLINE_SPACE, skip_right(map(KEY, name_text), INLINE_SPACE & char("]")))),
    LINE_END))
TABLES: Parser(List(String)) = map(separated_by(combine(HEADER, KEYVAL_LINES, in_table), text("")), all_entries)

function before_tables(top: List(String), tables: List(String)) return List(String)
    require none
    ensure  none
is
    return all_entries(List(top, tables))
end before_tables

TOML: Parser(List(String)) = skip_right(combine(KEYVAL_LINES, TABLES, before_tables), BLANK_LINES)
```

### 39. Sampling a grammar

Function `expression_sample`.

`sample(p, wanted, seed, max_length)` draws distinct strings of `p`'s
language, each checked with `matches` (§17.22.6). The same seed gives
the same strings. Parsing each sample back with the grammar is a
self-check; mutating samples gives inputs outside the language.

```brava
# Expressions drawn from the grammar's own language, each shown with
# the value the grammar parses it to: a grammar checks itself.
function expression_sample(wanted: SampleCount, seed: Pseudorandom.Seed, longest: SampleLength)
    return List(String)
    require none
    ensure  none
is
    shown: List(String) = List()
    for found in sample(EXPRESSION, wanted, seed, longest)
        shown = append(shown, found & " = " & evaluate(found))
    end for
    return shown
end expression_sample
```

## Expected output

```
Parsing examples

== Recipes
  1 date year: 2024
  2 email ann.lee+news@mail.example.org: yes
  2 email ann@localhost: no
  3 urls: [https://example.com/a | http://test.org]
  4 ipv4 192.168.1.20: yes
  4 ipv4 10.0.0.256: no
  5 phone area: 22
  6 csv split: [a | b |  | d]
  6 csv fields: [one | "two, three" | four]
  7 log level: WARN
  8 strip tags: Hello world
  9 spaces: too many spaces
  10 words: [It | s | 9 | o | clock | ok]
  11 names: Ada Lovelace; Grace Hopper
  12 password abc: [too short | needs an uppercase letter | needs a digit | needs one of !@#$%]
  12 password Str0ng!pass: []
  13 colours: [#fff | #1a2B3c]
  14 key values: [name=Ada | lang=en]
  15 version: 2/10/3/rc.1
  16 fields: [a | b | c | d]
  17 braced: [x | y, z | ]
  18 names: [value | type | constant | invalid]
  19 numbers: [-3 | 4.25 | 10]
  20 basename: summary.txt
  21 repeated: [is | test]
  22 record: [Name=Ada | Born=1815 | Died=1852]
  23 tokens: [name:count | operator:= | name:count | operator:+ | number:12]
  24 redact: ids ***-**-**** and ***-**-****
  25 censor: ***** ***** stay, ******* ones ******

== CSV, RFC 4180
  record: [1997 | Ford | E350, deluxe | say "hi" | ]

== INI
  entries: [server.host=example.org | server.port=8080 | log.level=debug]

== HTTP request head, RFC 9112
  head: [GET /search?q=brava HTTP/1.1 | Host: example.org | Accept: text/html]
  bad: [malformed request line]

== URI, RFC 3986 Appendix B
  full: [scheme=https | authority=ann@example.com:8080 | path=/a/b | query=x=1&y=2 | fragment=top]
  mailto: [scheme=mailto | path=ann@example.com]
  relative: [path=../up/file.txt | query=v=3]

== Timestamps, RFC 3339
  2024-03-15T10:22:05.123+01:00: valid
  2016-12-31T23:59:60Z: valid
  2024-13-01T00:00:00Z: month out of range
  2024-03-15 10:22:05: malformed

== Apache combined log
  line: [host=127.0.0.1 | user=frank | time=10/Oct/2000:13:55:36 -0700 | request=GET /apache_pb.gif HTTP/1.0 | status=200 | bytes=2326 | agent=Mozilla/4.08]

== Semantic Versioning precedence
  pair: 1.0.0-alpha < 1.0.0-alpha.1
  pair: 1.0.0-alpha.1 < 1.0.0-alpha.beta
  pair: 1.0.0-alpha.beta < 1.0.0-beta
  pair: 1.0.0-beta < 1.0.0-beta.2
  pair: 1.0.0-beta.2 < 1.0.0-beta.11
  pair: 1.0.0-beta.11 < 1.0.0-rc.1
  pair: 1.0.0-rc.1 < 1.0.0
  pair: 1.0.0 < 1.2.0
  pair: 1.2.0 < 1.10.0+build.7

== Brava numeric literals
  1_000_000: integer
  1000: integer
  1_0_00: rejected
  3.141_592: real
  1_234.567_8: real
  0xFFFF_FFFF: hexadecimal
  0xFFF_FFFF: hexadecimal
  0xFFFF_FFF: rejected
  0b1010_0101: binary
  999_: rejected

== Arithmetic grammar
  1+2*3: 7
  9-3-2: 4
  (1+2)*3: 9
  2*(3+4)*5: 70
  10*10*10-1: 999
  1+*2: 1:3: Error: unexpected character U+002A "*"
  (4+5: 1:5: Error: unexpected end of input

== JSON grammar
  object: 4 scalars
  nested: 6 scalars
  empty: 0 scalars
  broken: 1:13: Error: unexpected character U+002C ","

== HTML grammar
  page: html(head(title) body(h1 p(a br) ul(li li) img))
  misnested: p(b(i closed by /b) closed by /i)
  unclosed: 1:19: Error: unexpected end of input

== XML grammar
  catalogue: catalog(book(dc:title price cover) note)
  case: Note closed by /note
  two roots: 1:6: Error: unexpected character U+0062 "b"

== TOML grammar
  config: [title=string | owner.born=date-time | database.enabled=boolean | database.ports=array of 3 | database.limits.cpu=float | database.limits.memory=integer | products[].name=string | products[].sizes=array of 2]
  missing value: [2:8: Error: unexpected character U+000A]

== Grammar samples
  sample: ((2))*8+2 = 18
  sample: 77 = 77
  sample: 4+(6+7) = 17
  sample: 3-(0)+7 = 10
  sample: 0-4+2 = 2
```
