# FAQ 18 — Why are there no escape sequences in strings?

`"\n"` in Brava is a two-character string containing a backslash and the
letter n. It is not a newline. There are no escape sequences anywhere in
the language, and there is no separate character-literal form: a single
quoted form, `"..."`, serves for both strings and single code points.
This will surprise every programmer from every C-family language. This
FAQ explains what Brava does instead and why.


## What happens in other languages

### C, C++, Java, C#, Rust, JavaScript, Python, Go

All use backslash escape sequences: `\n` for newline, `\t` for tab,
`\\` for a literal backslash, `\"` for a literal double quote. This
convention dates back to C (1972) and is one of the most universal
idioms in programming. It works well and is deeply ingrained in
programmer muscle memory.

The trade-off is that backslashes become meaningful inside strings,
which creates complications for file paths on Windows
(`"C:\\Users\\Alice"`), regular expressions (`"\\d+\\.\\d+"`), and
any context where backslashes appear in the data. Languages have added
various mitigations: Python's raw strings (`r"C:\Users\Alice"`), C#'s
verbatim strings (`@"C:\Users\Alice"`), and Rust's raw strings
(`r"C:\Users\Alice"`).

### Ada

Ada has no escape sequences. A literal double quote is represented by
doubling it: `"He said ""hello"" to me"`. Control characters are
handled through named constants and concatenation:
`"line one" & Ada.Characters.Latin_1.LF & "line two"`. Ada has used
this approach since 1983 in safety-critical systems.

### SQL

SQL uses doubled quotes (`''` for a literal single quote inside a
string) rather than backslash escapes. This convention has been stable
since the 1970s.


## What Brava does

### No backslash escapes in strings

Strings are enclosed in double quotes. The only special case is that
a literal double quote is represented by doubling it:

```brava
name: String = "Hello World"
quote: String = "He said ""hello"" to me"
```

### Control characters are named code points

Control and whitespace characters cannot be written inside a one-line
literal; a literal holding a tab or a control character is rejected at
compile time. They are named members of the Core enumeration
`CodePoint` (`Nul`, `Tab`, `LineFeed`, `CarriageReturn`, `Space`,
`Replacement`) and are joined to strings with `&`:

```brava
use StringOps

message: String = "line one" & LineFeed & "line two"
heading: String = "Name" & Tab & "Score"
row: String = "field one" & CRLF & "field two"
```

`StringOps` adds two line-ending strings: `CRLF` (carriage return then
line feed) and `NEWLINE` (the target platform's line ending, fixed at
compile time).

### No character literals either

A literal of one glyph is a `String` or a single `CodePoint`, as its
context decides. Any other code point is given by number with
`CodePoint'code(n)`, which is checked at compile time when `n` is a
constant. The single quote is not a delimiter at all; it is only the
attribute tick.

```brava
letter: CodePoint = "A"
word: String = "A"                          # a String of one code point
quote: String = """"                        # a String holding one double quote
newline: CodePoint = LineFeed
emoji: CodePoint = CodePoint'code(0x1F600)  # 😀
```

### Multi-line strings use triple quotes

```brava
query: String = """
    SELECT name, score
    FROM students
    WHERE score > 90
    """
```

The indentation of the closing `"""` sets the baseline; that many
leading spaces are stripped from every content line. Line breaks inside
the block are always line feeds, whatever the source file uses; a
program that needs CRLF concatenates `StringOps.CRLF` explicitly.


## Why Brava has no escape sequences

### 1. Backslashes are not special

In a language without escape sequences, a backslash is just a
character. File paths, regular expressions, and data containing
backslashes need no escaping:

```brava
path: String = "C:\Users\Alice\Documents"
pattern: String = "\d+\.\d+"
```

Compare with Java:

```java
String path = "C:\\Users\\Alice\\Documents";
String pattern = "\\d+\\.\\d+";
```

The doubled backslashes in Java are a constant source of errors,
especially in regular expressions where multiple levels of escaping
interact. Brava eliminates the problem by making backslash an ordinary
character.

### 2. Control characters are explicit

`"line one" & LineFeed & "line two"` is more verbose than
`"line one\nline two"`, but the control character is visible — it has a
name, it stands out from the surrounding text, and there is no ambiguity
about what it is. In C-family strings, `\n` can be missed when scanning a
long string literal. The named member `LineFeed` is harder to overlook.
Because a literal cannot hold an invisible tab or control character
either, what looks like a space in the source is a space in the string.

### 3. One rule, no exceptions

There is no need to learn which sequences are valid (`\n`, `\t`, `\\`,
`\"`, `\0`, `\r`, `\a`, `\b`, `\f`, `\v`, `\x41`, `\u0041`,
`\U00000041`, `\077`...) and which are not. There are no differences
between languages in which escapes are supported. There is no
"unknown escape sequence" warning. The rule is: what you see between
the quotes is what you get, except that a double quote inside a string
is written twice (`""`) to distinguish it from the closing delimiter.

### 4. Ada precedent

Ada has operated without escape sequences for over 40 years, including
in systems where string handling is critical (avionics, railway
signalling, medical devices). The approach is proven in production at
scale.


## What changes in practice

### The first day: `"\n"` doesn't work

This is the most common surprise. You will type `"\n"` out of habit,
and the string will contain a literal backslash and n. The fix is:

```brava
message: String = "first line" & LineFeed & "second line"
```

To print several lines, calling `Io.print_line` once per line is often
simpler still. After a few days, the habit shifts and the named code
points become natural.

### Windows paths just work

If you work with file paths on Windows, you will appreciate that
`"C:\Users\Alice"` is a valid string with no doubling required. This
is a genuine quality-of-life improvement over C-family languages.

### Triple-quoted strings for blocks of text

For multi-line text, triple quotes are cleaner than concatenation with
`LineFeed`:

```brava
html: String = """
    <html>
    <body>
        <h1>Hello</h1>
    </body>
    </html>
    """
```


## Summary

| Language | Escape sequences | Literal quote | Raw string form |
|----------|-----------------|---------------|-----------------|
| C/C++ | `\n`, `\t`, `\\`, `\"`, ... | `\"` | no (C), `R"(...)"` (C++) |
| Java | `\n`, `\t`, `\\`, `\"`, ... | `\"` | no (text blocks since 13) |
| Python | `\n`, `\t`, `\\`, `\"`, ... | `\"` | `r"..."` |
| Rust | `\n`, `\t`, `\\`, `\"`, ... | `\"` | `r"..."`, `r#"..."#` |
| Ada | none | `""` | N/A |
| Brava | none | `""` | N/A (not needed) |

Brava follows Ada in treating strings as literal text with no escape
processing. The trade-off is that control characters require named
code points and concatenation, which is more verbose than `\n`. The
benefit is that backslashes, file paths, and regular expressions
need no special treatment — what you type between the quotes is what
you get.
