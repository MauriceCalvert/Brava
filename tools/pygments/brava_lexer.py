"""Pygments lexer for the Brava programming language.

Mirrors the TextMate grammar shipped with the VS Code extension under
``vscode-brava/`` — same token categories, same keyword lists.

Usage with Sphinx
-----------------

Either install this package (``pip install -e .`` from this directory) so the
``brava`` lexer is auto-discovered via Pygments entry points, or register it
programmatically in your Sphinx ``conf.py``::

    import sys, pathlib
    sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent.parent
                            / 'tools' / 'pygments'))
    from brava_lexer import BravaLexer
    from sphinx.highlighting import lexers
    lexers['brava'] = BravaLexer()

After registration, code blocks render with::

    .. code-block:: brava

       function hello() is
           print_line("hello")
       end hello
"""

from pygments.lexer import RegexLexer, bygroups, include, words
from pygments.token import (
    Comment,
    Keyword,
    Name,
    Number,
    Operator,
    Punctuation,
    String,
    Text,
)

__all__ = ["BravaLexer"]


class BravaLexer(RegexLexer):
    name = "Brava"
    aliases = ["brava"]
    filenames = ["*.brava"]
    mimetypes = ["text/x-brava"]

    _kw_declaration = (
        "package", "gateway", "class", "group", "contract",
        "type", "subtype", "function", "callback",
    )
    _kw_control = (
        "if", "elsif", "else", "case", "when", "while", "for", "in",
        "step", "exit", "next", "end", "return", "yield", "from",
        "try", "panic", "assert", "with", "spawn", "select",
        "timeout", "respond", "use", "do", "loop", "others",
    )
    _kw_op_word = (
        "and", "or", "not", "xor", "implies", "mod",
        "band", "bor", "bxor", "bnot", "shl", "shr",
    )
    _kw_modifier = (
        "public", "private", "internal", "mutable",
        "approximate", "external", "intrinsic",
    )
    _kw_other = ("is", "require", "range", "digits")
    _const_builtin = ("TRUE", "FALSE", "NONE")

    tokens = {
        "root": [
            (r"#@[^\n]*", Comment.Special),  # test-fixture header lines
            (r"#[^\n]*", Comment.Single),    # R-01-COMMENT-1
            (r"--[^\n]*", Comment.Single),   # the older form the scanner still accepts

            # String literals — order matters: triple before single, f before plain.
            # Negative lookahead `(?!")` guards against `""""` (which is a
            # single-line string containing one literal `"` via the `""`
            # embedded-quote rule, NOT an opening triple-quote followed by
            # content); without it the lexer would enter the triple-string
            # state and treat the rest of the file as one big string.
            (r'f"""(?!")', String.Interpol, "fstring-triple"),
            (r'"""(?!")', String.Double, "string-triple"),
            (r'f"', String.Interpol, "fstring"),
            (r'"', String.Double, "string"),

            # Character literal: 'X' or '''' (escaped quote).
            (r"'[^'\n]'|''''", String.Char),

            # Numeric literals — order: hex, binary, float, integer.
            (r"\b0[xX][0-9a-fA-F][0-9a-fA-F_]*\b", Number.Hex),
            (r"\b0[bB][01][01_]*\b", Number.Bin),
            (r"\b[0-9][0-9_]*\.[0-9][0-9_]*([eE][+-]?[0-9]+)?\b", Number.Float),
            (r"\b[0-9][0-9_]*\b", Number.Integer),

            # Built-in constants.
            (words(_const_builtin, suffix=r"\b"), Keyword.Constant),

            # Keywords (in TextMate include order).
            (words(_kw_declaration, suffix=r"\b"), Keyword.Declaration),
            (words(_kw_control,     suffix=r"\b"), Keyword.Reserved),
            (words(_kw_op_word,     suffix=r"\b"), Operator.Word),
            (words(_kw_modifier,    suffix=r"\b"), Keyword.Type),
            (words(_kw_other,       suffix=r"\b"), Keyword),

            # Function call: lowercase identifier immediately followed by '('.
            # The lookahead leaves '(' for the punctuation rule.
            (r"([a-z][a-z0-9_]*)(\s*)(?=\()", bygroups(Name.Function, Text)),

            # Type names (Initial cap then lowercase). Tagged as
            # Name.Builtin rather than Name.Class: in Brava these are
            # references to type names — built-in (`String`, `Count`)
            # or user-defined (`Date`, `Tree_node`) — never the
            # site of a class declaration, which the parser handles
            # via the `class`/`group`/`type` keywords on the previous
            # token. Name.Class would falsely suggest a definition.
            (r"\b[A-Z][a-z][a-z0-9_]*\b", Name.Builtin),

            # SCREAMING_SNAKE constants.
            (r"\b[A-Z][A-Z0-9_]+\b", Name.Constant),

            # Lowercase identifier (catch-all).
            (r"\b[a-z][a-z0-9_]*\b", Name),

            # Multi-character operators first, then single-char punctuation.
            (r"\*\*=|==|/=|<=|>=|\+=|-=|\*=|&=|\?\.|\.\.|\*\*", Operator),
            (r"[+\-*/<>&@?'|=]", Operator),
            (r"[(){}\[\],.:;]", Punctuation),

            (r"[ \t\r\n]+", Text),

            # Catch-all: any character that didn't match above (e.g. em-dash,
            # arrows, non-ASCII punctuation appearing in comments or prose
            # embedded in code samples). Without this, Pygments emits an
            # Error token and Furo renders it as a red error box.
            (r".", Text),
        ],

        # "..."  — line-bounded string with "" as embedded escaped quote.
        "string": [
            (r'""', String.Escape),
            (r'"', String.Double, "#pop"),
            (r"[^\"\n]+", String.Double),
            (r"\n", String.Double, "#pop"),  # tolerate unterminated
        ],

        # """ ... """ — multi-line string, no embedded escape needed.
        "string-triple": [
            (r'"""', String.Double, "#pop"),
            (r'[^"]+', String.Double),
            (r'"', String.Double),
        ],

        # f"..." — line-bounded format string with { } interpolation.
        "fstring": [
            (r'""', String.Escape),
            (r'"', String.Interpol, "#pop"),
            (r"\{", Punctuation, "interpolation"),
            (r"[^\"{\n]+", String.Interpol),
            (r"\n", String.Interpol, "#pop"),
        ],

        # f""" ... """ — multi-line format string with { } interpolation.
        "fstring-triple": [
            (r'"""', String.Interpol, "#pop"),
            (r"\{", Punctuation, "interpolation"),
            (r'[^"{]+', String.Interpol),
            (r'"', String.Interpol),
        ],

        # { expr [: format-spec] } — interpolation body inside an f-string.
        # The closing brace must be matched before falling into root rules
        # (which would treat '}' as ordinary punctuation).
        "interpolation": [
            (r"\}", Punctuation, "#pop"),
            (r":[^}\n]+", String.Interpol),  # format spec — color as interp text
            include("root"),
        ],
    }
