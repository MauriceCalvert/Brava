"""Sphinx configuration for the Brava documentation site."""

import pathlib
import sys

HERE = pathlib.Path(__file__).resolve().parent
ROOT = HERE.parents[2]

sys.path.insert(0, str(ROOT / "tools" / "pygments"))
sys.path.insert(0, str(HERE / "_ext"))

from brava_lexer import BravaLexer  # noqa: E402
from sphinx.highlighting import lexers  # noqa: E402

lexers["brava"] = BravaLexer()

project = "Brava"
author = "Maurice Calvert"
copyright = "2026, Maurice Calvert"

extensions = [
    "myst_parser",
    "sphinx.ext.autosectionlabel",
]

myst_enable_extensions = [
    "colon_fence",
    "deflist",
    "attrs_inline",
    "linkify",
]

# Auto-emit a Sphinx label for every section heading. Prefixing with
# the document path keeps labels unique across the project — refs look
# like {ref}`_imported/spec/03_strings:3 strings`.
autosectionlabel_prefix_document = True
autosectionlabel_maxdepth = 3

# Generate stable HTML anchors for headings, so plain Markdown
# cross-document links work too: [Strings](spec/03_strings.md#3-strings).
# Anchors are slugified from the heading text up to this depth.
myst_heading_anchors = 4

source_suffix = {
    ".md": "markdown",
    ".rst": "restructuredtext",
}

master_doc = "index"
# README.md files here are folder notes (the public export writes one in
# every folder), not pages of the site.
exclude_patterns = ["_build", "Thumbs.db", ".DS_Store", "README.md", "_ext", "_static"]

highlight_language = "brava"
# pygments_style is left to Furo — it picks complementary light and
# dark Pygments stylesheets and swaps them via the data-theme toggle.
# Setting it explicitly (e.g. to "default") strips the dark-mode swap
# and leaves code blocks on a near-white background in both themes.

html_theme = "furo"
html_title = "Brava"
html_static_path = ["_static"]
html_css_files = ["custom.css"]

html_theme_options = {
    "sidebar_hide_name": False,
    "navigation_with_keys": True,
}

suppress_warnings = [
    "myst.header",
    "toc.not_readable",
]

# Treat unresolved references as build failures (`nitpicky = True`)
# and turn every warning into an error. Combined with the lifted
# `myst.xref_missing` suppression above, this means a renamed section
# or a typo in a `:ref:` target breaks the build instead of slipping
# silently into a 404.
nitpicky = True
