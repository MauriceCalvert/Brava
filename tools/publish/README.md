# Brava publish

Static documentation site of the public repository. Built with Sphinx +
Furo + myst-parser, with the Brava Pygments lexer registered for syntax
highlighting.

## Build

```
python -m venv .venv
.venv\Scripts\pip install -r tools/publish/requirements.txt
python tools/publish/build.py
```

Output lands in `tools/publish/build/html/`. Open
`tools/publish/build/html/index.html` to preview.

## What it publishes

`build.py` copies the canonical Markdown out of the repo into
`tools/publish/source/_imported/` immediately before each build, so the
site stays in sync with the docs without anything checked into the
publish tree. Sources copied:

- `docs/tldr.md`
- `docs/rationale/*.md`
- `docs/spec/*.md`
- `lib/*.md` and `lib/*.brava`
- `examples/**/*.md` and `examples/**/*.brava`

For `.brava` files without a sibling `.md`, `build.py` generates a
small wrapper page that renders the source via Pygments.

## Deploy

The site is served by GitHub Pages at
<https://mauricecalvert.github.io/Brava/>, from the `gh-pages` branch of
the public repository. Build it from the public export, never from this
tree, so only exported text reaches the site: export with
`tools/export/export.py --out DIR`, run `build.py` inside `DIR`, and
commit the contents of `DIR/tools/publish/build/html/`, plus an empty
`.nojekyll` file, as the `gh-pages` branch.

## Pygments lexer

The lexer at `tools/pygments/brava_lexer.py` is loaded by `conf.py`
through `sys.path` insertion — no `pip install` required.
