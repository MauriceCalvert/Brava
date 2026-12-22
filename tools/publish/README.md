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

`build.py` copies the canonical Markdown and Brava sources into
`tools/publish/source/_imported/` immediately before each build, so the
site stays in sync with the docs without anything checked into the
publish tree:

- the single pages `docs/tldr.md`, `claims.md`, `tightness.md`,
  `style.md` and `engineering_laws.md`;
- `docs/rationale/*.md`, `docs/spec/*.md` and `docs/spec/library/*.md`;
- the ray tracer's browser page, `examples/raytracer/wasm/web/`, copied whole to `raytracer-wasm/` of the built site;
- every `.md` and `.brava` under `examples/`, package folders included.

A `.brava` file without a sibling `.md` gets a small wrapper page that
renders the source via Pygments, and a program's main page ends with
links to its other sources (manifest and packages). A relative link to
a file the site carries points at that page; any other relative link
points at the file in the public repository on GitHub. Sphinx runs with
`-W`, so a link the builder cannot resolve fails the build.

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
