"""Regenerate the rule table in docs/spec/crossref.md from spec markers.

Run from any directory with `python tools/crossref_gen.py` (using the
appropriate path to the script). The language-item tables are retained.
"""
import re
import unicodedata
from pathlib import Path

SPEC_DIR = Path(__file__).resolve().parents[1] / "docs" / "spec"
INDEX = SPEC_DIR / "crossref.md"
RULE_HEADING = "## 3. Rules"
MARKER = re.compile(r"<!--\s*(R-[0-9A-Za-z_]+(?:-[0-9A-Za-z_]+)*-\d+)\s*,\s*([A-Za-z_]+)")
HEADING = re.compile(r"^ {0,3}#{1,6}\s+(.+?)\s*#*\s*$")
FENCE = re.compile(r"^ {0,3}(`{3,}|~{3,})(.*)$")
SECTION = re.compile(r"^§?(\d+[a-z]?(?:\.\d+[a-z]?)*)(?:\s|\.\s|$)")


def spec_files():
    return sorted(SPEC_DIR.glob("*.md")) + sorted((SPEC_DIR / "library").glob("*.md"))


def rule_links():
    links = {}
    for path in spec_files():
        if path == INDEX:
            continue
        relative = path.relative_to(SPEC_DIR).as_posix()
        used_anchors = set()
        fence = ""
        heading = None
        for line in path.read_text(encoding="utf-8").splitlines():
            match = FENCE.match(line)
            if match:
                token, rest = match.groups()
                if not fence:
                    fence = token
                    continue
                if token.startswith(fence) and not rest.strip():
                    fence = ""
                    continue
            if fence:
                continue
            match = HEADING.match(line)
            if match:
                heading = match[1]
                slug = "".join(
                    "-" if char == " " else char
                    for char in heading.lower()
                    if char in " -_" or unicodedata.category(char)[0] in "LMN"
                )
                anchor = slug
                suffix = 1
                while anchor in used_anchors:
                    anchor = f"{slug}-{suffix}"
                    suffix += 1
                used_anchors.add(anchor)
            for match in MARKER.finditer(line):
                rule = match[1]
                if heading is None:
                    raise ValueError(f"{relative}: {rule} has no defining heading")
                section = SECTION.match(heading)
                label = f"§{section[1]}" if section else heading.replace("|", r"\|")
                links[rule] = f"[{relative} {label}]({relative}#{anchor})"
    return links


def regenerate(index):
    header, separator, _ = index.partition(f"\n{RULE_HEADING}\n")
    if not separator:
        raise ValueError(f"crossref.md is missing {RULE_HEADING!r}")
    links = rule_links()
    header = re.sub(r"\+ \d+ rules\.", f"+ {len(links)} rules.", header, count=1)
    rows = [
        "",
        f"Generated from {len(links)} rule markers by `python tools/crossref_gen.py`.",
        "Each rule links to its defining section.",
        "",
        "| Rule | Defined at |",
        "|---|---|",
    ]
    rows.extend(f"| `{rule}` | {links[rule]} |" for rule in sorted(links))
    return header + separator + "\n".join(rows) + "\n"


if __name__ == "__main__":
    index = INDEX.read_text(encoding="utf-8")
    INDEX.write_text(regenerate(index), encoding="utf-8", newline="\n")