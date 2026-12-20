"""Ledger row 9 (docs/tightness.md): which spec rules have no fixture.

Reads rule ids from the `<!-- R-xx-yyy-n, class -->` markers in docs/spec/*.md and the fixture
directories verification/tests/*/<chapter>/<rule id>/. Prints counts and writes the uncovered list to
the path given as the first argument (default: stdout). Exits 1 when the uncovered count
exceeds the recorded ceiling. Read-only; no compiler is run.
"""
import re, sys, pathlib
# Lower this ceiling when previously uncovered rules gain fixture directories.
MAX_UNCOVERED = 173

root = pathlib.Path(__file__).resolve().parent.parent
rule_re = re.compile(r'<!--\s*(R-[0-9A-Za-z_]+(?:-[0-9A-Za-z_]+)*-\d+)\s*,\s*([A-Za-z_]+)')
rules = {}
for f in sorted((root / 'docs' / 'spec').glob('*.md')) + sorted((root / 'docs' / 'spec' / 'library').glob('*.md')):
    for m in rule_re.finditer(f.read_text(encoding='utf-8', errors='replace')):
        rules.setdefault(m.group(1), (m.group(2), f.name))
fixtures = set()
for d in (root / 'verification' / 'tests').rglob('R-*'):
    if d.is_dir():
        fixtures.add(d.name)
missing = sorted(r for r in rules if r not in fixtures)
by_class = {}
for r in rules:
    c = rules[r][0]
    t = by_class.setdefault(c, [0, 0])
    t[0] += 1
    t[1] += (r in fixtures)
out = [f'rules in spec: {len(rules)}; with a fixture directory: {len(rules) - len(missing)}; without: {len(missing)}']
for c, (n, k) in sorted(by_class.items()):
    out.append(f'  class {c}: {k}/{n} covered')
out.append('')
out += [f'{r}\t{rules[r][0]}\t{rules[r][1]}' for r in missing]
text = '\n'.join(out)
if len(sys.argv) > 1:
    pathlib.Path(sys.argv[1]).write_text(text + '\n', encoding='utf-8')
    print('\n'.join(out[:8]))
else:
    print(text)

if len(missing) > MAX_UNCOVERED:
    print(f"rule coverage regressed: {len(missing)} without fixtures, ceiling {MAX_UNCOVERED}", file=sys.stderr)
    sys.exit(1)
