"""Pin-bypass mutants for the NetEd25519 signing pin (finding #2241).

The source mutants of tools/mutants_ed25519_sign.py are first refused by
check_ed25519_sign.py's statement pins. This script shows the second
layer: it applies each single-line source mutant to a copy of the source
AND to the matching pinned statement in a copy of the checker, so the pin
passes, and requires that the generated Source.lean then fails in Lean
(the model is not the translation of the mutated source). Mutants whose
pinned statement is split across literals in the checker are skipped and
listed. Copies live under SCRATCH; the live tree is never written.

Usage (from lean/featherweight): python tools/ed25519_sign_bypass_mutants.py ROOT SCRATCH
Exit 0 only when every applicable mutant is Lean-rejected and the
unmutated copy checks.
"""
import shutil
import subprocess
import sys
from pathlib import Path

import mutants_ed25519_sign as m

FIELD = "standard_source/Field25519/field_25519.brava"


def run(here, root, scratch, ident, old, new):
    work = scratch / ident
    if work.exists():
        shutil.rmtree(work)
    for rel in (m.P, FIELD):
        (work / rel).parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(root / rel, work / rel)
    shutil.copytree(here, work / "tools", ignore=shutil.ignore_patterns("__pycache__"))
    if old is not None:
        src = (work / m.P).read_text(encoding="utf-8")
        (work / m.P).write_text(src.replace(old, new), encoding="utf-8", newline="")
        chk = (work / "tools" / m.K).read_text(encoding="utf-8")
        (work / "tools" / m.K).write_text(chk.replace(old.strip(), new.strip()), encoding="utf-8", newline="\n")
    out = work / "Source.lean"
    gen = subprocess.run([sys.executable, str(work / "tools" / m.K), str(work), str(out)], capture_output=True,
                         text=True)
    if gen.returncode != 0:
        return "pin-rejected"
    lean = subprocess.run(["lake", "env", "lean", str(out)], cwd=here.parent, capture_output=True, text=True,
                          encoding="utf-8", errors="replace")
    return "lean-rejected" if lean.returncode != 0 or "error" in lean.stdout else "survived"


def main():
    root, scratch = Path(sys.argv[1]).resolve(), Path(sys.argv[2]).resolve()
    here = Path(__file__).resolve().parent
    checker = (here / m.K).read_text(encoding="utf-8")
    source = (root / m.P).read_text(encoding="utf-8")
    base = run(here, root, scratch, "base", None, None)
    print("unmutated", "checks" if base == "survived" else base, flush=True)
    results, skipped = [], []
    for ident, rel, old, new, what, _ in m.MUTANTS:
        if "\n" in old.strip() or checker.count(old.strip()) != 1 or source.count(old) != 1:
            skipped.append(ident)
            continue
        results.append((ident, run(here, root, scratch, ident, old, new), what))
        print(ident, results[-1][1], flush=True)
    for r in results:
        print(" | ".join(r))
    print("skipped (not a single unique pinned statement):", ",".join(skipped))
    sys.exit(0 if base == "survived" and all(r[1] == "lean-rejected" for r in results) else 1)


if __name__ == "__main__":
    main()
