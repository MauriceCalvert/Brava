"""Build the independent-review package for the Featherweight Lean model.

Run from anywhere (review.cmd does it). Writes, under lean/featherweight/review/:

  Review.lean             every Featherweight/*.lean file merged in dependency
                          order, each theorem's proof replaced by `sorry`
  Featherweight_Spec.md   reviewer brief + rationale 27 + the text of every
                          spec rule (R-NN-NAME-N) and ruling (Rnn) the Lean cites
  axioms.txt              `#print axioms` for the core theorems

and fails (exit 1) if the build fails, the stripped file does not compile with
exactly one `sorry` warning per stripped proof, or a core theorem depends on
anything beyond Lean's standard axioms.
"""

import glob
import os
import re
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
PROJ = os.path.dirname(HERE)  # lean/featherweight
REPO = os.path.dirname(os.path.dirname(PROJ))
OUT = os.path.join(PROJ, "review")

RATIONALE = os.path.join(REPO, "docs", "rationale", "27_featherweight_brava.md")
SPEC_GLOB = os.path.join(REPO, "docs", "spec", "*.md")
RULINGS = os.path.join(REPO, "docs/implement/decision_integration_2026_10.md")
BRIEF = os.path.join(HERE, "review_brief.md")

THEOREMS = [
    "Core.t1", "Core.t2", "Core.t3",
    "Core.t1_check", "Core.t2_check", "Core.t3_check",
    "Core.t4", "Core.t4_noAlias", "Core.t4_send",
    "Core.Deloan.t5", "Core.Deloan.deloan_clean", "Core.Deloan.cleanB_sound",
    "Core.t6", "Core.t7", "Core.t1_t7",
]
STANDARD_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def run(cmd, **kw):
    print(">", " ".join(cmd), flush=True)
    return subprocess.run(cmd, cwd=PROJ, text=True, encoding="utf-8",
                          errors="replace", capture_output=True, **kw)


def fail(msg):
    print("FAILED:", msg, file=sys.stderr)
    sys.exit(1)


def read(path):
    with open(path, encoding="utf-8") as f:
        return f.read()


def dependency_order():
    mods = {}
    for f in glob.glob(os.path.join(PROJ, "Featherweight", "*.lean")):
        name = os.path.basename(f)[:-5]
        mods[name] = re.findall(r"^import Featherweight\.(\w+)", read(f), re.M)
    order, seen = [], set()

    def visit(m):
        if m in seen:
            return
        seen.add(m)
        for d in mods[m]:
            visit(d)
        order.append(m)

    root = re.findall(r"^import Featherweight\.(\w+)",
                      read(os.path.join(PROJ, "Featherweight.lean")), re.M)
    for m in root + sorted(mods):
        visit(m)
    return [f"Featherweight/{m}.lean" for m in order]


def strip_one(i, f):
    """Strip one file in its own Lean process (one process loading every
    module's imports in turn runs out of resources part-way through)."""
    part = os.path.join(OUT, "_parts", f"{i:03d}.lean")
    r = subprocess.run(["lake", "env", "lean", "--run", "tools/StripProofs.lean",
                        part, "Featherweight", f],
                       cwd=PROJ, text=True, encoding="utf-8", errors="replace",
                       capture_output=True)
    m = re.search(r"(\d+) proofs replaced by sorry", r.stdout)
    if r.returncode != 0 or not m:
        return f, None, None, r.stdout + r.stderr
    body = read(part)
    imports = re.findall(r"^import (\S+)$", body, re.M)
    body = re.sub(r"\A(import \S+\n)*", "", body)
    return f, int(m.group(1)), (imports, body), ""


def strip(files, jobs):
    from concurrent.futures import ThreadPoolExecutor
    os.makedirs(os.path.join(OUT, "_parts"), exist_ok=True)
    print(f"> stripping {len(files)} files, {jobs} at a time", flush=True)
    # Each process maps Lean's and the project's .olean files; with one per
    # CPU the machine's commit limit can be reached, and Lean then reports
    # "failed to read file" for a toolchain file. Those files are retried
    # with half as many processes, down to one.
    results = [None] * len(files)
    todo = list(range(len(files)))
    while todo:
        with ThreadPoolExecutor(jobs) as pool:
            done = list(pool.map(lambda i: strip_one(i, files[i]), todo))
        again = []
        for i, res in zip(todo, done):
            results[i] = res
            if res[1] is None and "failed to read file" in res[3]:
                again.append(i)
        if not again or jobs == 1:
            break
        jobs = max(1, jobs // 2)
        print(f"> {len(again)} files failed to load (resources); retrying {jobs} at a time", flush=True)
        todo = again
    total, imports, bodies = 0, [], []
    for f, n, parts, err in results:
        if n is None:
            print(err[-4000:], file=sys.stderr)
            fail(f"StripProofs on {f}")
        print(f"  {f}: {n} proofs")
        total += n
        for imp in parts[0]:
            if imp not in imports:
                imports.append(imp)
        bodies.append(parts[1])
    head = "".join(f"import {m}\n" for m in imports)
    with open(os.path.join(OUT, "Review.lean"), "w", encoding="utf-8") as fh:
        fh.write(head + "".join(bodies))
    import shutil
    shutil.rmtree(os.path.join(OUT, "_parts"))
    print(f"{len(files)} files, {total} proofs replaced by sorry -> review/Review.lean")
    return total


def check_stripped(expected):
    r = run(["lake", "env", "lean", "review/Review.lean"])
    out = r.stdout + r.stderr
    with open(os.path.join(OUT, "compile_log.txt"), "w", encoding="utf-8") as fh:
        fh.write(out)
    errors = re.findall(r"^\S+:\d+:\d+: error", out, re.M)
    sorries = len(re.findall(r"declaration uses [`']sorry[`']", out))
    if errors or r.returncode != 0:
        print(out[-4000:], file=sys.stderr)
        fail(f"Review.lean does not compile ({len(errors)} errors)")
    print(f"Review.lean compiles: {sorries} 'sorry' warnings, {expected} proofs stripped")
    if sorries != expected:
        fail(f"sorry warnings ({sorries}) != stripped proofs ({expected})")


def check_axioms():
    probe = os.path.join(OUT, "_axioms.lean")
    with open(probe, "w", encoding="utf-8") as f:
        f.write("import Featherweight\n")
        for t in THEOREMS:
            f.write(f"#print axioms {t}\n")
    r = run(["lake", "env", "lean", probe])
    os.remove(probe)
    out = (r.stdout + r.stderr).strip()
    with open(os.path.join(OUT, "axioms.txt"), "w", encoding="utf-8") as f:
        f.write(out + "\n")
    print(out)
    if r.returncode != 0:
        fail("#print axioms")
    bad = []
    for line in out.splitlines():
        m = re.match(r"'([^']+)' depends on axioms: \[(.*)\]", line)
        if m:
            extra = {a.strip() for a in m.group(2).split(",")} - STANDARD_AXIOMS
            if extra:
                bad.append(f"{m.group(1)}: {sorted(extra)}")
    found = len(re.findall(r"depends on axioms|does not depend on any axioms", out))
    if found != len(THEOREMS):
        fail(f"axioms printed for {found} of {len(THEOREMS)} theorems")
    if bad:
        fail("non-standard axioms: " + "; ".join(bad))


def lean_sources():
    return "\n".join(read(f) for f in glob.glob(os.path.join(PROJ, "Featherweight", "*.lean")))


def spec_rules(src):
    cited = sorted(set(re.findall(r"R-\d\d-[A-Z_]+-\d*\*?", src)))
    exact = {c for c in cited if c[-1].isdigit()}
    prefixes = [c.rstrip("*") for c in cited if not c[-1].isdigit()]
    blocks = {}
    for f in sorted(glob.glob(SPEC_GLOB)) + sorted(glob.glob(os.path.join(REPO, "docs", "spec", "library", "*.md"))):
        lines = read(f).split("\n")
        i = 0
        while i < len(lines):
            m = re.match(r"<!-- (R-\d\d-[A-Z_]+-\d+),", lines[i])
            if not m:
                i += 1
                continue
            j = i + 1
            while j < len(lines) and not lines[j].startswith(("<!-- R-", "#")):
                j += 1
            rel = os.path.relpath(f, REPO).replace("\\", "/")
            blocks[m.group(1)] = (rel, "\n".join(lines[i + 1:j]).strip())
            i = j
    missing = sorted(exact - set(blocks))
    if missing:
        print("warning: cited rules not found in docs/spec:", missing, file=sys.stderr)

    def key(k):
        head, n = k.rsplit("-", 1)
        return head, int(n)

    out = []
    for k in sorted(blocks, key=key):
        if k in exact or any(k.startswith(p) for p in prefixes):
            rel, text = blocks[k]
            out.append(f"### {k}  ({rel})\n\n{text}\n")
    return "\n".join(out)


def rulings(src):
    if not os.path.exists(RULINGS):
        return ""  # the rulings record is not part of every copy of the repository
    cited = sorted(set(re.findall(r"\bR(\d\d)\b", src)), key=int)
    lines = read(RULINGS).split("\n")
    out = []
    for n in cited:
        start = next((i for i, l in enumerate(lines)
                      if re.match(rf"- \*\*R{n} ", l)), None)
        if start is None:
            print(f"warning: ruling R{n} not found", file=sys.stderr)
            continue
        j = start + 1
        while j < len(lines) and lines[j].startswith("  "):
            j += 1
        out.append("\n".join(lines[start:j]))
    return "\n\n".join(out)


def write_spec():
    src = lean_sources()
    rationale = re.sub(r"\A# 27\. Featherweight Brava\s*\n", "", read(RATIONALE))
    text = (read(BRIEF).rstrip() + "\n\n" + rationale.rstrip() + "\n\n---\n\n"
            "# Part 2 — Normative rules the Lean model cites (from docs/spec)\n\n"
            + spec_rules(src) + "\n")
    ruled = rulings(src)
    if ruled:
        text += "\n---\n\n# Part 3 — Rulings the Lean model cites\n\n" + ruled + "\n"
    path = os.path.join(OUT, "Featherweight_Spec.md")
    with open(path, "w", encoding="utf-8") as f:
        f.write(text)
    print(f"wrote {path}")


def main():
    os.makedirs(OUT, exist_ok=True)
    r = run(["lake", "build"])
    if r.returncode != 0:
        print(r.stdout[-4000:], r.stderr[-4000:], file=sys.stderr)
        fail("lake build")
    check_axioms()
    r = run(["lake", "build", "Featherweight.Audit"])
    if r.returncode != 0:
        print((r.stdout + r.stderr)[-4000:], file=sys.stderr)
        fail("axiom audit (Featherweight.Audit)")
    jobs = int(sys.argv[1]) if len(sys.argv) > 1 else (os.cpu_count() or 1)
    n = strip(dependency_order(), jobs)
    check_stripped(n)
    write_spec()
    print("\nOK. Submit review/Featherweight_Spec.md and review/Review.lean together.")


if __name__ == "__main__":
    main()
