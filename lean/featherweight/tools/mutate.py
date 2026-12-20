"""Mutation harness for the Featherweight Lean model (counterchecks step 4).

Each mutant is one textual change to the rules the proofs lean on. It is applied to a SCRATCH copy of
the tree (never the live one), then `lake build` runs; if the build succeeds the fuzzer
(`lake exe featherweight N`) runs. The outcome is one of

  build-broke     the proofs (or definitions) no longer build: a theorem depends on the rule
  example-caught  the library builds up to Examples/Sanity, whose `#guard`s fail
  fuzz-caught     everything builds, the random checks find a counterexample
  survived        everything builds and the fuzzer finds nothing: the rule is untested, a theorem
                  is weaker than intended, or the mutant is equivalent (classify by hand)
  timeout / no-match / ambiguous   harness outcomes (the mutation text was not found exactly once)

Usage (from anywhere):
  python -I tools/mutate.py --scratch D:/projects/Brava-mut [--fuzz 3000] [--timeout 1200]
         [--budget 28800] [--only C1,C2] [--check] [--limit 40]

`--scratch` is a directory this script owns: the pristine copy of lean/featherweight (with a built
`.lake`) lives in `<scratch>/pristine`, each mutant is built in `<scratch>/work` (mirrored from the
pristine copy with robocopy, so a build never has to undo the previous mutant). One `lake` process
at a time. Results are appended to `mutants.jsonl` (resumable: finished ids are skipped) and
`MUTATION_REPORT.md` is rewritten from it. `--check` only reports which mutants match exactly once.
"""

import argparse
import json
import os
import re
import subprocess
import sys
import time

# Lean error lines carry non-cp1252 characters; never let printing kill a run
for _s in (sys.stdout, sys.stderr):
    _s.reconfigure(encoding='utf-8', errors='replace')

HERE = os.path.dirname(os.path.abspath(__file__))
PROJ = os.path.dirname(HERE)  # lean/featherweight
FW = "Featherweight"

# (id, file, [(old, new), ...], description). `old` must occur exactly once in the file.
MUTANTS = [
    ("C01", "Check.lean", [("  | .range n _ _ s _, .range m _ _ _ _ => n == m || n == \"\" || m == \"\" || s.contains m",
                            "  | .range n _ _ s _, .range m _ _ _ _ => true")],
     "fits: any range fits any range"),
    ("C02", "Check.lean", [("          && !(fn.params.any (·.isMutable)) && !envP.ty.hasHandle\n",
                            "          && !(fn.params.any (·.isMutable))\n")],
     "closureFits: a closure environment may hold a handle"),
    ("C03", "Check.lean", [("          && !(fn.params.any (·.isMutable)) && !envP.ty.hasHandle\n",
                            "          && !envP.ty.hasHandle\n")],
     "closureFits: a closure may take a mutable parameter"),
    ("C04", "Check.lean", [("          && valFits envP.ty env && (p.fxTable.get f).fitsFx impure c\n",
                            "          && valFits envP.ty env\n")],
     "closureFits: effects of the closure need not fit its type"),
    ("C05", "Check.lean", [("  killPositions (markDead Γ (deadAtHead Γ body)) (lengthChangedIn body)",
                            "  killPositions Γ (lengthChangedIn body)")],
     "loopHead: a loop-back leaves nothing dead"),
    ("C06", "Check.lean", [("  markDead (loopHead Γ body) (deadAtExit Γ body)",
                            "  loopHead Γ body")],
     "loopExit: an exit leaves nothing dead after the loop"),
    ("C07", "Check.lean", [("loans.eraseDups.length != loans.length then fail", "false then fail")],
     "a variable may be lent twice in one call"),
    ("C08", "Check.lean", [("      pure (some (killPositions Γ lent))", "      pure (some Γ)")],
     "a lent list's positions stay fresh after the call (R51)"),
    ("C09", "Check.lean", [("  | .position a, .position b => a == b", "  | .position _, .position _ => true")],
     "fits: positions of different lists are interchangeable"),
    ("C10", "Check.lean", [("ps == qs && r == s && (!i || j) && c.fitsIn d", "ps == qs && r == s && c.fitsIn d")],
     "fits: an impure function value fits a pure type"),
    ("C11", "Check.lean", [("  | .handle a, .handle b => a == b", "  | .handle _, .handle _ => true")],
     "fits: handles of different classes are interchangeable"),
    ("C12", "Check.lean", [("        if vi.ty.hasPosition then fail s!\"{x}: a position is never lent\"",
                            "        if false then fail s!\"{x}: a position is never lent\"")],
     "a position may be lent"),
    ("C13", "Check.lean", [("  | .record a fa, .record b fb => a == b && fieldsFit fa fb",
                            "  | .record _ fa, .record _ fb => fieldsFit fa fb")],
     "fits: records fit by fields only, not by name"),
    ("E01", "Eval.lean", [("  if saved.stack = 0 then raise .stackExhausted", "  if saved.stack = 1 then raise .stackExhausted")],
     "enterFrame: StackExhausted one call early"),
    ("E02", "Eval.lean", [("  if n ≤ MAX_LENGTH then pure v else raise .allocationFailure",
                           "  if n ≤ MAX_LENGTH + 1 then pure v else raise .allocationFailure")],
     "AllocationFailure threshold off by one"),
    ("E03", "Eval.lean", [("      | some q => releaseUnwind step (p.suppress q) is", "      | some q => releaseUnwind step p is")],
     "releaseUnwind: a release panic during unwinding is not suppressed"),
    ("E04", "Eval.lean", [("      | some q => some <$> releaseUnwind step q is", "      | some q => pure (some q)")],
     "releaseAll: the units after a panicking release are not released"),
    ("E05", "Eval.lean", [("  unless s.live.contains h do\n    stuck s!\"release of handle {h}, which is not live\"",
                           "  unless true do\n    stuck s!\"release of handle {h}, which is not live\"")],
     "releaseId: a dead handle may be released again"),
    ("E06", "Eval.lean", [("      if b == 0 then raise .divisionByZero else pure (.int (a.ediv b))",
                           "      if b == 1 then raise .divisionByZero else pure (.int (a.ediv b))")],
     "integer division: zero divisor not detected"),
    ("E07", "Eval.lean", [("      if lo ≤ n ∧ n ≤ hi ∧ inExcept ex n = false then pure (.int n) else raise .rangeOverflow",
                           "      if lo ≤ n ∧ n ≤ hi then pure (.int n) else raise .rangeOverflow")],
     "range binding ignores the excluded intervals"),
    ("P01", "Proof.lean", [("    unless proven st r do unproven s!\"AssertError: require {repr r} of {f.name} at this call\"",
                            "    unless true do unproven s!\"AssertError: require {repr r} of {f.name} at this call\"")],
     "proof: a callee's require is not proven at the call"),
    ("P02", "Proof.lean", [("        unless provenF fc s.f s.b inv do unproven s!\"AssertError: invariant {repr inv} on loop entry\"",
                            "        unless true do unproven s!\"AssertError: invariant {repr inv} on loop entry\"")],
     "proof: a loop invariant is not checked on entry"),
    ("P03", "Proof.lean", [("        unless provenF fc (s.outerF n).f (s.outerF n).b inv do\n          unproven s!\"AssertError: invariant {repr inv} after an iteration\"",
                            "        unless true do\n          unproven s!\"AssertError: invariant {repr inv} after an iteration\"")],
     "proof: a loop invariant is not preserved-checked"),
    ("P04", "Proof.lean", [("some ⟨f.c - countCoef x f.ts, f.ts⟩", "some ⟨f.c + countCoef x f.ts, f.ts⟩")],
     "growFacts: mis-shifted constant"),
    ("P05", "Proof.lean", [("        | some lo, some hi, some n => decide (1 ≤ lo) && decide (hi ≤ n)",
                            "        | some lo, some hi, some n => decide (0 ≤ lo) && decide (hi ≤ n)")],
     "proof: a subscript may be 0 (lists are 1-based)"),
    ("P06", "Proof.lean", [("        | some lo, some hi, some n => decide (1 ≤ lo) && decide (hi ≤ n)",
                            "        | some lo, some hi, some n => decide (1 ≤ lo) && decide (hi ≤ n + 1)")],
     "proof: a subscript may be count + 1"),
    ("P07", "Proof.lean", [("          if b.itv.has 0 then unproven s!\"DivisionByZero: divisor {b.itv.fmt} may be 0\"\n",
                            "          if false then unproven s!\"DivisionByZero: divisor {b.itv.fmt} may be 0\"\n")],
     "proof: a divisor that may be zero is accepted"),
    ("X01", "Fx.lean", [("  d.any || (!c.any && c.groups.all", "  d.any || (c.groups.all")],
     "fitsIn: a `panics any` clause fits a narrower one"),
    ("X02", "Fx.lean", [("g.ambient || d.groups.contains g", "true")],
     "fitsIn: any panic group fits"),
    ("X03", "Fx.lean", [("g == .stackExhausted || g == .allocationFailure", "g == .stackExhausted")],
     "ambient groups: AllocationFailure not ambient"),
    ("X04", "Fx.lean", [("c.names.all d.names.contains", "true")],
     "fitsIn: payload names need not fit"),
    ("X05", "Fx.lean", [("  | .list vs | .set vs => decide (vs.length ≤ MAX_LENGTH) && Val.fitsList vs",
                         "  | .list vs | .set vs => Val.fitsList vs")],
     "fitsB: lists, strings and sets have unbounded length"),
    ("I01", "Ieee.lean", [("else if n % 2 = 0 then n else n + 1).toNat", "else if n % 2 = 0 then n + 1 else n).toNat"),
                          ],
     "rne: ties round to odd (rne only; IeeeSound's rneI stays)"),
    ("I02", "Ieee.lean", [("  if bits >>> 63 == 0 then m else -m", "  if bits >>> 63 == 0 then -m else m")],
     "fltKey: sign swapped"),
    ("I03", "Ieee.lean", [("else if 1 / 2 < r then n + 1", "else if 1 / 2 ≤ r then n + 1")],
     "rne: tie rounds up"),
]

STANDARD = None


def log(msg):
    print(msg, flush=True)


def read(path):
    with open(path, encoding="utf-8", newline="") as f:
        return f.read()


def write(path, text):
    with open(path, "w", encoding="utf-8", newline="") as f:
        f.write(text)


def kill_tree(proc):
    subprocess.run(["taskkill", "/T", "/F", "/PID", str(proc.pid)], capture_output=True)


def run(cmd, cwd, timeout):
    """Run `cmd`; returns (returncode or None on timeout, combined output)."""
    p = subprocess.Popen(cmd, cwd=cwd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True,
                         encoding="utf-8", errors="replace")
    try:
        out, _ = p.communicate(timeout=timeout)
        return p.returncode, out
    except subprocess.TimeoutExpired:
        kill_tree(p)
        out, _ = p.communicate()
        return None, out


def mirror(src, dst):
    # robocopy exit codes below 8 are success
    r = subprocess.run(["robocopy", src, dst, "/MIR", "/NFL", "/NDL", "/NJH", "/NJS", "/NP", "/MT:8"],
                       capture_output=True)
    if r.returncode >= 8:
        raise SystemExit(f"robocopy failed ({r.returncode})")


def matches(m):
    _, fname, edits, _ = m
    text = read(os.path.join(PROJ, FW, fname))
    counts = [text.count(old) for old, _ in edits]
    return counts


def classify_failure(out):
    errs = [l for l in out.splitlines() if re.search(r"error", l) and ".lean" in l]
    first = errs[0] if errs else (out.strip().splitlines()[-1] if out.strip() else "")
    if re.search(r"Featherweight[/\\](Examples|Sanity)\.lean", first):
        return "example-caught", first[:300]
    return "build-broke", first[:300]


def report(path_jsonl, path_md):
    rows = []
    if os.path.exists(path_jsonl):
        with open(path_jsonl, encoding="utf-8") as f:
            rows = [json.loads(l) for l in f if l.strip()]
    by = {}
    for r in rows:
        by[r["id"]] = r
    lines = ["# Mutation report", "",
             "Generated by `tools/mutate.py`. One textual change per mutant, applied to a scratch copy; "
             "`build-broke` = the proofs/definitions no longer build, `example-caught` = `#guard`s in "
             "`Examples`/`Sanity` fail, `fuzz-caught` = `featherweight N` finds a counterexample, "
             "`survived` = nothing noticed.", ""]
    tally = {}
    for r in by.values():
        tally[r["result"]] = tally.get(r["result"], 0) + 1
    lines.append("Totals: " + ", ".join(f"{k} {v}" for k, v in sorted(tally.items())) + f" (of {len(MUTANTS)} defined).")
    lines += ["", "| id | file | change | result | detail |", "|---|---|---|---|---|"]
    for m in MUTANTS:
        r = by.get(m[0])
        res = r["result"] if r else "not run"
        det = (r.get("detail", "") if r else "").replace("|", "\\|").replace("\n", " ")[:160]
        lines.append(f"| {m[0]} | {m[1]} | {m[3]} | {res} | {det} |")
    surv = [by[m[0]] for m in MUTANTS if m[0] in by and by[m[0]]["result"] == "survived"]
    lines += ["", "## Survivors", ""]
    if not surv:
        lines.append("None.")
    for r in surv:
        note = r.get("diagnosis", "UNCLASSIFIED")
        lines.append(f"- **{r['id']}** ({r['file']}): {r['desc']} — {note}")
    write(path_md, "\n".join(lines) + "\n")


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--scratch", required=True)
    ap.add_argument("--fuzz", type=int, default=3000)
    ap.add_argument("--timeout", type=int, default=1200)
    ap.add_argument("--budget", type=int, default=8 * 3600)
    ap.add_argument("--only", default="")
    ap.add_argument("--limit", type=int, default=1000)
    ap.add_argument("--check", action="store_true")
    ap.add_argument("--report-only", action="store_true")
    a = ap.parse_args()

    results = os.path.join(PROJ, "mutants.jsonl")
    md = os.path.join(PROJ, "MUTATION_REPORT.md")
    if a.report_only:
        report(results, md)
        return 0

    if a.check:
        bad = 0
        for m in MUTANTS:
            c = matches(m)
            ok = all(x == 1 for x in c)
            bad += 0 if ok else 1
            log(f"{m[0]} {m[1]}: {c} {'ok' if ok else 'NO EXACT MATCH'}")
        return 1 if bad else 0

    pristine = os.path.join(a.scratch, "pristine")
    work = os.path.join(a.scratch, "work")
    os.makedirs(a.scratch, exist_ok=True)
    if not os.path.exists(pristine):
        log("copying the tree to the pristine copy and building it once")
        mirror(PROJ, pristine)
    rc, out = run(["lake", "build"], pristine, 3 * a.timeout)
    if rc != 0:
        log("the pristine tree does not build:\n" + out[-2000:])
        return 2
    done = set()
    if os.path.exists(results):
        with open(results, encoding="utf-8") as f:
            done = {json.loads(l)["id"] for l in f if l.strip()}
    only = set(x for x in a.only.split(",") if x)
    start = time.time()
    n = 0
    for m in MUTANTS:
        mid, fname, edits, desc = m
        if mid in done or (only and mid not in only):
            continue
        if n >= a.limit or time.time() - start > a.budget:
            log("budget reached; stopping (resumable)")
            break
        n += 1
        rec = {"id": mid, "file": fname, "desc": desc}
        mirror(pristine, work)
        path = os.path.join(work, FW, fname)
        text = read(path)
        counts = [text.count(old) for old, _ in edits]
        if any(c != 1 for c in counts):
            rec.update(result="no-match" if 0 in counts else "ambiguous", detail=str(counts))
        else:
            for old, new in edits:
                text = text.replace(old, new, 1)
            write(path, text)
            t0 = time.time()
            rc, out = run(["lake", "build"], work, a.timeout)
            if rc is None:
                rec.update(result="timeout", detail=f"build over {a.timeout}s")
            elif rc != 0:
                res, det = classify_failure(out)
                rec.update(result=res, detail=det)
            else:
                rc, out = run(["lake", "exe", "featherweight", str(a.fuzz)], work, a.timeout)
                if rc is None:
                    rec.update(result="timeout", detail="fuzzer timed out")
                elif rc != 0:
                    cx = [l for l in out.splitlines() if "seed" in l or "counterexample" in l]
                    rec.update(result="fuzz-caught", detail=(cx[0] if cx else out.strip().splitlines()[-1])[:300])
                else:
                    rec.update(result="survived", detail=f"{a.fuzz} programs, no counterexample")
            rec["seconds"] = round(time.time() - t0)
        log(f"{mid}: {rec['result']} {rec.get('detail', '')[:100]}")
        with open(results, "a", encoding="utf-8") as f:
            f.write(json.dumps(rec, ensure_ascii=False) + "\n")
        report(results, md)
    report(results, md)
    return 0


if __name__ == "__main__":
    sys.exit(main())
