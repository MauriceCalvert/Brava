"""Time one update of a value, by kind of binding, per compiler.

Each case is a program whose loop makes N updates of one value: a local
integer (`local`), a group rebuilt with `from` (`group`), a class updated
through a `mutable` parameter by a template constructor (`class`: a Num
field changed, a List field left as it is), and an element of a List of
integers or of groups (`list_int`, `list_group`). The figure is the best of
the rounds' wall times divided by N, in ns per update; it includes the
process's start, which N makes small.

A variant is "<label>=<root>": <root> is a built checkout (it holds
llvm_compiler/bin/bravac.exe, llvm_compiler/runtime/runtime.obj,
standard_source/). The programs are built at -O3 with --prove=false, as
awfy_time.py builds the ports.

  python update_micro.py --work P:/brava-scratch/micro base=D:/wt/master new=D:/wt/change

Options: --cases name,name (default all), -n N (20000000), --rounds R (3).
Run it on a quiet host and compare variants only within one run.
"""
import argparse, os, subprocess, sys, time

LLVM = r"C:\Program Files\LLVM\bin"

HEAD = '''use Io

type Num is 0..1_000_000_000
type Small is 0..1_000

class Cell is
public
    constructor Cell(items_value: List(Small)) require none is
        count = 0
        items = items_value
    end Cell
    constructor Cell(from old: Cell, count_value: Num) require none is
        count = count_value
    end Cell
    function bump(mutable c: Cell) require none ensure none is
        c = Cell(from c, Num(c.count + 1))
    end bump
    function value(c: Cell) return Num require none ensure none is
        return c.count
    end value
private
    count: Num
    items: List(Small)
end Cell

group Rec is
    aa: Num
    bb: Num
end Rec
'''

# case: (declaration, loop body, printed result)
CASES = {
    "local": ("    nn: Num = 0\n", "        nn = Num(nn + 1)\n", "nn"),
    "group": ("    rr: Rec = Rec(aa = 0, bb = 0)\n", "        rr = Rec(from rr, aa = Num(rr.aa + 1))\n", "rr.aa"),
    "class": ("    mutable cc: Cell = Cell(List(1, 2, 3))\n", "        bump(mutable cc)\n", "value(cc)"),
    "list_int": ("    mutable xs: List(Num) = List(0, 0, 0)\n", "        xs[2] = Num(xs[2] + 1)\n", "xs[2]"),
    "list_group": ("    mutable rs: List(Rec) = List(Rec(aa = 0, bb = 0), Rec(aa = 0, bb = 0))\n",
                   "        rs[2] = Rec(from rs[2], aa = Num(rs[2].aa + 1))\n", "rs[2].aa"),
}


def source(case, n):
    decl, body, result = CASES[case]
    return (HEAD + "\nfunction main() require none ensure none is\n" + decl +
            f"    for i in 1..{n}\n" + body + "    end for\n" +
            f'    Io.print_line(f"{{{result}}}")\nend main\n')


def build(work, label, root, case, n):
    src = os.path.join(work, f"{case}.brava")
    with open(src, "w", newline="\n") as f:
        f.write(source(case, n))
    out = os.path.join(work, f"out-{label}-{case}")
    os.makedirs(out, exist_ok=True)
    cmd = [os.path.join(root, "llvm_compiler", "bin", "bravac.exe"), "-O3", "--prove=false", "--out", out,
           "--opt", os.path.join(LLVM, "opt.exe"), "--llc", os.path.join(LLVM, "llc.exe"), "--link",
           "--linker", os.path.join(LLVM, "lld-link.exe"),
           "--runtime", os.path.join(root, "llvm_compiler", "runtime", "runtime.obj"),
           "--exe", case, "-stdlib", os.path.join(root, "standard_source"), src]
    p = subprocess.run(cmd, capture_output=True, text=True)
    exe = os.path.abspath(os.path.join(out, case + ".exe"))
    if not os.path.exists(exe):
        sys.exit(f"{label} {case}: build failed\n{(p.stdout + p.stderr)[-2000:]}")
    return exe


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--work", required=True)
    ap.add_argument("--cases", default=",".join(CASES))
    ap.add_argument("-n", type=int, default=20_000_000)
    ap.add_argument("--rounds", type=int, default=3)
    ap.add_argument("variants", nargs="+")
    a = ap.parse_args()
    os.makedirs(a.work, exist_ok=True)
    variants = [v.split("=", 1) for v in a.variants]
    cases = a.cases.split(",")
    exes = {(lb, c): build(a.work, lb, root, c, a.n) for lb, root in variants for c in cases}
    best = {k: float("inf") for k in exes}
    outs = {}
    for _ in range(a.rounds):
        for c in cases:
            for lb, _root in variants:
                t = time.perf_counter()
                p = subprocess.run([exes[(lb, c)]], capture_output=True, text=True)
                best[(lb, c)] = min(best[(lb, c)], time.perf_counter() - t)
                outs[(lb, c)] = p.stdout.strip()
    print("case        " + "".join(f"{lb:>12}" for lb, _ in variants) + "   (ns per update)")
    for c in cases:
        row = "".join(f"{best[(lb, c)] * 1e9 / a.n:12.2f}" for lb, _ in variants)
        print(f"{c:12}{row}   out={outs[(variants[0][0], c)]}")


if __name__ == "__main__":
    main()
