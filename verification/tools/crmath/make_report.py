# Writes evidence/report.md from the JSON results of exhaust32.py and
# sweep.py and the versions of kernel_version.py (R-17-MATH-15).
#   python verification/tools/crmath/make_report.py
import json
import platform
import sys
from datetime import date
from pathlib import Path

import mpmath
import numpy

HERE = Path(__file__).resolve().parent
EV = HERE / "evidence"
sys.path.insert(0, str(HERE))
import kernel_version  # noqa: E402

FN32 = ["sin", "cos", "tan", "asin", "acos", "atan", "exp", "ln", "log2", "log10", "cbrt"]
FN64 = ["sin", "cos", "tan", "asin", "acos", "atan", "atan2", "exp", "ln", "log2", "log10", "cbrt", "power"]
DOMAIN = {"tan": "abs(x) <= 1.5707963267948966", "asin": "abs(x) <= 1", "acos": "abs(x) <= 1",
          "exp": "x <= 88.72283172607421875 (the largest binary32 whose exp is finite; above it the "
                 "correctly rounded result overflows and the input is skipped)",
          "ln": "x > 0", "log2": "x > 0", "log10": "x > 0"}


def load(name):
    p = EV / name
    return json.loads(p.read_text(encoding="utf-8")) if p.exists() else None


def main():
    v = kernel_version.versions()
    rec = load("kernel_versions.json")
    L = []
    L.append("# Evidence report: Math's correctly rounded kernels (R-17-MATH-15)")
    L.append("")
    L.append(f"Generated {date.today().isoformat()} by `make_report.py`. Python "
             f"{platform.python_version()}, numpy {numpy.__version__}, mpmath {mpmath.__version__}, "
             f"{platform.system()} {platform.release()} {platform.machine()}.")
    L.append("")
    L.append("## Kernel versions vouched for")
    L.append("")
    L.append("SHA-256 over LF-normalised sources (`kernel_version.py`; recorded in `kernel_versions.json`, "
             "checked by `kernel_version.py --check` in `ci.bat`):")
    L.append("")
    for g in ("binary64", "runtime", "combined"):
        files = ", ".join(f"`{f}`" for f in kernel_version.GROUPS.get(g, [])) or "both groups"
        L.append(f"- `{g}` `{v[g]}` — {files}")
    if rec and rec["versions"] != v:
        L.append("")
        L.append("**WARNING: the sources differ from the recorded versions.**")
    L.append("")
    L.append("## binary32, one argument: exhaustive")
    L.append("")
    L.append("Every binary32 input of the function's domain (all 2^32 bit patterns except NaN, ±∞ and "
             "the pattern of -0.0, which Brava does not have; R-02-FLOAT-ZERO-1), on the compiled "
             "executable (`exhaust32.brava`, the `digits 6` instance of each Math function, which "
             "lowers to the runtime's binary32 kernels). Reference: numpy's binary64 libm value "
             "rounded to binary32, except where it lies within 2^-16 binary32 ulp of a rounding "
             "boundary or is an unexpected zero, where mpmath at 256 bits decides (\"mpmath\" "
             "column); comparison by two position-weighted hashes per block of 2^16 inputs, every "
             "differing block re-run input by input and arbitrated by mpmath. For `exp`, a binary64 "
             "value below 2^-160 (0.0 included, x < -745) is the binary32 result 0 with certainty "
             "(the least binary32 midpoint is 2^-150).")
    L.append("")
    L.append("| function | domain | inputs | decided by mpmath | mismatches | wall time |")
    L.append("|---|---|---|---|---|---|")
    for fn in FN32:
        d = load(f"exhaust32_{fn}.json")
        if not d:
            L.append(f"| `{fn}` | {DOMAIN.get(fn, 'every finite x')} | not run | | | |")
            continue
        miss = len(d["mismatches"]) + len(d["missing_blocks"])
        L.append(f"| `{fn}` | {DOMAIN.get(fn, 'every finite x')} | {d['inputs']:,} | {d['mpmath']:,} | "
                 f"{miss} | {d['wall_seconds']} s |")
    for fn in FN32:
        d = load(f"exhaust32_{fn}.json")
        if d and (d["mismatches"] or d["missing_blocks"] or d["tight"]):
            L.append("")
            L.append(f"`{fn}`: mismatches {d['mismatches']}; missing blocks {d['missing_blocks']}; "
                     f"inputs within 2^-150 ulp of a boundary {d['tight']}")
    s = load("libm_sample.json")
    if s:
        L.append("")
        L.append("The reference's assumption — numpy's binary64 libm within far less than 2^-16 binary32 "
                 "ulp (about 2^-40 relative) — measured against mpmath on random binary32 inputs:")
        L.append("")
        L.append("| function | inputs | max relative error |")
        L.append("|---|---|---|")
        for fn, r in s.items():
            lg = f"2^{r['max_log2']:.1f}" if r["max_log2"] is not None else "0"
            L.append(f"| `{fn}` | {r['n']:,} | {lg} |")
    L.append("")
    L.append("## Sampled: binary32 two-argument functions and every binary64 function")
    L.append("")
    L.append("On the compiled executable (`sweep.brava`), against mpmath at 300 bits rounded to the "
             "format (ties to even; a value within 2^-200 ulp of a midpoint is decided exactly in "
             "integers for `power`, else flagged). binary32 `atan2`, `power`: 10^6 random pairs over "
             "all exponents plus edges and exact cases (`power`: c^(2^k) ** (m / 2^k) and the "
             "midpoints c^2 ** 1.5 = c^3, 104329 ** 1.5 among them). binary64: 10^5 random arguments "
             "uniform over exponents, plus the hard cases in the repository — `gen_inputs64.py hard` "
             "(constructed hard cases of exp, the logs, cbrt, the inverse functions; `hard_atan2`), "
             "Lefèvre's hrcases-trig arguments committed in the R-17-MATH-12 fixtures, the binary32 "
             "hardest cases of `hard_trig.json`, argument-reduction stress (the binary64 nearest "
             "k π/2, k < 3000, and 6381956970095103 · 2^797); `power`: exact cases and 6,000 "
             "binary64 midpoints c^2 ** 1.5. Lefèvre's exp/log lists are not in the repository "
             "and were not downloaded.")
    L.append("")
    L.append("| format | function | inputs | mismatches | exact or tight cases | wall time |")
    L.append("|---|---|---|---|---|---|")
    parts = [("binary32", "f32-atan2"), ("binary32", "f32-power")] + [("binary64", "f64-" + f) for f in FN64]
    for fmt, p in parts:
        d = load(f"sweep_{p}.json")
        fn = p.split("-")[1]
        if not d:
            L.append(f"| {fmt} | `{fn}` | not run | | | |")
            continue
        L.append(f"| {fmt} | `{fn}` | {d['inputs']:,} | {len(d['mismatches']) + d['missing'] + len(d['errors'])} | "
                 f"{sum(d.get('note_counts', {'': len(d['notes'])}).values())} | {d['wall_seconds']} s |")
    for fmt, p in parts:
        d = load(f"sweep_{p}.json")
        if d and (d["mismatches"] or d["missing"] or d["errors"]):
            L.append("")
            L.append(f"`{p}`: mismatches {d['mismatches'][:50]}; missing {d['missing']}; errors {d['errors'][:5]}")
        if d and d["notes"]:
            kinds = d.get("note_counts")
            L.append("")
            L.append(f"`{p}` exact or tight cases: {kinds}")
    L.append("")
    L.append("## What this vouches for")
    L.append("")
    L.append("Bit equality with the correctly rounded value on every input above. For the binary32 "
             "one-argument kernels it is every input; for the binary32 two-argument kernels and every "
             "binary64 kernel it is a sample, and correct rounding rests also on the kernels' error "
             "bounds (R-17-MATH-12 status note) and the published worst-case searches. The report "
             "vouches only for the kernel versions listed above.")
    L.append("")
    L.append("Revision: the binary64 `exp` gained a 64-bit first tier (K = 1, "
             "a Ziv window of 32 units, measured error 3.5 units against the bound 8). Its sweep "
             "(1,008,008 inputs) and `ziv_edge_exp.py` (11,984 random arguments whose exp lies "
             "within 0.03 ulp of a midpoint, the K = 1 window and the cases just outside it; 0 "
             "mismatches) were re-run on this version. The sweeps of the other binary64 functions "
             "ran on the previous version of the group; their sources are byte-identical "
             "(`math.brava` changed only in `exp` and the kernel files of the others not at all).")
    L.append("")
    L.append("Revision: the binary64 `ln`, `log2` and `log10` gained a 64-bit "
             "first tier (K = 1, 29 wide-word primitives) whose Ziv bound follows the result's "
             "normalisation (absolute error at most 8 units of 2^-64, proved in `log64.py`, "
             "measured at most 5.1; times 2^s for a left shift of s bits, 5 for a right shift). "
             "Their sweeps (1,008,154 inputs each, 0 mismatches) and `ziv_edge_log.py` (about "
             "82,000 random arguments per function whose result lies within 0.03 ulp of a "
             "midpoint or within the 64-bit tier's undecided window and its edge; 0 mismatches) "
             "were re-run on this version; the sweeps of the functions other than `exp`, `ln`, "
             "`log2` and `log10` ran on the previous version of the group, whose sources for "
             "them are byte-identical.")
    L.append("")
    L.append("Revision: the binary64 `atan`, `atan2`, `asin` and `acos` gained a "
             "64-bit first tier (K = 1, 40 wide-word primitives, 51 with the root of 1 - x^2) whose "
             "Ziv bound follows the result's normalisation (absolute error at most 9 units of "
             "2^-64, derived term by term in `atan64.py`, measured at most 6.1; times 2^s for a left "
             "shift of s bits, 5 for a right shift; 17 units relative, doubled for one more bit of "
             "normalisation, measured at most 6.5). Their sweeps (about 1,000,050 inputs each, 0 "
             "mismatches, Lefevre's hard cases included) and `ziv_edge_atan.py` (86,752 / 79,426 / "
             "89,372 / 78,764 random arguments for atan / atan2 / asin / acos whose result lies within "
             "0.03 ulp of a midpoint or within the 64-bit tier's undecided window and its edge; 0 "
             "mismatches) were re-run on this version; the sweeps of the functions other than `exp`, "
             "`ln`, `log2`, `log10`, `atan`, `atan2`, `asin` and `acos` ran on the previous version "
             "of the group, whose sources for them are byte-identical.")
    L.append("")
    L.append("Revision: the binary64 `cbrt` runs three Newton steps in one word "
             "(a 384-entry seed never above v^(-1/3); t^2, t / 3 and v t formed side by side; 34 "
             "wide-word primitives instead of 152) and decides its last bit by a Ziv test on the "
             "estimate's tail before the exact comparison with the cube of the midpoint, which "
             "remains for the undecided arguments (2.4% measured). The estimate's error is at most "
             "48.7 units of 2^-64 (derived term by term in `cbrt64.bound`; a half unit in the last "
             "place is 2048), measured at most 22.7 (`cbrt_errors.py`). Its sweep (1,008,222 "
             "inputs, 0 mismatches, the hard cases of `gen_inputs64.py hard` included) and "
             "`ziv_edge_cbrt.py` (84,872 random arguments whose cube root lies within 0.03 ulp of a "
             "midpoint, within the undecided window and its edge, beside the seed's sub-interval "
             "ends, v = 1, 2, 4, 8 and the cubes of midpoints; 34,241 of them settled by the exact "
             "comparison, 11,591 on the window edge; 0 mismatches) were re-run on this version; "
             "the sweeps of the other binary64 functions ran on previous versions of the group, "
             "whose sources for them are byte-identical.")
    L.append("")
    L.append("Revision: the binary64 `atan`, `atan2`, `asin` and `acos` first "
             "evaluate in double-double arithmetic on binary64 operations and fma "
             "(`inverse_trig_kernel_0`, model `atan_dd.py`, bit-identical to the compiled kernel on "
             "400,000 arguments, high and low part; derived relative error at most 2^-66.3, "
             "measured at most 2^-67.1, Ziv bound 2^-65); the earlier 64-bit integer tier was "
             "removed, leaving three tiers. Their sweeps (about 1,000,050 inputs each, 0 mismatches, "
             "Lefevre's hard cases included) and `ziv_edge_atan.py` (100,214 / 84,060 / 87,705 / "
             "97,409 random arguments for atan / atan2 / asin / acos whose result lies within the "
             "first tier's undecided window and its edge, 6,978 / 5,914 / 6,124 / 6,673 of them "
             "undecided and decided by the 128-bit tier; 0 mismatches) were re-run on this "
             "version; the sweeps of the other functions ran on previous versions of the group, "
             "whose sources for them are byte-identical.")
    L.append("")
    L.append("Revision: the binary64 `atan`, `atan2`, `asin` and `acos` kernels were restructured "
             "to meet the engineering law BL-8 (a function has at most 60 executable statements): "
             "the repeated multi-word steps (add, subtract, truncated multiply, normalise, shift) "
             "are helper functions of the generated package `wide_words`, and each kernel is a "
             "chain of stage functions. The truncated product is now accumulated one word of the "
             "multiplier at a time (a floor of the exact partial sum at every step, identical to "
             "the column form), so every result is bit-identical to the previous version; the "
             "sweeps of the four functions (0 mismatches) and the forced-tier comparisons "
             "against the previous kernels (20,000 arguments per function and tier, identical "
             "outputs) were re-run on this version; the sweeps of the other functions ran on "
             "previous versions of the group, whose sources for them are byte-identical.")
    L.append("")
    L.append("Revision: the binary64 `cbrt` kernel was restructured to meet the engineering law "
             "BL-8: one Newton step is a function (`cbrt_newton_step`) called three times. The "
             "arithmetic is unchanged and every result bit-identical; the sweep of `cbrt` "
             "(108,222 inputs, 0 mismatches) and a comparison of 28,222 arguments against the "
             "previous kernel (identical outputs) were re-run on this version.")
    L.append("")
    L.append("Revision: the binary64 `exp` kernels were restructured to meet the engineering law "
             "BL-8: the placement of |x|, the index N, the exact reduction, the series and the "
             "rounding are stage functions of the generated package, the multi-word steps are the "
             "helpers of `wide_words`. Every result is bit-identical to the previous version; the "
             "sweep of `exp` (108,008 inputs, 0 mismatches) and the comparison against the previous "
             "kernels with the 128-bit and the 256-bit tier forced first (28,008 arguments each, "
             "identical outputs) were re-run on this version.")
    L.append("")
    L.append("Revision: the binary64 `ln`, `log2` and `log10` kernels were restructured to meet the "
             "engineering law BL-8: the near-1 path and the far path are chains of stage functions "
             "of the generated package over the helpers of `wide_words`. Every result is "
             "bit-identical to the previous version; the sweeps of the three functions "
             "(108,154 inputs each, 0 mismatches) and the comparison against the previous kernels "
             "with the 128-bit and the 256-bit tier forced first (28,154 arguments each, identical "
             "outputs) were re-run on this version.")
    L.append("")
    L.append("Revision: the binary64 `sin`, `cos` and `tan` kernels were restructured to meet the "
             "engineering law BL-8: the reduction, the series, the Newton reciprocal of `tan` and "
             "the rounding are stage functions of the generated package over the helpers of "
             "`wide_words`. Every result is bit-identical to the previous version; the sweeps of the "
             "three functions (about 100,000 inputs each, 0 mismatches, Payne-Hanek arguments "
             "included) and the comparison against the previous kernels with the 128-bit and the "
             "256-bit tier forced first (23,008, 23,008 and 20,008 arguments, identical outputs) "
             "were re-run on this version.")
    (EV / "report.md").write_text("\n".join(L) + "\n", encoding="utf-8", newline="\n")
    print(f"wrote {EV / 'report.md'}")


if __name__ == "__main__":
    main()
