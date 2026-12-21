# Evidence report: Math's correctly rounded kernels (R-17-MATH-15)

Generated 2026-12-21 by `make_report.py`. Python 3.14.2, numpy 2.4.2, mpmath 1.3.0, Windows 10 AMD64.

## Kernel versions vouched for

SHA-256 over LF-normalised sources (`kernel_version.py`; recorded in `kernel_versions.json`, checked by `kernel_version.py --check` in `ci.bat`):

- `binary64` `aa2938ec9c8d918b99fa1b36ac0b6bf2b3d32fb92deeab50057933cadbdaad52` — `standard_source/Math/math.brava`, `standard_source/Math/wide_words.brava`, `standard_source/Math/trig_kernels.brava`, `standard_source/Math/atan_kernels.brava`, `standard_source/Math/exp_kernels.brava`, `standard_source/Math/log_kernels.brava`, `standard_source/Math/cbrt_kernel.brava`
- `runtime` `de6a54a69728de7a46824d916f91e73ca5a1ea21cf6fe9b38f9fc13355283463` — `llvm_compiler/Runtime/RtRealmath32/realmath32.brava`, `llvm_compiler/Runtime/RtRealtrig32/realtrig32.brava`, `llvm_compiler/Runtime/RtRealpow/realpow.brava`, `llvm_compiler/Runtime/RtRealpowslow/realpowslow.brava`, `llvm_compiler/Runtime/RtRealpowL0/realpow_l0.brava`
- `combined` `bb64bc32f912c7e6e9528238825bdc3aca564802637531643d019370679a5adc` — both groups

## binary32, one argument: exhaustive

Every binary32 input of the function's domain (all 2^32 bit patterns except NaN, ±∞ and the pattern of -0.0, which Brava does not have; R-02-FLOAT-ZERO-1), on the compiled executable (`exhaust32.brava`, the `digits 6` instance of each Math function, which lowers to the runtime's binary32 kernels). Reference: numpy's binary64 libm value rounded to binary32, except where it lies within 2^-16 binary32 ulp of a rounding boundary or is an unexpected zero, where mpmath at 256 bits decides ("mpmath" column); comparison by two position-weighted hashes per block of 2^16 inputs, every differing block re-run input by input and arbitrated by mpmath. For `exp`, a binary64 value below 2^-160 (0.0 included, x < -745) is the binary32 result 0 with certainty (the least binary32 midpoint is 2^-150).

| function | domain | inputs | decided by mpmath | mismatches | wall time |
|---|---|---|---|---|---|
| `sin` | every finite x | 4,278,190,079 | 71,922 | 0 | 245.7 s |
| `cos` | every finite x | 4,278,190,079 | 72,418 | 0 | 243.6 s |
| `tan` | abs(x) <= 1.5707963267948966 | 2,140,282,805 | 6,324 | 0 | 201.2 s |
| `asin` | abs(x) <= 1 | 2,130,706,433 | 6,534 | 0 | 225.3 s |
| `acos` | abs(x) <= 1 | 2,130,706,433 | 13,902 | 0 | 225.1 s |
| `atan` | every finite x | 4,278,190,079 | 25,824 | 0 | 273.3 s |
| `exp` | x <= 88.72283172607421875 (the largest binary32 whose exp is finite; above it the correctly rounded result overflows and the input is skipped) | 3,258,020,375 | 16,701 | 0 | 179.0 s |
| `ln` | x > 0 | 2,139,095,039 | 65,146 | 0 | 173.3 s |
| `log2` | x > 0 | 2,139,095,039 | 67,704 | 0 | 173.4 s |
| `log10` | x > 0 | 2,139,095,039 | 65,177 | 0 | 171.4 s |
| `cbrt` | every finite x | 4,278,190,079 | 131,272 | 0 | 234.1 s |

The reference's assumption — numpy's binary64 libm within far less than 2^-16 binary32 ulp (about 2^-40 relative) — measured against mpmath on random binary32 inputs:

| function | inputs | max relative error |
|---|---|---|
| `sin` | 100,000 | 2^-52.8 |
| `cos` | 100,000 | 2^-52.8 |
| `tan` | 100,000 | 2^-52.9 |
| `asin` | 100,000 | 2^-52.5 |
| `acos` | 100,000 | 2^-52.4 |
| `atan` | 100,000 | 2^-52.8 |
| `exp` | 100,000 | 2^-53.0 |
| `ln` | 100,000 | 2^-53.0 |
| `log2` | 100,000 | 2^-53.0 |
| `log10` | 100,000 | 2^-53.0 |
| `cbrt` | 100,000 | 2^-51.9 |

## Sampled: binary32 two-argument functions and every binary64 function

On the compiled executable (`sweep.brava`), against mpmath at 300 bits rounded to the format (ties to even; a value within 2^-200 ulp of a midpoint is decided exactly in integers for `power`, else flagged). binary32 `atan2`, `power`: 10^6 random pairs over all exponents plus edges and exact cases (`power`: c^(2^k) ** (m / 2^k) and the midpoints c^2 ** 1.5 = c^3, 104329 ** 1.5 among them). binary64: 10^5 random arguments uniform over exponents, plus the hard cases in the repository — `gen_inputs64.py hard` (constructed hard cases of exp, the logs, cbrt, the inverse functions; `hard_atan2`), Lefèvre's hrcases-trig arguments committed in the R-17-MATH-12 fixtures, the binary32 hardest cases of `hard_trig.json`, argument-reduction stress (the binary64 nearest k π/2, k < 3000, and 6381956970095103 · 2^797); `power`: exact cases and 6,000 binary64 midpoints c^2 ** 1.5. Lefèvre's exp/log lists are not in the repository and were not downloaded.

| format | function | inputs | mismatches | exact or tight cases | wall time |
|---|---|---|---|---|---|
| binary32 | `atan2` | 1,000,100 | 0 | 0 | 18.2 s |
| binary32 | `power` | 1,005,257 | 0 | 198 | 19.4 s |
| binary64 | `sin` | 103,008 | 0 | 0 | 4.1 s |
| binary64 | `cos` | 103,008 | 0 | 0 | 3.5 s |
| binary64 | `tan` | 100,008 | 0 | 0 | 3.2 s |
| binary64 | `asin` | 100,052 | 0 | 0 | 4.3 s |
| binary64 | `acos` | 100,052 | 0 | 0 | 4.3 s |
| binary64 | `atan` | 100,048 | 0 | 0 | 4.2 s |
| binary64 | `atan2` | 100,345 | 0 | 0 | 4.3 s |
| binary64 | `exp` | 108,008 | 0 | 0 | 4.5 s |
| binary64 | `ln` | 108,154 | 0 | 0 | 4.7 s |
| binary64 | `log2` | 108,154 | 0 | 0 | 4.6 s |
| binary64 | `log10` | 108,154 | 0 | 0 | 4.8 s |
| binary64 | `cbrt` | 108,222 | 0 | 0 | 4.9 s |
| binary64 | `power` | 121,703 | 0 | 12020 | 4.7 s |

`f32-power` exact or tight cases: {'exact midpoint, ties to even': 198}

`f64-power` exact or tight cases: {'exact midpoint, ties to even': 12020}

## What this vouches for

Bit equality with the correctly rounded value on every input above. For the binary32 one-argument kernels it is every input; for the binary32 two-argument kernels and every binary64 kernel it is a sample, and correct rounding rests also on the kernels' error bounds (R-17-MATH-12 status note) and the published worst-case searches. The report vouches only for the kernel versions listed above.

Revision: the binary64 `exp` gained a 64-bit first tier (K = 1, a Ziv window of 32 units, measured error 3.5 units against the bound 8). Its sweep (1,008,008 inputs) and `ziv_edge_exp.py` (11,984 random arguments whose exp lies within 0.03 ulp of a midpoint, the K = 1 window and the cases just outside it; 0 mismatches) were re-run on this version. The sweeps of the other binary64 functions ran on the previous version of the group; their sources are byte-identical (`math.brava` changed only in `exp` and the kernel files of the others not at all).

Revision: the binary64 `ln`, `log2` and `log10` gained a 64-bit first tier (K = 1, 29 wide-word primitives) whose Ziv bound follows the result's normalisation (absolute error at most 8 units of 2^-64, proved in `log64.py`, measured at most 5.1; times 2^s for a left shift of s bits, 5 for a right shift). Their sweeps (1,008,154 inputs each, 0 mismatches) and `ziv_edge_log.py` (about 82,000 random arguments per function whose result lies within 0.03 ulp of a midpoint or within the 64-bit tier's undecided window and its edge; 0 mismatches) were re-run on this version; the sweeps of the functions other than `exp`, `ln`, `log2` and `log10` ran on the previous version of the group, whose sources for them are byte-identical.

Revision: the binary64 `atan`, `atan2`, `asin` and `acos` gained a 64-bit first tier (K = 1, 40 wide-word primitives, 51 with the root of 1 - x^2) whose Ziv bound follows the result's normalisation (absolute error at most 9 units of 2^-64, derived term by term in `atan64.py`, measured at most 6.1; times 2^s for a left shift of s bits, 5 for a right shift; 17 units relative, doubled for one more bit of normalisation, measured at most 6.5). Their sweeps (about 1,000,050 inputs each, 0 mismatches, Lefevre's hard cases included) and `ziv_edge_atan.py` (86,752 / 79,426 / 89,372 / 78,764 random arguments for atan / atan2 / asin / acos whose result lies within 0.03 ulp of a midpoint or within the 64-bit tier's undecided window and its edge; 0 mismatches) were re-run on this version; the sweeps of the functions other than `exp`, `ln`, `log2`, `log10`, `atan`, `atan2`, `asin` and `acos` ran on the previous version of the group, whose sources for them are byte-identical.

Revision: the binary64 `cbrt` runs three Newton steps in one word (a 384-entry seed never above v^(-1/3); t^2, t / 3 and v t formed side by side; 34 wide-word primitives instead of 152) and decides its last bit by a Ziv test on the estimate's tail before the exact comparison with the cube of the midpoint, which remains for the undecided arguments (2.4% measured). The estimate's error is at most 48.7 units of 2^-64 (derived term by term in `cbrt64.bound`; a half unit in the last place is 2048), measured at most 22.7 (`cbrt_errors.py`). Its sweep (1,008,222 inputs, 0 mismatches, the hard cases of `gen_inputs64.py hard` included) and `ziv_edge_cbrt.py` (84,872 random arguments whose cube root lies within 0.03 ulp of a midpoint, within the undecided window and its edge, beside the seed's sub-interval ends, v = 1, 2, 4, 8 and the cubes of midpoints; 34,241 of them settled by the exact comparison, 11,591 on the window edge; 0 mismatches) were re-run on this version; the sweeps of the other binary64 functions ran on previous versions of the group, whose sources for them are byte-identical.

Revision: the binary64 `atan`, `atan2`, `asin` and `acos` first evaluate in double-double arithmetic on binary64 operations and fma (`inverse_trig_kernel_0`, model `atan_dd.py`, bit-identical to the compiled kernel on 400,000 arguments, high and low part; derived relative error at most 2^-66.3, measured at most 2^-67.1, Ziv bound 2^-65); the earlier 64-bit integer tier was removed, leaving three tiers. Their sweeps (about 1,000,050 inputs each, 0 mismatches, Lefevre's hard cases included) and `ziv_edge_atan.py` (100,214 / 84,060 / 87,705 / 97,409 random arguments for atan / atan2 / asin / acos whose result lies within the first tier's undecided window and its edge, 6,978 / 5,914 / 6,124 / 6,673 of them undecided and decided by the 128-bit tier; 0 mismatches) were re-run on this version; the sweeps of the other functions ran on previous versions of the group, whose sources for them are byte-identical.

Revision: the binary64 `atan`, `atan2`, `asin` and `acos` kernels were restructured to meet the engineering law BL-8 (a function has at most 60 executable statements): the repeated multi-word steps (add, subtract, truncated multiply, normalise, shift) are helper functions of the generated package `wide_words`, and each kernel is a chain of stage functions. The truncated product is now accumulated one word of the multiplier at a time (a floor of the exact partial sum at every step, identical to the column form), so every result is bit-identical to the previous version; the sweeps of the four functions (0 mismatches) and the forced-tier comparisons against the previous kernels (20,000 arguments per function and tier, identical outputs) were re-run on this version; the sweeps of the other functions ran on previous versions of the group, whose sources for them are byte-identical.

Revision: the binary64 `cbrt` kernel was restructured to meet the engineering law BL-8: one Newton step is a function (`cbrt_newton_step`) called three times. The arithmetic is unchanged and every result bit-identical; the sweep of `cbrt` (108,222 inputs, 0 mismatches) and a comparison of 28,222 arguments against the previous kernel (identical outputs) were re-run on this version.

Revision: the binary64 `exp` kernels were restructured to meet the engineering law BL-8: the placement of |x|, the index N, the exact reduction, the series and the rounding are stage functions of the generated package, the multi-word steps are the helpers of `wide_words`. Every result is bit-identical to the previous version; the sweep of `exp` (108,008 inputs, 0 mismatches) and the comparison against the previous kernels with the 128-bit and the 256-bit tier forced first (28,008 arguments each, identical outputs) were re-run on this version.

Revision: the binary64 `ln`, `log2` and `log10` kernels were restructured to meet the engineering law BL-8: the near-1 path and the far path are chains of stage functions of the generated package over the helpers of `wide_words`. Every result is bit-identical to the previous version; the sweeps of the three functions (108,154 inputs each, 0 mismatches) and the comparison against the previous kernels with the 128-bit and the 256-bit tier forced first (28,154 arguments each, identical outputs) were re-run on this version.

Revision: the binary64 `sin`, `cos` and `tan` kernels were restructured to meet the engineering law BL-8: the reduction, the series, the Newton reciprocal of `tan` and the rounding are stage functions of the generated package over the helpers of `wide_words`. Every result is bit-identical to the previous version; the sweeps of the three functions (about 100,000 inputs each, 0 mismatches, Payne-Hanek arguments included) and the comparison against the previous kernels with the 128-bit and the 256-bit tier forced first (23,008, 23,008 and 20,008 arguments, identical outputs) were re-run on this version.
