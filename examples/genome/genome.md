# genome.brava — Smith-Waterman Sequence Alignment

## What this example is

A Smith-Waterman local sequence alignment implementation for DNA. Given two nucleotide sequences, the algorithm finds the highest-scoring local alignment — the best matching subsequences allowing for mismatches and gaps. The output is a visual alignment showing matches, mismatches, and gaps.


## Why this example exists

This is the feature obligation example for **union types in a computational context**. Each cell in the scoring matrix records how it was reached via a union type (variants `MatchCell`, `GapQuery`, `GapReference`, `Origin`), and the traceback walks these cells exhaustively.

The example also demonstrates heavy pure computation on biological data: a 2D scoring matrix built with mutable fill, traceback as pure recursion, and nucleotides as a glyph enumeration with a substitution function.


## Structure

| Section | Name | Pure? | Purpose |
|---------|------|-------|---------|
| 1 | `NucleotideTypes` | Yes (package, `NucleotideTypes/`) | A/C/G/T glyph enumeration, scoring params, substitution, parsing |
| 2 | `AlignmentTypes` | Yes (package, `AlignmentTypes/`) | Cell union type, AlignedPair union type, Alignment result, printer |
| 3 | `SmithWaterman` | Yes (package, `SmithWaterman/`) | Dynamic programming: matrix fill, traceback |
| 4 | `main` | No (function, `genome.brava`) | Align two DNA sequences, print visual alignment |

Each package is a directory beside the program file (§12.6).


## brava features demonstrated

### Union type for scoring matrix cells (S5)

```
type Cell is
    (MatchCell(score: Score, row: Index, col: Index),
     GapQuery(score: Score, row: Index, col: Index),
     GapReference(score: Score, row: Index, col: Index),
     Origin)
```

Each cell variant records how it was reached. During traceback, the `case` on `Cell` determines the next step: diagonal (match), up (gap in query), left (gap in reference), or stop (origin).

### Union type for alignment pairs (S5)

```
type AlignedPair is
    (Aligned(query: Nucleotide, reference: Nucleotide),
     QueryGap(reference: Nucleotide),
     ReferenceGap(query: Nucleotide))
```

The alignment result is a list of `AlignedPair` values. Display formatting uses exhaustive case to render each pair as characters, `|` for matches, `.` for mismatches, and `-` for gaps.

### Glyph enumeration for nucleotides (§2.5.1)

```
type Nucleotide is ("A", "C", "G", "T")
```

Each member is its own one-character glyph. A quoted literal is typed by context, so `QUERY: List(Nucleotide) = "ACGTGCTAGCTAGCTAG"` is a list of members with no parsing, and `return "A"` in a function returning `Nucleotide` is the member. A member formats as its glyph (`f"{n}"`). Text read at run time goes through `parse_sequence`, a `case` over `CodePoint` that accepts both cases. The substitution function is a pure function on two `Nucleotide` values and scoring parameters.

### 2D matrix fill by rebinding (§0.3.1)

The scoring matrix is built row by row by rebinding locals (`row = append(row, cell)`); lists are 1-based, so the cell for prefix lengths `(i, j)` is `matrix[i + 1][j + 1]`. Each cell's score is the maximum of: diagonal + substitution, above + gap penalty, left + gap penalty, or zero (Smith-Waterman floor). The matrix is read-only after construction.

### Pure traceback

The traceback walks from the highest-scoring cell back to an `Origin` cell, collecting `Aligned_pair` values. The path is reversed at the end with a descending loop (`for k in 1..n step -1`). No mutation of the matrix — just reads from it.

### Exhaustive case in gap penalty (§10)

```
case prev is
    when GapQuery
        return params.gap_extend
    when GapReference
        return params.gap_extend
    when MatchCell
        return params.gap_open
    when Origin
        return params.gap_open
end case
```

Gap penalties differ for opening vs. extending. The cell type determines which penalty applies.


## The algorithm

Smith-Waterman is a dynamic programming algorithm for local sequence alignment:

1. Build an (m+1) x (n+1) scoring matrix, where m and n are the sequence lengths.
2. Fill each cell with the maximum of four values:
   - Diagonal + substitution score (match or mismatch)
   - Above + gap penalty (gap in query)
   - Left + gap penalty (gap in reference)
   - Zero (Smith-Waterman floor — prevents negative scores)
3. Find the cell with the highest score.
4. Trace back from that cell to an origin, collecting the alignment.

The algorithm is O(mn) in time and space. For genomic-scale alignments, SIMD-accelerated implementations exist, but the algorithm itself is the same.

## Expected output

The example checker in CI links and runs the program and compares its
stdout with this block.

```
=== Smith-Waterman local alignment ===

Example 1 - long query against a longer reference:
  query     : ACGTGCTAGCTAGCTAG
  reference : TTTACGTGCTTGCTAGCTAGAAA

  Query: ACGTGCTAGCTAGCTAG
         |||||||.|||||||||
  Ref:   ACGTGCTTGCTAGCTAG
  Score: 31  Query[1..17]  Ref[4..20]

Example 2 - short sequences with a gap:
  query     : AGTACGCA
  reference : tatgc

  Query: TACGC
         ||.||
  Ref:   TATGC
  Score: 7  Query[3..7]  Ref[1..5]
```
