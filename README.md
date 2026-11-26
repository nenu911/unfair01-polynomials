# Arithmetic-Progression Obstructions and Improved Large-Gap Bounds for the Unfair 0–1 Polynomial Conjecture

Companion Lean 4 / Mathlib formalization, paper source, and numerical verification scripts for:

> **Arithmetic-Progression Obstructions and Improved Large-Gap Bounds for the Unfair 0–1 Polynomial Conjecture**  
> Zhiyu Jiang (2026)

Aligned with `FormalConjectures/Mathoverflow/339137.lean` in [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures).

## Repository Layout

- `Unfair01Structural.lean` — Complete `sorry`-free Lean 4 formalization of all structural results in Sections 2–5.
- `Unfair01Probabilistic.lean` — Complete `sorry`-free Lean 4 formalization of the bidirectional equivalence between the polynomial formulation (MathOverflow 339137) and the probabilistic formulation (Green's Open Problem 28).
- `AxiomAudit.lean` — `#print axioms` verification script for every main theorem.
- `scripts/verify_theorems.py` — Independent Python check for the degree `1 ≤ n ≤ 12` coverage statistics and concrete large-gap examples.
- `paper/unfair_01_polynomials_paper.tex` & `.pdf` — Manuscript LaTeX source and compiled PDF.
- `.github/workflows/verify.yml` — Continuous integration workflow running `lake --wfail build` (warnings are errors), a `sorry`/`admit` scan, `AxiomAudit.lean`, and `verify_theorems.py`.

## Theorem-to-Lean Mapping

| Paper Result | Lean 4 Declaration | Module |
|---|---|---|
| Lemma 2.1 (Factoring out $x^t$) | `Unfair01Structural.isFair_X_pow_mul` | `Unfair01Structural.lean` |
| Lemma 2.2 (Basic coefficient bounds) | `Unfair01Structural.coeff_bounds_of_factorization` | `Unfair01Structural.lean` |
| Lemma 2.3 (First non-integer index) | `Unfair01Structural.exists_first_double_pair` | `Unfair01Structural.lean` |
| Lemma 2.4 (Reciprocal symmetry) | `Unfair01Structural.reverse_factorization` | `Unfair01Structural.lean` |
| Theorem 3.1 (First double-pair 3-AP obstruction) | `Unfair01Structural.exists_three_ap_of_unfair` | `Unfair01Structural.lean` |
| Corollary 3.2 (3-AP-free punctured supports) | `Unfair01Structural.fair_of_threeAPFree_punctured` | `Unfair01Structural.lean` |
| Proposition 4.1 (Factors of degree $\le 4$) | `Unfair01Structural.fair_of_natDegree_le_four` | `Unfair01Structural.lean` |
| Corollary 4.2 (Degree $\le 9$ unconditionally fair) | `Unfair01Structural.fair_of_natDegree_le_nine` | `Unfair01Structural.lean` |
| Theorem 5.1 (Large-gap tail reduction) | `Unfair01Structural.large_gap_tail_reduction` | `Unfair01Structural.lean` |
| Corollary 5.2 (Unconditional large-gap bound) | `Unfair01Structural.large_gap_unconditional` | `Unfair01Structural.lean` |
| MO 339137 $\leftrightarrow$ Green Problem 28 | `Unfair01Probabilistic.mathoverflow_339137_probabilistic_iff` | `Unfair01Probabilistic.lean` |

## Local Verification

Toolchain and Mathlib are pinned to `v4.33.1` with `autoImplicit = false` and `relaxedAutoImplicit = false`.

```bash
lake exe cache get
lake --wfail build
lake env lean AxiomAudit.lean
python3 scripts/verify_theorems.py
```

`AxiomAudit.lean` should report only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with no `sorryAx`. `verify_theorems.py` recomputes every number printed in the paper (the degree `1 ≤ n ≤ 12` census, the coverage fractions `1360 / 925 / 2742`, and the large-gap instances) and exits non-zero if any of them drifts from the manuscript.
