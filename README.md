# Arithmetic-Progression Obstructions and Improved Large-Gap Bounds for the Unfair 0–1 Polynomial Conjecture

> 中文版说明：[README.zh-CN.md](README.zh-CN.md)（含结果解释、验证方式与优先权/防剽窃边界）

Companion Lean 4 / Mathlib formalization, paper source, and numerical verification scripts for:

> **Arithmetic-Progression Obstructions and Improved Large-Gap Bounds for the Unfair 0–1 Polynomial Conjecture**  
> Zhiyu Jiang (2026)

[![Preprint DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24976083.svg)](https://doi.org/10.5281/zenodo.24976083)
[![Software DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24667251.svg)](https://doi.org/10.5281/zenodo.24667251)

Preprint (CC BY 4.0): [10.5281/zenodo.24976083](https://doi.org/10.5281/zenodo.24976083). Archived software: concept DOI [10.5281/zenodo.24667251](https://doi.org/10.5281/zenodo.24667251) (v1.0 `24667252`, v1.1 `24667312`).

Aligned with `FormalConjectures/Mathoverflow/339137.lean` in [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures).

## Repository Layout

- `Unfair01Structural.lean` — `sorry`-free Lean 4 formalization of the structural results of Sections 2–5 in the one-sided forms listed below.
- `Unfair01Probabilistic.lean` — Complete `sorry`-free Lean 4 formalization of the bidirectional equivalence between the polynomial formulation (MathOverflow 339137) and the probabilistic formulation (Green's Open Problem 28).
- `AxiomAudit.lean` — `#print axioms` verification script for every formalized main theorem.
- `scripts/verify_theorems.py` — Independent Python check for the degree `1 ≤ n ≤ 12` coverage statistics and concrete large-gap examples.
- `paper/unfair_01_polynomials_paper.tex` & `.pdf` — Manuscript LaTeX source and compiled PDF.
- `.github/workflows/verify.yml` — Continuous integration workflow running `lake --wfail build` (warnings are errors), a `sorry`/`admit` scan, `AxiomAudit.lean`, and `verify_theorems.py`.

## Theorem-to-Lean Mapping

| Paper Result | Lean 4 Declaration | Module |
|---|---|---|
| Lemma 2.1 (Factoring out $x^t$; implication used below) | `Unfair01Structural.isFair_X_pow_mul` | `Unfair01Structural.lean` |
| Lemma 2.2 (Basic coefficient bounds, including one factor 0–1 iff the other) | `Unfair01Structural.coeff_bounds_of_factorization`, `Unfair01Structural.isZeroOne_right_of_left` | `Unfair01Structural.lean` |
| Lemma 2.3 (First non-integer index) | `Unfair01Structural.exists_first_double_pair` | `Unfair01Structural.lean` |
| Lemma 2.4 (Reciprocal symmetry; factorization transfer) | `Unfair01Structural.reverse_factorization` | `Unfair01Structural.lean` |
| Theorem 3.1 (3-AP conclusion) | `Unfair01Structural.exists_three_ap_of_unfair` | `Unfair01Structural.lean` |
| Corollary 3.2 (3-AP-free punctured supports) | `Unfair01Structural.fair_of_threeAPFree_punctured` | `Unfair01Structural.lean` |
| Proposition 4.1 (Factors of degree $\le 4$) | `Unfair01Structural.fair_of_natDegree_le_four` | `Unfair01Structural.lean` |
| Corollary 4.2 (Degree $\le 9$, normalized $f(0) = 1$) | `Unfair01Structural.fair_of_natDegree_le_nine` | `Unfair01Structural.lean` |
| Theorem 5.1 (Large-gap tail reduction) | `Unfair01Structural.large_gap_tail_reduction` | `Unfair01Structural.lean` |
| Corollary 5.2 (Unconditional large-gap bound) | `Unfair01Structural.large_gap_unconditional` | `Unfair01Structural.lean` |
| MO 339137 $\leftrightarrow$ Green Problem 28 | `Unfair01Probabilistic.mathoverflow_339137_probabilistic_iff` | `Unfair01Probabilistic.lean` |

The following statements are proved on paper only (see Section 6 of the manuscript): the two-branch
refinement of Theorem 3.1, on which the coverage count of Remark 3.4 rests; the `iff` forms of
Lemmas 2.1 and 2.4; and Corollary 5.5, whose palindromic branch invokes the classical
Krasner–Ranulac theorem.

## How to Cite

If you use the paper's results, cite the preprint (Zenodo, 2026-12-08, CC BY 4.0):

```bibtex
@misc{jiang2026unfair01preprint,
  author       = {Zhiyu Jiang},
  title        = {Arithmetic-Progression Obstructions and Improved Large-Gap Bounds
                  for the Unfair {0--1} Polynomial Conjecture},
  year         = {2026},
  doi          = {10.5281/zenodo.24976083},
  url          = {https://doi.org/10.5281/zenodo.24976083},
  note         = {Preprint}
}
```

If you use the formalization or the verification scripts, please also cite the archived
software, which has a concept DOI `10.5281/zenodo.24667251` (always resolving to the latest
version; the DOI of the initial release v1.0 is `10.5281/zenodo.24667252`):

```bibtex
@misc{jiang2026unfair01,
  author       = {Zhiyu Jiang},
  title        = {Arithmetic-Progression Obstructions and Improved Large-Gap Bounds
                  for the Unfair {0--1} Polynomial Conjecture},
  year         = {2026},
  doi          = {10.5281/zenodo.24667251},
  url          = {https://github.com/nenu911/unfair01-polynomials},
  note         = {Lean 4 / Mathlib formalization and manuscript}
}
```

## License

Code, scripts and CI configuration: MIT (`LICENSE`). Paper text (`.tex`, `.pdf` in
`paper/`): CC BY 4.0 (`paper/LICENSE`). The Zenodo preprint record is under CC BY 4.0;
the software records v1.0/v1.1 remain MIT.

## Local Verification

Toolchain and Mathlib are pinned to `v4.33.1` with `autoImplicit = false` and `relaxedAutoImplicit = false`.

```bash
lake exe cache get
lake --wfail build
lake env lean AxiomAudit.lean
python3 scripts/verify_theorems.py
```

`AxiomAudit.lean` should report only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with no `sorryAx`. `verify_theorems.py` recomputes every number printed in the paper (the degree `1 ≤ n ≤ 12` census, the coverage fractions `1360 / 925 / 2742`, the large-gap instances, and the regime-comparison grid of Remark 5.3) and exits non-zero if any of them drifts from the manuscript.
