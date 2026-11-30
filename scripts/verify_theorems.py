#!/usr/bin/env python3
"""Independent numerical verification for

    Arithmetic-Progression Obstructions and Improved Large-Gap Bounds
    for the Unfair 0-1 Polynomial Conjecture (Zhiyu Jiang, 2026).

Recomputes from scratch, with no third-party dependencies:

  * the exhaustive degree 1 <= n <= 12 census behind the remark on the
    quantitative coverage gain: 4095 monic 0-1 polynomials with f(0) = 1,
    of which 1360 are certified by the no-doubling-pair criterion applied to
    S or S*, 925 by Corollary 3.2 (3-AP-free punctured support, 162 of them
    with both D(S) and D(S*) nonempty), and 2742 by Theorem 3.1;
  * the subsumption facts asserted in that remark (Theorem 3.1 covers every
    polynomial certified by either weaker criterion -- zero counterexamples);
  * the example family 1 + sum_{j=0}^{t} x^(2^j) of Section 3, whose support
    has t doubling pairs but whose punctured support is 3-AP-free;
  * the arithmetic of the large-gap regime of Corollary 5.2, including the
    explicit instance (d_v, d_w, n) = (0, 18, 28) of Example 5.3.

The exit status is 1 if any recomputed value disagrees with the manuscript,
so that CI fails whenever paper and code drift apart.
"""

import sys

# Values printed in the manuscript (Section 3 remark, Corollary 5.2).
PAPER_TOTAL = 4095
PAPER_NO_DOUBLING = 1360
PAPER_COR_3AP = 925
PAPER_COR_3AP_BOTH_D = 162
PAPER_THM_31 = 2742


def supports(n):
    """All supports S = {0, n} + subset of {1, ..., n-1} (monic, f(0) = 1)."""
    for bits in range(1 << (n - 1)):
        yield [0] + [i + 1 for i in range(n - 1) if (bits >> i) & 1] + [n]


def doubling_bases(S):
    """D(S) = {i in S \\ {0} : 2i in S}."""
    s = set(S)
    return {i for i in s if i > 0 and 2 * i in s}


def is_3ap_free(T):
    """True if T contains no non-trivial 3-term arithmetic progression."""
    s = set(T)
    a = sorted(s)
    for i in range(len(a)):
        for j in range(i + 1, len(a)):
            if 2 * a[j] - a[i] in s:
                return False
    return True


def three_ap_obstruction(S):
    """True if Theorem 3.1 finds its obstruction in S.

    Applies the contrapositive of Theorem 3.1: f is fair unless there is a
    doubling-pair base i_1 in D(S) and m_1 in S with i_1 < m_1 <= 2 i_1,
    m_1 + i_1 in S, and either

      (1) m_1 - i_1, m_1, m_1 + i_1 all in S \\ {0}, or
      (2) m_1 < 2 i_1 and 2 i_1, m_1 + i_1, 2 m_1 all in S \\ {0}.
    """
    s = set(S)
    for i in doubling_bases(S):
        for m in s:
            if i < m <= 2 * i and (m + i) in s:
                if (m - i) in s:                       # conclusion (1)
                    return True
                if m < 2 * i and (2 * m) in s:         # conclusion (2)
                    return True
    return False


def main():
    failures = []

    def check(label, got, want):
        ok = got == want
        print(f"[{'ok' if ok else 'FAIL'}] {label}: {got}"
              + ("" if ok else f"  (manuscript says {want})"))
        if not ok:
            failures.append(label)

    print("=== Census: monic 0-1 polynomials of degree 1 <= n <= 12, f(0) = 1 ===")
    total = no_doubling = cor_3ap = thm_31 = both_d_3ap = 0
    counterexamples = []
    per_degree = {}

    for n in range(1, 13):
        for S in supports(n):
            S_rev = [n - x for x in S]
            total += 1
            punct, punct_rev = [x for x in S if x > 0], [x for x in S_rev if x > 0]

            nd = not doubling_bases(S) or not doubling_bases(S_rev)
            ap = is_3ap_free(punct) or is_3ap_free(punct_rev)
            t31 = not three_ap_obstruction(S) or not three_ap_obstruction(S_rev)

            if nd:
                no_doubling += 1
            if ap:
                cor_3ap += 1
                if doubling_bases(S) and doubling_bases(S_rev):
                    both_d_3ap += 1
            if t31:
                thm_31 += 1
                per_degree[n] = per_degree.get(n, 0) + 1
            if (nd or ap) and not t31:
                counterexamples.append(S)

    check("total monic 0-1 polynomials", total, PAPER_TOTAL)
    check("certified by the no-doubling-pair criterion (S or S*)",
          no_doubling, PAPER_NO_DOUBLING)
    check("certified by Corollary 3.2 (3-AP-free punctured support)",
          cor_3ap, PAPER_COR_3AP)
    check("  ... of which D(S) and D(S*) are both nonempty",
          both_d_3ap, PAPER_COR_3AP_BOTH_D)
    check("certified by Theorem 3.1", thm_31, PAPER_THM_31)
    check("counterexamples to Theorem 3.1 subsuming the weaker criteria",
          len(counterexamples), 0)
    check("no-doubling-pair fraction (percent, 1 d.p.)",
          round(100 * no_doubling / total, 1), 33.2)
    check("Corollary 3.2 fraction (percent, 1 d.p.)",
          round(100 * cor_3ap / total, 1), 22.6)
    check("Theorem 3.1 fraction (percent, 1 d.p.)",
          round(100 * thm_31 / total, 1), 67.0)
    print(f"      Theorem 3.1 coverage by degree n: {per_degree}")

    print("\n=== Section 3 example: 1 + sum_{j=0}^{t} x^(2^j) ===")
    for t in range(1, 6):
        S = [0] + [2 ** j for j in range(t + 1)]
        d = doubling_bases(S)
        check(f"t={t}: exactly t doubling pairs in S", len(d), t)
        check(f"t={t}: punctured support is 3-AP-free",
              is_3ap_free([x for x in S if x > 0]), True)

    print("\n=== Corollary 5.2 large-gap regime ===")
    # (d_v, d_w, n): n = 28 with d_v = 0, d_w = 18 is Example 5.3.
    for dv, dw, n in [(0, 10, 16), (1, 10, 17), (2, 12, 20), (0, 18, 28)]:
        k = n - dw
        threshold = max(dw + 2 * dv + 1, (3 * dw + dv) // 2 + 1, 2 * dw - 9)
        tail_degree = n - 2 * k
        print(f"      d_v={dv}, d_w={dw}, n={n}: k={k}, "
              f"Corollary 5.2 threshold={threshold}, "
              f"tail degree={tail_degree}, "
              f"degrees below 2 d_w = {2 * dw - n}")
        check(f"d_v={dv}, d_w={dw}, n={n} meets the Corollary 5.2 threshold",
              n >= threshold, True)
        check(f"d_v={dv}, d_w={dw}, n={n}: tail degree within the degree-9 bound",
              tail_degree <= 9, True)

    print("\n=== Remark 5.3 regime comparison vs. Hasanbegovic (0 <= d_v < 40, 0 <= d_w < 80) ===")
    regime_mismatches = 0
    for dv in range(40):
        for dw in range(80):
            if dv == 0 and dw == 0:
                continue
            n_h = max(dw + 2 * dv, 2 * dw)
            n_ours = max(dw + 2 * dv + 1, (3 * dw + dv) // 2 + 1, 2 * dw - 9)
            if (n_ours < n_h) != (dw >= max(2 * dv + 2, 3)):
                regime_mismatches += 1
            if (dw == 2 * dv + 1 or (dv == 0 and dw in (1, 2))) and n_ours != n_h:
                regime_mismatches += 1
            if dv >= 1 and dw <= 2 * dv and n_ours != n_h + 1:
                regime_mismatches += 1
    check("regime comparison mismatches across 3,199 (d_v, d_w) pairs",
          regime_mismatches, 0)

    print()
    if failures:
        print(f"FAILED {len(failures)} check(s): {failures}")
        return 1
    print("All checks passed.")
    return 0


if __name__ == "__main__":
    sys.exit(main())