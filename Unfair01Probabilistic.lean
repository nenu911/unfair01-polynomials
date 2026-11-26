/-
Complete Lean 4 (v4.33.1) / Mathlib formalization of the probabilistic equivalence
(MathOverflow 339137 ↔ Green's Open Problem 28):

  Unfair 0–1 Polynomial Conjecture  ↔  Uniform Sum of Independent Integer Random Variables
-/

import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

open scoped Polynomial
open Finset

namespace Unfair01Probabilistic

/-- Upstream predicate from `FormalConjectures/Mathoverflow/339137.lean`. -/
def IsZeroOne (P : ℝ[X]) : Prop :=
  P.coeffs ⊆ {1}

/-- Nonnegative real coefficients predicate. -/
def IsNonneg (P : ℝ[X]) : Prop :=
  ∀ n : ℕ, 0 ≤ P.coeff n

lemma isZeroOne_iff_coeff (P : ℝ[X]) :
    IsZeroOne P ↔ ∀ n : ℕ, P.coeff n = 0 ∨ P.coeff n = 1 := by
  constructor
  · intro h n
    by_cases h0 : P.coeff n = 0
    · exact Or.inl h0
    · right
      have hmem : P.coeff n ∈ P.coeffs := by
        rw [Polynomial.mem_coeffs_iff]
        exact ⟨n, Polynomial.mem_support_iff.mpr h0, rfl⟩
      exact Finset.mem_singleton.mp (h hmem)
  · intro h c hc
    rw [Polynomial.mem_coeffs_iff] at hc
    rcases hc with ⟨n, hn_supp, rfl⟩
    rcases h n with h0 | h1
    · exact False.elim (Polynomial.mem_support_iff.mp hn_supp h0)
    · exact Finset.mem_singleton.mpr h1

/-! ## Section 1: Finitely-Supported Integer Distributions & Convolution -/

/-- A finitely-supported discrete probability distribution on `ℤ`. -/
structure FinDist where
  pmf : ℤ → ℝ
  nonneg : ∀ z, 0 ≤ pmf z
  supp : Finset ℤ
  supp_iff : ∀ z, z ∈ supp ↔ pmf z ≠ 0
  sum_one : ∑ z ∈ supp, pmf z = 1

namespace FinDist

lemma pmf_pos_of_mem {μ : FinDist} {z : ℤ} (hz : z ∈ μ.supp) : 0 < μ.pmf z :=
  lt_of_le_of_ne (μ.nonneg z) (Ne.symm ((μ.supp_iff z).mp hz))

lemma pmf_eq_zero_of_notMem {μ : FinDist} {z : ℤ} (hz : z ∉ μ.supp) : μ.pmf z = 0 := by
  by_contra hne
  exact hz ((μ.supp_iff z).mpr hne)

lemma supp_nonempty (μ : FinDist) : μ.supp.Nonempty := by
  by_contra h
  rw [Finset.not_nonempty_iff_eq_empty] at h
  have := μ.sum_one
  rw [h, Finset.sum_empty] at this
  norm_num at this

/-- A distribution is uniform on its support if all nonzero probabilities are equal. -/
def IsUniform (μ : FinDist) : Prop :=
  ∃ c : ℝ, ∀ z ∈ μ.supp, μ.pmf z = c

/-- Equivalent characterization: every support probability equals the probability at the maximum. -/
lemma isUniform_iff_eq_max (μ : FinDist) :
    μ.IsUniform ↔ ∀ z ∈ μ.supp, μ.pmf z = μ.pmf (μ.supp.max' μ.supp_nonempty) := by
  constructor
  · rintro ⟨c, hc⟩ z hz
    rw [hc z hz, hc _ (Finset.max'_mem μ.supp μ.supp_nonempty)]
  · intro h
    exact ⟨μ.pmf (μ.supp.max' μ.supp_nonempty), h⟩

/-- Sumset support for the convolution of two independent distributions. -/
def convSupp (μ ν : FinDist) : Finset ℤ :=
  (μ.supp ×ˢ ν.supp).image (fun p => p.1 + p.2)

/-- Probability mass function of the sum `X + Y` of independent `X ~ μ`, `Y ~ ν`. -/
noncomputable def convPmf (μ ν : FinDist) (z : ℤ) : ℝ :=
  ∑ x ∈ μ.supp, μ.pmf x * ν.pmf (z - x)

lemma convPmf_nonneg (μ ν : FinDist) (z : ℤ) : 0 ≤ convPmf μ ν z :=
  Finset.sum_nonneg (fun x _ => mul_nonneg (μ.nonneg x) (ν.nonneg (z - x)))

lemma mem_convSupp_iff (μ ν : FinDist) (z : ℤ) :
    z ∈ convSupp μ ν ↔ convPmf μ ν z ≠ 0 := by
  unfold convSupp convPmf
  constructor
  · intro hz
    rw [Finset.mem_image] at hz
    rcases hz with ⟨⟨x, y⟩, hxy, rfl⟩
    rw [Finset.mem_product] at hxy
    have hpos : 0 < μ.pmf x * ν.pmf ((x + y) - x) := by
      rw [add_sub_cancel_left]
      exact mul_pos (pmf_pos_of_mem hxy.1) (pmf_pos_of_mem hxy.2)
    have hle : μ.pmf x * ν.pmf ((x + y) - x) ≤ ∑ a ∈ μ.supp, μ.pmf a * ν.pmf ((x + y) - a) :=
      Finset.single_le_sum (fun a _ => mul_nonneg (μ.nonneg a) (ν.nonneg _)) hxy.1
    linarith
  · intro hne
    by_contra hnot
    apply hne
    apply Finset.sum_eq_zero
    intro x hx
    have hy : z - x ∉ ν.supp := by
      intro hmem
      apply hnot
      rw [Finset.mem_image]
      exact ⟨(x, z - x), Finset.mem_product.mpr ⟨hx, hmem⟩, add_sub_cancel x z⟩
    rw [pmf_eq_zero_of_notMem hy, mul_zero]

lemma convPmf_sum_one (μ ν : FinDist) : ∑ z ∈ convSupp μ ν, convPmf μ ν z = 1 := by
  unfold convPmf
  rw [Finset.sum_comm]
  have hinner : ∀ x ∈ μ.supp,
      ∑ z ∈ convSupp μ ν, μ.pmf x * ν.pmf (z - x) = μ.pmf x := by
    intro x hx
    rw [← Finset.mul_sum]
    have hsub : ν.supp.image (fun y => x + y) ⊆ convSupp μ ν := by
      intro z hz
      rw [Finset.mem_image] at hz
      rcases hz with ⟨y, hy, rfl⟩
      exact Finset.mem_image.mpr ⟨(x, y), Finset.mem_product.mpr ⟨hx, hy⟩, rfl⟩
    have hzero : ∀ z ∈ convSupp μ ν, z ∉ ν.supp.image (fun y => x + y) → ν.pmf (z - x) = 0 := by
      intro z _ hnot
      apply pmf_eq_zero_of_notMem
      intro hmem
      apply hnot
      exact Finset.mem_image.mpr ⟨z - x, hmem, add_sub_cancel x z⟩
    rw [← Finset.sum_subset hsub hzero, Finset.sum_image (fun a _ b _ h => by omega)]
    simp only [add_sub_cancel_left]
    rw [ν.sum_one, mul_one]
  rw [Finset.sum_congr rfl hinner, μ.sum_one]

/-- Convolution `μ.conv ν` of two independent finitely-supported integer distributions. -/
noncomputable def conv (μ ν : FinDist) : FinDist where
  pmf := convPmf μ ν
  nonneg := convPmf_nonneg μ ν
  supp := convSupp μ ν
  supp_iff := mem_convSupp_iff μ ν
  sum_one := convPmf_sum_one μ ν

lemma conv_min' (μ ν : FinDist) :
    (μ.conv ν).supp.min' (μ.conv ν).supp_nonempty =
      μ.supp.min' μ.supp_nonempty + ν.supp.min' ν.supp_nonempty := by
  apply le_antisymm
  · apply Finset.min'_le
    dsimp only [conv, convSupp]
    exact Finset.mem_image.mpr
      ⟨(μ.supp.min' μ.supp_nonempty, ν.supp.min' ν.supp_nonempty),
       Finset.mem_product.mpr
         ⟨Finset.min'_mem μ.supp μ.supp_nonempty, Finset.min'_mem ν.supp ν.supp_nonempty⟩,
       rfl⟩
  · apply Finset.le_min'
    intro z hz
    dsimp only [conv, convSupp] at hz
    rw [Finset.mem_image] at hz
    rcases hz with ⟨⟨x, y⟩, hxy, rfl⟩
    rw [Finset.mem_product] at hxy
    exact add_le_add (Finset.min'_le _ _ hxy.1) (Finset.min'_le _ _ hxy.2)

lemma conv_max' (μ ν : FinDist) :
    (μ.conv ν).supp.max' (μ.conv ν).supp_nonempty =
      μ.supp.max' μ.supp_nonempty + ν.supp.max' ν.supp_nonempty := by
  apply le_antisymm
  · apply Finset.max'_le
    intro z hz
    dsimp only [conv, convSupp] at hz
    rw [Finset.mem_image] at hz
    rcases hz with ⟨⟨x, y⟩, hxy, rfl⟩
    rw [Finset.mem_product] at hxy
    exact add_le_add (Finset.le_max' _ _ hxy.1) (Finset.le_max' _ _ hxy.2)
  · apply Finset.le_max'
    dsimp only [conv, convSupp]
    exact Finset.mem_image.mpr
      ⟨(μ.supp.max' μ.supp_nonempty, ν.supp.max' ν.supp_nonempty),
       Finset.mem_product.mpr
         ⟨Finset.max'_mem μ.supp μ.supp_nonempty, Finset.max'_mem ν.supp ν.supp_nonempty⟩,
       rfl⟩

lemma conv_pmf_max' (μ ν : FinDist) :
    (μ.conv ν).pmf ((μ.conv ν).supp.max' (μ.conv ν).supp_nonempty) =
      μ.pmf (μ.supp.max' μ.supp_nonempty) * ν.pmf (ν.supp.max' ν.supp_nonempty) := by
  rw [conv_max']
  dsimp only [conv, convPmf]
  set b₁ := μ.supp.max' μ.supp_nonempty
  set b₂ := ν.supp.max' ν.supp_nonempty
  rw [Finset.sum_eq_single b₁]
  · simp
  · intro x hx hne
    have hlt : x < b₁ := lt_of_le_of_ne (Finset.le_max' _ _ hx) hne
    have hy : b₁ + b₂ - x ∉ ν.supp := by
      intro hmem
      have hle : b₁ + b₂ - x ≤ b₂ := Finset.le_max' _ _ hmem
      omega
    rw [pmf_eq_zero_of_notMem hy, mul_zero]
  · intro hnot; exact False.elim (hnot (Finset.max'_mem μ.supp μ.supp_nonempty))

/-! ## Section 2: Shifted Normalized PGF (`FinDist → ℝ[X]`) -/

/-- Shifted and normalized Probability Generating Function of `μ`, producing a monic
polynomial in `ℝ[X]` with nonnegative coefficients. -/
noncomputable def toMonicPoly (μ : FinDist) : ℝ[X] :=
  let a := μ.supp.min' μ.supp_nonempty
  let b := μ.supp.max' μ.supp_nonempty
  ∑ z ∈ μ.supp, Polynomial.C (μ.pmf z / μ.pmf b) * Polynomial.X ^ (z - a).toNat

lemma coeff_toMonicPoly (μ : FinDist) (n : ℕ) :
    μ.toMonicPoly.coeff n =
      μ.pmf (μ.supp.min' μ.supp_nonempty + n) / μ.pmf (μ.supp.max' μ.supp_nonempty) := by
  unfold toMonicPoly
  set a := μ.supp.min' μ.supp_nonempty
  set b := μ.supp.max' μ.supp_nonempty
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
  by_cases hmem : a + (n : ℤ) ∈ μ.supp
  · rw [Finset.sum_eq_single (a + n)]
    · simp
    · intro z hz hne
      have hza : a ≤ z := Finset.min'_le _ _ hz
      have : n ≠ (z - a).toNat := by omega
      simp [this]
    · intro hnot; exact False.elim (hnot hmem)
  · rw [pmf_eq_zero_of_notMem hmem, zero_div]
    apply Finset.sum_eq_zero
    intro z hz
    have hza : a ≤ z := Finset.min'_le _ _ hz
    have hne : z ≠ a + n := fun heq => hmem (heq ▸ hz)
    have : n ≠ (z - a).toNat := by omega
    simp [this]

lemma toMonicPoly_nonneg (μ : FinDist) : IsNonneg μ.toMonicPoly := by
  intro n
  rw [coeff_toMonicPoly]
  exact div_nonneg (μ.nonneg _) (μ.nonneg _)

lemma toMonicPoly_natDegree (μ : FinDist) :
    μ.toMonicPoly.natDegree =
      (μ.supp.max' μ.supp_nonempty - μ.supp.min' μ.supp_nonempty).toNat := by
  set a := μ.supp.min' μ.supp_nonempty
  set b := μ.supp.max' μ.supp_nonempty
  have hab : a ≤ b := Finset.min'_le _ _ (Finset.max'_mem _ _)
  apply le_antisymm
  · apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
    intro n hn
    rw [coeff_toMonicPoly]
    have hnot : a + (n : ℤ) ∉ μ.supp := by
      intro hmem
      have hle : a + (n : ℤ) ≤ b := Finset.le_max' _ _ hmem
      omega
    rw [pmf_eq_zero_of_notMem hnot, zero_div]
  · apply Polynomial.le_natDegree_of_ne_zero
    rw [coeff_toMonicPoly]
    have heq : a + ((b - a).toNat : ℤ) = b := by omega
    rw [heq, div_self (ne_of_gt (pmf_pos_of_mem (Finset.max'_mem _ _)))]
    norm_num

lemma toMonicPoly_monic (μ : FinDist) : μ.toMonicPoly.Monic := by
  rw [Polynomial.Monic, Polynomial.leadingCoeff, toMonicPoly_natDegree, coeff_toMonicPoly]
  set a := μ.supp.min' μ.supp_nonempty
  set b := μ.supp.max' μ.supp_nonempty
  have hab : a ≤ b := Finset.min'_le _ _ (Finset.max'_mem _ _)
  have heq : a + ((b - a).toNat : ℤ) = b := by omega
  rw [heq, div_self (ne_of_gt (pmf_pos_of_mem (Finset.max'_mem _ _)))]

lemma isZeroOne_toMonicPoly_iff (μ : FinDist) :
    IsZeroOne μ.toMonicPoly ↔ μ.IsUniform := by
  rw [isZeroOne_iff_coeff, isUniform_iff_eq_max]
  set a := μ.supp.min' μ.supp_nonempty
  set b := μ.supp.max' μ.supp_nonempty
  have hb_pos : 0 < μ.pmf b := pmf_pos_of_mem (Finset.max'_mem _ _)
  constructor
  · intro h z hz
    have hza : a ≤ z := Finset.min'_le _ _ hz
    have h01 := h (z - a).toNat
    rw [coeff_toMonicPoly] at h01
    have heq : a + ((z - a).toNat : ℤ) = z := by omega
    rw [heq] at h01
    rcases h01 with h0 | h1
    · have hz0 : μ.pmf z = 0 := (div_eq_zero_iff.mp h0).resolve_right (ne_of_gt hb_pos)
      exact False.elim ((μ.supp_iff z).mp hz hz0)
    · exact (div_eq_one_iff_eq (ne_of_gt hb_pos)).mp h1
  · intro h n
    rw [coeff_toMonicPoly]
    by_cases hmem : a + (n : ℤ) ∈ μ.supp
    · right
      rw [h _ hmem, div_self (ne_of_gt hb_pos)]
    · left
      rw [pmf_eq_zero_of_notMem hmem, zero_div]

lemma toMonicPoly_conv (μ ν : FinDist) :
    (μ.conv ν).toMonicPoly = μ.toMonicPoly * ν.toMonicPoly := by
  ext n
  rw [coeff_toMonicPoly, conv_min', conv_pmf_max', Polynomial.coeff_mul]
  set a₁ := μ.supp.min' μ.supp_nonempty
  set a₂ := ν.supp.min' ν.supp_nonempty
  set b₁ := μ.supp.max' μ.supp_nonempty
  set b₂ := ν.supp.max' ν.supp_nonempty
  simp only [coeff_toMonicPoly]
  have hconv : (μ.conv ν).pmf (a₁ + a₂ + ↑n) =
      ∑ x ∈ Finset.antidiagonal n, μ.pmf (a₁ + ↑x.1) * ν.pmf (a₂ + ↑x.2) := by
    dsimp only [conv, convPmf]
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => μ.pmf (a₁ + ↑i) * ν.pmf (a₂ + ↑j))]
    have hleft : ∑ x ∈ μ.supp, μ.pmf x * ν.pmf (a₁ + a₂ + ↑n - x) =
        ∑ x ∈ μ.supp.filter (fun x => x ≤ a₁ + ↑n), μ.pmf x * ν.pmf (a₁ + a₂ + ↑n - x) := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro x hx hnot
      simp only [Finset.mem_filter, not_and, not_le] at hnot
      have hgt : a₁ + ↑n < x := hnot hx
      have hlt : a₁ + a₂ + ↑n - x < a₂ := by omega
      have hnot_v : a₁ + a₂ + ↑n - x ∉ ν.supp := by
        intro hmem; have := Finset.min'_le _ _ hmem; omega
      rw [pmf_eq_zero_of_notMem hnot_v, mul_zero]
    rw [hleft]
    have hright : ∑ i ∈ Finset.range (n + 1), μ.pmf (a₁ + ↑i) * ν.pmf (a₂ + ↑(n - i)) =
        ∑ i ∈ (Finset.range (n + 1)).filter (fun i => a₁ + ↑i ∈ μ.supp),
          μ.pmf (a₁ + ↑i) * ν.pmf (a₂ + ↑(n - i)) := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro i hi hnot
      simp only [Finset.mem_filter, not_and] at hnot
      rw [pmf_eq_zero_of_notMem (hnot hi), zero_mul]
    rw [hright]
    apply Finset.sum_nbij' (fun x => (x - a₁).toNat) (fun i => a₁ + ↑i)
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_range] at hx ⊢
      have hxa : a₁ ≤ x := Finset.min'_le _ _ hx.1
      refine ⟨by omega, ?_⟩
      have heq : a₁ + ((x - a₁).toNat : ℤ) = x := by omega
      rw [heq]; exact hx.1
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_range] at hi ⊢
      exact ⟨hi.2, by omega⟩
    · intro x hx
      simp only [Finset.mem_filter] at hx
      have hxa : a₁ ≤ x := Finset.min'_le _ _ hx.1
      omega
    · intro i _
      omega
    · intro x hx
      simp only [Finset.mem_filter] at hx
      have hxa : a₁ ≤ x := Finset.min'_le _ _ hx.1
      have h1' : a₁ + ((x - a₁).toNat : ℤ) = x := by omega
      have h2' : a₂ + ((n - (x - a₁).toNat : ℕ) : ℤ) = a₁ + a₂ + ↑n - x := by omega
      rw [h1', h2']
  rw [hconv, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro x _
  ring

/-! ## Section 3: Reverse Map (`Monic Nonneg ℝ[X] → FinDist`) -/

private lemma eval_one_pos {P : ℝ[X]} (hM : P.Monic) (hN : IsNonneg P) : 0 < P.eval 1 := by
  rw [Polynomial.eval_eq_sum_range]
  have hmem : P.natDegree ∈ Finset.range (P.natDegree + 1) :=
    Finset.mem_range.mpr (Nat.lt_succ_self _)
  have hle : P.coeff P.natDegree * (1 : ℝ) ^ P.natDegree ≤
      ∑ i ∈ Finset.range (P.natDegree + 1), P.coeff i * (1 : ℝ) ^ i :=
    Finset.single_le_sum (f := fun i => P.coeff i * (1 : ℝ) ^ i)
      (fun i _ => mul_nonneg (hN i) (by norm_num)) hmem
  rw [one_pow, mul_one, hM.coeff_natDegree] at hle
  linarith

/-- Normalize a monic nonnegative polynomial `P` into a `FinDist` on `ℤ`. -/
noncomputable def ofMonicPoly (P : ℝ[X]) (hM : P.Monic) (hN : IsNonneg P) : FinDist where
  pmf z := if 0 ≤ z then P.coeff z.toNat / P.eval 1 else 0
  nonneg z := by
    split_ifs
    · exact div_nonneg (hN _) (le_of_lt (eval_one_pos hM hN))
    · exact le_rfl
  supp := P.support.image Int.ofNat
  supp_iff z := by
    have heval_pos : 0 < P.eval 1 := eval_one_pos hM hN
    constructor
    · intro hz
      rw [Finset.mem_image] at hz
      rcases hz with ⟨n, hn, rfl⟩
      simp only [Int.ofNat_eq_natCast, Nat.cast_nonneg, ↓reduceIte, Int.toNat_natCast]
      exact div_ne_zero (Polynomial.mem_support_iff.mp hn) (ne_of_gt heval_pos)
    · intro hne
      by_cases hz : 0 ≤ z
      · rw [if_pos hz] at hne
        have hc : P.coeff z.toNat ≠ 0 := fun h0 => hne (by rw [h0, zero_div])
        rw [Finset.mem_image]
        exact ⟨z.toNat, Polynomial.mem_support_iff.mpr hc, Int.toNat_of_nonneg hz⟩
      · rw [if_neg hz] at hne
        exact False.elim (hne rfl)
  sum_one := by
    have heval_pos : 0 < P.eval 1 := eval_one_pos hM hN
    rw [Finset.sum_image (fun a _ b _ h => Int.ofNat.inj h)]
    simp only [Int.ofNat_eq_natCast, Nat.cast_nonneg, ↓reduceIte, Int.toNat_natCast]
    rw [← Finset.sum_div]
    have hsum : ∑ n ∈ P.support, P.coeff n = P.eval 1 := by
      rw [Polynomial.eval_eq_sum]
      simp [Polynomial.sum_def]
    rw [hsum, div_self (ne_of_gt heval_pos)]

lemma isUniform_ofMonicPoly_iff (P : ℝ[X]) (hM : P.Monic) (hN : IsNonneg P) :
    (ofMonicPoly P hM hN).IsUniform ↔ IsZeroOne P := by
  have heval_pos : 0 < P.eval 1 := eval_one_pos hM hN
  have hdeg_mem : (P.natDegree : ℤ) ∈ (ofMonicPoly P hM hN).supp := by
    exact Finset.mem_image.mpr
      ⟨P.natDegree, Polynomial.mem_support_iff.mpr (by rw [hM.coeff_natDegree]; norm_num), rfl⟩
  rw [isZeroOne_iff_coeff]
  constructor
  · rintro ⟨c, hc⟩ n
    by_cases h0 : P.coeff n = 0
    · exact Or.inl h0
    · right
      have hn_mem : (n : ℤ) ∈ (ofMonicPoly P hM hN).supp :=
        Finset.mem_image.mpr ⟨n, Polynomial.mem_support_iff.mpr h0, rfl⟩
      have h1 := hc (n : ℤ) hn_mem
      have h2 := hc (P.natDegree : ℤ) hdeg_mem
      simp only [ofMonicPoly, Nat.cast_nonneg, ↓reduceIte, Int.toNat_natCast,
        hM.coeff_natDegree] at h1 h2
      have hdiv : P.coeff n / P.eval 1 = 1 / P.eval 1 := h1.trans h2.symm
      exact (div_left_inj' (ne_of_gt heval_pos)).mp hdiv
  · intro h
    refine ⟨1 / P.eval 1, ?_⟩
    intro z hz
    simp only [ofMonicPoly, Finset.mem_image] at hz ⊢
    rcases hz with ⟨n, hn, rfl⟩
    simp only [Int.ofNat_eq_natCast, Nat.cast_nonneg, ↓reduceIte, Int.toNat_natCast]
    rcases h n with h0 | h1
    · exact False.elim (Polynomial.mem_support_iff.mp hn h0)
    · rw [h1]

lemma ofMonicPoly_mul (P Q : ℝ[X]) (hPM : P.Monic) (hQM : Q.Monic)
    (hPN : IsNonneg P) (hQN : IsNonneg Q) :
    (ofMonicPoly (P * Q) (hPM.mul hQM)
      (fun n => by
        rw [Polynomial.coeff_mul]
        exact Finset.sum_nonneg (fun x _ => mul_nonneg (hPN x.1) (hQN x.2)))).IsUniform ↔
    ((ofMonicPoly P hPM hPN).conv (ofMonicPoly Q hQM hQN)).IsUniform := by
  set μ := ofMonicPoly P hPM hPN
  set ν := ofMonicPoly Q hQM hQN
  set ρ := ofMonicPoly (P * Q) (hPM.mul hQM)
    (fun n => by
      rw [Polynomial.coeff_mul]
      exact Finset.sum_nonneg (fun x _ => mul_nonneg (hPN x.1) (hQN x.2)))
  have hpmf_eq : ∀ z : ℤ, ρ.pmf z = (μ.conv ν).pmf z := by
    intro z
    by_cases hz : 0 ≤ z
    · simp only [ρ, μ, ν, ofMonicPoly, conv, convPmf, if_pos hz, Polynomial.eval_mul]
      rw [Finset.sum_image (fun a _ b _ h => Int.ofNat.inj h)]
      simp only [Int.ofNat_eq_natCast, Nat.cast_nonneg, ↓reduceIte, Int.toNat_natCast]
      rw [Polynomial.coeff_mul,
          Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => P.coeff i * Q.coeff j),
          Finset.sum_div]
      have hleft : ∑ i ∈ Finset.range (z.toNat + 1),
          P.coeff i * Q.coeff (z.toNat - i) / (P.eval 1 * Q.eval 1) =
          ∑ i ∈ (Finset.range (z.toNat + 1)).filter (fun i => i ∈ P.support),
            P.coeff i * Q.coeff (z.toNat - i) / (P.eval 1 * Q.eval 1) := by
        symm
        apply Finset.sum_subset (Finset.filter_subset _ _)
        intro i hi hnot
        simp only [Finset.mem_filter, not_and] at hnot
        rw [Polynomial.notMem_support_iff.mp (hnot hi), zero_mul, zero_div]
      have hright : ∑ i ∈ P.support,
          P.coeff i / P.eval 1 * (if 0 ≤ z - ↑i then Q.coeff (z - ↑i).toNat / Q.eval 1 else 0) =
          ∑ i ∈ P.support.filter (fun i => i ≤ z.toNat),
            P.coeff i * Q.coeff (z.toNat - i) / (P.eval 1 * Q.eval 1) := by
        rw [← Finset.sum_subset (Finset.filter_subset (fun i => i ≤ z.toNat) P.support)]
        · apply Finset.sum_congr rfl
          intro i hi
          simp only [Finset.mem_filter] at hi
          have hle : (0 : ℤ) ≤ z - ↑i := by omega
          have htoNat : (z - ↑i).toNat = z.toNat - i := by omega
          rw [if_pos hle, htoNat]; ring
        · intro i hi hnot
          have hnot0 : i ∉ P.support.filter (fun i => i ≤ z.toNat) := hnot
          have hgt : z.toNat < i := by
            by_contra hle
            exact hnot0 (Finset.mem_filter.mpr ⟨hi, Nat.le_of_not_lt hle⟩)
          have hcast : (z.toNat : ℤ) < (i : ℤ) := by exact_mod_cast hgt
          have hlt : ¬ (0 : ℤ) ≤ z - ↑i := by
            have hz_nat : (z.toNat : ℤ) = z := Int.toNat_of_nonneg hz
            omega
          rw [if_neg hlt, mul_zero]
      rw [hleft, hright]
      apply Finset.sum_congr
      · ext i
        simp only [Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff]
        tauto
      · intro i _; rfl
    · simp only [ρ, μ, ν, ofMonicPoly, conv, convPmf, if_neg hz]
      symm
      apply Finset.sum_eq_zero
      intro x hx
      rw [Finset.mem_image] at hx
      rcases hx with ⟨n, _, rfl⟩
      have hneg : ¬ (0 : ℤ) ≤ z - ↑n := by omega
      simp only [Int.ofNat_eq_natCast] at hneg ⊢
      rw [if_neg hneg, mul_zero]
  have hsupp_eq : ρ.supp = (μ.conv ν).supp := by
    ext z
    rw [ρ.supp_iff, (μ.conv ν).supp_iff, hpmf_eq]
  simp only [IsUniform, hsupp_eq, hpmf_eq]

end FinDist

/-! ## Section 4: Main Equivalence Theorem (`mathoverflow_339137_probabilistic`) -/

/-- Probabilistic Equivalence Theorem (MathOverflow 339137 ↔ Green's Open Problem 28):
Every monic nonnegative factorization of a 0–1 polynomial is into 0–1 polynomials if and only if
whenever the sum of two independent finitely-supported integer random variables is uniform on its
support, each summand is uniform on its support. -/
theorem mathoverflow_339137_probabilistic_iff :
    (∀ P Q : ℝ[X], P.Monic → Q.Monic → IsNonneg P → IsNonneg Q →
      IsZeroOne (P * Q) → IsZeroOne P ∧ IsZeroOne Q) ↔
    (∀ μ ν : FinDist, (μ.conv ν).IsUniform → μ.IsUniform ∧ ν.IsUniform) := by
  constructor
  · intro hPoly μ ν hUnif
    have h01 : IsZeroOne (μ.toMonicPoly * ν.toMonicPoly) := by
      rw [← FinDist.toMonicPoly_conv]
      exact (FinDist.isZeroOne_toMonicPoly_iff (μ.conv ν)).mpr hUnif
    have ⟨hP, hQ⟩ := hPoly μ.toMonicPoly ν.toMonicPoly
      μ.toMonicPoly_monic ν.toMonicPoly_monic
      μ.toMonicPoly_nonneg ν.toMonicPoly_nonneg h01
    exact ⟨(FinDist.isZeroOne_toMonicPoly_iff μ).mp hP,
           (FinDist.isZeroOne_toMonicPoly_iff ν).mp hQ⟩
  · intro hProb P Q hPM hQM hPN hQN h01
    have hPQN : IsNonneg (P * Q) := fun n => by
      rw [Polynomial.coeff_mul]
      exact Finset.sum_nonneg (fun x _ => mul_nonneg (hPN x.1) (hQN x.2))
    have hUnifPQ : (FinDist.ofMonicPoly (P * Q) (hPM.mul hQM) hPQN).IsUniform :=
      (FinDist.isUniform_ofMonicPoly_iff (P * Q) (hPM.mul hQM) hPQN).mpr h01
    have hUnifConv : ((FinDist.ofMonicPoly P hPM hPN).conv
        (FinDist.ofMonicPoly Q hQM hQN)).IsUniform :=
      (FinDist.ofMonicPoly_mul P Q hPM hQM hPN hQN).mp hUnifPQ
    have ⟨hU1, hU2⟩ := hProb _ _ hUnifConv
    exact ⟨(FinDist.isUniform_ofMonicPoly_iff P hPM hPN).mp hU1,
           (FinDist.isUniform_ofMonicPoly_iff Q hQM hQN).mp hU2⟩

end Unfair01Probabilistic
