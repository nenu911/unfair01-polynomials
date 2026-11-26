/-
Complete Lean 4 / Mathlib formalization for:
"Arithmetic-Progression Obstructions and Improved Large-Gap Bounds
 for the Unfair 0–1 Polynomial Conjecture"

Aligned with:
https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/Mathoverflow/339137.lean
-/

import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

open scoped Polynomial
open Finset

namespace Unfair01Structural

/-! ## Section 1: Core Definitions -/

/-- Upstream predicate from `FormalConjectures/Mathoverflow/339137.lean`:
every nonzero coefficient of `P` is equal to `1`. -/
def IsZeroOne (P : ℝ[X]) : Prop :=
  P.coeffs ⊆ {1}

/-- Nonnegative real coefficients predicate. -/
def IsNonneg (P : ℝ[X]) : Prop :=
  ∀ n : ℕ, 0 ≤ P.coeff n

/-- A 0–1 polynomial `f` is fair if every monic nonnegative factorization is into 0–1 polynomials. -/
def IsFair (f : ℝ[X]) : Prop :=
  ∀ g h : ℝ[X], g.Monic → h.Monic → IsNonneg g → IsNonneg h →
    f = g * h → IsZeroOne g ∧ IsZeroOne h

/-- A finite set of natural numbers contains no non-trivial 3-term arithmetic progression. -/
def ThreeAPFree (S : Finset ℕ) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a < b → b < c → a + c ≠ 2 * b

lemma isZeroOne_iff_coeff (P : ℝ[X]) :
    IsZeroOne P ↔ ∀ n : ℕ, P.coeff n = 0 ∨ P.coeff n = 1 := by
  constructor
  · intro h n
    by_cases h0 : P.coeff n = 0
    · exact Or.inl h0
    · right
      have hmem : P.coeff n ∈ P.coeffs := by
        simpa [Polynomial.mem_coeffs_iff] using ⟨n, h0, rfl⟩
      exact Finset.mem_singleton.mp (h hmem)
  · intro h c hc
    rw [Polynomial.mem_coeffs_iff] at hc
    rcases hc with ⟨n, hne, rfl⟩
    rcases h n with h0 | h1
    · exact False.elim (Polynomial.mem_support_iff.mp hne h0)
    · exact Finset.mem_singleton.mpr h1

/-! ## Section 2: Elementary Integer-Sum & Coefficient-Bound Helpers -/

lemma exists_nat_sum_of_zero_one {α : Type*} [DecidableEq α] (s : Finset α) (F : α → ℝ)
    (hF : ∀ x ∈ s, F x = 0 ∨ F x = 1) :
    ∃ z : ℕ, ∑ x ∈ s, F x = (z : ℝ) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert a s ha ih =>
    rcases ih (fun x hx => hF x (Finset.mem_insert_of_mem hx)) with ⟨z, hz⟩
    rw [Finset.sum_insert ha, hz]
    rcases hF a (Finset.mem_insert_self a s) with h0 | h1
    · exact ⟨z, by rw [h0, zero_add]⟩
    · exact ⟨z + 1, by rw [h1]; push_cast; ring⟩

lemma add_nat_eq_one_iff {x : ℝ} {z : ℕ} (hx0 : 0 < x) (_hx1 : x ≤ 1)
    (hsum : x + (z : ℝ) = 1) : x = 1 ∧ z = 0 := by
  cases z with
  | zero => simp at hsum; exact ⟨hsum, rfl⟩
  | succ k =>
    have hk : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
    linarith

lemma not_add_nat_eq_zero_or_one {x : ℝ} {z : ℕ} (hx0 : 0 < x) (hx1 : x < 1)
    (h : x + (z : ℝ) = 0 ∨ x + (z : ℝ) = 1) : False := by
  rcases h with h0 | h1
  · have hz : (0 : ℝ) ≤ (z : ℝ) := Nat.cast_nonneg z
    linarith
  · have ⟨hx_eq, _⟩ := add_nat_eq_one_iff hx0 (le_of_lt hx1) h1
    linarith

lemma mul_zero_one {a b : ℝ} (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1) :
    a * b = 0 ∨ a * b = 1 := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp

private lemma coeff_mul_zero' (g h : ℝ[X]) :
    (g * h).coeff 0 = g.coeff 0 * h.coeff 0 := by
  rw [Polynomial.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => g.coeff i * h.coeff j)]
  simp

lemma coeff_mul_term_le {f g h : ℝ[X]} (hgN : IsNonneg g) (hhN : IsNonneg h)
    (hmul : f = g * h) (i j : ℕ) :
    g.coeff i * h.coeff j ≤ f.coeff (i + j) := by
  rw [hmul, Polynomial.coeff_mul]
  have hmem : (i, j) ∈ Finset.antidiagonal (i + j) := Finset.mem_antidiagonal.mpr rfl
  exact Finset.single_le_sum (f := fun x : ℕ × ℕ => g.coeff x.1 * h.coeff x.2)
    (fun x _ => mul_nonneg (hgN x.1) (hhN x.2)) hmem

/-- Lemma 2.1 (Basic Coefficient Bounds, resolving `TODO(lezeau)`). -/
lemma coeff_bounds_of_factorization
    {f g h : ℝ[X]} (hf : IsZeroOne f) (hf0 : f.coeff 0 = 1)
    (hgM : g.Monic) (hhM : h.Monic) (hgN : IsNonneg g) (hhN : IsNonneg h)
    (hmul : f = g * h) :
    g.coeff 0 = 1 ∧ h.coeff 0 = 1 ∧
    (∀ i, g.coeff i ≤ 1) ∧ (∀ j, h.coeff j ≤ 1) := by
  have h0_mul : g.coeff 0 * h.coeff 0 = 1 := by
    have := congrArg (fun p : ℝ[X] => p.coeff 0) hmul
    simpa [hf0, coeff_mul_zero'] using this.symm
  have hg0_pos : 0 < g.coeff 0 := by
    by_contra hle
    have h0 : g.coeff 0 = 0 := le_antisymm (not_lt.mp hle) (hgN 0)
    rw [h0, zero_mul] at h0_mul
    norm_num at h0_mul
  have hh0_pos : 0 < h.coeff 0 := by
    by_contra hle
    have h0 : h.coeff 0 = 0 := le_antisymm (not_lt.mp hle) (hhN 0)
    rw [h0, mul_zero] at h0_mul
    norm_num at h0_mul
  have hle_f : ∀ n, f.coeff n ≤ 1 := by
    intro n
    rcases (isZeroOne_iff_coeff f).mp hf n with h0 | h1 <;> linarith
  have hh0_le : h.coeff 0 ≤ 1 := by
    have h1 := coeff_mul_term_le hgN hhN hmul g.natDegree 0
    rw [hgM.coeff_natDegree, one_mul, add_zero] at h1
    exact le_trans h1 (hle_f g.natDegree)
  have hg0_le : g.coeff 0 ≤ 1 := by
    have h1 := coeff_mul_term_le hgN hhN hmul 0 h.natDegree
    rw [hhM.coeff_natDegree, mul_one, zero_add] at h1
    exact le_trans h1 (hle_f h.natDegree)
  have hg0_eq : g.coeff 0 = 1 := by nlinarith
  have hh0_eq : h.coeff 0 = 1 := by nlinarith
  refine ⟨hg0_eq, hh0_eq, ?_, ?_⟩
  · intro i
    have h1 := coeff_mul_term_le hgN hhN hmul i 0
    rw [hh0_eq, mul_one, add_zero] at h1
    exact le_trans h1 (hle_f i)
  · intro j
    have h1 := coeff_mul_term_le hgN hhN hmul 0 j
    rw [hg0_eq, one_mul, zero_add] at h1
    exact le_trans h1 (hle_f j)

lemma coeff_add_le_of_pos
    {f g h : ℝ[X]} (hg0 : g.coeff 0 = 1) (hh0 : h.coeff 0 = 1)
    (hgN : IsNonneg g) (hhN : IsNonneg h) (hmul : f = g * h)
    {i : ℕ} (hi : 0 < i) :
    g.coeff i + h.coeff i ≤ f.coeff i := by
  rw [hmul, Polynomial.coeff_mul]
  have h1 : (i, 0) ∈ Finset.antidiagonal i := Finset.mem_antidiagonal.mpr (add_zero i)
  have h2 : (0, i) ∈ Finset.antidiagonal i := Finset.mem_antidiagonal.mpr (zero_add i)
  have hne : (i, 0) ≠ (0, i) := by
    intro heq
    have : i = 0 := congrArg Prod.fst heq
    omega
  have hsub : {(i, 0), (0, i)} ⊆ Finset.antidiagonal i := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have hsum := Finset.sum_le_sum_of_subset_of_nonneg hsub
    (fun x _ _ => mul_nonneg (hgN x.1) (hhN x.2))
  rw [Finset.sum_pair hne, hh0, hg0, mul_one, one_mul] at hsum
  exact hsum

lemma mem_support_add_of_pos {f g h : ℝ[X]} (hgN : IsNonneg g) (hhN : IsNonneg h)
    (hmul : f = g * h) {i j : ℕ} (hi : 0 < g.coeff i) (hj : 0 < h.coeff j) :
    i + j ∈ f.support := by
  rw [Polynomial.mem_support_iff]
  have hle := coeff_mul_term_le hgN hhN hmul i j
  have hpos : 0 < g.coeff i * h.coeff j := mul_pos hi hj
  linarith

lemma mem_support_of_left_pos {f g h : ℝ[X]} (hh0 : h.coeff 0 = 1)
    (hgN : IsNonneg g) (hhN : IsNonneg h) (hmul : f = g * h) {i : ℕ} (hi : 0 < g.coeff i) :
    i ∈ f.support := by
  have hmem := mem_support_add_of_pos hgN hhN hmul hi (by linarith : 0 < h.coeff 0)
  rwa [Nat.add_zero] at hmem

lemma mem_support_of_right_pos {f g h : ℝ[X]} (hg0 : g.coeff 0 = 1)
    (hgN : IsNonneg g) (hhN : IsNonneg h) (hmul : f = g * h) {j : ℕ} (hj : 0 < h.coeff j) :
    j ∈ f.support := by
  have hmem := mem_support_add_of_pos hgN hhN hmul (by linarith : 0 < g.coeff 0) hj
  rwa [Nat.zero_add] at hmem

/-- Lemma 2.1(4): if `g` is a 0–1 polynomial, then `h` is also a 0–1 polynomial. -/
lemma isZeroOne_right_of_left
    {f g h : ℝ[X]} (hf : IsZeroOne f) (hf0 : f.coeff 0 = 1)
    (hgM : g.Monic) (hhM : h.Monic) (hgN : IsNonneg g) (hhN : IsNonneg h)
    (hmul : f = g * h) (hg01 : IsZeroOne g) : IsZeroOne h := by
  have ⟨hg0, hh0, _, hh_le⟩ := coeff_bounds_of_factorization hf hf0 hgM hhM hgN hhN hmul
  rw [isZeroOne_iff_coeff]
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n = 0
    · subst hn; exact Or.inr hh0
    · have h01g := (isZeroOne_iff_coeff g).mp hg01
      have h01f := (isZeroOne_iff_coeff f).mp hf n
      have hsplit : f.coeff n = h.coeff n +
          ∑ x ∈ (Finset.antidiagonal n).erase (0, n), g.coeff x.1 * h.coeff x.2 := by
        rw [hmul, Polynomial.coeff_mul]
        have hmem : (0, n) ∈ Finset.antidiagonal n := Finset.mem_antidiagonal.mpr (zero_add n)
        rw [← Finset.add_sum_erase _ _ hmem, hg0, one_mul]
      have hsum_int : ∃ z : ℕ,
          ∑ x ∈ (Finset.antidiagonal n).erase (0, n), g.coeff x.1 * h.coeff x.2 = (z : ℝ) := by
        apply exists_nat_sum_of_zero_one
        intro x hx
        have hne : x ≠ (0, n) := (Finset.mem_erase.mp hx).1
        have hadd : x.1 + x.2 = n := Finset.mem_antidiagonal.mp (Finset.mem_erase.mp hx).2
        have hx2_lt : x.2 < n := by
          by_contra hge
          have hx2_eq : x.2 = n := by omega
          have hx1_eq : x.1 = 0 := by omega
          exact hne (Prod.ext hx1_eq hx2_eq)
        exact mul_zero_one (h01g x.1) (ih x.2 hx2_lt)
      rcases hsum_int with ⟨z, hz⟩
      rw [hz] at hsplit
      by_contra hnot
      rcases not_or.mp hnot with ⟨hnot0, hnot1⟩
      have hpos : 0 < h.coeff n := lt_of_le_of_ne (hhN n) (Ne.symm hnot0)
      have hlt : h.coeff n < 1 := lt_of_le_of_ne (hh_le n) hnot1
      exact not_add_nat_eq_zero_or_one hpos hlt (by rw [← hsplit]; exact h01f)

/-- Lemma 2.2 (First Non-Integer Index is a Double Pair). -/
lemma exists_first_double_pair
    {f g h : ℝ[X]} (hf : IsZeroOne f) (hf0 : f.coeff 0 = 1)
    (hgM : g.Monic) (hhM : h.Monic) (hgN : IsNonneg g) (hhN : IsNonneg h)
    (hmul : f = g * h) (hunfair : ¬ (IsZeroOne g ∧ IsZeroOne h)) :
    ∃ i₁ : ℕ, 0 < i₁ ∧
      (∀ j < i₁, (g.coeff j = 0 ∨ g.coeff j = 1) ∧ (h.coeff j = 0 ∨ h.coeff j = 1)) ∧
      0 < g.coeff i₁ ∧ g.coeff i₁ < 1 ∧
      0 < h.coeff i₁ ∧ h.coeff i₁ < 1 ∧
      g.coeff i₁ + h.coeff i₁ = 1 := by
  classical
  have ⟨hg0, hh0, hg_le, hh_le⟩ := coeff_bounds_of_factorization hf hf0 hgM hhM hgN hhN hmul
  let P : ℕ → Prop := fun i => ¬ ((g.coeff i = 0 ∨ g.coeff i = 1) ∧ (h.coeff i = 0 ∨ h.coeff i = 1))
  have hex : ∃ i, P i := by
    by_contra hall
    apply hunfair
    have hall' : ∀ i, (g.coeff i = 0 ∨ g.coeff i = 1) ∧ (h.coeff i = 0 ∨ h.coeff i = 1) :=
      fun i => not_not.mp (not_exists.mp hall i)
    exact ⟨(isZeroOne_iff_coeff g).mpr (fun i => (hall' i).1),
           (isZeroOne_iff_coeff h).mpr (fun i => (hall' i).2)⟩
  let i₁ := Nat.find hex
  have hi₁_spec : P i₁ := Nat.find_spec hex
  have hi₁_min : ∀ j < i₁, (g.coeff j = 0 ∨ g.coeff j = 1) ∧ (h.coeff j = 0 ∨ h.coeff j = 1) := by
    intro j hj
    exact not_not.mp (Nat.find_min hex hj)
  have hi₁_pos : 0 < i₁ := by
    by_contra hle
    have h0 : i₁ = 0 := by omega
    apply hi₁_spec
    rw [h0]
    exact ⟨Or.inr hg0, Or.inr hh0⟩
  have hsplit : f.coeff i₁ = (g.coeff i₁ + h.coeff i₁) +
      ∑ x ∈ ((Finset.antidiagonal i₁).erase (i₁, 0)).erase (0, i₁), g.coeff x.1 * h.coeff x.2 := by
    rw [hmul, Polynomial.coeff_mul]
    have h1 : (i₁, 0) ∈ Finset.antidiagonal i₁ := Finset.mem_antidiagonal.mpr (add_zero i₁)
    have hne : (0, i₁) ≠ (i₁, 0) := by
      intro heq; have := congrArg Prod.fst heq; omega
    have h2 : (0, i₁) ∈ (Finset.antidiagonal i₁).erase (i₁, 0) :=
      Finset.mem_erase.mpr ⟨hne, Finset.mem_antidiagonal.mpr (zero_add i₁)⟩
    rw [← Finset.add_sum_erase _ _ h1, ← Finset.add_sum_erase _ _ h2, hh0, hg0, mul_one, one_mul]
    ring
  have hsum_int : ∃ z : ℕ,
      ∑ x ∈ ((Finset.antidiagonal i₁).erase (i₁, 0)).erase (0, i₁), g.coeff x.1 * h.coeff x.2 = (z : ℝ) := by
    apply exists_nat_sum_of_zero_one
    intro x hx
    have hx2 := Finset.mem_erase.mp hx
    have hx1 := Finset.mem_erase.mp hx2.2
    have hadd : x.1 + x.2 = i₁ := Finset.mem_antidiagonal.mp hx1.2
    have hx1_lt : x.1 < i₁ := by
      by_contra hge
      exact hx1.1 (Prod.ext (by omega) (by omega))
    have hx2_lt : x.2 < i₁ := by
      by_contra hge
      exact hx2.1 (Prod.ext (by omega) (by omega))
    exact mul_zero_one (hi₁_min x.1 hx1_lt).1 (hi₁_min x.2 hx2_lt).2
  rcases hsum_int with ⟨z, hz⟩
  rw [hz] at hsplit
  have hsum_pos : 0 < g.coeff i₁ + h.coeff i₁ := by
    by_contra hle
    have hg_zero : g.coeff i₁ = 0 := by linarith [hgN i₁, hhN i₁]
    have hh_zero : h.coeff i₁ = 0 := by linarith [hgN i₁, hhN i₁]
    exact hi₁_spec ⟨Or.inl hg_zero, Or.inl hh_zero⟩
  have hsum_le : g.coeff i₁ + h.coeff i₁ ≤ 1 := by
    have hle := coeff_add_le_of_pos hg0 hh0 hgN hhN hmul hi₁_pos
    rcases (isZeroOne_iff_coeff f).mp hf i₁ with h0 | h1 <;> linarith
  have hfi₁ : f.coeff i₁ = 1 := by
    rcases (isZeroOne_iff_coeff f).mp hf i₁ with h0 | h1
    · have : (0 : ℝ) ≤ (z : ℝ) := Nat.cast_nonneg z
      linarith
    · exact h1
  rw [hfi₁] at hsplit
  have ⟨hadd_eq, _⟩ := add_nat_eq_one_iff hsum_pos hsum_le hsplit.symm
  have hg_pos : 0 < g.coeff i₁ := by
    by_contra hle
    have hg0' : g.coeff i₁ = 0 := le_antisymm (not_lt.mp hle) (hgN i₁)
    have hh1' : h.coeff i₁ = 1 := by linarith
    exact hi₁_spec ⟨Or.inl hg0', Or.inr hh1'⟩
  have hh_pos : 0 < h.coeff i₁ := by
    by_contra hle
    have hh0' : h.coeff i₁ = 0 := le_antisymm (not_lt.mp hle) (hhN i₁)
    have hg1' : g.coeff i₁ = 1 := by linarith
    exact hi₁_spec ⟨Or.inr hg1', Or.inl hh0'⟩
  exact ⟨i₁, hi₁_pos, hi₁_min, hg_pos, by linarith, hh_pos, by linarith, hadd_eq⟩

/-! ## Section 3: Theorem 1 — First Double-Pair Obstruction & 3-AP-Free Fairness -/

/-- Theorem 3.1 (First Double-Pair Obstruction):
If `f = g * h` is unfair with `f.coeff 0 = 1`, then `f.support.erase 0` contains a non-trivial 3-AP. -/
theorem exists_three_ap_of_unfair
    {f g h : ℝ[X]} (hf : IsZeroOne f) (hf0 : f.coeff 0 = 1)
    (hgM : g.Monic) (hhM : h.Monic) (hgN : IsNonneg g) (hhN : IsNonneg h)
    (hmul : f = g * h) (hunfair : ¬ (IsZeroOne g ∧ IsZeroOne h)) :
    ¬ ThreeAPFree (f.support.erase 0) := by
  classical
  intro h3ap
  have ⟨hg0, hh0, hg_le, hh_le⟩ := coeff_bounds_of_factorization hf hf0 hgM hhM hgN hhN hmul
  rcases exists_first_double_pair hf hf0 hgM hhM hgN hhN hmul hunfair with
    ⟨i₁, hi₁_pos, hi₁_min, hg_pos, hg_lt, hh_pos, hh_lt, hsum1⟩
  let Q : ℕ → Prop := fun m =>
    i₁ < m ∧ ¬ ((g.coeff m = 0 ∨ g.coeff m = 1) ∧ (h.coeff m = 0 ∨ h.coeff m = 1))
  have hex_m : ∃ m, Q m := by
    by_contra hall
    have hall' : ∀ m, i₁ < m →
        (g.coeff m = 0 ∨ g.coeff m = 1) ∧ (h.coeff m = 0 ∨ h.coeff m = 1) := by
      intro m hgt
      by_contra hnot
      exact hall ⟨m, hgt, hnot⟩
    have hsplit : f.coeff (2 * i₁) = g.coeff i₁ * h.coeff i₁ +
        ∑ x ∈ (Finset.antidiagonal (2 * i₁)).erase (i₁, i₁), g.coeff x.1 * h.coeff x.2 := by
      rw [hmul, Polynomial.coeff_mul]
      have hmem : (i₁, i₁) ∈ Finset.antidiagonal (2 * i₁) :=
        Finset.mem_antidiagonal.mpr (by omega)
      rw [← Finset.add_sum_erase _ _ hmem]
    have hsum_int : ∃ z : ℕ,
        ∑ x ∈ (Finset.antidiagonal (2 * i₁)).erase (i₁, i₁), g.coeff x.1 * h.coeff x.2 = (z : ℝ) := by
      apply exists_nat_sum_of_zero_one
      intro x hx
      have hne : x ≠ (i₁, i₁) := (Finset.mem_erase.mp hx).1
      have hadd : x.1 + x.2 = 2 * i₁ := Finset.mem_antidiagonal.mp (Finset.mem_erase.mp hx).2
      have hx1_ne : x.1 ≠ i₁ := by
        intro h1; exact hne (Prod.ext h1 (by omega))
      have hx2_ne : x.2 ≠ i₁ := by
        intro h2; exact hne (Prod.ext (by omega) h2)
      have hx1_01 : g.coeff x.1 = 0 ∨ g.coeff x.1 = 1 := by
        rcases lt_or_gt_of_ne hx1_ne with hlt | hgt
        · exact (hi₁_min x.1 hlt).1
        · exact (hall' x.1 hgt).1
      have hx2_01 : h.coeff x.2 = 0 ∨ h.coeff x.2 = 1 := by
        rcases lt_or_gt_of_ne hx2_ne with hlt | hgt
        · exact (hi₁_min x.2 hlt).2
        · exact (hall' x.2 hgt).2
      exact mul_zero_one hx1_01 hx2_01
    rcases hsum_int with ⟨z, hz⟩
    rw [hz] at hsplit
    have hprod_pos : 0 < g.coeff i₁ * h.coeff i₁ := mul_pos hg_pos hh_pos
    have hprod_lt : g.coeff i₁ * h.coeff i₁ < 1 := by nlinarith
    exact not_add_nat_eq_zero_or_one hprod_pos hprod_lt
      (by rw [← hsplit]; exact (isZeroOne_iff_coeff f).mp hf (2 * i₁))
  let m₁ := Nat.find hex_m
  have hm₁_spec : Q m₁ := Nat.find_spec hex_m
  have hm₁_gt : i₁ < m₁ := hm₁_spec.1
  have hm₁_nonint := hm₁_spec.2
  have hm₁_min : ∀ m, i₁ < m → m < m₁ →
      (g.coeff m = 0 ∨ g.coeff m = 1) ∧ (h.coeff m = 0 ∨ h.coeff m = 1) := by
    intro m hgt' hltm
    by_contra hnot
    exact Nat.find_min hex_m hltm ⟨hgt', hnot⟩
  have hm₁_le : m₁ ≤ 2 * i₁ := by
    by_contra hgt
    have hgt : 2 * i₁ < m₁ := Nat.lt_of_not_ge hgt
    have hsplit : f.coeff (2 * i₁) = g.coeff i₁ * h.coeff i₁ +
        ∑ x ∈ (Finset.antidiagonal (2 * i₁)).erase (i₁, i₁), g.coeff x.1 * h.coeff x.2 := by
      rw [hmul, Polynomial.coeff_mul]
      have hmem : (i₁, i₁) ∈ Finset.antidiagonal (2 * i₁) :=
        Finset.mem_antidiagonal.mpr (by omega)
      rw [← Finset.add_sum_erase _ _ hmem]
    have hsum_int : ∃ z : ℕ,
        ∑ x ∈ (Finset.antidiagonal (2 * i₁)).erase (i₁, i₁), g.coeff x.1 * h.coeff x.2 = (z : ℝ) := by
      apply exists_nat_sum_of_zero_one
      intro x hx
      have hne : x ≠ (i₁, i₁) := (Finset.mem_erase.mp hx).1
      have hadd : x.1 + x.2 = 2 * i₁ := Finset.mem_antidiagonal.mp (Finset.mem_erase.mp hx).2
      have hx1_ne : x.1 ≠ i₁ := by intro h1; exact hne (Prod.ext h1 (by omega))
      have hx2_ne : x.2 ≠ i₁ := by intro h2; exact hne (Prod.ext (by omega) h2)
      have hx1_01 : g.coeff x.1 = 0 ∨ g.coeff x.1 = 1 := by
        rcases lt_or_gt_of_ne hx1_ne with hlt | hgt'
        · exact (hi₁_min x.1 hlt).1
        · exact (hm₁_min x.1 hgt' (by omega)).1
      have hx2_01 : h.coeff x.2 = 0 ∨ h.coeff x.2 = 1 := by
        rcases lt_or_gt_of_ne hx2_ne with hlt | hgt'
        · exact (hi₁_min x.2 hlt).2
        · exact (hm₁_min x.2 hgt' (by omega)).2
      exact mul_zero_one hx1_01 hx2_01
    rcases hsum_int with ⟨z, hz⟩
    rw [hz] at hsplit
    exact not_add_nat_eq_zero_or_one (mul_pos hg_pos hh_pos) (by nlinarith)
      (by rw [← hsplit]; exact (isZeroOne_iff_coeff f).mp hf (2 * i₁))
  have hm₁_pos_or : 0 < g.coeff m₁ ∨ 0 < h.coeff m₁ := by
    by_contra hnot
    rcases not_or.mp hnot with ⟨h1, h2⟩
    exact hm₁_nonint ⟨Or.inl (le_antisymm (not_lt.mp h1) (hgN m₁)),
      Or.inl (le_antisymm (not_lt.mp h2) (hhN m₁))⟩
  have hi₁_mem : i₁ ∈ f.support.erase 0 :=
    Finset.mem_erase.mpr ⟨by omega, mem_support_of_left_pos hh0 hgN hhN hmul hg_pos⟩
  have h2i₁_mem : 2 * i₁ ∈ f.support.erase 0 := by
    refine Finset.mem_erase.mpr ⟨by omega, ?_⟩
    simpa [two_mul] using mem_support_add_of_pos hgN hhN hmul hg_pos hh_pos
  have hm₁_mem : m₁ ∈ f.support.erase 0 := by
    refine Finset.mem_erase.mpr ⟨by omega, ?_⟩
    rcases hm₁_pos_or with hgp | hhp
    · exact mem_support_of_left_pos hh0 hgN hhN hmul hgp
    · exact mem_support_of_right_pos hg0 hgN hhN hmul hhp
  have hm₁_add_mem : m₁ + i₁ ∈ f.support.erase 0 := by
    refine Finset.mem_erase.mpr ⟨by omega, ?_⟩
    rcases hm₁_pos_or with hgp | hhp
    · exact mem_support_add_of_pos hgN hhN hmul hgp hh_pos
    · simpa [add_comm] using mem_support_add_of_pos hgN hhN hmul hg_pos hhp
  -- Case 1: m₁ = 2 * i₁ gives 3-AP {i₁, 2*i₁, 3*i₁}
  by_cases hcase1 : m₁ = 2 * i₁
  · rw [hcase1] at hm₁_add_mem
    exact h3ap i₁ hi₁_mem (2 * i₁) h2i₁_mem (2 * i₁ + i₁) hm₁_add_mem
      (by omega) (by omega) (by omega)
  · have hm₁_lt : m₁ < 2 * i₁ := by omega
    -- Case 2: m₁ is a double pair -> 3-AP {2*i₁, m₁ + i₁, 2*m₁}
    by_cases hcase2 : 0 < g.coeff m₁ ∧ 0 < h.coeff m₁
    · have h2m₁_mem : 2 * m₁ ∈ f.support.erase 0 := by
        refine Finset.mem_erase.mpr ⟨by omega, ?_⟩
        simpa [two_mul] using mem_support_add_of_pos hgN hhN hmul hcase2.1 hcase2.2
      exact h3ap (2 * i₁) h2i₁_mem (m₁ + i₁) hm₁_add_mem (2 * m₁) h2m₁_mem
        (by omega) (by omega) (by omega)
    -- Case 3: m₁ is a half pair -> m₁ - i₁ ∈ f.support.erase 0 -> 3-AP {m₁ - i₁, m₁, m₁ + i₁}
    · have hhalf_pos : 0 < g.coeff m₁ + h.coeff m₁ := by
        rcases hm₁_pos_or with hgp | hhp <;> linarith [hgN m₁, hhN m₁]
      have hhalf_lt : g.coeff m₁ + h.coeff m₁ < 1 := by
        rcases hm₁_pos_or with hgp | hhp
        · have hh0' : h.coeff m₁ = 0 := by
            have hle : h.coeff m₁ ≤ 0 := by
              by_contra hgt'; exact hcase2 ⟨hgp, lt_of_not_ge hgt'⟩
            exact le_antisymm hle (hhN m₁)
          have hglt : g.coeff m₁ < 1 := by
            by_contra hge
            have hg1 : g.coeff m₁ = 1 := le_antisymm (hg_le m₁) (not_lt.mp hge)
            exact hm₁_nonint ⟨Or.inr hg1, Or.inl hh0'⟩
          linarith
        · have hg0' : g.coeff m₁ = 0 := by
            have hle : g.coeff m₁ ≤ 0 := by
              by_contra hgt'; exact hcase2 ⟨lt_of_not_ge hgt', hhp⟩
            exact le_antisymm hle (hgN m₁)
          have hhlt : h.coeff m₁ < 1 := by
            by_contra hge
            have hh1 : h.coeff m₁ = 1 := le_antisymm (hh_le m₁) (not_lt.mp hge)
            exact hm₁_nonint ⟨Or.inl hg0', Or.inr hh1⟩
          linarith
      have hdiff_pos : 0 < g.coeff (m₁ - i₁) ∨ 0 < h.coeff (m₁ - i₁) := by
        by_contra hzero
        rcases not_or.mp hzero with ⟨hz1, hz2⟩
        have hgd0 : g.coeff (m₁ - i₁) = 0 := le_antisymm (not_lt.mp hz1) (hgN (m₁ - i₁))
        have hhd0 : h.coeff (m₁ - i₁) = 0 := le_antisymm (not_lt.mp hz2) (hhN (m₁ - i₁))
        have hsplit : f.coeff m₁ = (g.coeff m₁ + h.coeff m₁) +
            ∑ x ∈ ((Finset.antidiagonal m₁).erase (m₁, 0)).erase (0, m₁),
              g.coeff x.1 * h.coeff x.2 := by
          rw [hmul, Polynomial.coeff_mul]
          have h1 : (m₁, 0) ∈ Finset.antidiagonal m₁ := Finset.mem_antidiagonal.mpr (add_zero m₁)
          have hne : (0, m₁) ≠ (m₁, 0) := by
            intro heq; have := congrArg Prod.fst heq; omega
          have h2 : (0, m₁) ∈ (Finset.antidiagonal m₁).erase (m₁, 0) :=
            Finset.mem_erase.mpr ⟨hne, Finset.mem_antidiagonal.mpr (zero_add m₁)⟩
          rw [← Finset.add_sum_erase _ _ h1, ← Finset.add_sum_erase _ _ h2, hh0, hg0, mul_one, one_mul]
          ring
        have hsum_int : ∃ z : ℕ,
            ∑ x ∈ ((Finset.antidiagonal m₁).erase (m₁, 0)).erase (0, m₁),
              g.coeff x.1 * h.coeff x.2 = (z : ℝ) := by
          apply exists_nat_sum_of_zero_one
          intro x hx
          have hx2 := Finset.mem_erase.mp hx
          have hx1 := Finset.mem_erase.mp hx2.2
          have hadd : x.1 + x.2 = m₁ := Finset.mem_antidiagonal.mp hx1.2
          have hx1_lt : x.1 < m₁ := by
            by_contra hge; exact hx1.1 (Prod.ext (by omega) (by omega))
          have hx2_lt : x.2 < m₁ := by
            by_contra hge; exact hx2.1 (Prod.ext (by omega) (by omega))
          by_cases h1 : x.1 = i₁
          · have h2 : x.2 = m₁ - i₁ := by omega
            rw [h2, hhd0, mul_zero]; exact Or.inl rfl
          · by_cases h2 : x.2 = i₁
            · have h1' : x.1 = m₁ - i₁ := by omega
              rw [h1', hgd0, zero_mul]; exact Or.inl rfl
            · have hx1_01 : g.coeff x.1 = 0 ∨ g.coeff x.1 = 1 := by
                rcases lt_or_gt_of_ne h1 with hlt | hgt'
                · exact (hi₁_min x.1 hlt).1
                · exact (hm₁_min x.1 hgt' hx1_lt).1
              have hx2_01 : h.coeff x.2 = 0 ∨ h.coeff x.2 = 1 := by
                rcases lt_or_gt_of_ne h2 with hlt | hgt'
                · exact (hi₁_min x.2 hlt).2
                · exact (hm₁_min x.2 hgt' hx2_lt).2
              exact mul_zero_one hx1_01 hx2_01
        rcases hsum_int with ⟨z, hz⟩
        rw [hz] at hsplit
        exact not_add_nat_eq_zero_or_one hhalf_pos hhalf_lt
          (by rw [← hsplit]; exact (isZeroOne_iff_coeff f).mp hf m₁)
      have hdiff_mem : m₁ - i₁ ∈ f.support.erase 0 := by
        refine Finset.mem_erase.mpr ⟨by omega, ?_⟩
        rcases hdiff_pos with hgp | hhp
        · exact mem_support_of_left_pos hh0 hgN hhN hmul hgp
        · exact mem_support_of_right_pos hg0 hgN hhN hmul hhp
      exact h3ap (m₁ - i₁) hdiff_mem m₁ hm₁_mem (m₁ + i₁) hm₁_add_mem
        (by omega) (by omega) (by omega)

/-- Corollary 3.2: Every 0–1 polynomial with 3-AP-free punctured support is fair. -/
theorem fair_of_threeAPFree_punctured
    {f : ℝ[X]} (hf : IsZeroOne f) (hf0 : f.coeff 0 = 1)
    (h3ap : ThreeAPFree (f.support.erase 0)) :
    IsFair f := by
  intro g h hgM hhM hgN hhN hmul
  by_contra hunfair
  exact exists_three_ap_of_unfair hf hf0 hgM hhM hgN hhN hmul hunfair h3ap

/-! ## Section 4: Proposition 4.1 & Corollary 4.2 — Low-Degree Fairness -/

private lemma revAt_gt_of_gt {N i : ℕ} (hi : N < i) : N < Polynomial.revAt N i := by
  by_contra hle
  have hle' : Polynomial.revAt N i ≤ N := not_lt.mp hle
  set j := Polynomial.revAt N i with hj
  have h1 : Polynomial.revAt N (N - j) = j := by
    have hsub : N - j ≤ N := Nat.sub_le N j
    simp [hsub, Nat.sub_sub_self hle']
  have heq : N - j = i := (Polynomial.revAt N).injective (h1.trans hj.symm)
  omega

private lemma coeff_reverse_eq (p : ℝ[X]) (i : ℕ) :
    p.reverse.coeff i = if i ≤ p.natDegree then p.coeff (p.natDegree - i) else 0 := by
  by_cases hi : i ≤ p.natDegree
  · simp [hi, Polynomial.coeff_reverse]
  · simp only [hi, ↓reduceIte, Polynomial.coeff_reverse]
    exact Polynomial.coeff_eq_zero_of_natDegree_lt (revAt_gt_of_gt (not_le.mp hi))

private lemma natDegree_reverse_le' (p : ℝ[X]) : p.reverse.natDegree ≤ p.natDegree := by
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  rw [coeff_reverse_eq, if_neg (not_le.mpr hi)]

/-- Reciprocal factorization helper (Lemma 2.3): reversing `f = g * h` preserves all hypotheses. -/
lemma reverse_factorization
    {f g h : ℝ[X]} (hf : IsZeroOne f) (hf0 : f.coeff 0 = 1)
    (hgM : g.Monic) (hhM : h.Monic) (hgN : IsNonneg g) (hhN : IsNonneg h)
    (hmul : f = g * h) :
    IsZeroOne f.reverse ∧ f.reverse.coeff 0 = 1 ∧
    g.reverse.Monic ∧ h.reverse.Monic ∧
    IsNonneg g.reverse ∧ IsNonneg h.reverse ∧
    f.reverse = g.reverse * h.reverse ∧
    g.reverse.natDegree = g.natDegree := by
  have ⟨hg0, hh0, _, _⟩ := coeff_bounds_of_factorization hf hf0 hgM hhM hgN hhN hmul
  have hfM : f.Monic := by rw [hmul]; exact hgM.mul hhM
  have hg_rev_deg : g.reverse.natDegree = g.natDegree := by
    apply le_antisymm (natDegree_reverse_le' g)
    apply Polynomial.le_natDegree_of_ne_zero
    rw [coeff_reverse_eq, if_pos le_rfl, Nat.sub_self, hg0]
    norm_num
  have hh_rev_deg : h.reverse.natDegree = h.natDegree := by
    apply le_antisymm (natDegree_reverse_le' h)
    apply Polynomial.le_natDegree_of_ne_zero
    rw [coeff_reverse_eq, if_pos le_rfl, Nat.sub_self, hh0]
    norm_num
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, hg_rev_deg⟩
  · rw [isZeroOne_iff_coeff]
    intro i
    rw [coeff_reverse_eq]
    split_ifs
    · exact (isZeroOne_iff_coeff f).mp hf (f.natDegree - i)
    · exact Or.inl rfl
  · rw [coeff_reverse_eq, if_pos (Nat.zero_le _), Nat.sub_zero, hfM.coeff_natDegree]
  · rw [Polynomial.Monic, Polynomial.leadingCoeff, hg_rev_deg, coeff_reverse_eq, if_pos le_rfl,
      Nat.sub_self, hg0]
  · rw [Polynomial.Monic, Polynomial.leadingCoeff, hh_rev_deg, coeff_reverse_eq, if_pos le_rfl,
      Nat.sub_self, hh0]
  · intro i; rw [coeff_reverse_eq]; split_ifs <;> [exact hgN _; exact le_rfl]
  · intro i; rw [coeff_reverse_eq]; split_ifs <;> [exact hhN _; exact le_rfl]
  · rw [hmul, Polynomial.reverse_mul_of_domain]

/-- Equation (1): For `r = g.natDegree`, `g.coeff (r - j) * h.coeff j = 0` for all `1 ≤ j ≤ r`. -/
lemma coeff_antidiag_natDegree_eq_zero
    {f g h : ℝ[X]} (hf : IsZeroOne f) (hf0 : f.coeff 0 = 1)
    (hgM : g.Monic) (hhM : h.Monic) (hgN : IsNonneg g) (hhN : IsNonneg h)
    (hmul : f = g * h) {j : ℕ} (hj1 : 1 ≤ j) (hjr : j ≤ g.natDegree) :
    g.coeff (g.natDegree - j) * h.coeff j = 0 := by
  have ⟨_, hh0, _, _⟩ := coeff_bounds_of_factorization hf hf0 hgM hhM hgN hhN hmul
  have hle_f : f.coeff g.natDegree ≤ 1 := by
    rcases (isZeroOne_iff_coeff f).mp hf g.natDegree with h0 | h1 <;> linarith
  have hpair : g.coeff g.natDegree * h.coeff 0 + g.coeff (g.natDegree - j) * h.coeff j ≤
      f.coeff g.natDegree := by
    rw [hmul, Polynomial.coeff_mul]
    have h1 : (g.natDegree, 0) ∈ Finset.antidiagonal g.natDegree :=
      Finset.mem_antidiagonal.mpr (add_zero _)
    have h2 : (g.natDegree - j, j) ∈ Finset.antidiagonal g.natDegree :=
      Finset.mem_antidiagonal.mpr (Nat.sub_add_cancel hjr)
    have hne : (g.natDegree, 0) ≠ (g.natDegree - j, j) := by
      intro heq; have := congrArg Prod.snd heq; omega
    have hsub : {(g.natDegree, 0), (g.natDegree - j, j)} ⊆ Finset.antidiagonal g.natDegree := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have hsum := Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun x _ _ => mul_nonneg (hgN x.1) (hhN x.2))
    rwa [Finset.sum_pair hne] at hsum
  rw [hgM.coeff_natDegree, hh0, mul_one] at hpair
  have hnn : 0 ≤ g.coeff (g.natDegree - j) * h.coeff j := mul_nonneg (hgN _) (hhN _)
  linarith

private lemma coeff_mul_one (g h : ℝ[X]) :
    (g * h).coeff 1 = g.coeff 0 * h.coeff 1 + g.coeff 1 * h.coeff 0 := by
  rw [Polynomial.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => g.coeff i * h.coeff j)]
  simp [Finset.sum_range_succ]

private lemma coeff_mul_two (g h : ℝ[X]) :
    (g * h).coeff 2 = g.coeff 0 * h.coeff 2 + g.coeff 1 * h.coeff 1 + g.coeff 2 * h.coeff 0 := by
  rw [Polynomial.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => g.coeff i * h.coeff j)]
  simp [Finset.sum_range_succ]

private lemma coeff_mul_three (g h : ℝ[X]) :
    (g * h).coeff 3 = g.coeff 0 * h.coeff 3 + g.coeff 1 * h.coeff 2 +
      g.coeff 2 * h.coeff 1 + g.coeff 3 * h.coeff 0 := by
  rw [Polynomial.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => g.coeff i * h.coeff j)]
  simp [Finset.sum_range_succ]

private lemma deg3_not_b1_mem_Ioo
    {f g h : ℝ[X]} (hf : IsZeroOne f) (hf0 : f.coeff 0 = 1)
    (hgM : g.Monic) (hhM : h.Monic) (hgN : IsNonneg g) (hhN : IsNonneg h)
    (hmul : f = g * h) (hdeg : g.natDegree = 3)
    (hb1_pos : 0 < g.coeff 1) (hb1_lt : g.coeff 1 < 1) : False := by
  have ⟨hg0, hh0, _, _⟩ := coeff_bounds_of_factorization hf hf0 hgM hhM hgN hhN hmul
  have ha1 : f.coeff 1 = g.coeff 1 + h.coeff 1 := by
    rw [hmul, coeff_mul_one, hg0, hh0, one_mul, mul_one]; ring
  have hc1_eq : h.coeff 1 = 1 - g.coeff 1 := by
    rcases (isZeroOne_iff_coeff f).mp hf 1 with h0 | h1 <;> linarith [hhN 1]
  have hc1_pos : 0 < h.coeff 1 := by linarith
  have h21 : g.coeff 2 * h.coeff 1 = 0 := by
    simpa [hdeg] using coeff_antidiag_natDegree_eq_zero hf hf0 hgM hhM hgN hhN hmul
      (j := 1) (by omega) (by omega)
  have h12 : g.coeff 1 * h.coeff 2 = 0 := by
    simpa [hdeg] using coeff_antidiag_natDegree_eq_zero hf hf0 hgM hhM hgN hhN hmul
      (j := 2) (by omega) (by omega)
  have hb2 : g.coeff 2 = 0 := (mul_eq_zero.mp h21).resolve_right (ne_of_gt hc1_pos)
  have hc2 : h.coeff 2 = 0 := (mul_eq_zero.mp h12).resolve_left (ne_of_gt hb1_pos)
  have ha2 : f.coeff 2 = g.coeff 1 * h.coeff 1 := by
    rw [hmul, coeff_mul_two, hg0, hh0, hb2, hc2]; ring
  have hprod_pos : 0 < g.coeff 1 * h.coeff 1 := mul_pos hb1_pos hc1_pos
  have hprod_lt : g.coeff 1 * h.coeff 1 < 1 := by nlinarith
  rcases (isZeroOne_iff_coeff f).mp hf 2 with h0 | h1 <;> linarith

private lemma deg4_not_b1_mem_Ioo
    {f g h : ℝ[X]} (hf : IsZeroOne f) (hf0 : f.coeff 0 = 1)
    (hgM : g.Monic) (hhM : h.Monic) (hgN : IsNonneg g) (hhN : IsNonneg h)
    (hmul : f = g * h) (hdeg : g.natDegree = 4)
    (hb1_pos : 0 < g.coeff 1) (hb1_lt : g.coeff 1 < 1) : False := by
  have ⟨hg0, hh0, _, _⟩ := coeff_bounds_of_factorization hf hf0 hgM hhM hgN hhN hmul
  have ha1 : f.coeff 1 = g.coeff 1 + h.coeff 1 := by
    rw [hmul, coeff_mul_one, hg0, hh0, one_mul, mul_one]; ring
  have hc1_eq : h.coeff 1 = 1 - g.coeff 1 := by
    rcases (isZeroOne_iff_coeff f).mp hf 1 with h0 | h1 <;> linarith [hhN 1]
  have hc1_pos : 0 < h.coeff 1 := by linarith
  have hc1_lt : h.coeff 1 < 1 := by linarith
  have h31 : g.coeff 3 * h.coeff 1 = 0 := by
    simpa [hdeg] using coeff_antidiag_natDegree_eq_zero hf hf0 hgM hhM hgN hhN hmul
      (j := 1) (by omega) (by omega)
  have h22 : g.coeff 2 * h.coeff 2 = 0 := by
    simpa [hdeg] using coeff_antidiag_natDegree_eq_zero hf hf0 hgM hhM hgN hhN hmul
      (j := 2) (by omega) (by omega)
  have h13 : g.coeff 1 * h.coeff 3 = 0 := by
    simpa [hdeg] using coeff_antidiag_natDegree_eq_zero hf hf0 hgM hhM hgN hhN hmul
      (j := 3) (by omega) (by omega)
  have hb3 : g.coeff 3 = 0 := (mul_eq_zero.mp h31).resolve_right (ne_of_gt hc1_pos)
  have hc3 : h.coeff 3 = 0 := (mul_eq_zero.mp h13).resolve_left (ne_of_gt hb1_pos)
  have ha2 : f.coeff 2 = h.coeff 2 + g.coeff 1 * h.coeff 1 + g.coeff 2 := by
    rw [hmul, coeff_mul_two, hg0, hh0]; ring
  have hprod_pos : 0 < g.coeff 1 * h.coeff 1 := mul_pos hb1_pos hc1_pos
  have hprod_lt : g.coeff 1 * h.coeff 1 < 1 := by nlinarith
  have hsum2 : g.coeff 2 + h.coeff 2 = 1 - g.coeff 1 * h.coeff 1 := by
    rcases (isZeroOne_iff_coeff f).mp hf 2 with h0 | h1 <;> linarith [hgN 2, hhN 2]
  have ha3 : f.coeff 3 = g.coeff 1 * h.coeff 2 + g.coeff 2 * h.coeff 1 := by
    rw [hmul, coeff_mul_three, hg0, hh0, hb3, hc3]; ring
  rcases mul_eq_zero.mp h22 with hb2 | hc2
  · have hc2_pos : 0 < h.coeff 2 := by linarith
    have hc2_lt : h.coeff 2 < 1 := by linarith
    rw [hb2, zero_mul, add_zero] at ha3
    have h3_pos : 0 < g.coeff 1 * h.coeff 2 := mul_pos hb1_pos hc2_pos
    have h3_lt : g.coeff 1 * h.coeff 2 < 1 := by nlinarith
    rcases (isZeroOne_iff_coeff f).mp hf 3 with h0 | h1 <;> linarith
  · have hb2_pos : 0 < g.coeff 2 := by linarith
    have hb2_lt : g.coeff 2 < 1 := by linarith
    rw [hc2, mul_zero, zero_add] at ha3
    have h3_pos : 0 < g.coeff 2 * h.coeff 1 := mul_pos hb2_pos hc1_pos
    have h3_lt : g.coeff 2 * h.coeff 1 < 1 := by nlinarith
    rcases (isZeroOne_iff_coeff f).mp hf 3 with h0 | h1 <;> linarith

/-- Proposition 4.1: Any monic nonnegative factorization of a 0–1 polynomial with a factor
of degree at most 4 is fair. -/
theorem fair_of_natDegree_le_four
    {f g h : ℝ[X]} (hf : IsZeroOne f) (hf0 : f.coeff 0 = 1)
    (hgM : g.Monic) (hhM : h.Monic) (hgN : IsNonneg g) (hhN : IsNonneg h)
    (hmul : f = g * h) (hdeg : g.natDegree ≤ 4) :
    IsZeroOne g ∧ IsZeroOne h := by
  have hg01 : IsZeroOne g := by
    have ⟨hg0, hh0, hg_le, _⟩ := coeff_bounds_of_factorization hf hf0 hgM hhM hgN hhN hmul
    rw [isZeroOne_iff_coeff]
    intro i
    by_cases hi0 : i = 0
    · subst hi0; exact Or.inr hg0
    by_cases hir : i = g.natDegree
    · subst hir; exact Or.inr hgM.coeff_natDegree
    by_cases higt : g.natDegree < i
    · exact Or.inl (Polynomial.coeff_eq_zero_of_natDegree_lt higt)
    have hilt : i < g.natDegree := by omega
    have hi_pos : 1 ≤ i := by omega
    by_contra hnot
    rcases not_or.mp hnot with ⟨hnot0, hnot1⟩
    have hbi_pos : 0 < g.coeff i := lt_of_le_of_ne (hgN i) (Ne.symm hnot0)
    have hbi_lt : g.coeff i < 1 := lt_of_le_of_ne (hg_le i) hnot1
    have hrev := reverse_factorization hf hf0 hgM hhM hgN hhN hmul
    rcases hrev with ⟨hfR, hfR0, hgRM, hhRM, hgRN, hhRN, hmulR, hgRdeg⟩
    interval_cases hr : g.natDegree
    · omega
    · omega
    · have hi1 : i = 1 := by omega
      subst hi1
      have h11 : g.coeff 1 * h.coeff 1 = 0 := by
        simpa [hr] using coeff_antidiag_natDegree_eq_zero hf hf0 hgM hhM hgN hhN hmul
          (j := 1) (by omega) (by omega)
      have hc1 : h.coeff 1 = 0 := (mul_eq_zero.mp h11).resolve_left (ne_of_gt hbi_pos)
      have ha1 : f.coeff 1 = g.coeff 1 := by
        rw [hmul, coeff_mul_one, hg0, hh0, hc1]; ring
      rcases (isZeroOne_iff_coeff f).mp hf 1 with h0 | h1 <;> linarith
    · interval_cases i
      · exact deg3_not_b1_mem_Ioo hf hf0 hgM hhM hgN hhN hmul hr hbi_pos hbi_lt
      · have hb1R : g.reverse.coeff 1 = g.coeff 2 := by
          rw [coeff_reverse_eq, if_pos (by omega), hr]
        exact deg3_not_b1_mem_Ioo hfR hfR0 hgRM hhRM hgRN hhRN hmulR (by omega)
          (by rw [hb1R]; exact hbi_pos) (by rw [hb1R]; exact hbi_lt)
    · interval_cases i
      · exact deg4_not_b1_mem_Ioo hf hf0 hgM hhM hgN hhN hmul hr hbi_pos hbi_lt
      · have h22 : g.coeff 2 * h.coeff 2 = 0 := by
          simpa [hr] using coeff_antidiag_natDegree_eq_zero hf hf0 hgM hhM hgN hhN hmul
            (j := 2) (by omega) (by omega)
        have hc2 : h.coeff 2 = 0 := (mul_eq_zero.mp h22).resolve_left (ne_of_gt hbi_pos)
        have hb1_01 : g.coeff 1 = 0 ∨ g.coeff 1 = 1 := by
          by_contra h1not
          rcases not_or.mp h1not with ⟨h1not0, h1not1⟩
          exact deg4_not_b1_mem_Ioo hf hf0 hgM hhM hgN hhN hmul hr
            (lt_of_le_of_ne (hgN 1) (Ne.symm h1not0))
            (lt_of_le_of_ne (hg_le 1) h1not1)
        have hb1c1 : g.coeff 1 * h.coeff 1 = 0 := by
          rcases hb1_01 with h0 | h1
          · rw [h0, zero_mul]
          · have hle := coeff_add_le_of_pos hg0 hh0 hgN hhN hmul (i := 1) (by omega)
            have hf1_le : f.coeff 1 ≤ 1 := by
              rcases (isZeroOne_iff_coeff f).mp hf 1 with hf0' | hf1' <;> linarith
            have hc1 : h.coeff 1 = 0 := by linarith [hhN 1]
            rw [hc1, mul_zero]
        have ha2 : f.coeff 2 = g.coeff 2 := by
          rw [hmul, coeff_mul_two, hg0, hh0, hc2, hb1c1]; ring
        rcases (isZeroOne_iff_coeff f).mp hf 2 with h0 | h1 <;> linarith
      · have hb1R : g.reverse.coeff 1 = g.coeff 3 := by
          rw [coeff_reverse_eq, if_pos (by omega), hr]
        exact deg4_not_b1_mem_Ioo hfR hfR0 hgRM hhRM hgRN hhRN hmulR (by omega)
          (by rw [hb1R]; exact hbi_pos) (by rw [hb1R]; exact hbi_lt)
  exact ⟨hg01, isZeroOne_right_of_left hf hf0 hgM hhM hgN hhN hmul hg01⟩

/-- Corollary 4.2: Every 0–1 polynomial of degree at most 9 is unconditionally fair. -/
theorem fair_of_natDegree_le_nine
    {f : ℝ[X]} (hf : IsZeroOne f) (hf0 : f.coeff 0 = 1) (hdeg : f.natDegree ≤ 9) :
    IsFair f := by
  intro g h hgM hhM hgN hhN hmul
  have hsum : g.natDegree + h.natDegree = f.natDegree := by
    rw [hmul, Polynomial.natDegree_mul hgM.ne_zero hhM.ne_zero]
  by_cases hg4 : g.natDegree ≤ 4
  · exact fair_of_natDegree_le_four hf hf0 hgM hhM hgN hhN hmul hg4
  · have hh4 : h.natDegree ≤ 4 := by omega
    have hmul' : f = h * g := by rw [mul_comm, hmul]
    exact (fair_of_natDegree_le_four hf hf0 hhM hgM hhN hgN hmul' hh4).symm

/-! ## Section 5: Theorem 5.1 & Corollary 5.2 — Improved Large-Gap Tail Reduction -/

/-- Low-degree truncation of `P` keeping terms of degree `≤ d`. -/
noncomputable def lowTrunc (P : ℝ[X]) (d : ℕ) : ℝ[X] :=
  ∑ i ∈ Finset.range (d + 1), Polynomial.C (P.coeff i) * Polynomial.X ^ i

lemma coeff_lowTrunc (P : ℝ[X]) (d m : ℕ) :
    (lowTrunc P d).coeff m = if m ≤ d then P.coeff m else 0 := by
  unfold lowTrunc
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
  by_cases hm : m ≤ d
  · simp [hm, Finset.mem_range]
  · simp [hm, Finset.mem_range]

/-- Upper tail of `f` starting at degree `2 * k`. -/
noncomputable def upperTail (f : ℝ[X]) (k : ℕ) : ℝ[X] :=
  ∑ m ∈ Finset.Icc (2 * k) f.natDegree, Polynomial.C (f.coeff m) * Polynomial.X ^ (m - 2 * k)

lemma coeff_upperTail (f : ℝ[X]) (k j : ℕ) :
    (upperTail f k).coeff j = f.coeff (j + 2 * k) := by
  unfold upperTail
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
  by_cases hj : j + 2 * k ≤ f.natDegree
  · have hmem : j + 2 * k ∈ Finset.Icc (2 * k) f.natDegree :=
      Finset.mem_Icc.mpr ⟨by omega, hj⟩
    rw [Finset.sum_eq_single (j + 2 * k)]
    · simp
    · intro b hb hne
      have hge : 2 * k ≤ b := (Finset.mem_Icc.mp hb).1
      have : j ≠ b - 2 * k := by omega
      simp [this]
    · intro hnot; exact False.elim (hnot hmem)
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
    apply Finset.sum_eq_zero
    intro b hb
    have hb_ge : 2 * k ≤ b := (Finset.mem_Icc.mp hb).1
    have hb_le : b ≤ f.natDegree := (Finset.mem_Icc.mp hb).2
    have : j ≠ b - 2 * k := by omega
    simp [this]

private lemma natDegree_X_pow_mul' {P : ℝ[X]} (d : ℕ) (hP : P ≠ 0) :
    (Polynomial.X ^ d * P).natDegree = d + P.natDegree := by
  rw [Polynomial.natDegree_mul (Polynomial.monic_X_pow d).ne_zero hP,
    Polynomial.natDegree_X_pow]

private lemma monic_of_X_pow_mul_monic {d : ℕ} {P : ℝ[X]}
    (h : (Polynomial.X ^ d * P).Monic) : P.Monic := by
  rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, (Polynomial.monic_X_pow d).leadingCoeff,
    one_mul] at h
  exact h

lemma isZeroOne_X_pow_mul (d : ℕ) (P : ℝ[X]) :
    IsZeroOne (Polynomial.X ^ d * P) ↔ IsZeroOne P := by
  simp only [isZeroOne_iff_coeff, Polynomial.coeff_X_pow_mul']
  constructor
  · intro h n
    simpa [Nat.add_sub_cancel_left] using h (d + n)
  · intro h n
    split_ifs with hn
    · exact h (n - d)
    · exact Or.inl rfl

lemma isNonneg_X_pow_mul (d : ℕ) {P : ℝ[X]} (hP : IsNonneg P) :
    IsNonneg (Polynomial.X ^ d * P) := by
  intro n
  rw [Polynomial.coeff_X_pow_mul']
  split_ifs
  · exact hP _
  · exact le_rfl

/-- Theorem 5.1 (Large-Gap Tail Reduction):
For `f = X^k * w + v` with `v` fair and `n > max (d_w + 2*d_v) ((3*d_w + d_v)/2)`,
fairness of `upperTail f k` implies fairness of `f`. -/
theorem large_gap_tail_reduction
    {v w : ℝ[X]} {n : ℕ}
    (hv : IsZeroOne v) (hw : IsZeroOne w)
    (hv0 : v.coeff 0 = 1) (_hw0 : w.coeff 0 = 1)
    (hvM : v.Monic) (hwM : w.Monic)
    (hvFair : IsFair v)
    (hn1 : n > w.natDegree + 2 * v.natDegree)
    (hn2 : 2 * n > 3 * w.natDegree + v.natDegree)
    (huFair : IsFair (upperTail (Polynomial.X ^ (n - w.natDegree) * w + v) (n - w.natDegree))) :
    IsFair (Polynomial.X ^ (n - w.natDegree) * w + v) := by
  set k := n - w.natDegree
  set f := Polynomial.X ^ k * w + v
  have hk_gt : 2 * v.natDegree < k := by omega
  have h3k : n < 3 * k - v.natDegree := by omega
  have hf_coeff : ∀ m, f.coeff m = (if k ≤ m then w.coeff (m - k) else 0) + v.coeff m := by
    intro m
    simp [f, Polynomial.coeff_add, Polynomial.coeff_X_pow_mul']
  have hf_zero_gap : ∀ m, v.natDegree < m → m < k → f.coeff m = 0 := by
    intro m h1 h2
    rw [hf_coeff, if_neg (not_le.mpr h2), zero_add]
    exact Polynomial.coeff_eq_zero_of_natDegree_lt h1
  have hf_low : ∀ m, m < k → f.coeff m = v.coeff m := by
    intro m hm
    rw [hf_coeff, if_neg (not_le.mpr hm), zero_add]
  have hf_high : ∀ m, k ≤ m → f.coeff m = w.coeff (m - k) := by
    intro m hm
    have hvm : v.coeff m = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    rw [hf_coeff, if_pos hm, hvm, add_zero]
  have hf01 : IsZeroOne f := by
    rw [isZeroOne_iff_coeff]
    intro m
    by_cases hm : m < k
    · rw [hf_low m hm]; exact (isZeroOne_iff_coeff v).mp hv m
    · rw [hf_high m (not_lt.mp hm)]; exact (isZeroOne_iff_coeff w).mp hw (m - k)
  have hf0 : f.coeff 0 = 1 := by
    rw [hf_low 0 (by omega), hv0]
  have hf_deg : f.natDegree = n := by
    have hdeg1 : (Polynomial.X ^ k * w).natDegree = n := by
      rw [natDegree_X_pow_mul' k hwM.ne_zero]; omega
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt]
    · exact hdeg1
    · rw [hdeg1]; omega
  intro g h hgM hhM hgN hhN hmul
  have ⟨hg0, hh0, hg_le, hh_le⟩ := coeff_bounds_of_factorization hf01 hf0 hgM hhM hgN hhN hmul
  -- Step 1: Low-degree lock `g₀ * h₀ = v`
  have hgh_gap : ∀ m, v.natDegree < m → m < k → g.coeff m = 0 ∧ h.coeff m = 0 := by
    intro m h1 h2
    have hfm := hf_zero_gap m h1 h2
    have hle := coeff_add_le_of_pos hg0 hh0 hgN hhN hmul (i := m) (by omega)
    exact ⟨by linarith [hgN m, hhN m], by linarith [hgN m, hhN m]⟩
  set g₀ := lowTrunc g v.natDegree
  set h₀ := lowTrunc h v.natDegree
  have hg₀N : IsNonneg g₀ := by
    intro m; rw [coeff_lowTrunc]; split_ifs <;> [exact hgN m; exact le_rfl]
  have hh₀N : IsNonneg h₀ := by
    intro m; rw [coeff_lowTrunc]; split_ifs <;> [exact hhN m; exact le_rfl]
  have hmul₀ : g₀ * h₀ = v := by
    ext m
    by_cases hm : m ≤ 2 * v.natDegree
    · have hmk : m < k := by omega
      rw [← hf_low m hmk, hmul, Polynomial.coeff_mul, Polynomial.coeff_mul]
      apply Finset.sum_congr rfl
      intro x hx
      have hadd : x.1 + x.2 = m := Finset.mem_antidiagonal.mp hx
      have h1 : g₀.coeff x.1 = g.coeff x.1 := by
        rw [coeff_lowTrunc]
        split_ifs with hx1
        · rfl
        · exact (hgh_gap x.1 (not_le.mp hx1) (by omega)).1.symm
      have h2 : h₀.coeff x.2 = h.coeff x.2 := by
        rw [coeff_lowTrunc]
        split_ifs with hx2
        · rfl
        · exact (hgh_gap x.2 (not_le.mp hx2) (by omega)).2.symm
      rw [h1, h2]
    · have hvm : v.coeff m = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      rw [hvm, Polynomial.coeff_mul]
      apply Finset.sum_eq_zero
      intro x hx
      have hadd : x.1 + x.2 = m := Finset.mem_antidiagonal.mp hx
      by_cases hx1 : x.1 ≤ v.natDegree
      · have hx2 : ¬ x.2 ≤ v.natDegree := by omega
        have hh : h₀.coeff x.2 = 0 := by
          rw [coeff_lowTrunc, if_neg hx2]
        rw [hh, mul_zero]
      · rw [coeff_lowTrunc, if_neg hx1, zero_mul]
  have hg₀_ne : g₀ ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hmul₀
    have := congrArg (fun p : ℝ[X] => p.coeff 0) hmul₀
    simp [hv0] at this
  have hh₀_ne : h₀ ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hmul₀
    have := congrArg (fun p : ℝ[X] => p.coeff 0) hmul₀
    simp [hv0] at this
  have hlc_mul : g₀.leadingCoeff * h₀.leadingCoeff = 1 := by
    rw [← Polynomial.leadingCoeff_mul, hmul₀, hvM.leadingCoeff]
  have hg₀_lc_le : g₀.leadingCoeff ≤ 1 := by
    rw [Polynomial.leadingCoeff, coeff_lowTrunc]
    split_ifs <;> [exact hg_le _; norm_num]
  have hh₀_lc_le : h₀.leadingCoeff ≤ 1 := by
    rw [Polynomial.leadingCoeff, coeff_lowTrunc]
    split_ifs <;> [exact hh_le _; norm_num]
  have hg₀_lc_pos : 0 < g₀.leadingCoeff :=
    lt_of_le_of_ne (hg₀N _) (Ne.symm (Polynomial.leadingCoeff_ne_zero.mpr hg₀_ne))
  have hh₀_lc_pos : 0 < h₀.leadingCoeff :=
    lt_of_le_of_ne (hh₀N _) (Ne.symm (Polynomial.leadingCoeff_ne_zero.mpr hh₀_ne))
  have hg₀M : g₀.Monic := by
    rw [Polynomial.Monic]; nlinarith
  have hh₀M : h₀.Monic := by
    rw [Polynomial.Monic]; nlinarith
  have ⟨hg₀01, hh₀01⟩ := hvFair g₀ h₀ hg₀M hh₀M hg₀N hh₀N hmul₀.symm
  -- Step 2: High-degree truncation via contradiction on unfairness
  by_contra hunfair
  rcases exists_first_double_pair hf01 hf0 hgM hhM hgN hhN hmul hunfair with
    ⟨i₁, hi₁_pos, _, hg_i₁_pos, hg_i₁_lt, hh_i₁_pos, hh_i₁_lt, _⟩
  have hi₁_ge_k : k ≤ i₁ := by
    by_contra hlt
    have hlt : i₁ < k := Nat.lt_of_not_ge hlt
    by_cases hle : i₁ ≤ v.natDegree
    · have h01 := (isZeroOne_iff_coeff g₀).mp hg₀01 i₁
      rw [coeff_lowTrunc, if_pos hle] at h01
      rcases h01 with h0 | h1 <;> linarith
    · have := (hgh_gap i₁ (not_le.mp hle) hlt).1
      linarith
  have htrunc : ∀ m, 2 * k - v.natDegree ≤ m → g.coeff m = 0 ∧ h.coeff m = 0 := by
    intro m hm
    constructor
    · by_contra hne
      have hpos : 0 < g.coeff m := lt_of_le_of_ne (hgN m) (Ne.symm hne)
      have hmem := mem_support_add_of_pos hgN hhN hmul hpos hh_i₁_pos
      have hle := Polynomial.le_natDegree_of_mem_supp _ hmem
      rw [hf_deg] at hle
      omega
    · by_contra hne
      have hpos : 0 < h.coeff m := lt_of_le_of_ne (hhN m) (Ne.symm hne)
      have hmem := mem_support_add_of_pos hgN hhN hmul hg_i₁_pos hpos
      have hle := Polynomial.le_natDegree_of_mem_supp _ hmem
      rw [hf_deg] at hle
      omega
  -- Step 3: Three-band decoupling `G * H = X^(2*k) * upperTail f k`
  set G := g - g₀
  set H := h - h₀
  have hG_coeff : ∀ m, G.coeff m = if k ≤ m ∧ m < 2 * k - v.natDegree then g.coeff m else 0 := by
    intro m
    simp only [G, g₀, Polynomial.coeff_sub, coeff_lowTrunc]
    by_cases hm1 : k ≤ m
    · rw [if_neg (by omega : ¬ m ≤ v.natDegree), sub_zero]
      by_cases hm2 : m < 2 * k - v.natDegree
      · simp [hm1, hm2]
      · simp only [hm1, hm2, and_false, ↓reduceIte]
        exact (htrunc m (not_lt.mp hm2)).1
    · simp only [hm1, false_and, ↓reduceIte]
      by_cases hmv : m ≤ v.natDegree
      · rw [if_pos hmv, sub_self]
      · rw [if_neg hmv, sub_zero]
        exact (hgh_gap m (not_le.mp hmv) (not_le.mp hm1)).1
  have hH_coeff : ∀ m, H.coeff m = if k ≤ m ∧ m < 2 * k - v.natDegree then h.coeff m else 0 := by
    intro m
    simp only [H, h₀, Polynomial.coeff_sub, coeff_lowTrunc]
    by_cases hm1 : k ≤ m
    · rw [if_neg (by omega : ¬ m ≤ v.natDegree), sub_zero]
      by_cases hm2 : m < 2 * k - v.natDegree
      · simp [hm1, hm2]
      · simp only [hm1, hm2, and_false, ↓reduceIte]
        exact (htrunc m (not_lt.mp hm2)).2
    · simp only [hm1, false_and, ↓reduceIte]
      by_cases hmv : m ≤ v.natDegree
      · rw [if_pos hmv, sub_self]
      · rw [if_neg hmv, sub_zero]
        exact (hgh_gap m (not_le.mp hmv) (not_le.mp hm1)).2
  have hGH_eq : G * H = Polynomial.X ^ (2 * k) * upperTail f k := by
    ext m
    by_cases hm : m < 2 * k
    · rw [Polynomial.coeff_X_pow_mul', if_neg (not_le.mpr hm), Polynomial.coeff_mul]
      apply Finset.sum_eq_zero
      intro x hx
      have hadd : x.1 + x.2 = m := Finset.mem_antidiagonal.mp hx
      by_cases hx1 : k ≤ x.1
      · have hx2 : ¬ k ≤ x.2 := by omega
        rw [hH_coeff, if_neg (by tauto), mul_zero]
      · rw [hG_coeff, if_neg (by tauto), zero_mul]
    · have hmk : 2 * k ≤ m := not_lt.mp hm
      rw [Polynomial.coeff_X_pow_mul', if_pos hmk, coeff_upperTail, Nat.sub_add_cancel hmk]
      have hdecomp : f = g₀ * h₀ + g₀ * H + h₀ * G + G * H := by
        rw [hmul]; simp only [G, H]; ring
      have h1 : (g₀ * h₀).coeff m = 0 := by
        rw [hmul₀]; exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      have h2 : (g₀ * H).coeff m = 0 := by
        rw [Polynomial.coeff_mul]
        apply Finset.sum_eq_zero
        intro x hx
        have hadd : x.1 + x.2 = m := Finset.mem_antidiagonal.mp hx
        by_cases hx1 : x.1 ≤ v.natDegree
        · rw [hH_coeff, if_neg (by omega), mul_zero]
        · rw [coeff_lowTrunc, if_neg hx1, zero_mul]
      have h3 : (h₀ * G).coeff m = 0 := by
        rw [Polynomial.coeff_mul]
        apply Finset.sum_eq_zero
        intro x hx
        have hadd : x.1 + x.2 = m := Finset.mem_antidiagonal.mp hx
        by_cases hx1 : x.1 ≤ v.natDegree
        · rw [hG_coeff, if_neg (by omega), mul_zero]
        · rw [coeff_lowTrunc, if_neg hx1, zero_mul]
      rw [hdecomp, Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_add, h1, h2, h3]
      ring
  have hi₁_lt_hi : i₁ < 2 * k - v.natDegree := by
    by_contra hge
    have := (htrunc i₁ (not_lt.mp hge)).1
    linarith
  have hG_supp_ne : G.support.Nonempty := by
    refine ⟨i₁, Polynomial.mem_support_iff.mpr ?_⟩
    rw [hG_coeff, if_pos ⟨hi₁_ge_k, hi₁_lt_hi⟩]
    exact ne_of_gt hg_i₁_pos
  have hH_supp_ne : H.support.Nonempty := by
    refine ⟨i₁, Polynomial.mem_support_iff.mpr ?_⟩
    rw [hH_coeff, if_pos ⟨hi₁_ge_k, hi₁_lt_hi⟩]
    exact ne_of_gt hh_i₁_pos
  let k₁ := G.support.min' hG_supp_ne
  let k₂ := H.support.min' hH_supp_ne
  have hk₁_ge : k ≤ k₁ := by
    have hmem : k₁ ∈ G.support := Finset.min'_mem G.support hG_supp_ne
    rw [Polynomial.mem_support_iff, hG_coeff] at hmem
    by_contra hlt
    exact hmem (if_neg (by tauto))
  have hk₂_ge : k ≤ k₂ := by
    have hmem : k₂ ∈ H.support := Finset.min'_mem H.support hH_supp_ne
    rw [Polynomial.mem_support_iff, hH_coeff] at hmem
    by_contra hlt
    exact hmem (if_neg (by tauto))
  let G₁ : ℝ[X] := ∑ i ∈ G.support, Polynomial.C (G.coeff i) * Polynomial.X ^ (i - k₁)
  let H₁ : ℝ[X] := ∑ j ∈ H.support, Polynomial.C (H.coeff j) * Polynomial.X ^ (j - k₂)
  have hG_shift : G = Polynomial.X ^ k₁ * G₁ := by
    ext m
    rw [Polynomial.coeff_X_pow_mul']
    by_cases hm : k₁ ≤ m
    · rw [if_pos hm]
      simp only [G₁, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        mul_ite, mul_one, mul_zero]
      by_cases hmem : m ∈ G.support
      · rw [Finset.sum_eq_single m]
        · simp
        · intro b hb hne
          have hbk : k₁ ≤ b := Finset.min'_le G.support b hb
          have : m - k₁ ≠ b - k₁ := by omega
          simp [this]
        · intro hnot; exact False.elim (hnot hmem)
      · rw [Polynomial.notMem_support_iff.mp hmem]
        symm
        apply Finset.sum_eq_zero
        intro b hb
        have hbk : k₁ ≤ b := Finset.min'_le G.support b hb
        have hne : b ≠ m := fun heq => hmem (heq ▸ hb)
        have : m - k₁ ≠ b - k₁ := by omega
        simp [this]
    · rw [if_neg hm]
      by_contra hne
      have hmem : m ∈ G.support := Polynomial.mem_support_iff.mpr hne
      exact hm (Finset.min'_le G.support m hmem)
  have hH_shift : H = Polynomial.X ^ k₂ * H₁ := by
    ext m
    rw [Polynomial.coeff_X_pow_mul']
    by_cases hm : k₂ ≤ m
    · rw [if_pos hm]
      simp only [H₁, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        mul_ite, mul_one, mul_zero]
      by_cases hmem : m ∈ H.support
      · rw [Finset.sum_eq_single m]
        · simp
        · intro b hb hne
          have hbk : k₂ ≤ b := Finset.min'_le H.support b hb
          have : m - k₂ ≠ b - k₂ := by omega
          simp [this]
        · intro hnot; exact False.elim (hnot hmem)
      · rw [Polynomial.notMem_support_iff.mp hmem]
        symm
        apply Finset.sum_eq_zero
        intro b hb
        have hbk : k₂ ≤ b := Finset.min'_le H.support b hb
        have hne : b ≠ m := fun heq => hmem (heq ▸ hb)
        have : m - k₂ ≠ b - k₂ := by omega
        simp [this]
    · rw [if_neg hm]
      by_contra hne
      have hmem : m ∈ H.support := Polynomial.mem_support_iff.mpr hne
      exact hm (Finset.min'_le H.support m hmem)
  have hG_monic : G.Monic := by
    have hg_deg_ge : k ≤ g.natDegree :=
      le_trans hi₁_ge_k (Polynomial.le_natDegree_of_ne_zero (ne_of_gt hg_i₁_pos))
    have hG_deg : G.natDegree = g.natDegree := by
      have hg_eq : g = g₀ + G := by simp only [G]; ring
      have hg₀_deg : g₀.natDegree ≤ v.natDegree := by
        apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
        intro m hm; dsimp only [g₀]; rw [coeff_lowTrunc, if_neg (by omega)]
      have hG_deg_ge : k ≤ G.natDegree :=
        le_trans hi₁_ge_k (Polynomial.le_natDegree_of_mem_supp i₁
          (Polynomial.mem_support_iff.mpr (by rw [hG_coeff, if_pos ⟨hi₁_ge_k, hi₁_lt_hi⟩]; exact ne_of_gt hg_i₁_pos)))
      rw [hg_eq, Polynomial.natDegree_add_eq_right_of_natDegree_lt (by omega)]
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hG_deg]
    simp only [G, g₀, Polynomial.coeff_sub, coeff_lowTrunc,
      if_neg (by omega : ¬ g.natDegree ≤ v.natDegree), sub_zero, hgM.coeff_natDegree]
  have hH_monic : H.Monic := by
    have hh_deg_ge : k ≤ h.natDegree :=
      le_trans hi₁_ge_k (Polynomial.le_natDegree_of_ne_zero (ne_of_gt hh_i₁_pos))
    have hH_deg : H.natDegree = h.natDegree := by
      have hh_eq : h = h₀ + H := by simp only [H]; ring
      have hh₀_deg : h₀.natDegree ≤ v.natDegree := by
        apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
        intro m hm; dsimp only [h₀]; rw [coeff_lowTrunc, if_neg (by omega)]
      have hH_deg_ge : k ≤ H.natDegree :=
        le_trans hi₁_ge_k (Polynomial.le_natDegree_of_mem_supp i₁
          (Polynomial.mem_support_iff.mpr (by rw [hH_coeff, if_pos ⟨hi₁_ge_k, hi₁_lt_hi⟩]; exact ne_of_gt hh_i₁_pos)))
      rw [hh_eq, Polynomial.natDegree_add_eq_right_of_natDegree_lt (by omega)]
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hH_deg]
    simp only [H, h₀, Polynomial.coeff_sub, coeff_lowTrunc,
      if_neg (by omega : ¬ h.natDegree ≤ v.natDegree), sub_zero, hhM.coeff_natDegree]
  have hG₁_monic : G₁.Monic := by
    have := hG_monic
    rw [hG_shift] at this
    exact monic_of_X_pow_mul_monic this
  have hH₁_monic : H₁.Monic := by
    have := hH_monic
    rw [hH_shift] at this
    exact monic_of_X_pow_mul_monic this
  have hG₁_nn : IsNonneg G₁ := by
    intro m
    have h1 := congrArg (fun p : ℝ[X] => p.coeff (k₁ + m)) hG_shift
    rw [Polynomial.coeff_X_pow_mul', if_pos (by omega), Nat.add_sub_cancel_left] at h1
    rw [← h1, hG_coeff]
    split_ifs <;> [exact hgN _; exact le_rfl]
  have hH₁_nn : IsNonneg H₁ := by
    intro m
    have h1 := congrArg (fun p : ℝ[X] => p.coeff (k₂ + m)) hH_shift
    rw [Polynomial.coeff_X_pow_mul', if_pos (by omega), Nat.add_sub_cancel_left] at h1
    rw [← h1, hH_coeff]
    split_ifs <;> [exact hhN _; exact le_rfl]
  -- Cancel `X^(2*k)` to obtain `upperTail f k = (X^(k₁ + k₂ - 2*k) * G₁) * H₁`
  have hu_mul : upperTail f k = (Polynomial.X ^ (k₁ + k₂ - 2 * k) * G₁) * H₁ := by
    apply mul_left_cancel₀ (pow_ne_zero (2 * k) Polynomial.X_ne_zero)
    rw [← hGH_eq, hG_shift, hH_shift]
    have hexp : 2 * k + (k₁ + k₂ - 2 * k) = k₁ + k₂ := by omega
    calc
      Polynomial.X ^ k₁ * G₁ * (Polynomial.X ^ k₂ * H₁)
          = Polynomial.X ^ (k₁ + k₂) * G₁ * H₁ := by rw [pow_add]; ring
      _ = Polynomial.X ^ (2 * k) * (Polynomial.X ^ (k₁ + k₂ - 2 * k) * G₁ * H₁) := by
          rw [← hexp, pow_add, Nat.add_sub_cancel_left]; ring
  have ⟨hG₁_shift_01, hH₁_01⟩ := huFair (Polynomial.X ^ (k₁ + k₂ - 2 * k) * G₁) H₁
    ((Polynomial.monic_X_pow _).mul hG₁_monic) hH₁_monic
    (isNonneg_X_pow_mul _ hG₁_nn) hH₁_nn hu_mul
  have hG₁_01 : IsZeroOne G₁ := (isZeroOne_X_pow_mul _ G₁).mp hG₁_shift_01
  have hG_01 : IsZeroOne G := by rw [hG_shift]; exact (isZeroOne_X_pow_mul _ G₁).mpr hG₁_01
  have hH_01 : IsZeroOne H := by rw [hH_shift]; exact (isZeroOne_X_pow_mul _ H₁).mpr hH₁_01
  -- Reconstruct `IsZeroOne g ∧ IsZeroOne h` to contradict `hunfair`
  apply hunfair
  constructor
  · rw [isZeroOne_iff_coeff]
    intro m
    by_cases hmv : m ≤ v.natDegree
    · have := (isZeroOne_iff_coeff g₀).mp hg₀01 m
      dsimp only [g₀] at this
      rwa [coeff_lowTrunc, if_pos hmv] at this
    · by_cases hmk : m < k
      · exact Or.inl (hgh_gap m (not_le.mp hmv) hmk).1
      · by_cases hm2 : m < 2 * k - v.natDegree
        · have := (isZeroOne_iff_coeff G).mp hG_01 m
          rwa [hG_coeff, if_pos ⟨not_lt.mp hmk, hm2⟩] at this
        · exact Or.inl (htrunc m (not_lt.mp hm2)).1
  · rw [isZeroOne_iff_coeff]
    intro m
    by_cases hmv : m ≤ v.natDegree
    · have := (isZeroOne_iff_coeff h₀).mp hh₀01 m
      dsimp only [h₀] at this
      rwa [coeff_lowTrunc, if_pos hmv] at this
    · by_cases hmk : m < k
      · exact Or.inl (hgh_gap m (not_le.mp hmv) hmk).2
      · by_cases hm2 : m < 2 * k - v.natDegree
        · have := (isZeroOne_iff_coeff H).mp hH_01 m
          rwa [hH_coeff, if_pos ⟨not_lt.mp hmk, hm2⟩] at this
        · exact Or.inl (htrunc m (not_lt.mp hm2)).2

/-- Helper: `IsFair (X^t * u₀)` whenever `IsFair u₀` and `u₀.coeff 0 = 1`. -/
lemma isFair_X_pow_mul {u₀ : ℝ[X]} (hu₀0 : u₀.coeff 0 = 1) (hu₀Fair : IsFair u₀) (t : ℕ) :
    IsFair (Polynomial.X ^ t * u₀) := by
  intro g h hgM hhM hgN hhN hmul
  have hg_ne : g ≠ 0 := hgM.ne_zero
  have hh_ne : h ≠ 0 := hhM.ne_zero
  have hg_supp : g.support.Nonempty := Polynomial.support_nonempty.mpr hg_ne
  have hh_supp : h.support.Nonempty := Polynomial.support_nonempty.mpr hh_ne
  let t₁ := g.support.min' hg_supp
  let t₂ := h.support.min' hh_supp
  let g₁ : ℝ[X] := ∑ i ∈ g.support, Polynomial.C (g.coeff i) * Polynomial.X ^ (i - t₁)
  let h₁ : ℝ[X] := ∑ j ∈ h.support, Polynomial.C (h.coeff j) * Polynomial.X ^ (j - t₂)
  have hg_shift : g = Polynomial.X ^ t₁ * g₁ := by
    ext m
    rw [Polynomial.coeff_X_pow_mul']
    by_cases hm : t₁ ≤ m
    · rw [if_pos hm]
      simp only [g₁, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        mul_ite, mul_one, mul_zero]
      by_cases hmem : m ∈ g.support
      · rw [Finset.sum_eq_single m]
        · simp
        · intro b hb hne
          have hbt := Finset.min'_le g.support b hb
          have : m - t₁ ≠ b - t₁ := by omega
          simp [this]
        · intro hnot; exact False.elim (hnot hmem)
      · rw [Polynomial.notMem_support_iff.mp hmem]
        symm
        apply Finset.sum_eq_zero
        intro b hb
        have hbt := Finset.min'_le g.support b hb
        have hne : b ≠ m := fun heq => hmem (heq ▸ hb)
        have : m - t₁ ≠ b - t₁ := by omega
        simp [this]
    · rw [if_neg hm]
      by_contra hne
      exact hm (Finset.min'_le g.support m (Polynomial.mem_support_iff.mpr hne))
  have hh_shift : h = Polynomial.X ^ t₂ * h₁ := by
    ext m
    rw [Polynomial.coeff_X_pow_mul']
    by_cases hm : t₂ ≤ m
    · rw [if_pos hm]
      simp only [h₁, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        mul_ite, mul_one, mul_zero]
      by_cases hmem : m ∈ h.support
      · rw [Finset.sum_eq_single m]
        · simp
        · intro b hb hne
          have hbt := Finset.min'_le h.support b hb
          have : m - t₂ ≠ b - t₂ := by omega
          simp [this]
        · intro hnot; exact False.elim (hnot hmem)
      · rw [Polynomial.notMem_support_iff.mp hmem]
        symm
        apply Finset.sum_eq_zero
        intro b hb
        have hbt := Finset.min'_le h.support b hb
        have hne : b ≠ m := fun heq => hmem (heq ▸ hb)
        have : m - t₂ ≠ b - t₂ := by omega
        simp [this]
    · rw [if_neg hm]
      by_contra hne
      exact hm (Finset.min'_le h.support m (Polynomial.mem_support_iff.mpr hne))
  have hg₁0_ne : g₁.coeff 0 ≠ 0 := by
    have h1 := congrArg (fun p : ℝ[X] => p.coeff t₁) hg_shift
    rw [Polynomial.coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self] at h1
    rw [← h1]
    exact Polynomial.mem_support_iff.mp (Finset.min'_mem g.support hg_supp)
  have hh₁0_ne : h₁.coeff 0 ≠ 0 := by
    have h1 := congrArg (fun p : ℝ[X] => p.coeff t₂) hh_shift
    rw [Polynomial.coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self] at h1
    rw [← h1]
    exact Polynomial.mem_support_iff.mp (Finset.min'_mem h.support hh_supp)
  have ht_eq : t = t₁ + t₂ := by
    have hmul' : Polynomial.X ^ t * u₀ = Polynomial.X ^ (t₁ + t₂) * (g₁ * h₁) := by
      rw [hmul, hg_shift, hh_shift, pow_add]; ring
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 := congrArg (fun p : ℝ[X] => p.coeff t) hmul'
      rw [Polynomial.coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self, hu₀0,
          Polynomial.coeff_X_pow_mul', if_neg (not_le.mpr hlt)] at h1
      norm_num at h1
    · have h1 := congrArg (fun p : ℝ[X] => p.coeff (t₁ + t₂)) hmul'
      rw [Polynomial.coeff_X_pow_mul', if_neg (not_le.mpr hgt),
          Polynomial.coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self,
          coeff_mul_zero'] at h1
      exact mul_ne_zero hg₁0_ne hh₁0_ne h1.symm
  have hmul₀ : u₀ = g₁ * h₁ := by
    apply mul_left_cancel₀ (pow_ne_zero t Polynomial.X_ne_zero)
    rw [hmul, hg_shift, hh_shift, ht_eq, pow_add]; ring
  have hg₁M : g₁.Monic := by
    have := hgM; rw [hg_shift] at this; exact monic_of_X_pow_mul_monic this
  have hh₁M : h₁.Monic := by
    have := hhM; rw [hh_shift] at this; exact monic_of_X_pow_mul_monic this
  have hg₁N : IsNonneg g₁ := by
    intro m
    have h1 := congrArg (fun p : ℝ[X] => p.coeff (t₁ + m)) hg_shift
    rw [Polynomial.coeff_X_pow_mul', if_pos (by omega), Nat.add_sub_cancel_left] at h1
    rw [← h1]; exact hgN _
  have hh₁N : IsNonneg h₁ := by
    intro m
    have h1 := congrArg (fun p : ℝ[X] => p.coeff (t₂ + m)) hh_shift
    rw [Polynomial.coeff_X_pow_mul', if_pos (by omega), Nat.add_sub_cancel_left] at h1
    rw [← h1]; exact hhN _
  have ⟨h1, h2⟩ := hu₀Fair g₁ h₁ hg₁M hh₁M hg₁N hh₁N hmul₀
  exact ⟨by rw [hg_shift]; exact (isZeroOne_X_pow_mul _ _).mpr h1,
         by rw [hh_shift]; exact (isZeroOne_X_pow_mul _ _).mpr h2⟩

/-- Corollary 5.2 (Unconditional Improved Large-Gap Bound):
Combining Theorem 5.1 with Corollary 4.2 breaks the `n ≥ 2 * d_w` barrier unconditionally
down to `n ≥ max (d_w + 2*d_v + 1) ((3*d_w + d_v)/2 + 1) (2*d_w - 9)`. -/
theorem large_gap_unconditional
    {v w : ℝ[X]} {n : ℕ}
    (hv : IsZeroOne v) (hw : IsZeroOne w)
    (hv0 : v.coeff 0 = 1) (hw0 : w.coeff 0 = 1)
    (hvM : v.Monic) (hwM : w.Monic)
    (hvFair : IsFair v)
    (hn1 : n ≥ w.natDegree + 2 * v.natDegree + 1)
    (hn2 : 2 * n > 3 * w.natDegree + v.natDegree)
    (hn3 : n + 9 ≥ 2 * w.natDegree) :
    IsFair (Polynomial.X ^ (n - w.natDegree) * w + v) := by
  set k := n - w.natDegree
  set f := Polynomial.X ^ k * w + v
  set u := upperTail f k
  apply large_gap_tail_reduction hv hw hv0 hw0 hvM hwM hvFair (by omega) hn2
  change IsFair u
  -- Show `IsFair u` using `u = 0` or `fair_of_natDegree_le_nine` after factoring out `X^t`
  by_cases hu0 : u = 0
  · intro g h hgM hhM _ _ hmul
    rw [hu0] at hmul
    exact False.elim ((mul_ne_zero hgM.ne_zero hhM.ne_zero) hmul.symm)
  · have hf_deg : f.natDegree = n := by
      have hdeg1 : (Polynomial.X ^ k * w).natDegree = n := by
        rw [natDegree_X_pow_mul' k hwM.ne_zero]; omega
      rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt]
      · exact hdeg1
      · rw [hdeg1]; omega
    have hf01 : IsZeroOne f := by
      rw [isZeroOne_iff_coeff]
      intro m
      simp only [f, Polynomial.coeff_add, Polynomial.coeff_X_pow_mul']
      by_cases hm : k ≤ m
      · have hvm : v.coeff m = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        rw [if_pos hm, hvm, add_zero]
        exact (isZeroOne_iff_coeff w).mp hw (m - k)
      · rw [if_neg hm, zero_add]
        exact (isZeroOne_iff_coeff v).mp hv m
    have hu01 : IsZeroOne u := by
      rw [isZeroOne_iff_coeff]
      intro j
      rw [coeff_upperTail]
      exact (isZeroOne_iff_coeff f).mp hf01 (j + 2 * k)
    have hu_deg : u.natDegree ≤ 9 := by
      apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
      intro j hj
      rw [coeff_upperTail]
      apply Polynomial.coeff_eq_zero_of_natDegree_lt
      rw [hf_deg]
      omega
    have hu_supp : u.support.Nonempty := Polynomial.support_nonempty.mpr hu0
    let t := u.support.min' hu_supp
    let u₀ : ℝ[X] := ∑ i ∈ u.support, Polynomial.C (u.coeff i) * Polynomial.X ^ (i - t)
    have hu_shift : u = Polynomial.X ^ t * u₀ := by
      ext m
      rw [Polynomial.coeff_X_pow_mul']
      by_cases hm : t ≤ m
      · rw [if_pos hm]
        simp only [u₀, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
          mul_ite, mul_one, mul_zero]
        by_cases hmem : m ∈ u.support
        · rw [Finset.sum_eq_single m]
          · simp
          · intro b hb hne
            have hbt := Finset.min'_le u.support b hb
            have : m - t ≠ b - t := by omega
            simp [this]
          · intro hnot; exact False.elim (hnot hmem)
        · rw [Polynomial.notMem_support_iff.mp hmem]
          symm
          apply Finset.sum_eq_zero
          intro b hb
          have hbt := Finset.min'_le u.support b hb
          have hne : b ≠ m := fun heq => hmem (heq ▸ hb)
          have : m - t ≠ b - t := by omega
          simp [this]
      · rw [if_neg hm]
        by_contra hne
        exact hm (Finset.min'_le u.support m (Polynomial.mem_support_iff.mpr hne))
    have hu₀01 : IsZeroOne u₀ := (isZeroOne_X_pow_mul t u₀).mp (hu_shift ▸ hu01)
    have hu₀0 : u₀.coeff 0 = 1 := by
      have hne : u₀.coeff 0 ≠ 0 := by
        have h1 := congrArg (fun p : ℝ[X] => p.coeff t) hu_shift
        rw [Polynomial.coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self] at h1
        rw [← h1]
        exact Polynomial.mem_support_iff.mp (Finset.min'_mem u.support hu_supp)
      rcases (isZeroOne_iff_coeff u₀).mp hu₀01 0 with h0 | h1
      · exact False.elim (hne h0)
      · exact h1
    have hu₀_deg : u₀.natDegree ≤ 9 := by
      have hu₀_ne : u₀ ≠ 0 := by
        intro h0; rw [h0, mul_zero] at hu_shift; exact hu0 hu_shift
      have hdeg_eq : u.natDegree = t + u₀.natDegree := by
        rw [hu_shift, natDegree_X_pow_mul' t hu₀_ne]
      omega
    rw [hu_shift]
    exact isFair_X_pow_mul hu₀0 (fair_of_natDegree_le_nine hu₀01 hu₀0 hu₀_deg) t

end Unfair01Structural
