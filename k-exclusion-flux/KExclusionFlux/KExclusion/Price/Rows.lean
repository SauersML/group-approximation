/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import KExclusionFlux.KExclusion.Price.Ways
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Round
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Probability.Moments.SubGaussian

/-!
# Rows: few changes, and sums along all ways with few changes

* `exists_rows`: a sequence of real numbers can be followed by whole numbers at a distance of at
  most one, whose steps add up to at most three times what its own steps add up to.  The whole
  number is kept as long as it is near enough; only then it is replaced by the nearest one.
* `real_exists_way_le`: let the variables `Y j i` be bounded by `s`, with means of at least `m`, and
  independent for different levels `j`.  Then it is very unlikely that along *any* sequence of
  places `i 0 = 0, i 1, …` whose steps add up to at most `D` the sum over `N` levels is below
  `N * (m - δ)`.  For one sequence this is Hoeffding's inequality; and there are not many sequences,
  since `D` is small compared with `N`.

That the prices of the pieces of a long way can be compared with independent ones, because rows that
change slowly are few, is an idea from the work on first passage percolation:
OpenAI, *Strict convexity and differentiability of the planar exponential first-passage limit shape*
(24 September 2026), and S. Armstrong and A. Bou-Rabee, *Geodesics and the limit shape in planar
first-passage percolation* (28 November 2026), Part V.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory
open Finset (range)
open scoped NNReal

namespace KExclusionFlux.KExclusion.Price

/-! ### Following a sequence by whole numbers -/

/-- The row of a sequence: it is kept as long as it is at a distance of at most one. -/
noncomputable def row (p : ℕ → ℝ) : ℕ → ℤ
  | 0 => 0
  | j + 1 => if |p (j + 1) - row p j| ≤ 1 then row p j else round (p (j + 1))

theorem cast_natAbs_eq (k : ℤ) : ((k.natAbs : ℕ) : ℝ) = |(k : ℝ)| := by
  rw [Nat.cast_natAbs, Int.cast_abs]

theorem row_step (p : ℕ → ℝ) (j : ℕ) :
    |((row p (j + 1) - row p j : ℤ) : ℝ)| + 3 * |p (j + 1) - row p (j + 1)| ≤
      3 * |p (j + 1) - p j| + 3 * |p j - row p j| := by
  have h₁ := abs_sub_le (p (j + 1)) (p j) (row p j)
  by_cases h : |p (j + 1) - row p j| ≤ 1
  · have e : row p (j + 1) = row p j := if_pos h
    rw [e, sub_self, Int.cast_zero, abs_zero]
    linarith
  · have e : row p (j + 1) = round (p (j + 1)) := if_neg h
    have h₂ := abs_sub_round (p (j + 1))
    have h₃ := abs_sub_le ((round (p (j + 1)) : ℤ) : ℝ) (p (j + 1)) (row p j)
    rw [abs_sub_comm _ (p (j + 1))] at h₃
    rw [e, Int.cast_sub]
    linarith [not_le.1 h]

theorem abs_sub_row_le (p : ℕ → ℝ) (h₀ : p 0 = 0) (j : ℕ) : |p j - row p j| ≤ 1 := by
  cases j with
  | zero =>
    have e : row p 0 = 0 := rfl
    rw [e, h₀, Int.cast_zero, sub_zero, abs_zero]
    exact zero_le_one
  | succ j =>
    by_cases h : |p (j + 1) - row p j| ≤ 1
    · have e : row p (j + 1) = row p j := if_pos h
      rwa [e]
    · have e : row p (j + 1) = round (p (j + 1)) := if_neg h
      rw [e]
      exact (abs_sub_round _).trans (by norm_num)

/-- **Following a sequence by whole numbers with few changes.** -/
theorem exists_rows (p : ℕ → ℝ) (h₀ : p 0 = 0) : ∃ i : ℕ → ℤ, i 0 = 0 ∧
    (∀ j, |p j - i j| ≤ 1) ∧ ∀ N, ((∑ j ∈ range N, (i (j + 1) - i j).natAbs : ℕ) : ℝ) ≤
      3 * ∑ j ∈ range N, |p (j + 1) - p j| := by
  refine ⟨row p, rfl, abs_sub_row_le p h₀, fun N ↦ ?_⟩
  have h : ((∑ j ∈ range N, (row p (j + 1) - row p j).natAbs : ℕ) : ℝ) +
      3 * |p N - row p N| ≤ 3 * ∑ j ∈ range N, |p (j + 1) - p j| := by
    induction N with
    | zero =>
      have e : row p 0 = 0 := rfl
      rw [Finset.sum_range_zero, Finset.sum_range_zero, e, h₀, Int.cast_zero, sub_zero, abs_zero,
        Nat.cast_zero, mul_zero, add_zero]
    | succ N ih =>
      have h₁ := row_step p N
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Nat.cast_add, cast_natAbs_eq]
      linarith
  have h₁ := abs_nonneg (p N - row p N)
  linarith

/-! ### One sequence of places -/

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Hoeffding's inequality for the lower side, with a bound for the means. -/
theorem real_sum_le_le [IsProbabilityMeasure μ] {Y : ℕ → Ω → ℝ} (hY : ∀ j, Measurable (Y j))
    (hind : iIndepFun Y μ) {s δ m : ℝ} (hs : 0 < s) (hb : ∀ j ω, |Y j ω| ≤ s)
    (hm : ∀ j, m ≤ ∫ ω, Y j ω ∂μ) (hδ : 0 ≤ δ) (N : ℕ) :
    μ.real {ω | ∑ j ∈ range N, Y j ω ≤ N * (m - δ)} ≤
      Real.exp (-(δ ^ 2 * N / (2 * s ^ 2))) := by
  have h₁ : iIndepFun (fun j ω ↦ -Y j ω - ∫ ω', -Y j ω' ∂μ) μ :=
    hind.comp (fun j y ↦ -y - ∫ ω', -Y j ω' ∂μ) fun j ↦ measurable_neg.sub_const _
  have h₂ : ∀ j < N, HasSubgaussianMGF (fun ω ↦ -Y j ω - ∫ ω', -Y j ω' ∂μ)
      ((‖s - -s‖₊ / 2) ^ 2) μ := fun j _ ↦
    hasSubgaussianMGF_of_mem_Icc (X := fun ω ↦ -Y j ω) (hY j).neg.aemeasurable
      (ae_of_all _ fun ω ↦ by
        have h₃ := abs_le.1 (hb j ω)
        exact Set.mem_Icc.2 ⟨by linarith [h₃.2], by linarith [h₃.1]⟩)
  have h₃ := HasSubgaussianMGF.measure_sum_range_ge_le_of_iIndepFun h₁ h₂
    (mul_nonneg hδ (Nat.cast_nonneg (α := ℝ) N))
  have hc : (((‖s - -s‖₊ / 2) ^ 2 : ℝ≥0) : ℝ) = s ^ 2 := by
    rw [NNReal.coe_pow, NNReal.coe_div, coe_nnnorm, Real.norm_of_nonneg (by linarith),
      NNReal.coe_ofNat]
    ring
  have h₄ : -(δ * N) ^ 2 / (2 * N * s ^ 2) = -(δ ^ 2 * N / (2 * s ^ 2)) := by
    rcases N.eq_zero_or_pos with h | h
    · simp [h]
    · have h₅ : (N : ℝ) ≠ 0 := (by exact_mod_cast h : (0 : ℝ) < N).ne'
      rw [neg_div, neg_inj, div_eq_div_iff (mul_ne_zero (mul_ne_zero two_ne_zero h₅)
        (pow_pos hs 2).ne') (mul_ne_zero two_ne_zero (pow_pos hs 2).ne')]
      ring
  rw [hc, h₄] at h₃
  refine (measureReal_mono fun ω hω ↦ ?_).trans h₃
  have h₅ : ∑ j ∈ range N, Y j ω ≤ N * (m - δ) := hω
  have h₆ : ∑ j ∈ range N, m ≤ ∑ j ∈ range N, ∫ ω', Y j ω' ∂μ := Finset.sum_le_sum fun j _ ↦ hm j
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h₆
  have h₇ : ∑ j ∈ range N, (-Y j ω - ∫ ω', -Y j ω' ∂μ) =
      ∑ j ∈ range N, (∫ ω', Y j ω' ∂μ) - ∑ j ∈ range N, Y j ω := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_neg]
    ring
  change δ * N ≤ ∑ j ∈ range N, (-Y j ω - ∫ ω', -Y j ω' ∂μ)
  rw [h₇]
  linarith

/-! ### All sequences with few changes -/

/-- The sequence that begins in zero and has the given steps. -/
def walk {N : ℕ} (d : Fin N → ℤ) (j : ℕ) : ℤ :=
  ∑ l ∈ range j, if h : l < N then d ⟨l, h⟩ else 0

theorem walk_steps {N : ℕ} (i : ℕ → ℤ) (h₀ : i 0 = 0) {j : ℕ} (hj : j ≤ N) :
    walk (fun l : Fin N ↦ i (l + 1) - i l) j = i j := by
  have h₁ : walk (fun l : Fin N ↦ i (l + 1) - i l) j = ∑ l ∈ range j, (i (l + 1) - i l) :=
    Finset.sum_congr rfl fun l hl ↦ dif_pos ((Finset.mem_range.1 hl).trans_le hj)
  rw [h₁, Finset.sum_range_sub, h₀, sub_zero]

/-- The lists of `N` steps that add up to at most `D`. -/
noncomputable def stepLists (D N : ℕ) : Finset (Fin N → ℤ) :=
  (Fintype.piFinset fun _ : Fin N ↦ Finset.Icc (-(D : ℤ)) D).filter
    fun d ↦ ∑ l, (d l).natAbs ≤ D

theorem mem_stepLists {D N : ℕ} {d : Fin N → ℤ} (h : ∑ l, (d l).natAbs ≤ D) :
    d ∈ stepLists D N := by
  refine Finset.mem_filter.2 ⟨Fintype.mem_piFinset.2 fun l ↦ Finset.mem_Icc.2 ?_, h⟩
  have h₁ := (Finset.single_le_sum (f := fun l ↦ (d l).natAbs) (fun _ _ ↦ Nat.zero_le _)
    (Finset.mem_univ l)).trans h
  have h₂ : (d l).natAbs ≤ D := h₁
  omega

theorem sum_pow_natAbs_le {x : ℝ} (h₀ : 0 ≤ x) (h₁ : x ≤ 1 / 2) (S : Finset ℤ) :
    ∑ k ∈ S, x ^ k.natAbs ≤ Real.exp (4 * x) := by
  have h₂ := sum_le_hasSum S (fun k _ ↦ pow_nonneg h₀ _)
    (hasSum_pow_natAbs h₀ (h₁.trans_lt (by norm_num)))
  have h₃ : 0 < 1 - x := by linarith
  have h₄ : (1 - x)⁻¹ + x * (1 - x)⁻¹ ≤ 4 * x + 1 := by
    rw [← one_add_mul, ← div_eq_mul_inv, div_le_iff₀ h₃]
    have h₅ : 0 ≤ x * (1 / 2 - x) := mul_nonneg h₀ (by linarith)
    linarith
  exact h₂.trans (h₄.trans (Real.add_one_le_exp _))

/-- **There are not many lists of steps.** -/
theorem card_stepLists_mul_le {x : ℝ} (h₀ : 0 ≤ x) (h₁ : x ≤ 1 / 2) (D N : ℕ) :
    ((stepLists D N).card : ℝ) * x ^ D ≤ Real.exp (4 * x * N) := by
  calc ((stepLists D N).card : ℝ) * x ^ D
      = ∑ _d ∈ stepLists D N, x ^ D := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ d ∈ stepLists D N, ∏ l, x ^ (d l).natAbs := by
        refine Finset.sum_le_sum fun d hd ↦ ?_
        rw [Finset.prod_pow_eq_pow_sum]
        exact pow_le_pow_of_le_one h₀ (by linarith) (Finset.mem_filter.1 hd).2
    _ ≤ ∑ d ∈ Fintype.piFinset fun _ : Fin N ↦ Finset.Icc (-(D : ℤ)) D,
          ∏ l, x ^ (d l).natAbs :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun d _ _ ↦ Finset.prod_nonneg fun l _ ↦ pow_nonneg h₀ _
    _ = ∏ _l : Fin N, ∑ k ∈ Finset.Icc (-(D : ℤ)) D, x ^ k.natAbs :=
        (Finset.prod_univ_sum (fun _ : Fin N ↦ Finset.Icc (-(D : ℤ)) D)
          fun _ k ↦ x ^ k.natAbs).symm
    _ ≤ ∏ _l : Fin N, Real.exp (4 * x) :=
        Finset.prod_le_prod₀ (fun _ _ ↦ Finset.sum_nonneg fun k _ ↦ pow_nonneg h₀ _)
          fun _ _ ↦ sum_pow_natAbs_le h₀ h₁ _
    _ = Real.exp (4 * x * N) := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_nat_mul, mul_comm]

/-- **Sums along all ways with few changes.** -/
theorem real_exists_way_le [IsProbabilityMeasure μ] {Y : ℕ → ℤ → Ω → ℝ}
    (hY : ∀ j i, Measurable (Y j i)) (hind : ∀ i : ℕ → ℤ, iIndepFun (fun j ↦ Y j (i j)) μ)
    {s δ m x : ℝ} (hs : 0 < s) (hb : ∀ j i ω, |Y j i ω| ≤ s) (hm : ∀ j i, m ≤ ∫ ω, Y j i ω ∂μ)
    (hδ : 0 ≤ δ) (hx : 0 < x) (hx' : x ≤ 1 / 2) (D N : ℕ) :
    μ.real {ω | ∃ i : ℕ → ℤ, i 0 = 0 ∧ ∑ j ∈ range N, (i (j + 1) - i j).natAbs ≤ D ∧
        ∑ j ∈ range N, Y j (i j) ω ≤ N * (m - δ)} * x ^ D ≤
      Real.exp (4 * x * N - δ ^ 2 * N / (2 * s ^ 2)) := by
  obtain ⟨E, hE⟩ : ∃ E : (Fin N → ℤ) → Set Ω, E = fun d ↦
      {ω | ∑ j ∈ range N, Y j (walk d j) ω ≤ N * (m - δ)} := ⟨_, rfl⟩
  have h₁ : ∀ d, μ.real (E d) ≤ Real.exp (-(δ ^ 2 * N / (2 * s ^ 2))) := fun d ↦ by
    rw [hE]
    exact real_sum_le_le (fun j ↦ hY j (walk d j)) (hind (walk d)) hs
      (fun j ω ↦ hb j (walk d j) ω) (fun j ↦ hm j (walk d j)) hδ N
  have h₂ : {ω | ∃ i : ℕ → ℤ, i 0 = 0 ∧ ∑ j ∈ range N, (i (j + 1) - i j).natAbs ≤ D ∧
      ∑ j ∈ range N, Y j (i j) ω ≤ N * (m - δ)} ⊆ ⋃ d ∈ stepLists D N, E d := by
    rintro ω ⟨i, h₀, h₃, h₄⟩
    refine Set.mem_iUnion₂.2 ⟨fun l : Fin N ↦ i (l + 1) - i l, mem_stepLists ?_, ?_⟩
    · rwa [Fin.sum_univ_eq_sum_range (fun l ↦ (i (l + 1) - i l).natAbs) N]
    · rw [hE]
      have h₅ : ∑ j ∈ range N, Y j (walk (fun l : Fin N ↦ i (l + 1) - i l) j) ω =
          ∑ j ∈ range N, Y j (i j) ω := Finset.sum_congr rfl fun j hj ↦ by
        rw [walk_steps i h₀ (Finset.mem_range.1 hj).le]
      exact h₅.le.trans h₄
  have h₃ := (measureReal_mono h₂ (measure_ne_top _ _)).trans
    ((measureReal_biUnion_finset_le (stepLists D N) E).trans
    (Finset.sum_le_sum fun d _ ↦ h₁ d))
  rw [Finset.sum_const, nsmul_eq_mul] at h₃
  have h₄ := mul_le_mul_of_nonneg_right h₃ (pow_pos hx D).le
  have h₅ := mul_le_mul_of_nonneg_right (card_stepLists_mul_le hx.le hx' D N)
    (Real.exp_pos (-(δ ^ 2 * N / (2 * s ^ 2)))).le
  rw [← Real.exp_add, ← sub_eq_add_neg] at h₅
  refine h₄.trans (le_trans (le_of_eq ?_) h₅)
  ring

end KExclusionFlux.KExclusion.Price
