/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.Probability.Kernel.Defs
public import Mathlib.Probability.ProbabilityMassFunction.Integrals
public import Mathlib.Topology.Algebra.ConstMulAction
public import Mathlib.Topology.MetricSpace.IsometricSMul
public import Mathlib.Topology.MetricSpace.Thickening

/-!
# Equivariant weights on a group that acts properly and cocompactly

`Γ` acts properly, cocompactly and by isometries on a proper metric space `H`.  Then there is a
family of probability measures `w y` on `Γ`, one for every point `y` of `H`, that is equivariant and
Lipschitz: the integrals of a bounded function `φ` against `w y` and `w y'` differ by at most
`L * sup |φ| * dist y y'` (`exists_weights`).

The weight of `γ` is a function with compact support, evaluated at `γ⁻¹ y` and divided by the sum
over the group.  Only a bounded number of terms of this sum are not zero.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace QuaternionicCayleyMERigidity.Lib.Taut.Ergodic

section Bump

variable {H : Type*} [PseudoMetricSpace H]

/-- A function that is `1` on `K` and `0` where the distance from `K` is at least `1`. -/
noncomputable def bump (K : Set H) (y : H) : ℝ := max (1 - Metric.infDist y K) 0

theorem bump_nonneg (K : Set H) (y : H) : 0 ≤ bump K y := le_max_right _ _

theorem bump_eq_one {K : Set H} {y : H} (hy : y ∈ K) : bump K y = 1 := by
  rw [bump, Metric.infDist_zero_of_mem hy, sub_zero, max_eq_left zero_le_one]

theorem abs_bump_sub_le (K : Set H) (y y' : H) : |bump K y - bump K y'| ≤ dist y y' := by
  refine (abs_max_sub_max_le_abs _ _ _).trans (abs_le.2 ⟨?_, ?_⟩)
  · have h := Metric.infDist_le_infDist_add_dist (s := K) (x := y) (y := y')
    linarith
  · have h := Metric.infDist_le_infDist_add_dist (s := K) (x := y') (y := y)
    rw [dist_comm] at h
    linarith

theorem continuous_bump (K : Set H) : Continuous (bump K) := by
  have h : LipschitzWith 1 (bump K) := LipschitzWith.of_dist_le_mul fun y y' ↦ by
    rw [NNReal.coe_one, one_mul, Real.dist_eq]
    exact abs_bump_sub_le K y y'
  exact h.continuous

theorem mem_cthickening_of_bump_ne_zero {K : Set H} (hK : K.Nonempty) {y : H}
    (h : bump K y ≠ 0) : y ∈ Metric.cthickening 1 K := by
  refine Metric.thickening_subset_cthickening 1 K
    ((Metric.mem_thickening_iff_infDist_lt hK).2 ?_)
  by_contra h1
  exact h (max_eq_right (by linarith [not_lt.1 h1]))

end Bump

/-- How a quotient depends on numerator and denominator. -/
theorem abs_div_sub_div_le {U U' S S' C : ℝ} (hS : 1 ≤ S) (hS' : 0 < S') (h : |U' / S'| ≤ C) :
    |U / S - U' / S'| ≤ |U - U'| + C * |S - S'| := by
  have hS0 : 0 < S := zero_lt_one.trans_le hS
  have h1 : U / S * S = U := div_mul_cancel₀ U hS0.ne'
  have h2 : U' / S' * S' = U' := div_mul_cancel₀ U' hS'.ne'
  have h3 : U / S - U' / S' = (U - U' + U' / S' * (S' - S)) / S := by
    rw [eq_div_iff hS0.ne']
    linear_combination h1 - h2
  rw [h3, abs_div, abs_of_pos hS0]
  refine (div_le_self (abs_nonneg _) hS).trans ((abs_add_le _ _).trans ?_)
  rw [abs_mul, abs_sub_comm S' S]
  have h4 := mul_le_mul_of_nonneg_right h (abs_nonneg (S - S'))
  linarith

section Weights

variable {Γ H : Type*} [Group Γ] [PseudoMetricSpace H] [MulAction Γ H]

/-- The sum over the group of the values of `φ`, with the weights `bump K (γ⁻¹ y)`. -/
noncomputable def total (K : Set H) (φ : Γ → ℝ) (y : H) : ℝ :=
  ∑' γ : Γ, bump K (γ⁻¹ • y) * φ γ

theorem total_smul (K : Set H) (φ : Γ → ℝ) (g : Γ) (y : H) :
    total K φ (g • y) = total K (fun γ ↦ φ (g * γ)) y := by
  have h := (Equiv.mulLeft g).tsum_eq fun γ : Γ ↦ bump K (γ⁻¹ • g • y) * φ γ
  refine h.symm.trans (tsum_congr fun γ ↦ ?_)
  simp only [Equiv.coe_mulLeft, mul_inv_rev, mul_smul, inv_smul_smul]

variable {K : Set H}

theorem total_eq_sum {A : Finset Γ} {y : H} (hA : ∀ γ ∉ A, bump K (γ⁻¹ • y) = 0) (φ : Γ → ℝ) :
    total K φ y = ∑ γ ∈ A, bump K (γ⁻¹ • y) * φ γ :=
  tsum_eq_sum fun γ hγ ↦ by rw [hA γ hγ, zero_mul]

theorem one_le_total {A : Finset Γ} {y : H} (hA : ∀ γ ∉ A, bump K (γ⁻¹ • y) = 0)
    (hy : ∃ g : Γ, g • y ∈ K) : 1 ≤ total K (fun _ : Γ ↦ (1 : ℝ)) y := by
  obtain ⟨g, hg⟩ := hy
  have h1 : bump K (g⁻¹⁻¹ • y) = 1 := by rw [inv_inv, bump_eq_one hg]
  have hmem : g⁻¹ ∈ A := by
    by_contra h
    rw [hA _ h] at h1
    exact zero_ne_one h1
  calc (1 : ℝ) = bump K (g⁻¹⁻¹ • y) * 1 := by rw [h1, mul_one]
    _ ≤ ∑ γ ∈ A, bump K (γ⁻¹ • y) * 1 :=
        Finset.single_le_sum (f := fun γ : Γ ↦ bump K (γ⁻¹ • y) * 1)
          (fun γ _ ↦ mul_nonneg (bump_nonneg _ _) zero_le_one) hmem
    _ = total K (fun _ : Γ ↦ (1 : ℝ)) y := (total_eq_sum hA _).symm

/-- The number of terms that are not zero is bounded. -/
theorem exists_card_le [ProperSpace H] [ProperlyDiscontinuousSMul Γ H] (hK : IsCompact K)
    (hcov : ∀ y : H, ∃ g : Γ, g • y ∈ K) :
    ∃ N : ℕ, ∀ y : H, ∃ A : Finset Γ, A.card ≤ N ∧ ∀ γ ∉ A, bump K (γ⁻¹ • y) = 0 := by
  classical
  have hfin := ProperlyDiscontinuousSMul.finite_disjoint_inter_image (Γ := Γ) hK
    (hK.cthickening (r := 1))
  refine ⟨hfin.toFinset.card, fun y ↦ ?_⟩
  obtain ⟨g, hg⟩ := hcov y
  refine ⟨hfin.toFinset.image fun δ ↦ g⁻¹ * δ⁻¹, Finset.card_image_le, fun γ hγ ↦ ?_⟩
  by_contra h
  refine hγ (Finset.mem_image.2 ⟨γ⁻¹ * g⁻¹, hfin.mem_toFinset.2 ?_, by
    rw [mul_inv_rev, inv_inv, inv_inv, inv_mul_cancel_left]⟩)
  refine ⟨γ⁻¹ • y, ⟨g • y, hg, ?_⟩, mem_cthickening_of_bump_ne_zero ⟨_, hg⟩ h⟩
  change (γ⁻¹ * g⁻¹) • g • y = γ⁻¹ • y
  rw [mul_smul, inv_smul_smul]

theorem abs_total_sub_le [IsIsometricSMul Γ H] {N : ℕ}
    (hN : ∀ y : H, ∃ A : Finset Γ, A.card ≤ N ∧ ∀ γ ∉ A, bump K (γ⁻¹ • y) = 0) {φ : Γ → ℝ}
    {C : ℝ} (hφ : ∀ γ, |φ γ| ≤ C) (y y' : H) :
    |total K φ y - total K φ y'| ≤ 2 * N * C * dist y y' := by
  classical
  obtain ⟨A, hAN, hA⟩ := hN y
  obtain ⟨A', hAN', hA'⟩ := hN y'
  have hC : 0 ≤ C := (abs_nonneg _).trans (hφ 1)
  rw [total_eq_sum (A := A ∪ A') (fun γ hγ ↦ hA γ fun h ↦ hγ (Finset.mem_union_left _ h)) φ,
    total_eq_sum (A := A ∪ A') (fun γ hγ ↦ hA' γ fun h ↦ hγ (Finset.mem_union_right _ h)) φ,
    ← Finset.sum_sub_distrib]
  have hcard : ((A ∪ A').card : ℝ) ≤ 2 * N := by
    have h : (A ∪ A').card ≤ 2 * N := (Finset.card_union_le A A').trans (by omega)
    exact_mod_cast h
  calc |∑ γ ∈ A ∪ A', (bump K (γ⁻¹ • y) * φ γ - bump K (γ⁻¹ • y') * φ γ)|
      ≤ ∑ γ ∈ A ∪ A', |bump K (γ⁻¹ • y) * φ γ - bump K (γ⁻¹ • y') * φ γ| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _γ ∈ A ∪ A', dist y y' * C := Finset.sum_le_sum fun γ _ ↦ by
        rw [← sub_mul, abs_mul]
        exact mul_le_mul ((abs_bump_sub_le K _ _).trans_eq (dist_smul γ⁻¹ y y')) (hφ γ)
          (abs_nonneg _) dist_nonneg
    _ = (A ∪ A').card * (dist y y' * C) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 2 * N * (dist y y' * C) :=
        mul_le_mul_of_nonneg_right hcard (mul_nonneg dist_nonneg hC)
    _ = 2 * N * C * dist y y' := by ring

/-- **Equivariant weights.**  A family of probability measures on `Γ`, indexed by the points of `H`,
that is Lipschitz and equivariant. -/
theorem exists_weights [Countable Γ] [MeasurableSpace Γ] [DiscreteMeasurableSpace Γ]
    [ProperSpace H] [ProperlyDiscontinuousSMul Γ H] [IsIsometricSMul Γ H] [MeasurableSpace H]
    [BorelSpace H] (hK : IsCompact K) (hcov : ∀ y : H, ∃ g : Γ, g • y ∈ K) :
    ∃ (w : Kernel H Γ) (L : ℝ), IsMarkovKernel w ∧
      (∀ (φ : Γ → ℝ) (C : ℝ), (∀ γ, |φ γ| ≤ C) → ∀ y y' : H,
        |(∫ γ, φ γ ∂w y) - ∫ γ, φ γ ∂w y'| ≤ L * C * dist y y') ∧
      ∀ (φ : Γ → ℝ) (C : ℝ), (∀ γ, |φ γ| ≤ C) → ∀ (g : Γ) (y : H),
        ∫ γ, φ γ ∂w (g • y) = ∫ γ, φ (g * γ) ∂w y := by
  obtain ⟨N, hN⟩ := exists_card_le hK hcov
  let S : H → ℝ := total K fun _ : Γ ↦ (1 : ℝ)
  have hS1 : ∀ y, 1 ≤ S y := fun y ↦ by
    obtain ⟨A, -, hA⟩ := hN y
    exact one_le_total hA (hcov y)
  have hS0 : ∀ y, 0 < S y := fun y ↦ zero_lt_one.trans_le (hS1 y)
  have hSlip : ∀ y y', |S y - S y'| ≤ 2 * N * dist y y' := fun y y' ↦ by
    have h := abs_total_sub_le hN (φ := fun _ : Γ ↦ (1 : ℝ)) (C := 1) (fun _ ↦ abs_one.le) y y'
    rwa [mul_one] at h
  have hScont : Continuous S := by
    have hcoe : ((2 * (N : ℝ≥0) : ℝ≥0) : ℝ) = 2 * N := by simp
    have h : LipschitzWith (2 * (N : ℝ≥0)) S := LipschitzWith.of_dist_le_mul fun y y' ↦ by
      rw [Real.dist_eq, hcoe]
      exact hSlip y y'
    exact h.continuous
  have hq : ∀ (y : H) (γ : Γ), 0 ≤ bump K (γ⁻¹ • y) / S y := fun y γ ↦
    div_nonneg (bump_nonneg _ _) (hS0 y).le
  have hsum : ∀ y : H, HasSum (fun γ : Γ ↦ ENNReal.ofReal (bump K (γ⁻¹ • y) / S y)) 1 := by
    intro y
    obtain ⟨A, -, hA⟩ := hN y
    have h1 : ∑ γ ∈ A, bump K (γ⁻¹ • y) = S y := by
      have h := total_eq_sum (K := K) hA fun _ : Γ ↦ (1 : ℝ)
      simp only [mul_one] at h
      exact h.symm
    have h2 : ∑ γ ∈ A, ENNReal.ofReal (bump K (γ⁻¹ • y) / S y) = 1 := by
      rw [← ENNReal.ofReal_sum_of_nonneg fun γ _ ↦ hq y γ, ← Finset.sum_div, h1,
        div_self (hS0 y).ne', ENNReal.ofReal_one]
    have h3 : HasSum (fun γ : Γ ↦ ENNReal.ofReal (bump K (γ⁻¹ • y) / S y))
        (∑ γ ∈ A, ENNReal.ofReal (bump K (γ⁻¹ • y) / S y)) :=
      hasSum_sum_of_ne_finset_zero fun γ hγ ↦ by
        change ENNReal.ofReal (bump K (γ⁻¹ • y) / S y) = 0
        rw [hA γ hγ, zero_div, ENNReal.ofReal_zero]
    rwa [h2] at h3
  let p : H → PMF Γ := fun y ↦ ⟨fun γ ↦ ENNReal.ofReal (bump K (γ⁻¹ • y) / S y), hsum y⟩
  have hp : ∀ y γ, p y γ = ENNReal.ofReal (bump K (γ⁻¹ • y) / S y) := fun _ _ ↦ rfl
  have hpm : ∀ γ : Γ, Measurable fun y ↦ p y γ := fun γ ↦ by
    have h1 : Continuous fun y : H ↦ bump K (γ⁻¹ • y) :=
      (continuous_bump K).comp (continuous_const_smul γ⁻¹)
    exact ENNReal.measurable_ofReal.comp (h1.div hScont fun y ↦ (hS0 y).ne').measurable
  have hmeas : Measurable fun y ↦ (p y).toMeasure := by
    refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
    have h1 : (fun y ↦ (p y).toMeasure s) = fun y ↦ ∑' γ, s.indicator (p y) γ :=
      funext fun y ↦ PMF.toMeasure_apply (p y) hs
    rw [h1]
    refine Measurable.tsum fun γ ↦ ?_
    by_cases hγ : γ ∈ s
    · simpa only [indicator_of_mem hγ] using hpm γ
    · simpa only [indicator_of_notMem hγ] using measurable_const
  let w : Kernel H Γ := ⟨fun y ↦ (p y).toMeasure, hmeas⟩
  have hw : IsMarkovKernel w := ⟨fun y ↦ PMF.toMeasure.isProbabilityMeasure (p y)⟩
  have hint : ∀ (φ : Γ → ℝ) (C : ℝ), (∀ γ, |φ γ| ≤ C) → ∀ y,
      ∫ γ, φ γ ∂w y = total K φ y / S y := by
    intro φ C hφ y
    have h1 : Integrable φ (p y).toMeasure :=
      Integrable.of_bound Measurable.of_discrete.aestronglyMeasurable C (Eventually.of_forall hφ)
    change ∫ γ, φ γ ∂(p y).toMeasure = _
    rw [PMF.integral_eq_tsum (p y) φ h1, total, ← tsum_div_const]
    refine tsum_congr fun γ ↦ ?_
    rw [hp, ENNReal.toReal_ofReal (hq y γ), smul_eq_mul, div_mul_eq_mul_div]
  refine ⟨w, 4 * N, hw, fun φ C hφ y y' ↦ ?_, fun φ C hφ g y ↦ ?_⟩
  · have hC : 0 ≤ C := (abs_nonneg _).trans (hφ 1)
    have h1 : |total K φ y' / S y'| ≤ C := by
      rw [← hint φ C hφ y']
      have h2 := norm_integral_le_of_norm_le_const (μ := w y') (f := φ) (C := C)
        (Eventually.of_forall hφ)
      rwa [probReal_univ, mul_one] at h2
    rw [hint φ C hφ y, hint φ C hφ y']
    calc |total K φ y / S y - total K φ y' / S y'|
        ≤ |total K φ y - total K φ y'| + C * |S y - S y'| := abs_div_sub_div_le (hS1 y) (hS0 y') h1
      _ ≤ 2 * N * C * dist y y' + C * (2 * N * dist y y') :=
          add_le_add (abs_total_sub_le hN hφ y y') (mul_le_mul_of_nonneg_left (hSlip y y') hC)
      _ = 4 * N * C * dist y y' := by ring
  · have h1 : S (g • y) = S y := total_smul K (fun _ : Γ ↦ (1 : ℝ)) g y
    rw [hint φ C hφ (g • y), hint (fun γ ↦ φ (g * γ)) C (fun γ ↦ hφ (g * γ)) y, total_smul, h1]

end Weights

end QuaternionicCayleyMERigidity.Lib.Taut.Ergodic
