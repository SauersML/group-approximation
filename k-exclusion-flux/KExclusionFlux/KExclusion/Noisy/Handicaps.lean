/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# The mean of the square of a difference, by way of handicaps

Let `u` and `v` be two prices, with `|u - v| ≤ n`.  Give the second one a handicap `c`, and take the
smaller one, `min u (v + c)`.  Its integral over all handicaps from `-n` to `n` is
`n * (u + v) - (u - v) ^ 2 / 2 - n ^ 2 / 2` (`integral_min_add`).

So let `v` and `v'` have the same mean.  If `min u (v' + c)` has a smaller mean than
`min u (v + c)`, for each handicap `c`, then the mean of `(u - v') ^ 2` is larger than that of
`(u - v) ^ 2`, by twice the integral of the savings (`integral_sq_add_le`).

The savings are integrated along `t + j`, with `t` between `0` and `1` and whole numbers `j`.  So it
is enough to know the sum of the savings over `j`, for almost all `t`.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Set

namespace KExclusionFlux.KExclusion.Noisy

/-! ### Two numbers -/

theorem integral_min_add {u v n : ℝ} (h : |u - v| ≤ n) :
    ∫ c in (-n)..n, min u (v + c) = n * (u + v) - (u - v) ^ 2 / 2 - n ^ 2 / 2 := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  have hc : Continuous fun c : ℝ ↦ min u (v + c) :=
    continuous_const.min (continuous_const.add continuous_id)
  have e1 : ∫ c in (-n)..(u - v), min u (v + c) = ∫ c in (-n)..(u - v), (v + c) := by
    refine intervalIntegral.integral_congr fun c hc ↦ ?_
    rw [uIcc_of_le h1] at hc
    exact min_eq_right (by linarith [hc.2])
  have e2 : ∫ c in (u - v)..n, min u (v + c) = ∫ _ in (u - v)..n, u := by
    refine intervalIntegral.integral_congr fun c hc ↦ ?_
    rw [uIcc_of_le h2] at hc
    exact min_eq_left (by linarith [hc.1])
  have e3 : ∫ c in (-n)..(u - v), (v + c) =
      (∫ _ in (-n)..(u - v), v) + ∫ c in (-n)..(u - v), c :=
    intervalIntegral.integral_add (continuous_const.intervalIntegrable _ _)
      (continuous_id.intervalIntegrable _ _)
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable (-n) (u - v))
    (hc.intervalIntegrable (u - v) n), e1, e2, e3, integral_id, intervalIntegral.integral_const,
    intervalIntegral.integral_const, smul_eq_mul, smul_eq_mul]
  ring

/-! ### An integral as a mean of sums -/

/-- The integral from `-n` to `n` is the integral, for `t` from `0` to `1`, of the sum over all
places `t + j`. -/
theorem integral_eq_integral_sum {g : ℝ → ℝ} (hg : Continuous g) (n : ℕ) :
    ∫ c in (-(n : ℝ))..n, g c =
      ∫ t in (0 : ℝ)..1, ∑ j ∈ Finset.range (2 * n), g (t + ((j : ℝ) - n)) := by
  have h1 : ∀ j : ℕ, ∫ t in (0 : ℝ)..1, g (t + ((j : ℝ) - n)) =
      ∫ c in ((j : ℝ) - n)..(((j + 1 : ℕ) : ℝ) - n), g c := by
    intro j
    have e1 : (0 : ℝ) + ((j : ℝ) - n) = (j : ℝ) - n := zero_add _
    have e2 : (1 : ℝ) + ((j : ℝ) - n) = ((j + 1 : ℕ) : ℝ) - n := by
      push_cast
      ring
    have h2 := intervalIntegral.integral_comp_add_right (a := 0) (b := 1) (f := g)
      (d := (j : ℝ) - n)
    rwa [e1, e2] at h2
  have h2 : ∑ j ∈ Finset.range (2 * n), ∫ c in ((j : ℝ) - n)..(((j + 1 : ℕ) : ℝ) - n), g c =
      ∫ c in (((0 : ℕ) : ℝ) - n)..(((2 * n : ℕ) : ℝ) - n), g c :=
    intervalIntegral.sum_integral_adjacent_intervals (a := fun j : ℕ ↦ (j : ℝ) - n)
      fun _ _ ↦ hg.intervalIntegrable _ _
  have e1 : ((0 : ℕ) : ℝ) - n = -(n : ℝ) := by rw [Nat.cast_zero, zero_sub]
  have e2 : ((2 * n : ℕ) : ℝ) - n = n := by
    push_cast
    ring
  rw [e1, e2] at h2
  have h3 : ∫ t in (0 : ℝ)..1, ∑ j ∈ Finset.range (2 * n), g (t + ((j : ℝ) - n)) =
      ∑ j ∈ Finset.range (2 * n), ∫ t in (0 : ℝ)..1, g (t + ((j : ℝ) - n)) :=
    intervalIntegral.integral_finsetSum fun j _ ↦
      (hg.comp (continuous_id.add continuous_const)).intervalIntegrable 0 1
  rw [← h2, h3]
  exact Finset.sum_congr rfl fun j _ ↦ (h1 j).symm

/-- If the sums are at least `κ`, then so is the integral. -/
theorem le_integral_of_sum {g : ℝ → ℝ} (hg : Continuous g) (n : ℕ) {κ : ℝ} {C : Set ℝ}
    (hC : C.Countable) (h : ∀ t ∈ Ioo (0 : ℝ) 1, t ∉ C →
      κ ≤ ∑ j ∈ Finset.range (2 * n), g (t + ((j : ℝ) - n))) :
    κ ≤ ∫ c in (-(n : ℝ))..n, g c := by
  have h1 : ∫ _ in (0 : ℝ)..1, κ = κ := by
    rw [intervalIntegral.integral_const, sub_zero, one_smul]
  have h2 : Continuous fun t : ℝ ↦ ∑ j ∈ Finset.range (2 * n), g (t + ((j : ℝ) - n)) :=
    continuous_finsetSum _ fun j _ ↦ hg.comp (continuous_id.add continuous_const)
  have h3 : (C ∪ {0, 1}).Countable := hC.union (toFinite ({0, 1} : Set ℝ)).countable
  rw [integral_eq_integral_sum hg n]
  refine h1.symm.le.trans (intervalIntegral.integral_mono_ae_restrict zero_le_one
    (continuous_const.intervalIntegrable 0 1) (h2.intervalIntegrable 0 1) ?_)
  filter_upwards [ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae (h3.ae_notMem volume)]
    with t ht hn
  have h4 : t ∉ C := fun h5 ↦ hn (Or.inl h5)
  have h5 : t ≠ 0 := fun h5 ↦ hn (Or.inr (Or.inl h5))
  have h6 : t ≠ 1 := fun h6 ↦ hn (Or.inr (Or.inr h6))
  exact h t ⟨lt_of_le_of_ne ht.1 h5.symm, lt_of_le_of_ne ht.2 h6⟩ h4

/-! ### Means -/

section Means

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {u v v' : Ω → ℝ}

theorem integrable_min_add (hu : Integrable u μ) (hv : Integrable v μ)
    (c : ℝ) : Integrable (fun ω ↦ min (u ω) (v ω + c)) μ :=
  hu.inf (hv.add (integrable_const c))

/-- The mean depends continuously on the handicap. -/
theorem continuous_mean_min (hu : Integrable u μ) (hv : Integrable v μ) :
    Continuous fun c : ℝ ↦ ∫ ω, min (u ω) (v ω + c) ∂μ := by
  refine (LipschitzWith.of_dist_le_mul (K := 1) fun c c' ↦ ?_).continuous
  have h1 : ∀ ω, ‖min (u ω) (v ω + c) - min (u ω) (v ω + c')‖ ≤ |c - c'| := fun ω ↦ by
    have h2 := abs_min_sub_min_le_max (u ω) (v ω + c) (u ω) (v ω + c')
    rw [sub_self, abs_zero, add_sub_add_left_eq_sub, max_eq_right (abs_nonneg _)] at h2
    rw [Real.norm_eq_abs]
    exact h2
  have h2 := norm_integral_le_of_norm_le_const (μ := μ) (Filter.Eventually.of_forall h1)
  rw [probReal_univ, mul_one, integral_sub (integrable_min_add hu hv c)
    (integrable_min_add hu hv c'), Real.norm_eq_abs] at h2
  rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul]
  exact h2

/-- **The mean over all handicaps.** -/
theorem integral_mean_min (mu : Measurable u) (mv : Measurable v) (hu : Integrable u μ)
    (hv : Integrable v μ) {n : ℕ} (hb : ∀ ω, |u ω - v ω| ≤ n) :
    ∫ c in (-(n : ℝ))..n, ∫ ω, min (u ω) (v ω + c) ∂μ =
      n * (∫ ω, u ω ∂μ + ∫ ω, v ω ∂μ) - (∫ ω, (u ω - v ω) ^ 2 ∂μ) / 2 - (n : ℝ) ^ 2 / 2 := by
  have hn : -(n : ℝ) ≤ n := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have ic : Integrable (fun c : ℝ ↦ |c|) (volume.restrict (Ioc (-(n : ℝ)) n)) :=
    continuous_abs.integrableOn_Ioc
  have hF : Integrable (Function.uncurry fun (c : ℝ) (ω : Ω) ↦ min (u ω) (v ω + c))
      ((volume.restrict (Ioc (-(n : ℝ)) n)).prod μ) := by
    have h1 : Measurable (Function.uncurry fun (c : ℝ) (ω : Ω) ↦ min (u ω) (v ω + c)) :=
      (mu.comp measurable_snd).min ((mv.comp measurable_snd).add measurable_fst)
    refine (((hu.abs.comp_snd _).add (hv.abs.comp_snd _)).add (ic.comp_fst μ)).mono'
      h1.aestronglyMeasurable (Filter.Eventually.of_forall fun z ↦ ?_)
    change |min (u z.2) (v z.2 + z.1)| ≤ |u z.2| + |v z.2| + |z.1|
    have h2 := abs_add_le (v z.2) z.1
    have h3 := abs_nonneg (u z.2)
    have h4 := abs_nonneg (v z.2 + z.1)
    rcases min_choice (u z.2) (v z.2 + z.1) with e | e <;> rw [e] <;> linarith
  have i2 : Integrable (fun ω ↦ (u ω - v ω) ^ 2) μ := by
    refine Integrable.of_bound ((mu.sub mv).pow_const 2).aestronglyMeasurable ((n : ℝ) ^ 2)
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hb ω) 2
  have h1 : ∫ c in (-(n : ℝ))..n, ∫ ω, min (u ω) (v ω + c) ∂μ =
      ∫ ω, (∫ c in (-(n : ℝ))..n, min (u ω) (v ω + c)) ∂μ := by
    simp only [intervalIntegral.integral_of_le hn]
    exact integral_integral_swap hF
  have h2 : ∫ ω, (∫ c in (-(n : ℝ))..n, min (u ω) (v ω + c)) ∂μ =
      ∫ ω, (n * (u ω + v ω) - (u ω - v ω) ^ 2 / 2 - (n : ℝ) ^ 2 / 2) ∂μ :=
    integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ integral_min_add (hb ω))
  have i1 : Integrable (fun ω ↦ (n : ℝ) * (u ω + v ω)) μ := (hu.add hv).const_mul _
  have h3 : ∫ ω, (n * (u ω + v ω) - (u ω - v ω) ^ 2 / 2 - (n : ℝ) ^ 2 / 2) ∂μ =
      ∫ ω, (n * (u ω + v ω) - (u ω - v ω) ^ 2 / 2) ∂μ - ∫ _ : Ω, (n : ℝ) ^ 2 / 2 ∂μ :=
    integral_sub (i1.sub (i2.div_const 2)) (integrable_const _)
  have h4 : ∫ ω, (n * (u ω + v ω) - (u ω - v ω) ^ 2 / 2) ∂μ =
      ∫ ω, (n : ℝ) * (u ω + v ω) ∂μ - ∫ ω, (u ω - v ω) ^ 2 / 2 ∂μ :=
    integral_sub i1 (i2.div_const 2)
  have h5 : ∫ ω, (u ω + v ω) ∂μ = ∫ ω, u ω ∂μ + ∫ ω, v ω ∂μ := integral_add hu hv
  have h6 : ∫ ω, (n : ℝ) * (u ω + v ω) ∂μ = n * ∫ ω, (u ω + v ω) ∂μ := integral_const_mul _ _
  have h7 : ∫ ω, (u ω - v ω) ^ 2 / 2 ∂μ = (∫ ω, (u ω - v ω) ^ 2 ∂μ) / 2 := integral_div _ _
  have h8 : ∫ _ : Ω, (n : ℝ) ^ 2 / 2 ∂μ = (n : ℝ) ^ 2 / 2 := by
    rw [integral_const, probReal_univ, one_smul]
  rw [h1, h2, h3, h4, h6, h7, h8, h5]

/-- **Savings for all handicaps make the difference larger.** -/
theorem integral_sq_add_le (mu : Measurable u) (mv : Measurable v) (mv' : Measurable v')
    (hu : Integrable u μ) (hv : Integrable v μ) (hv' : Integrable v' μ) {n : ℕ}
    (hb : ∀ ω, |u ω - v ω| ≤ n) (hb' : ∀ ω, |u ω - v' ω| ≤ n)
    (he : ∫ ω, v ω ∂μ = ∫ ω, v' ω ∂μ) {κ : ℝ} {C : Set ℝ} (hC : C.Countable)
    (h : ∀ t ∈ Ioo (0 : ℝ) 1, t ∉ C → κ ≤ ∑ j ∈ Finset.range (2 * n),
      (∫ ω, min (u ω) (v ω + (t + ((j : ℝ) - n))) ∂μ -
        ∫ ω, min (u ω) (v' ω + (t + ((j : ℝ) - n))) ∂μ)) :
    ∫ ω, (u ω - v ω) ^ 2 ∂μ + 2 * κ ≤ ∫ ω, (u ω - v' ω) ^ 2 ∂μ := by
  have c1 := continuous_mean_min hu hv
  have c2 := continuous_mean_min hu hv'
  have h1 := le_integral_of_sum (c1.sub c2) n hC h
  have h2 : ∫ c in (-(n : ℝ))..n, (∫ ω, min (u ω) (v ω + c) ∂μ - ∫ ω, min (u ω) (v' ω + c) ∂μ) =
      (∫ c in (-(n : ℝ))..n, ∫ ω, min (u ω) (v ω + c) ∂μ) -
        ∫ c in (-(n : ℝ))..n, ∫ ω, min (u ω) (v' ω + c) ∂μ :=
    intervalIntegral.integral_sub (c1.intervalIntegrable _ _) (c2.intervalIntegrable _ _)
  rw [integral_mean_min mu mv hu hv hb, integral_mean_min mu mv' hu hv' hb', he] at h2
  have h3 := h1.trans_eq h2
  linarith

end Means

end KExclusionFlux.KExclusion.Noisy
