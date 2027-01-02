/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.Independence.Integration
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Group.LIntegral
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Burke's property for exponential last passage percolation

The cell map `(I, J, w) ↦ (w + (I - J)⁺, w + (J - I)⁺)` preserves the law of independent
exponentials of rates `α`, `1 - α` when `w` is a fresh exponential of rate `1`.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace FiniteRangeExclusion.Tasep

instance sFinite_expMeasure (r : ℝ) : SFinite (expMeasure r) := by
  unfold expMeasure gammaMeasure
  infer_instance

theorem expMeasure_eq_withDensity (r : ℝ) :
    expMeasure r = volume.withDensity (exponentialPDF r) := rfl

theorem measurable_exponentialPDF' (r : ℝ) : Measurable (exponentialPDF r) :=
  (measurable_exponentialPDFReal r).ennreal_ofReal

theorem lintegral_expMeasure (r : ℝ) {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f x ∂expMeasure r = ∫⁻ x, exponentialPDF r x * f x := by
  rw [expMeasure_eq_withDensity,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_exponentialPDF' r) hf]
  rfl

theorem ae_nonneg_expMeasure (r : ℝ) : ∀ᵐ x ∂expMeasure r, 0 ≤ x := by
  rw [expMeasure_eq_withDensity, ae_withDensity_iff (measurable_exponentialPDF' r)]
  refine ae_of_all _ fun x hx => ?_
  by_contra h
  exact hx (exponentialPDF_of_neg (not_le.1 h))

theorem exponentialPDF_mul_add {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (h : α + β = 1)
    (y : ℝ) {d : ℝ} (hd : 0 ≤ d) :
    exponentialPDF α (y + d) * exponentialPDF β y
      = ENNReal.ofReal β * (exponentialPDF 1 y * exponentialPDF α d) := by
  rcases lt_or_ge y 0 with hy | hy
  · rw [exponentialPDF_of_neg (r := β) hy, exponentialPDF_of_neg (r := 1) hy]
    simp
  · rw [exponentialPDF_of_nonneg (add_nonneg hy hd), exponentialPDF_of_nonneg hy,
      exponentialPDF_of_nonneg hy, exponentialPDF_of_nonneg hd,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul hβ]
    congr 1
    have hb : β = 1 - α := by linarith
    have e : Real.exp (-(α * (y + d))) * Real.exp (-(β * y))
        = Real.exp (-(1 * y)) * Real.exp (-(α * d)) := by
      rw [← Real.exp_add, ← Real.exp_add, hb]
      congr 1
      ring
    linear_combination α * β * e

/-- Split of a pair of exponentials into the smaller one and the excess of the other. -/
theorem lintegral_expPair {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (h : α + β = 1)
    {f : ℝ × ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ p, f p ∂(expMeasure α).prod (expMeasure β)
      = ENNReal.ofReal β * ∫⁻ u, ∫⁻ d, f (u + d, u) ∂expMeasure α ∂expMeasure 1
        + ENNReal.ofReal α * ∫⁻ u, ∫⁻ d, f (u, u + d) ∂expMeasure β ∂expMeasure 1 := by
  have pm := measurable_exponentialPDF'
  set F : ℝ → ℝ → ℝ≥0∞ := fun x y => exponentialPDF α x * exponentialPDF β y * f (x, y)
    with hF
  have hFm : Measurable (Function.uncurry F) :=
    (((pm α).comp measurable_fst).mul ((pm β).comp measurable_snd)).mul hf
  have h0 : ∫⁻ p, f p ∂(expMeasure α).prod (expMeasure β) = ∫⁻ x, ∫⁻ y, F x y := by
    rw [lintegral_prod _ hf.aemeasurable,
      lintegral_expMeasure α (hf.lintegral_prod_right')]
    refine lintegral_congr fun x => ?_
    rw [lintegral_expMeasure β (f := fun y => f (x, y)) (by fun_prop),
      ← lintegral_const_mul _ (by fun_prop)]
    exact lintegral_congr fun y => (mul_assoc _ _ _).symm
  set G1 : ℝ → ℝ → ℝ≥0∞ := fun x y => if y ≤ x then F x y else 0 with hG1
  set G2 : ℝ → ℝ → ℝ≥0∞ := fun x y => if x < y then F x y else 0 with hG2
  have hG1m : Measurable (Function.uncurry G1) :=
    Measurable.ite (measurableSet_le measurable_snd measurable_fst) hFm measurable_const
  have hG2m : Measurable (Function.uncurry G2) :=
    Measurable.ite (measurableSet_lt measurable_fst measurable_snd) hFm measurable_const
  have h1 : ∫⁻ x, ∫⁻ y, F x y = (∫⁻ x, ∫⁻ y, G1 x y) + ∫⁻ x, ∫⁻ y, G2 x y := by
    have m1 : Measurable fun x => ∫⁻ y, G1 x y := hG1m.lintegral_prod_right'
    rw [← lintegral_add_left m1]
    refine lintegral_congr fun x => ?_
    rw [← lintegral_add_left (f := fun y => G1 x y) (hG1m.comp measurable_prodMk_left)]
    refine lintegral_congr fun y => ?_
    simp only [hG1, hG2]
    by_cases hxy : y ≤ x
    · rw [ite_eq_left hxy, ite_eq_right (not_lt.2 hxy), add_zero]
    · rw [ite_eq_right hxy, ite_eq_left (not_le.1 hxy), zero_add]
  have h2 : ∫⁻ x, ∫⁻ y, G1 x y
      = ENNReal.ofReal β * ∫⁻ u, ∫⁻ d, f (u + d, u) ∂expMeasure α ∂expMeasure 1 := by
    have hk : Measurable fun q : ℝ × ℝ => f (q.1 + q.2, q.1) := by fun_prop
    have mk : Measurable fun u => ∫⁻ d, f (u + d, u) ∂expMeasure α := hk.lintegral_prod_right'
    have mk' : Measurable fun u => exponentialPDF 1 u * ∫⁻ d, f (u + d, u) ∂expMeasure α :=
      (pm 1).mul mk
    rw [lintegral_lintegral_swap hG1m.aemeasurable, lintegral_expMeasure 1 mk,
      ← lintegral_const_mul _ mk']
    refine lintegral_congr fun y => ?_
    have hky : Measurable fun d : ℝ => f (y + d, y) := by fun_prop
    have mm : Measurable fun d => exponentialPDF α d * f (y + d, y) := (pm α).mul hky
    rw [← lintegral_add_left_eq_self (fun x => G1 x y) y, lintegral_expMeasure α hky,
      ← lintegral_const_mul _ mm, ← lintegral_const_mul _ (mm.const_mul (exponentialPDF 1 y))]
    refine lintegral_congr fun d => ?_
    simp only [hG1, hF]
    by_cases hd : 0 ≤ d
    · rw [ite_eq_left (le_add_of_nonneg_right hd), exponentialPDF_mul_add hα hβ h y hd]
      ring
    · rw [ite_eq_right (by linarith), exponentialPDF_of_neg (not_le.1 hd)]
      simp
  have h3 : ∫⁻ x, ∫⁻ y, G2 x y
      = ENNReal.ofReal α * ∫⁻ u, ∫⁻ d, f (u, u + d) ∂expMeasure β ∂expMeasure 1 := by
    have hk : Measurable fun q : ℝ × ℝ => f (q.1, q.1 + q.2) := by fun_prop
    have mk : Measurable fun u => ∫⁻ d, f (u, u + d) ∂expMeasure β := hk.lintegral_prod_right'
    have mk' : Measurable fun u => exponentialPDF 1 u * ∫⁻ d, f (u, u + d) ∂expMeasure β :=
      (pm 1).mul mk
    rw [lintegral_expMeasure 1 mk, ← lintegral_const_mul _ mk']
    refine lintegral_congr fun x => ?_
    have hkx : Measurable fun d : ℝ => f (x, x + d) := by fun_prop
    have mm : Measurable fun d => exponentialPDF β d * f (x, x + d) := (pm β).mul hkx
    rw [← lintegral_add_left_eq_self (fun y => G2 x y) x, lintegral_expMeasure β hkx,
      ← lintegral_const_mul _ mm, ← lintegral_const_mul _ (mm.const_mul (exponentialPDF 1 x))]
    refine lintegral_congr_ae ?_
    filter_upwards [Measure.ae_ne volume (0 : ℝ)] with d hd0
    simp only [hG2, hF]
    rcases lt_or_gt_of_ne hd0 with hd | hd
    · rw [ite_eq_right (by linarith), exponentialPDF_of_neg (r := β) hd]
      simp
    · have e := exponentialPDF_mul_add hβ hα (by linarith) x hd.le
      rw [ite_eq_left (lt_add_of_pos_right x hd), mul_comm (exponentialPDF α x), e]
      ring
  rw [h0, h1, h2, h3]

/-- The cell map: the new horizontal and vertical increments. -/
noncomputable def cellMap (p : ℝ × ℝ) (w : ℝ) : ℝ × ℝ :=
  (w + max (p.1 - p.2) 0, w + max (p.2 - p.1) 0)

theorem measurable_cellMap : Measurable fun q : (ℝ × ℝ) × ℝ => cellMap q.1 q.2 := by
  unfold cellMap
  fun_prop

/-- **Burke's property**. -/
theorem lintegral_burke {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (h : α + β = 1)
    {g : ℝ × ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ w, ∫⁻ p, g (cellMap p w) ∂(expMeasure α).prod (expMeasure β) ∂expMeasure 1
      = ∫⁻ p, g p ∂(expMeasure α).prod (expMeasure β) := by
  have h1 : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have hA : Measurable fun q : ℝ × ℝ => g (q.1 + q.2, q.1) := by fun_prop
  have hB : Measurable fun q : ℝ × ℝ => g (q.1, q.1 + q.2) := by fun_prop
  have key : ∀ w, ∫⁻ p, g (cellMap p w) ∂(expMeasure α).prod (expMeasure β)
      = ENNReal.ofReal β * ∫⁻ d, g (w + d, w) ∂expMeasure α
        + ENNReal.ofReal α * ∫⁻ d, g (w, w + d) ∂expMeasure β := by
    intro w
    have hm : Measurable fun p => g (cellMap p w) :=
      hg.comp (measurable_cellMap.comp (measurable_id.prodMk measurable_const))
    rw [lintegral_expPair hα hβ h hm]
    have e1 : ∀ u, ∫⁻ d, g (cellMap (u + d, u) w) ∂expMeasure α
        = ∫⁻ d, g (w + d, w) ∂expMeasure α := by
      intro u
      refine lintegral_congr_ae ?_
      filter_upwards [ae_nonneg_expMeasure α] with d hd
      have a : u + d - u = d := by ring
      have b : u - (u + d) = -d := by ring
      simp only [cellMap, a, b, max_eq_left hd, max_eq_right (neg_nonpos.2 hd), add_zero]
    have e2 : ∀ u, ∫⁻ d, g (cellMap (u, u + d) w) ∂expMeasure β
        = ∫⁻ d, g (w, w + d) ∂expMeasure β := by
      intro u
      refine lintegral_congr_ae ?_
      filter_upwards [ae_nonneg_expMeasure β] with d hd
      have a : u + d - u = d := by ring
      have b : u - (u + d) = -d := by ring
      simp only [cellMap, a, b, max_eq_left hd, max_eq_right (neg_nonpos.2 hd), add_zero]
    simp only [e1, e2, lintegral_const, measure_univ, mul_one]
  simp only [key]
  have mA : Measurable fun w => ∫⁻ d, g (w + d, w) ∂expMeasure α := hA.lintegral_prod_right'
  have mB : Measurable fun w => ∫⁻ d, g (w, w + d) ∂expMeasure β := hB.lintegral_prod_right'
  have mA' : Measurable fun w => ENNReal.ofReal β * ∫⁻ d, g (w + d, w) ∂expMeasure α :=
    mA.const_mul _
  rw [lintegral_add_left mA', lintegral_const_mul _ mA, lintegral_const_mul _ mB,
    lintegral_expPair hα hβ h hg]

end FiniteRangeExclusion.Tasep
