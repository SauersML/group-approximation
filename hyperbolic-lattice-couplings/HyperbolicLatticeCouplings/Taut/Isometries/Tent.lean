/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Map
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# A constant for the function `max 0 (1 - |z|)`

Let `scale r` be the measure `|t| ^ (-1 - r) dt` on the line, and let `tent z = max 0 (1 - |z|)`.
For `0 < r < q` the number

  `tentConst r q = ∫ ∫ |tent (z + t) - tent z| ^ q dz |t| ^ (-1 - r) dt`

is finite and not 0 (`tentConst_ne_top`, `tentConst_ne_zero`). With `t * s` in the place of `t` the
integral is `|s| ^ r` times this number (`lintegral_tent_mul`). In this way a power `r` is written
as an average of powers `q` of bounded functions. This is lemma 4.2 of A. Marrakchi and
M. de la Salle, *Isometric actions on `L ^ p`-spaces: dependence on the value of `p`*
(arXiv:2001.02490), for one function on the line.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace HyperbolicLatticeCouplings.Lib.Taut.Isometries

/-! ### The tent -/

/-- The function `max 0 (1 - |z|)`. -/
noncomputable def tent (z : ℝ) : ℝ := max 0 (1 - |z|)

theorem continuous_tent : Continuous tent :=
  continuous_const.max (continuous_const.sub continuous_abs)

theorem tent_nonneg (z : ℝ) : 0 ≤ tent z := le_max_left _ _

theorem tent_le_one (z : ℝ) : tent z ≤ 1 :=
  max_le zero_le_one (sub_le_self 1 (abs_nonneg z))

theorem tent_eq_zero {z : ℝ} (h : 1 ≤ |z|) : tent z = 0 := max_eq_left (sub_nonpos.2 h)

theorem abs_tent_sub_le (a b : ℝ) : |tent a - tent b| ≤ |a - b| := by
  have h := abs_max_sub_max_le_max 0 (1 - |a|) 0 (1 - |b|)
  have h1 : max |(0 : ℝ) - 0| |1 - |a| - (1 - |b|)| = |(|b| - |a|)| := by
    rw [sub_self (0 : ℝ), abs_zero, sub_sub_sub_cancel_left]
    exact max_eq_right (abs_nonneg (|b| - |a|))
  have h2 : |(|b| - |a|)| ≤ |a - b| := by
    rw [abs_sub_comm a b]
    exact abs_abs_sub_abs_le b a
  rw [tent, tent]
  exact (h.trans_eq h1).trans h2

theorem tent_pos {z : ℝ} (h : |z| < 1) : 0 < tent z := by
  rw [tent]
  exact lt_max_of_lt_right (sub_pos.2 h)

/-- The tent has different values at a place in the middle and at one far to the right of it. -/
theorem tent_sub_ne_zero {t z : ℝ} (ht : 2 < t) (hz : z ∈ Ioo (0 : ℝ) (1 / 2)) :
    tent (z + t) - tent z ≠ 0 := by
  have h1 : 0 < z := hz.1
  have h2 : z < 1 / 2 := hz.2
  have h3 : 1 ≤ z + t := by linarith
  have h4 : |z| < 1 := by
    rw [abs_of_pos h1]
    linarith
  rw [tent_eq_zero (h3.trans (le_abs_self _)), zero_sub]
  exact neg_ne_zero.2 (tent_pos h4).ne'

theorem abs_tent_sub_le_min (t z : ℝ) : |tent (z + t) - tent z| ≤ min 1 |t| := by
  refine le_min ?_ ?_
  · have h1 := tent_nonneg (z + t)
    have h2 := tent_le_one (z + t)
    have h3 := tent_nonneg z
    have h4 := tent_le_one z
    exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩
  · have h := abs_tent_sub_le (z + t) z
    rwa [add_sub_cancel_left] at h

theorem enorm_rpow {q : ℝ} (hq : 0 ≤ q) (s : ℝ) : ‖s‖ₑ ^ q = ENNReal.ofReal (|s| ^ q) := by
  rw [Real.enorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg s) hq]

/-- The integral over all places `z`. -/
noncomputable def hinge (q t : ℝ) : ℝ≥0∞ := ∫⁻ z, ‖tent (z + t) - tent z‖ₑ ^ q

theorem measurable_tent_sub (q : ℝ) :
    Measurable fun p : ℝ × ℝ => ‖tent (p.2 + p.1) - tent p.2‖ₑ ^ q :=
  ((continuous_tent.comp (continuous_snd.add continuous_fst)).sub
    (continuous_tent.comp continuous_snd)).measurable.enorm.pow_const q

theorem measurable_tent_sub_left (q t : ℝ) :
    Measurable fun z : ℝ => ‖tent (z + t) - tent z‖ₑ ^ q := by
  have h1 : Continuous fun z : ℝ => z + t := continuous_id.add continuous_const
  have h2 : Continuous fun z : ℝ => tent (z + t) - tent z :=
    (continuous_tent.comp h1).sub continuous_tent
  exact h2.measurable.enorm.pow_const q

theorem measurable_hinge (q : ℝ) : Measurable (hinge q) :=
  (measurable_tent_sub q).lintegral_prod_right'

theorem hinge_zero {q : ℝ} (hq : 0 < q) : hinge q 0 = 0 := by
  rw [hinge]
  simp only [add_zero, sub_self, enorm_zero, ENNReal.zero_rpow_of_pos hq, lintegral_zero]

theorem hinge_le {q : ℝ} (hq : 0 < q) (t : ℝ) :
    hinge q t ≤ (ENNReal.ofReal 2 + ENNReal.ofReal 2) * ENNReal.ofReal (min 1 |t| ^ q) := by
  have hm : MeasurableSet (Icc (-1 : ℝ) 1 ∪ Icc (-1 - t) (1 - t)) :=
    measurableSet_Icc.union measurableSet_Icc
  have h1 : ∀ z, ‖tent (z + t) - tent z‖ₑ ^ q ≤
      (Icc (-1 : ℝ) 1 ∪ Icc (-1 - t) (1 - t)).indicator
        (fun _ => ENNReal.ofReal (min 1 |t| ^ q)) z := fun z => by
    by_cases hz : z ∈ Icc (-1 : ℝ) 1 ∪ Icc (-1 - t) (1 - t)
    · rw [indicator_of_mem hz, enorm_rpow hq.le]
      exact ENNReal.ofReal_le_ofReal
        (Real.rpow_le_rpow (abs_nonneg _) (abs_tent_sub_le_min t z) hq.le)
    · have h2 : tent z = 0 := tent_eq_zero (by
        by_contra h
        have h3 := abs_lt.1 (not_le.1 h)
        exact hz (Or.inl ⟨h3.1.le, h3.2.le⟩))
      have h4 : tent (z + t) = 0 := tent_eq_zero (by
        by_contra h
        have h3 := abs_lt.1 (not_le.1 h)
        exact hz (Or.inr ⟨by linarith [h3.1], by linarith [h3.2]⟩))
      rw [indicator_of_notMem hz, h2, h4, sub_self, enorm_zero, ENNReal.zero_rpow_of_pos hq]
  have h5 : volume (Icc (-1 : ℝ) 1 ∪ Icc (-1 - t) (1 - t)) ≤
      ENNReal.ofReal 2 + ENNReal.ofReal 2 := by
    refine (measure_union_le _ _).trans (le_of_eq ?_)
    have e1 : (1 : ℝ) - -1 = 2 := by norm_num
    have e2 : 1 - t - (-1 - t) = 2 := by ring
    rw [Real.volume_Icc, Real.volume_Icc, e1, e2]
  calc hinge q t ≤ ∫⁻ z, (Icc (-1 : ℝ) 1 ∪ Icc (-1 - t) (1 - t)).indicator
        (fun _ => ENNReal.ofReal (min 1 |t| ^ q)) z := lintegral_mono h1
    _ = ENNReal.ofReal (min 1 |t| ^ q) * volume (Icc (-1 : ℝ) 1 ∪ Icc (-1 - t) (1 - t)) :=
        lintegral_indicator_const hm _
    _ ≤ (ENNReal.ofReal 2 + ENNReal.ofReal 2) * ENNReal.ofReal (min 1 |t| ^ q) := by
        rw [mul_comm]
        exact mul_le_mul_left h5 _

/-! ### The measure `|t| ^ (-1 - r) dt` -/

/-- The density `|t| ^ (-1 - r)`. -/
noncomputable def weight (r t : ℝ) : ℝ≥0∞ := ENNReal.ofReal (|t| ^ (-1 - r))

theorem measurable_weight (r : ℝ) : Measurable (weight r) :=
  (continuous_abs.measurable.pow_const _).ennreal_ofReal

/-- The measure with the density `|t| ^ (-1 - r)`. -/
noncomputable def scale (r : ℝ) : Measure ℝ := volume.withDensity (weight r)

instance (r : ℝ) : SFinite (scale r) := Measure.withDensity.instSFinite

theorem lintegral_scale (r : ℝ) {G : ℝ → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ t, G t ∂scale r = ∫⁻ t, weight r t * G t :=
  lintegral_withDensity_eq_lintegral_mul volume (measurable_weight r) hG

theorem weight_eq {r s : ℝ} (hs : s ≠ 0) (t : ℝ) :
    weight r t = ENNReal.ofReal (|s| ^ (1 + r)) * weight r (s * t) := by
  have e : 1 + r + (-1 - r) = 0 := by ring
  rw [weight, weight, ← ENNReal.ofReal_mul (Real.rpow_nonneg (abs_nonneg s) _), abs_mul,
    Real.mul_rpow (abs_nonneg s) (abs_nonneg t), ← mul_assoc, ← Real.rpow_add (abs_pos.2 hs), e,
    Real.rpow_zero, one_mul]

theorem lintegral_mul_left' {s : ℝ} (hs : s ≠ 0) {G : ℝ → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ t, G (s * t) = ENNReal.ofReal |s⁻¹| * ∫⁻ t, G t := by
  have h := lintegral_map (μ := volume) hG (measurable_const_mul s)
  rw [Real.map_volume_mul_left hs, lintegral_smul_measure, smul_eq_mul] at h
  exact h.symm

/-- The measure is multiplied by `|s| ^ r` if the line is stretched by `1 / s`. -/
theorem lintegral_scale_mul {r s : ℝ} (hr : 0 < r) (hs : s ≠ 0) {G : ℝ → ℝ≥0∞}
    (hG : Measurable G) : ∫⁻ t, G (s * t) ∂scale r = ‖s‖ₑ ^ r * ∫⁻ t, G t ∂scale r := by
  have hs' : 0 < |s| := abs_pos.2 hs
  have h1 : ∀ t, weight r t * G (s * t) =
      ENNReal.ofReal (|s| ^ (1 + r)) * (weight r (s * t) * G (s * t)) := fun t => by
    rw [← mul_assoc, ← weight_eq hs]
  have hm : Measurable fun t => weight r t * G t := (measurable_weight r).mul hG
  have hm' : Measurable fun t => weight r (s * t) * G (s * t) :=
    hm.comp (measurable_const_mul s)
  have h2 : ∫⁻ t, weight r (s * t) * G (s * t) = ENNReal.ofReal |s⁻¹| * ∫⁻ t, weight r t * G t :=
    lintegral_mul_left' hs hm
  have h3 : |s| ^ (1 + r) * |s⁻¹| = |s| ^ r := by
    rw [abs_inv, Real.rpow_add hs', Real.rpow_one, mul_comm |s|, mul_assoc,
      mul_inv_cancel₀ hs'.ne', mul_one]
  have h4 : ∫⁻ t, G (s * t) ∂scale r = ∫⁻ t, weight r t * G (s * t) :=
    lintegral_scale r (hG.comp (measurable_const_mul s))
  rw [h4, lintegral_scale r hG, lintegral_congr h1,
    lintegral_const_mul _ hm', h2, ← mul_assoc,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg hs'.le _), h3, enorm_rpow hr.le]

/-! ### The constant -/

/-- The integral of `|tent (z + t) - tent z| ^ q` over all places and all scales. -/
noncomputable def tentConst (r q : ℝ) : ℝ≥0∞ := ∫⁻ t, hinge q t ∂scale r

theorem lintegral_tent_mul {r q : ℝ} (hr : 0 < r) (hq : 0 < q) (s : ℝ) :
    ∫⁻ t, hinge q (t * s) ∂scale r = ‖s‖ₑ ^ r * tentConst r q := by
  by_cases hs : s = 0
  · simp only [hs, mul_zero, hinge_zero hq, lintegral_zero, enorm_zero,
      ENNReal.zero_rpow_of_pos hr, zero_mul]
  · simp only [mul_comm _ s]
    exact lintegral_scale_mul hr hs (measurable_hinge q)

theorem lintegral_ofReal_lt_top {f : ℝ → ℝ} {S : Set ℝ} (h : IntegrableOn f S) :
    ∫⁻ t in S, ENNReal.ofReal (f t) < ∞ := by
  refine (lintegral_mono fun t => ?_).trans_lt (hasFiniteIntegral_iff_enorm.1 h.2)
  rw [Real.enorm_eq_ofReal_abs]
  exact ENNReal.ofReal_le_ofReal (le_abs_self _)

/-- A bound for the integrand on the right half of the line. -/
noncomputable def cap (r q t : ℝ) : ℝ≥0∞ :=
  (Ioc (0 : ℝ) 1).indicator (fun u => ENNReal.ofReal (u ^ (q - 1 - r))) t +
    (Ioi (1 : ℝ)).indicator (fun u => ENNReal.ofReal (u ^ (-1 - r))) t

theorem measurable_piece (S : Set ℝ) (hS : MeasurableSet S) (c : ℝ) :
    Measurable (S.indicator fun u : ℝ => ENNReal.ofReal (u ^ c)) :=
  (measurable_id.pow_const c).ennreal_ofReal.indicator hS

theorem measurable_cap (r q : ℝ) : Measurable (cap r q) :=
  (measurable_piece _ measurableSet_Ioc _).add (measurable_piece _ measurableSet_Ioi _)

theorem lintegral_cap_lt_top {r q : ℝ} (hr : 0 < r) (hq : r < q) : ∫⁻ t, cap r q t < ∞ := by
  have h1 : IntegrableOn (fun u : ℝ => u ^ (q - 1 - r)) (Ioc 0 1) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1
      (intervalIntegral.intervalIntegrable_rpow' (by linarith))
  have h2 : IntegrableOn (fun u : ℝ => u ^ (-1 - r)) (Ioi 1) :=
    integrableOn_Ioi_rpow_of_lt (by linarith) one_pos
  have h3 : ∫⁻ t, cap r q t =
      (∫⁻ t, (Ioc (0 : ℝ) 1).indicator (fun u => ENNReal.ofReal (u ^ (q - 1 - r))) t) +
        ∫⁻ t, (Ioi (1 : ℝ)).indicator (fun u => ENNReal.ofReal (u ^ (-1 - r))) t :=
    lintegral_add_left (measurable_piece (Ioc (0 : ℝ) 1) measurableSet_Ioc (q - 1 - r))
      ((Ioi (1 : ℝ)).indicator fun u => ENNReal.ofReal (u ^ (-1 - r)))
  rw [h3, lintegral_indicator measurableSet_Ioc, lintegral_indicator measurableSet_Ioi]
  exact ENNReal.add_lt_top.2 ⟨lintegral_ofReal_lt_top h1, lintegral_ofReal_lt_top h2⟩

theorem weight_mul_le_cap {r q t : ℝ} (ht : 0 < t) :
    weight r t * ENNReal.ofReal (min 1 |t| ^ q) ≤ cap r q t := by
  rw [weight, abs_of_pos ht, ← ENNReal.ofReal_mul (Real.rpow_nonneg ht.le _), cap]
  by_cases h : t ≤ 1
  · have e : -1 - r + q = q - 1 - r := by ring
    rw [min_eq_right h, ← Real.rpow_add ht, e, indicator_of_mem (mem_Ioc.2 ⟨ht, h⟩)]
    exact le_self_add
  · rw [min_eq_left (not_le.1 h).le, Real.one_rpow, mul_one,
      indicator_of_mem (mem_Ioi.2 (not_le.1 h))]
    exact le_add_self

theorem weight_neg (r t : ℝ) : weight r (-t) = weight r t := by rw [weight, weight, abs_neg]

theorem tentConst_ne_top {r q : ℝ} (hr : 0 < r) (hq : r < q) : tentConst r q ≠ ∞ := by
  have hq0 : 0 < q := hr.trans hq
  obtain ⟨W, hW⟩ : ∃ W, W = ENNReal.ofReal 2 + ENNReal.ofReal 2 := ⟨_, rfl⟩
  have hWt : W ≠ ∞ := by
    rw [hW]
    exact ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top⟩
  have h1 : ∀ t, weight r t * hinge q t ≤ W * (cap r q t + cap r q (-t)) := fun t => by
    have h2 : weight r t * hinge q t ≤ W * (weight r t * ENNReal.ofReal (min 1 |t| ^ q)) := by
      rw [mul_left_comm, hW]
      exact mul_le_mul_right (hinge_le hq0 t) _
    rcases lt_trichotomy t 0 with ht | ht | ht
    · have h3 := weight_mul_le_cap (r := r) (q := q) (neg_pos.2 ht)
      rw [weight_neg, abs_neg] at h3
      exact h2.trans (mul_le_mul_right (h3.trans le_add_self) W)
    · rw [ht, hinge_zero hq0, mul_zero]
      exact bot_le
    · exact h2.trans (mul_le_mul_right ((weight_mul_le_cap ht).trans le_self_add) W)
  have h4 : ∫⁻ t, cap r q (-t) = ∫⁻ t, cap r q t :=
    (Measure.measurePreserving_neg volume).lintegral_comp (measurable_cap r q)
  have hm := measurable_cap r q
  have hm' : Measurable fun t => cap r q t + cap r q (-t) := hm.add (hm.comp measurable_neg)
  have h5 := lintegral_cap_lt_top hr hq
  rw [tentConst, lintegral_scale r (measurable_hinge q)]
  refine ((lintegral_mono h1).trans_lt ?_).ne
  rw [lintegral_const_mul W hm', lintegral_add_left hm fun t => cap r q (-t), h4]
  exact ENNReal.mul_lt_top hWt.lt_top (ENNReal.add_lt_top.2 ⟨h5, h5⟩)

/-- What holds almost everywhere holds somewhere in each interval. -/
theorem exists_mem_Ioo {p : ℝ → Prop} (h : ∀ᵐ t, p t) {a b : ℝ} (hab : a < b) :
    ∃ t ∈ Ioo a b, p t := by
  by_contra hn
  have h1 : Ioo a b ⊆ {t | ¬ p t} := fun t ht hp => hn ⟨t, ht, hp⟩
  have h2 := measure_mono_null h1 (ae_iff.1 h)
  rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at h2
  linarith

theorem ae_eq_zero_of_lintegral {f : ℝ → ℝ≥0∞} (hf : Measurable f) (h : ∫⁻ t, f t = 0) :
    ∀ᵐ t, f t = 0 := (lintegral_eq_zero_iff hf).1 h

theorem weight_ne_zero (r : ℝ) {t : ℝ} (ht : 0 < t) : weight r t ≠ 0 := by
  rw [weight, abs_of_pos ht]
  exact (ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos ht _)).ne'

theorem hinge_ne_zero (q : ℝ) {t : ℝ} (ht : 2 < t) : hinge q t ≠ 0 := by
  intro h
  rw [hinge] at h
  obtain ⟨z, hz, h1⟩ := exists_mem_Ioo (ae_eq_zero_of_lintegral (measurable_tent_sub_left q t) h)
    (by norm_num : (0 : ℝ) < 1 / 2)
  exact (ENNReal.rpow_pos (enorm_pos.2 (tent_sub_ne_zero ht hz)) enorm_ne_top).ne' h1

theorem tentConst_ne_zero (r q : ℝ) : tentConst r q ≠ 0 := by
  intro h
  rw [tentConst, lintegral_scale r (measurable_hinge q)] at h
  have hm : Measurable fun t => weight r t * hinge q t :=
    (measurable_weight r).mul (measurable_hinge q)
  obtain ⟨t, ht, h1⟩ := exists_mem_Ioo (ae_eq_zero_of_lintegral hm h)
    (by norm_num : (2 : ℝ) < 3)
  have h2 : 2 < t := ht.1
  exact (ENNReal.mul_pos (weight_ne_zero r (two_pos.trans h2)) (hinge_ne_zero q h2)).ne' h1

end HyperbolicLatticeCouplings.Lib.Taut.Isometries
