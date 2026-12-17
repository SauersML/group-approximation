import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Algebra.Order.Interval.Set.Group
import Mathlib.Algebra.Order.ToIntervalMod

/-!
# Monotone steps on the line, and their Riemann sums

A step is a monotone function on `ℝ` that is `0` far to the left and `1` far to the right. Its gap
is the integral of its difference to the indicator of `[0, ∞)`. Shifting a step to the left by `s`
adds `s` to the gap (`Step.gap_shift`), and the gap grows with the step. So the sum over a lattice
of mesh `δ` differs from the integral by at most `δ` (`Step.hasSum`, `Step.gap_floor_le`,
`Step.le_gap_floor`), whatever the step is. No continuity is used.
-/

set_option autoImplicit false

open MeasureTheory Set

namespace GroupApproximation.Growth.Squeeze

/-- A monotone function with values in `[0, 1]`, `0` far to the left and `1` far to the right. -/
structure Step (φ : ℝ → ℝ) : Prop where
  mono : Monotone φ
  ends : ∃ R, 0 ≤ R ∧ (∀ r, R ≤ r → φ r = 1) ∧ ∀ r, r ≤ -R → φ r = 0

/-- The integral of `φ - 1 (r ≥ 0)`. -/
noncomputable def gap (φ : ℝ → ℝ) : ℝ :=
  ∫ r : ℝ, (φ r - (Ici (0 : ℝ)).indicator 1 r)

namespace Step

variable {φ χ : ℝ → ℝ}

theorem integrable (hφ : Step φ) :
    Integrable (fun r : ℝ ↦ φ r - (Ici (0 : ℝ)).indicator 1 r) := by
  obtain ⟨R, hR, h1, h0⟩ := hφ.ends
  have h2 : IntegrableOn (fun r : ℝ ↦ φ r - (Ici (0 : ℝ)).indicator 1 r) (Icc (-R) R) := by
    have h3 : IntegrableOn φ (Icc (-R) R) :=
      (hφ.mono.monotoneOn _).integrableOn_isCompact isCompact_Icc
    have h4 : IntegrableOn (1 : ℝ → ℝ) (Icc (-R) R) :=
      continuous_one.continuousOn.integrableOn_Icc
    exact Integrable.sub h3 (Integrable.indicator h4 measurableSet_Ici)
  refine h2.integrable_of_forall_notMem_eq_zero fun r hr ↦ ?_
  rcases lt_or_ge r (-R) with h | h
  · have h3 : r ∉ Ici (0 : ℝ) := fun h3 ↦ by
      have h4 : (0 : ℝ) ≤ r := h3
      linarith
    rw [h0 r h.le, indicator_of_notMem h3, sub_zero]
  · have h3 : R < r := by
      by_contra h3
      exact hr ⟨h, not_lt.1 h3⟩
    have h4 : r ∈ Ici (0 : ℝ) := mem_Ici.2 (hR.trans h3.le)
    rw [h1 r h3.le, indicator_of_mem h4, Pi.one_apply, sub_self]

theorem gap_le_gap (hφ : Step φ) (hχ : Step χ) (h : ∀ r, φ r ≤ χ r) : gap φ ≤ gap χ :=
  integral_mono hφ.integrable hχ.integrable fun r ↦ sub_le_sub_right (h r) _

theorem shift (hφ : Step φ) (s : ℝ) : Step fun r ↦ φ (r + s) := by
  obtain ⟨R, hR, h1, h0⟩ := hφ.ends
  have h2 := neg_abs_le s
  have h3 := le_abs_self s
  exact ⟨fun r r' h ↦ hφ.mono (by linarith), R + |s|, by positivity,
    fun r hr ↦ h1 _ (by linarith), fun r hr ↦ h0 _ (by linarith)⟩

/-- **Shifting a step to the left by `s` adds `s` to its gap.** -/
theorem gap_shift (hφ : Step φ) {s : ℝ} (hs : 0 ≤ s) :
    gap (fun r ↦ φ (r + s)) = gap φ + s := by
  have h1 := (hφ.shift s).integrable
  have h2 : Integrable (fun r : ℝ ↦ φ (r + s) - (Ici (0 : ℝ)).indicator 1 (r + s)) :=
    hφ.integrable.comp_add_right s
  have h3 : ∫ r : ℝ, (φ (r + s) - (Ici (0 : ℝ)).indicator 1 (r + s)) = gap φ :=
    integral_add_right_eq_self (fun r : ℝ ↦ φ r - (Ici (0 : ℝ)).indicator 1 r) s
  have h4 : (fun r : ℝ ↦ (φ (r + s) - (Ici (0 : ℝ)).indicator 1 r) -
      (φ (r + s) - (Ici (0 : ℝ)).indicator 1 (r + s))) = (Ico (-s) 0).indicator 1 := by
    funext r
    by_cases h5 : 0 ≤ r
    · have h6 : r ∈ Ici (0 : ℝ) := h5
      have h7 : r + s ∈ Ici (0 : ℝ) := add_nonneg h5 hs
      have h8 : r ∉ Ico (-s) 0 := fun h ↦ absurd h.2 (not_lt.2 h5)
      rw [indicator_of_mem h6, indicator_of_mem h7, indicator_of_notMem h8, Pi.one_apply,
        Pi.one_apply, sub_self]
    · have h6 : r ∉ Ici (0 : ℝ) := h5
      by_cases h9 : -s ≤ r
      · have h7 : r + s ∈ Ici (0 : ℝ) := mem_Ici.2 (by linarith)
        have h8 : r ∈ Ico (-s) 0 := ⟨h9, not_le.1 h5⟩
        rw [indicator_of_notMem h6, indicator_of_mem h7, indicator_of_mem h8, Pi.one_apply,
          Pi.one_apply]
        ring
      · have h7 : r + s ∉ Ici (0 : ℝ) := fun h ↦ h9 (by
          have h' : 0 ≤ r + s := h
          linarith)
        have h8 : r ∉ Ico (-s) 0 := fun h ↦ h9 h.1
        rw [indicator_of_notMem h6, indicator_of_notMem h7, indicator_of_notMem h8, sub_self]
  have h5 : ∫ r : ℝ, ((φ (r + s) - (Ici (0 : ℝ)).indicator 1 r) -
      (φ (r + s) - (Ici (0 : ℝ)).indicator 1 (r + s))) = s := by
    rw [h4, integral_indicator_one measurableSet_Ico,
      Real.volume_real_Ico_of_le (by linarith : -s ≤ 0)]
    ring
  rw [integral_sub h1 h2, h3] at h5
  have h6 : gap (fun r ↦ φ (r + s)) - gap φ = s := h5
  linarith

theorem scale (hφ : Step φ) {δ : ℝ} (hδ : 0 < δ) : Step fun r ↦ φ (δ * r) := by
  obtain ⟨R, hR, h1, h0⟩ := hφ.ends
  have h3 : δ * (R / δ) = R := by field_simp
  refine ⟨fun r r' h ↦ hφ.mono (mul_le_mul_of_nonneg_left h hδ.le), R / δ, by positivity,
    fun r hr ↦ h1 _ ?_, fun r hr ↦ h0 _ ?_⟩
  · have h2 := mul_le_mul_of_nonneg_left hr hδ.le
    rwa [h3] at h2
  · have h2 := mul_le_mul_of_nonneg_left hr hδ.le
    rwa [mul_neg, h3] at h2

theorem gap_scale (φ : ℝ → ℝ) {δ : ℝ} (hδ : 0 < δ) :
    δ * gap (fun r ↦ φ (δ * r)) = gap φ := by
  have h1 : (fun r : ℝ ↦ φ (δ * r) - (Ici (0 : ℝ)).indicator 1 r) =
      fun r : ℝ ↦ φ (δ * r) - (Ici (0 : ℝ)).indicator 1 (δ * r) := by
    funext r
    have h2 : (Ici (0 : ℝ)).indicator (1 : ℝ → ℝ) r = (Ici (0 : ℝ)).indicator 1 (δ * r) := by
      by_cases h3 : 0 ≤ r
      · have h4 : r ∈ Ici (0 : ℝ) := h3
        have h5 : δ * r ∈ Ici (0 : ℝ) := mul_nonneg hδ.le h3
        rw [indicator_of_mem h4, indicator_of_mem h5, Pi.one_apply, Pi.one_apply]
      · have h4 : r ∉ Ici (0 : ℝ) := h3
        have h5 : δ * r ∉ Ici (0 : ℝ) := not_le.2 (mul_neg_of_pos_of_neg hδ (not_le.1 h3))
        rw [indicator_of_notMem h4, indicator_of_notMem h5]
    rw [h2]
  have h6 : gap (fun r ↦ φ (δ * r)) = |δ⁻¹| • gap φ :=
    (congrArg (fun f : ℝ → ℝ ↦ ∫ r : ℝ, f r) h1).trans
      (Measure.integral_comp_mul_left (fun t : ℝ ↦ φ t - (Ici (0 : ℝ)).indicator 1 t) δ)
  rw [h6, smul_eq_mul, abs_of_pos (inv_pos.2 hδ), ← mul_assoc, mul_inv_cancel₀ hδ.ne', one_mul]

theorem floor (hφ : Step φ) : Step fun r ↦ φ (⌊r⌋ : ℝ) := by
  obtain ⟨R, hR, h1, h0⟩ := hφ.ends
  refine ⟨fun r r' h ↦ hφ.mono (Int.cast_le.2 (Int.floor_le_floor h)), R + 1, by positivity,
    fun r hr ↦ h1 _ ?_, fun r hr ↦ h0 _ ?_⟩
  · have := Int.sub_one_lt_floor r
    linarith
  · have := Int.floor_le r
    linarith

/-- The gap of the step that is constant between integers is a sum. -/
theorem hasSum (hφ : Step φ) :
    HasSum (fun u : ℤ ↦ φ u - if 0 ≤ u then 1 else 0) (gap fun r ↦ φ (⌊r⌋ : ℝ)) := by
  have h1 := hasSum_integral_iUnion (μ := volume)
    (f := fun r : ℝ ↦ φ (⌊r⌋ : ℝ) - (Ici (0 : ℝ)).indicator 1 r)
    (s := fun n : ℤ ↦ Ico (n : ℝ) (n + 1)) (fun _ ↦ measurableSet_Ico)
    (pairwise_disjoint_Ico_intCast ℝ) hφ.floor.integrable.integrableOn
  rw [iUnion_Ico_intCast, setIntegral_univ] at h1
  have h2 : (fun u : ℤ ↦ φ u - if 0 ≤ u then 1 else 0) = fun u : ℤ ↦
      ∫ r in Ico (u : ℝ) (u + 1), (φ (⌊r⌋ : ℝ) - (Ici (0 : ℝ)).indicator 1 r) := by
    funext u
    have h3 : EqOn (fun r : ℝ ↦ φ (⌊r⌋ : ℝ) - (Ici (0 : ℝ)).indicator 1 r)
        (fun _ ↦ φ u - if 0 ≤ u then 1 else 0) (Ico (u : ℝ) (u + 1)) := by
      intro r hr
      have h4 : ⌊r⌋ = u := Int.floor_eq_iff.2 hr
      change φ (⌊r⌋ : ℝ) - (Ici (0 : ℝ)).indicator 1 r = φ u - if 0 ≤ u then 1 else 0
      rw [h4]
      by_cases h5 : 0 ≤ u
      · have h6 : r ∈ Ici (0 : ℝ) := mem_Ici.2 ((Int.cast_nonneg.2 h5).trans hr.1)
        rw [indicator_of_mem h6, if_pos h5, Pi.one_apply]
      · have h6 : r ∉ Ici (0 : ℝ) := fun h ↦ h5 (by
          rw [← h4]
          exact Int.floor_nonneg.2 h)
        rw [indicator_of_notMem h6, if_neg h5]
    have h7 : ∫ r in Ico (u : ℝ) (u + 1), (φ (⌊r⌋ : ℝ) - (Ici (0 : ℝ)).indicator 1 r) =
        ∫ _ in Ico (u : ℝ) (u + 1), (φ u - if 0 ≤ u then 1 else 0) :=
      setIntegral_congr_fun measurableSet_Ico h3
    rw [h7, setIntegral_const, Real.volume_real_Ico_of_le (by linarith), add_sub_cancel_left,
      one_smul]
  rw [h2]
  exact h1

theorem gap_floor_le (hφ : Step φ) : gap (fun r ↦ φ (⌊r⌋ : ℝ)) ≤ gap φ :=
  hφ.floor.gap_le_gap hφ fun r ↦ hφ.mono (Int.floor_le r)

theorem le_gap_floor (hφ : Step φ) : gap φ ≤ gap (fun r ↦ φ (⌊r⌋ : ℝ)) + 1 := by
  rw [← hφ.floor.gap_shift zero_le_one]
  refine hφ.gap_le_gap (hφ.floor.shift 1) fun r ↦ hφ.mono ?_
  rw [Int.floor_add_one, Int.cast_add, Int.cast_one]
  exact (Int.lt_floor_add_one r).le

end Step

end GroupApproximation.Growth.Squeeze
