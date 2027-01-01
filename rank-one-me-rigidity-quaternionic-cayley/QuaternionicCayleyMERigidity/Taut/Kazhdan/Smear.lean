/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import QuaternionicCayleyMERigidity.Taut.Kazhdan.Flow
public import QuaternionicCayleyMERigidity.Taut.Kazhdan.Unitary
public import Mathlib.Analysis.Calculus.Deriv.Shift
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.ParametricIntegral

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# Averages over test functions of the first column

For the group `Sp(n,1)` and a test function `φ` of the first column, `smear v φ` is the average of
the vector `v` over `φ`. Along the one-parameter group of a boost its derivative is
`smear v (der X φ)` (`hasDerivAt_smear`). Since the representation is isometric, the operators
`der X` are skew for the inner products of these vectors (`smear_skew_unit`).
-/

@[expose] public section

open MeasureTheory Topology
open scoped Quaternion ContDiff Matrix

noncomputable section

namespace QuaternionicCayleyMERigidity.Lib.Taut.Kazhdan

/-! ### Test functions of the first column -/

section Smear

variable {n : ℕ}

/-- A test function of the first column, as a function on the group. -/
def fn (φ : Test n) (g : hypGroup ℍ[ℝ] n) : ℝ := φ.1 (col g)

theorem continuous_fn (φ : Test n) : Continuous (fn φ) :=
  (Test.contDiff φ).continuous.comp continuous_col

theorem hasCompactSupport_fn (φ : Test n) : HasCompactSupport (fn φ) := by
  obtain ⟨R, hR⟩ := (mem_test.1 φ.2).2
  refine HasCompactSupport.intro (isCompact_setOf_norm_entry_le R) fun g hg => hR _ ?_
  have hg' : ¬‖g.1.1 0 0‖ ≤ R := hg
  exact not_le.1 hg'

variable [MeasurableSpace (hypGroup ℍ[ℝ] n)] [BorelSpace (hypGroup ℍ[ℝ] n)]
  (μ : Measure (hypGroup ℍ[ℝ] n)) [μ.IsHaarMeasure]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {ρ : hypGroup ℍ[ℝ] n →* (H ≃ₗᵢ[ℝ] H)} (hρ : ∀ v, Continuous fun g => ρ g v)

/-- The average of a vector over a test function of the first column. -/
def smear (v : H) : Test n →ₗ[ℝ] H where
  toFun φ := avg μ ρ (fn φ) v
  map_add' φ ψ := by
    rw [avg, avg, avg, ← integral_add
      (integrable_avg hρ (continuous_fn φ) (hasCompactSupport_fn φ) v)
      (integrable_avg hρ (continuous_fn ψ) (hasCompactSupport_fn ψ) v)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
    change (φ.1 (col g) + ψ.1 (col g)) • ρ g v = _
    rw [add_smul]
    rfl
  map_smul' a φ := by
    rw [avg, avg, RingHom.id_apply, ← integral_smul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
    change (a * φ.1 (col g)) • ρ g v = _
    rw [mul_smul]
    rfl

theorem smear_apply (v : H) (φ : Test n) : smear μ hρ v φ = avg μ ρ (fn φ) v := rfl

/-- The derivative of an average along a one-parameter group of boosts. -/
theorem hasDerivAt_smear {u : V ℍ[ℝ] n} (hu : ‖u‖ = 1) (v : H) (φ : Test n) :
    HasDerivAt (fun t => ρ (rot u hu t) (smear μ hρ v φ)) (smear μ hρ v (der (mvV u) φ)) 0 := by
  have h1 : (fun t => ρ (rot u hu t) (smear μ hρ v φ)) =
      fun t => ∫ g, φ.1 (flow u (-t) (col g)) • ρ g v ∂μ := funext fun t => by
    rw [smear_apply, map_avg, ← rot_neg]
    refine integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
    change φ.1 (col (rot u hu (-t) * g)) • ρ g v = _
    rw [col_rot_mul]
  have hψ := continuous_fn (der (mvV u) φ)
  obtain ⟨M, hM⟩ := (hasCompactSupport_fn (der (mvV u) φ)).exists_bound_of_continuous hψ
  obtain ⟨R, hR⟩ := (mem_test.1 (der (mvV u) φ).2).2
  let K : Set (hypGroup ℍ[ℝ] n) := {g | ‖g.1.1 0 0‖ ≤ 2 * Real.cosh 1 * R}
  have hK : IsCompact K := isCompact_setOf_norm_entry_le _
  have hsm : ∀ (ψ : Test n) (t : ℝ), Continuous fun g => ψ.1 (flow u (-t) (col g)) • ρ g v :=
    fun ψ t => ((Test.contDiff ψ).continuous.comp
      ((continuous_flow u (-t)).comp continuous_col)).smul (hρ v)
  have h0 : ∀ ψ : Test n, (fun g => ψ.1 (flow u (-0) (col g)) • ρ g v) =
      fun g => fn ψ g • ρ g v := fun ψ => funext fun g => by
    rw [neg_zero, flow_zero]
    rfl
  have h7 : Integrable (fun g => φ.1 (flow u (-0) (col g)) • ρ g v) μ := by
    rw [h0 φ]
    exact integrable_avg hρ (continuous_fn φ) (hasCompactSupport_fn φ) v
  have h8 : ∀ g, ∀ t ∈ Metric.ball (0 : ℝ) 1,
      ‖(der (mvV u) φ).1 (flow u (-t) (col g)) • ρ g v‖ ≤
        K.indicator (fun _ => M * ‖v‖) g := fun g t ht => by
    have ht' : |t| ≤ 1 := by
      rw [mem_ball_zero_iff, Real.norm_eq_abs] at ht
      exact ht.le
    rw [← col_rot_mul hu, norm_smul, LinearIsometryEquiv.norm_map]
    by_cases hg : g ∈ K
    · rw [Set.indicator_of_mem hg]
      exact mul_le_mul_of_nonneg_right (hM _) (norm_nonneg v)
    · have h4 := norm_col_le_of_rot hu ht' g
      have h5 : ¬‖col g 0‖ ≤ 2 * Real.cosh 1 * R := hg
      have h6 : 0 < 2 * Real.cosh 1 := by linarith [Real.cosh_pos 1]
      have h9 := hR _ (lt_of_mul_lt_mul_left ((not_le.1 h5).trans_le h4) h6.le)
      refine le_of_eq ?_
      rw [Set.indicator_of_notMem hg, h9, norm_zero, zero_mul]
  have h2 := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (x₀ := (0 : ℝ))
    (F := fun t g => φ.1 (flow u (-t) (col g)) • ρ g v)
    (F' := fun t g => (der (mvV u) φ).1 (flow u (-t) (col g)) • ρ g v)
    (s := Metric.ball 0 1) (bound := K.indicator fun _ => M * ‖v‖)
    (Metric.ball_mem_nhds _ one_pos)
    (Filter.Eventually.of_forall fun t => (hsm φ t).aestronglyMeasurable)
    h7 (hsm _ 0).aestronglyMeasurable (Filter.Eventually.of_forall h8)
    ((integrable_indicator_iff hK.measurableSet).2
      (integrableOn_const hK.measure_lt_top.ne))
    (Filter.Eventually.of_forall fun g t _ => (hasDerivAt_flow_neg hu φ (col g) t).smul_const _)
  have h3 : HasDerivAt (fun t => ∫ g, φ.1 (flow u (-t) (col g)) • ρ g v ∂μ)
      (∫ g, (der (mvV u) φ).1 (flow u (-0) (col g)) • ρ g v ∂μ) 0 := h2.2
  rw [h0 (der (mvV u) φ)] at h3
  rw [h1]
  exact h3

/-- The derivatives are skew for the inner products of averages. -/
theorem smear_skew_unit {u : V ℍ[ℝ] n} (hu : ‖u‖ = 1) (v w : H) (φ ψ : Test n) :
    inner ℝ (smear μ hρ v (der (mvV u) φ)) (smear μ hρ w ψ) =
      -inner ℝ (smear μ hρ v φ) (smear μ hρ w (der (mvV u) ψ)) := by
  have h1 := (hasDerivAt_smear μ hρ hu v φ).inner ℝ (hasDerivAt_smear μ hρ hu w ψ)
  simp only [LinearIsometryEquiv.inner_map_map, rot_zero, map_one, LinearIsometryEquiv.coe_one,
    id_eq] at h1
  have h2 := h1.unique (hasDerivAt_const (0 : ℝ) _)
  linarith

/-- The integral of a derivative is 0. -/
theorem integral_fn_der {u : V ℍ[ℝ] n} (hu : ‖u‖ = 1) (φ : Test n) :
    ∫ g, fn (der (mvV u) φ) g ∂μ = 0 := by
  have hone : ∀ v : ℝ, Continuous fun g => (1 : hypGroup ℍ[ℝ] n →* (ℝ ≃ₗᵢ[ℝ] ℝ)) g v := fun v => by
    simp only [MonoidHom.one_apply, LinearIsometryEquiv.coe_one, id_eq]
    exact continuous_const
  have h1 : HasDerivAt (fun _ : ℝ => smear μ hone 1 φ) (smear μ hone 1 (der (mvV u) φ)) 0 :=
    hasDerivAt_smear μ hone hu 1 φ
  have h2 := h1.unique (hasDerivAt_const (0 : ℝ) _)
  rw [smear_apply, avg] at h2
  simpa using h2

/-- A vector whose derivative along a boost is 0 is fixed by the boost. -/
theorem rot_smear {u : V ℍ[ℝ] n} (hu : ‖u‖ = 1) (v : H) (φ : Test n)
    (h : smear μ hρ v (der (mvV u) φ) = 0) (t : ℝ) :
    ρ (rot u hu t) (smear μ hρ v φ) = smear μ hρ v φ := by
  have h1 : ∀ s : ℝ, HasDerivAt (fun r => ρ (rot u hu r) (smear μ hρ v φ)) 0 s := fun s => by
    have h2 := hasDerivAt_smear μ hρ hu v φ
    rw [h] at h2
    have h3 : HasDerivAt (fun r => ρ (rot u hu r) (smear μ hρ v φ)) 0 (s - s) := by
      rwa [sub_self]
    have h4 := (h3.comp_sub_const s s)
    have h5 := HasFDerivAt.comp_hasDerivAt
      (f := fun r => ρ (rot u hu (r - s)) (smear μ hρ v φ)) s
      ((ρ (rot u hu s)).toContinuousLinearEquiv : H →L[ℝ] H).hasFDerivAt h4
    rw [map_zero] at h5
    refine h5.congr_of_eventuallyEq (Filter.Eventually.of_forall fun r => ?_)
    change ρ (rot u hu r) (smear μ hρ v φ) =
      (ρ (rot u hu s) * ρ (rot u hu (r - s))) (smear μ hρ v φ)
    rw [← map_mul, ← rot_add, add_sub_cancel]
  have h6 := is_const_of_deriv_eq_zero (fun s => (h1 s).differentiableAt)
    (fun s => (h1 s).deriv) t 0
  simp only [rot_zero, map_one] at h6
  exact h6

end Smear

end QuaternionicCayleyMERigidity.Lib.Taut.Kazhdan
