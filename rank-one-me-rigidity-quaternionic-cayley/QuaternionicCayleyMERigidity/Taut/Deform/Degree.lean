/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import QuaternionicCayleyMERigidity.Taut.Deform.Statement
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Topology.Connected.TotallyDisconnected
public import Mathlib.Topology.Instances.Int

/-!
# An integer does not change under a deformation

The degree of a continuous family of maps is constant if the Jacobians have one integrable
bound, and this gives that the degree of the way back is not zero. If both degrees are not zero
and no Jacobian is larger than one, then both volumes are equal and the Jacobians are `±1` almost
everywhere.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory

namespace QuaternionicCayleyMERigidity.Lib.Taut.Deform

/-- Integrals that depend continuously on `t` and are integer multiples of `c ≠ 0` are constant. -/
theorem integer_family_const {X : Type*} [MeasurableSpace X] (μ : Measure X) (J : ℝ → X → ℝ)
    (g : X → ℝ) (hg : Integrable g μ) (hJm : ∀ t, AEStronglyMeasurable (J t) μ)
    (hJc : ∀ᵐ x ∂μ, Continuous fun t => J t x) (hJb : ∀ t, ∀ᵐ x ∂μ, |J t x| ≤ g x)
    (c : ℝ) (hc : c ≠ 0) (d : ℝ → ℤ) (hd : ∀ t, ∫ x, J t x ∂μ = d t * c) (s t : ℝ) :
    d s = d t := by
  have h1 : Continuous fun t => ∫ x, J t x ∂μ :=
    continuous_of_dominated hJm hJb hg hJc
  have h2 : Continuous fun t => ((d t : ℤ) : ℝ) := by
    have h3 : (fun t => ((d t : ℤ) : ℝ)) = fun t => (∫ x, J t x ∂μ) / c := by
      funext r
      rw [hd r, mul_div_cancel_right₀ _ hc]
    rw [h3]
    exact h1.div_const c
  have h4 : Continuous d := Int.isClosedEmbedding_coe_real.isEmbedding.continuous_iff.2 h2
  exact PreconnectedSpace.constant inferInstance h4

section

variable {Ω V : Type*} [MeasurableSpace Ω] [MeasurableSpace V]

/-- The integral of the Jacobian is the degree times the volume. -/
theorem HasDegree.integral_jac {ρ₁ ρ₂ : Measure (Ω × V)} {Inv : (Ω × V → ℝ) → Prop}
    {J : Ω × V → ℝ} {Q : Ω → V → V} {d : ℤ} (h : HasDegree ρ₁ ρ₂ Inv J Q d)
    (h1 : Inv fun _ => 1) : ∫ p, J p ∂ρ₁ = d * ρ₂.real Set.univ := by
  have h2 := h (fun _ => 1) measurable_const ⟨1, fun _ => by simp⟩ h1
  simpa using h2

/-- **The degree of the way back is not zero.** `Q t` is a deformation of the identity to
`F ∘ S`, with one integrable bound for the Jacobians. -/
theorem degree_mul_eq_one {ρ₁ ρ₂ : Measure (Ω × V)} [IsFiniteMeasure ρ₁] (hρ : ρ₁ ≠ 0)
    {Inv₁ Inv₂ : (Ω × V → ℝ) → Prop} (h1 : Inv₁ fun _ => 1)
    (J : ℝ → Ω × V → ℝ) (Q : ℝ → Ω → V → V) (g : Ω × V → ℝ) (hg : Integrable g ρ₁)
    (hJm : ∀ t, AEStronglyMeasurable (J t) ρ₁) (hJc : ∀ᵐ p ∂ρ₁, Continuous fun t => J t p)
    (hJb : ∀ t, ∀ᵐ p ∂ρ₁, |J t p| ≤ g p)
    (hdeg : ∀ t, ∃ d : ℤ, HasDegree ρ₁ ρ₁ Inv₁ (J t) (Q t) d) (h0 : ∀ᵐ p ∂ρ₁, J 0 p = 1)
    {JS JF : Ω × V → ℝ} {S F : Ω → V → V} {dS dF : ℤ} (hS : HasDegree ρ₁ ρ₂ Inv₂ JS S dS)
    (hF : HasDegree ρ₂ ρ₁ Inv₁ JF F dF) (hJF : Measurable JF) (hJFb : ∃ C, ∀ p, |JF p| ≤ C)
    (hJFi : Inv₂ JF) (t₁ : ℝ) (h₁ : ∀ᵐ p ∂ρ₁, J t₁ p = JF (p.1, S p.1 p.2) * JS p) :
    dS * dF = 1 := by
  choose d hd using hdeg
  have hc : ρ₁.real Set.univ ≠ 0 := by
    rw [Measure.real, ENNReal.toReal_ne_zero]
    exact ⟨by simpa using hρ, measure_ne_top _ _⟩
  have h2 : ∀ t, ∫ p, J t p ∂ρ₁ = d t * ρ₁.real Set.univ := fun t => (hd t).integral_jac h1
  have h3 : (d 0 : ℝ) = 1 := by
    have h4 : ∫ p, J 0 p ∂ρ₁ = ρ₁.real Set.univ := by
      rw [integral_congr_ae h0]
      simp
    have h5 := h2 0
    rw [h4] at h5
    exact mul_right_cancel₀ hc (by rw [← h5, one_mul])
  have h6 : d t₁ = d 0 := integer_family_const ρ₁ J g hg hJm hJc hJb _ hc d h2 t₁ 0
  have h7 : ∫ p, J t₁ p ∂ρ₁ = dS * (dF * ρ₁.real Set.univ) := by
    rw [integral_congr_ae h₁, ← hF.integral_jac h1, ← hS JF hJF hJFb hJFi]
    exact integral_congr_ae (Filter.Eventually.of_forall fun _ => mul_comm _ _)
  have h8 : ((dS * dF : ℤ) : ℝ) = 1 := by
    refine mul_right_cancel₀ hc ?_
    rw [Int.cast_mul, mul_assoc, ← h7, h2 t₁, h6, h3]
  exact_mod_cast h8

/-- A bounded Jacobian with a degree that is not zero: the target is not larger than the
source. -/
theorem HasDegree.volume_le {ρ₁ ρ₂ : Measure (Ω × V)} [IsFiniteMeasure ρ₁]
    {Inv : (Ω × V → ℝ) → Prop} {J : Ω × V → ℝ} {Q : Ω → V → V} {d : ℤ}
    (h : HasDegree ρ₁ ρ₂ Inv J Q d) (h1 : Inv fun _ => 1) (hd : d ≠ 0)
    (hJ : ∀ᵐ p ∂ρ₁, |J p| ≤ 1) : ρ₂.real Set.univ ≤ ∫ p, |J p| ∂ρ₁ ∧
      ∫ p, |J p| ∂ρ₁ ≤ ρ₁.real Set.univ := by
  constructor
  · have h2 : (1 : ℝ) ≤ |(d : ℝ)| := by
      exact_mod_cast Int.one_le_abs hd
    calc ρ₂.real Set.univ ≤ |(d : ℝ)| * ρ₂.real Set.univ :=
          le_mul_of_one_le_left measureReal_nonneg h2
      _ = |∫ p, J p ∂ρ₁| := by
          rw [h.integral_jac h1, abs_mul, abs_of_nonneg (measureReal_nonneg (μ := ρ₂))]
      _ ≤ ∫ p, |J p| ∂ρ₁ := abs_integral_le_integral_abs
  · have h3 : ∫ p, |J p| ∂ρ₁ ≤ ∫ _, (1 : ℝ) ∂ρ₁ :=
      integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => abs_nonneg _)
        (integrable_const _) hJ
    simpa using h3

/-- **Equal volumes.** If both degrees are not zero and the Jacobians are at most one, then the
volumes are equal and the Jacobians are `±1` almost everywhere. -/
theorem abs_jac_eq_one {ρ₁ ρ₂ : Measure (Ω × V)} [IsFiniteMeasure ρ₁] [IsFiniteMeasure ρ₂]
    {Inv₁ Inv₂ : (Ω × V → ℝ) → Prop} (h1 : Inv₁ fun _ => 1) (h2 : Inv₂ fun _ => 1)
    {J J' : Ω × V → ℝ} {F F' : Ω → V → V} {d d' : ℤ} (hF : HasDegree ρ₁ ρ₂ Inv₂ J F d)
    (hF' : HasDegree ρ₂ ρ₁ Inv₁ J' F' d') (hd : d ≠ 0) (hd' : d' ≠ 0)
    (hJm : AEStronglyMeasurable J ρ₁) (hJ : ∀ᵐ p ∂ρ₁, |J p| ≤ 1) (hJ' : ∀ᵐ p ∂ρ₂, |J' p| ≤ 1) :
    ρ₁.real Set.univ = ρ₂.real Set.univ ∧ ∀ᵐ p ∂ρ₁, |J p| = 1 := by
  obtain ⟨a1, a2⟩ := hF.volume_le h2 hd hJ
  obtain ⟨b1, b2⟩ := hF'.volume_le h1 hd' hJ'
  have h3 : ρ₁.real Set.univ = ρ₂.real Set.univ := le_antisymm (b1.trans b2) (a1.trans a2)
  refine ⟨h3, ?_⟩
  have h4 : Integrable (fun p => |J p|) ρ₁ := by
    refine (integrable_const (1 : ℝ)).mono' hJm.norm ?_
    filter_upwards [hJ] with p hp
    simpa using hp
  have h5 : ∫ p, (1 - |J p|) ∂ρ₁ = 0 := by
    rw [integral_sub (integrable_const _) h4]
    have h6 : ∫ p, |J p| ∂ρ₁ = ρ₁.real Set.univ := le_antisymm a2 (h3.le.trans a1)
    rw [h6]
    simp
  have h7 : 0 ≤ᵐ[ρ₁] fun p => 1 - |J p| := by
    filter_upwards [hJ] with p hp
    simpa using hp
  have h8 := (integral_eq_zero_iff_of_nonneg_ae h7 ((integrable_const _).sub h4)).1 h5
  filter_upwards [h8] with p hp
  have h9 : 1 - |J p| = 0 := hp
  linarith

end

end QuaternionicCayleyMERigidity.Lib.Taut.Deform
