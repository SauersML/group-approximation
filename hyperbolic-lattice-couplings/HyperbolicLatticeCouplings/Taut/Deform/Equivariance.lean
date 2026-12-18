/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HyperbolicLatticeCouplings.Taut.Deform.Measurable
public import Mathlib.MeasureTheory.Measure.Prod

/-!
# Equivariance

The natural maps and the deformation of the round trip are equivariant, their Jacobians are
invariant, and an invariant property that holds almost everywhere on the quotient holds almost
everywhere.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter
open scoped RealInnerProductSpace ENNReal

namespace HyperbolicLatticeCouplings.Lib.Taut.Deform

section Frames

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The chain rule in frames. -/
theorem frameDeriv_comp (L : E → E ≃L[ℝ] E) {F S : E → E} {y : E}
    (hF : DifferentiableAt ℝ F (S y)) (hS : DifferentiableAt ℝ S y) :
    frameDeriv L (fun y => F (S y)) y = (frameDeriv L F (S y)).comp (frameDeriv L S y) := by
  have h1 : fderiv ℝ (fun y => F (S y)) y = (fderiv ℝ F (S y)).comp (fderiv ℝ S y) :=
    fderiv_comp y hF hS
  refine ContinuousLinearMap.ext fun v => ?_
  change L (F (S y)) (fderiv ℝ (fun y => F (S y)) y ((L y).symm v)) =
    L (F (S y)) (fderiv ℝ F (S y) ((L (S y)).symm (L (S y) (fderiv ℝ S y ((L y).symm v)))))
  rw [h1, ContinuousLinearEquiv.symm_apply_apply, ContinuousLinearMap.comp_apply]

theorem frameDeriv_id (L : E → E ≃L[ℝ] E) (y : E) :
    frameDeriv L (fun y => y) y = ContinuousLinearMap.id ℝ E := by
  refine ContinuousLinearMap.ext fun v => ?_
  change L y (fderiv ℝ (fun y : E => y) y ((L y).symm v)) = v
  rw [show fderiv ℝ (fun y : E => y) y = ContinuousLinearMap.id ℝ E from (hasFDerivAt_id y).fderiv]
  exact (L y).apply_symm_apply v

theorem det_comp (A A' : Lin E) : (A.comp A').det = A.det * A'.det :=
  LinearMap.det_comp (A : E →ₗ[ℝ] E) (A' : E →ₗ[ℝ] E)

theorem det_id : (ContinuousLinearMap.id ℝ E).det = 1 :=
  LinearMap.det_id

end Frames

section Transfer

variable {Γ : Type*} [Group Γ] {Ω : Type*} [MeasurableSpace Ω] [MulAction (Γ × Γ) Ω]
  {V : Type*} [MeasurableSpace V] [MulAction Γ V]

theorem side_surjective (i : Bool) (g : Γ) : ∃ γ : Γ × Γ, side i γ = g := by
  cases i
  · exact ⟨(1, g), rfl⟩
  · exact ⟨(g, 1), rfl⟩

/-- A property that is invariant for the action on side `i` and holds almost everywhere on a
fundamental domain holds almost everywhere. -/
theorem ae_ae_of_ae_restrict [Countable Γ] {m : Measure Ω} [SFinite m] {vol : Measure V}
    [SFinite vol] (hm : ∀ γ : Γ × Γ, MeasurePreserving (fun ω : Ω => γ • ω) m m)
    (hv : ∀ g : Γ, MeasurePreserving (fun y : V => g • y) vol vol) (i : Bool) {X : Set Ω}
    (hXm : MeasurableSet X) (hX : ∀ᵐ ω ∂m, ∃ γ : Γ × Γ, side i γ = 1 ∧ γ • ω ∈ X) {D : Set V}
    (hDm : MeasurableSet D) (hD : ∀ᵐ y ∂vol, ∃ g : Γ, g • y ∈ D) {P : Ω × V → Prop}
    (hP : ∀ γ : Γ × Γ, ∀ᵐ ω ∂m, ∀ y, P (γ • ω, side i γ • y) → P (ω, y))
    (h : ∀ᵐ p ∂(m.prod vol).restrict (X ×ˢ D), P p) : ∀ᵐ ω ∂m, ∀ᵐ y ∂vol, P (ω, y) := by
  refine Measure.ae_ae_of_ae_prod ?_
  have h1 : ∀ᵐ p ∂m.prod vol, p ∈ X ×ˢ D → P p := (ae_restrict_iff' (hXm.prod hDm)).1 h
  have h2 : ∀ᵐ p ∂m.prod vol, ∀ γ : Γ × Γ,
      (γ • p.1, side i γ • p.2) ∈ X ×ˢ D → P (γ • p.1, side i γ • p.2) :=
    ae_all_iff.2 fun γ => ((hm γ).prod (hv (side i γ))).quasiMeasurePreserving.ae h1
  have h3 : ∀ᵐ p ∂m.prod vol, ∀ γ : Γ × Γ, ∀ y, P (γ • p.1, side i γ • y) → P (p.1, y) :=
    Measure.quasiMeasurePreserving_fst.ae (ae_all_iff.2 hP)
  have h4 : ∀ᵐ p ∂m.prod vol, ∀ g : Γ × Γ, ∃ γ : Γ × Γ, side i γ = 1 ∧ γ • g • p.1 ∈ X :=
    Measure.quasiMeasurePreserving_fst.ae
      (ae_all_iff.2 fun g => (hm g).quasiMeasurePreserving.ae hX)
  have h5 : ∀ᵐ p ∂m.prod vol, ∃ g : Γ, g • p.2 ∈ D := Measure.quasiMeasurePreserving_snd.ae hD
  filter_upwards [h2, h3, h4, h5] with p h2 h3 h4 h5
  obtain ⟨g, hg⟩ := h5
  obtain ⟨g', hg'⟩ := side_surjective i g
  obtain ⟨γ, hγ, hγX⟩ := h4 g'
  have h6 : side i (γ * g') = g := by rw [map_mul, hγ, one_mul, hg']
  refine h3 (γ * g') p.2 (h2 (γ * g') ⟨?_, ?_⟩)
  · change (γ * g') • p.1 ∈ X
    rwa [mul_smul]
  · change side i (γ * g') • p.2 ∈ D
    rwa [h6]

end Transfer

section Maps

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {B : Type*} [MeasurableSpace B] {𝓗 : Space E B}
  {𝓑 : Barycentre 𝓗} {Γ : Type*} [Group Γ] [MulAction Γ E] [MulAction Γ B]

/-- How the image of a visual measure changes under the group. -/
theorem map_ν_smul (hΓ : IsometricAction 𝓗 𝓑 Γ) {Ψ Ψ' : B → B} (hΨ : Measurable Ψ)
    (hΨ' : Measurable Ψ') (g h : Γ) (hae : ∀ᵐ b ∂𝓗.ν 0, Ψ' (h • b) = g • Ψ b) (z : E) :
    (𝓗.ν (h • z)).map Ψ' = ((𝓗.ν z).map Ψ).map fun b => g • b := by
  rw [hΓ.ν_smul, Measure.map_map hΨ' (hΓ.measurable_boundary h),
    Measure.map_map (hΓ.measurable_boundary g) hΨ]
  exact Measure.map_congr ((𝓗.ac z 0).ae_le hae)

/-- The barycentres of the mixed measures are equivariant. -/
theorem bar_mix_smul (hΓ : IsometricAction 𝓗 𝓑 Γ) {Ψ Ψ' : B → B} (hΨ : Admissible 𝓗 Ψ)
    (hΨ' : Measurable Ψ') (g h : Γ) (hae : ∀ᵐ b ∂𝓗.ν 0, Ψ' (h • b) = g • Ψ b) (s : ℝ) (y z : E) :
    𝓑.bar (mix 𝓗 Ψ' (s, g • y, h • z)) = g • 𝓑.bar (mix 𝓗 Ψ (s, y, z)) := by
  haveI := mix_prob 𝓗 hΨ.measurable (s, y, z)
  haveI := mix_noAtoms 𝓗 hΨ.noAtoms (s, y, z)
  rw [← hΓ.bar_smul g (mix 𝓗 Ψ (s, y, z))]
  congr 1
  rw [mix, mix, Measure.map_add _ _ (hΓ.measurable_boundary g),
    Measure.map_smul _ (hΓ.measurable_boundary g).aemeasurable,
    Measure.map_smul _ (hΓ.measurable_boundary g).aemeasurable]
  change ENNReal.ofReal (Real.cos s ^ 2) • 𝓗.ν (g • y) +
      ENNReal.ofReal (Real.sin s ^ 2) • (𝓗.ν (h • z)).map Ψ' =
    ENNReal.ofReal (Real.cos s ^ 2) • (𝓗.ν y).map (fun b => g • b) +
      ENNReal.ofReal (Real.sin s ^ 2) • ((𝓗.ν z).map Ψ).map fun b => g • b
  rw [map_ν_smul hΓ hΨ.measurable hΨ' g h hae z, hΓ.ν_smul]

/-- The natural maps are equivariant. -/
theorem natural_smul (hΓ : IsometricAction 𝓗 𝓑 Γ) {Ψ Ψ' : B → B} (hΨ : Admissible 𝓗 Ψ)
    (hΨ' : Measurable Ψ') (g h : Γ) (hae : ∀ᵐ b ∂𝓗.ν 0, Ψ' (h • b) = g • Ψ b) (z : E) :
    natural 𝓑 Ψ' (h • z) = g • natural 𝓑 Ψ z := by
  rw [natural_eq 𝓑 Ψ' (h • z) (g • z), natural_eq 𝓑 Ψ z z]
  exact bar_mix_smul hΓ hΨ hΨ' g h hae _ z z

/-- The Jacobian of an equivariant map is invariant. -/
theorem det_frameDeriv_smul (hΓ : IsometricAction 𝓗 𝓑 Γ) {F F' : E → E}
    (hF : Differentiable ℝ F) (hF' : Differentiable ℝ F') (g h : Γ)
    (heq : ∀ z, F' (h • z) = g • F z) (z : E) :
    (frameDeriv 𝓗.L F' (h • z)).det = (frameDeriv 𝓗.L F z).det := by
  have h1 : (frameDeriv 𝓗.L (fun z => F' (h • z)) z).det =
      (frameDeriv 𝓗.L (fun z => g • F z) z).det := by
    rw [show (fun z => F' (h • z)) = fun z => g • F z from funext heq]
  rw [frameDeriv_comp 𝓗.L (S := fun z : E => h • z) (hF' _) (hΓ.differentiable h z),
    frameDeriv_comp 𝓗.L (F := fun z : E => g • z) (hΓ.differentiable g _) (hF z), det_comp,
    det_comp, hΓ.det_eq_one, hΓ.det_eq_one, mul_one, one_mul] at h1
  exact h1

end Maps

end HyperbolicLatticeCouplings.Lib.Taut.Deform
