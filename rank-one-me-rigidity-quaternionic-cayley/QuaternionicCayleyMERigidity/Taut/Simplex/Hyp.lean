/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import QuaternionicCayleyMERigidity.Taut.Frame.Chart
public import QuaternionicCayleyMERigidity.Taut.Lattice.Proper
public import QuaternionicCayleyMERigidity.Taut.Model.Volume
public import QuaternionicCayleyMERigidity.Taut.Simplex.Chart
public import QuaternionicCayleyMERigidity.Taut.Simplex.Model
public import QuaternionicCayleyMERigidity.Taut.Deform.Measurable
public import QuaternionicCayleyMERigidity.Taut.Minors.LemmaTwo
public import QuaternionicCayleyMERigidity.Taut.Simplex.Estimate
public import QuaternionicCayleyMERigidity.Taut.Simplex.Return

/-!
# An equivariant map with integrable minors for a lattice of a hyperbolic space

`exists_integrable_family` is `exists_integrable_family_of_motions` for a torsion-free cocompact
lattice of a hyperbolic space over the real numbers, the complex numbers or the quaternions.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Metric Set

namespace QuaternionicCayleyMERigidity.Lib.Taut.Simplex

open Deform

/-- An action that is uniform is uniform in each chart. -/
theorem isUniformAction_of_homeomorph {Γ H H' : Type*} [Group Γ] [TopologicalSpace H]
    [TopologicalSpace H'] [MulAction Γ H] [MulAction Γ H'] (e : H ≃ₜ H')
    (he : ∀ (g : Γ) (y : H), e (g • y) = g • e y) (h : IsUniformAction Γ H') :
    IsUniformAction Γ H := by
  have he' : ∀ (g : Γ) (y : H), g • y = e.symm (g • e y) := fun g y => by
    rw [← he, e.symm_apply_apply]
  refine ⟨fun g => ?_, fun g y hy => h.free g (e y) (by rw [← he, hy]), fun K L hK hL => ?_, ?_⟩
  · have h1 : (fun y : H => g • y) = fun y => e.symm (g • e y) := funext (he' g)
    rw [h1]
    exact e.symm.continuous.comp ((h.continuous_smul g).comp e.continuous)
  · refine (h.finite_inter (e '' K) (e '' L) (hK.image e.continuous)
      (hL.image e.continuous)).subset ?_
    rintro g ⟨y, hy, hg⟩
    exact ⟨e y, mem_image_of_mem e hy, g • y, hg, he g y⟩
  · obtain ⟨K, hK, h1⟩ := h.cocompact
    refine ⟨e.symm '' K, hK.image e.symm.continuous, fun y => ?_⟩
    obtain ⟨g, hg⟩ := h1 (e y)
    exact ⟨g, g • e y, hg, (he' g y).symm⟩

variable {K : Type*} [NormedDivisionRing K] [StarRing K] [InnerProductSpace ℝ K] [IsHypScalar K]
  {n : ℕ} {Γ : Subgroup (hypGroup K n)}

open scoped ChartAction in
/-- **Lemma 5.** For each side `i` of an integrable coupling of a torsion-free cocompact lattice
with itself, and each measurable `D` with compact closure, there are a fundamental domain `X` in `Ω`
and a measurable family of continuously differentiable maps `S ω` of hyperbolic space, equivariant
from side `i` to the other side, whose minors of every order are integrable over `X × D`. Here the
space is read in the chart, with any `Space` whose frame is `frame`. -/
theorem exists_integrable_family [MeasurableSpace K] [BorelSpace K]
    (𝓗 : Space (V K n) (Bdry K n)) (hL : ∀ y, (𝓗.L y : V K n →L[ℝ] V K n) = frame y)
    (hΓ : IsUniformLattice Γ) {Ω : Type*} [MeasurableSpace Ω] [MulAction (Γ × Γ) Ω]
    {m : Measure Ω} (hc : IsCoupling Γ Γ m) (hint : IsIntegrable Γ Γ m) (i : Bool)
    {D : Set (V K n)} (hDm : MeasurableSet D) (hDc : IsCompact (closure D)) :
    ∃ X : Set Ω, IsSideDomain (Γ := Γ) m i X ∧ ∃ S : Ω → V K n → V K n,
      (Measurable fun p : Ω × V K n => S p.1 p.2) ∧ (∀ ω, ContDiff ℝ 1 (S ω)) ∧
      Equivariant (Γ := Γ) m i (!i) S ∧
      ∀ j ≤ Module.finrank ℝ (V K n),
        Integrable (fun p : Ω × V K n => minorNorm j (frameDeriv 𝓗.L (S p.1) p.2))
          ((m.prod 𝓗.vol).restrict (X ×ˢ D)) := by
  have hp : ∀ z : V K n, Plane.pt z = (chart z : V K n) := fun z => (val_chart z).symm
  have hs : ∀ (g : Γ) (y : V K n), chart (g • y) = g • chart y := fun g y =>
    chart_smul (g : hypGroup K n) y
  refine exists_integrable_family_of_motions 𝓗 (A := hypMotions K n) (j := Γ.subtype)
    (fun g y => ?_) (fun y => ⟨(boost (chart y))⁻¹, ?_, ?_⟩)
    (isUniformAction_of_homeomorph chart hs (uniformActionOfLattice K n Γ hΓ)) hc hint i hDm hDc
  · rw [hp, hp, hs]
    rfl
  · rw [hp]
    exact congrArg Hyp.val (boost_inv_smul (chart y))
  · have h1 : (fun z : V K n => (hypMotions K n).act (boost (chart y))⁻¹ (Plane.pt z)) =
        fun z => (((boost (chart y))⁻¹ • chart z : Hyp K n) : V K n) := funext fun z => by
      rw [hp]
      rfl
    rw [hL, frame, h1]

end QuaternionicCayleyMERigidity.Lib.Taut.Simplex
