/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import QuaternionicCayleyMERigidity.Taut.Frame.Interface
public import QuaternionicCayleyMERigidity.Taut.Model.Visual
public import QuaternionicCayleyMERigidity.Taut.Quotient.Motion

set_option autoImplicit false

/-!
# A lattice acts by isometries that preserve the orientation and the volume

`hypActionStatement` collects what the deformation uses of the action of a lattice `Γ` on hyperbolic
space, read in the chart `V K n`: the maps are differentiable, have Jacobian 1 in the orthonormal
frames, preserve the volume, and carry visual measures to visual measures. The facts about a single
motion are in `Quotient.Motion` and `Model.Visual`.
-/

@[expose] public section

open MeasureTheory

namespace QuaternionicCayleyMERigidity.Lib.Taut

open Deform

variable {K : Type*} [NormedDivisionRing K] [StarRing K] [InnerProductSpace ℝ K] [IsHypScalar K]
  {n : ℕ}

omit [StarRing K] [IsHypScalar K] in
/-- In real dimension at most 1 the unit sphere is finite. -/
theorem finite_setOf_norm_eq_one [Module.Finite ℝ (V K n)]
    (h : Module.finrank ℝ (V K n) ≤ 1) : {x : V K n | ‖x‖ = 1}.Finite := by
  obtain ⟨e, he⟩ := finrank_le_one_iff.1 h
  refine (Set.toFinite {‖e‖⁻¹ • e, -‖e‖⁻¹ • e}).subset fun x hx => ?_
  obtain ⟨c, rfl⟩ := he x
  have h1 : |c| * ‖e‖ = 1 := by
    rw [← Real.norm_eq_abs, ← norm_smul]
    exact hx
  have h2 : |c| = ‖e‖⁻¹ := eq_inv_of_mul_eq_one_left h1
  rcases (abs_eq (inv_nonneg.2 (norm_nonneg e))).1 h2 with h3 | h3
  · exact Or.inl (by rw [h3])
  · exact Or.inr (by rw [h3]; rfl)

variable [MeasurableSpace K] [BorelSpace K]

omit [BorelSpace K] in
/-- The boundary carries a probability measure without atoms only in real dimension at least 2. -/
theorem two_le_of_space (𝓗 : Space (V K n) (Bdry K n)) : 2 ≤ n * Module.finrank ℝ K := by
  rw [← finrank_V (K := K) (n := n)]
  by_contra hlt
  haveI := 𝓗.prob 0
  haveI := 𝓗.noAtoms 0
  have h1 := finite_setOf_norm_eq_one (K := K) (n := n) (by omega)
  have h2 : (Set.univ : Set (Bdry K n)).Finite :=
    (h1.preimage (Bdry.isClosedEmbedding_val (K := K) (n := n)).injective.injOn).subset
      fun ξ _ => ξ.norm_eq
  have h3 := h2.measure_zero (𝓗.ν 0)
  rw [measure_univ] at h3
  exact one_ne_zero h3

open scoped ChartAction in
/-- **A lattice that preserves the orientation acts as needed for the deformation.** -/
theorem hypActionStatement (K : Type*) [NormedDivisionRing K] [StarRing K] [InnerProductSpace ℝ K]
    [IsHypScalar K] [MeasurableSpace K] [BorelSpace K] (n : ℕ) : HypActionStatement K n := by
  intro 𝓗 𝓑 h𝓗 hbar Γ hΓ
  refine
    { differentiable := fun g =>
        (Quotient.contDiff_smul (g : hypGroup K n)).differentiable one_ne_zero
      det_eq_one := fun g y => Quotient.det_frameDeriv_smul h𝓗.frame_eq 𝓗.L_det hΓ g y
      measurable_boundary := fun g =>
        (continuous_const_smul (T := Bdry K n) (g : hypGroup K n)).measurable
      ν_smul := fun g y => ?_
      measurePreserving := fun g =>
        Quotient.measurePreserving_motion h𝓗.frame_eq 𝓗.L_det volume (g : hypGroup K n)
      bar_smul := fun g μ _ _ => hbar (g : hypGroup K n) μ }
  have h1 : chart ((g : hypGroup K n) • y) = (g : hypGroup K n) • chart y := chart_smul _ _
  have h2 := map_smul_visual (two_le_of_space 𝓗) (g : hypGroup K n) (chart y)
  rw [← h1, ← h𝓗.ν_eq, ← h𝓗.ν_eq] at h2
  exact h2.symm

end QuaternionicCayleyMERigidity.Lib.Taut
