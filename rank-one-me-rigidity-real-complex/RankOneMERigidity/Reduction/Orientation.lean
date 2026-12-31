/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import RankOneMERigidity.Taut.Lattice.Orientation
public import RankOneMERigidity.Taut.Lattice.Example
public import RankOneMERigidity.Taut.Frame.AllGroups

/-!
# A cocompact lattice that preserves the orientation

Over every one of the scalars there is a torsion-free cocompact lattice that preserves the
orientation: the elements of a cocompact lattice with positive Jacobian form such a lattice.
-/

set_option autoImplicit false

@[expose] public section

open Topology
open scoped ContDiff

namespace RankOneMERigidity.Lib.Taut

variable {K : Type*} [NormedDivisionRing K] [StarRing K] [InnerProductSpace ℝ K] [IsHypScalar K]
  {n : ℕ}

/-- The Jacobian of an element of the group, in the ball. -/
noncomputable def jac (g : hypGroup K n) (x : V K n) : ℝ :=
  (fderiv ℝ (fun y : V K n => frac g y) x).det

theorem jac_mul (g h : hypGroup K n) {x : V K n} (hx : ‖x‖ < 1) :
    jac (g * h) x = jac g (frac h x) * jac h x := by
  have h1 : HasFDerivAt (fun y : V K n => frac g (frac h y))
      ((dfrac g (frac h x)).comp (dfrac h x)) x :=
    (hasFDerivAt_frac g (norm_frac_lt h hx)).comp x (hasFDerivAt_frac h hx)
  have h2 : (fun y : V K n => frac (g * h) y) =ᶠ[𝓝 x] fun y => frac g (frac h y) := by
    have h3 : ∀ᶠ y : V K n in 𝓝 x, ‖y‖ < 1 := continuous_norm.continuousAt.eventually_lt_const hx
    filter_upwards [h3] with y hy
    exact frac_mul g h hy.le
  rw [jac, jac, jac, (h1.congr_of_eventuallyEq h2).fderiv,
    (hasFDerivAt_frac g (norm_frac_lt h hx)).fderiv, (hasFDerivAt_frac h hx).fderiv]
  exact LinearMap.det_comp _ _

theorem jac_one {x : V K n} (hx : ‖x‖ < 1) : jac (1 : hypGroup K n) x = 1 := by
  have h2 : (fun y : V K n => frac (1 : hypGroup K n) y) =ᶠ[𝓝 x] fun y => y := by
    have h3 : ∀ᶠ y : V K n in 𝓝 x, ‖y‖ < 1 := continuous_norm.continuousAt.eventually_lt_const hx
    filter_upwards [h3] with y _
    exact frac_one y
  rw [jac, h2.fderiv_eq]
  exact (congrArg ContinuousLinearMap.det (hasFDerivAt_id (𝕜 := ℝ) x).fderiv).trans
    LinearMap.det_id

theorem jac_ne_zero (g : hypGroup K n) {x : V K n} (hx : ‖x‖ < 1) : jac g x ≠ 0 := by
  intro h0
  have h := jac_mul g⁻¹ g hx
  rw [inv_mul_cancel, jac_one hx, h0, mul_zero] at h
  exact one_ne_zero h

/-- The sign of the Jacobian is the same everywhere in the ball. -/
theorem jac_pos_iff (g : hypGroup K n) {x : V K n} (hx : ‖x‖ < 1) :
    0 < jac g x ↔ 0 < jac g 0 := by
  have hc : ContinuousOn (jac g) (Metric.ball (0 : V K n) 1) :=
    ContinuousLinearMap.continuous_det.comp_continuousOn
      ((contDiffOn_frac_ball g).continuousOn_fderiv_of_isOpen Metric.isOpen_ball (by simp))
  have hx' : x ∈ Metric.ball (0 : V K n) 1 := mem_ball_zero_iff.2 hx
  have h0 : (0 : V K n) ∈ Metric.ball (0 : V K n) 1 := Metric.mem_ball_self one_pos
  have hb : IsPreconnected (Metric.ball (0 : V K n) 1) := (convex_ball _ _).isPreconnected
  have key : ∀ a ∈ Metric.ball (0 : V K n) 1, ∀ b ∈ Metric.ball (0 : V K n) 1,
      0 < jac g a → 0 < jac g b := by
    intro a ha b hb' hpos
    by_contra hneg
    obtain ⟨z, hz, hz0⟩ := hb.intermediate_value hb' ha hc ⟨not_lt.1 hneg, hpos.le⟩
    exact jac_ne_zero g (mem_ball_zero_iff.1 hz) hz0
  exact ⟨key x hx' 0 h0, key 0 h0 x hx'⟩

variable (K n) in
/-- The elements with positive Jacobian. -/
def posSubgroup : Subgroup (hypGroup K n) where
  carrier := {g | 0 < jac g 0}
  one_mem' := by
    change 0 < jac (1 : hypGroup K n) 0
    rw [jac_one (by simp)]
    exact one_pos
  mul_mem' := by
    intro g h hg hh
    have h0 : ‖(0 : V K n)‖ < 1 := by simp
    change 0 < jac (g * h) 0
    rw [jac_mul g h h0]
    exact mul_pos ((jac_pos_iff g (norm_frac_lt h h0)).2 hg) hh
  inv_mem' := by
    intro g hg
    have h0 : ‖(0 : V K n)‖ < 1 := by simp
    have h := jac_mul g g⁻¹ h0
    rw [mul_inv_cancel, jac_one h0] at h
    have h1 : 0 < jac g (frac g⁻¹ 0) := (jac_pos_iff g (norm_frac_lt g⁻¹ h0)).2 hg
    change 0 < jac g⁻¹ 0
    exact pos_of_mul_pos_right (h ▸ one_pos) h1.le

variable (K n) in
/-- There is a torsion-free cocompact lattice that preserves the orientation, if there is a
torsion-free cocompact lattice. -/
theorem exists_oriented_uniformLattice (h : ExistsUniformLattice K n) :
    ∃ Γ : Subgroup (hypGroup K n), IsUniformLattice Γ ∧
      OrientedInChart Γ (Hyp.val : Hyp K n → V K n) := by
  obtain ⟨Γ, hΓ⟩ := h
  have hle : Γ ⊓ posSubgroup K n ≤ Γ := inf_le_left
  refine ⟨Γ ⊓ posSubgroup K n, ⟨?_, fun g hg hf => hΓ.torsionFree g (hle hg) hf, ?_⟩, ?_⟩
  · haveI := hΓ.discrete
    exact DiscreteTopology.of_continuous_injective (continuous_inclusion hle)
      (Set.inclusion_injective hle)
  · obtain ⟨C, hC, hcov⟩ := hΓ.cocompact
    by_cases hs : ∀ g ∈ Γ, g ∈ posSubgroup K n
    · refine ⟨C, hC, fun y => ?_⟩
      obtain ⟨g, hg, hgy⟩ := hcov y
      exact ⟨g, ⟨hg, hs g hg⟩, hgy⟩
    · push Not at hs
      obtain ⟨s, hsΓ, hsP⟩ := hs
      haveI : IsIsometricSMul (hypGroup K n) (Hyp K n) := inferInstance
      refine ⟨C ∪ (fun y : Hyp K n => s⁻¹ • y) '' C,
        hC.union (hC.image (isometry_smul (Hyp K n) s⁻¹).continuous), fun y => ?_⟩
      obtain ⟨g, hg, hgy⟩ := hcov y
      by_cases hgP : g ∈ posSubgroup K n
      · exact ⟨g, ⟨hg, hgP⟩, Or.inl hgy⟩
      · have h0 : ‖(0 : V K n)‖ < 1 := by simp
        have hneg : ∀ a : hypGroup K n, a ∉ posSubgroup K n → jac a 0 < 0 := fun a ha =>
          lt_of_le_of_ne (not_lt.1 ha) (jac_ne_zero a h0)
        have hsinv : s⁻¹ ∉ posSubgroup K n := fun h => hsP (by simpa using inv_mem h)
        have hmem : s⁻¹ * g ∈ posSubgroup K n := by
          change 0 < jac (s⁻¹ * g) 0
          rw [jac_mul _ _ h0]
          refine mul_pos_of_neg_of_neg ?_ (hneg g hgP)
          refine lt_of_le_of_ne (not_lt.1 fun h => hsinv ((jac_pos_iff s⁻¹
            (norm_frac_lt g h0)).1 h)) (jac_ne_zero _ (norm_frac_lt g h0))
        refine ⟨s⁻¹ * g, Subgroup.mem_inf.2 ⟨Γ.mul_mem (Γ.inv_mem hsΓ) hg, hmem⟩, Or.inr ⟨g • y, hgy, ?_⟩⟩
        exact (mul_smul s⁻¹ g y).symm
  · intro g
    have hg : 0 < jac (g : hypGroup K n) 0 := g.2.2
    refine ⟨fun y => frac (g : hypGroup K n) y, ?_,
      fun y => (Hyp.val_smul (g : hypGroup K n) y).symm, fun y => ?_⟩
    · rw [range_hypVal]
      exact contDiffOn_frac_ball _
    · exact (jac_pos_iff _ y.norm_lt).2 hg

end RankOneMERigidity.Lib.Taut
