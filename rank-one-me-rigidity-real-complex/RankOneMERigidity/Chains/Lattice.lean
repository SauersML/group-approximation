/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import RankOneMERigidity.Chains.Hyperbolic
public import RankOneMERigidity.Taut.Quotient.Hyp

/-!
# The Rips complex of a cocompact lattice is acyclic
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

@[expose] public section

namespace RankOneMERigidity.Lib.Taut

open Lib.Chains

variable {K : Type*} [NormedDivisionRing K] [StarRing K] [InnerProductSpace ℝ K] [IsHypScalar K]
  {n : ℕ} (Γ : Subgroup (hypGroup K n))

/-- The distance between the images of the centre. -/
noncomputable def orbitDist (g h : Γ) : ℝ :=
  dist ((g : hypGroup K n) • (0 : Hyp K n)) ((h : hypGroup K n) • (0 : Hyp K n))

theorem dist_hypGroup_smul (g : hypGroup K n) (x y : Hyp K n) : dist (g • x) (g • y) = dist x y := by
  change hdist _ _ = hdist _ _
  exact hdist_smul _ _ _

theorem orbitDist_mul (g h k : Γ) : orbitDist Γ (g * h) (g * k) = orbitDist Γ h k := by
  unfold orbitDist
  rw [Subgroup.coe_mul, Subgroup.coe_mul, mul_smul, mul_smul, dist_hypGroup_smul]

theorem isHyperbolicSet_orbit {Γ : Subgroup (hypGroup K n)} (hΓ : IsUniformLattice Γ)
    (ξ₀ : Bdry K n) : ∃ c : ℝ, 0 ≤ c ∧ IsHyperbolicSet (orbitDist Γ) 2 c := by
  obtain ⟨C, hC, hcov⟩ := hΓ.cocompact
  obtain ⟨c₀, hc₀⟩ := hC.isBounded.subset_closedBall (0 : Hyp K n)
  set c := max c₀ 0 with hc
  have near : ∀ y : Hyp K n, ∃ g : Γ, dist ((g : hypGroup K n) • (0 : Hyp K n)) y ≤ c := by
    intro y
    obtain ⟨g, hg, hgy⟩ := hcov y
    refine ⟨(⟨g, hg⟩ : Γ)⁻¹, ?_⟩
    have h1 := hc₀ hgy
    rw [Metric.mem_closedBall] at h1
    have h2 : dist ((g⁻¹ : hypGroup K n) • (0 : Hyp K n)) y = dist (g • y) 0 := by
      rw [← dist_hypGroup_smul g, smul_inv_smul, dist_comm]
    rw [Subgroup.coe_inv]
    change dist (g⁻¹ • (0 : Hyp K n)) y ≤ c
    rw [h2]
    exact h1.trans (le_max_left _ _)
  refine ⟨c, le_max_right _ _, ?_⟩
  refine ⟨fun x => dist_self _, fun x y => dist_comm _ _, fun x y => dist_nonneg, ?_, ?_, ?_⟩
  · intro u v o w
    have h := dist_four ((u : hypGroup K n) • (0 : Hyp K n)) ((v : hypGroup K n) • (0 : Hyp K n))
      ((o : hypGroup K n) • (0 : Hyp K n)) ((w : hypGroup K n) • (0 : Hyp K n))
    unfold orbitDist
    linarith
  · intro o r
    have hu := uniformActionOfLattice K n Γ hΓ
    have h1 := hu.finite_inter {(0 : Hyp K n)} (Metric.closedBall 0 r) isCompact_singleton
      (isCompact_closedBall _ _)
    refine (h1.image fun g => o * g).subset fun x hx => ?_
    refine ⟨o⁻¹ * x, ⟨0, rfl, ?_⟩, mul_inv_cancel_left o x⟩
    have h2 : orbitDist Γ 1 (o⁻¹ * x) = orbitDist Γ o x := by
      rw [← orbitDist_mul Γ o, mul_one, mul_inv_cancel_left]
    rw [Metric.mem_closedBall, dist_comm]
    have h3 : orbitDist Γ 1 (o⁻¹ * x) ≤ r := h2 ▸ hx
    unfold orbitDist at h3
    rw [Subgroup.coe_one, one_smul] at h3
    exact h3
  · intro o v r hr hrd
    obtain ⟨w', h1, h2⟩ := exists_between ((o : hypGroup K n) • (0 : Hyp K n))
      ((v : hypGroup K n) • (0 : Hyp K n)) hr hrd ξ₀
    obtain ⟨w, hw⟩ := near w'
    refine ⟨w, ?_, ?_⟩
    · unfold orbitDist
      have h3 := dist_triangle ((v : hypGroup K n) • (0 : Hyp K n)) w'
        ((w : hypGroup K n) • (0 : Hyp K n))
      rw [dist_comm w'] at h3
      linarith
    · have h3 := dist_triangle ((o : hypGroup K n) • (0 : Hyp K n)) w'
        ((w : hypGroup K n) • (0 : Hyp K n))
      rw [dist_comm w' ((w : hypGroup K n) • (0 : Hyp K n))] at h3
      unfold orbitDist
      linarith

end RankOneMERigidity.Lib.Taut
