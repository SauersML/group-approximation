/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import QuaternionicCayleyMERigidity.Taut.Hyperbolic.Action
public import QuaternionicCayleyMERigidity.Taut.Lattice.Proper
public import QuaternionicCayleyMERigidity.Taut.Model.Geodesic

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# Torsion-free cocompact lattices are hyperbolic groups

The hyperbolic spaces over the real numbers, the complex numbers and the quaternions have Gromov's
four-point condition (`fourPoint_hyp`). For points of the ball put `N(x,y) = ‖1 - hdot x y‖`. Then
`N(x,z) ≤ 6 max (N(x,y)) (N(y,z))`, and `cosh d(x,z) = N(x,z) cosh d(0,x) cosh d(0,z)`; this gives
the condition for four points of which one is the centre, and the group moves every point there.
With `isHyperbolicGroup_of_action` it follows that a torsion-free cocompact lattice is a
hyperbolic group (`isHyperbolicGroup_of_isUniformLattice`). That the lattice has no torsion is part
of `IsUniformLattice`; the proof doesn't need it.
-/

@[expose] public section

open scoped RealInnerProductSpace

namespace QuaternionicCayleyMERigidity.Lib.Taut

variable {K : Type*} [NormedDivisionRing K] [StarRing K] [InnerProductSpace ℝ K] [IsHypScalar K]
  {n : ℕ}

theorem inner_one_sub_le (a : K) : 1 - ⟪(1 : K), a⟫ ≤ ‖1 - a‖ := by
  have h := (le_abs_self _).trans (abs_inner_one_le (1 - a))
  rwa [inner_sub_right, real_inner_self_eq_norm_sq, norm_one, one_pow] at h

/-- The Euclidean distance of two points of the ball. -/
theorem norm_sub_sq_le_hdot {x y : V K n} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    ‖x - y‖ ^ 2 ≤ 2 * ‖1 - hdot x y‖ := by
  have h1 := inner_one_sub_le (hdot x y)
  rw [inner_one_hdot] at h1
  have h2 : ‖x‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg x) hx
  have h3 : ‖y‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg y) hy
  rw [norm_sub_sq_real]
  linarith

theorem one_sub_norm_sq_le {x : V K n} (hx : ‖x‖ ≤ 1) (y : V K n) :
    1 - ‖y‖ ^ 2 ≤ 2 * ‖1 - hdot x y‖ := by
  have h1 := one_sub_norm_le (hdot x y)
  have h2 := norm_hdot_le x y
  have h3 : ‖x‖ * ‖y‖ ≤ ‖y‖ := mul_le_of_le_one_left (norm_nonneg y) hx
  nlinarith [sq_nonneg (1 - ‖y‖)]

/-- `‖1 - hdot x y‖` satisfies the inequality of an ultrametric, up to a factor. -/
theorem norm_one_sub_hdot_le {x y z : V K n} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (hz : ‖z‖ ≤ 1) :
    ‖1 - hdot x z‖ ≤ 6 * max ‖1 - hdot x y‖ ‖1 - hdot y z‖ := by
  obtain ⟨M, hM⟩ : ∃ M, M = max ‖1 - hdot x y‖ ‖1 - hdot y z‖ := ⟨_, rfl⟩
  have hA : ‖1 - hdot x y‖ ≤ M := hM ▸ le_max_left _ _
  have hC : ‖1 - hdot y z‖ ≤ M := hM ▸ le_max_right _ _
  have hy2 : ‖1 - hdot y y‖ = 1 - ‖y‖ ^ 2 := by
    rw [hdot_self, norm_one_sub_smul_one (pow_le_one₀ (norm_nonneg y) hy)]
  have h1 : 1 - hdot x z =
      (1 - hdot x y) + hdot (x - y) (y - z) + (1 - hdot y z) - (1 - hdot y y) := by
    simp only [sub_eq_add_neg, hdot_add_left, hdot_add_right, hdot_neg_left, hdot_neg_right]
    abel
  have h2 := norm_sub_sq_le_hdot hx hy
  have h3 := norm_sub_sq_le_hdot hy hz
  have h4 := one_sub_norm_sq_le hx y
  have h5 : ‖hdot (x - y) (y - z)‖ ≤ 2 * M := by
    refine (norm_hdot_le _ _).trans ?_
    nlinarith [sq_nonneg (‖x - y‖ - ‖y - z‖)]
  have h6 : ‖1 - hdot x z‖ ≤
      ‖1 - hdot x y‖ + ‖hdot (x - y) (y - z)‖ + ‖1 - hdot y z‖ + ‖1 - hdot y y‖ := by
    have h7 := norm_sub_le ((1 - hdot x y) + hdot (x - y) (y - z) + (1 - hdot y z)) (1 - hdot y y)
    have h8 := norm_add₃_le (a := 1 - hdot x y) (b := hdot (x - y) (y - z)) (c := 1 - hdot y z)
    rw [h1]
    linarith
  rw [← hM]
  linarith

theorem exp_le_two_mul_cosh (t : ℝ) : Real.exp t ≤ 2 * Real.cosh t := by
  rw [Real.cosh_eq]
  linarith [Real.exp_pos (-t)]

theorem cosh_le_exp_of_nonneg {t : ℝ} (ht : 0 ≤ t) : Real.cosh t ≤ Real.exp t := by
  rw [Real.cosh_eq]
  linarith [Real.exp_le_exp.2 (neg_le_self ht)]

/-- The four-point condition for the centre and three other points. -/
theorem fourPoint_zero (x y z : Hyp K n) : dist 0 x + dist y z ≤
    max (dist 0 y + dist x z) (dist 0 z + dist x y) + Real.log 24 := by
  obtain ⟨M, hM⟩ : ∃ M, M = max (dist 0 y + dist x z) (dist 0 z + dist x y) := ⟨_, rfl⟩
  have hx := ch_pos x.norm_lt
  have hy := ch_pos y.norm_lt
  have hz := ch_pos z.norm_lt
  have hcosh : ∀ a b : Hyp K n, dist (0 : Hyp K n) a + dist x b ≤ M →
      ch (a : V K n) * coshD x b ≤ Real.exp M := by
    intro a b h
    rw [← Hyp.cosh_dist_zero, ← Hyp.cosh_dist_eq]
    refine le_trans ?_ (Real.exp_le_exp.2 h)
    rw [Real.exp_add]
    exact mul_le_mul (cosh_le_exp_of_nonneg dist_nonneg) (cosh_le_exp_of_nonneg dist_nonneg)
      (Real.cosh_pos _).le (Real.exp_pos _).le
  have h1 := hcosh y z (hM ▸ le_max_left _ _)
  have h2 := hcosh z y (hM ▸ le_max_right _ _)
  have h3 : ch (x : V K n) * coshD y z ≤ 6 * Real.exp M := by
    have h := norm_one_sub_hdot_le y.norm_lt.le x.norm_lt.le z.norm_lt.le
    have hp : 0 < ch (x : V K n) * (ch (y : V K n) * ch (z : V K n)) := by positivity
    have hs : ‖1 - hdot (y : V K n) x‖ = ‖1 - hdot (x : V K n) y‖ := by
      rw [← norm_star_eq, star_sub, star_one, star_hdot]
    rw [coshD] at h1 h2 ⊢
    rcases max_choice ‖1 - hdot (y : V K n) x‖ ‖1 - hdot (x : V K n) z‖ with h4 | h4
    · rw [h4, hs] at h
      have h5 := mul_le_mul_of_nonneg_right h hp.le
      linarith
    · rw [h4] at h
      have h5 := mul_le_mul_of_nonneg_right h hp.le
      linarith
  have h4 : Real.exp (dist 0 x + dist y z) ≤ Real.exp (M + Real.log 24) := by
    rw [Real.exp_add, Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 24)]
    have h5 : Real.exp (dist 0 x) * Real.exp (dist y z) ≤
        2 * Real.cosh (dist 0 x) * (2 * Real.cosh (dist y z)) :=
      mul_le_mul (exp_le_two_mul_cosh _) (exp_le_two_mul_cosh _) (Real.exp_pos _).le
        (by linarith [Real.cosh_pos (dist 0 x)])
    rw [Hyp.cosh_dist_zero, Hyp.cosh_dist_eq] at h5
    linarith
  rw [← hM]
  exact Real.exp_le_exp.1 h4

/-- **Gromov's four-point condition for the hyperbolic spaces.** -/
theorem fourPoint_hyp : FourPoint (Hyp K n) (Real.log 24 / 2) := by
  intro w x y z
  have h := fourPoint_zero ((boost w)⁻¹ • x) ((boost w)⁻¹ • y) ((boost w)⁻¹ • z)
  rw [← boost_inv_smul w] at h
  simp only [dist_smul] at h
  rwa [mul_div_cancel₀ _ two_ne_zero]

/-- Two points are joined by a geodesic. -/
theorem exists_isGeod [Nontrivial (V K n)] (x y : Hyp K n) : ∃ c, IsGeod c x y := by
  obtain ⟨ξ, hξ⟩ := exists_geo ((boost x)⁻¹ • y)
  have h : dist 0 ((boost x)⁻¹ • y) = dist x y := by
    conv_lhs => rw [← boost_inv_smul x]
    rw [dist_smul]
  rw [h] at hξ
  refine ⟨fun s => boost x • geo ξ s, ?_, ?_, fun a b => ?_⟩
  · rw [geo_zero, boost_smul_zero]
  · rw [hξ, smul_inv_smul]
  · rw [dist_smul, dist_geo]

/-- **A torsion-free cocompact lattice in the group of the hyperbolic form is a hyperbolic
group.** -/
theorem isHyperbolicGroup_of_isUniformLattice (hn : 1 ≤ n) {Γ : Subgroup (hypGroup K n)}
    (hΓ : IsUniformLattice Γ) : Hyperbolic.IsHyperbolicGroup Γ := by
  haveI : Nontrivial (V K n) := by
    refine Module.nontrivial_of_finrank_pos (R := ℝ) ?_
    rw [finrank_V]
    exact Nat.mul_pos hn Module.finrank_pos
  have ha := uniformActionOfLattice K n Γ hΓ
  obtain ⟨C, hC, hcov⟩ := ha.cocompact
  obtain ⟨R, hR⟩ := hC.isBounded.subset_closedBall (0 : Hyp K n)
  have hiso : ∀ (g : Γ) (x y : Hyp K n), dist (g • x) (g • y) = dist x y :=
    fun g x y => dist_smul (g : hypGroup K n) x y
  refine isHyperbolicGroup_of_action hiso (o := 0) (R := R) (fun r => ?_) (fun y => ?_)
    exists_isGeod (div_nonneg (Real.log_nonneg (by norm_num)) zero_le_two) fourPoint_hyp
  · refine (ha.finite_inter {0} (Metric.closedBall 0 r) isCompact_singleton
      (isCompact_closedBall 0 r)).subset fun g hg => ?_
    exact ⟨0, rfl, hg⟩
  · obtain ⟨g, hg⟩ := hcov y
    refine ⟨g⁻¹, ?_⟩
    have h := hR hg
    rw [Metric.mem_closedBall] at h
    rw [← hiso g, smul_inv_smul, dist_comm]
    exact h

end QuaternionicCayleyMERigidity.Lib.Taut
