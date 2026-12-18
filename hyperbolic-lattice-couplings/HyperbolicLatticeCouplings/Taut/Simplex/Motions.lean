/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HyperbolicLatticeCouplings.Taut.Simplex.Profile

/-!
# Consequences of a transitive group of motions

The function `cosh² d` is symmetric, `cosh d(x, z) ≤ 2 cosh d(x, y) cosh d(y, z)`, and it tends to
infinity at the boundary of the ball. The derivatives of `profile` are carried along by the motions.
-/

set_option autoImplicit false

@[expose] public section

open Metric Set Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace HyperbolicLatticeCouplings.Lib.Taut.Simplex

variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] {P : Pairing V W}

namespace Pairing

/-- `cosh² d(x, z)` is large when `x` is near the boundary. -/
theorem mul_inv_le_coshSq {x z : V} (hx : x ∈ ball (0 : V) 1) (hz : z ∈ ball (0 : V) 1) :
    (1 - ‖z‖) ^ 2 * (1 - ‖x‖ ^ 2)⁻¹ ≤ P.coshSq x z := by
  have hx1 := one_sub_sq_pos hx
  have hz1 := one_sub_sq_pos hz
  rw [mem_ball_zero_iff] at hx hz
  have h1 : 1 - ‖z‖ ≤ ‖P.one - P.form x z‖ := by
    have h := norm_sub_norm_le P.one (P.form x z)
    rw [P.norm_one] at h
    have h2 : ‖x‖ * ‖z‖ ≤ ‖z‖ := mul_le_of_le_one_left (norm_nonneg z) hx.le
    linarith [P.norm_le x z]
  have h2 : 1 ≤ (1 - ‖z‖ ^ 2)⁻¹ := by
    rw [one_le_inv₀ hz1]
    linarith [sq_nonneg ‖z‖]
  rw [coshSq, div_eq_mul_inv, mul_inv]
  refine mul_le_mul (pow_le_pow_left₀ (by linarith) h1 2) ?_ (inv_nonneg.2 hx1.le) (sq_nonneg _)
  exact le_mul_of_one_le_right (inv_nonneg.2 hx1.le) h2

theorem coshSq_le_four {x z : V} (hx : x ∈ ball (0 : V) 1) (hz : z ∈ ball (0 : V) 1) :
    P.coshSq x z ≤ 4 * (P.coshSq x 0 * P.coshSq 0 z) := by
  have hx1 := one_sub_sq_pos hx
  have hz1 := one_sub_sq_pos hz
  rw [mem_ball_zero_iff] at hx hz
  have h1 : ‖P.one - P.form x z‖ ≤ 2 := by
    have h := norm_sub_le P.one (P.form x z)
    rw [P.norm_one] at h
    have h2 : ‖x‖ * ‖z‖ ≤ 1 := mul_le_one₀ hx.le (norm_nonneg z) hz.le
    linarith [P.norm_le x z]
  have h3 : ‖P.one - P.form x z‖ ^ 2 ≤ 4 :=
    (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans (by norm_num)
  rw [coshSq, div_eq_mul_inv, mul_inv, coshSq_zero_right, coshSq_zero_left]
  exact mul_le_mul_of_nonneg_right h3 (mul_nonneg (inv_nonneg.2 hx1.le) (inv_nonneg.2 hz1.le))

theorem profile_nonneg {x z : V} (hx : x ∈ ball (0 : V) 1) (hz : z ∈ ball (0 : V) 1) :
    0 ≤ P.profile x z :=
  add_nonneg (sq_nonneg _) (P.logCosh_nonneg hx hz)

theorem logCosh_le_profile {x z : V} : P.logCosh x z ≤ P.profile x z := by
  rw [profile]
  linarith [sq_nonneg (P.logCosh x z)]

/-- `profile` is an increasing function of the distance. -/
theorem logCosh_le_of_profile_le {x z x' z' : V} (hx : x ∈ ball (0 : V) 1)
    (hz : z ∈ ball (0 : V) 1) (hx' : x' ∈ ball (0 : V) 1) (hz' : z' ∈ ball (0 : V) 1)
    (h : P.profile x z ≤ P.profile x' z') : P.logCosh x z ≤ P.logCosh x' z' := by
  have h1 := P.logCosh_nonneg hx hz
  have h2 := P.logCosh_nonneg hx' hz'
  rw [profile, profile] at h
  by_contra hlt
  rw [not_le] at hlt
  nlinarith

end Pairing

namespace Motions

variable {G : Type*} [Group G] (A : Motions P G)

theorem act_mem (g : G) {x : V} (hx : x ∈ ball (0 : V) 1) : A.act g x ∈ ball (0 : V) 1 :=
  A.mapsTo g hx

theorem act_inv_act (g : G) {x : V} (hx : x ∈ ball (0 : V) 1) : A.act g⁻¹ (A.act g x) = x := by
  rw [← A.mul_act _ _ x hx, inv_mul_cancel, A.one_act x hx]

theorem act_act_inv (g : G) {x : V} (hx : x ∈ ball (0 : V) 1) : A.act g (A.act g⁻¹ x) = x := by
  rw [← A.mul_act _ _ x hx, mul_inv_cancel, A.one_act x hx]

theorem contDiffAt_act (g : G) {x : V} (hx : x ∈ ball (0 : V) 1) :
    ContDiffAt ℝ ∞ (A.act g) x :=
  (A.smooth g).contDiffAt (isOpen_ball.mem_nhds hx)

theorem hasFDerivAt_act (g : G) {x : V} (hx : x ∈ ball (0 : V) 1) :
    HasFDerivAt (A.act g) (fderiv ℝ (A.act g) x) x :=
  ((A.contDiffAt_act g hx).differentiableAt (by simp)).hasFDerivAt

include A in
theorem coshSq_comm {x z : V} (hx : x ∈ ball (0 : V) 1) (hz : z ∈ ball (0 : V) 1) :
    P.coshSq x z = P.coshSq z x := by
  obtain ⟨g, hg⟩ := A.transitive z hz
  rw [← A.coshSq_act g x hx z hz, ← A.coshSq_act g z hz x hx, hg, P.coshSq_zero_left,
    P.coshSq_zero_right]

include A in
theorem coshSq_le {x y z : V} (hx : x ∈ ball (0 : V) 1) (hy : y ∈ ball (0 : V) 1)
    (hz : z ∈ ball (0 : V) 1) : P.coshSq x z ≤ 4 * (P.coshSq x y * P.coshSq y z) := by
  obtain ⟨g, hg⟩ := A.transitive y hy
  rw [← A.coshSq_act g x hx z hz, ← A.coshSq_act g x hx y hy, ← A.coshSq_act g y hy z hz, hg]
  exact P.coshSq_le_four (A.act_mem g hx) (A.act_mem g hz)

include A in
theorem logCosh_comm {x z : V} (hx : x ∈ ball (0 : V) 1) (hz : z ∈ ball (0 : V) 1) :
    P.logCosh x z = P.logCosh z x := by
  rw [Pairing.logCosh, Pairing.logCosh, A.coshSq_comm hx hz]

include A in
/-- The triangle inequality, up to a constant. -/
theorem logCosh_le {x y z : V} (hx : x ∈ ball (0 : V) 1) (hy : y ∈ ball (0 : V) 1)
    (hz : z ∈ ball (0 : V) 1) :
    P.logCosh x z ≤ P.logCosh x y + P.logCosh y z + 1 := by
  have h1 := P.coshSq_pos hx hy
  have h2 := P.coshSq_pos hy hz
  have h3 := Real.log_le_log (P.coshSq_pos hx hz) (A.coshSq_le hx hy hz)
  rw [Real.log_mul four_ne_zero (mul_pos h1 h2).ne', Real.log_mul h1.ne' h2.ne'] at h3
  have h4 : Real.log 4 ≤ 2 := by
    have e : (4 : ℝ) = 2 ^ 2 := by norm_num
    rw [e, Real.log_pow]
    have := Real.log_le_sub_one_of_pos (zero_lt_two' ℝ)
    push_cast
    linarith
  simp only [Pairing.logCosh]
  linarith

theorem logCosh_act (g : G) {x z : V} (hx : x ∈ ball (0 : V) 1) (hz : z ∈ ball (0 : V) 1) :
    P.logCosh (A.act g x) (A.act g z) = P.logCosh x z := by
  rw [Pairing.logCosh, Pairing.logCosh, A.coshSq_act g x hx z hz]

theorem profile_act (g : G) {x z : V} (hx : x ∈ ball (0 : V) 1) (hz : z ∈ ball (0 : V) 1) :
    P.profile (A.act g x) (A.act g z) = P.profile x z := by
  rw [Pairing.profile, Pairing.profile, A.logCosh_act g hx hz]

/-- The chain rule for `profile` and a motion. -/
theorem fderiv_profile_comp (g : G) {x z : V} (hx : x ∈ ball (0 : V) 1)
    (hz : z ∈ ball (0 : V) 1) :
    (fderiv ℝ (fun x => P.profile x (A.act g z)) (A.act g x)).comp (fderiv ℝ (A.act g) x) =
      fderiv ℝ (fun x => P.profile x z) x := by
  have h1 : HasFDerivAt (fun x => P.profile x (A.act g z))
      (fderiv ℝ (fun x => P.profile x (A.act g z)) (A.act g x)) (A.act g x) :=
    ((P.contDiffAt_profile_left (A.act_mem g hx) (A.act_mem g hz)).differentiableAt
      (by simp)).hasFDerivAt
  have h2 := h1.comp x (A.hasFDerivAt_act g hx)
  have h3 : (fun x => P.profile x z) =ᶠ[𝓝 x] (fun x => P.profile x (A.act g z)) ∘ A.act g := by
    filter_upwards [isOpen_ball.mem_nhds hx] with y hy
    exact (A.profile_act g hy hz).symm
  exact (h2.congr_of_eventuallyEq h3).fderiv.symm

end Motions

end HyperbolicLatticeCouplings.Lib.Taut.Simplex
