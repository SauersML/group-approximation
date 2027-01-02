/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import SmoothAsphericalDimFour.Geometry.Bump
public import SmoothAsphericalDimFour.Geometry.Circles

/-!
# The 5-manifold `Θ` and its flow

`Θ` is the part of `P` where the sum of the `τ v = 2 ψ |w v|` is `1`.  The vertices with `τ v ≠ 0` form a
simplex.  The circle actions keep `Θ`, and so does the flow `flow s`, which turns `w v` by `s τ v`.
-/

@[expose] public section

open Set Metric
open scoped BigOperators ContDiff

noncomputable section

namespace SmoothAsphericalDimFour.Geometry

namespace PlaneData

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable [Fintype X] [DecidableEq X] (D : PlaneData E X)
variable {ε R ν t δ : ℝ}

/-- `τ v = 2 ψ (|w v|)`, where `ψ` vanishes from `r` on. -/
def tau (r : ℝ) (v : X) (p : E) : ℝ := 2 * bump r (Complex.normSq (D.w v p))

theorem tau_nonneg (r : ℝ) (v : X) (p : E) : 0 ≤ D.tau r v p :=
  mul_nonneg zero_le_two (bump_nonneg _ _)

theorem tau_eq_zero {r : ℝ} (hr : 0 < r) {v : X} {p : E} (h : r ≤ ‖D.w v p‖) :
    D.tau r v p = 0 := by
  rw [tau, bump_eq_zero hr, mul_zero]
  rw [Complex.normSq_eq_norm_sq]
  exact pow_le_pow_left₀ hr.le h 2

theorem tau_pos {r : ℝ} (hr : 0 < r) {v : X} {p : E} (h : ‖D.w v p‖ < r) : 0 < D.tau r v p := by
  refine mul_pos two_pos (Real.smoothTransition.pos_of_pos (sub_pos.2 ?_))
  rw [div_lt_one (by positivity), Complex.normSq_eq_norm_sq]
  exact pow_lt_pow_left₀ h (norm_nonneg _) two_ne_zero

theorem tau_of_w_eq_zero (r : ℝ) {v : X} {p : E} (h : D.w v p = 0) : D.tau r v p = 2 := by
  rw [tau, h, map_zero, bump_zero, mul_one]

theorem tau_congr (r : ℝ) {v : X} {p q : E} (h : ‖D.w v p‖ = ‖D.w v q‖) :
    D.tau r v p = D.tau r v q := by
  rw [tau, tau, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, h]

theorem contDiff_tau (r : ℝ) (v : X) : ContDiff ℝ ∞ (D.tau r v) := by
  have hw : ContDiff ℝ ∞ fun p => D.w v p := by
    have e : (fun p => D.w v p)
        = fun p => (D.w v).linear.toContinuousLinearMap p + D.w v 0 := by
      funext p
      exact congrFun (D.w v).decomp p
    rw [e]
    exact (D.w v).linear.toContinuousLinearMap.contDiff.add contDiff_const
  have hn : ContDiff ℝ ∞ fun p => Complex.normSq (D.w v p) := by
    simp only [Complex.normSq_apply]
    exact ((Complex.reCLM.contDiff.comp hw).mul (Complex.reCLM.contDiff.comp hw)).add
      ((Complex.imCLM.contDiff.comp hw).mul (Complex.imCLM.contDiff.comp hw))
  exact contDiff_const.mul ((contDiff_bump r).comp hn)

/-- The vertices with `τ v ≠ 0`. -/
def supp (r : ℝ) (p : E) : Finset X := Finset.univ.filter fun v => ‖D.w v p‖ < r

theorem mem_supp {r : ℝ} {p : E} {v : X} : v ∈ D.supp r p ↔ ‖D.w v p‖ < r := by
  simp [supp]

variable (ε R ν t δ) in
/-- The manifold `Θ`. -/
def Theta (r : ℝ) : Set E := {p | p ∈ D.PP ε R ν t δ ∧ ∑ v, D.tau r v p = 1}

theorem isCompact_Theta (hc : IsCompact (poly (D.P1 ε R ν))) (r : ℝ) :
    IsCompact (D.Theta ε R ν t δ r) :=
  (D.isCompact_PP hc).inter_right
    (isClosed_eq (continuous_finsetSum _ fun v _ => (D.contDiff_tau r v).continuous)
      continuous_const)

theorem w_ne_zero_of_mem {r : ℝ} {p : E} (hp : p ∈ D.Theta ε R ν t δ r) (v : X) :
    D.w v p ≠ 0 := by
  intro h
  have h1 := Finset.single_le_sum (f := fun u => D.tau r u p) (fun u _ => D.tau_nonneg r u p)
    (Finset.mem_univ v)
  rw [hp.2, D.tau_of_w_eq_zero r h] at h1
  norm_num at h1

theorem supp_nonempty {r : ℝ} (hr : 0 < r) {p : E} (hp : p ∈ D.Theta ε R ν t δ r) :
    (D.supp r p).Nonempty := by
  by_contra h
  rw [Finset.not_nonempty_iff_eq_empty] at h
  have h1 : ∑ v, D.tau r v p = 0 := Finset.sum_eq_zero fun v _ => D.tau_eq_zero hr (by
    by_contra h2
    have : v ∈ D.supp r p := D.mem_supp.2 (not_le.1 h2)
    rw [h] at this
    exact Finset.notMem_empty v this)
  rw [hp.2] at h1
  exact one_ne_zero h1

namespace TubeSystem

variable {D} (T : D.TubeSystem ε R ν t δ) {r : ℝ}

theorem norm_val_supp (hr : r ≤ T.ρ) (p : E) : ‖D.val (D.supp r p) p‖ ≤ T.ρ :=
  (D.norm_val_le T.ρ_pos.le).2 fun _ hv => (D.mem_supp.1 hv).le.trans hr

/-- The vertices with `τ v ≠ 0` form a simplex. -/
theorem simp_supp (hr : r ≤ T.ρ) {p : E} (hp : p ∈ D.PP ε R ν t δ) : D.Simp (D.supp r p) :=
  (T.of_near hp (T.norm_val_supp hr p)).1

/-- The circle of `v` keeps all `τ u`. -/
theorem tau_rot (hr0 : 0 < r) (hr : r ≤ T.ρ) {v u : X} {p : E} (hp : p ∈ D.PP ε R ν t δ)
    (h : ‖D.w v p‖ ≤ T.ρ) {c : ℂ} (hc : ‖c‖ = 1) :
    D.tau r u (T.rot v c p) = D.tau r u p := by
  by_cases huv : u = v
  · subst huv
    refine D.tau_congr r ?_
    rw [T.w_rot hp h, norm_mul, hc, one_mul]
  obtain ⟨h1, h2⟩ := T.w_rot_of_ne hp h hc huv
  by_cases hu : ‖D.w u p‖ ≤ T.ρ
  · rw [tau, tau, h2 hu]
  · have hu' := mt h1.1 hu
    rw [D.tau_eq_zero hr0 (hr.trans (not_le.1 hu).le),
      D.tau_eq_zero hr0 (hr.trans (not_le.1 hu').le)]

theorem rot_mem_Theta (hr0 : 0 < r) (hr : r ≤ T.ρ) {v : X} {p : E}
    (hp : p ∈ D.Theta ε R ν t δ r) (h : ‖D.w v p‖ ≤ T.ρ) {c : ℂ} (hc : ‖c‖ = 1) :
    T.rot v c p ∈ D.Theta ε R ν t δ r := by
  refine ⟨T.rot_mem hp.1 h hc, ?_⟩
  rw [← hp.2]
  exact Finset.sum_congr rfl fun u _ => T.tau_rot hr0 hr hp.1 h hc

/-- The turn of `v` after the time `s`. -/
def turn (_T : D.TubeSystem ε R ν t δ) (r s : ℝ) (v : X) (p : E) : ℂ :=
  Complex.exp ((s * D.tau r v p * (2 * Real.pi) : ℝ) * Complex.I)

theorem norm_turn (s : ℝ) (v : X) (p : E) : ‖T.turn r s v p‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

theorem turn_of_tau_eq_zero {s : ℝ} {v : X} {p : E} (h : D.tau r v p = 0) :
    T.turn r s v p = 1 := by
  rw [turn, h, mul_zero, zero_mul, Complex.ofReal_zero, zero_mul, Complex.exp_zero]

/-- The flow. -/
def flow (r s : ℝ) (p : E) : E :=
  T.H (D.supp r p) (T.π (D.supp r p) p) fun v => T.turn r s v.1 p * D.w v.1 p

/-- The flow in the coordinates of the tube of any simplex that contains the vertices of `p`. -/
theorem flow_H (hr0 : 0 < r) (hr : r ≤ T.ρ) {U : Finset X} (hU : D.Simp U) {e : E}
    (he : e ∈ D.KS ε R ν t δ U) {z : U → ℂ} (hz : ‖z‖ ≤ T.ρ)
    (hsub : D.supp r (T.H U e z) ⊆ U) (s : ℝ) :
    T.flow r s (T.H U e z) = T.H U e fun u => T.turn r s u.1 (T.H U e z) * z u := by
  set p := T.H U e z with hp
  set S := D.supp r p with hS
  obtain ⟨-, h2, h3, h4⟩ := T.split hsub hU he hz
  have hval : ∀ u : U, D.w u.1 p = z u := by
    intro u
    have h5 := congrFun (T.val_H hU e z) u
    rw [D.val_eq_zero.2 (D.mem_KS.1 he).1.2, zero_add] at h5
    exact h5
  set y : S → ℂ := fun v => T.turn r s v.1 p * D.w v.1 p with hy
  have e1 : (z - ext S U (res hsub z)) + ext S U y
      = fun u : U => T.turn r s u.1 p * z u := by
    funext u
    by_cases hu : u.1 ∈ S
    · have h5 : ∀ x : S → ℂ, ext S U x u = x ⟨u.1, hu⟩ := fun x => by
        simp only [ext, ContinuousLinearMap.coe_pi', hu, dif_pos]
        rfl
      rw [Pi.add_apply, Pi.sub_apply, h5, h5]
      change z u - z u + T.turn r s u.1 p * D.w u.1 p = _
      rw [sub_self, zero_add, hval]
    · have h5 : ∀ x : S → ℂ, ext S U x u = 0 := fun x => by simp [ext, hu]
      have h6 : D.tau r u.1 p = 0 :=
        D.tau_eq_zero hr0 (not_lt.1 fun h => hu (D.mem_supp.2 h))
      rw [Pi.add_apply, Pi.sub_apply, h5, h5, sub_zero, add_zero,
        T.turn_of_tau_eq_zero h6, one_mul]
  rw [flow, ← hS, h2]
  change T.H S (T.H U e (z - ext S U (res hsub z))) y = _
  rw [H, h4, H, ← e1, H]
  change e + T.σ U e _ + T.σ U e _ = e + T.σ U e _
  rw [add_assoc, ← map_add]
  rfl

end TubeSystem

end PlaneData

end SmoothAsphericalDimFour.Geometry
