/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import SmoothAsphericalDimFour.Geometry.Level

/-!
# Properties of the flow on `Θ`

The flow turns each small `w u` by `s τ u`, keeps all `τ u`, so keeps `Θ`, is a flow (`flow_add`),
keeps the mirrors and the small `g`.  Near a point it is given by one smooth formula
(`flow_eq_smooth`).
-/

@[expose] public section

open Set Metric Filter Topology
open scoped BigOperators ContDiff

noncomputable section

namespace SmoothAsphericalDimFour.Geometry

namespace PlaneData

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable [Fintype X] [DecidableEq X] (D : PlaneData E X)
variable {ε R ν t δ : ℝ}

namespace TubeSystem

variable {D} (T : D.TubeSystem ε R ν t δ) {r : ℝ}

theorem turn_add (s s' : ℝ) (v : X) (p : E) :
    T.turn r (s + s') v p = T.turn r s' v p * T.turn r s v p := by
  rw [turn, turn, turn, ← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem turn_zero (v : X) (p : E) : T.turn r 0 v p = 1 := by
  rw [turn, zero_mul, zero_mul, Complex.ofReal_zero, zero_mul, Complex.exp_zero]

/-- The flow at the tube coordinates of the simplex of its vertices. -/
theorem flow_data (hr0 : 0 < r) (hr : r ≤ T.ρ) {p : E} (hp : p ∈ D.PP ε R ν t δ) (s : ℝ) :
    T.flow r s p ∈ D.PP ε R ν t δ ∧
      T.π (D.supp r p) (T.flow r s p) = T.π (D.supp r p) p ∧
      ‖D.val (D.supp r p) (T.flow r s p)‖ ≤ T.ρ ∧
      ∀ u ∈ D.supp r p, D.w u (T.flow r s p) = T.turn r s u p * D.w u p := by
  set U := D.supp r p with hUd
  have hv := T.norm_val_supp hr p
  obtain ⟨hU, heK, heq⟩ := T.of_near hp hv
  set e := T.π U p with he
  set z' : U → ℂ := fun v => T.turn r s v.1 p * D.w v.1 p with hz'
  have hnz : ‖z'‖ ≤ T.ρ := by
    refine (pi_norm_le_iff_of_nonneg T.ρ_pos.le).2 fun v => ?_
    rw [hz']
    change ‖T.turn r s v.1 p * D.w v.1 p‖ ≤ T.ρ
    rw [norm_mul, T.norm_turn, one_mul]
    exact (D.mem_supp.1 v.2).le.trans hr
  have hf : T.flow r s p = T.H U e z' := rfl
  have hval : D.val U (T.flow r s p) = z' := by
    rw [hf, T.val_H hU, D.val_eq_zero.2 (D.mem_KS.1 heK).1.2, zero_add]
  refine ⟨hf ▸ T.H_mem_PP hU heK hnz, hf ▸ T.π_H hU heK hnz, by rw [hval]; exact hnz,
    fun u hu => congrFun hval ⟨u, hu⟩⟩

/-- **The flow turns the small `w u`, and keeps them small.** -/
theorem w_flow (hr0 : 0 < r) (hr : r ≤ T.ρ) {p : E} (hp : p ∈ D.PP ε R ν t δ) (s : ℝ) (u : X) :
    (‖D.w u (T.flow r s p)‖ ≤ T.ρ ↔ ‖D.w u p‖ ≤ T.ρ) ∧
      (‖D.w u p‖ ≤ T.ρ → D.w u (T.flow r s p) = T.turn r s u p * D.w u p) := by
  obtain ⟨hfP, hπ, hn, hw⟩ := T.flow_data hr0 hr hp s
  by_cases hu : u ∈ D.supp r p
  · have h1 : ‖D.w u (T.flow r s p)‖ = ‖D.w u p‖ := by
      rw [hw u hu, norm_mul, T.norm_turn, one_mul]
    exact ⟨by rw [h1], fun _ => hw u hu⟩
  · have h0 : D.tau r u p = 0 := D.tau_eq_zero hr0 (not_lt.1 fun h => hu (D.mem_supp.2 h))
    have a := T.far hp (T.norm_val_supp hr p) hu
    have b := T.far hfP hn hu
    rw [hπ] at b
    refine ⟨b.1.trans a.1.symm, fun hup => ?_⟩
    have h1 := (b.1.trans a.1.symm).2 hup
    rw [T.turn_of_tau_eq_zero h0, one_mul, ← b.2 h1, a.2 hup]

/-- The flow keeps all `τ u`. -/
theorem tau_flow (hr0 : 0 < r) (hr : r ≤ T.ρ) {p : E} (hp : p ∈ D.PP ε R ν t δ) (s : ℝ)
    (u : X) : D.tau r u (T.flow r s p) = D.tau r u p := by
  obtain ⟨h1, h2⟩ := T.w_flow hr0 hr hp s u
  by_cases hu : ‖D.w u p‖ ≤ T.ρ
  · refine D.tau_congr r ?_
    rw [h2 hu, norm_mul, T.norm_turn, one_mul]
  · have hu' := mt h1.1 hu
    rw [D.tau_eq_zero hr0 (hr.trans (not_le.1 hu).le),
      D.tau_eq_zero hr0 (hr.trans (not_le.1 hu').le)]

theorem supp_flow (hr0 : 0 < r) (hr : r ≤ T.ρ) {p : E} (hp : p ∈ D.PP ε R ν t δ) (s : ℝ) :
    D.supp r (T.flow r s p) = D.supp r p := by
  ext u
  have h := T.tau_flow hr0 hr hp s u
  rw [D.mem_supp, D.mem_supp]
  constructor
  · intro hu
    by_contra h'
    have h1 := D.tau_pos hr0 hu
    rw [h, D.tau_eq_zero hr0 (not_lt.1 h')] at h1
    exact lt_irrefl _ h1
  · intro hu
    by_contra h'
    have h1 := D.tau_pos hr0 hu
    rw [← h, D.tau_eq_zero hr0 (not_lt.1 h')] at h1
    exact lt_irrefl _ h1

theorem flow_mem_Theta (hr0 : 0 < r) (hr : r ≤ T.ρ) {p : E} (hp : p ∈ D.Theta ε R ν t δ r)
    (s : ℝ) : T.flow r s p ∈ D.Theta ε R ν t δ r := by
  refine ⟨(T.flow_data hr0 hr hp.1 s).1, ?_⟩
  rw [← hp.2]
  exact Finset.sum_congr rfl fun u _ => T.tau_flow hr0 hr hp.1 s u

/-- **The flow is a flow.** -/
theorem flow_add (hr0 : 0 < r) (hr : r ≤ T.ρ) {p : E} (hp : p ∈ D.PP ε R ν t δ) (s s' : ℝ) :
    T.flow r s' (T.flow r s p) = T.flow r (s + s') p := by
  obtain ⟨-, hπ, -, hw⟩ := T.flow_data hr0 hr hp s
  have hturn : ∀ v, T.turn r s' v (T.flow r s p) = T.turn r s' v p := fun v => by
    rw [turn, turn, T.tau_flow hr0 hr hp]
  conv_lhs => rw [flow]
  rw [T.supp_flow hr0 hr hp, hπ]
  conv_rhs => rw [flow]
  congr 1
  funext v
  rw [hturn, hw v.1 v.2, T.turn_add, mul_assoc]

theorem flow_zero (hr : r ≤ T.ρ) {p : E} (hp : p ∈ D.PP ε R ν t δ) : T.flow r 0 p = p := by
  obtain ⟨-, -, heq⟩ := T.of_near hp (T.norm_val_supp hr p)
  rw [flow]
  refine Eq.trans ?_ heq
  congr 1
  funext v
  rw [T.turn_zero, one_mul]
  rfl

/-- The flow keeps the small `g`. -/
theorem g_flow (hr0 : 0 < r) (hr : r ≤ T.ρ) {p : E} (hp : p ∈ D.PP ε R ν t δ) (s : ℝ)
    (q : Face (D.P1 ε R ν)) (hg : D.gfun t q p < T.ρ) :
    D.gfun t q (T.flow r s p) = D.gfun t q p := by
  obtain ⟨hfP, hπ, hn, -⟩ := T.flow_data hr0 hr hp s
  set U := D.supp r p with hU
  obtain ⟨hS, heK, heq⟩ := T.of_near hp (T.norm_val_supp hr p)
  obtain ⟨-, -, heq'⟩ := T.of_near hfP hn
  rw [hπ] at heq'
  have hne := T.near_of_mem heK
  have hA := wS_eq_of_mem heK
  have h1 := T.keep U hS _ hne hA _ (T.norm_val_supp hr p) q (Or.inr (by
    rw [show T.π U p + T.σ U (T.π U p) (D.val U p) = p from heq]
    exact hg))
  rw [show T.π U p + T.σ U (T.π U p) (D.val U p) = p from heq] at h1
  have h2 := T.keep U hS _ hne hA _ hn q (Or.inl (h1 ▸ hg))
  rw [show T.π U p + T.σ U (T.π U p) (D.val U (T.flow r s p)) = T.flow r s p from heq'] at h2
  exact h2.trans h1.symm

/-- The turns in the coordinates of the tube of `U`. -/
def flowFormula (r : ℝ) (U : Finset X) (sp : ℝ × E) : E :=
  T.H U (T.π U sp.2) fun v => T.turn r sp.1 v.1 sp.2 * D.w v.1 sp.2

theorem contDiffOn_flowFormula {U : Finset X} (hU : D.Simp U) :
    ContDiffOn ℝ ∞ (T.flowFormula r U) (univ ×ˢ T.U U) := by
  have hπ : ContDiffOn ℝ ∞ (fun sp : ℝ × E => T.π U sp.2) (univ ×ˢ T.U U) :=
    (T.smooth_π U hU).comp contDiff_snd.contDiffOn fun sp h => h.2
  have hw : ∀ v : X, ContDiff ℝ ∞ fun sp : ℝ × E => D.w v sp.2 := by
    intro v
    have e : (fun sp : ℝ × E => D.w v sp.2)
        = fun sp => (D.w v).linear.toContinuousLinearMap sp.2 + D.w v 0 := by
      funext sp
      exact congrFun (D.w v).decomp sp.2
    rw [e]
    exact ((D.w v).linear.toContinuousLinearMap.contDiff.comp contDiff_snd).add contDiff_const
  have hz : ContDiff ℝ ∞ fun sp : ℝ × E => fun v : U =>
      T.turn r sp.1 v.1 sp.2 * D.w v.1 sp.2 := by
    refine contDiff_pi.2 fun v => ContDiff.mul ?_ (hw v.1)
    have h1 : ContDiff ℝ ∞ fun sp : ℝ × E => sp.1 * D.tau r v.1 sp.2 * (2 * Real.pi) :=
      (contDiff_fst.mul ((D.contDiff_tau r v.1).comp contDiff_snd)).mul contDiff_const
    exact Complex.contDiff_exp.comp
      ((Complex.ofRealCLM.contDiff.comp h1).mul contDiff_const)
  exact hπ.add ((((T.smooth U hU).comp_contDiffOn hπ)).clm_apply hz.contDiffOn)

/-- **Near a point the flow is given by one smooth formula.** -/
theorem flow_eq_formula (hr0 : 0 < r) (hr : r < T.ρ) {p0 p : E}
    (hp : p ∈ D.PP ε R ν t δ) (U : Finset X) (hU : ‖D.val U p‖ ≤ T.ρ)
    (hsub : D.supp r p ⊆ U) (s : ℝ) : T.flow r s p = T.flowFormula r U (s, p) := by
  obtain ⟨hS, heK, heq⟩ := T.of_near hp hU
  have h := T.flow_H hr0 hr.le hS heK hU (s := s) (by rw [heq]; exact hsub)
  rw [heq] at h
  rw [h, flowFormula]
  rfl

end TubeSystem

end PlaneData

end SmoothAsphericalDimFour.Geometry
