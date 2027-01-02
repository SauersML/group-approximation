/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import SmoothAsphericalDimFour.Geometry.Dir
public import SmoothAsphericalDimFour.Geometry.Flow

/-!
# The map `h` on `Θ` (`lem:h`)

`mul m p` multiplies the small `w v` of `p` by the numbers `m v`.  `hat u p` is the value of `w u`
after all other tubes are squeezed.  `height` is `h = Λ + ∑ dir (hat u)`; along the flow it grows
with speed `1` (`height_flow`).
-/

@[expose] public section

open Set Metric Filter Topology
open scoped BigOperators ContDiff Real

noncomputable section

namespace SmoothAsphericalDimFour.Geometry

namespace PlaneData

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable [Fintype X] [DecidableEq X] (D : PlaneData E X)
variable {ε R ν t δ : ℝ}

namespace TubeSystem

variable {D} (T : D.TubeSystem ε R ν t δ) {r : ℝ}

/-- Multiply the `w v` with `‖w v‖ < r` by `m v`. -/
def mul (r : ℝ) (m : X → ℂ) (p : E) : E :=
  T.H (D.supp r p) (T.π (D.supp r p) p) fun v => m v.1 * D.w v.1 p

/-- `mul` in the coordinates of the tube of any simplex that contains the small vertices. -/
theorem mul_H (hr : r ≤ T.ρ) {m : X → ℂ} {U : Finset X} (hU : D.Simp U) {e : E}
    (he : e ∈ D.KS ε R ν t δ U) {z : U → ℂ} (hz : ‖z‖ ≤ T.ρ)
    (hsub : D.supp r (T.H U e z) ⊆ U) (hm : ∀ v ∉ D.supp r (T.H U e z), m v = 1) :
    T.mul r m (T.H U e z) = T.H U e fun u => m u.1 * z u := by
  set p := T.H U e z with hp
  set S := D.supp r p with hS
  obtain ⟨-, h2, h3, h4⟩ := T.split hsub hU he hz
  have hval : ∀ u : U, D.w u.1 p = z u := by
    intro u
    have h5 := congrFun (T.val_H hU e z) u
    rw [D.val_eq_zero.2 (D.mem_KS.1 he).1.2, zero_add] at h5
    exact h5
  set y : S → ℂ := fun v => m v.1 * D.w v.1 p with hy
  have e1 : (z - ext S U (res hsub z)) + ext S U y = fun u : U => m u.1 * z u := by
    funext u
    by_cases hu : u.1 ∈ S
    · have h5 : ∀ x : S → ℂ, ext S U x u = x ⟨u.1, hu⟩ := fun x => by
        simp only [ext, ContinuousLinearMap.coe_pi', hu, dif_pos]
        rfl
      rw [Pi.add_apply, Pi.sub_apply, h5, h5]
      change z u - z u + m u.1 * D.w u.1 p = _
      rw [sub_self, zero_add, hval]
    · have h5 : ∀ x : S → ℂ, ext S U x u = 0 := fun x => by simp [ext, hu]
      rw [Pi.add_apply, Pi.sub_apply, h5, h5, sub_zero, add_zero, hm u.1 hu, one_mul]
  rw [mul, ← hS, h2]
  change T.H S (T.H U e (z - ext S U (res hsub z))) y = _
  rw [H, h4, H, ← e1, H]
  change e + T.σ U e _ + T.σ U e _ = e + T.σ U e _
  rw [add_assoc, ← map_add] <;> rfl

/-- The multiplier that squeezes all tubes but the one of `u`. -/
def squeeze (_T : D.TubeSystem ε R ν t δ) (r : ℝ) (u : X) (p : E) (v : X) : ℂ :=
  if v = u then 1 else ((1 - chi r (D.w v p) : ℝ) : ℂ)

theorem norm_squeeze_le (u : X) (p : E) (v : X) : ‖T.squeeze r u p v‖ ≤ 1 := by
  unfold squeeze
  split_ifs
  · rw [norm_one]
  · rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
    have h0 : 0 ≤ chi r (D.w v p) := Real.smoothTransition.nonneg _
    have h1 : chi r (D.w v p) ≤ 1 := Real.smoothTransition.le_one _
    constructor <;> linarith

theorem squeeze_of_not_mem (hr0 : 0 < r) {u : X} {p : E} {v : X} (hv : v ∉ D.supp (2 * r) p) :
    T.squeeze r u p v = 1 := by
  unfold squeeze
  split_ifs
  · rfl
  · rw [chi_eq_zero hr0 (not_lt.1 fun h => hv (D.mem_supp.2 h)), sub_zero, Complex.ofReal_one]

/-- The point of `p` with all tubes but the one of `u` squeezed. -/
def sqz (r : ℝ) (u : X) (p : E) : E := T.mul (2 * r) (T.squeeze r u p) p

/-- `w u` after all other tubes are squeezed. -/
def hat (r : ℝ) (u : X) (p : E) : ℂ := D.w u (T.sqz r u p)

/-- `sqz` in the coordinates of a tube. -/
theorem sqz_H (hr0 : 0 < r) (hr : 2 * r ≤ T.ρ) {u : X} {U : Finset X} (hU : D.Simp U) {e : E}
    (he : e ∈ D.KS ε R ν t δ U) {z : U → ℂ} (hz : ‖z‖ ≤ T.ρ)
    (hsub : D.supp (2 * r) (T.H U e z) ⊆ U) :
    T.sqz r u (T.H U e z) = T.H U e fun v => T.squeeze r u (T.H U e z) v.1 * z v :=
  T.mul_H hr hU he hz hsub fun _ hv => T.squeeze_of_not_mem hr0 hv

/-- Where `w u` is small the squeezing does not change it. -/
theorem hat_of_small (hr0 : 0 < r) (hr : 2 * r ≤ T.ρ) {u : X} {p : E}
    (hp : p ∈ D.PP ε R ν t δ) (hu : ‖D.w u p‖ ≤ T.ρ) : T.hat r u p = D.w u p := by
  set U := insert u (D.supp (2 * r) p) with hUd
  have hv : ‖D.val U p‖ ≤ T.ρ := (D.norm_val_le T.ρ_pos.le).2 fun v hv => by
    rcases Finset.mem_insert.1 hv with rfl | hv
    · exact hu
    · exact (D.mem_supp.1 hv).le.trans hr
  obtain ⟨hU, heK, heq⟩ := T.of_near hp hv
  have hsub : D.supp (2 * r) (T.H U (T.π U p) (D.val U p)) ⊆ U := by
    rw [heq]
    exact Finset.subset_insert _ _
  have h := T.sqz_H hr0 hr (u := u) hU heK hv hsub
  rw [heq] at h
  have hum : u ∈ U := Finset.mem_insert_self _ _
  have h2 := congrFun (T.val_H hU (T.π U p) fun v => T.squeeze r u p v.1 * D.val U p v) ⟨u, hum⟩
  rw [D.val_eq_zero.2 (D.mem_KS.1 heK).1.2, zero_add, ← h] at h2
  have h3 : T.squeeze r u p u = 1 := by rw [squeeze, if_pos rfl]
  change T.hat r u p = T.squeeze r u p u * D.w u p at h2
  rwa [h3, one_mul] at h2

/-- Where `w u` is not small, `hat u` is not small. -/
theorem lt_norm_hat (hr0 : 0 < r) (hr : 2 * r ≤ T.ρ) {u : X} {p : E}
    (hp : p ∈ D.PP ε R ν t δ) (hu : T.ρ < ‖D.w u p‖) : T.ρ < ‖T.hat r u p‖ := by
  set S := D.supp (2 * r) p with hSd
  have hv := T.norm_val_supp hr p
  obtain ⟨hS, heK, heq⟩ := T.of_near hp hv
  have huS : u ∉ S := fun h => absurd ((D.mem_supp.1 h).le.trans hr) (not_le.2 hu)
  set y : S → ℂ := fun v => T.squeeze r u p v.1 * D.w v.1 p with hy
  have hyn : ‖y‖ ≤ T.ρ := by
    refine (pi_norm_le_iff_of_nonneg T.ρ_pos.le).2 fun v => ?_
    rw [hy]
    change ‖T.squeeze r u p v.1 * D.w v.1 p‖ ≤ T.ρ
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (T.norm_squeeze_le u p v.1)).trans
      ((D.mem_supp.1 v.2).le.trans hr)
  have hsqz : T.sqz r u p = T.H S (T.π S p) y := rfl
  have hqP : T.sqz r u p ∈ D.PP ε R ν t δ := hsqz ▸ T.H_mem_PP hS heK hyn
  have hπ : T.π S (T.sqz r u p) = T.π S p := hsqz ▸ T.π_H hS heK hyn
  have hqv : ‖D.val S (T.sqz r u p)‖ ≤ T.ρ := by
    rw [hsqz, T.val_H hS, D.val_eq_zero.2 (D.mem_KS.1 heK).1.2, zero_add]
    exact hyn
  have a := T.far hp hv huS
  have b := T.far hqP hqv huS
  rw [hπ] at b
  exact not_le.1 fun h => absurd (a.1.2 (b.1.1 h)) (not_le.2 hu)

theorem hat_ne_zero (hr0 : 0 < r) (hr : 2 * r ≤ T.ρ) {u : X} {p : E}
    (hp : p ∈ D.Theta ε R ν t δ r) : T.hat r u p ≠ 0 := by
  by_cases hu : ‖D.w u p‖ ≤ T.ρ
  · rw [T.hat_of_small hr0 hr hp.1 hu]
    exact D.w_ne_zero_of_mem hp u
  · intro h
    have := T.lt_norm_hat hr0 hr hp.1 (not_le.1 hu)
    rw [h, norm_zero] at this
    exact absurd this (not_lt.2 T.ρ_pos.le)

/-- **Along the flow `hat u` turns with `τ u`.** -/
theorem hat_flow (hr0 : 0 < r) (hr : 2 * r ≤ T.ρ) {u : X} {p : E}
    (hp : p ∈ D.PP ε R ν t δ) (s : ℝ) :
    T.hat r u (T.flow r s p) = T.turn r s u p * T.hat r u p := by
  have hr' : r ≤ T.ρ := by linarith
  have hfP := (T.flow_data hr0 hr' hp s).1
  by_cases hu : ‖D.w u p‖ ≤ T.ρ
  · obtain ⟨h1, h2⟩ := T.w_flow hr0 hr' hp s u
    rw [T.hat_of_small hr0 hr hfP (h1.2 hu), T.hat_of_small hr0 hr hp hu, h2 hu]
  have h0 : D.tau r u p = 0 := D.tau_eq_zero hr0 (hr'.trans (not_le.1 hu).le)
  rw [T.turn_of_tau_eq_zero h0, one_mul]
  unfold hat
  -- the norms of the `w v` with `‖w v‖ < 2 r` are kept, and the squeezing kills the turned ones
  set S := D.supp (2 * r) p with hSd
  have hv := T.norm_val_supp hr p
  obtain ⟨hS, heK, heq⟩ := T.of_near hp hv
  obtain ⟨h1f, -⟩ := T.w_flow hr0 hr' hp s u
  set c : X → ℂ := fun v => T.turn r s v p with hc
  have hnorm : ∀ v ∈ S, ‖D.w v (T.flow r s p)‖ = ‖D.w v p‖ := by
    intro v hv
    have h := (T.w_flow hr0 hr' hp s v).2 ((D.mem_supp.1 hv).le.trans hr)
    rw [h, norm_mul, T.norm_turn, one_mul]
  have hflow : T.flow r s p = T.H S (T.π S p) fun v => c v.1 * D.w v.1 p := by
    have h := T.mul_H (m := c) hr' hS heK hv (by
      rw [heq]
      intro v hv
      exact D.mem_supp.2 ((D.mem_supp.1 hv).trans_le (by linarith))) (fun v hv => by
      rw [heq] at hv
      exact T.turn_of_tau_eq_zero (D.tau_eq_zero hr0 (not_lt.1 fun h => hv (D.mem_supp.2 h))))
    rw [heq] at h
    exact h
  have hzn : ‖fun v : S => c v.1 * D.w v.1 p‖ ≤ T.ρ := by
    refine (pi_norm_le_iff_of_nonneg T.ρ_pos.le).2 fun v => ?_
    rw [norm_mul, hc, T.norm_turn, one_mul]
    exact (D.mem_supp.1 v.2).le.trans hr
  have hsupp : D.supp (2 * r) (T.flow r s p) = S := by
    ext v
    rw [D.mem_supp]
    by_cases hvS : v ∈ S
    · rw [hnorm v hvS, ← D.mem_supp]
    · refine iff_of_false (fun h => hvS ?_) hvS
      have hvρ : ‖D.w v p‖ ≤ T.ρ := (T.w_flow hr0 hr' hp s v).1.1 (h.le.trans hr)
      have h2 := (T.w_flow hr0 hr' hp s v).2 hvρ
      rw [h2, norm_mul, T.norm_turn, one_mul] at h
      exact D.mem_supp.2 h
  have hsq : ∀ v : S, T.squeeze r u (T.flow r s p) v.1 * (c v.1 * D.w v.1 p)
      = T.squeeze r u p v.1 * D.w v.1 p := by
    intro v
    have hn := hnorm v.1 v.2
    have hchi : chi r (D.w v.1 (T.flow r s p)) = chi r (D.w v.1 p) := by
      rw [chi, chi, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, hn]
    have hvu : v.1 ≠ u := fun h => hu (h ▸ (D.mem_supp.1 v.2).le.trans hr)
    unfold squeeze
    rw [if_neg hvu, if_neg hvu, hchi]
    by_cases hvr : ‖D.w v.1 p‖ ≤ r
    · rw [chi_eq_one hr0 hvr, sub_self, Complex.ofReal_zero, zero_mul, zero_mul]
    · have : c v.1 = 1 :=
        T.turn_of_tau_eq_zero (D.tau_eq_zero hr0 (not_le.1 hvr).le)
      rw [this, one_mul]
  have e : T.sqz r u (T.flow r s p) = T.sqz r u p := by
    have h := T.sqz_H hr0 hr (u := u) hS heK hzn (by rw [← hflow, hsupp])
    rw [← hflow] at h
    rw [h]
    change _ = T.H S (T.π S p) fun v => T.squeeze r u p v.1 * D.w v.1 p
    congr 1
    funext v
    exact hsq v
  rw [e]

/-- The part of `h` from the group of `L`: `∑ τ u * n v₀ u`, for a vertex `v₀` near `p`. -/
def lam (_T : D.TubeSystem ε R ν t δ) (r : ℝ) (n : X → X → ℤ) (p : E) :
    AddCircle (1 : ℝ) :=
  if h : (D.supp r p).Nonempty then
    ((∑ u, D.tau r u p * n h.choose u : ℝ) : AddCircle (1 : ℝ))
  else 0

/-- `lam` does not depend on the vertex. -/
theorem lam_eq (hr0 : 0 < r) (hr : r ≤ T.ρ) {n : X → X → ℤ}
    (hn : ∀ a b c, D.Simp {a, b, c} → n a c = n a b + n b c) {p : E}
    (hp : p ∈ D.Theta ε R ν t δ r) {v : X} (hv : ‖D.w v p‖ < r) :
    T.lam r n p = ((∑ u, D.tau r u p * n v u : ℝ) : AddCircle (1 : ℝ)) := by
  have hne := D.supp_nonempty hr0 hp
  rw [lam, dif_pos hne]
  set v' := hne.choose with hv'
  have hv'm : v' ∈ D.supp r p := hne.choose_spec
  have hS := T.simp_supp hr hp.1
  have key : ∑ u, D.tau r u p * n v' u = (∑ u, D.tau r u p * n v u) + n v' v := by
    have h1 : ∀ u, D.tau r u p * n v' u = D.tau r u p * n v u + D.tau r u p * n v' v := by
      intro u
      by_cases hu : u ∈ D.supp r p
      · have hsub : ({v', v, u} : Finset X) ⊆ D.supp r p := by
          intro a ha
          simp only [Finset.mem_insert, Finset.mem_singleton] at ha
          rcases ha with rfl | rfl | rfl
          · exact hv'm
          · exact D.mem_supp.2 hv
          · exact hu
        rw [hn v' v u (D.mono _ _ hsub hS)]
        push_cast
        ring
      · rw [D.tau_eq_zero hr0 (not_lt.1 fun h => hu (D.mem_supp.2 h)), zero_mul, zero_mul,
          zero_mul, add_zero]
    rw [Finset.sum_congr rfl fun u _ => h1 u, Finset.sum_add_distrib, ← Finset.sum_mul, hp.2,
      one_mul]
  have h0 : (((n v' v : ℤ) : ℝ) : AddCircle (1 : ℝ)) = 0 :=
    (AddCircle.coe_eq_zero_iff 1).2 ⟨n v' v, by simp⟩
  rw [key, AddCircle.coe_add, h0, add_zero]

/-- **The map `h`.** -/
def height (r : ℝ) (n : X → X → ℤ) (p : E) : AddCircle (1 : ℝ) :=
  T.lam r n p + ∑ u, dir r (T.hat r u p)

/-- **`h` grows along the flow with speed one.** -/
theorem height_flow (hr0 : 0 < r) (hr : 2 * r ≤ T.ρ) {n : X → X → ℤ} {p : E}
    (hp : p ∈ D.Theta ε R ν t δ r) (s : ℝ) :
    T.height r n (T.flow r s p) = T.height r n p + (s : AddCircle (1 : ℝ)) := by
  have hr' : r ≤ T.ρ := by linarith
  have hlam : T.lam r n (T.flow r s p) = T.lam r n p := by
    unfold lam
    simp only [T.supp_flow hr0 hr' hp.1, T.tau_flow hr0 hr' hp.1]
  have hdir : ∀ u, dir r (T.hat r u (T.flow r s p))
      = dir r (T.hat r u p) + ((s * D.tau r u p : ℝ) : AddCircle (1 : ℝ)) := by
    intro u
    rw [T.hat_flow hr0 hr hp.1]
    by_cases hu : ‖D.w u p‖ < r
    · have huρ : ‖D.w u p‖ ≤ T.ρ := hu.le.trans hr'
      rw [T.hat_of_small hr0 hr hp.1 huρ, turn]
      exact dir_turn hr0 (D.w_ne_zero_of_mem hp u) hu.le _
    · have h0 : D.tau r u p = 0 := D.tau_eq_zero hr0 (not_lt.1 hu)
      rw [T.turn_of_tau_eq_zero h0, one_mul, h0, mul_zero, AddCircle.coe_zero, add_zero]
  have hsum : ∑ u, ((s * D.tau r u p : ℝ) : AddCircle (1 : ℝ)) = (s : AddCircle (1 : ℝ)) := by
    have h := map_sum (QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ)))
      (fun u => s * D.tau r u p) Finset.univ
    rw [← Finset.mul_sum, hp.2, mul_one] at h
    exact h.symm
  rw [height, height, hlam, Finset.sum_congr rfl fun u _ => hdir u, Finset.sum_add_distrib,
    hsum, add_assoc]

/-- **`h` is smooth on `Θ`**: near each point of `Θ` there is a smooth lift, for the points of
`Θ`. -/
theorem height_smooth (hr0 : 0 < r) (hr : 8 * r ≤ T.ρ) {n : X → X → ℤ}
    (hn : ∀ a b c, D.Simp {a, b, c} → n a c = n a b + n b c) {p₀ : E}
    (hp₀ : p₀ ∈ D.Theta ε R ν t δ r) :
    ∃ f : E → ℝ, (∀ᶠ p in 𝓝 p₀, ContDiffAt ℝ ∞ f p) ∧ ∀ᶠ p in 𝓝 p₀, p ∈ D.Theta ε R ν t δ r →
      T.height r n p = (f p : AddCircle (1 : ℝ)) := by
  classical
  have hρ := T.ρ_pos
  have hr2 : 2 * r ≤ T.ρ := by linarith
  have hr1 : r ≤ T.ρ := by linarith
  obtain ⟨v, hv⟩ := D.supp_nonempty hr0 hp₀
  have hvr : ‖D.w v p₀‖ < r := D.mem_supp.1 hv
  set U := D.supp (T.ρ / 2) p₀ with hUd
  have hwc : ∀ u, Continuous fun p => ‖D.w u p‖ := fun u =>
    (D.w u).continuous_of_finiteDimensional.norm
  have hv0 : ‖D.val U p₀‖ ≤ T.ρ :=
    (D.norm_val_le hρ.le).2 fun u hu => (D.mem_supp.1 hu).le.trans (by linarith)
  obtain ⟨hU, heK, heq⟩ := T.of_near hp₀.1 hv0
  have hp₀U : p₀ ∈ T.U U := by
    have h := (T.image U p₀ hp₀.1 (by rwa [D.wS_sub_aS_eq])).2.1
    exact h
  set g : E → ℝ × E := fun p => (0, p) with hg
  -- the smooth squeezed points
  set z : X → E → U → ℂ := fun u p v => T.squeeze r u p v.1 * D.w v.1 p with hz
  set Q : X → E → E := fun u p => T.H U (T.π U p) (z u p) with hQ
  have hw : ∀ a : X, ContDiff ℝ ∞ fun p : E => D.w a p := by
    intro a
    have e : (fun p : E => D.w a p)
        = fun p => (D.w a).linear.toContinuousLinearMap p + D.w a 0 := by
      funext p
      exact congrFun (D.w a).decomp p
    rw [e]
    exact (D.w a).linear.toContinuousLinearMap.contDiff.add contDiff_const
  have hzs : ∀ u, ContDiff ℝ ∞ (z u) := by
    intro u
    refine contDiff_pi.2 fun a => ContDiff.mul ?_ (hw a.1)
    unfold squeeze
    by_cases h : a.1 = u
    · simp only [if_pos h]
      exact contDiff_const
    · simp only [if_neg h]
      exact Complex.ofRealCLM.contDiff.comp
        (contDiff_const.sub ((contDiff_chi r).comp (hw a.1)))
  have hQs' : ∀ u, ∀ p ∈ T.U U, ContDiffAt ℝ ∞ (Q u) p := by
    intro u p hp
    have hπ : ContDiffAt ℝ ∞ (T.π U) p :=
      (T.smooth_π U hU).contDiffAt ((T.isOpen U).mem_nhds hp)
    exact hπ.add ((((T.smooth U hU).contDiffAt).comp p hπ).clm_apply (hzs u).contDiffAt)
  have hQs : ∀ u, ContDiffAt ℝ ∞ (Q u) p₀ := fun u => hQs' u p₀ hp₀U
  have near : ∀ᶠ p in 𝓝 p₀, (∀ a ∈ U, ‖D.w a p‖ ≤ T.ρ) ∧
      (∀ a ∉ U, 2 * r < ‖D.w a p‖) ∧ ‖D.w v p‖ < r := by
    refine Filter.Eventually.and ?_ (Filter.Eventually.and ?_ ?_)
    · refine (eventually_all_finset U).2 fun a ha => ?_
      have h : ‖D.w a p₀‖ < T.ρ := (D.mem_supp.1 ha).trans (by linarith)
      exact ((hwc a).tendsto p₀ |>.eventually_lt_const h).mono fun _ h => h.le
    · refine eventually_all.2 fun a => ?_
      by_cases ha : a ∈ U
      · exact Eventually.of_forall fun _ h => absurd ha h
      have h : 2 * r < ‖D.w a p₀‖ := by
        have : T.ρ / 2 ≤ ‖D.w a p₀‖ := not_lt.1 fun h => ha (D.mem_supp.2 h)
        linarith
      exact ((hwc a).tendsto p₀ |>.eventually_const_lt h).mono fun _ h _ => h
    · exact (hwc v).tendsto p₀ |>.eventually_lt_const hvr
  have hQ_eq : ∀ p ∈ D.Theta ε R ν t δ r, (∀ a ∈ U, ‖D.w a p‖ ≤ T.ρ) →
      (∀ a ∉ U, 2 * r < ‖D.w a p‖) → ∀ u, T.hat r u p = D.w u (Q u p) := by
    intro p hp h1 h2 u
    have hvp : ‖D.val U p‖ ≤ T.ρ := (D.norm_val_le hρ.le).2 h1
    obtain ⟨-, heKp, heqp⟩ := T.of_near hp.1 hvp
    have hsub : D.supp (2 * r) (T.H U (T.π U p) (D.val U p)) ⊆ U := by
      rw [heqp]
      intro a ha
      by_contra h
      exact absurd (D.mem_supp.1 ha) (not_lt.2 (h2 a h).le)
    have h := T.sqz_H hr0 hr2 (u := u) hU heKp hvp hsub
    rw [heqp] at h
    rw [hat, h]
    rfl
  have hne0 : ∀ u, D.w u (Q u p₀) ≠ 0 := by
    intro u
    obtain ⟨h1, h2, -⟩ := near.self_of_nhds
    rw [← hQ_eq p₀ hp₀ h1 h2 u]
    exact T.hat_ne_zero hr0 hr2 hp₀
  have hd : ∀ u, ∃ f : ℂ → ℝ, (∀ᶠ w in 𝓝 (D.w u (Q u p₀)), ContDiffAt ℝ ∞ f w) ∧
      ∀ᶠ w in 𝓝 (D.w u (Q u p₀)), dir r w = (f w : AddCircle (1 : ℝ)) :=
    fun u => dir_smooth r (hne0 u)
  choose f hf hfe using hd
  refine ⟨fun p => (∑ u, D.tau r u p * n v u) + ∑ u, f u (D.w u (Q u p)), ?_, ?_⟩
  · have hc : ∀ u, ContinuousAt (fun p => D.w u (Q u p)) p₀ := fun u =>
      (hw u).continuous.continuousAt.comp (hQs u).continuousAt
    have h1 : ∀ᶠ p in 𝓝 p₀, ∀ u, ContDiffAt ℝ ∞ (f u) (D.w u (Q u p)) :=
      eventually_all.2 fun u => (hc u).tendsto.eventually (hf u)
    filter_upwards [h1, (T.isOpen U).eventually_mem hp₀U] with p h1 h2
    refine ContDiffAt.add (ContDiffAt.sum fun u _ => ?_) (ContDiffAt.sum fun u _ => ?_)
    · exact (D.contDiff_tau r u).contDiffAt.mul contDiffAt_const
    · exact (h1 u).comp p ((hw u).contDiffAt.comp p (hQs' u p h2))
  · have hev : ∀ᶠ p in 𝓝 p₀, ∀ u,
        dir r (D.w u (Q u p)) = (f u (D.w u (Q u p)) : AddCircle (1 : ℝ)) := by
      refine eventually_all.2 fun u => ?_
      have hc : ContinuousAt (fun p => D.w u (Q u p)) p₀ :=
        (hw u).continuous.continuousAt.comp (hQs u).continuousAt
      exact hc.tendsto.eventually (hfe u)
    filter_upwards [near, hev] with p ⟨h1, h2, h3⟩ hev hp
    rw [height, T.lam_eq hr0 hr1 hn hp h3, AddCircle.coe_add]
    congr 1
    have hs := map_sum (QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ)))
      (fun u => f u (D.w u (Q u p))) Finset.univ
    refine Eq.trans ?_ hs.symm
    exact Finset.sum_congr rfl fun u _ => by rw [hQ_eq p hp h1 h2 u, hev u]; rfl

end TubeSystem

end PlaneData

end SmoothAsphericalDimFour.Geometry
