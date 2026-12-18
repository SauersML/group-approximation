/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HyperbolicLatticeCouplings.Taut.Simplex.Motions
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# The weighted sum of the functions `profile`

For finitely many points `z i` of the ball with weights `w i ≥ 0`, one of them positive, the sum
`energy x = ∑ w i * profile x (z i)` has a smallest value in the ball (`exists_isMin`), only one
critical point (`eq_of_force_eq_zero`), and there its second derivative is invertible
(`isInvertible_fderiv_force`). So the critical point depends smoothly on the points and on
parameters in the weights (`exists_local_solution`).
-/

set_option autoImplicit false

@[expose] public section

open Metric Set Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace HyperbolicLatticeCouplings.Lib.Taut.Simplex

variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]

section Definitions

variable (P : Pairing V W) {ι : Type*} (I : Finset ι) (w : ι → ℝ) (z : ι → V)

/-- The weighted sum of the functions `profile`. -/
noncomputable def energy (x : V) : ℝ := ∑ i ∈ I, w i * P.profile x (z i)

/-- The derivative of `energy`. -/
noncomputable def force (x : V) : V →L[ℝ] ℝ :=
  ∑ i ∈ I, w i • fderiv ℝ (fun x => P.profile x (z i)) x

/-- The second derivative of `energy` at the centre. -/
noncomputable def stiffness : V →L[ℝ] V →L[ℝ] ℝ := ∑ i ∈ I, w i • P.second (z i)

end Definitions

variable {P : Pairing V W} {ι : Type*} {I : Finset ι} {w : ι → ℝ} {z : ι → V}

theorem force_apply (x v : V) :
    force P I w z x v = ∑ i ∈ I, w i * fderiv ℝ (fun x => P.profile x (z i)) x v := by
  simp [force]

theorem stiffness_apply (v v' : V) :
    stiffness P I w z v v' = ∑ i ∈ I, w i * P.second (z i) v v' := by
  simp [stiffness]

theorem contDiffAt_energy (hz : ∀ i ∈ I, z i ∈ ball (0 : V) 1) {x : V}
    (hx : x ∈ ball (0 : V) 1) : ContDiffAt ℝ ∞ (energy P I w z) x :=
  ContDiffAt.sum fun i hi => contDiffAt_const.mul (P.contDiffAt_profile_left hx (hz i hi))

theorem hasFDerivAt_energy (hz : ∀ i ∈ I, z i ∈ ball (0 : V) 1) {x : V}
    (hx : x ∈ ball (0 : V) 1) : HasFDerivAt (energy P I w z) (force P I w z x) x := by
  refine HasFDerivAt.fun_sum fun i hi => ?_
  have h := ((P.contDiffAt_profile_left hx (hz i hi)).differentiableAt (by simp)).hasFDerivAt
  exact h.const_mul (w i)

/-- The sum has a smallest value. -/
theorem exists_isMin [FiniteDimensional ℝ V] (hz : ∀ i ∈ I, z i ∈ ball (0 : V) 1)
    (hw : ∀ i ∈ I, 0 ≤ w i) {i₀ : ι} (hi₀ : i₀ ∈ I) (hw₀ : 0 < w i₀) :
    ∃ x ∈ ball (0 : V) 1, ∀ x' ∈ ball (0 : V) 1, energy P I w z x ≤ energy P I w z x' := by
  have hz0 := hz i₀ hi₀
  have hz1 := mem_ball_zero_iff.1 hz0
  set m := energy P I w z 0 with hm
  have hterm : ∀ x ∈ ball (0 : V) 1, w i₀ * P.logCosh x (z i₀) ≤ energy P I w z x := by
    intro x hx
    have h1 : w i₀ * P.profile x (z i₀) ≤ energy P I w z x :=
      Finset.single_le_sum (f := fun i => w i * P.profile x (z i))
        (fun i hi => mul_nonneg (hw i hi) (P.profile_nonneg hx (hz i hi))) hi₀
    exact (mul_le_mul_of_nonneg_left P.logCosh_le_profile hw₀.le).trans h1
  have hm0 : 0 ≤ m :=
    (mul_nonneg hw₀.le (P.logCosh_nonneg zero_mem_ball' hz0)).trans (hterm 0 zero_mem_ball')
  -- where the sum is at most `m`, the norm is at most `ρ`
  set c := (1 - ‖z i₀‖) ^ 2 * Real.exp (-(2 * (m / w i₀))) with hc
  have hc0 : 0 < c := mul_pos (pow_pos (by linarith) 2) (Real.exp_pos _)
  have hc1 : c ≤ 1 := by
    refine mul_le_one₀ (pow_le_one₀ (by linarith) (by linarith [norm_nonneg (z i₀)]))
      (Real.exp_pos _).le (Real.exp_le_one_iff.2 ?_)
    have := div_nonneg hm0 hw₀.le
    linarith
  have hkey : ∀ x ∈ ball (0 : V) 1, energy P I w z x ≤ m → ‖x‖ ^ 2 ≤ 1 - c := by
    intro x hx hle
    have hx1 := one_sub_sq_pos hx
    have h1 : P.logCosh x (z i₀) ≤ m / w i₀ := by
      rw [le_div_iff₀ hw₀, mul_comm]
      exact (hterm x hx).trans hle
    have h2 : P.coshSq x (z i₀) ≤ Real.exp (2 * (m / w i₀)) := by
      rw [← Real.log_le_iff_le_exp (P.coshSq_pos hx hz0)]
      rw [Pairing.logCosh] at h1
      linarith
    have h3 := (P.mul_inv_le_coshSq hx hz0).trans h2
    rw [← div_eq_mul_inv, div_le_iff₀ hx1] at h3
    have h4 : c ≤ 1 - ‖x‖ ^ 2 := by
      have h5 := mul_le_mul_of_nonneg_right h3 (Real.exp_pos (-(2 * (m / w i₀)))).le
      have e : Real.exp (2 * (m / w i₀)) * (1 - ‖x‖ ^ 2) * Real.exp (-(2 * (m / w i₀))) =
          1 - ‖x‖ ^ 2 := by
        rw [mul_right_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
      rwa [e] at h5
    linarith
  set ρ := √(1 - c) with hρ
  have hρ1 : ρ < 1 := by
    rw [hρ, Real.sqrt_lt' one_pos]
    linarith
  have hsub : closedBall (0 : V) ρ ⊆ ball (0 : V) 1 := closedBall_subset_ball hρ1
  have hcomp : IsCompact (closedBall (0 : V) ρ) := by
    haveI : ProperSpace V := FiniteDimensional.proper ℝ V
    exact isCompact_closedBall 0 ρ
  obtain ⟨x, hx, hmin⟩ := hcomp.exists_isMinOn ⟨0, mem_closedBall_self (Real.sqrt_nonneg _)⟩
    (fun x hx => (contDiffAt_energy hz (hsub hx)).continuousAt.continuousWithinAt :
      ContinuousOn (energy P I w z) (closedBall 0 ρ))
  refine ⟨x, hsub hx, fun x' hx' => ?_⟩
  by_cases h : energy P I w z x' ≤ m
  · refine hmin (mem_closedBall_zero_iff.2 ?_)
    exact Real.le_sqrt_of_sq_le (hkey x' hx' h)
  · exact (hmin (mem_closedBall_self (Real.sqrt_nonneg _))).trans (not_le.1 h).le

/-- A smallest value is a critical point. -/
theorem force_eq_zero_of_isMin (hz : ∀ i ∈ I, z i ∈ ball (0 : V) 1) {x : V}
    (hx : x ∈ ball (0 : V) 1)
    (hmin : ∀ x' ∈ ball (0 : V) 1, energy P I w z x ≤ energy P I w z x') :
    force P I w z x = 0 := by
  have h : IsLocalMin (energy P I w z) x := by
    filter_upwards [isOpen_ball.mem_nhds hx] with y hy using hmin y hy
  exact h.hasFDerivAt_eq_zero (hasFDerivAt_energy hz hx)

section Group

variable {G : Type*} [Group G] (A : Motions P G)

/-- The chain rule for `force` and a motion. -/
theorem force_comp (hz : ∀ i ∈ I, z i ∈ ball (0 : V) 1) (g : G) {x : V}
    (hx : x ∈ ball (0 : V) 1) :
    (force P I w (fun i => A.act g (z i)) (A.act g x)).comp (fderiv ℝ (A.act g) x) =
      force P I w z x := by
  ext v
  rw [ContinuousLinearMap.comp_apply, force_apply, force_apply]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [← A.fderiv_profile_comp g hx (hz i hi), ContinuousLinearMap.comp_apply]

/-- Motions carry critical points to critical points. -/
theorem force_act_eq_zero (hz : ∀ i ∈ I, z i ∈ ball (0 : V) 1) (g : G) {x : V}
    (hx : x ∈ ball (0 : V) 1) (h : force P I w z x = 0) :
    force P I w (fun i => A.act g (z i)) (A.act g x) = 0 := by
  have h1 := force_comp (w := w) A (fun i hi => A.act_mem g (hz i hi)) g⁻¹ (A.act_mem g hx)
  rw [← h1, A.act_inv_act g hx]
  have h2 : force P I w (fun i => A.act g⁻¹ (A.act g (z i))) x = force P I w z x :=
    Finset.sum_congr rfl fun i hi => by
      change w i • fderiv ℝ (fun x => P.profile x (A.act g⁻¹ (A.act g (z i)))) x = _
      rw [A.act_inv_act g (hz i hi)]
  rw [h2, h, ContinuousLinearMap.zero_comp]

include A in
/-- There is only one critical point. -/
theorem eq_of_force_eq_zero (hz : ∀ i ∈ I, z i ∈ ball (0 : V) 1) (hw : ∀ i ∈ I, 0 ≤ w i)
    {i₀ : ι} (hi₀ : i₀ ∈ I) (hw₀ : 0 < w i₀) {x y : V} (hx : x ∈ ball (0 : V) 1)
    (hy : y ∈ ball (0 : V) 1) (h1 : force P I w z x = 0) (h2 : force P I w z y = 0) : x = y := by
  obtain ⟨g, hg⟩ := A.transitive x hx
  have hz' : ∀ i ∈ I, A.act g (z i) ∈ ball (0 : V) 1 := fun i hi => A.act_mem g (hz i hi)
  have h1' := force_act_eq_zero A hz g hx h1
  have h2' := force_act_eq_zero A hz g hy h2
  have hy' := A.act_mem g hy
  rw [hg] at h1'
  suffices h : A.act g y = 0 by rw [← A.act_inv_act g hx, ← A.act_inv_act g hy, hg, h]
  by_contra hne
  have hn := norm_pos_iff.2 hne
  set e := ‖A.act g y‖⁻¹ • A.act g y with hedef
  have he : ‖e‖ = 1 := by rw [hedef, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
  have hmem : ‖A.act g y‖ ∈ Ioo (0 : ℝ) 1 := ⟨hn, mem_ball_zero_iff.1 hy'⟩
  set s := Real.artanh ‖A.act g y‖ with hs
  have hs0 : 0 < s := Real.artanh_pos hmem
  have hse : Real.tanh s • e = A.act g y := by
    rw [hs, Real.tanh_artanh ⟨by linarith [hmem.1], hmem.2⟩, hedef, smul_smul,
      mul_inv_cancel₀ hn.ne', one_smul]
  have hsum : ∀ r : ℝ, ∑ i ∈ I, w i * P.slope e (A.act g (z i)) r =
      1 / Real.cosh r ^ 2 * force P I w (fun i => A.act g (z i)) (Real.tanh r • e) e := by
    intro r
    rw [force_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [P.slope_eq he (hz' i hi)]
    ring
  have h3 := hsum 0
  have h4 := hsum s
  rw [Real.tanh_zero, zero_smul, h1', _root_.zero_apply, mul_zero] at h3
  rw [hse, h2', _root_.zero_apply, mul_zero] at h4
  have h5 : ∑ i ∈ I, w i * P.slope e (A.act g (z i)) 0 <
      ∑ i ∈ I, w i * P.slope e (A.act g (z i)) s := by
    refine Finset.sum_lt_sum (fun i hi => mul_le_mul_of_nonneg_left
      (Pairing.strictMono_slope he (hz' i hi) hs0).le (hw i hi)) ⟨i₀, hi₀, ?_⟩
    exact mul_lt_mul_of_pos_left (Pairing.strictMono_slope he (hz' i₀ hi₀) hs0) hw₀
  rw [h3, h4] at h5
  exact lt_irrefl _ h5

end Group

/-! ### The second derivative -/

/-- The second derivative at the centre is positive. -/
theorem mul_sq_le_stiffness (hz : ∀ i ∈ I, z i ∈ ball (0 : V) 1) (hw : ∀ i ∈ I, 0 ≤ w i)
    (v : V) : (∑ i ∈ I, w i) * ‖v‖ ^ 2 ≤ stiffness P I w z v v := by
  rw [stiffness_apply, Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ (hw i hi)
  refine le_trans ?_ (P.le_second_profile (hz i hi) v)
  have hl := P.logCosh_nonneg zero_mem_ball' (hz i hi)
  have h1 : ⟪z i, v⟫ ^ 2 ≤ ‖v‖ ^ 2 := by
    have h2 := (abs_real_inner_le_norm (z i) v).trans
      (mul_le_of_le_one_left (norm_nonneg v) (mem_ball_zero_iff.1 (hz i hi)).le)
    exact sq_le_sq' (abs_le.1 h2).1 (abs_le.1 h2).2
  nlinarith [mul_nonneg hl (sub_nonneg.2 h1), sq_nonneg ⟪z i, v⟫]

theorem hasFDerivAt_force_zero (hz : ∀ i ∈ I, z i ∈ ball (0 : V) 1) :
    HasFDerivAt (force P I w z) (stiffness P I w z) 0 :=
  HasFDerivAt.fun_sum fun i hi => (P.hasFDerivAt_fderiv_profile (hz i hi)).const_smul (w i)

theorem contDiffAt_force (hz : ∀ i ∈ I, z i ∈ ball (0 : V) 1) {x : V}
    (hx : x ∈ ball (0 : V) 1) : ContDiffAt ℝ ∞ (force P I w z) x := by
  refine ContDiffAt.sum fun i hi => ?_
  have h : ContDiffAt ℝ ∞ (fun x => fderiv ℝ (fun x => P.profile x (z i)) x) x :=
    ContDiffAt.comp (g := fun q : V × V => fderiv ℝ (fun x => P.profile x q.2) q.1)
      (f := fun x : V => (x, z i)) x (P.contDiffAt_fderiv_profile hx (hz i hi))
      (contDiffAt_id.prodMk contDiffAt_const)
  have h0 : ContDiffAt ℝ ∞ (fun _ : V => w i) x := contDiffAt_const
  exact h0.smul h

section Group

variable {G : Type*} [Group G] (A : Motions P G)

include A in
/-- At the critical point the second derivative of `energy` is positive. -/
theorem fderiv_force_pos (hz : ∀ i ∈ I, z i ∈ ball (0 : V) 1) (hw : ∀ i ∈ I, 0 ≤ w i)
    {i₀ : ι} (hi₀ : i₀ ∈ I) (hw₀ : 0 < w i₀) {x : V} (hx : x ∈ ball (0 : V) 1)
    (h : force P I w z x = 0) {v : V} (hv : v ≠ 0) :
    0 < fderiv ℝ (force P I w z) x v v := by
  obtain ⟨g, hg⟩ := A.transitive x hx
  have hz' : ∀ i ∈ I, A.act g (z i) ∈ ball (0 : V) 1 := fun i hi => A.act_mem g (hz i hi)
  have h' := force_act_eq_zero A hz g hx h
  set B := fderiv ℝ (A.act g) x with hB
  set u := B v with hu
  have hu0 : u ≠ 0 := by
    intro h0
    have h1 := (A.hasFDerivAt_act g⁻¹ (A.act_mem g hx)).comp x (A.hasFDerivAt_act g hx)
    have h2 : (id : V → V) =ᶠ[𝓝 x] A.act g⁻¹ ∘ A.act g := by
      filter_upwards [isOpen_ball.mem_nhds hx] with y hy
      exact (A.act_inv_act g hy).symm
    have h3 := (h1.congr_of_eventuallyEq h2).unique (hasFDerivAt_id x)
    have h4 := congrArg (fun T : V →L[ℝ] V => T v) h3
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h4
    rw [← hB, ← hu, h0, map_zero] at h4
    exact hv h4.symm
  -- the derivative of `y ↦ force y v`, computed in two ways
  have hleft : HasFDerivAt (fun y => force P I w z y v)
      ((fderiv ℝ (force P I w z) x).flip v) x := by
    have h1 := ((contDiffAt_force (P := P) (w := w) hz hx).differentiableAt
      (by simp)).hasFDerivAt
    have h2 := h1.clm_apply (hasFDerivAt_const v x)
    rwa [ContinuousLinearMap.comp_zero, zero_add] at h2
  have hBd : DifferentiableAt ℝ (fun y => fderiv ℝ (A.act g) y v) x := by
    have h1 : ContDiffAt ℝ ∞ (fderiv ℝ (A.act g)) x :=
      (A.contDiffAt_act g hx).fderiv_right (by simp)
    exact (h1.clm_apply contDiffAt_const).differentiableAt (by simp)
  have hright : HasFDerivAt
      (fun y => force P I w (fun i => A.act g (z i)) (A.act g y) (fderiv ℝ (A.act g) y v))
      (((stiffness P I w fun i => A.act g (z i)).comp B).flip u) x := by
    have h1 : HasFDerivAt (force P I w fun i => A.act g (z i))
        (stiffness P I w fun i => A.act g (z i)) (A.act g x) := by
      rw [hg]
      exact hasFDerivAt_force_zero hz'
    have h2 := (h1.comp x (A.hasFDerivAt_act g hx)).clm_apply hBd.hasFDerivAt
    rwa [Function.comp_apply, h', ContinuousLinearMap.zero_comp, zero_add] at h2
  have heq : (fun y => force P I w z y v) =ᶠ[𝓝 x]
      fun y => force P I w (fun i => A.act g (z i)) (A.act g y) (fderiv ℝ (A.act g) y v) := by
    filter_upwards [isOpen_ball.mem_nhds hx] with y hy
    rw [← force_comp A hz g hy, ContinuousLinearMap.comp_apply]
  have h5 := congrArg (fun T : V →L[ℝ] ℝ => T v)
    ((hright.congr_of_eventuallyEq heq).unique hleft)
  simp only [ContinuousLinearMap.flip_apply, ContinuousLinearMap.comp_apply] at h5
  rw [← h5]
  refine lt_of_lt_of_le ?_ (mul_sq_le_stiffness hz' hw u)
  refine mul_pos (hw₀.trans_le (Finset.single_le_sum hw hi₀)) (pow_pos (norm_pos_iff.2 hu0) 2)

include A in
theorem isInvertible_fderiv_force [FiniteDimensional ℝ V] (hz : ∀ i ∈ I, z i ∈ ball (0 : V) 1)
    (hw : ∀ i ∈ I, 0 ≤ w i) {i₀ : ι} (hi₀ : i₀ ∈ I) (hw₀ : 0 < w i₀) {x : V}
    (hx : x ∈ ball (0 : V) 1) (h : force P I w z x = 0) :
    (fderiv ℝ (force P I w z) x).IsInvertible := by
  set T := fderiv ℝ (force P I w z) x with hT
  have hinj : Function.Injective (T : V →ₗ[ℝ] V →L[ℝ] ℝ) := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    by_contra hne
    have h1 := fderiv_force_pos A hz hw hi₀ hw₀ hx h hne
    have h2 : T v = 0 := hv
    rw [← hT, h2, _root_.zero_apply] at h1
    exact lt_irrefl _ h1
  have hrank : Module.finrank ℝ V = Module.finrank ℝ (V →L[ℝ] ℝ) :=
    (Subspace.dual_finrank_eq (K := ℝ) (V := V)).symm.trans
      (LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := V) (F' := ℝ)).finrank_eq
  exact ⟨(LinearEquiv.ofInjectiveOfFinrankEq _ hinj hrank).toContinuousLinearEquiv, by
    ext v v'
    rfl⟩

include A in
/-- The critical point depends smoothly on the points and on a parameter `y` of the weights. -/
theorem exists_local_solution [FiniteDimensional ℝ V] {κ : Type*} [Fintype κ]
    {φ : κ → V → ℝ} {y₀ : V} (hφ : ∀ i, ContDiffAt ℝ ∞ (φ i) y₀) (hφ0 : ∀ i, 0 ≤ φ i y₀)
    {i₀ : κ} (hi₀ : 0 < φ i₀ y₀) {ζ₀ : κ → V} (hζ₀ : ∀ i, ζ₀ i ∈ ball (0 : V) 1) {x₀ : V}
    (hx₀ : x₀ ∈ ball (0 : V) 1)
    (h : force P Finset.univ (fun i => φ i y₀) ζ₀ x₀ = 0) :
    ∃ σ : (κ → V) × V → V, ContDiffAt ℝ ∞ σ (ζ₀, y₀) ∧ σ (ζ₀, y₀) = x₀ ∧
      ∀ᶠ q in 𝓝 (ζ₀, y₀), force P Finset.univ (fun i => φ i q.2) q.1 (σ q) = 0 := by
  set Ψ : ((κ → V) × V) × V → V →L[ℝ] ℝ := fun q =>
    force P Finset.univ (fun i => φ i q.1.2) q.1.1 q.2 with hΨ
  have hsmooth : ContDiffAt ℝ ∞ Ψ ((ζ₀, y₀), x₀) := by
    refine ContDiffAt.sum fun i _ => ?_
    have h1 : ContDiffAt ℝ ∞ (fun q : ((κ → V) × V) × V => φ i q.1.2) ((ζ₀, y₀), x₀) :=
      ContDiffAt.comp (g := φ i) (f := fun q : ((κ → V) × V) × V => q.1.2) ((ζ₀, y₀), x₀)
        (hφ i) contDiffAt_fst.snd
    have h2 : ContDiffAt ℝ ∞ (fun q : ((κ → V) × V) × V => (q.2, q.1.1 i)) ((ζ₀, y₀), x₀) :=
      contDiffAt_snd.prodMk (contDiffAt_pi.1 contDiffAt_fst.fst i)
    have h3 : ContDiffAt ℝ ∞ (fun q : ((κ → V) × V) × V =>
        fderiv ℝ (fun x => P.profile x (q.1.1 i)) q.2) ((ζ₀, y₀), x₀) :=
      ContDiffAt.comp (g := fun q : V × V => fderiv ℝ (fun x => P.profile x q.2) q.1)
        (f := fun q : ((κ → V) × V) × V => (q.2, q.1.1 i)) ((ζ₀, y₀), x₀)
        (P.contDiffAt_fderiv_profile hx₀ (hζ₀ i)) h2
    exact h1.smul h3
  have hinv : (fderiv ℝ Ψ ((ζ₀, y₀), x₀) ∘L
      ContinuousLinearMap.inr ℝ ((κ → V) × V) V).IsInvertible := by
    have h1 : HasFDerivAt (Ψ ∘ fun x => ((ζ₀, y₀), x))
        (fderiv ℝ Ψ ((ζ₀, y₀), x₀) ∘L ContinuousLinearMap.inr ℝ ((κ → V) × V) V) x₀ :=
      HasFDerivAt.comp (g := Ψ) (f := fun x => ((ζ₀, y₀), x)) x₀
        (hsmooth.differentiableAt (by simp)).hasFDerivAt (hasFDerivAt_prodMk_right (ζ₀, y₀) x₀)
    have h2 : fderiv ℝ (force P Finset.univ (fun i => φ i y₀) ζ₀) x₀ =
        fderiv ℝ Ψ ((ζ₀, y₀), x₀) ∘L ContinuousLinearMap.inr ℝ ((κ → V) × V) V := h1.fderiv
    rw [← h2]
    exact isInvertible_fderiv_force A (fun i _ => hζ₀ i) (fun i _ => hφ0 i)
      (Finset.mem_univ i₀) hi₀ hx₀ h
  have hne : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  refine ⟨hsmooth.implicitFunction hne hinv, hsmooth.contDiffAt_implicitFunction hne hinv,
    hsmooth.implicitFunction_apply_self hne hinv, ?_⟩
  filter_upwards [hsmooth.eventually_apply_implicitFunction hne hinv] with q hq
  exact hq.trans h

end Group

end HyperbolicLatticeCouplings.Lib.Taut.Simplex
