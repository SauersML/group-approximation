/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import QuaternionicCayleyMERigidity.Taut.Plane.Motion
public import Mathlib.Analysis.InnerProductSpace.NormDet
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.Topology.Algebra.Module.FiniteDimension

set_option autoImplicit false

/-!
# The orthonormal frame, the metric and the volume

The chart is `pt y = y / √(1 + ‖y‖²)`, from the whole Euclidean space onto the ball. The frame at
`y` is the derivative at `y` of the chart followed by the motion that takes `pt y` to the centre.
The motions depend smoothly on both variables, so the frame is continuous, and its determinant is
positive because it is 1 at the origin and never 0.

The derivative at `x` of the motion that takes `x` to the centre has the length
`‖D v‖² (1 - ‖x‖²)² = (1 - ‖x‖²) ‖v‖² + form x v` (`norm_fderiv_mot`). If the lines have dimension
`δ` and the space has dimension `N`, its determinant is `(1 - ‖x‖²) ^ (-(N + δ) / 2)` up to the sign
(`det_sq_self`). By the chain rule this is the density of an invariant volume, and it gives the
determinant of all motions (`det_sq_mot`).
-/

@[expose] public section

open Metric Set Filter Topology
open scoped RealInnerProductSpace

namespace QuaternionicCayleyMERigidity.Lib.Taut.Plane

/-! ### Two facts on determinants -/

section Determinants

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The determinant of `a + b P` for a projection `P`. -/
theorem det_smul_add_proj {P : E →ₗ[ℝ] E} (hP : ∀ v, P (P v) = P v) {δ : ℕ}
    (htr : LinearMap.trace ℝ E P = δ) (a b : ℝ) :
    LinearMap.det (a • LinearMap.id + b • P) = (a + b) ^ δ * a ^ (Module.finrank ℝ E - δ) := by
  have hproj : LinearMap.IsProj (LinearMap.range P) P :=
    ⟨fun v => ⟨v, rfl⟩, by
      rintro _ ⟨v, rfl⟩
      exact hP v⟩
  have h1 : Module.finrank ℝ (LinearMap.range P) = δ := by
    have h := hproj.trace
    rw [htr] at h
    exact_mod_cast h.symm
  have h2 : Module.finrank ℝ (LinearMap.ker P) = Module.finrank ℝ E - δ := by
    have h := LinearMap.finrank_range_add_finrank_ker P
    omega
  obtain ⟨e, he⟩ : ∃ e : (LinearMap.range P × LinearMap.ker P) ≃ₗ[ℝ] E,
      P = e.conj (LinearMap.prodMap LinearMap.id 0) := ⟨_, hproj.eq_conj_prodMap⟩
  have h3 : a • LinearMap.id + b • P =
      e.conj (LinearMap.prodMap ((a + b) • LinearMap.id) (a • LinearMap.id)) := by
    have h4 : (LinearMap.prodMap ((a + b) • LinearMap.id) (a • LinearMap.id) :
        (LinearMap.range P × LinearMap.ker P) →ₗ[ℝ] (LinearMap.range P × LinearMap.ker P)) =
        a • LinearMap.id + b • LinearMap.prodMap LinearMap.id 0 := by
      refine LinearMap.ext fun x => Prod.ext ?_ ?_
      · change (a + b) • x.1 = a • x.1 + b • x.1
        exact add_smul a b x.1
      · change a • x.2 = a • x.2 + b • (0 : LinearMap.ker P)
        rw [smul_zero, add_zero]
    rw [h4, map_add, map_smul, map_smul, LinearEquiv.conj_id, ← he]
  rw [h3, LinearEquiv.conj_apply, LinearMap.comp_assoc, LinearMap.det_conj, LinearMap.det_prodMap,
    LinearMap.det_smul, LinearMap.det_smul, LinearMap.det_id, LinearMap.det_id, mul_one, mul_one,
    h1, h2]

/-- The square of the determinant, from the lengths of the images. -/
theorem det_sq_of_norm {T S : E →ₗ[ℝ] E} (hS : ∀ v w, ⟪S v, w⟫ = ⟪v, S w⟫)
    (h : ∀ v, ‖T v‖ ^ 2 = ⟪S v, v⟫) : LinearMap.det T ^ 2 = LinearMap.det S := by
  have h1 : LinearMap.adjoint T ∘ₗ T = S := by
    refine LinearMap.ext fun v => ext_inner_right ℝ fun w => ?_
    rw [LinearMap.comp_apply, LinearMap.adjoint_inner_left]
    have h2 := h (v + w)
    have h3 : ⟪S w, v⟫ = ⟪S v, w⟫ := by rw [hS, real_inner_comm]
    rw [map_add, map_add, norm_add_sq_real, inner_add_left, inner_add_right, inner_add_right,
      h v, h w, h3] at h2
    linarith
  have h2 := LinearMap.normDet_sq (𝕜 := ℝ) T
  rw [h1, LinearMap.normDet_eq_abs_det, sq_abs] at h2
  exact h2

end Determinants

/-! ### The chart -/

section Chart

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The chart: the whole space is mapped onto the unit ball. -/
noncomputable def pt (y : E) : E := (√(1 + ‖y‖ ^ 2))⁻¹ • y

/-- The inverse of the chart. -/
noncomputable def ofPt (y : E) : E := (√(1 - ‖y‖ ^ 2))⁻¹ • y

theorem norm_pt_lt (y : E) : ‖pt y‖ < 1 :=
  mem_ball_zero_iff.1 (OpenPartialHomeomorph.univUnitBall.map_source (mem_univ y))

theorem ofPt_pt (y : E) : ofPt (pt y) = y :=
  OpenPartialHomeomorph.univUnitBall.left_inv (mem_univ y)

theorem pt_ofPt {y : E} (hy : ‖y‖ < 1) : pt (ofPt y) = y :=
  OpenPartialHomeomorph.univUnitBall.right_inv (mem_ball_zero_iff.2 hy)

theorem pt_zero : pt (0 : E) = 0 := smul_zero _

theorem contDiff_pt {n : WithTop ℕ∞} : ContDiff ℝ n (pt : E → E) := by
  have h1 : ContDiff ℝ n fun y : E => 1 + ‖y‖ ^ 2 :=
    contDiff_const.add (contDiff_id.norm_sq (𝕜 := ℝ))
  have h2 : ∀ y : E, 1 + ‖y‖ ^ 2 ≠ 0 := fun y => by positivity
  have h3 : ∀ y : E, √(1 + ‖y‖ ^ 2) ≠ 0 := fun y => (Real.sqrt_pos.2 (by positivity)).ne'
  exact ((h1.sqrt h2).inv h3).smul contDiff_id

theorem contDiffOn_ofPt {n : WithTop ℕ∞} : ContDiffOn ℝ n (ofPt : E → E) (ball 0 1) := by
  have h1 : ContDiffOn ℝ n (fun y : E => 1 - ‖y‖ ^ 2) (ball 0 1) :=
    contDiffOn_const.sub (contDiffOn_id.norm_sq (𝕜 := ℝ))
  have h2 : ∀ y ∈ ball (0 : E) 1, 0 < 1 - ‖y‖ ^ 2 := fun y hy => by
    have h := mem_ball_zero_iff.1 hy
    nlinarith [norm_nonneg y]
  exact ((h1.sqrt fun y hy => (h2 y hy).ne').inv fun y hy =>
    (Real.sqrt_pos.2 (h2 y hy)).ne').smul contDiffOn_id

theorem contDiffAt_ofPt {n : WithTop ℕ∞} {y : E} (hy : ‖y‖ < 1) :
    ContDiffAt ℝ n (ofPt : E → E) y :=
  contDiffOn_ofPt.contDiffAt (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hy))

theorem hasFDerivAt_pt_zero : HasFDerivAt (pt : E → E) (ContinuousLinearMap.id ℝ E) 0 := by
  have h1 : DifferentiableAt ℝ (fun y : E => (√(1 + ‖y‖ ^ 2))⁻¹) 0 := by
    have h2 : ContDiffAt ℝ 1 (fun y : E => 1 + ‖y‖ ^ 2) 0 :=
      contDiffAt_const.add (contDiffAt_id.norm_sq (𝕜 := ℝ))
    have h3 : (1 : ℝ) + ‖(0 : E)‖ ^ 2 ≠ 0 := by positivity
    have h4 : √(1 + ‖(0 : E)‖ ^ 2) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
    exact ((h2.sqrt h3).inv h4).differentiableAt one_ne_zero
  have h2 := h1.hasFDerivAt.smul (hasFDerivAt_id (𝕜 := ℝ) (0 : E))
  refine h2.congr_fderiv ?_
  ext v
  simp

end Chart

namespace Model

variable {E W V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  (M : Model E W V)

/-! ### The metric -/

theorem continuous_q : Continuous fun z : E × E => M.q z.1 z.2 := by
  have h1 : Continuous fun z : E × E => M.φ z.1 := M.φ.continuous.comp continuous_fst
  have h2 : Continuous fun z : E × E => M.φ z.2 := M.φ.continuous.comp continuous_snd
  have h3 : Continuous fun z : E × E => M.mul (M.φ z.1).1 (M.φ z.1).2 :=
    (M.mul.continuous.comp h1.fst).clm_apply h1.snd
  have h4 : Continuous fun z : E × E => M.mul (M.φ z.2).1 (M.φ z.2).2 :=
    (M.mul.continuous.comp h2.fst).clm_apply h2.snd
  have h5 : Continuous fun z : E × E => 1 - 2 * (⟪(M.φ z.1).1, (M.φ z.2).1⟫ +
      ⟪(M.φ z.1).2, (M.φ z.2).2⟫) :=
    continuous_const.sub (continuous_const.mul
      ((h1.fst.inner (𝕜 := ℝ) h2.fst).add (h1.snd.inner (𝕜 := ℝ) h2.snd)))
  have h6 : Continuous fun z : E × E => M.form (M.φ z.1) (M.φ z.2) :=
    (((h1.fst.norm.pow 2).mul (h2.fst.norm.pow 2)).add
      ((h1.snd.norm.pow 2).mul (h2.snd.norm.pow 2))).add
      (continuous_const.mul (h3.inner (𝕜 := ℝ) h4))
  exact h5.add h6

theorem form_add (x v : E) : M.form (M.φ x) (M.φ (x + v)) =
    ‖x‖ ^ 4 + 2 * ‖x‖ ^ 2 * ⟪x, v⟫ + M.form (M.φ x) (M.φ v) := by
  rcases eq_or_ne x 0 with h | h
  · rw [h, map_zero, norm_zero, inner_zero_left]
    simp [Comp.form]
  · obtain ⟨ξ, hx⟩ := exists_unit h
    generalize ‖x‖ = c at hx ⊢
    subst hx
    have h1 : ⟪M.lines.proj ξ v, (ξ : E)⟫ = ⟪(ξ : E), v⟫ := by
      rw [M.lines.symm, M.lines.self, real_inner_comm]
    have h2 : ⟪(ξ : E), (ξ : E)⟫ = 1 := by
      rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere ξ, one_pow]
    rw [M.form_smul_unit, M.form_smul_unit, map_add, map_smul, M.lines.self]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, h1, h2]
    ring

theorem form_zero_right (x : E) : M.form (M.φ x) (M.φ 0) = 0 := by
  rw [map_zero]
  simp [Comp.form]

theorem form_self (x : E) : M.form (M.φ x) (M.φ x) = ‖x‖ ^ 4 := by
  have h := M.form_add x 0
  rwa [add_zero, inner_zero_right, mul_zero, add_zero, M.form_zero_right, add_zero] at h

theorem q_self (x : E) : M.q x x = (1 - ‖x‖ ^ 2) ^ 2 := by
  rw [M.q_eq, M.form_self, real_inner_self_eq_norm_sq]
  ring

theorem form_smul_right (x : E) (t : ℝ) (v : E) :
    M.form (M.φ x) (M.φ (t • v)) = t ^ 2 * M.form (M.φ x) (M.φ v) := by
  rcases eq_or_ne x 0 with h | h
  · rw [h, map_zero]
    simp [Comp.form]
  · obtain ⟨ξ, hx⟩ := exists_unit h
    rw [hx, M.form_smul_unit, M.form_smul_unit, map_smul, real_inner_smul_left,
      real_inner_smul_right]
    ring

variable {M} {x y : E}

/-- The distance of two points of the ball, to the second order. -/
theorem norm_mot_add (hx : ‖x‖ < 1) {v : E} (hv : ‖x + v‖ ≤ 1) :
    ‖M.mot x (x + v)‖ ^ 2 * M.q x (x + v) =
      M.form (M.φ x) (M.φ v) + (1 - ‖x‖ ^ 2) * ‖v‖ ^ 2 := by
  have h1 := one_sub_norm_mot (M := M) hx hv
  have h2 : M.q x (x + v) = 1 - 2 * (‖x‖ ^ 2 + ⟪x, v⟫) +
      (‖x‖ ^ 4 + 2 * ‖x‖ ^ 2 * ⟪x, v⟫ + M.form (M.φ x) (M.φ v)) := by
    rw [M.q_eq, M.form_add, inner_add_right, real_inner_self_eq_norm_sq]
  rw [norm_add_sq_real] at h1
  linear_combination h2 - h1

theorem hasFDerivAt_mot (hy : ‖y‖ < 1) (hx : ‖x‖ < 1) :
    HasFDerivAt (M.mot y) (fderiv ℝ (M.mot y) x) x :=
  ((contDiffAt_mot_right (M := M) (n := 1) hy hx).differentiableAt one_ne_zero).hasFDerivAt

/-- The metric. -/
theorem norm_fderiv_mot (hx : ‖x‖ < 1) (v : E) :
    ‖fderiv ℝ (M.mot x) x v‖ ^ 2 * (1 - ‖x‖ ^ 2) ^ 2 =
      M.form (M.φ x) (M.φ v) + (1 - ‖x‖ ^ 2) * ‖v‖ ^ 2 := by
  have h0 : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
    have h := ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
    rwa [one_smul] at h
  have hx0 : x + (0 : ℝ) • v = x := by rw [zero_smul, add_zero]
  have h1 : HasFDerivAt (M.mot x) (fderiv ℝ (M.mot x) x) (x + (0 : ℝ) • v) := by
    rw [hx0]
    exact hasFDerivAt_mot hx hx
  have h2 : HasDerivAt (fun t : ℝ => M.mot x (x + t • v)) (fderiv ℝ (M.mot x) x v) 0 :=
    HasFDerivAt.comp_hasDerivAt (f := fun t : ℝ => x + t • v) (0 : ℝ) h1 h0
  have h3 := hasDerivAt_iff_tendsto_slope_zero.1 h2
  have h4 : Tendsto (fun t : ℝ => M.q x (x + t • v)) (𝓝[≠] 0) (𝓝 (M.q x x)) := by
    have h : Continuous fun t : ℝ => M.q x (x + t • v) :=
      M.continuous_q.comp (f := fun t : ℝ => (x, x + t • v)) (by fun_prop)
    have h' := h.tendsto 0
    rw [hx0] at h'
    exact h'.mono_left nhdsWithin_le_nhds
  have h5 := (h3.norm.pow 2).mul h4
  rw [M.q_self] at h5
  refine tendsto_nhds_unique h5 (tendsto_const_nhds.congr' ?_)
  have h6 : ∀ᶠ t : ℝ in 𝓝[≠] 0, ‖x + t • v‖ < 1 := by
    have h : Continuous fun t : ℝ => ‖x + t • v‖ := by fun_prop
    have h' : ‖x + (0 : ℝ) • v‖ < 1 := by rwa [hx0]
    exact (h.continuousAt.eventually_lt continuousAt_const h').filter_mono nhdsWithin_le_nhds
  filter_upwards [h6, self_mem_nhdsWithin] with t ht ht0
  have ht0' : t ≠ 0 := ht0
  have hi : (t ^ 2)⁻¹ * t ^ 2 = 1 := inv_mul_cancel₀ (pow_ne_zero 2 ht0')
  have h7 := norm_mot_add (M := M) hx ht.le
  rw [M.form_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs] at h7
  change _ = ‖t⁻¹ • (M.mot x (x + (0 + t) • v) - M.mot x (x + (0 : ℝ) • v))‖ ^ 2 * M.q x (x + t • v)
  rw [zero_add, hx0, mot_self hx, sub_zero, norm_smul, mul_pow, norm_inv, Real.norm_eq_abs, inv_pow,
    sq_abs, mul_assoc, h7]
  linear_combination (-(M.form (M.φ x) (M.φ v) + (1 - ‖x‖ ^ 2) * ‖v‖ ^ 2)) * hi

/-! ### The determinant -/

section Determinant

variable [FiniteDimensional ℝ E]

/-- The determinant at `x` of the motion that takes `x` to the centre. -/
theorem det_sq_self {δ : ℕ} (hδ : ∀ ξ : Bary.Boundary E,
    LinearMap.trace ℝ E (M.lines.proj ξ : E →ₗ[ℝ] E) = δ) (hx : ‖x‖ < 1) :
    (fderiv ℝ (M.mot x) x).det ^ 2 * (1 - ‖x‖ ^ 2) ^ (Module.finrank ℝ E + δ) = 1 := by
  rcases eq_or_ne x 0 with h | h
  · have h1 : M.mot 0 = id := funext fun p => mot_zero_left p
    have h2 : (ContinuousLinearMap.id ℝ E).det = 1 := LinearMap.det_id
    rw [h, h1, fderiv_id, h2, norm_zero]
    norm_num
  · obtain ⟨ξ, hξ⟩ := exists_unit h
    have h0 : 0 < 1 - ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
    have hr : ∀ v, ‖fderiv ℝ (M.mot x) x v‖ ^ 2 * (1 - ‖x‖ ^ 2) ^ 2 =
        ‖x‖ ^ 2 * ⟪M.lines.proj ξ v, v⟫ + (1 - ‖x‖ ^ 2) * ‖v‖ ^ 2 := fun v => by
      rw [norm_fderiv_mot hx v]
      conv_lhs => rw [hξ, M.form_smul_unit]
      rw [← hξ]
    obtain ⟨a, ha⟩ : ∃ a, a = (1 - ‖x‖ ^ 2)⁻¹ := ⟨_, rfl⟩
    have ha1 : a * (1 - ‖x‖ ^ 2) = 1 := by rw [ha, inv_mul_cancel₀ h0.ne']
    have ha2 : a + (a ^ 2 - a) = a ^ 2 := by ring
    have hS : ∀ v, ‖(fderiv ℝ (M.mot x) x : E →ₗ[ℝ] E) v‖ ^ 2 =
        ⟪(a • LinearMap.id + (a ^ 2 - a) • (M.lines.proj ξ : E →ₗ[ℝ] E) : E →ₗ[ℝ] E) v, v⟫ := by
      intro v
      have h1 : ⟪(a • LinearMap.id + (a ^ 2 - a) • (M.lines.proj ξ : E →ₗ[ℝ] E) : E →ₗ[ℝ] E) v, v⟫ =
          a * ‖v‖ ^ 2 + (a ^ 2 - a) * ⟪M.lines.proj ξ v, v⟫ := by
        change ⟪a • v + (a ^ 2 - a) • M.lines.proj ξ v, v⟫ = _
        rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
      rw [h1]
      change ‖fderiv ℝ (M.mot x) x v‖ ^ 2 = _
      have h2 := hr v
      generalize ‖fderiv ℝ (M.mot x) x v‖ ^ 2 = d at h2 ⊢
      generalize ⟪M.lines.proj ξ v, v⟫ = c at h2 ⊢
      generalize ‖x‖ ^ 2 = r at h2 ha1
      have h3 : a ^ 2 * (1 - r) ^ 2 = 1 := by rw [← mul_pow, ha1, one_pow]
      linear_combination a ^ 2 * h2 - d * h3 + (a * ‖v‖ ^ 2 - a * c) * ha1
    have hsym : ∀ v w,
        ⟪(a • LinearMap.id + (a ^ 2 - a) • (M.lines.proj ξ : E →ₗ[ℝ] E) : E →ₗ[ℝ] E) v, w⟫ =
        ⟪v, (a • LinearMap.id + (a ^ 2 - a) • (M.lines.proj ξ : E →ₗ[ℝ] E) : E →ₗ[ℝ] E) w⟫ := by
      intro v w
      change ⟪a • v + (a ^ 2 - a) • M.lines.proj ξ v, w⟫ =
        ⟪v, a • w + (a ^ 2 - a) • M.lines.proj ξ w⟫
      rw [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_left,
        real_inner_smul_right, real_inner_smul_right, M.lines.symm]
    have hidem : ∀ v, (M.lines.proj ξ : E →ₗ[ℝ] E) ((M.lines.proj ξ : E →ₗ[ℝ] E) v) =
        (M.lines.proj ξ : E →ₗ[ℝ] E) v := M.lines.idem ξ
    have h1 := (det_sq_of_norm hsym hS).trans (det_smul_add_proj hidem (hδ ξ) a (a ^ 2 - a))
    have h2 : δ ≤ Module.finrank ℝ E := by
      have h3 : LinearMap.IsProj (LinearMap.range (M.lines.proj ξ : E →ₗ[ℝ] E))
          (M.lines.proj ξ : E →ₗ[ℝ] E) :=
        ⟨fun v => ⟨v, rfl⟩, by
          rintro _ ⟨v, rfl⟩
          exact hidem v⟩
      have h4 := h3.trace
      rw [hδ ξ] at h4
      have h5 : δ = Module.finrank ℝ (LinearMap.range (M.lines.proj ξ : E →ₗ[ℝ] E)) := by
        exact_mod_cast h4
      rw [h5]
      exact Submodule.finrank_le _
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le h2
    rw [ha2, hm, Nat.add_sub_cancel_left] at h1
    have h3 : (fderiv ℝ (M.mot x) x).det ^ 2 = (a ^ 2) ^ δ * a ^ m := h1
    rw [h3, hm]
    generalize 1 - ‖x‖ ^ 2 = w at ha1 ⊢
    calc (a ^ 2) ^ δ * a ^ m * w ^ (δ + m + δ) = (a * w) ^ (δ + m + δ) := by ring
      _ = 1 := by rw [ha1, one_pow]

/-- The determinant of the motions. -/
theorem det_sq_mot {δ : ℕ} (hδ : ∀ ξ : Bary.Boundary E,
    LinearMap.trace ℝ E (M.lines.proj ξ : E →ₗ[ℝ] E) = δ) (hy : ‖y‖ < 1) (hx : ‖x‖ < 1) :
    (fderiv ℝ (M.mot y) x).det ^ 2 * M.q y x ^ (Module.finrank ℝ E + δ) =
      (1 - ‖y‖ ^ 2) ^ (Module.finrank ℝ E + δ) := by
  have hg := norm_mot_lt (M := M) hy hx
  have h1 : HasFDerivAt (M.mot x)
      ((fderiv ℝ (M.mot (M.mot y x)) (M.mot y x)).comp (fderiv ℝ (M.mot y) x)) x := by
    have h2 := (hasFDerivAt_mot (M := M) hg hg).comp x (hasFDerivAt_mot hy hx)
    refine h2.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hx)] with p hp
    exact (mot_mot hy hx (mem_ball_zero_iff.1 hp).le).symm
  have h2 : (fderiv ℝ (M.mot x) x).det =
      (fderiv ℝ (M.mot (M.mot y x)) (M.mot y x)).det * (fderiv ℝ (M.mot y) x).det := by
    rw [h1.fderiv]
    exact LinearMap.det_comp _ _
  have h3 := det_sq_self (M := M) hδ hx
  have h4 := det_sq_self (M := M) hδ hg
  have h5 := one_sub_norm_mot (M := M) hy hx.le
  rw [h2] at h3
  generalize Module.finrank ℝ E + δ = D at h3 h4 ⊢
  generalize (fderiv ℝ (M.mot (M.mot y x)) (M.mot y x)).det = d at h3 h4
  generalize (fderiv ℝ (M.mot y) x).det = d' at h3 ⊢
  calc d' ^ 2 * M.q y x ^ D = d ^ 2 * (1 - ‖M.mot y x‖ ^ 2) ^ D * (d' ^ 2 * M.q y x ^ D) := by
        rw [h4, one_mul]
    _ = (d * d') ^ 2 * ((1 - ‖M.mot y x‖ ^ 2) * M.q y x) ^ D := by
        rw [mul_pow, mul_pow]
        ring
    _ = (1 - ‖y‖ ^ 2) ^ D * ((d * d') ^ 2 * (1 - ‖x‖ ^ 2) ^ D) := by
        rw [h5, mul_pow (1 - ‖y‖ ^ 2)]
        ring
    _ = (1 - ‖y‖ ^ 2) ^ D := by rw [h3, mul_one]

end Determinant

/-! ### The frame -/

theorem contDiff_joint {n : WithTop ℕ∞} :
    ContDiff ℝ n fun p : E × E => M.mot (pt p.1) (pt p.2) := by
  refine contDiff_iff_contDiffAt.2 fun p => ?_
  have h1 := contDiffAt_mot (M := M) (n := n) (norm_pt_lt p.1) (norm_pt_lt p.2).le
    (M.reg_of_lt (norm_pt_lt p.2))
  have h2 : ContDiffAt ℝ n (fun p : E × E => (pt p.1, pt p.2)) p :=
    ((contDiff_pt.comp contDiff_fst).prodMk (contDiff_pt.comp contDiff_snd)).contDiffAt
  exact ContDiffAt.comp (f := fun p : E × E => (pt p.1, pt p.2))
    (g := fun z : E × E => M.mot z.1 z.2) p h1 h2

variable (M) in
/-- The orthonormal frame at `y`. -/
noncomputable def fr (y : E) : E →L[ℝ] E := fderiv ℝ (fun z => M.mot (pt y) (pt z)) y

theorem hasFDerivAt_fr (y : E) : HasFDerivAt (fun z => M.mot (pt y) (pt z)) (M.fr y) y := by
  have h : ContDiff ℝ 1 fun z => M.mot (pt y) (pt z) :=
    (contDiff_joint (M := M)).comp (contDiff_const.prodMk contDiff_id)
  exact (h.differentiable one_ne_zero y).hasFDerivAt

theorem continuous_fr : Continuous M.fr := by
  have h : ContDiff ℝ 1 (Function.uncurry fun y z : E => M.mot (pt y) (pt z)) := contDiff_joint
  exact (ContDiff.fderiv (n := 0) h contDiff_id (by norm_num)).continuous

theorem fr_injective (y : E) : Function.Injective (M.fr y) := by
  have hy := norm_pt_lt y
  have h1 : M.mot (M.mot (pt y) 0) (M.mot (pt y) (pt y)) = pt y := mot_inv_mot hy hy.le
  have h2 : DifferentiableAt ℝ (fun w => ofPt (M.mot (M.mot (pt y) 0) w))
      (M.mot (pt y) (pt y)) := by
    have h3 : DifferentiableAt ℝ (ofPt : E → E)
        (M.mot (M.mot (pt y) 0) (M.mot (pt y) (pt y))) := by
      rw [h1]
      exact (contDiffAt_ofPt (n := 1) hy).differentiableAt one_ne_zero
    exact h3.comp _ ((contDiffAt_mot_right (M := M) (n := 1) (norm_mot_zero hy)
      (norm_mot_lt hy hy)).differentiableAt one_ne_zero)
  have h3 : HasFDerivAt (fun z => ofPt (M.mot (M.mot (pt y) 0) (M.mot (pt y) (pt z))))
      ((fderiv ℝ (fun w => ofPt (M.mot (M.mot (pt y) 0) w)) (M.mot (pt y) (pt y))).comp
        (M.fr y)) y :=
    HasFDerivAt.comp (g := fun w => ofPt (M.mot (M.mot (pt y) 0) w))
      (f := fun z => M.mot (pt y) (pt z)) y h2.hasFDerivAt (hasFDerivAt_fr y)
  have h4 : (fun z => ofPt (M.mot (M.mot (pt y) 0) (M.mot (pt y) (pt z)))) = id :=
    funext fun z => (congrArg ofPt (mot_inv_mot hy (norm_pt_lt z).le)).trans (ofPt_pt z)
  rw [h4] at h3
  have h5 := h3.unique (hasFDerivAt_id y)
  intro v w hvw
  have h6 := congrArg (fun A : E →L[ℝ] E => A v) h5
  have h7 := congrArg (fun A : E →L[ℝ] E => A w) h5
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h6 h7
  rw [← h6, ← h7, hvw]

theorem fr_zero : M.fr 0 = ContinuousLinearMap.id ℝ E := by
  have h : (fun z : E => M.mot (pt 0) (pt z)) = pt := funext fun z => by
    rw [pt_zero, mot_zero_left]
  rw [fr, h]
  exact hasFDerivAt_pt_zero.fderiv

theorem det_fr_ne_zero (y : E) : (M.fr y).det ≠ 0 := by
  intro h0
  obtain ⟨v, hv, hv0⟩ :=
    Submodule.exists_mem_ne_zero_of_ne_bot (LinearMap.bot_lt_ker_of_det_eq_zero h0).ne'
  have h1 : M.fr y v = 0 := LinearMap.mem_ker.1 hv
  exact hv0 (fr_injective (M := M) y (h1.trans (map_zero _).symm))

theorem det_fr_pos (y : E) : 0 < (M.fr y).det := by
  have h1 : Continuous fun t : ℝ => (M.fr (t • y)).det :=
    ContinuousLinearMap.continuous_det.comp (continuous_fr.comp (by fun_prop))
  have h2 : (M.fr ((0 : ℝ) • y)).det = 1 := by
    rw [zero_smul, fr_zero]
    exact LinearMap.det_id
  by_contra h3
  rw [not_lt] at h3
  have h4 : (M.fr ((1 : ℝ) • y)).det ≤ 0 := by rwa [one_smul]
  obtain ⟨t, ht⟩ := mem_range_of_exists_le_of_exists_ge (c := (0 : ℝ)) h1 ⟨1, h4⟩
    ⟨0, zero_le_one.trans_eq h2.symm⟩
  exact det_fr_ne_zero _ ht

variable [FiniteDimensional ℝ E]

variable (M) in
/-- The frame as an invertible operator. -/
noncomputable def frEquiv (y : E) : E ≃L[ℝ] E :=
  (M.fr y).toContinuousLinearEquivOfDetNeZero (det_fr_ne_zero y)

theorem coe_frEquiv (y : E) : (M.frEquiv y : E →L[ℝ] E) = M.fr y :=
  ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero _ _

theorem frEquiv_apply (y v : E) : M.frEquiv y v = M.fr y v := by
  rw [← coe_frEquiv, ContinuousLinearEquiv.coe_coe]

end Model

end QuaternionicCayleyMERigidity.Lib.Taut.Plane
