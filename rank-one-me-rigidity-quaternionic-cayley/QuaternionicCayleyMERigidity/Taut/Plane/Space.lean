/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import QuaternionicCayleyMERigidity.Taut.Bary.Busemann
public import QuaternionicCayleyMERigidity.Taut.Deform.Statement
public import QuaternionicCayleyMERigidity.Taut.Plane.Visual
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Artanh
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

set_option autoImplicit false

/-!
# The hyperbolic plane of a product has all the properties that the proof uses

`Model.space` puts together what the other files prove for the plane over a product that multiplies
the norms, read in the chart `y ↦ y / √(1 + ‖y‖²)`. The distance of `y` and `z` is `artanh ‖g z‖`
for the motion `g` that takes `y` to the centre, so that
`cosh² (dist y z) = q y z / ((1 - ‖y‖²) (1 - ‖z‖²))` for points of the ball (`cosh_sq_dst`).
-/

@[expose] public section

open MeasureTheory Set Metric Filter Topology InnerProductSpace
open scoped RealInnerProductSpace

namespace QuaternionicCayleyMERigidity.Lib.Taut.Plane

theorem abs_tanh_le (x : ℝ) : |Real.tanh x| ≤ |x| := by
  have h1 : ∀ t : ℝ, HasDerivAt Real.tanh (1 / Real.cosh t ^ 2) t := fun t => by
    have h := (Real.hasDerivAt_sinh t).div (Real.hasDerivAt_cosh t) (Real.cosh_pos t).ne'
    have e : Real.tanh = Real.sinh / Real.cosh := funext fun t => Real.tanh_eq_sinh_div_cosh t
    rw [e]
    refine h.congr_deriv ?_
    rw [← Real.cosh_sq_sub_sinh_sq t]
    ring
  have h2 : ∀ t : ℝ, ‖1 / Real.cosh t ^ 2‖ ≤ 1 := fun t => by
    have h3 : 1 ≤ Real.cosh t ^ 2 := one_le_pow₀ (Real.one_le_cosh t)
    rw [Real.norm_of_nonneg (by positivity)]
    exact div_le_one_of_le₀ h3 (by positivity)
  have h3 := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t _ => (h1 t).hasDerivWithinAt) (fun t _ => h2 t) (mem_univ (0 : ℝ)) (mem_univ x)
  rwa [Real.tanh_zero, sub_zero, sub_zero, one_mul, Real.norm_eq_abs, Real.norm_eq_abs] at h3

theorem tanh_mul_cosh (x : ℝ) : Real.tanh x * Real.cosh x = Real.sinh x := by
  rw [Real.tanh_eq_sinh_div_cosh, div_mul_cancel₀ _ (Real.cosh_pos x).ne']

theorem mem_Ioo_of_lt {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) : r ∈ Ioo (-1 : ℝ) 1 :=
  ⟨by linarith, h1⟩

namespace Model

variable {E W V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {M : Model E W V} {x y z : E}

/-! ### Busemann functions and the distance from the centre -/

theorem neg_busemann_le {p : E} (hp : ‖p‖ < 1) (ξ : Bary.Boundary E) :
    -M.lines.busemann ξ p ≤ Real.artanh ‖p‖ := by
  have h0 := norm_nonneg p
  have h1 : (1 - ‖p‖) ^ 2 ≤ M.q ξ p := by
    have h := M.one_sub_sq_le_q (p := (ξ : E)) (r := p)
    rw [norm_eq_of_mem_sphere ξ, one_mul] at h
    exact h hp.le
  have h2 : 0 < 1 - ‖p‖ := sub_pos.2 hp
  have h3 : 0 < 1 + ‖p‖ := by linarith
  have h4 := Real.log_le_log (pow_pos h2 2) h1
  rw [Real.log_pow] at h4
  have h5 : 1 - ‖p‖ ^ 2 = (1 - ‖p‖) * (1 + ‖p‖) := by ring
  rw [busemann_eq, h5, Real.log_mul h2.ne' h3.ne', Real.artanh_eq_half_log ⟨by linarith, hp.le⟩,
    Real.log_div h3.ne' h2.ne']
  push_cast at h4
  linarith

theorem neg_busemann_eq {p : E} (hp : ‖p‖ < 1) {ξ : Bary.Boundary E} (h : p = ‖p‖ • (ξ : E)) :
    -M.lines.busemann ξ p = Real.artanh ‖p‖ := by
  have h0 := norm_nonneg p
  have h1 : M.q ξ p = (1 - ‖p‖) ^ 2 := by
    have e1 : ⟪(ξ : E), p⟫ = ‖p‖ := by
      conv_lhs => rw [h, real_inner_smul_right, real_inner_self_eq_norm_sq,
        norm_eq_of_mem_sphere ξ]
      rw [one_pow, mul_one]
    have e2 : M.form (M.φ ξ) (M.φ p) = ‖p‖ ^ 2 := by
      conv_lhs => rw [h, M.form_smul_right, M.form_self, norm_eq_of_mem_sphere ξ]
      rw [one_pow, mul_one]
    rw [M.q_eq, e1, e2]
    ring
  have h2 : 0 < 1 - ‖p‖ := sub_pos.2 hp
  have h3 : 0 < 1 + ‖p‖ := by linarith
  have h5 : 1 - ‖p‖ ^ 2 = (1 - ‖p‖) * (1 + ‖p‖) := by ring
  rw [busemann_eq, h1, h5, Real.log_mul h2.ne' h3.ne', Real.log_pow,
    Real.artanh_eq_half_log ⟨by linarith, hp.le⟩, Real.log_div h3.ne' h2.ne']
  push_cast
  ring

/-! ### The distance -/

variable (M) in
/-- The distance, in the chart. -/
noncomputable def dst (y z : E) : ℝ := Real.artanh ‖M.mot (pt y) (pt z)‖

theorem norm_mot_pt_lt (y z : E) : ‖M.mot (pt y) (pt z)‖ < 1 :=
  norm_mot_lt (norm_pt_lt y) (norm_pt_lt z)

theorem tanh_dst (y z : E) : Real.tanh (M.dst y z) = ‖M.mot (pt y) (pt z)‖ :=
  Real.tanh_artanh (mem_Ioo_of_lt (norm_nonneg _) (norm_mot_pt_lt y z))

theorem dst_nonneg (y z : E) : 0 ≤ M.dst y z := Real.artanh_nonneg (norm_nonneg _)

theorem cosh_sq_dst (y z : E) : Real.cosh (M.dst y z) ^ 2 *
    ((1 - ‖pt y‖ ^ 2) * (1 - ‖pt z‖ ^ 2)) = M.q (pt y) (pt z) := by
  have h1 := one_sub_norm_mot (M := M) (norm_pt_lt y) (norm_pt_lt z).le
  have h2 : (1 - Real.tanh (M.dst y z) ^ 2) * Real.cosh (M.dst y z) ^ 2 = 1 := by
    have h3 := Real.cosh_sq_sub_sinh_sq (M.dst y z)
    have h4 := tanh_mul_cosh (M.dst y z)
    linear_combination h3 - (Real.tanh (M.dst y z) * Real.cosh (M.dst y z) +
      Real.sinh (M.dst y z)) * h4
  rw [← tanh_dst] at h1
  linear_combination M.q (pt y) (pt z) * h2 - Real.cosh (M.dst y z) ^ 2 * h1

theorem dst_comm (y z : E) : M.dst y z = M.dst z y := by
  have h1 := one_sub_norm_mot (M := M) (norm_pt_lt y) (norm_pt_lt z).le
  have h2 := one_sub_norm_mot (M := M) (norm_pt_lt z) (norm_pt_lt y).le
  have h3 := (M.q_pos (norm_pt_lt y) (norm_pt_lt z).le).ne'
  rw [M.q_comm (pt z), mul_comm (1 - ‖pt z‖ ^ 2), ← h1] at h2
  have h4 := mul_right_cancel₀ h3 h2
  have h5 : ‖M.mot (pt z) (pt y)‖ ^ 2 = ‖M.mot (pt y) (pt z)‖ ^ 2 := by linarith
  rw [dst, dst, (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h5]

theorem dst_self (y : E) : M.dst y y = 0 := by
  rw [dst, mot_self (norm_pt_lt y), norm_zero, Real.artanh_zero]

theorem eq_of_dst (h : M.dst y z = 0) : y = z := by
  have h1 := tanh_dst (M := M) y z
  rw [h, Real.tanh_zero] at h1
  have h2 := norm_eq_zero.1 h1.symm
  have h3 := mot_inv_mot (M := M) (norm_pt_lt y) (norm_pt_lt z).le
  rw [h2, mot_inv_zero (norm_pt_lt y)] at h3
  rw [← ofPt_pt y, h3, ofPt_pt]

theorem continuous_mot_pt (y : E) : Continuous fun z => M.mot (pt y) (pt z) :=
  (contDiff_joint (M := M) (n := 0)).continuous.comp (f := fun z : E => (y, z)) (by fun_prop)

theorem continuous_dst (y : E) : Continuous (M.dst y) := by
  have h1 := (continuous_mot_pt (M := M) y).norm
  have h2 : ∀ z, 0 < 1 - ‖M.mot (pt y) (pt z)‖ := fun z => sub_pos.2 (norm_mot_pt_lt y z)
  have h3 : ∀ z, 0 < 1 + ‖M.mot (pt y) (pt z)‖ := fun z => by positivity
  have h4 : M.dst y = fun z => 1 / 2 * Real.log ((1 + ‖M.mot (pt y) (pt z)‖) /
      (1 - ‖M.mot (pt y) (pt z)‖)) := funext fun z =>
    Real.artanh_eq_half_log ⟨by linarith [h3 z], (norm_mot_pt_lt y z).le⟩
  rw [h4]
  exact continuous_const.mul (((continuous_const.add h1).div (continuous_const.sub h1)
    fun z => (h2 z).ne').log fun z => (div_pos (h3 z) (h2 z)).ne')

theorem isCompact_dst_le [FiniteDimensional ℝ E] (y : E) (r : ℝ) :
    IsCompact {z | M.dst y z ≤ r} := by
  have hy := norm_mot_zero (M := M) (norm_pt_lt y)
  have hr : ∀ w ∈ closedBall (0 : E) (Real.tanh r), ‖w‖ < 1 := fun w hw =>
    (mem_closedBall_zero_iff.1 hw).trans_lt (Real.tanh_lt_one r)
  have h1 : {z | M.dst y z ≤ r} =
      (fun w => ofPt (M.mot (M.mot (pt y) 0) w)) '' closedBall 0 (Real.tanh r) := by
    have h2 : ∀ z, M.dst y z ≤ r ↔ ‖M.mot (pt y) (pt z)‖ ≤ Real.tanh r := fun z => by
      rw [← Real.artanh_le_artanh_iff (mem_Ioo_of_lt (norm_nonneg _) (norm_mot_pt_lt y z))
        ⟨Real.neg_one_lt_tanh r, Real.tanh_lt_one r⟩, Real.artanh_tanh]
      rfl
    ext z
    rw [mem_setOf_eq, h2]
    constructor
    · intro h
      refine ⟨M.mot (pt y) (pt z), mem_closedBall_zero_iff.2 h, ?_⟩
      change ofPt (M.mot (M.mot (pt y) 0) (M.mot (pt y) (pt z))) = z
      rw [mot_inv_mot (norm_pt_lt y) (norm_pt_lt z).le, ofPt_pt]
    · rintro ⟨w, hw, rfl⟩
      have hw' := hr w hw
      change ‖M.mot (pt y) (pt (ofPt (M.mot (M.mot (pt y) 0) w)))‖ ≤ Real.tanh r
      rw [pt_ofPt (norm_mot_lt hy hw'), mot_mot_inv (norm_pt_lt y) hw'.le]
      exact mem_closedBall_zero_iff.1 hw
  rw [h1]
  refine (isCompact_closedBall _ _).image_of_continuousOn fun w hw => ?_
  have hw' := hr w hw
  have h3 : ContinuousAt (ofPt : E → E) (M.mot (M.mot (pt y) 0) w) :=
    (contDiffAt_ofPt (n := 0) (norm_mot_lt hy hw')).continuousAt
  exact (ContinuousAt.comp (f := M.mot (M.mot (pt y) 0)) h3
    (contDiffAt_mot_right (M := M) (n := 0) hy hw').continuousAt).continuousWithinAt

/-! ### Geodesics -/

/-- The distance of two points of a line through the centre. -/
theorem norm_mot_tanh (ξ : Bary.Boundary E) (a b : ℝ) :
    ‖M.mot (Real.tanh a • (ξ : E)) (Real.tanh b • (ξ : E))‖ ≤ |b - a| := by
  have hn : ∀ c : ℝ, ‖Real.tanh c • (ξ : E)‖ = |Real.tanh c| := fun c => by
    rw [norm_smul, norm_eq_of_mem_sphere ξ, mul_one, Real.norm_eq_abs]
  have hl : ∀ c : ℝ, ‖Real.tanh c • (ξ : E)‖ < 1 := fun c => by
    rw [hn]
    exact Real.abs_tanh_lt_one c
  have hself : ⟪(ξ : E), (ξ : E)⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere ξ, one_pow]
  have h1 := one_sub_norm_mot (M := M) (hl a) (hl b).le
  have h2 : M.q (Real.tanh a • (ξ : E)) (Real.tanh b • (ξ : E)) =
      (1 - Real.tanh a * Real.tanh b) ^ 2 := by
    rw [M.q_eq, M.form_smul_unit, map_smul, M.lines.self, real_inner_smul_left,
      real_inner_smul_right, real_inner_smul_left, real_inner_smul_right, hself]
    ring
  rw [h2, hn, hn, sq_abs, sq_abs] at h1
  generalize ‖M.mot (Real.tanh a • (ξ : E)) (Real.tanh b • (ξ : E))‖ = n at h1 ⊢
  have hba := (Real.cosh_pos (b - a)).ne'
  have h3 : n ^ 2 * Real.cosh (b - a) ^ 2 = Real.sinh (b - a) ^ 2 := by
    have e1 : Real.cosh (b - a) =
        Real.cosh a * Real.cosh b * (1 - Real.tanh a * Real.tanh b) := by
      rw [Real.cosh_sub, ← tanh_mul_cosh a, ← tanh_mul_cosh b]
      ring
    have e2 : Real.sinh (b - a) =
        Real.cosh a * Real.cosh b * (Real.tanh b - Real.tanh a) := by
      rw [Real.sinh_sub, ← tanh_mul_cosh a, ← tanh_mul_cosh b]
      ring
    rw [e1, e2]
    linear_combination -(Real.cosh a * Real.cosh b) ^ 2 * h1
  have h4 : n ^ 2 ≤ Real.tanh (b - a) ^ 2 := by
    rw [Real.tanh_eq_sinh_div_cosh, div_pow, ← h3, mul_div_cancel_right₀ _ (pow_ne_zero 2 hba)]
  exact (le_abs_self n).trans ((sq_le_sq.1 h4).trans (abs_tanh_le _))

theorem exists_eq_norm_smul [Nontrivial E] (p : E) : ∃ ξ : Bary.Boundary E, p = ‖p‖ • (ξ : E) := by
  rcases eq_or_ne p 0 with h | h
  · obtain ⟨v, hv⟩ := exists_ne (0 : E)
    obtain ⟨ξ, -⟩ := exists_unit hv
    exact ⟨ξ, by rw [h, norm_zero, zero_smul]⟩
  · exact exists_unit h

/-- Two points are joined by a path whose speed is at most their distance. -/
theorem exists_path [Nontrivial E] (y z : E) : ∃ c c' : ℝ → E, c 0 = y ∧ c 1 = z ∧
    ∀ t, HasDerivAt c (c' t) t ∧ ‖M.fr (c t) (c' t)‖ ≤ M.dst y z := by
  have hd0 := dst_nonneg (M := M) y z
  have hp := tanh_dst (M := M) y z
  generalize M.dst y z = d at hd0 hp ⊢
  have hy := norm_pt_lt y
  have hy' := norm_mot_zero (M := M) hy
  obtain ⟨ξ, hξ⟩ := exists_eq_norm_smul (M.mot (pt y) (pt z))
  rw [← hp] at hξ
  have hl : ∀ c : ℝ, ‖Real.tanh c • (ξ : E)‖ < 1 := fun c => by
    rw [norm_smul, norm_eq_of_mem_sphere ξ, mul_one, Real.norm_eq_abs]
    exact Real.abs_tanh_lt_one c
  obtain ⟨c, hc⟩ : ∃ c : ℝ → E, c = fun t =>
      ofPt (M.mot (M.mot (pt y) 0) (Real.tanh (t * d) • (ξ : E))) := ⟨_, rfl⟩
  have hc' : ∀ t, c t = ofPt (M.mot (M.mot (pt y) 0) (Real.tanh (t * d) • (ξ : E))) := fun t => by
    rw [hc]
  have hpt : ∀ t, pt (c t) = M.mot (M.mot (pt y) 0) (Real.tanh (t * d) • (ξ : E)) := fun t => by
    rw [hc', pt_ofPt (norm_mot_lt hy' (hl _))]
  have hdiff : ∀ t, DifferentiableAt ℝ c t := by
    intro t
    have h2 : DifferentiableAt ℝ (fun t : ℝ => Real.tanh (t * d) • (ξ : E)) t := by
      simp only [Real.tanh_eq_sinh_div_cosh]
      have h3 : DifferentiableAt ℝ (fun t : ℝ => t * d) t := differentiableAt_id.mul_const d
      exact (h3.sinh.div h3.cosh (Real.cosh_pos _).ne').smul_const _
    have h3 : DifferentiableAt ℝ
        (fun t : ℝ => M.mot (M.mot (pt y) 0) (Real.tanh (t * d) • (ξ : E))) t :=
      DifferentiableAt.comp (g := M.mot (M.mot (pt y) 0))
        (f := fun t : ℝ => Real.tanh (t * d) • (ξ : E)) t
        ((contDiffAt_mot_right (M := M) (n := 1) hy' (hl (t * d))).differentiableAt one_ne_zero) h2
    rw [hc]
    exact DifferentiableAt.comp (g := (ofPt : E → E))
      (f := fun t : ℝ => M.mot (M.mot (pt y) 0) (Real.tanh (t * d) • (ξ : E))) t
      ((contDiffAt_ofPt (n := 1) (norm_mot_lt (M := M) hy' (hl (t * d)))).differentiableAt
        one_ne_zero) h3
  refine ⟨c, deriv c, ?_, ?_, fun t => ⟨(hdiff t).hasDerivAt, ?_⟩⟩
  · rw [hc', zero_mul, Real.tanh_zero, zero_smul, mot_inv_zero hy, ofPt_pt]
  · rw [hc', one_mul, ← hξ, mot_inv_mot hy (norm_pt_lt z).le, ofPt_pt]
  · have h2 := (hasFDerivAt_fr (M := M) (c t)).comp_hasDerivAt t (hdiff t).hasDerivAt
    refine h2.le_of_lip' hd0 (Filter.Eventually.of_forall fun s => ?_)
    simp only [Function.comp_apply]
    rw [mot_self (norm_pt_lt (c t)), sub_zero, hpt, hpt, mot_mot hy' (hl _) (hl _).le]
    refine (norm_mot_tanh ξ _ _).trans (le_of_eq ?_)
    rw [← sub_mul, abs_mul, abs_of_nonneg hd0, Real.norm_eq_abs, mul_comm]

/-! ### The gradients of the Busemann functions -/

variable (M) in
/-- The gradient of the Busemann function of `b` at `y`, in the frame. -/
noncomputable def gr (b : Bary.Boundary E) (y : E) : E := -M.mot (pt y) b

theorem norm_gr (b : Bary.Boundary E) (y : E) : ‖M.gr b y‖ = 1 := by
  rw [gr, norm_neg, norm_mot_eq (norm_pt_lt y) (norm_eq_of_mem_sphere b)]

theorem continuous_gr (b : Bary.Boundary E) : Continuous (M.gr b) := by
  refine (continuous_iff_continuousAt.2 fun y => ?_ : Continuous fun y => M.mot (pt y) b).neg
  exact ContinuousAt.comp (g := fun x => M.mot x b) (f := (pt : E → E))
    (continuousAt_mot_left (norm_pt_lt y) (norm_eq_of_mem_sphere b).le)
    (contDiff_pt (n := 0)).continuous.continuousAt

theorem continuous_gr_left (y : E) : Continuous fun b : Bary.Boundary E => M.gr b y :=
  ((continuousOn_mot (norm_pt_lt y)).comp_continuous continuous_subtype_val
    fun ξ => sphere_subset_closedBall ξ.2).neg

/-- The derivative of a Busemann function, in the chart and the frame. -/
theorem hasFDerivAt_busemann_pt (b : Bary.Boundary E) (y : E) :
    HasFDerivAt (fun z => M.lines.busemann b (pt z)) ((innerSL ℝ (M.gr b y)).comp (M.fr y)) y := by
  have hy := norm_pt_lt y
  have h1 : HasFDerivAt (M.lines.busemann (bd (M := M) hy b)) (innerSL ℝ (M.gr b y))
      (M.mot (pt y) (pt y)) := by
    have h := M.lines.hasFDerivAt_busemann (bd (M := M) hy b) Bary.zero_mem_ball
    rw [Bary.Lines.grad_zero] at h
    rw [mot_self hy]
    exact h
  have h2 : HasFDerivAt (fun z => M.lines.busemann (bd (M := M) hy b) (M.mot (pt y) (pt z)))
      ((innerSL ℝ (M.gr b y)).comp (M.fr y)) y :=
    HasFDerivAt.comp (g := M.lines.busemann (bd (M := M) hy b))
      (f := fun z => M.mot (pt y) (pt z)) y h1 (hasFDerivAt_fr y)
  have h3 : (fun z => M.lines.busemann (bd (M := M) hy b) (M.mot (pt y) (pt z))) =
      fun z => M.lines.busemann b (pt z) + -M.lines.busemann b (pt y) := funext fun z => by
    rw [busemann_mot hy (norm_pt_lt z), sub_eq_add_neg]
  rw [h3] at h2
  exact (hasFDerivAt_add_const_iff _).1 h2

theorem busemann_sub_le (b : Bary.Boundary E) (y z : E) :
    M.lines.busemann b (pt y) - M.lines.busemann b (pt z) ≤ M.dst y z := by
  have h1 := neg_busemann_le (M := M) (norm_mot_pt_lt (M := M) y z)
    (bd (M := M) (norm_pt_lt y) b)
  rw [busemann_mot (norm_pt_lt y) (norm_pt_lt z), neg_sub] at h1
  exact h1

theorem exists_busemann_sub_eq [Nontrivial E] (y z : E) : ∃ b : Bary.Boundary E,
    M.lines.busemann b (pt y) - M.lines.busemann b (pt z) = M.dst y z := by
  obtain ⟨ξ, hξ⟩ := exists_eq_norm_smul (M.mot (pt y) (pt z))
  have h1 := neg_busemann_eq (M := M) (norm_mot_pt_lt y z) hξ
  refine ⟨(bd (M := M) (norm_pt_lt y)).symm ξ, ?_⟩
  rw [← (bd (M := M) (norm_pt_lt y)).apply_symm_apply ξ,
    busemann_mot (norm_pt_lt y) (norm_pt_lt z), neg_sub] at h1
  exact h1

/-! ### The space -/

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

variable (M) in
/-- **The hyperbolic plane of a product that multiplies the norms, read in the chart.** Here `N ≥ 3`
is its dimension and `δ` the dimension of the lines. The volume entropy is `N + δ - 2`. -/
noncomputable def space (hN : 3 ≤ Module.finrank ℝ E) {δ : ℕ} (hδ : ∀ ξ : Bary.Boundary E,
    LinearMap.trace ℝ E (M.lines.proj ξ : E →ₗ[ℝ] E) = δ) : Deform.Space E (Bary.Boundary E) where
  dist := M.dst
  L := M.frEquiv
  β b y := M.lines.busemann b (pt y)
  u := M.gr
  ν y := M.lines.visual (vis0 E) (Module.finrank ℝ E + δ - 2) (pt y)
  h := Module.finrank ℝ E + δ - 2
  h_pos := by
    have h1 : (3 : ℝ) ≤ Module.finrank ℝ E := by exact_mod_cast hN
    have h2 : (0 : ℝ) ≤ δ := Nat.cast_nonneg δ
    linarith
  prob y := isProbabilityMeasure_visual (by omega) hδ rfl (norm_pt_lt y)
  noAtoms y := ⟨fun ξ => visual_singleton (by omega) _ _ ξ⟩
  ac y z := visual_absolutelyContinuous _ _ (norm_pt_lt z)
  L_cont := by
    simp only [coe_frEquiv]
    exact continuous_fr
  L_det y := by
    rw [coe_frEquiv]
    exact det_fr_pos y
  norm_u := norm_gr
  u_cont := continuous_gr
  u_meas y := (continuous_gr_left y).measurable
  deriv_β b y := by
    rw [coe_frEquiv]
    exact hasFDerivAt_busemann_pt b y
  second_moment y v := by
    have h := integral_inner_sq_visual (M := M) (by omega) hδ rfl (norm_pt_lt y) v
    simp only [gr, inner_neg_left, neg_sq]
    exact h
  β_le := busemann_sub_le
  le_β y z ε hε := by
    haveI : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
    obtain ⟨b, hb⟩ := exists_busemann_sub_eq (M := M) y z
    refine visual_ne_zero_of_isOpen _ (norm_pt_lt y) (isOpen_lt continuous_const
      ((continuous_busemann_left (norm_pt_lt y)).sub
        (continuous_busemann_left (norm_pt_lt z)))) ⟨b, ?_⟩
    change M.dst y z - ε < M.lines.busemann b (pt y) - M.lines.busemann b (pt z)
    rw [hb]
    linarith
  path y z := by
    haveI : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
    obtain ⟨c, c', h0, h1, h⟩ := exists_path (M := M) y z
    refine ⟨c, c', h0, h1, fun t _ => ⟨(h t).1, ?_⟩⟩
    rw [frEquiv_apply]
    exact (h t).2
  proper := isCompact_dst_le
  dist_cont := continuous_dst
  dist_self := dst_self
  eq_of_dist _ _ := eq_of_dst

end Model

end QuaternionicCayleyMERigidity.Lib.Taut.Plane
