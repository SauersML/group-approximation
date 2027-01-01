/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import QuaternionicCayleyMERigidity.Taut.Boundary.PlaneIsom
public import QuaternionicCayleyMERigidity.Taut.Boundary.Statement
public import QuaternionicCayleyMERigidity.Taut.Ergodic.Statement
public import Mathlib.GroupTheory.GroupAction.Transitive
public import Mathlib.Order.Filter.AtTopBot.Archimedean

/-!
# Translations and unipotent elements of a hyperbolic plane

Points of the plane are read in the Siegel domain (`Model.siegel`). There `M.tra x` is the affine
map `tr (siegel x)`, and the distance is a quotient of the kernel by the heights
(`cosh_sq_siegel`). The geodesic from the centre to the pole consists of the points
`(e^{2t} + 1, 0)`.

* `northSouth`: the translation along this geodesic, and the unipotent elements that fix one of its
  ends. If `u` fixes the pole and keeps the heights, and the points `p` go to the pole and stay at a
  bounded distance from the geodesic, then `d(u p, p) → 0` (`tendsto_tra`).
* `isPretransitive_boundary`: the group is transitive on the sphere.
* `hasGauge_boundary`: the kernel `q` is multiplied by factors in one variable each.

The geometry is that of G. D. Mostow, *Strong rigidity of locally symmetric spaces*, Ann. of Math.
Stud. 78 (1973), § 19-21.
-/

set_option autoImplicit false

@[expose] public section

open Metric Set Filter Topology
open scoped RealInnerProductSpace

namespace QuaternionicCayleyMERigidity.Lib.Taut.Plane.Model

variable {E W V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {M : Model E W V}

/-! ### Siegel coordinates -/

variable (M) in
/-- A point of the plane in the Siegel domain. -/
noncomputable def siegel (y : E) : W × V := M.cay (M.φ (pt y))

theorem height_siegel_pos (y : E) : 0 < M.height (M.siegel y) := M.height_pos (norm_pt_lt y)

/-- Points of the closed ball, except the pole, are determined by their Siegel coordinates. -/
theorem eq_of_cay {p r : E} (hp : M.one - (M.φ p).1 ≠ 0) (hr : M.one - (M.φ r).1 ≠ 0)
    (h : M.cay (M.φ p) = M.cay (M.φ r)) : p = r := by
  have h1 := congrArg M.cayInv h
  rw [M.cayInv_cay hp, M.cayInv_cay hr] at h1
  exact M.φ.injective h1

theorem siegel_injective {y z : E} (h : M.siegel y = M.siegel z) : y = z := by
  have h1 : pt y = pt z :=
    eq_of_cay (M.reg_of_lt (norm_pt_lt y)) (M.reg_of_lt (norm_pt_lt z)) h
  rw [← ofPt_pt y, h1, ofPt_pt]

/-- Every point of the Siegel domain is a point of the plane. -/
theorem exists_siegel {w : W × V} (hw : 0 < M.height w) : ∃ x : E, M.siegel x = w := by
  have h1 : w.1 ≠ 0 := M.fst_ne_zero hw.le
  have h2 : M.φ (M.φ.symm (M.cayInv w)) = M.cayInv w := M.φ.apply_symm_apply _
  have h3 : M.one - (M.cayInv w).1 ≠ 0 := by
    rw [M.one_sub_cayInv]
    exact Comp.ivs_ne_zero h1
  have h4 := M.height_cay h3
  rw [M.cay_cayInv h1] at h4
  have h5 := M.norm_sq_eq (M.φ.symm (M.cayInv w))
  rw [h2] at h5
  rw [← h5] at h4
  have h6 : 0 < 1 - ‖M.φ.symm (M.cayInv w)‖ ^ 2 := by
    rw [← h4]
    exact mul_pos hw (pow_pos (norm_pos_iff.2 h3) 2)
  have h7 : ‖M.φ.symm (M.cayInv w)‖ < 1 := by
    nlinarith [norm_nonneg (M.φ.symm (M.cayInv w))]
  refine ⟨ofPt (M.φ.symm (M.cayInv w)), ?_⟩
  rw [siegel, pt_ofPt h7, h2, M.cay_cayInv h1]

/-- The maps `tra x` are affine in the Siegel domain, also on its boundary. -/
theorem cay_mot_inv (x : E) {p : E} (hp : ‖p‖ ≤ 1) (h : M.one - (M.φ p).1 ≠ 0) :
    M.one - (M.φ (M.mot (M.mot (pt x) 0) p)).1 ≠ 0 ∧
      M.cay (M.φ (M.mot (M.mot (pt x) 0) p)) = M.tr (M.siegel x) (M.cay (M.φ p)) := by
  have hx := norm_pt_lt x
  have hy := norm_mot_zero (M := M) hx
  have h1 := (mot_spec (M := M) hy hp h).1
  have h2 := (mot_spec (M := M) hx (norm_mot_le (M := M) hy hp) h1).2
  rw [mot_mot_inv hx hp] at h2
  refine ⟨h1, ?_⟩
  rw [h2]
  exact (M.tr_trInv (height_siegel_pos x) _).symm

theorem siegel_tra (x z : E) :
    M.siegel (act (M.tra x) z) = M.tr (M.siegel x) (M.siegel z) := by
  have h := (cay_mot_inv (M := M) x (norm_pt_lt z).le (M.reg_of_lt (norm_pt_lt z))).2
  rw [← pt_tra] at h
  exact h

theorem height_siegel_tra (x z : E) : M.height (M.siegel (act (M.tra x) z)) =
    M.height (M.siegel x) * M.height (M.siegel z) := by
  rw [siegel_tra, M.height_tr (height_siegel_pos x)]

/-- The distance in the Siegel domain. -/
theorem cosh_sq_siegel (y z : E) : 4 * Real.cosh (M.dst y z) ^ 2 *
    (M.height (M.siegel y) * M.height (M.siegel z)) = M.ker (M.siegel y) (M.siegel z) := by
  have ry := M.reg_of_lt (norm_pt_lt y)
  have rz := M.reg_of_lt (norm_pt_lt z)
  have h1 := cosh_sq_dst (M := M) y z
  have h2 : M.height (M.siegel y) * ‖M.one - (M.φ (pt y)).1‖ ^ 2 = 1 - ‖pt y‖ ^ 2 := by
    rw [M.norm_sq_eq]
    exact M.height_cay ry
  have h3 : M.height (M.siegel z) * ‖M.one - (M.φ (pt z)).1‖ ^ 2 = 1 - ‖pt z‖ ^ 2 := by
    rw [M.norm_sq_eq]
    exact M.height_cay rz
  have h4 : ‖M.one - (M.φ (pt y)).1‖ ^ 2 * ‖M.one - (M.φ (pt z)).1‖ ^ 2 *
      M.ker (M.siegel y) (M.siegel z) = 4 * M.q (pt y) (pt z) := by
    rw [M.q_comm]
    exact M.ker_cay ry rz
  have h5 : ‖M.one - (M.φ (pt y)).1‖ ^ 2 * ‖M.one - (M.φ (pt z)).1‖ ^ 2 ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 (norm_ne_zero_iff.2 ry)) (pow_ne_zero 2 (norm_ne_zero_iff.2 rz))
  refine mul_left_cancel₀ h5 ?_
  linear_combination (4 * Real.cosh (M.dst y z) ^ 2 *
      (M.height (M.siegel z) * ‖M.one - (M.φ (pt z)).1‖ ^ 2)) * h2 +
    (4 * Real.cosh (M.dst y z) ^ 2 * (1 - ‖pt y‖ ^ 2)) * h3 + 4 * h1 - h4

/-! ### Two points of the same height -/

theorem one_add_sq_le_cosh {d : ℝ} (hd : 0 ≤ d) : 1 + d ^ 2 / 4 ≤ Real.cosh d := by
  have h1 := Real.quadratic_le_exp_of_nonneg hd
  have h2 := Real.one_sub_le_exp_neg d
  rw [Real.cosh_eq]
  linarith

theorem dst_sq_le {y z : E} {H B : ℝ} (hH : 0 < H) (hB : 0 ≤ B) (hy : M.height (M.siegel y) = H)
    (hz : M.height (M.siegel z) = H) (h : M.ker (M.siegel y) (M.siegel z) ≤ (2 * H + B) ^ 2) :
    M.dst y z ^ 2 ≤ 2 * (B / H) := by
  have h1 := one_add_sq_le_cosh (dst_nonneg (M := M) y z)
  have h2 := cosh_sq_siegel (M := M) y z
  rw [hy, hz] at h2
  have h3 : (2 * H * Real.cosh (M.dst y z)) ^ 2 ≤ (2 * H + B) ^ 2 := by
    refine le_trans (le_of_eq ?_) h
    rw [← h2]
    ring
  have h4 := (abs_le.1 (abs_le_of_sq_le_sq h3 (by linarith))).2
  have h5 : 2 * H * (1 + M.dst y z ^ 2 / 4) ≤ 2 * H * Real.cosh (M.dst y z) :=
    mul_le_mul_of_nonneg_left h1 (by linarith)
  rw [mul_div_assoc', le_div_iff₀ hH]
  linarith

theorem tendsto_zero_of_sq_le {ι : Type*} {l : Filter ι} {f g : ι → ℝ} (hf : ∀ i, 0 ≤ f i)
    (h : ∀ i, f i ^ 2 ≤ g i) (hg : Tendsto g l (𝓝 0)) : Tendsto f l (𝓝 0) := by
  have h1 := hg.sqrt
  rw [Real.sqrt_zero] at h1
  exact squeeze_zero hf (fun i => Real.le_sqrt_of_sq_le (h i)) h1

/-! ### The rays from the centre -/

/-- The point at distance `t` from the centre in the direction `b`. -/
noncomputable def ray (b : Bary.Boundary E) (t : ℝ) : E := ofPt (Real.tanh t • (b : E))

theorem pt_ray (b : Bary.Boundary E) (t : ℝ) : pt (ray b t) = Real.tanh t • (b : E) :=
  pt_ofPt (mem_ball_zero_iff.1 (Bary.tanh_smul_mem (norm_eq_of_mem_sphere b) t))

theorem ray_zero (b : Bary.Boundary E) : ray b 0 = 0 := by
  rw [ray, Real.tanh_zero, zero_smul, ofPt_zero]

theorem ray_neg (b : Bary.Boundary E) (t : ℝ) : ray b (-t) = -ray b t := by
  rw [ray, Real.tanh_neg, neg_smul, ofPt_neg, ray]

theorem continuous_ray : Continuous fun p : Bary.Boundary E × ℝ => ray p.1 p.2 := by
  have h1 : Continuous fun p : Bary.Boundary E × ℝ => Real.tanh p.2 • (p.1 : E) := by
    have h : Continuous Real.tanh := by
      rw [show Real.tanh = Real.sinh / Real.cosh from
        funext fun t => Real.tanh_eq_sinh_div_cosh t]
      exact Real.continuous_sinh.div Real.continuous_cosh fun t => (Real.cosh_pos t).ne'
    exact (h.comp continuous_snd).smul (continuous_subtype_val.comp continuous_fst)
  exact (contDiffOn_ofPt (n := 0)).continuousOn.comp_continuous h1 fun p =>
    Bary.tanh_smul_mem (norm_eq_of_mem_sphere p.1) p.2

theorem exp_mul_one_sub_tanh (t : ℝ) : (Real.exp (2 * t) + 1) * (1 - Real.tanh t) = 2 := by
  have h1 := tanh_mul_cosh t
  have h2 := Real.cosh_sub_sinh t
  have h3 : Real.exp t * Real.exp (-t) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have h4 : Real.exp (2 * t) = Real.exp t * Real.exp t := by rw [← Real.exp_add, two_mul]
  have h5 := Real.cosh_eq t
  refine mul_right_cancel₀ (Real.cosh_pos t).ne' ?_
  rw [h4]
  linear_combination (-(Real.exp t * Real.exp t + 1)) * h1 +
    (Real.exp t * Real.exp t + 1) * h2 + Real.exp t * h3 - 2 * h5

variable (M) in
/-- The geodesic from the centre to the pole. -/
theorem siegel_ray_pole (t : ℝ) :
    M.siegel (ray M.pole t) = ((Real.exp (2 * t) + 1) • M.one, 0) := by
  have h1 := exp_mul_one_sub_tanh t
  have h2 : 1 - Real.tanh t ≠ 0 := (sub_pos.2 (Real.tanh_lt_one t)).ne'
  have h3 : M.one - Real.tanh t • M.one = (1 - Real.tanh t) • M.one := by module
  have h4 : 2 * (‖(1 - Real.tanh t) • M.one‖ ^ 2)⁻¹ * (1 - Real.tanh t) =
      Real.exp (2 * t) + 1 := by
    rw [norm_smul, M.norm_one, mul_one, Real.norm_eq_abs, sq_abs]
    field_simp
    linarith
  rw [siegel, pt_ray, map_smul, φ_pole]
  refine Prod.ext ?_ ?_
  · change Comp.ivs (M.one - Real.tanh t • M.one) = _
    rw [h3, Comp.ivs, smul_smul, h4]
  · change (‖M.one - Real.tanh t • M.one‖ ^ 2)⁻¹ •
      M.mul (M.one - Real.tanh t • M.one) (Real.tanh t • (0 : V)) = 0
    rw [smul_zero, map_zero, smul_zero]

theorem height_axis (T : ℝ) : M.height ((T + 1) • M.one, 0) = T := by
  rw [Comp.height, real_inner_smul_left, M.inner_one_one, norm_zero]
  ring

theorem tra_ray_pole (s t : ℝ) :
    act (M.tra (ray M.pole s)) (ray M.pole t) = ray M.pole (s + t) := by
  refine siegel_injective (M := M) ?_
  have h : Real.exp (2 * (s + t)) = Real.exp (2 * s) * Real.exp (2 * t) := by
    rw [← Real.exp_add, mul_add]
  rw [siegel_tra, siegel_ray_pole, siegel_ray_pole, siegel_ray_pole, h, Comp.tr, height_axis]
  refine Prod.ext ?_ ?_
  · change Real.exp (2 * s) • ((Real.exp (2 * t) + 1) • M.one - M.one) +
      (Real.exp (2 * s) + 1) • M.one - Real.exp (2 * s) • M.one +
        (2 * √(Real.exp (2 * s))) • M.star (0 : V) (0 : V) = _
    rw [map_zero]
    module
  · change (0 : V) + √(Real.exp (2 * s)) • (0 : V) = 0
    rw [smul_zero, add_zero]

/-! ### The contraction -/

/-- A point at a bounded distance from the geodesic to the pole. -/
theorem near_axis {p : E} {t K : ℝ} (hK : Real.cosh (M.dst p (ray M.pole t)) ^ 2 ≤ K) :
    Real.exp (2 * t) ≤ 4 * K * M.height (M.siegel p) ∧
      ‖(M.siegel p).2‖ ^ 2 ≤ 2 * K * M.height (M.siegel p) := by
  have h0 := height_siegel_pos (M := M) p
  have hT := Real.exp_pos (2 * t)
  have h1 := cosh_sq_siegel (M := M) p (ray M.pole t)
  rw [siegel_ray_pole, height_axis] at h1
  have h2 : ⟪(M.siegel p).1, M.one⟫ = M.height (M.siegel p) + 1 + ‖(M.siegel p).2‖ ^ 2 := by
    rw [Comp.height]
    ring
  generalize Real.exp (2 * t) = T at hT h1 ⊢
  generalize M.siegel p = w at h0 h1 h2 ⊢
  have h3 : (M.height w + T + ‖w.2‖ ^ 2) ^ 2 ≤ M.ker w ((T + 1) • M.one, 0) := by
    have e1 : w.1 + M.conj ((T + 1) • M.one) - (2 : ℝ) • M.one - (2 : ℝ) • M.star (0 : V) w.2 =
        w.1 + (T - 1) • M.one := by
      rw [M.conj_smul, M.conj_one, map_zero, zero_apply]
      module
    have e2 : ⟪w.1 + (T - 1) • M.one, M.one⟫ = M.height w + T + ‖w.2‖ ^ 2 := by
      rw [inner_add_left, real_inner_smul_left, M.inner_one_one, h2]
      ring
    have e3 := abs_real_inner_le_norm (w.1 + (T - 1) • M.one) M.one
    rw [M.norm_one, mul_one, e2] at e3
    have e4 := pow_le_pow_left₀ (abs_nonneg _) e3 2
    rw [sq_abs] at e4
    change _ ≤ ‖w.1 + M.conj ((T + 1) • M.one) - (2 : ℝ) • M.one -
      (2 : ℝ) • M.star (0 : V) w.2‖ ^ 2
    rw [e1]
    exact e4
  have h4 : (M.height w + T + ‖w.2‖ ^ 2) ^ 2 ≤ 4 * K * M.height w * T := by
    refine h3.trans (h1.symm.le.trans ?_)
    have h5 := mul_le_mul_of_nonneg_right hK (mul_pos h0 hT).le
    linarith
  have h6 := sq_nonneg ‖w.2‖
  constructor
  · refine le_of_mul_le_mul_right ?_ hT
    nlinarith [mul_nonneg h0.le h6, mul_nonneg h0.le hT.le, mul_nonneg h6 hT.le,
      sq_nonneg (M.height w + ‖w.2‖ ^ 2)]
  · refine le_of_mul_le_mul_right ?_ hT
    nlinarith [mul_nonneg h0.le h6, mul_nonneg h0.le hT.le, sq_nonneg (M.height w), sq_nonneg T,
      sq_nonneg (‖w.2‖ ^ 2)]

/-- The displacement of a point by a unipotent element. -/
theorem ker_tra {x : E} (hx : M.height (M.siegel x) = 1) (p : E) :
    M.ker (M.siegel (act (M.tra x) p)) (M.siegel p) ≤ (2 * M.height (M.siegel p) +
      (‖(M.siegel x).1 - (2 : ℝ) • M.one‖ + 4 * ‖(M.siegel x).2‖ * ‖(M.siegel p).2‖)) ^ 2 := by
  have h0 := height_siegel_pos (M := M) p
  have h2 : ⟪(M.siegel p).1, M.one⟫ = M.height (M.siegel p) + 1 + ‖(M.siegel p).2‖ ^ 2 := by
    rw [Comp.height]
    ring
  rw [siegel_tra]
  generalize M.siegel x = w at hx ⊢
  generalize M.siegel p = r at h0 h2 ⊢
  have e1 : (M.tr w r).1 + M.conj r.1 - (2 : ℝ) • M.one - (2 : ℝ) • M.star r.2 (M.tr w r).2 =
      (2 * M.height r) • M.one + (w.1 - (2 : ℝ) • M.one) +
        (2 : ℝ) • (M.star w.2 r.2 - M.star r.2 w.2) := by
    simp only [Comp.tr, hx, Real.sqrt_one, one_smul, mul_one, map_add, M.star_self, Comp.conj, h2]
    module
  have n1 : ‖(2 * M.height r) • M.one‖ = 2 * M.height r := by
    rw [norm_smul, M.norm_one, mul_one, Real.norm_of_nonneg (by linarith)]
  have n2 : ‖(2 : ℝ) • (M.star w.2 r.2 - M.star r.2 w.2)‖ ≤ 4 * ‖w.2‖ * ‖r.2‖ := by
    have h3 := norm_sub_le (M.star w.2 r.2) (M.star r.2 w.2)
    rw [M.norm_star, M.norm_star] at h3
    rw [norm_smul, Real.norm_of_nonneg zero_le_two]
    linarith
  rw [Comp.ker, e1]
  refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
  have h4 := norm_add_le ((2 * M.height r) • M.one + (w.1 - (2 : ℝ) • M.one))
    ((2 : ℝ) • (M.star w.2 r.2 - M.star r.2 w.2))
  have h5 := norm_add_le ((2 * M.height r) • M.one) (w.1 - (2 : ℝ) • M.one)
  linarith

/-- **The contraction.** A unipotent element that fixes the pole moves points less and less, if they
go to the pole at a bounded distance from a geodesic. -/
theorem tendsto_tra {x : E} (hx : M.height (M.siegel x) = 1) {ι : Type*} {l : Filter ι}
    {p : ι → E} {t : ι → ℝ} {D : ℝ} (ht : Tendsto t l atTop)
    (hp : ∀ i, M.dst (p i) (ray M.pole (t i)) = D) :
    Tendsto (fun i => M.dst (act (M.tra x) (p i)) (p i)) l (𝓝 0) := by
  obtain ⟨K, hK⟩ : ∃ K, K = Real.cosh D ^ 2 := ⟨_, rfl⟩
  have hK0 : 0 < K := by
    rw [hK]
    exact pow_pos (Real.cosh_pos D) 2
  obtain ⟨b, hb⟩ : ∃ b, b = ‖(M.siegel x).1 - (2 : ℝ) • M.one‖ := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, c = ‖(M.siegel x).2‖ := ⟨_, rfl⟩
  have hb0 : 0 ≤ b := by
    rw [hb]
    exact norm_nonneg _
  have hc0 : 0 ≤ c := by
    rw [hc]
    exact norm_nonneg _
  refine tendsto_zero_of_sq_le (g := fun i => 2 * (4 * K * b * Real.exp (-t i) ^ 2 +
    12 * K * c * Real.exp (-t i))) (fun i => dst_nonneg _ _) (fun i => ?_) ?_
  · have h0 := height_siegel_pos (M := M) (p i)
    obtain ⟨h1, h2⟩ := near_axis (M := M) (p := p i) (t := t i) (K := K) (by rw [hp i, hK])
    have h3 := ker_tra (M := M) hx (p i)
    rw [← hb, ← hc] at h3
    have h4 : M.height (M.siegel (act (M.tra x) (p i))) = M.height (M.siegel (p i)) := by
      rw [height_siegel_tra, hx, one_mul]
    have hn := norm_nonneg (M.siegel (p i)).2
    refine (dst_sq_le h0 (by positivity) h4 rfl h3).trans
      (mul_le_mul_of_nonneg_left ?_ zero_le_two)
    rw [div_le_iff₀ h0]
    have he := Real.exp_pos (t i)
    have he' := Real.exp_pos (-t i)
    have h5 : Real.exp (t i) * Real.exp (-t i) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have h6 : Real.exp (2 * t i) = Real.exp (t i) ^ 2 := by rw [two_mul, Real.exp_add, sq]
    rw [h6] at h1
    generalize M.height (M.siegel (p i)) = h at h0 h1 h2 ⊢
    generalize ‖(M.siegel (p i)).2‖ = n at h2 hn ⊢
    generalize Real.exp (t i) = e at he h1 h5
    generalize Real.exp (-t i) = f at he' h5 ⊢
    -- the two terms
    have k1 : 1 ≤ 4 * K * h * f ^ 2 := by
      have h7 := mul_le_mul_of_nonneg_right h1 (sq_nonneg f)
      have h8 : e ^ 2 * f ^ 2 = 1 := by rw [← mul_pow, h5, one_pow]
      linarith
    have k2 : n ≤ 3 * K * h * f := by
      have h7 : (n * e) ^ 2 ≤ (3 * K * h) ^ 2 := by
        have h8 := mul_le_mul h2 h1 (sq_nonneg e) (by positivity)
        nlinarith [sq_nonneg (K * h)]
      have h9 := (abs_le.1 (abs_le_of_sq_le_sq h7 (by positivity))).2
      have h10 := mul_le_mul_of_nonneg_right h9 he'.le
      have h11 : n * e * f = n := by rw [mul_assoc, h5, mul_one]
      linarith
    have k3 := mul_le_mul_of_nonneg_left k1 hb0
    have k4 := mul_le_mul_of_nonneg_left k2 (mul_nonneg zero_le_four hc0)
    linarith
  · have h1 : Tendsto (fun i => Real.exp (-t i)) l (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp ht
    have h2 := (((h1.pow 2).const_mul (4 * K * b)).add (h1.const_mul (12 * K * c))).const_mul 2
    have h3 : 2 * (4 * K * b * 0 ^ 2 + 12 * K * c * 0) = 0 := by ring
    rw [h3] at h2
    exact h2

/-! ### Boundary points -/

section Boundary

variable [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
theorem reg_of_ne_pole {b : Bary.Boundary E} (h : b ≠ M.pole) : M.one - (M.φ b).1 ≠ 0 :=
  fun h0 => h (Subtype.ext (M.φ.injective (by
    obtain ⟨h1, h2, -⟩ := M.pole_of_not_reg (norm_eq_of_mem_sphere b).le h0
    rw [φ_pole]
    exact Prod.ext h1 h2)))

theorem coe_sym_pole : ((M.sym • M.pole : Bary.Boundary E) : E) = -(M.pole : E) :=
  coe_sym_smul M.pole

theorem fst_sym_pole : M.one - (M.φ (M.sym • M.pole : Bary.Boundary E)).1 = (2 : ℝ) • M.one := by
  rw [coe_sym_pole, map_neg, φ_pole]
  change M.one - -M.one = (2 : ℝ) • M.one
  module

theorem reg_sym_pole : M.one - (M.φ (M.sym • M.pole : Bary.Boundary E)).1 ≠ 0 := by
  rw [fst_sym_pole, ← norm_ne_zero_iff, norm_smul, M.norm_one]
  norm_num

theorem pole_ne_sym : M.pole ≠ M.sym • M.pole := fun h => by
  have h1 := reg_sym_pole (M := M)
  rw [← h, φ_pole] at h1
  exact h1 (sub_self _)

theorem cay_sym_pole : M.cay (M.φ (M.sym • M.pole : Bary.Boundary E)) = (M.one, 0) := by
  refine Prod.ext ?_ ?_
  · change Comp.ivs (M.one - (M.φ (M.sym • M.pole : Bary.Boundary E)).1) = M.one
    rw [fst_sym_pole, Comp.ivs, norm_smul, M.norm_one, smul_smul]
    norm_num
  · change (‖M.one - (M.φ (M.sym • M.pole : Bary.Boundary E)).1‖ ^ 2)⁻¹ •
      M.mul (M.one - (M.φ (M.sym • M.pole : Bary.Boundary E)).1)
        (M.φ (M.sym • M.pole : Bary.Boundary E)).2 = 0
    have h : (M.φ (M.sym • M.pole : Bary.Boundary E)).2 = 0 := by
      rw [coe_sym_pole, map_neg, φ_pole]
      exact neg_zero
    rw [h, map_zero, smul_zero]

/-- The action of `tra x` on the sphere, in Siegel coordinates. -/
theorem cay_tra_smul (x : E) {b : Bary.Boundary E} (h : M.one - (M.φ b).1 ≠ 0) :
    M.one - (M.φ (M.tra x • b : Bary.Boundary E)).1 ≠ 0 ∧
      M.cay (M.φ (M.tra x • b : Bary.Boundary E)) = M.tr (M.siegel x) (M.cay (M.φ b)) := by
  rw [coe_tra_smul]
  exact cay_mot_inv x (norm_eq_of_mem_sphere b).le h

/-- Translations along the geodesic fix its other end. -/
theorem tra_ray_smul_sym (t : ℝ) :
    M.tra (ray M.pole t) • M.sym • M.pole = M.sym • M.pole := by
  obtain ⟨h1, h2⟩ := cay_tra_smul (M := M) (ray M.pole t) reg_sym_pole
  refine Subtype.ext (eq_of_cay h1 reg_sym_pole (h2.trans ?_))
  rw [cay_sym_pole, siegel_ray_pole, Comp.tr, height_axis]
  refine Prod.ext ?_ ?_
  · change Real.exp (2 * t) • (M.one - M.one) + (Real.exp (2 * t) + 1) • M.one -
      Real.exp (2 * t) • M.one + (2 * √(Real.exp (2 * t))) • M.star (0 : V) (0 : V) = M.one
    rw [map_zero]
    module
  · change (0 : V) + √(Real.exp (2 * t)) • (0 : V) = 0
    rw [smul_zero, add_zero]

/-- The unipotent elements that fix the pole are transitive on the other points of the sphere. -/
theorem exists_unipotent {b : Bary.Boundary E} (h : b ≠ M.pole) :
    ∃ x : E, M.height (M.siegel x) = 1 ∧ M.tra x • M.sym • M.pole = b := by
  have hb := reg_of_ne_pole h
  have h0 : M.height (M.cay (M.φ b)) = 0 := by
    have h1 := M.height_cay hb
    rw [← M.norm_sq_eq, norm_eq_of_mem_sphere b, one_pow, sub_self] at h1
    exact (mul_eq_zero.1 h1).resolve_right (pow_ne_zero 2 (norm_ne_zero_iff.2 hb))
  have h2 : M.height ((M.cay (M.φ b)).1 + M.one, (M.cay (M.φ b)).2) = 1 := by
    rw [Comp.height] at h0 ⊢
    rw [inner_add_left, M.inner_one_one]
    linarith
  obtain ⟨x, hx⟩ := exists_siegel (M := M) (w := ((M.cay (M.φ b)).1 + M.one, (M.cay (M.φ b)).2))
    (by rw [h2]; exact one_pos)
  refine ⟨x, by rw [hx, h2], ?_⟩
  obtain ⟨h3, h4⟩ := cay_tra_smul (M := M) x reg_sym_pole
  refine Subtype.ext (eq_of_cay h3 hb (h4.trans ?_))
  rw [cay_sym_pole, hx, Comp.tr, h2]
  refine Prod.ext ?_ ?_
  · change (1 : ℝ) • (M.one - M.one) + ((M.cay (M.φ b)).1 + M.one) - (1 : ℝ) • M.one +
      (2 * √(1 : ℝ)) • M.star (M.cay (M.φ b)).2 (0 : V) = (M.cay (M.φ b)).1
    rw [map_zero]
    module
  · change (M.cay (M.φ b)).2 + √(1 : ℝ) • (0 : V) = (M.cay (M.φ b)).2
    rw [smul_zero, add_zero]

/-! ### The translation and its two ends -/

omit [FiniteDimensional ℝ E] in
theorem act_pow_ray (n : ℕ) (t : ℝ) :
    act (M.tra (ray M.pole 1) ^ n) (ray M.pole t) = ray M.pole (n + t) := by
  induction n with
  | zero => rw [pow_zero, act_one, Nat.cast_zero, zero_add]
  | succ n ih =>
    rw [pow_succ', act_mul, ih, tra_ray_pole]
    congr 1
    push_cast
    ring

omit [FiniteDimensional ℝ E] in
theorem act_pow_zero (n : ℕ) : act (M.tra (ray M.pole 1) ^ n) 0 = ray M.pole n := by
  have h := act_pow_ray (M := M) n 0
  rwa [ray_zero, add_zero] at h

omit [FiniteDimensional ℝ E] in
theorem act_pow_inv_zero (n : ℕ) :
    act (M.tra (ray M.pole 1) ^ n)⁻¹ 0 = -ray M.pole n := by
  have h := act_pow_ray (M := M) n (-n)
  rw [add_neg_cancel, ray_zero] at h
  rw [← ray_neg, ← h, act_inv_act]

omit [FiniteDimensional ℝ E] in
theorem tendsto_one_iff {ι : Type*} {l : Filter ι} {f : ι → M.Isom} :
    Tendsto f l (𝓝 1) ↔ ∀ x : E, Tendsto (fun i => M.dst (act (f i) x) x) l (𝓝 0) :=
  IsomGroup.tendsto_iff.trans (forall_congr' fun _ => tendsto_iff_dist_tendsto_zero)

variable (M) in
/-- **A translation, its two ends, and the unipotent elements that it contracts.** -/
noncomputable def northSouth : Ergodic.NorthSouth M.Isom (Bary.Boundary E) where
  a := M.tra (ray M.pole 1)
  p := M.pole
  q := M.sym • M.pole
  ne := pole_ne_sym
  smul_p := tra_smul_pole _
  smul_q := tra_ray_smul_sym 1
  exists_fix_p b hb := by
    obtain ⟨x, hx, hxb⟩ := exists_unipotent hb
    refine ⟨M.tra x, tra_smul_pole x, hxb, tendsto_one_iff.2 fun y => ?_⟩
    have h1 := tendsto_tra (M := M) hx (p := fun n : ℕ => act (M.tra (ray M.pole 1) ^ n) y)
      (t := fun n : ℕ => (n : ℝ)) (D := M.dst y 0) tendsto_natCast_atTop_atTop fun n => by
        rw [← act_pow_zero, dst_act]
    refine h1.congr fun n => ?_
    rw [act_mul, act_mul, ← dst_act (M.tra (ray M.pole 1) ^ n)
      (act (M.tra (ray M.pole 1) ^ n)⁻¹ _) y, act_act_inv]
  exists_fix_q b hb := by
    have hb' : M.sym • b ≠ M.pole := fun h => hb (by rw [← h, sym_smul_sym_smul])
    obtain ⟨x, hx, hxb⟩ := exists_unipotent hb'
    refine ⟨M.sym * M.tra x * M.sym, ?_, ?_, tendsto_one_iff.2 fun y => ?_⟩
    · rw [mul_smul, mul_smul, sym_smul_sym_smul, tra_smul_pole]
    · rw [mul_smul, mul_smul, hxb, sym_smul_sym_smul]
    have h1 := tendsto_tra (M := M) hx
      (p := fun n : ℕ => act M.sym (act (M.tra (ray M.pole 1) ^ n)⁻¹ y))
      (t := fun n : ℕ => (n : ℝ)) (D := M.dst y 0) tendsto_natCast_atTop_atTop fun n => by
        have h2 : ray M.pole n = act M.sym (act (M.tra (ray M.pole 1) ^ n)⁻¹ 0) := by
          rw [act_pow_inv_zero, act_sym, neg_neg]
        rw [h2, dst_act, dst_act]
    refine h1.congr fun n => ?_
    have h3 : ∀ z : E, act M.sym (act M.sym z) = z := fun z => neg_neg z
    generalize M.tra (ray M.pole 1) ^ n = g
    rw [act_mul, act_mul, act_mul, act_mul]
    calc M.dst (act (M.tra x) (act M.sym (act g⁻¹ y))) (act M.sym (act g⁻¹ y)) =
          M.dst (act M.sym (act (M.tra x) (act M.sym (act g⁻¹ y))))
            (act M.sym (act M.sym (act g⁻¹ y))) := (dst_act _ _ _).symm
      _ = M.dst (act g (act M.sym (act (M.tra x) (act M.sym (act g⁻¹ y))))) y := by
          rw [h3, ← dst_act g _ (act g⁻¹ y), act_act_inv]

/-- The group is transitive on the sphere. -/
theorem isPretransitive_boundary : MulAction.IsPretransitive M.Isom (Bary.Boundary E) := by
  refine (MulAction.isPretransitive_iff_base (M.sym • M.pole)).2 fun b => ?_
  by_cases h : b = M.pole
  · exact ⟨M.sym, by rw [sym_smul_sym_smul, h]⟩
  · obtain ⟨x, -, hx⟩ := exists_unipotent h
    exact ⟨M.tra x, hx⟩

/-! ### The gauge -/

omit [FiniteDimensional ℝ E] in
theorem q_boundary_eq_zero (b c : Bary.Boundary E) : M.q b c = 0 ↔ b = c := by
  constructor
  · intro h
    have h1 := M.inner_sq_le_form (b : E) c
    rw [M.q_eq] at h
    have h2 : (1 - ⟪(b : E), c⟫) ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
    have h3 := (pow_eq_zero_iff two_ne_zero).1 h2
    have h4 : ⟪(b : E), c⟫ = 1 := by linarith
    exact Subtype.ext ((inner_eq_one_iff_of_norm_eq_one (𝕜 := ℝ) (norm_eq_of_mem_sphere b)
      (norm_eq_of_mem_sphere c)).1 h4)
  · rintro rfl
    rw [M.q_self, norm_eq_of_mem_sphere b]
    norm_num

omit [FiniteDimensional ℝ E] in
theorem q_boundary_nonneg (b c : Bary.Boundary E) : 0 ≤ M.q b c := by
  have h1 := M.inner_sq_le_form (b : E) c
  rw [M.q_eq]
  linarith [sq_nonneg (1 - ⟪(b : E), c⟫)]

variable (M) in
/-- **The gauge on the sphere.** -/
theorem hasGauge_boundary : Boundary.HasGauge M.Isom (Bary.Boundary E) := by
  refine ⟨fun b c => M.q b c, ?_, q_boundary_nonneg, q_boundary_eq_zero, fun g => ?_⟩
  · exact M.continuous_q.comp (f := fun p : Bary.Boundary E × Bary.Boundary E =>
      ((p.1 : E), (p.2 : E))) (by fun_prop)
  · -- `g` is `tra x` after an isometry `k` that fixes the centre
    obtain ⟨x, hx⟩ : ∃ x : E, x = act g 0 := ⟨_, rfl⟩
    have hk : act ((M.tra x)⁻¹ * g) 0 = 0 := by
      have h := act_inv_act (M.tra x) 0
      rwa [act_tra_zero, hx, ← act_mul, ← hx] at h
    obtain ⟨A, -, hA, hq⟩ := exists_linear_of_fix _ hk
    have hy := norm_mot_zero (M := M) (norm_pt_lt x)
    have hg : ∀ b : Bary.Boundary E, ((g • b : Bary.Boundary E) : E) =
        M.mot (M.mot (pt x) 0) (A b) := fun b => by
      rw [← hA, ← coe_tra_smul, smul_smul, mul_inv_cancel_left]
    have hn : ∀ b : Bary.Boundary E, ‖A b‖ ≤ 1 := fun b =>
      ((A.norm_map b).trans (norm_eq_of_mem_sphere b)).le
    have hp : ∀ b : Bary.Boundary E, 0 < M.q (M.mot (pt x) 0) (A b) := fun b =>
      M.q_pos hy (hn b)
    refine ⟨fun b => (1 - ‖M.mot (pt x) 0‖ ^ 2) / M.q (M.mot (pt x) 0) (A b),
      fun b => div_pos (one_sub_sq_pos' hy) (hp b), fun b c => ?_⟩
    have h := q_mot (M := M) hy (hn b) (hn c)
    rw [hq] at h
    change M.q (g • b : Bary.Boundary E) (g • c : Bary.Boundary E) = _
    rw [hg, hg, div_mul_div_comm, div_mul_eq_mul_div,
      eq_div_iff (mul_pos (hp b) (hp c)).ne', h]
    ring

end Boundary

end QuaternionicCayleyMERigidity.Lib.Taut.Plane.Model
