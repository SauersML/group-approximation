import GroupApproximation.Taut.Frame.PlaneICC
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Topology.Algebra.MulAction

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# The horospheres of a hyperbolic plane

`M` is a hyperbolic plane over a product that multiplies the norms, for example the Cayley
hyperbolic plane, and `M.Isom` is its isometry group. A point of the plane is read in the Siegel
domain as a pair `w` (`Model.siegel`), and the centre is `(2, 0)`. Here are, for the stabiliser of
the pole,

* the translations `trl s`, which are `(ζ + 1, x) ↦ (exp (-s) ^ 2 ζ + 1, exp (-s) x)`;
* the level `lev g = -(1/2) log (height (g 0))`, a homomorphism on the stabiliser (`lev_mul`);
* the gauge `gau g = √‖w₁ - 2‖` for `w = g 0`. On the elements of level 0 it satisfies
  `gau (u v) ≤ gau u + gau v` (`gau_mul_le`), and `trl s` multiplies it by `exp (-s)`
  (`gau_conj`).

An element that fixes the pole and the centre does not change `‖w₁‖`, `‖w₁ - 1‖` and the height, and
so it does not change the gauge. The gauge is that of A. Korányi, and the inequality is due to
J. Cygan (1981) for the groups of type H of A. Kaplan.

The reflection in the centre turns the translations around (`sym_conj`). In the Siegel domain it is
the inversion `(ζ + 1, x) ↦ (ζ⁻¹ + 1, - ζ⁻¹ x)` (`siegel_neg`).
-/

open Metric Set Filter Topology
open scoped RealInnerProductSpace

namespace GroupApproximation.Taut.Cusp.Siegel

open Plane Plane.Model Plane.Comp

variable {E W V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {M : Model E W V}

/-! ### The centre -/

theorem isom_ext {g h : M.Isom} (H : ∀ y, act g y = act h y) : g = h := IsometryEquiv.ext H

theorem siegel_zero : M.siegel (0 : E) = ((2 : ℝ) • M.one, 0) := by
  rw [siegel, pt_zero, map_zero, M.cay_zero]

theorem ker_two (w : W × V) : M.ker w ((2 : ℝ) • M.one, 0) = ‖w.1‖ ^ 2 := by
  have h0 : M.star (0 : V) w.2 = 0 := by
    exact congrArg (fun T : V →L[ℝ] W => T _) (map_zero M.star)
  have e : w.1 + M.conj ((2 : ℝ) • M.one) - (2 : ℝ) • M.one - (2 : ℝ) • M.star (0 : V) w.2 =
      w.1 := by
    rw [M.conj_smul, M.conj_one, h0]
    module
  change ‖w.1 + M.conj ((2 : ℝ) • M.one) - (2 : ℝ) • M.one - (2 : ℝ) • M.star (0 : V) w.2‖ ^ 2 = _
  rw [e]

theorem ker_one (w : W × V) : M.ker w (M.one, 0) = ‖w.1 - M.one‖ ^ 2 := by
  have h0 : M.star (0 : V) w.2 = 0 := by
    exact congrArg (fun T : V →L[ℝ] W => T _) (map_zero M.star)
  have e : w.1 + M.conj M.one - (2 : ℝ) • M.one - (2 : ℝ) • M.star (0 : V) w.2 =
      w.1 - M.one := by
    rw [M.conj_one, h0]
    module
  change ‖w.1 + M.conj M.one - (2 : ℝ) • M.one - (2 : ℝ) • M.star (0 : V) w.2‖ ^ 2 = _
  rw [e]

theorem norm_sub_two_sq (z : W) :
    ‖z - (2 : ℝ) • M.one‖ ^ 2 = 2 * ‖z - M.one‖ ^ 2 - ‖z‖ ^ 2 + 2 := by
  have h := parallelogram_law_with_norm ℝ (z - M.one) M.one
  have e : z - M.one - M.one = z - (2 : ℝ) • M.one := by module
  rw [sub_add_cancel, e, M.norm_one] at h
  linarith

/-- On the horosphere through the centre the second coordinate is bounded by the gauge. -/
theorem sq_snd {w : W × V} (h : M.height w = 1) :
    ‖w.2‖ ^ 2 = ⟪w.1 - (2 : ℝ) • M.one, M.one⟫ := by
  rw [Comp.height] at h
  rw [inner_sub_left, real_inner_smul_left, M.inner_one_one]
  linarith

theorem sq_snd_le {w : W × V} (h : M.height w = 1) : ‖w.2‖ ^ 2 ≤ ‖w.1 - (2 : ℝ) • M.one‖ := by
  rw [sq_snd h]
  refine (real_inner_le_norm _ _).trans_eq ?_
  rw [M.norm_one, mul_one]

/-! ### The elements that fix the centre and the pole -/

section Fix

variable [FiniteDimensional ℝ E]

/-- An isometry that fixes the centre and the pole. -/
def Turns (k : M.Isom) : Prop := act k 0 = 0 ∧ k • M.pole = M.pole

variable {k : M.Isom}

theorem Turns.inv (h : Turns k) : Turns k⁻¹ := by
  refine ⟨?_, inv_smul_eq_iff.2 h.2.symm⟩
  have h1 := act_inv_act k 0
  rwa [h.1] at h1

theorem Turns.exists_linear (h : Turns k) : ∃ A : E ≃ₗᵢ[ℝ] E, (∀ y, pt (act k y) = A (pt y)) ∧
    A (M.pole : E) = M.pole ∧ ∀ p r, M.q (A p) (A r) = M.q p r := by
  obtain ⟨A, h1, h2, h3⟩ := exists_linear_of_fix k h.1
  refine ⟨A, h1, ?_, h3⟩
  rw [← h2, h.2]

theorem q_pole_left (r : E) : M.q (M.pole : E) r = ‖M.one - (M.φ r).1‖ ^ 2 :=
  M.q_pole (norm_eq_of_mem_sphere M.pole).le (by
    rw [φ_pole]
    exact sub_self _) r

theorem Turns.den (h : Turns k) (y : E) :
    ‖M.one - (M.φ (pt (act k y))).1‖ ^ 2 = ‖M.one - (M.φ (pt y)).1‖ ^ 2 := by
  obtain ⟨A, h1, h2, h3⟩ := h.exists_linear
  rw [← q_pole_left, ← q_pole_left, h1, ← h3 (M.pole : E) (pt y), h2]

theorem den_pos (y : E) : 0 < ‖M.one - (M.φ (pt y)).1‖ ^ 2 :=
  pow_pos (norm_pos_iff.2 (M.reg_of_lt (norm_pt_lt y))) 2

theorem Turns.height (h : Turns k) (y : E) :
    M.height (M.siegel (act k y)) = M.height (M.siegel y) := by
  obtain ⟨A, h1, -, -⟩ := h.exists_linear
  have e : ∀ z : E, M.height (M.siegel z) * ‖M.one - (M.φ (pt z)).1‖ ^ 2 = 1 - ‖pt z‖ ^ 2 :=
    fun z => by
      rw [M.norm_sq_eq]
      exact M.height_cay (M.reg_of_lt (norm_pt_lt z))
  have h2 := e (act k y)
  rw [h.den, h1, A.norm_map, ← e y] at h2
  exact mul_right_cancel₀ (den_pos y).ne' h2

theorem Turns.norm_fst (h : Turns k) (y : E) :
    ‖(M.siegel (act k y)).1‖ ^ 2 = ‖(M.siegel y).1‖ ^ 2 := by
  have h1 := cosh_sq_siegel (M := M) (act k y) 0
  have h2 := cosh_sq_siegel (M := M) y 0
  have h3 := dst_act k y 0
  rw [h.1] at h3
  rw [siegel_zero, ker_two, h.height, h3] at h1
  rw [siegel_zero, ker_two] at h2
  exact h1.symm.trans h2

theorem Turns.norm_sub_one (h : Turns k) (y : E) :
    ‖(M.siegel (act k y)).1 - M.one‖ ^ 2 = ‖(M.siegel y).1 - M.one‖ ^ 2 := by
  obtain ⟨A, h1, h2, h3⟩ := h.exists_linear
  have h4 : A ((M.sym • M.pole : Bary.Boundary E) : E) = (M.sym • M.pole : Bary.Boundary E) := by
    rw [coe_sym_pole, map_neg, h2]
  have e : ∀ z : E, ‖M.one - (M.φ (pt z)).1‖ ^ 2 *
      ‖M.one - (M.φ (M.sym • M.pole : Bary.Boundary E)).1‖ ^ 2 * ‖(M.siegel z).1 - M.one‖ ^ 2 =
        4 * M.q (M.sym • M.pole : Bary.Boundary E) (pt z) := fun z => by
    have h5 := M.ker_cay (M.reg_of_lt (norm_pt_lt z)) (reg_sym_pole (M := M))
    rw [cay_sym_pole, ker_one] at h5
    exact h5
  have h6 := e (act k y)
  have h7 : M.q (M.sym • M.pole : Bary.Boundary E) (A (pt y)) =
      M.q (M.sym • M.pole : Bary.Boundary E) (pt y) := by
    conv_lhs => rw [← h4]
    exact h3 _ _
  rw [h.den, h1, h7, ← e y] at h6
  exact mul_left_cancel₀ (mul_pos (den_pos y)
    (pow_pos (norm_pos_iff.2 (reg_sym_pole (M := M))) 2)).ne' h6

/-- **An element that fixes the centre and the pole keeps the gauge.** -/
theorem Turns.norm_sub_two (h : Turns k) (y : E) :
    ‖(M.siegel (act k y)).1 - (2 : ℝ) • M.one‖ = ‖(M.siegel y).1 - (2 : ℝ) • M.one‖ := by
  refine (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
  rw [norm_sub_two_sq, norm_sub_two_sq, h.norm_fst, h.norm_sub_one]

/-- An element that fixes the pole is an affine motion after an element that fixes the centre. -/
theorem exists_turns {g : M.Isom} (hg : g • M.pole = M.pole) :
    ∃ k, Turns k ∧ g = M.tra (act g 0) * k := by
  refine ⟨(M.tra (act g 0))⁻¹ * g, ⟨?_, ?_⟩, (mul_inv_cancel_left _ _).symm⟩
  · have h := act_inv_act (M.tra (act g 0)) 0
    rwa [act_tra_zero, ← act_mul] at h
  · rw [mul_smul, hg, inv_smul_eq_iff, tra_smul_pole]

/-- The action of an element that fixes the pole, in the Siegel domain. -/
theorem exists_tr {g : M.Isom} (hg : g • M.pole = M.pole) (y : E) :
    ∃ w, M.siegel (act g y) = M.tr (M.siegel (act g 0)) w ∧
      M.height w = M.height (M.siegel y) ∧
        ‖w.1 - (2 : ℝ) • M.one‖ = ‖(M.siegel y).1 - (2 : ℝ) • M.one‖ := by
  obtain ⟨k, hk, h⟩ := exists_turns hg
  refine ⟨M.siegel (act k y), ?_, hk.height y, hk.norm_sub_two y⟩
  rw [← siegel_tra, ← act_mul, ← h]

theorem height_act {g : M.Isom} (hg : g • M.pole = M.pole) (y : E) :
    M.height (M.siegel (act g y)) = M.height (M.siegel (act g 0)) * M.height (M.siegel y) := by
  obtain ⟨w, h1, h2, -⟩ := exists_tr hg y
  rw [h1, M.height_tr (height_siegel_pos _), h2]

end Fix

/-! ### The affine motions -/

theorem tra_mul_tra (x y : E) : M.tra x * M.tra y = M.tra (act (M.tra x) y) := by
  refine isom_ext fun z => siegel_injective (M := M) ?_
  rw [act_mul, siegel_tra, siegel_tra, siegel_tra, siegel_tra,
    M.tr_tr (height_siegel_pos x) (height_siegel_pos y)]

theorem tra_zero : M.tra (0 : E) = 1 := by
  have h := tra_mul_tra (M := M) 0 0
  rw [act_tra_zero] at h
  exact mul_eq_left.1 h

variable (M) in
/-- The point with given coordinates in the Siegel domain. -/
noncomputable def pnt (w : W × V) : E := ofPt (M.φ.symm (M.cayInv w))

theorem exists_pt_eq {w : W × V} (hw : 0 < M.height w) :
    ∃ x : E, M.siegel x = w ∧ M.φ.symm (M.cayInv w) = pt x := by
  obtain ⟨x, hx⟩ := exists_siegel (M := M) hw
  refine ⟨x, hx, ?_⟩
  rw [← hx, siegel, M.cayInv_cay (M.reg_of_lt (norm_pt_lt x)), M.φ.symm_apply_apply]

theorem siegel_pnt {w : W × V} (hw : 0 < M.height w) : M.siegel (pnt M w) = w := by
  obtain ⟨x, hx, h⟩ := exists_pt_eq hw
  rw [pnt, h, ofPt_pt, hx]

theorem continuous_siegel : Continuous (M.siegel : E → W × V) :=
  continuous_iff_continuousAt.2 fun y => (M.contDiffAt_cay (n := 0)
    ((M.φ.contDiff.comp contDiff_pt).contDiffAt (x := y))
      (M.reg_of_lt (norm_pt_lt y))).continuousAt

theorem continuousAt_pnt {w : W × V} (hw : 0 < M.height w) : ContinuousAt (pnt M) w := by
  obtain ⟨x, -, h⟩ := exists_pt_eq hw
  have h1 : ContinuousAt (fun w => M.φ.symm (M.cayInv w)) w :=
    M.φ.symm.continuous.continuousAt.comp
      (M.contDiffAt_cayInv (n := 0) contDiffAt_id (M.fst_ne_zero hw.le)).continuousAt
  have h2 : ContinuousAt (ofPt : E → E) (M.φ.symm (M.cayInv w)) :=
    (contDiffAt_ofPt (n := 0) (by
      rw [h]
      exact norm_pt_lt x)).continuousAt
  exact ContinuousAt.comp (g := (ofPt : E → E)) (f := fun w => M.φ.symm (M.cayInv w)) (x := w)
    h2 h1

theorem apply_eq_chart_symm (g : M.Isom) (z : M.Point) :
    g z = M.chart.symm (act g (M.chart z)) := rfl

theorem continuous_tra : Continuous (M.tra : E → M.Isom) := by
  have hc : Continuous fun p : E × E => ofPt (M.mot (pt p.1) (pt p.2)) :=
    (contDiffOn_ofPt (n := 0)).continuousOn.comp_continuous
      (contDiff_joint (M := M) (n := 0)).continuous fun p =>
        mem_ball_zero_iff.2 (norm_mot_pt_lt (M := M) p.1 p.2)
  have h0 : Continuous fun x : E => (x, (0 : E)) := continuous_id.prodMk continuous_const
  have h6 := hc.comp h0
  have h1 : Continuous fun x : E => ofPt (M.mot (pt x) (pt (0 : E))) := h6
  have h3 : ∀ z : E, Continuous fun x : E => act (M.tra x) z := fun z => by
    have h2 : (fun x : E => act (M.tra x) z) =
        fun x : E => ofPt (M.mot (pt (ofPt (M.mot (pt x) (pt (0 : E))))) (pt z)) := by
      funext x
      rw [pt_ofPt (norm_mot_pt_lt (M := M) x 0), pt_zero]
      rw [← ofPt_pt (act (M.tra x) z), pt_tra]
    have h4 : Continuous fun x : E => (ofPt (M.mot (pt x) (pt (0 : E))), z) :=
      h1.prodMk continuous_const
    have h7 := hc.comp h4
    rw [h2]
    exact h7
  refine IsomGroup.continuous_iff.2 fun z => ?_
  have h5 : Continuous fun x : E => M.chart.symm (act (M.tra x) (M.chart z)) :=
    M.chart.symm.continuous.comp (h3 (M.chart z))
  exact h5.congr fun x => (apply_eq_chart_symm (M.tra x) z).symm

/-! ### The translations -/

variable (M) in
/-- The translations along the geodesic from the centre to the pole. -/
noncomputable def trl (s : ℝ) : M.Isom := M.tra (ray M.pole (-s))

theorem act_trl_zero (s : ℝ) : act (trl M s) 0 = ray M.pole (-s) := act_tra_zero _

theorem trl_add (s t : ℝ) : trl M (s + t) = trl M s * trl M t := by
  rw [trl, trl, trl, tra_mul_tra, tra_ray_pole, neg_add]

theorem continuous_trl : Continuous (trl M) := by
  have h1 : Continuous fun s : ℝ => (M.pole, -s) := continuous_const.prodMk continuous_neg
  have h0 := continuous_ray.comp h1
  have h2 : Continuous fun s : ℝ => ray M.pole (-s) := h0
  have h3 : Continuous fun s : ℝ => M.tra (ray M.pole (-s)) :=
    (continuous_tra (M := M)).comp h2
  have h4 : trl M = fun s : ℝ => M.tra (ray M.pole (-s)) := by
    funext s
    rw [trl]
  rw [h4]
  exact h3

/-- **The translations are dilations of the Siegel domain.** -/
theorem siegel_trl (s : ℝ) (y : E) : M.siegel (act (trl M s) y) =
    (Real.exp (-s) ^ 2 • ((M.siegel y).1 - M.one) + M.one, Real.exp (-s) • (M.siegel y).2) := by
  have h : Real.exp (2 * -s) = Real.exp (-s) ^ 2 := by rw [two_mul, Real.exp_add, sq]
  have h0 : M.star (0 : V) (M.siegel y).2 = 0 := by
    exact congrArg (fun T : V →L[ℝ] W => T _) (map_zero M.star)
  rw [trl, siegel_tra, siegel_ray_pole, Comp.tr, height_axis, h, Real.sqrt_sq (Real.exp_pos _).le]
  refine Prod.ext ?_ ?_
  · change Real.exp (-s) ^ 2 • ((M.siegel y).1 - M.one) + (Real.exp (-s) ^ 2 + 1) • M.one -
      Real.exp (-s) ^ 2 • M.one + (2 * Real.exp (-s)) • M.star (0 : V) (M.siegel y).2 = _
    rw [h0]
    module
  · exact zero_add _

theorem siegel_trl_zero (s : ℝ) :
    M.siegel (act (trl M s) 0) = ((Real.exp (-s) ^ 2 + 1) • M.one, 0) := by
  rw [siegel_trl, siegel_zero]
  refine Prod.ext ?_ (smul_zero _)
  change Real.exp (-s) ^ 2 • ((2 : ℝ) • M.one - M.one) + M.one = _
  module

theorem height_trl (s : ℝ) : M.height (M.siegel (act (trl M s) 0)) = Real.exp (-s) ^ 2 := by
  rw [siegel_trl_zero, height_axis]

/-- The reflection in the centre, in the Siegel domain. -/
theorem siegel_neg (y : E) : M.siegel (-y) =
    ((‖(M.siegel y).1 - M.one‖ ^ 2)⁻¹ • M.conj ((M.siegel y).1 - M.one) + M.one,
      -((‖(M.siegel y).1 - M.one‖ ^ 2)⁻¹ •
        M.mul (M.conj ((M.siegel y).1 - M.one)) (M.siegel y).2)) := by
  have hy := M.reg_of_lt (norm_pt_lt y)
  have hy' := M.reg_of_lt (norm_pt_lt (-y))
  have e0 : M.φ (pt (-y)) = -M.φ (pt y) := by rw [pt_neg, map_neg]
  have h1 : M.siegel y = M.cay (M.φ (pt y)) := rfl
  have h2 : M.siegel (-y) = M.cay (-M.φ (pt y)) := by rw [siegel, e0]
  rw [e0] at hy'
  rw [h2, h1]
  generalize M.φ (pt y) = p at hy hy' ⊢
  obtain ⟨k, v⟩ := p
  obtain ⟨η, rfl⟩ : ∃ η, k = M.one - η := ⟨M.one - k, (sub_sub_cancel _ _).symm⟩
  have e1 : M.one - (-(M.one - η, v) : W × V).1 = (2 : ℝ) • M.one - η := by
    change M.one - -(M.one - η) = _
    module
  have e2 : M.one - ((M.one - η, v) : W × V).1 = η := sub_sub_cancel _ _
  rw [e1] at hy'
  rw [e2] at hy
  obtain ⟨N, hN⟩ : ∃ N, N = ‖η‖ ^ 2 := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T, T = ‖(2 : ℝ) • M.one - η‖ ^ 2 := ⟨_, rfl⟩
  have hN0 : N ≠ 0 := by
    rw [hN]
    exact pow_ne_zero 2 (norm_ne_zero_iff.2 hy)
  have hT0 : T ≠ 0 := by
    rw [hT]
    exact pow_ne_zero 2 (norm_ne_zero_iff.2 hy')
  have hTe : T = 4 - 4 * ⟪η, M.one⟫ + N := by
    rw [hT, hN, norm_sub_sq_real, norm_smul, M.norm_one, real_inner_smul_left, real_inner_comm,
      Real.norm_of_nonneg zero_le_two]
    ring
  have c1 : M.cay (M.one - η, v) = ((2 * N⁻¹) • η, N⁻¹ • M.mul η v) := by
    rw [Comp.cay, e2, Comp.ivs, ← hN]
  have c2 : M.cay (-(M.one - η, v)) =
      ((2 * T⁻¹) • ((2 : ℝ) • M.one - η), T⁻¹ • M.mul ((2 : ℝ) • M.one - η) (-v)) := by
    have e3 : (-(M.one - η, v) : W × V).2 = -v := rfl
    rw [Comp.cay, e1, e3, Comp.ivs, ← hT]
  have hz : ‖(2 * N⁻¹) • η - M.one‖ ^ 2 = T * N⁻¹ := by
    rw [norm_sub_sq_real, norm_smul, mul_pow, ← hN, M.norm_one, real_inner_smul_left,
      Real.norm_eq_abs, sq_abs, hTe]
    field_simp
    ring
  have hzi : (T * N⁻¹)⁻¹ = T⁻¹ * N := by rw [mul_inv, inv_inv]
  have hzc : M.conj ((2 * N⁻¹) • η - M.one) = (2 * N⁻¹) • M.conj η - M.one := by
    rw [M.conj_sub, M.conj_smul, M.conj_one]
  rw [c1, c2]
  refine Prod.ext ?_ ?_
  · change (2 * T⁻¹) • ((2 : ℝ) • M.one - η) =
      (‖(2 * N⁻¹) • η - M.one‖ ^ 2)⁻¹ • M.conj ((2 * N⁻¹) • η - M.one) + M.one
    rw [hz, hzi, hzc, Comp.conj]
    generalize ⟪η, M.one⟫ = c at hTe ⊢
    have h4 : N * N⁻¹ = 1 := mul_inv_cancel₀ hN0
    have h5 : (T⁻¹ * N) • ((2 * N⁻¹) • ((2 * c) • M.one - η) - M.one) + M.one =
        T⁻¹ • ((N * N⁻¹) • (2 : ℝ) • ((2 * c) • M.one - η) - N • M.one) + M.one := by
      module
    rw [h5, h4, one_smul]
    calc (2 * T⁻¹) • ((2 : ℝ) • M.one - η) =
          T⁻¹ • ((2 : ℝ) • ((2 * c) • M.one - η) - N • M.one + (4 - 4 * c + N) • M.one) := by
          module
      _ = T⁻¹ • ((2 : ℝ) • ((2 * c) • M.one - η) - N • M.one) + M.one := by
          rw [← hTe, smul_add, inv_smul_smul₀ hT0]
  · change T⁻¹ • M.mul ((2 : ℝ) • M.one - η) (-v) = -((‖(2 * N⁻¹) • η - M.one‖ ^ 2)⁻¹ •
      M.mul (M.conj ((2 * N⁻¹) • η - M.one)) (N⁻¹ • M.mul η v))
    have h6 : ∀ (k l : W) (u : V), M.mul (k - l) u = M.mul k u - M.mul l u := fun k l u => by
      exact congrArg (fun T : V →L[ℝ] V => T u) (map_sub M.mul k l)
    rw [hz, hzi, hzc, h6, h6, M.mul_smul_fst, M.mul_smul_fst, M.one_mul, M.one_mul, map_smul,
      M.mul_conj_mul, ← hN, map_neg]
    have h4 : N⁻¹ * N = 1 := inv_mul_cancel₀ hN0
    have h7 : (T⁻¹ * N) • ((2 * N⁻¹) • N⁻¹ • N • v - N⁻¹ • M.mul η v) =
        (T⁻¹ * (N⁻¹ * N) * (N⁻¹ * N) * 2) • v - (T⁻¹ * (N⁻¹ * N)) • M.mul η v := by
      module
    rw [h7, h4]
    module

/-- **The reflection in the centre turns the translations around.** -/
theorem sym_conj (s : ℝ) : M.sym * trl M s * M.sym⁻¹ = trl M (-s) := by
  rw [mul_inv_eq_iff_eq_mul]
  refine isom_ext fun y => siegel_injective (M := M) ?_
  rw [act_mul, act_mul, act_sym, act_sym, siegel_neg, siegel_trl, siegel_trl, siegel_neg]
  obtain ⟨e, he⟩ : ∃ e, e = Real.exp (-s) := ⟨_, rfl⟩
  have he0 : e ≠ 0 := by
    rw [he]
    exact (Real.exp_pos _).ne'
  have he' : Real.exp (- -s) = e⁻¹ := by rw [he, Real.exp_neg (-s)]
  rw [he', ← he]
  generalize (M.siegel y).2 = x
  obtain ⟨ζ, hζ⟩ : ∃ ζ, ζ = (M.siegel y).1 - M.one := ⟨_, rfl⟩
  rw [← hζ]
  have e1 : (‖e ^ 2 • ζ‖ ^ 2)⁻¹ = (e⁻¹) ^ 4 * (‖ζ‖ ^ 2)⁻¹ := by
    rw [norm_smul, Real.norm_of_nonneg (sq_nonneg e), mul_pow, mul_inv, inv_pow]
    congr 2
    ring
  have e2 : (e⁻¹) ^ 4 * e ^ 2 = (e⁻¹) ^ 2 := by field_simp
  have e3 : (e⁻¹) ^ 4 * e ^ 2 * e = e⁻¹ := by field_simp
  refine Prod.ext ?_ ?_
  · change (‖e ^ 2 • ζ + M.one - M.one‖ ^ 2)⁻¹ • M.conj (e ^ 2 • ζ + M.one - M.one) + M.one =
      (e⁻¹) ^ 2 • ((‖ζ‖ ^ 2)⁻¹ • M.conj ζ + M.one - M.one) + M.one
    rw [add_sub_cancel_right, add_sub_cancel_right, e1, M.conj_smul, smul_smul, smul_smul]
    congr 2
    linear_combination (‖ζ‖ ^ 2)⁻¹ * e2
  · change -((‖e ^ 2 • ζ + M.one - M.one‖ ^ 2)⁻¹ • M.mul (M.conj (e ^ 2 • ζ + M.one - M.one))
      (e • x)) = e⁻¹ • -((‖ζ‖ ^ 2)⁻¹ • M.mul (M.conj ζ) x)
    rw [add_sub_cancel_right, e1, M.conj_smul, M.mul_smul_fst, map_smul, smul_neg, smul_smul,
      smul_smul, smul_smul]
    congr 2
    linear_combination (‖ζ‖ ^ 2)⁻¹ * e3

/-! ### The level -/

/-- The level of an element that fixes the pole. -/
noncomputable def lev (g : M.Isom) : ℝ := -(1 / 2) * Real.log (M.height (M.siegel (act g 0)))

theorem continuous_act_zero : Continuous fun g : M.Isom => act g (0 : E) :=
  continuous_act.comp (continuous_id.prodMk continuous_const)

theorem continuous_height : Continuous (M.height : W × V → ℝ) :=
  continuous_iff_continuousAt.2 fun _ => (M.contDiffAt_height (n := 0) contDiffAt_id).continuousAt

theorem continuous_lev : Continuous (lev : M.Isom → ℝ) :=
  continuous_const.mul ((continuous_height.comp
    (continuous_siegel.comp continuous_act_zero)).log fun _ => (height_siegel_pos _).ne')

theorem lev_eq_zero {g : M.Isom} (h : lev g = 0) : M.height (M.siegel (act g 0)) = 1 := by
  have h0 := height_siegel_pos (M := M) (act g 0)
  have h1 : Real.log (M.height (M.siegel (act g 0))) = 0 := by
    rw [lev] at h
    linarith
  rw [← Real.exp_log h0, h1, Real.exp_zero]

theorem lev_of_height {g : M.Isom} (h : M.height (M.siegel (act g 0)) = 1) : lev g = 0 := by
  rw [lev, h, Real.log_one, mul_zero]

theorem lev_trl (s : ℝ) : lev (trl M s) = s := by
  rw [lev, height_trl, Real.log_pow, Real.log_exp]
  push_cast
  ring

theorem lev_mul [FiniteDimensional ℝ E] {g : M.Isom} (hg : g • M.pole = M.pole) (h : M.Isom) :
    lev (g * h) = lev g + lev h := by
  rw [lev, act_mul, height_act hg, Real.log_mul (height_siegel_pos _).ne'
    (height_siegel_pos _).ne', lev, lev]
  ring

/-! ### The gauge -/

/-- The gauge of an element that keeps the horospheres. -/
noncomputable def gau (g : M.Isom) : ℝ := √‖(M.siegel (act g 0)).1 - (2 : ℝ) • M.one‖

theorem gau_nonneg (g : M.Isom) : 0 ≤ gau g := Real.sqrt_nonneg _

theorem sq_gau (g : M.Isom) : gau g ^ 2 = ‖(M.siegel (act g 0)).1 - (2 : ℝ) • M.one‖ :=
  Real.sq_sqrt (norm_nonneg _)

theorem continuous_gau : Continuous (gau : M.Isom → ℝ) :=
  ((continuous_fst.comp (continuous_siegel.comp continuous_act_zero)).sub
    continuous_const).norm.sqrt

theorem gau_eq_zero {g : M.Isom} (h : act g 0 = 0) : gau g = 0 := by
  rw [gau, h, siegel_zero, sub_self, norm_zero, Real.sqrt_zero]

theorem height_two : M.height ((2 : ℝ) • M.one, 0) = 1 := by
  have h := height_axis (M := M) 1
  rwa [one_add_one_eq_two] at h

theorem lev_eq_zero_of_fix {g : M.Isom} (h : act g 0 = 0) : lev g = 0 :=
  lev_of_height (by rw [h, siegel_zero, height_two])

theorem tr_fst {w w' : W × V} (h : M.height w = 1) : (M.tr w w').1 =
    (w.1 - (2 : ℝ) • M.one) + (w'.1 - (2 : ℝ) • M.one) + (2 : ℝ) • M.star w.2 w'.2 +
      (2 : ℝ) • M.one := by
  rw [Comp.tr, h, Real.sqrt_one]
  change (1 : ℝ) • (w'.1 - M.one) + w.1 - (1 : ℝ) • M.one + (2 * (1 : ℝ)) • M.star w.2 w'.2 = _
  module

section Laws

variable [FiniteDimensional ℝ E] {u v : M.Isom}

/-- **The gauge is a length** on the group of the elements that keep the horospheres. -/
theorem gau_mul_le (hu : u • M.pole = M.pole) (hu0 : lev u = 0) (hv0 : lev v = 0) :
    gau (u * v) ≤ gau u + gau v := by
  obtain ⟨w, h1, h2, h3⟩ := exists_tr hu (act v 0)
  have hw := lev_eq_zero hu0
  rw [lev_eq_zero hv0] at h2
  have n1 := sq_snd_le hw
  have n2 := sq_snd_le h2
  rw [h3, ← sq_gau] at n2
  rw [← sq_gau] at n1
  have m1 := abs_le_of_sq_le_sq n1 (gau_nonneg u)
  have m2 := abs_le_of_sq_le_sq n2 (gau_nonneg v)
  rw [abs_norm] at m1 m2
  refine Real.sqrt_le_iff.2 ⟨add_nonneg (gau_nonneg u) (gau_nonneg v), ?_⟩
  rw [act_mul, h1, tr_fst hw, add_sub_cancel_right]
  refine (norm_add_le _ _).trans ?_
  refine (add_le_add (norm_add_le _ _) le_rfl).trans ?_
  rw [h3, ← sq_gau, ← sq_gau, norm_smul, M.norm_star, Real.norm_of_nonneg zero_le_two]
  have m3 := mul_le_mul m1 m2 (norm_nonneg _) (gau_nonneg u)
  linarith [show (gau u + gau v) ^ 2 = gau u ^ 2 + gau v ^ 2 + 2 * (gau u * gau v) by ring]

theorem gau_inv (hu : u • M.pole = M.pole) (hu0 : lev u = 0) : gau u⁻¹ = gau u := by
  obtain ⟨k, hk, h⟩ := exists_turns hu
  obtain ⟨x, hx⟩ : ∃ x, x = act u 0 := ⟨_, rfl⟩
  have hw : M.height (M.siegel x) = 1 := by
    rw [hx]
    exact lev_eq_zero hu0
  rw [← hx] at h
  obtain ⟨y, hy⟩ : ∃ y, y = act (M.tra x)⁻¹ 0 := ⟨_, rfl⟩
  have h1 : act u⁻¹ 0 = act k⁻¹ y := by rw [h, mul_inv_rev, act_mul, hy]
  have h2 : M.tr (M.siegel x) (M.siegel y) = ((2 : ℝ) • M.one, 0) := by
    rw [← siegel_tra, hy, act_act_inv, siegel_zero]
  have h3 : (M.siegel y).2 = -(M.siegel x).2 := by
    have h4 : (M.siegel x).2 + √(M.height (M.siegel x)) • (M.siegel y).2 = 0 :=
      congrArg Prod.snd h2
    rw [hw, Real.sqrt_one, one_smul] at h4
    exact eq_neg_of_add_eq_zero_right h4
  have h5 := congrArg Prod.fst h2
  rw [tr_fst hw, h3, map_neg, M.star_self, sq_snd hw] at h5
  have h6 : (M.siegel y).1 - (2 : ℝ) • M.one = M.conj ((M.siegel x).1 - (2 : ℝ) • M.one) := by
    rw [Comp.conj]
    have h7 := add_eq_right.1 h5
    generalize ⟪(M.siegel x).1 - (2 : ℝ) • M.one, M.one⟫ = c at h7 ⊢
    calc (M.siegel y).1 - (2 : ℝ) • M.one =
          (M.siegel x).1 - (2 : ℝ) • M.one + ((M.siegel y).1 - (2 : ℝ) • M.one) +
            (2 : ℝ) • -(c • M.one) + ((2 * c) • M.one - ((M.siegel x).1 - (2 : ℝ) • M.one)) := by
          module
      _ = _ := by rw [h7, zero_add]
  have h8 : ‖(M.siegel y).1 - (2 : ℝ) • M.one‖ = ‖(M.siegel x).1 - (2 : ℝ) • M.one‖ := by
    refine (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
    rw [h6, M.norm_conj_sq]
  rw [gau, gau, h1, hk.inv.norm_sub_two, h8, hx]

theorem Turns.act_ray {k : M.Isom} (hk : Turns k) (t : ℝ) :
    act k (ray M.pole t) = ray M.pole t := by
  obtain ⟨A, h1, h2, -⟩ := hk.exists_linear
  rw [← ofPt_pt (act k (ray M.pole t)), h1, pt_ray, map_smul, h2, ← pt_ray, ofPt_pt]

theorem gau_conj (hu : u • M.pole = M.pole) (hu0 : lev u = 0) (s : ℝ) :
    gau (trl M s * u * trl M (-s)) = Real.exp (-s) * gau u := by
  obtain ⟨k, hk, h⟩ := exists_turns hu
  have hw := lev_eq_zero hu0
  have h1 : M.siegel (act u (act (trl M (-s)) 0)) =
      M.tr (M.siegel (act u 0)) (M.siegel (act (trl M (-s)) 0)) := by
    conv_lhs => rw [h]
    rw [act_mul, act_trl_zero, hk.act_ray, siegel_tra]
  have h0 : M.star (M.siegel (act u 0)).2 (0 : V) = 0 := map_zero _
  have he : Real.exp (-s) * Real.exp (- -s) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have h2 : (M.siegel (act (trl M s * u * trl M (-s)) 0)).1 - (2 : ℝ) • M.one =
      Real.exp (-s) ^ 2 • ((M.siegel (act u 0)).1 - (2 : ℝ) • M.one) := by
    rw [act_mul, act_mul, siegel_trl, h1, siegel_trl_zero]
    change Real.exp (-s) ^ 2 • ((M.tr (M.siegel (act u 0))
      ((Real.exp (- -s) ^ 2 + 1) • M.one, 0)).1 - M.one) + M.one - (2 : ℝ) • M.one = _
    rw [tr_fst hw]
    change Real.exp (-s) ^ 2 • ((M.siegel (act u 0)).1 - (2 : ℝ) • M.one +
      ((Real.exp (- -s) ^ 2 + 1) • M.one - (2 : ℝ) • M.one) +
        (2 : ℝ) • M.star (M.siegel (act u 0)).2 (0 : V) + (2 : ℝ) • M.one - M.one) + M.one -
          (2 : ℝ) • M.one = _
    rw [h0]
    generalize (M.siegel (act u 0)).1 = z
    generalize Real.exp (- -s) = f at he ⊢
    generalize Real.exp (-s) = e at he ⊢
    have h3 : e ^ 2 • (z - (2 : ℝ) • M.one + ((f ^ 2 + 1) • M.one - (2 : ℝ) • M.one) +
        (2 : ℝ) • (0 : W) + (2 : ℝ) • M.one - M.one) + M.one - (2 : ℝ) • M.one =
          e ^ 2 • (z - (2 : ℝ) • M.one) + ((e * f) ^ 2 - 1) • M.one := by
      module
    rw [h3, he, one_pow, sub_self, zero_smul, add_zero]
  rw [gau, h2, norm_smul, Real.norm_of_nonneg (sq_nonneg _), Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq (Real.exp_pos _).le, gau]

/-! ### Compactness -/

theorem isCompact_setOf_dst (R : ℝ) : IsCompact {g : M.Isom | M.dst (act g 0) 0 ≤ R} :=
  IsomGroup.isCompact_setOf_dist_le (X := M.Point) (0 : E) R

theorem isCompact_centre : IsCompact {k : M.Isom | act k 0 = 0} := by
  refine (isCompact_setOf_dst 0).of_isClosed_subset
    (isClosed_eq continuous_act_zero continuous_const) fun k hk => ?_
  change M.dst (act k 0) 0 ≤ 0
  rw [show act k 0 = 0 from hk, dst_self]

theorem isClosed_fix : IsClosed {g : M.Isom | g • M.pole = M.pole} :=
  isClosed_eq (continuous_id.smul continuous_const) continuous_const

theorem isCompact_gau (R : ℝ) :
    IsCompact {u : M.Isom | (u • M.pole = M.pole ∧ lev u = 0) ∧ gau u ≤ R} := by
  refine (isCompact_setOf_dst (R ^ 2 + 2)).of_isClosed_subset
    ((isClosed_fix.inter (isClosed_eq continuous_lev continuous_const)).inter
      (isClosed_le continuous_gau continuous_const)) ?_
  rintro u ⟨⟨-, hu0⟩, hR⟩
  have h1 := cosh_sq_siegel (M := M) (act u 0) 0
  rw [siegel_zero, ker_two, height_two, lev_eq_zero hu0, mul_one, mul_one] at h1
  have h2 := pow_le_pow_left₀ (gau_nonneg u) hR 2
  rw [sq_gau] at h2
  have h3 : ‖(M.siegel (act u 0)).1‖ ≤ R ^ 2 + 2 := by
    have h4 := norm_add_le ((M.siegel (act u 0)).1 - (2 : ℝ) • M.one) ((2 : ℝ) • M.one)
    rw [sub_add_cancel, norm_smul, M.norm_one, Real.norm_of_nonneg zero_le_two] at h4
    linarith
  have h5 := dst_nonneg (M := M) (act u 0) 0
  have h6 : (2 * Real.cosh (M.dst (act u 0) 0)) ^ 2 ≤ (R ^ 2 + 2) ^ 2 := by
    refine le_trans (le_of_eq ?_) (pow_le_pow_left₀ (norm_nonneg _) h3 2)
    rw [← h1]
    ring
  have h7 := (abs_le.1 (abs_le_of_sq_le_sq h6 (by positivity))).2
  have h8 := (Real.self_le_sinh_iff.2 h5).trans (Real.sinh_lt_cosh _).le
  change M.dst (act u 0) 0 ≤ R ^ 2 + 2
  linarith [Real.cosh_pos (M.dst (act u 0) 0)]

/-! ### The decompositions -/

theorem exists_iwasawa (g : M.Isom) :
    ∃ p, p • M.pole = M.pole ∧ ∃ k, act k 0 = 0 ∧ g = p * k := by
  refine ⟨M.tra (act g 0), tra_smul_pole _, (M.tra (act g 0))⁻¹ * g, ?_,
    (mul_inv_cancel_left _ _).symm⟩
  have h := act_inv_act (M.tra (act g 0)) 0
  rwa [act_tra_zero, ← act_mul] at h

theorem dst_ray {t : ℝ} (ht : 0 ≤ t) : M.dst 0 (ray M.pole t) = t := by
  have h : 0 ≤ Real.tanh t := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_nonneg (Real.sinh_nonneg_iff.2 ht) (Real.cosh_pos t).le
  rw [Model.dst, pt_zero, M.mot_zero_left, pt_ray, norm_smul, norm_eq_of_mem_sphere, mul_one,
    Real.norm_of_nonneg h, Real.artanh_tanh]

/-- **The decomposition of Cartan.** -/
theorem exists_cartan (g : M.Isom) : ∃ k, act k 0 = 0 ∧ ∃ s, 0 ≤ s ∧
    ∃ k', act k' 0 = 0 ∧ g = k * trl M (-s) * k' := by
  obtain ⟨s, hs⟩ : ∃ s, s = M.dst 0 (act g 0) := ⟨_, rfl⟩
  have hs0 : 0 ≤ s := by
    rw [hs]
    exact dst_nonneg _ _
  obtain ⟨k, hk, h⟩ := exists_fix_of_dst_eq (M := M) ((dst_ray hs0).trans hs)
  refine ⟨k, hk, s, hs0, (k * trl M (-s))⁻¹ * g, ?_, (mul_inv_cancel_left _ _).symm⟩
  have h1 : act (k * trl M (-s)) 0 = act g 0 := by rw [act_mul, act_trl_zero, neg_neg, h]
  rw [act_mul, ← h1, act_inv_act]

/-- **The decomposition of Bruhat.** -/
theorem exists_bruhat {g : M.Isom} (hg : g • M.pole ≠ M.pole) :
    ∃ u, u • M.pole = M.pole ∧ lev u = 0 ∧ ∃ p, p • M.pole = M.pole ∧ g = u * M.sym * p := by
  obtain ⟨x, hx, h⟩ := exists_unipotent hg
  refine ⟨M.tra x, tra_smul_pole x, lev_of_height (by rw [act_tra_zero, hx]),
    (M.tra x * M.sym)⁻¹ * g, ?_, (mul_inv_cancel_left _ _).symm⟩
  rw [mul_smul, ← h, inv_smul_eq_iff, mul_smul]

end Laws

end GroupApproximation.Taut.Cusp.Siegel
