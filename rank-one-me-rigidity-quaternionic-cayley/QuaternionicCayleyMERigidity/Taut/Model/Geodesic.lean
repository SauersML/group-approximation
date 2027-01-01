/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import QuaternionicCayleyMERigidity.Taut.Model.Busemann
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Normed.Module.RCLike.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Geodesics through the centre

`geo ξ a` is the point at distance `|a|` from the centre on the line that ends at the boundary point
`ξ`. The map `a ↦ geo ξ a` preserves distances (`dist_geo`), and the Busemann function of `ξ` is `-a`
on it (`buse_geo`). Every point is on such a line, so the distance of two points is the largest
difference of the values of a Busemann function (`exists_buse_sub_eq`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

@[expose] public section

open scoped RealInnerProductSpace

namespace QuaternionicCayleyMERigidity.Lib.Taut

theorem tanh_le_self {x : ℝ} (hx : 0 ≤ x) : Real.tanh x ≤ x := by
  have hd : ∀ t : ℝ, HasDerivAt (fun t : ℝ => t * Real.cosh t - Real.sinh t)
      (t * Real.sinh t) t := by
    intro t
    have h := ((hasDerivAt_id t).mul (Real.hasDerivAt_cosh t)).sub (Real.hasDerivAt_sinh t)
    refine h.congr_deriv ?_
    rw [id_eq]
    ring
  have h : MonotoneOn (fun t : ℝ => t * Real.cosh t - Real.sinh t) (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun t _ => (hd t).continuousAt.continuousWithinAt)
      (fun t _ => (hd t).differentiableAt.differentiableWithinAt) fun t ht => ?_
    rw [interior_Ici] at ht
    rw [(hd t).deriv]
    exact mul_nonneg (le_of_lt ht) (Real.sinh_nonneg_iff.2 (le_of_lt ht))
  have h1 : (0 : ℝ) * Real.cosh 0 - Real.sinh 0 ≤ x * Real.cosh x - Real.sinh x :=
    h (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hx) hx
  rw [Real.sinh_zero, zero_mul, sub_zero] at h1
  rw [Real.tanh_eq_sinh_div_cosh, div_le_iff₀ (Real.cosh_pos x)]
  linarith

variable {K : Type*} [NormedDivisionRing K] [StarRing K] [InnerProductSpace ℝ K] [IsHypScalar K]
  {n : ℕ}

/-- The point at distance `|a|` from the centre, on the line through the centre that ends at `ξ`. -/
noncomputable def geo (ξ : Bdry K n) (a : ℝ) : Hyp K n :=
  Hyp.mk (Real.tanh a • (ξ : V K n)) (by
    rw [norm_smul, ξ.norm_eq, mul_one]
    exact Real.abs_tanh_lt_one a)

@[simp] theorem val_geo (ξ : Bdry K n) (a : ℝ) :
    (geo ξ a : V K n) = Real.tanh a • (ξ : V K n) := rfl

@[simp] theorem geo_zero (ξ : Bdry K n) : geo ξ 0 = 0 :=
  Hyp.ext (by rw [val_geo, Real.tanh_zero, zero_smul, Hyp.val_zero])

theorem ch_geo (ξ : Bdry K n) (a : ℝ) : ch (geo ξ a : V K n) = Real.cosh a := by
  have hc := Real.cosh_pos a
  have h : 1 - ‖(geo ξ a : V K n)‖ ^ 2 = (Real.cosh a)⁻¹ ^ 2 := by
    rw [val_geo, norm_smul, ξ.norm_eq, mul_one, Real.norm_eq_abs, sq_abs,
      Real.tanh_eq_sinh_div_cosh, div_pow, Real.sinh_sq, sub_div,
      div_self (pow_ne_zero 2 hc.ne')]
    ring
  rw [ch, h, Real.sqrt_sq (inv_pos.2 hc).le, inv_inv]

theorem norm_one_sub_smul_one {r : ℝ} (hr : r ≤ 1) : ‖(1 : K) - r • (1 : K)‖ = 1 - r := by
  have h : (1 : K) - r • (1 : K) = (1 - r) • (1 : K) := by rw [sub_smul, one_smul]
  rw [h, norm_smul, norm_one, mul_one, Real.norm_of_nonneg (sub_nonneg.2 hr)]

/-- The lines through the centre are geodesics. -/
theorem dist_geo (ξ : Bdry K n) (a b : ℝ) : dist (geo ξ a) (geo ξ b) = |a - b| := by
  have ha := Real.cosh_pos a
  have hb := Real.cosh_pos b
  have h1 : Real.tanh a * Real.tanh b ≤ 1 := by
    have h := mul_le_mul (Real.abs_tanh_lt_one a).le (Real.abs_tanh_lt_one b).le (abs_nonneg _)
      zero_le_one
    rw [← abs_mul, one_mul] at h
    exact (le_abs_self _).trans h
  have h2 : Real.cosh (dist (geo ξ a) (geo ξ b)) = Real.cosh (a - b) := by
    rw [Hyp.cosh_dist_eq, coshD, ch_geo, ch_geo, val_geo, val_geo, hdot_smul_left,
      hdot_smul_right, hdot_self, ξ.norm_eq, one_pow, one_smul, smul_smul,
      norm_one_sub_smul_one h1, Real.cosh_sub, Real.tanh_eq_sinh_div_cosh,
      Real.tanh_eq_sinh_div_cosh]
    have hi := mul_inv_cancel₀ ha.ne'
    have hj := mul_inv_cancel₀ hb.ne'
    linear_combination (-(Real.sinh a * Real.sinh b) * (Real.cosh b * (Real.cosh b)⁻¹)) * hi -
      (Real.sinh a * Real.sinh b) * hj
  have h3 := abs_of_nonneg (dist_nonneg (x := geo ξ a) (y := geo ξ b))
  refine le_antisymm ?_ ?_
  · rw [← h3]
    exact Real.cosh_le_cosh.1 h2.le
  · rw [← h3]
    exact Real.cosh_le_cosh.1 h2.ge

/-- The Busemann function of `ξ` on the geodesic from the centre to `ξ`. -/
theorem buse_geo (ξ : Bdry K n) (a : ℝ) : buse ξ (geo ξ a) = -a := by
  have hc := Real.cosh_pos a
  have h1 : Real.tanh a ≤ 1 := ((le_abs_self _).trans_lt (Real.abs_tanh_lt_one a)).le
  refine Real.exp_injective ?_
  rw [exp_buse, ch_geo, val_geo, hdot_smul_right, hdot_self, ξ.norm_eq, one_pow, one_smul,
    norm_one_sub_smul_one h1, ← Real.cosh_sub_sinh, Real.tanh_eq_sinh_div_cosh, sub_mul, one_mul,
    div_mul_cancel₀ _ hc.ne']

section Exists

variable [Nontrivial (V K n)]

instance : Nonempty (Bdry K n) := by
  obtain ⟨ξ, hξ⟩ := (NormedSpace.sphere_nonempty (x := (0 : V K n)) (r := 1)).2 zero_le_one
  exact ⟨Bdry.mk ξ (mem_sphere_zero_iff_norm.1 hξ)⟩

/-- Every point is on a geodesic through the centre. -/
theorem exists_geo (x : Hyp K n) : ∃ ξ : Bdry K n, geo ξ (dist 0 x) = x := by
  have h : ∃ ξ : Bdry K n, ‖(x : V K n)‖ • (ξ : V K n) = x := by
    rcases eq_or_ne (x : V K n) 0 with h0 | h0
    · obtain ⟨ξ⟩ : Nonempty (Bdry K n) := inferInstance
      exact ⟨ξ, by rw [h0, norm_zero, zero_smul]⟩
    · have h1 : ‖(x : V K n)‖ ≠ 0 := norm_ne_zero_iff.2 h0
      refine ⟨Bdry.mk (‖(x : V K n)‖⁻¹ • (x : V K n)) ?_, ?_⟩
      · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h1]
      · rw [Bdry.val_mk, smul_smul, mul_inv_cancel₀ h1, one_smul]
  obtain ⟨ξ, hξ⟩ := h
  exact ⟨ξ, Hyp.ext (by rw [val_geo, Hyp.tanh_dist_zero, hξ])⟩

/-- The distance is a difference of values of a Busemann function. -/
theorem exists_buse_sub_eq (x y : Hyp K n) : ∃ ξ : Bdry K n, buse ξ x - buse ξ y = dist x y := by
  obtain ⟨ξ, hξ⟩ := exists_geo ((boost x)⁻¹ • y)
  have h1 : dist 0 ((boost x)⁻¹ • y) = dist x y := by
    rw [← boost_inv_smul x, dist_smul]
  refine ⟨boost x • ξ, ?_⟩
  have h2 := buse_smul (boost x) ξ ((boost x)⁻¹ • y)
  have h3 : buse ξ ((boost x)⁻¹ • y) = -dist x y := by
    rw [← hξ, buse_geo, h1]
  rw [smul_inv_smul, boost_smul_zero, h3] at h2
  linarith

end Exists

end QuaternionicCayleyMERigidity.Lib.Taut
