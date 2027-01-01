/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import QuaternionicCayleyMERigidity.Taut.Model.Action
public import QuaternionicCayleyMERigidity.Taut.Model.Busemann
public import QuaternionicCayleyMERigidity.Taut.Model.Metric
public import QuaternionicCayleyMERigidity.Taut.Simplex.Statement
public import QuaternionicCayleyMERigidity.Taut.Lattice.Proper

/-!
# The hyperbolic spaces as an example for the centre of mass

The square of the absolute value of the product `hdot` of `K ^ n` is a `Pairing`, and the group
`hypGroup K n` acts by `Motions`.
-/

set_option autoImplicit false

@[expose] public section

open Metric Set
open scoped RealInnerProductSpace ContDiff

namespace QuaternionicCayleyMERigidity.Lib.Taut.Simplex

variable (K : Type*) [NormedDivisionRing K] [StarRing K] [InnerProductSpace ℝ K] [IsHypScalar K]
  (n : ℕ)

/-- The square of the absolute value of the product of `K ^ n`. -/
noncomputable def hypPairing : Pairing (V K n) where
  absSq x z := ‖hdot x z‖ ^ 2
  contDiff_absSq := by
    have h : ContDiff ℝ ∞ fun q : V K n × V K n => hdotL (K := K) (n := n) q.1 q.2 :=
      (hdotL (K := K) (n := n)).isBoundedBilinearMap.contDiff
    simp only [hdotL_apply] at h
    exact h.norm_sq ℝ
  absSq_smul t x z := by
    change ‖hdot (t • x) z‖ ^ 2 = t ^ 2 * ‖hdot x z‖ ^ 2
    rw [hdot_smul_left, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  inner_sq_le x z := by
    have h := abs_le.1 (abs_inner_le_norm_hdot x z)
    exact sq_le_sq' h.1 h.2
  absSq_le x z := by
    change ‖hdot x z‖ ^ 2 ≤ ‖x‖ ^ 2 * ‖z‖ ^ 2
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_hdot_le x z) 2

variable {K n}

theorem coshSq_hyp (x z : Hyp K n) :
    (hypPairing K n).coshSq (x : V K n) z = coshD x z ^ 2 := by
  have hx := (one_sub_norm_sq_pos x.norm_lt).le
  have hz := (one_sub_norm_sq_pos z.norm_lt).le
  have h1 : 1 - 2 * ⟪(x : V K n), (z : V K n)⟫ + (hypPairing K n).absSq (x : V K n) z =
      ‖(1 : K) - hdot (x : V K n) (z : V K n)‖ ^ 2 := by
    rw [norm_sub_sq_real, norm_one, inner_one_hdot, one_pow]
    rfl
  rw [Pairing.coshSq, h1]
  simp only [coshD, ch]
  rw [mul_pow, mul_pow, inv_pow, inv_pow, Real.sq_sqrt hx, Real.sq_sqrt hz, ← mul_inv,
    div_eq_mul_inv]

variable (K n) in
/-- The group of the hyperbolic form acts on the ball by motions. -/
noncomputable def hypMotions : Motions (hypPairing K n) (hypGroup K n) where
  act g x := frac g x
  mapsTo g x hx := mem_ball_zero_iff.2 (norm_frac_lt g (mem_ball_zero_iff.1 hx))
  one_act x _ := frac_one x
  mul_act g h x hx := frac_mul g h (mem_ball_zero_iff.1 hx).le
  smooth g x hx := (contDiffAt_frac g
    (den_ne_zero g (mem_ball_zero_iff.1 hx).le)).contDiffWithinAt
  coshSq_act g x hx z hz := by
    have h1 := coshSq_hyp (g • Hyp.mk x (mem_ball_zero_iff.1 hx))
      (g • Hyp.mk z (mem_ball_zero_iff.1 hz))
    rw [coshD_smul, ← coshSq_hyp] at h1
    exact h1
  transitive x hx := ⟨(boost (Hyp.mk x (mem_ball_zero_iff.1 hx)))⁻¹,
    congrArg Hyp.val (boost_inv_smul (Hyp.mk x (mem_ball_zero_iff.1 hx)))⟩

theorem hypMotions_act (g : hypGroup K n) (x : V K n) : (hypMotions K n).act g x = frac g x := rfl

end QuaternionicCayleyMERigidity.Lib.Taut.Simplex
