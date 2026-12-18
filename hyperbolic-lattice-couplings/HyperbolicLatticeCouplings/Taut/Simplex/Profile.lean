/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HyperbolicLatticeCouplings.Taut.Simplex.Statement
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.Artanh
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# The function that is averaged

`profile x z = l ^ 2 + l` with `l = log cosh d(x, z)`. It is computed along the lines
`s ↦ tanh s • e` through the centre of the ball, `‖e‖ = 1`; these are the geodesics through the
centre, with unit speed. There `cosh² d` is `quad s / (1 - ‖z‖ ^ 2)` for an explicit `quad`. It
follows that `profile` is strictly convex along these lines (`strictMono_slope`), and that at the
centre its first derivative is `v ↦ -(1 + 2 l) ⟪z, v⟫` (`fderiv_profile_zero`), while its second
derivative is at least `(1 + 2 l) (‖v‖ ^ 2 - ⟪z, v⟫ ^ 2) + 2 ⟪z, v⟫ ^ 2` (`le_second_profile`).
-/

set_option autoImplicit false

@[expose] public section

open Metric Set Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace HyperbolicLatticeCouplings.Lib.Taut.Simplex

/-! ### One real variable -/

/-- `|cosh s - c sinh s| ^ 2` for a number `c` with real part `b` and `|c| ^ 2 = q`. -/
noncomputable def quad (b q s : ℝ) : ℝ :=
  Real.cosh s ^ 2 - 2 * b * (Real.sinh s * Real.cosh s) + q * Real.sinh s ^ 2

/-- The first derivative of `quad`. -/
noncomputable def quad₁ (b q s : ℝ) : ℝ :=
  2 * (1 + q) * (Real.sinh s * Real.cosh s) - 2 * b * (Real.cosh s ^ 2 + Real.sinh s ^ 2)

/-- The second derivative of `quad`. -/
noncomputable def quad₂ (b q s : ℝ) : ℝ :=
  2 * (1 + q) * (Real.cosh s ^ 2 + Real.sinh s ^ 2) - 8 * b * (Real.sinh s * Real.cosh s)

theorem hasDerivAt_quad (b q s : ℝ) : HasDerivAt (quad b q) (quad₁ b q s) s := by
  have hc := Real.hasDerivAt_cosh s
  have hs := Real.hasDerivAt_sinh s
  have h := ((hc.mul hc).sub ((hs.mul hc).const_mul (2 * b))).add ((hs.mul hs).const_mul q)
  refine (h.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun x => ?_)
  · simp only [quad₁]
    ring
  · simp only [quad, Pi.add_apply, Pi.sub_apply, Pi.mul_apply]
    ring

theorem hasDerivAt_quad₁ (b q s : ℝ) : HasDerivAt (quad₁ b q) (quad₂ b q s) s := by
  have hc := Real.hasDerivAt_cosh s
  have hs := Real.hasDerivAt_sinh s
  have h := ((hs.mul hc).const_mul (2 * (1 + q))).sub
    (((hc.mul hc).add (hs.mul hs)).const_mul (2 * b))
  refine (h.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun x => ?_)
  · simp only [quad₂]
    ring
  · simp only [quad₁, Pi.add_apply, Pi.sub_apply, Pi.mul_apply]
    ring

theorem quad_convex {b q : ℝ} (hbq : b ^ 2 ≤ q) (hq : q < 1) (s : ℝ) :
    0 < quad₂ b q s * quad b q s - quad₁ b q s ^ 2 := by
  have hcs : Real.cosh s ^ 2 = Real.sinh s ^ 2 + 1 := Real.cosh_sq s
  set C := Real.cosh s ^ 2 + Real.sinh s ^ 2 with hC
  set T := 2 * (Real.sinh s * Real.cosh s) with hT
  have hCT : T ^ 2 = C ^ 2 - 1 := by
    have e : C ^ 2 - T ^ 2 = (Real.cosh s ^ 2 - Real.sinh s ^ 2) ^ 2 := by
      rw [hC, hT]
      ring
    rw [hcs, add_sub_cancel_left, one_pow] at e
    linarith
  have hC0 : 0 < C := by
    have := Real.cosh_pos s
    positivity
  have h1 : 0 < (1 + q) ^ 2 - 4 * b ^ 2 := by
    have := pow_pos (sub_pos.2 hq) 2
    nlinarith
  have hq0 : 0 ≤ q := (sq_nonneg b).trans hbq
  have h2 : (2 * b * T) ^ 2 < ((1 + q) * C) ^ 2 := by
    have e : (2 * b * T) ^ 2 = 4 * b ^ 2 * (C ^ 2 - 1) := by
      rw [mul_pow, hCT]
      ring
    rw [e]
    nlinarith [mul_pos h1 (pow_pos hC0 2), sq_nonneg b]
  have h3 : 2 * b * T < (1 + q) * C :=
    (abs_lt.1 (abs_lt_of_sq_lt_sq h2 (mul_nonneg (by linarith) hC0.le))).2
  have e : quad₂ b q s * quad b q s - quad₁ b q s ^ 2 =
      (1 + q) ^ 2 - 4 * b ^ 2 + (1 - q) * ((1 + q) * C - 2 * b * T) := by
    have e0 : quad b q s = ((1 + q) * C - 2 * b * T + (1 - q)) / 2 := by
      rw [quad, hC, hT, hcs]
      ring
    have e1 : quad₁ b q s = (1 + q) * T - 2 * b * C := by
      rw [quad₁, hC, hT]
      ring
    have e2 : quad₂ b q s = 2 * ((1 + q) * C - 2 * b * T) := by
      rw [quad₂, hC, hT]
      ring
    rw [e0, e1, e2]
    linear_combination (4 * b ^ 2 - (1 + q) ^ 2) * hCT
  rw [e]
  have := mul_pos (sub_pos.2 hq) (sub_pos.2 h3)
  linarith

theorem hasDerivAt_tanh (s : ℝ) : HasDerivAt Real.tanh (1 / Real.cosh s ^ 2) s := by
  have hc := (Real.cosh_pos s).ne'
  have h := (Real.hasDerivAt_sinh s).div (Real.hasDerivAt_cosh s) hc
  refine (h.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun x => ?_)
  · rw [← sq, ← sq, Real.cosh_sq s, add_sub_cancel_left]
  · rw [Pi.div_apply, Real.tanh_eq_sinh_div_cosh]

/-! ### The distance -/

variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]

omit [InnerProductSpace ℝ V] in
theorem zero_mem_ball' : (0 : V) ∈ ball (0 : V) 1 := mem_ball_self one_pos

omit [InnerProductSpace ℝ V] in
theorem one_sub_sq_pos {x : V} (hx : x ∈ ball (0 : V) 1) : 0 < 1 - ‖x‖ ^ 2 := by
  rw [mem_ball_zero_iff] at hx
  have := pow_lt_one₀ (norm_nonneg x) hx two_ne_zero
  linarith

namespace Pairing

variable (P : Pairing V W)

/-- `l ^ 2 + l` for `l = log cosh d(x, z)`. -/
noncomputable def profile (x z : V) : ℝ := P.logCosh x z ^ 2 + P.logCosh x z

theorem norm_one_sub_sq (x z : V) :
    ‖P.one - P.form x z‖ ^ 2 = 1 - 2 * ⟪x, z⟫ + ‖P.form x z‖ ^ 2 := by
  rw [norm_sub_sq_real, P.norm_one, P.inner_one, one_pow]

theorem inner_sq_le (x z : V) : ⟪x, z⟫ ^ 2 ≤ ‖P.form x z‖ ^ 2 := by
  have h := abs_real_inner_le_norm P.one (P.form x z)
  rw [P.inner_one, P.norm_one, one_mul] at h
  exact sq_le_sq' (abs_le.1 h).1 (abs_le.1 h).2

theorem norm_form_lt_one {x z : V} (hx : ‖x‖ ≤ 1) (hz : z ∈ ball (0 : V) 1) :
    ‖P.form x z‖ ^ 2 < 1 := by
  rw [mem_ball_zero_iff] at hz
  have h : ‖P.form x z‖ < 1 :=
    ((P.norm_le x z).trans (mul_le_of_le_one_left (norm_nonneg z) hx)).trans_lt hz
  exact pow_lt_one₀ (norm_nonneg _) h two_ne_zero

theorem one_le_coshSq {x z : V} (hx : x ∈ ball (0 : V) 1) (hz : z ∈ ball (0 : V) 1) :
    1 ≤ P.coshSq x z := by
  have hx1 := one_sub_sq_pos hx
  have hz1 := one_sub_sq_pos hz
  rw [coshSq, one_le_div₀ (mul_pos hx1 hz1)]
  rw [mem_ball_zero_iff] at hx hz
  have h1 : 1 - ‖x‖ * ‖z‖ ≤ ‖P.one - P.form x z‖ := by
    have h := norm_sub_norm_le P.one (P.form x z)
    rw [P.norm_one] at h
    linarith [P.norm_le x z]
  have h2 : 0 ≤ 1 - ‖x‖ * ‖z‖ :=
    sub_nonneg.2 (mul_le_one₀ hx.le (norm_nonneg z) hz.le)
  have h3 := pow_le_pow_left₀ h2 h1 2
  nlinarith [sq_nonneg (‖x‖ - ‖z‖)]

theorem coshSq_pos {x z : V} (hx : x ∈ ball (0 : V) 1) (hz : z ∈ ball (0 : V) 1) :
    0 < P.coshSq x z :=
  zero_lt_one.trans_le (P.one_le_coshSq hx hz)

theorem logCosh_nonneg {x z : V} (hx : x ∈ ball (0 : V) 1) (hz : z ∈ ball (0 : V) 1) :
    0 ≤ P.logCosh x z :=
  div_nonneg (Real.log_nonneg (P.one_le_coshSq hx hz)) zero_le_two

theorem coshSq_zero_left (z : V) : P.coshSq 0 z = (1 - ‖z‖ ^ 2)⁻¹ := by
  simp [coshSq, P.norm_one]

theorem coshSq_zero_right (x : V) : P.coshSq x 0 = (1 - ‖x‖ ^ 2)⁻¹ := by
  simp [coshSq, P.norm_one]

/-- `cosh² d` along a line through the centre. -/
theorem coshSq_line {e z : V} (he : ‖e‖ = 1) (s : ℝ) :
    P.coshSq (Real.tanh s • e) z =
      quad ⟪z, e⟫ (‖P.form e z‖ ^ 2) s * (1 - ‖z‖ ^ 2)⁻¹ := by
  have hc := (Real.cosh_pos s).ne'
  have ht : Real.tanh s * Real.cosh s = Real.sinh s := by
    rw [Real.tanh_eq_sinh_div_cosh, div_mul_cancel₀ _ hc]
  have h1 : 1 - ‖Real.tanh s • e‖ ^ 2 = (Real.cosh s ^ 2)⁻¹ := by
    rw [norm_smul, he, mul_one, Real.norm_eq_abs, sq_abs]
    refine eq_inv_of_mul_eq_one_left ?_
    have e1 : (1 - Real.tanh s ^ 2) * Real.cosh s ^ 2 =
        Real.cosh s ^ 2 - (Real.tanh s * Real.cosh s) ^ 2 := by ring
    rw [e1, ht, Real.cosh_sq s, add_sub_cancel_left]
  have h2 : ‖P.one - P.form (Real.tanh s • e) z‖ ^ 2 =
      1 - 2 * (Real.tanh s * ⟪z, e⟫) + Real.tanh s ^ 2 * ‖P.form e z‖ ^ 2 := by
    rw [norm_one_sub_sq, real_inner_smul_left, real_inner_comm, map_smul, _root_.smul_apply,
      norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  rw [coshSq, h1, h2, quad, div_eq_mul_inv, mul_inv, inv_inv, ← mul_assoc, ← ht]
  ring

/-- The derivative of `s ↦ profile (tanh s • e) z`. -/
noncomputable def slope (e z : V) (s : ℝ) : ℝ :=
  (2 * P.logCosh (Real.tanh s • e) z + 1) *
    (quad₁ ⟪z, e⟫ (‖P.form e z‖ ^ 2) s / (2 * quad ⟪z, e⟫ (‖P.form e z‖ ^ 2) s))

/-- The derivative of `slope`. -/
noncomputable def slope₁ (e z : V) (s : ℝ) : ℝ :=
  2 * (quad₁ ⟪z, e⟫ (‖P.form e z‖ ^ 2) s / (2 * quad ⟪z, e⟫ (‖P.form e z‖ ^ 2) s)) ^ 2 +
    (2 * P.logCosh (Real.tanh s • e) z + 1) *
      ((quad₂ ⟪z, e⟫ (‖P.form e z‖ ^ 2) s * quad ⟪z, e⟫ (‖P.form e z‖ ^ 2) s -
        quad₁ ⟪z, e⟫ (‖P.form e z‖ ^ 2) s ^ 2) / (2 * quad ⟪z, e⟫ (‖P.form e z‖ ^ 2) s ^ 2))

theorem tanh_smul_mem_ball {e : V} (he : ‖e‖ = 1) (s : ℝ) :
    Real.tanh s • e ∈ ball (0 : V) 1 := by
  rw [mem_ball_zero_iff, norm_smul, he, mul_one, Real.norm_eq_abs, abs_lt]
  exact ⟨Real.neg_one_lt_tanh s, Real.tanh_lt_one s⟩

section Line

variable {P} {e z : V}

theorem quad_pos (he : ‖e‖ = 1) (hz : z ∈ ball (0 : V) 1) (s : ℝ) :
    0 < quad ⟪z, e⟫ (‖P.form e z‖ ^ 2) s := by
  have h := P.coshSq_pos (tanh_smul_mem_ball he s) hz
  rw [P.coshSq_line he] at h
  exact (pos_iff_pos_of_mul_pos h).2 (inv_pos.2 (one_sub_sq_pos hz))

theorem hasDerivAt_logCosh_line (he : ‖e‖ = 1) (hz : z ∈ ball (0 : V) 1) (s : ℝ) :
    HasDerivAt (fun s => P.logCosh (Real.tanh s • e) z)
      (quad₁ ⟪z, e⟫ (‖P.form e z‖ ^ 2) s / (2 * quad ⟪z, e⟫ (‖P.form e z‖ ^ 2) s)) s := by
  have hq := quad_pos (P := P) he hz s
  have hz1 := inv_pos.2 (one_sub_sq_pos hz)
  have h := (((hasDerivAt_quad ⟪z, e⟫ (‖P.form e z‖ ^ 2) s).mul_const (1 - ‖z‖ ^ 2)⁻¹).log
    (mul_pos hq hz1).ne').div_const 2
  refine (h.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun x => ?_)
  · have := hz1.ne'
    rw [mul_div_mul_right _ _ this, div_div, mul_comm (2 : ℝ)]
  · simp only [logCosh, P.coshSq_line he]

theorem hasDerivAt_profile_line (he : ‖e‖ = 1) (hz : z ∈ ball (0 : V) 1) (s : ℝ) :
    HasDerivAt (fun s => P.profile (Real.tanh s • e) z) (P.slope e z s) s := by
  have h := hasDerivAt_logCosh_line (P := P) he hz s
  refine (((h.mul h).add h).congr_deriv ?_).congr_of_eventuallyEq
    (Eventually.of_forall fun x => ?_)
  · rw [slope]
    ring
  · simp only [profile, Pi.add_apply, Pi.mul_apply]
    ring

theorem hasDerivAt_slope (he : ‖e‖ = 1) (hz : z ∈ ball (0 : V) 1) (s : ℝ) :
    HasDerivAt (P.slope e z) (P.slope₁ e z s) s := by
  have hq := quad_pos (P := P) he hz s
  have h := hasDerivAt_logCosh_line (P := P) he hz s
  have h1 := (hasDerivAt_quad₁ ⟪z, e⟫ (‖P.form e z‖ ^ 2) s).div
    ((hasDerivAt_quad ⟪z, e⟫ (‖P.form e z‖ ^ 2) s).const_mul 2) (mul_pos two_pos hq).ne'
  refine ((((h.const_mul 2).add_const 1).mul h1).congr_deriv ?_).congr_of_eventuallyEq
    (Eventually.of_forall fun x => ?_)
  · have e1 : (quad₂ ⟪z, e⟫ (‖P.form e z‖ ^ 2) s * (2 * quad ⟪z, e⟫ (‖P.form e z‖ ^ 2) s) -
          quad₁ ⟪z, e⟫ (‖P.form e z‖ ^ 2) s * (2 * quad₁ ⟪z, e⟫ (‖P.form e z‖ ^ 2) s)) /
          (2 * quad ⟪z, e⟫ (‖P.form e z‖ ^ 2) s) ^ 2 =
        (quad₂ ⟪z, e⟫ (‖P.form e z‖ ^ 2) s * quad ⟪z, e⟫ (‖P.form e z‖ ^ 2) s -
          quad₁ ⟪z, e⟫ (‖P.form e z‖ ^ 2) s ^ 2) / (2 * quad ⟪z, e⟫ (‖P.form e z‖ ^ 2) s ^ 2) := by
      rw [div_eq_div_iff (pow_pos (mul_pos two_pos hq) 2).ne'
        (mul_pos two_pos (pow_pos hq 2)).ne']
      ring
    simp only [slope₁, Pi.div_apply]
    rw [e1]
    ring
  · simp only [slope, Pi.mul_apply, Pi.div_apply]

theorem slope₁_pos (he : ‖e‖ = 1) (hz : z ∈ ball (0 : V) 1) (s : ℝ) : 0 < P.slope₁ e z s := by
  have hq := quad_pos (P := P) he hz s
  have hl := P.logCosh_nonneg (tanh_smul_mem_ball he s) hz
  have hb : ⟪z, e⟫ ^ 2 ≤ ‖P.form e z‖ ^ 2 := by
    rw [real_inner_comm]
    exact P.inner_sq_le e z
  have hc := quad_convex hb (P.norm_form_lt_one he.le hz) s
  exact add_pos_of_nonneg_of_pos (mul_nonneg zero_le_two (sq_nonneg _))
    (mul_pos (by linarith) (div_pos hc (mul_pos two_pos (pow_pos hq 2))))

/-- `profile` is strictly convex along the lines through the centre. -/
theorem strictMono_slope (he : ‖e‖ = 1) (hz : z ∈ ball (0 : V) 1) : StrictMono (P.slope e z) :=
  strictMono_of_hasDerivAt_pos (hasDerivAt_slope he hz) (slope₁_pos he hz)

theorem slope_zero : P.slope e z 0 = -((1 + 2 * P.logCosh 0 z) * ⟪z, e⟫) := by
  simp only [slope, quad₁, quad, Real.tanh_zero, zero_smul, Real.sinh_zero, Real.cosh_zero]
  ring

theorem slope₁_zero : P.slope₁ e z 0 =
    2 * ⟪z, e⟫ ^ 2 +
      (1 + 2 * P.logCosh 0 z) * (1 + ‖P.form e z‖ ^ 2 - 2 * ⟪z, e⟫ ^ 2) := by
  simp only [slope₁, quad₂, quad₁, quad, Real.tanh_zero, zero_smul, Real.sinh_zero,
    Real.cosh_zero]
  ring

end Line

/-! ### Smoothness -/

theorem contDiffAt_coshSq {x z : V} (hx : x ∈ ball (0 : V) 1) (hz : z ∈ ball (0 : V) 1) :
    ContDiffAt ℝ ∞ (fun q : V × V => P.coshSq q.1 q.2) (x, z) := by
  have h1 : ContDiff ℝ ∞ fun q : V × V => P.form q.1 q.2 :=
    P.form.isBoundedBilinearMap.contDiff
  have h2 : ContDiff ℝ ∞ fun q : V × V => ‖P.one - P.form q.1 q.2‖ ^ 2 :=
    (contDiff_const.sub h1).norm_sq ℝ
  have h3 : ContDiff ℝ ∞ fun q : V × V => (1 - ‖q.1‖ ^ 2) * (1 - ‖q.2‖ ^ 2) :=
    (contDiff_const.sub (contDiff_fst.norm_sq ℝ)).mul (contDiff_const.sub (contDiff_snd.norm_sq ℝ))
  exact h2.contDiffAt.div h3.contDiffAt (mul_pos (one_sub_sq_pos hx) (one_sub_sq_pos hz)).ne'

theorem contDiffAt_profile {x z : V} (hx : x ∈ ball (0 : V) 1) (hz : z ∈ ball (0 : V) 1) :
    ContDiffAt ℝ ∞ (fun q : V × V => P.profile q.1 q.2) (x, z) := by
  have h1 : ContDiffAt ℝ ∞ (fun q : V × V => P.logCosh q.1 q.2) (x, z) :=
    ((P.contDiffAt_coshSq hx hz).log (P.coshSq_pos hx hz).ne').div_const 2
  exact (h1.pow 2).add h1

theorem contDiffAt_profile_left {x z : V} (hx : x ∈ ball (0 : V) 1) (hz : z ∈ ball (0 : V) 1) :
    ContDiffAt ℝ ∞ (fun x => P.profile x z) x :=
  ContDiffAt.comp (g := fun q : V × V => P.profile q.1 q.2) (f := fun x : V => (x, z)) x
    (P.contDiffAt_profile hx hz) (contDiffAt_id.prodMk contDiffAt_const)

theorem contDiffAt_coshSq_left {x z : V} (hx : x ∈ ball (0 : V) 1) (hz : z ∈ ball (0 : V) 1) :
    ContDiffAt ℝ ∞ (fun x => P.coshSq x z) x :=
  ContDiffAt.comp (g := fun q : V × V => P.coshSq q.1 q.2) (f := fun x : V => (x, z)) x
    (P.contDiffAt_coshSq hx hz) (contDiffAt_id.prodMk contDiffAt_const)

/-- The derivative of `profile` in the first variable depends smoothly on both variables. -/
theorem contDiffAt_fderiv_profile {x z : V} (hx : x ∈ ball (0 : V) 1)
    (hz : z ∈ ball (0 : V) 1) :
    ContDiffAt ℝ ∞ (fun q : V × V => fderiv ℝ (fun x => P.profile x q.2) q.1) (x, z) := by
  have h : ContDiffAt ℝ ∞ (Function.uncurry fun (q : V × V) (x : V) => P.profile x q.2)
      ((x, z), x) :=
    ContDiffAt.comp (g := fun q : V × V => P.profile q.1 q.2)
      (f := fun r : (V × V) × V => (r.2, r.1.2)) ((x, z), x) (P.contDiffAt_profile hx hz)
      (contDiffAt_snd.prodMk contDiffAt_fst.snd)
  exact ContDiffAt.fderiv (f := fun (q : V × V) (x : V) => P.profile x q.2) (g := Prod.fst) h
    contDiffAt_fst (by simp)

/-! ### Derivatives at the centre -/

theorem hasDerivAt_line (e : V) (s : ℝ) :
    HasDerivAt (fun s => Real.tanh s • e) ((1 / Real.cosh s ^ 2) • e) s :=
  (hasDerivAt_tanh s).smul_const e

/-- The slope along a line in terms of the derivative. -/
theorem slope_eq {e z : V} (he : ‖e‖ = 1) (hz : z ∈ ball (0 : V) 1) (s : ℝ) :
    P.slope e z s =
      1 / Real.cosh s ^ 2 * fderiv ℝ (fun x => P.profile x z) (Real.tanh s • e) e := by
  have hd : DifferentiableAt ℝ (fun x => P.profile x z) (Real.tanh s • e) :=
    (P.contDiffAt_profile_left (tanh_smul_mem_ball he s) hz).differentiableAt (by simp)
  have h := hd.hasFDerivAt.comp_hasDerivAt s (hasDerivAt_line e s)
  rw [map_smul, smul_eq_mul] at h
  exact (hasDerivAt_profile_line he hz s).unique h

theorem fderiv_profile_zero {z : V} (hz : z ∈ ball (0 : V) 1) (v : V) :
    fderiv ℝ (fun x => P.profile x z) 0 v = -((1 + 2 * P.logCosh 0 z) * ⟪z, v⟫) := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  · have hn := norm_ne_zero_iff.2 hv
    have he : ‖(‖v‖⁻¹ • v)‖ = 1 := by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn]
    have h := P.slope_eq he hz 0
    rw [slope_zero, Real.tanh_zero, zero_smul, Real.cosh_zero, one_pow, div_one, one_mul,
      map_smul, inner_smul_right, smul_eq_mul] at h
    have h6 : ‖v‖ * ‖v‖⁻¹ = 1 := mul_inv_cancel₀ hn
    calc fderiv ℝ (fun x => P.profile x z) 0 v
        = ‖v‖ * (‖v‖⁻¹ * fderiv ℝ (fun x => P.profile x z) 0 v) := by
          rw [← mul_assoc, h6, one_mul]
      _ = ‖v‖ * -((1 + 2 * P.logCosh 0 z) * (‖v‖⁻¹ * ⟪z, v⟫)) := by rw [← h]
      _ = -((1 + 2 * P.logCosh 0 z) * ⟪z, v⟫) := by
          linear_combination (-(1 + 2 * P.logCosh 0 z) * ⟪z, v⟫) * h6

/-- The second derivative of `profile` at the centre. -/
noncomputable def second (z : V) : V →L[ℝ] V →L[ℝ] ℝ :=
  fderiv ℝ (fun x => fderiv ℝ (fun x => P.profile x z) x) 0

theorem hasFDerivAt_fderiv_profile {z : V} (hz : z ∈ ball (0 : V) 1) :
    HasFDerivAt (fun x => fderiv ℝ (fun x => P.profile x z) x) (P.second z) 0 := by
  have h : ContDiffAt ℝ ∞ (fun x => fderiv ℝ (fun x => P.profile x z) x) 0 :=
    ContDiffAt.comp (g := fun q : V × V => fderiv ℝ (fun x => P.profile x q.2) q.1)
      (f := fun x : V => (x, z)) (0 : V) (P.contDiffAt_fderiv_profile zero_mem_ball' hz)
      (contDiffAt_id.prodMk contDiffAt_const)
  exact (h.differentiableAt (by simp)).hasFDerivAt

theorem second_unit {e z : V} (he : ‖e‖ = 1) (hz : z ∈ ball (0 : V) 1) :
    P.second z e e = P.slope₁ e z 0 := by
  have h1 : HasDerivAt (fun s => fderiv ℝ (fun x => P.profile x z) (Real.tanh s • e))
      (P.second z e) 0 := by
    have h := (P.hasFDerivAt_fderiv_profile hz).comp_hasDerivAt_of_eq (0 : ℝ)
      (hasDerivAt_line e 0) (by rw [Real.tanh_zero, zero_smul])
    rw [Real.cosh_zero, one_pow, div_one, one_smul] at h
    exact h
  have h2 : HasDerivAt (fun s => fderiv ℝ (fun x => P.profile x z) (Real.tanh s • e) e)
      (P.second z e e) 0 := by
    have h := h1.clm_apply (hasDerivAt_const (0 : ℝ) e)
    rwa [map_zero, add_zero] at h
  have h3 : HasDerivAt (fun s : ℝ => 1 / Real.cosh s ^ 2) 0 0 := by
    have hc := (Real.hasDerivAt_cosh 0).mul (Real.hasDerivAt_cosh 0)
    have h := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).div hc (by simp)
    refine (h.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun x => ?_)
    · simp
    · simp [sq]
  have h4 := h3.mul h2
  rw [zero_mul, zero_add, Real.cosh_zero, one_pow, div_one, one_mul] at h4
  have h5 : HasDerivAt (P.slope e z) (P.second z e e) 0 :=
    h4.congr_of_eventuallyEq (Eventually.of_forall fun s => P.slope_eq he hz s)
  exact h5.unique (hasDerivAt_slope he hz 0)

/-- (1.1): the second derivative at the centre. -/
theorem le_second_profile {z : V} (hz : z ∈ ball (0 : V) 1) (v : V) :
    (1 + 2 * P.logCosh 0 z) * (‖v‖ ^ 2 - ⟪z, v⟫ ^ 2) + 2 * ⟪z, v⟫ ^ 2 ≤ P.second z v v := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  · have hn := norm_ne_zero_iff.2 hv
    have hl := P.logCosh_nonneg zero_mem_ball' hz
    set e := ‖v‖⁻¹ • v with hedef
    have he : ‖e‖ = 1 := by
      rw [hedef, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn]
    have hve : v = ‖v‖ • e := by
      rw [hedef, smul_smul, mul_inv_cancel₀ hn, one_smul]
    have h1 : P.second z v v = ‖v‖ ^ 2 * P.slope₁ e z 0 := by
      have h5 : ∀ (T : V →L[ℝ] V →L[ℝ] ℝ) (r : ℝ) (x : V), T (r • x) (r • x) = r ^ 2 * T x x := by
        intro T r x
        rw [map_smul, map_smul, _root_.smul_apply, smul_eq_mul, smul_eq_mul]
        ring
      rw [← P.second_unit he hz, ← h5, ← hve]
    have h2 : ⟪z, v⟫ = ‖v‖ * ⟪z, e⟫ := by
      conv_lhs => rw [hve]
      rw [inner_smul_right]
    have h3 : ⟪z, e⟫ ^ 2 ≤ ‖P.form e z‖ ^ 2 := by
      rw [real_inner_comm]
      exact P.inner_sq_le e z
    rw [h1, h2, slope₁_zero]
    have h4 : 0 ≤ ‖v‖ ^ 2 * ((1 + 2 * P.logCosh 0 z) * (‖P.form e z‖ ^ 2 - ⟪z, e⟫ ^ 2)) :=
      mul_nonneg (sq_nonneg _) (mul_nonneg (by linarith) (sub_nonneg.2 h3))
    nlinarith [h4]

/-- The derivative of `cosh² d` at the centre. -/
theorem fderiv_coshSq_zero {z : V} (hz : z ∈ ball (0 : V) 1) (v : V) :
    fderiv ℝ (fun x => P.coshSq x z) 0 v = -(2 * P.coshSq 0 z * ⟪z, v⟫) := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  · have hn := norm_ne_zero_iff.2 hv
    set e := ‖v‖⁻¹ • v with hedef
    have he : ‖e‖ = 1 := by
      rw [hedef, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn]
    have hve : v = ‖v‖ • e := by
      rw [hedef, smul_smul, mul_inv_cancel₀ hn, one_smul]
    have h1 := (hasDerivAt_quad ⟪z, e⟫ (‖P.form e z‖ ^ 2) 0).mul_const (1 - ‖z‖ ^ 2)⁻¹
    have h2 : HasDerivAt (fun s => P.coshSq (Real.tanh s • e) z)
        (fderiv ℝ (fun x => P.coshSq x z) 0 e) 0 := by
      have hd : DifferentiableAt ℝ (fun x => P.coshSq x z) 0 :=
        (P.contDiffAt_coshSq_left zero_mem_ball' hz).differentiableAt (by simp)
      have h := hd.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) (hasDerivAt_line e 0)
        (by rw [Real.tanh_zero, zero_smul])
      rw [Real.cosh_zero, one_pow, div_one, one_smul] at h
      exact h
    have h3 := (h2.congr_of_eventuallyEq
      (Eventually.of_forall fun s => (P.coshSq_line he s).symm)).unique h1
    conv_lhs => rw [hve]
    rw [map_smul, h3, smul_eq_mul, P.coshSq_zero_left]
    conv_rhs => rw [hve, inner_smul_right]
    simp only [quad₁, Real.sinh_zero, Real.cosh_zero]
    ring

end Pairing

end HyperbolicLatticeCouplings.Lib.Taut.Simplex
