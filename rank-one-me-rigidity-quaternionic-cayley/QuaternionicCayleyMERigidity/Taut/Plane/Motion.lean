/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import QuaternionicCayleyMERigidity.Taut.Bary.Statement
public import QuaternionicCayleyMERigidity.Taut.Plane.Siegel
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.Sqrt

set_option autoImplicit false

/-!
# A hyperbolic plane in the ball, and enough motions

`Model E W V` is a Euclidean space `E = W × V` with a product that multiplies the norms, and with
the projections `lines` to the lines of this product. The unit ball of `E` is the hyperbolic plane.
For `y` in the ball, `mot y` is the motion that takes `y` to the centre, fixes the boundary point
`(1, 0)` and is affine on the Siegel domain. It is defined on the closed ball. The two rules

  `q (mot y p) (mot y r) * (q y p * q y r) = (1 - ‖y‖²)² * q p r`,
  `(1 - ‖mot y p‖²) * q y p = (1 - ‖y‖²) * (1 - ‖p‖²)`,

where `q p r = ‖p - P_p r‖²` for unit vectors `p`, contain all that is used of these motions. In
particular Busemann functions go to Busemann functions, and every point can be moved to the centre
(`homogeneous`).
-/

@[expose] public section

open Metric Set Filter Topology
open scoped RealInnerProductSpace

namespace QuaternionicCayleyMERigidity.Lib.Taut.Plane

/-- A Euclidean space, split as `W × V`, with a product that multiplies the norms and the
projections to the lines of this product. -/
structure Model (E W V : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    extends Comp W V where
  /-- the splitting -/
  φ : E ≃L[ℝ] W × V
  inner_φ : ∀ p r, ⟪p, r⟫ = ⟪(φ p).1, (φ r).1⟫ + ⟪(φ p).2, (φ r).2⟫
  /-- the projections to the lines -/
  lines : Bary.Lines E
  inner_proj : ∀ (ξ : Bary.Boundary E) r, ⟪lines.proj ξ r, r⟫ = toComp.form (φ ξ) (φ r)

/-! ### Smoothness of the Cayley transform -/

namespace Comp

variable {W V G : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [NormedAddCommGroup G] [NormedSpace ℝ G]
  (A : Comp W V) {n : WithTop ℕ∞} {z : G}

theorem contDiffAt_ivs {f : G → W} (hf : ContDiffAt ℝ n f z) (h : f z ≠ 0) :
    ContDiffAt ℝ n (fun x => ivs (f x)) z := by
  have h1 : ‖f z‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 h)
  exact ((contDiffAt_const (c := (2 : ℝ))).mul ((hf.norm_sq (𝕜 := ℝ)).inv h1)).smul hf

theorem contDiffAt_mul {f : G → W} {g : G → V} (hf : ContDiffAt ℝ n f z)
    (hg : ContDiffAt ℝ n g z) : ContDiffAt ℝ n (fun x => A.mul (f x) (g x)) z :=
  (A.mul.contDiff.contDiffAt.comp z hf).clm_apply hg

theorem contDiffAt_star {f g : G → V} (hf : ContDiffAt ℝ n f z)
    (hg : ContDiffAt ℝ n g z) : ContDiffAt ℝ n (fun x => A.star (f x) (g x)) z :=
  (A.star.contDiff.contDiffAt.comp z hf).clm_apply hg

theorem contDiffAt_conj {f : G → W} (hf : ContDiffAt ℝ n f z) :
    ContDiffAt ℝ n (fun x => A.conj (f x)) z :=
  (((contDiffAt_const (c := (2 : ℝ))).mul
    (hf.inner (𝕜 := ℝ) (contDiffAt_const (c := A.one)))).smul
      (contDiffAt_const (c := A.one))).sub hf

theorem contDiffAt_cay {f : G → W × V} (hf : ContDiffAt ℝ n f z) (h : A.one - (f z).1 ≠ 0) :
    ContDiffAt ℝ n (fun x => A.cay (f x)) z := by
  have h1 : ContDiffAt ℝ n (fun x => A.one - (f x).1) z := contDiffAt_const.sub hf.fst
  have h2 : ‖A.one - (f z).1‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 h)
  exact (contDiffAt_ivs h1 h).prodMk
    (((h1.norm_sq (𝕜 := ℝ)).inv h2).smul (A.contDiffAt_mul h1 hf.snd))

theorem contDiffAt_cayInv {f : G → W × V} (hf : ContDiffAt ℝ n f z) (h : (f z).1 ≠ 0) :
    ContDiffAt ℝ n (fun x => A.cayInv (f x)) z := by
  have h1 : ContDiffAt ℝ n (fun x => ivs (f x).1) z := contDiffAt_ivs hf.fst h
  exact ((contDiffAt_const (c := A.one)).sub h1).prodMk
    (A.contDiffAt_mul (A.contDiffAt_conj h1) hf.snd)

theorem contDiffAt_height {f : G → W × V} (hf : ContDiffAt ℝ n f z) :
    ContDiffAt ℝ n (fun x => A.height (f x)) z :=
  ((hf.fst.inner (𝕜 := ℝ) (contDiffAt_const (c := A.one))).sub
    (contDiffAt_const (c := (1 : ℝ)))).sub (hf.snd.norm_sq (𝕜 := ℝ))

theorem contDiffAt_trInv {f g : G → W × V} (hf : ContDiffAt ℝ n f z) (hg : ContDiffAt ℝ n g z)
    (h : 0 < A.height (f z)) : ContDiffAt ℝ n (fun x => A.trInv (f x) (g x)) z := by
  have h1 := A.contDiffAt_height hf
  have h2 : ContDiffAt ℝ n (fun x => (g x).2 - (f x).2) z := hg.snd.sub hf.snd
  have h3 := (h1.inv h.ne').smul
    (((hg.fst.sub hf.fst).add (h1.smul (contDiffAt_const (c := A.one)))).sub
      ((contDiffAt_const (c := (2 : ℝ))).smul (A.contDiffAt_star hf.snd h2)))
  have h4 := (h1.sqrt h.ne').inv (Real.sqrt_pos.2 h).ne'
  exact (h3.add (contDiffAt_const (c := A.one))).prodMk (h4.smul h2)

end Comp

namespace Model

variable {E W V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  (M : Model E W V)

theorem norm_sq_eq (p : E) : ‖p‖ ^ 2 = ‖(M.φ p).1‖ ^ 2 + ‖(M.φ p).2‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, M.inner_φ, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq]

/-! ### The kernel of the ball -/

/-- For a unit vector `p` this is `‖p - P_p r‖²`. -/
noncomputable def q (p r : E) : ℝ := M.ballKer (M.φ p) (M.φ r)

theorem q_eq (p r : E) : M.q p r = 1 - 2 * ⟪p, r⟫ + M.form (M.φ p) (M.φ r) := by
  rw [q, Comp.ballKer, M.inner_φ]

theorem q_comm (p r : E) : M.q p r = M.q r p := M.ballKer_comm _ _

theorem q_zero_left (r : E) : M.q 0 r = 1 := by
  simp [q, Comp.ballKer, Comp.form]

theorem norm_gap_sq (ξ : Bary.Boundary E) (r : E) :
    ‖(ξ : E) - M.lines.proj ξ r‖ ^ 2 = M.q ξ r := by
  have h1 : ⟪(ξ : E), M.lines.proj ξ r⟫ = ⟪(ξ : E), r⟫ := by
    rw [← M.lines.symm, M.lines.self]
  have h2 : ‖M.lines.proj ξ r‖ ^ 2 = ⟪M.lines.proj ξ r, r⟫ := by
    rw [← real_inner_self_eq_norm_sq, M.lines.symm, M.lines.idem, real_inner_comm]
  rw [norm_sub_sq_real, h1, h2, M.inner_proj, norm_eq_of_mem_sphere ξ, M.q_eq, one_pow]

theorem form_smul_left (c : ℝ) (p r : W × V) : M.form (c • p) r = c ^ 2 * M.form p r := by
  have h1 : M.mul (c • p).1 (c • p).2 = c ^ 2 • M.mul p.1 p.2 := by
    rw [Prod.smul_fst, Prod.smul_snd, map_smul, M.mul_smul_fst, pow_two, mul_smul]
  rw [Comp.form, h1, real_inner_smul_left, Prod.smul_fst, Prod.smul_snd, norm_smul, norm_smul,
    mul_pow, mul_pow, Real.norm_eq_abs, sq_abs, Comp.form]
  ring

theorem exists_unit {p : E} (h : p ≠ 0) : ∃ ξ : Bary.Boundary E, p = ‖p‖ • (ξ : E) := by
  have h0 : ‖p‖ ≠ 0 := norm_ne_zero_iff.2 h
  have h1 : ‖‖p‖⁻¹ • p‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h0]
  refine ⟨⟨_, mem_sphere_zero_iff_norm.2 h1⟩, ?_⟩
  change p = ‖p‖ • ‖p‖⁻¹ • p
  rw [smul_smul, mul_inv_cancel₀ h0, one_smul]

theorem form_smul_unit (ξ : Bary.Boundary E) (c : ℝ) (r : E) :
    M.form (M.φ (c • (ξ : E))) (M.φ r) = c ^ 2 * ⟪M.lines.proj ξ r, r⟫ := by
  rw [map_smul, M.form_smul_left, M.inner_proj]

/-- The square of the inner product is at most the form of the projection. -/
theorem inner_sq_le_form (p r : E) : ⟪p, r⟫ ^ 2 ≤ M.form (M.φ p) (M.φ r) := by
  rcases eq_or_ne p 0 with h | h
  · rw [h, map_zero, inner_zero_left]
    simp [Comp.form]
  · obtain ⟨ξ, hp⟩ := exists_unit h
    generalize ‖p‖ = c at hp
    subst hp
    have h2 : ⟪(ξ : E), r⟫ = ⟪(ξ : E), M.lines.proj ξ r⟫ := by
      rw [← M.lines.symm, M.lines.self]
    have h3 : ‖M.lines.proj ξ r‖ ^ 2 = ⟪M.lines.proj ξ r, r⟫ := by
      rw [← real_inner_self_eq_norm_sq, M.lines.symm, M.lines.idem, real_inner_comm]
    have h5 := abs_real_inner_le_norm (ξ : E) (M.lines.proj ξ r)
    rw [norm_eq_of_mem_sphere ξ, one_mul, ← h2] at h5
    have h4 := pow_le_pow_left₀ (abs_nonneg _) h5 2
    rw [sq_abs] at h4
    rw [M.form_smul_unit, real_inner_smul_left, mul_pow, ← h3]
    exact mul_le_mul_of_nonneg_left h4 (sq_nonneg _)

theorem one_sub_sq_le_q {p r : E} (h : ‖p‖ * ‖r‖ ≤ 1) : (1 - ‖p‖ * ‖r‖) ^ 2 ≤ M.q p r := by
  have h1 := M.inner_sq_le_form p r
  have h2 := real_inner_le_norm p r
  rw [M.q_eq]
  nlinarith [mul_nonneg (sub_nonneg.2 h2) (sub_nonneg.2 h), sq_nonneg (‖p‖ * ‖r‖ - ⟪p, r⟫)]

theorem q_pos {p r : E} (hp : ‖p‖ < 1) (hr : ‖r‖ ≤ 1) : 0 < M.q p r := by
  have h : ‖p‖ * ‖r‖ < 1 :=
    (mul_le_of_le_one_right (norm_nonneg p) hr).trans_lt hp
  exact lt_of_lt_of_le (pow_pos (sub_pos.2 h) 2) (M.one_sub_sq_le_q h.le)

/-! ### Points that are not the pole -/

theorem reg_of_lt {p : E} (hp : ‖p‖ < 1) : M.one - (M.φ p).1 ≠ 0 := by
  intro h
  have h1 := M.norm_sq_eq p
  rw [← sub_eq_zero.1 h, M.norm_one] at h1
  nlinarith [norm_nonneg p, sq_nonneg ‖(M.φ p).2‖]

/-- On the closed ball only the pole `(1, 0)` is excluded. -/
theorem pole_of_not_reg {p : E} (hp : ‖p‖ ≤ 1) (h : M.one - (M.φ p).1 = 0) :
    (M.φ p).1 = M.one ∧ (M.φ p).2 = 0 ∧ ‖p‖ = 1 := by
  have h0 := (sub_eq_zero.1 h).symm
  have h1 := M.norm_sq_eq p
  rw [h0, M.norm_one] at h1
  have h4 : ‖p‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg p) hp
  have h2 : ‖(M.φ p).2‖ ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
  have h3 : ‖p‖ ^ 2 = 1 := by linarith
  exact ⟨h0, norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 h2),
    (pow_eq_one_iff_of_nonneg (norm_nonneg p) two_ne_zero).1 h3⟩

theorem q_pole {p : E} (hp : ‖p‖ ≤ 1) (h : M.one - (M.φ p).1 = 0) (r : E) :
    M.q p r = ‖M.one - (M.φ r).1‖ ^ 2 := by
  obtain ⟨h1, h2, -⟩ := M.pole_of_not_reg hp h
  rw [q, Comp.ballKer, Comp.form, h1, h2, map_zero, inner_zero_left, inner_zero_left, norm_zero,
    M.norm_one, norm_sub_sq_real, M.norm_one]
  ring

theorem height_pos {y : E} (hy : ‖y‖ < 1) : 0 < M.height (M.cay (M.φ y)) := by
  have h := M.height_cay (M.reg_of_lt hy)
  rw [← M.norm_sq_eq] at h
  have h1 : 0 < 1 - ‖y‖ ^ 2 := by nlinarith [norm_nonneg y]
  rw [← h] at h1
  exact (mul_pos_iff_of_pos_right (pow_pos (norm_pos_iff.2 (M.reg_of_lt hy)) 2)).1 h1

theorem height_nonneg {p : E} (hp : ‖p‖ ≤ 1) (h : M.one - (M.φ p).1 ≠ 0) :
    0 ≤ M.height (M.cay (M.φ p)) := by
  have h2 := M.height_cay h
  rw [← M.norm_sq_eq] at h2
  have h1 : 0 ≤ 1 - ‖p‖ ^ 2 := by nlinarith [norm_nonneg p]
  rw [← h2] at h1
  exact (mul_nonneg_iff_of_pos_right (pow_pos (norm_pos_iff.2 h) 2)).1 h1

/-! ### The motions -/

open Classical in
/-- The motion that takes `y` to the centre. -/
noncomputable def mot (y p : E) : E :=
  if M.one - (M.φ p).1 = 0 then p
  else M.φ.symm (M.cayInv (M.trInv (M.cay (M.φ y)) (M.cay (M.φ p))))

theorem mot_of_not_reg {p : E} (y : E) (h : M.one - (M.φ p).1 = 0) : M.mot y p = p := if_pos h

theorem mot_of_reg {p : E} (y : E) (h : M.one - (M.φ p).1 ≠ 0) :
    M.mot y p = M.φ.symm (M.cayInv (M.trInv (M.cay (M.φ y)) (M.cay (M.φ p)))) := if_neg h

variable {M} {y p r : E}

theorem height_trInv (hy : ‖y‖ < 1) (p : E) :
    M.height (M.cay (M.φ y)) * M.height (M.trInv (M.cay (M.φ y)) (M.cay (M.φ p))) =
      M.height (M.cay (M.φ p)) := by
  rw [← M.height_tr (M.height_pos hy), M.tr_trInv (M.height_pos hy)]

theorem trInv_fst_ne_zero (hy : ‖y‖ < 1) (hp : ‖p‖ ≤ 1) (h : M.one - (M.φ p).1 ≠ 0) :
    (M.trInv (M.cay (M.φ y)) (M.cay (M.φ p))).1 ≠ 0 := by
  refine M.fst_ne_zero ?_
  have h1 := height_trInv (M := M) hy p
  have h2 := M.height_nonneg hp h
  rw [← h1] at h2
  exact (mul_nonneg_iff_of_pos_left (M.height_pos hy)).1 h2

theorem mot_spec (hy : ‖y‖ < 1) (hp : ‖p‖ ≤ 1) (h : M.one - (M.φ p).1 ≠ 0) :
    M.one - (M.φ (M.mot y p)).1 ≠ 0 ∧
      M.cay (M.φ (M.mot y p)) = M.trInv (M.cay (M.φ y)) (M.cay (M.φ p)) := by
  have h1 := trInv_fst_ne_zero hy hp h
  rw [M.mot_of_reg y h, ContinuousLinearEquiv.apply_symm_apply]
  refine ⟨?_, M.cay_cayInv h1⟩
  rw [M.one_sub_cayInv]
  exact Comp.ivs_ne_zero h1

theorem mot_self (hy : ‖y‖ < 1) : M.mot y y = 0 := by
  rw [M.mot_of_reg y (M.reg_of_lt hy), M.trInv_self (M.height_pos hy), M.cayInv_two, map_zero]

theorem mot_zero_left (p : E) : M.mot 0 p = p := by
  by_cases h : M.one - (M.φ p).1 = 0
  · exact M.mot_of_not_reg 0 h
  · rw [M.mot_of_reg 0 h, map_zero, M.cay_zero, M.trInv_two, M.cayInv_cay h,
      ContinuousLinearEquiv.symm_apply_apply]

/-- The motions are conformal for the kernel, with an unknown factor. -/
theorem exists_factor (hy : ‖y‖ < 1) : ∃ ρ : E → ℝ,
    (∀ p r, ‖p‖ ≤ 1 → ‖r‖ ≤ 1 → M.q (M.mot y p) (M.mot y r) = ρ p * ρ r * M.q p r) ∧
      ∀ p, ‖p‖ ≤ 1 → 1 - ‖M.mot y p‖ ^ 2 = ρ p * (1 - ‖p‖ ^ 2) := by
  classical
  have ha := M.height_pos hy
  obtain ⟨a, ha'⟩ : ∃ a, a = M.height (M.cay (M.φ y)) := ⟨_, rfl⟩
  have ha0 : a ≠ 0 := by
    rw [ha']
    exact ha.ne'
  -- the factor
  obtain ⟨ρ, hρ⟩ : ∃ ρ : E → ℝ, ρ = fun p => if M.one - (M.φ p).1 = 0 then a else
      ‖M.one - (M.φ (M.mot y p)).1‖ ^ 2 / (a * ‖M.one - (M.φ p).1‖ ^ 2) := ⟨_, rfl⟩
  have hρ1 : ∀ p, M.one - (M.φ p).1 = 0 → ρ p = a := fun p h => by
    rw [hρ]
    exact if_pos h
  have hρ2 : ∀ p, M.one - (M.φ p).1 ≠ 0 → ρ p * (a * ‖M.one - (M.φ p).1‖ ^ 2) =
      ‖M.one - (M.φ (M.mot y p)).1‖ ^ 2 := fun p h => by
    have h1 : ρ p = ‖M.one - (M.φ (M.mot y p)).1‖ ^ 2 / (a * ‖M.one - (M.φ p).1‖ ^ 2) := by
      rw [hρ]
      exact if_neg h
    rw [h1, div_mul_cancel₀]
    exact mul_ne_zero ha0 (pow_ne_zero 2 (norm_ne_zero_iff.2 h))
  -- the pole
  have hpole : ∀ p r, ‖p‖ ≤ 1 → M.one - (M.φ p).1 = 0 →
      M.q (M.mot y p) (M.mot y r) = ρ p * ρ r * M.q p r := by
    intro p r hp h
    rw [M.mot_of_not_reg y h, M.q_pole hp h, M.q_pole hp h, hρ1 p h]
    by_cases h' : M.one - (M.φ r).1 = 0
    · rw [M.mot_of_not_reg y h', h', norm_zero]
      ring
    · linear_combination -hρ2 r h'
  refine ⟨ρ, fun p r hp hr => ?_, fun p hp => ?_⟩
  · by_cases h : M.one - (M.φ p).1 = 0
    · exact hpole p r hp h
    by_cases h' : M.one - (M.φ r).1 = 0
    · rw [M.q_comm, hpole r p hr h', M.q_comm p r, mul_comm (ρ r)]
    have hc : ‖M.one - (M.φ p).1‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 h)
    have hd : ‖M.one - (M.φ r).1‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 h')
    obtain ⟨g1, g2⟩ := mot_spec hy hp h
    obtain ⟨g1', g2'⟩ := mot_spec hy hr h'
    have k1 := M.ker_cay h' h
    have k2 := M.ker_cay g1' g1
    have k3 := M.ker_tr ha (M.trInv (M.cay (M.φ y)) (M.cay (M.φ r)))
      (M.trInv (M.cay (M.φ y)) (M.cay (M.φ p)))
    rw [M.tr_trInv ha, M.tr_trInv ha, ← ha'] at k3
    rw [g2, g2'] at k2
    rw [k3] at k1
    have e1 := hρ2 p h
    have e2 := hρ2 r h'
    change M.ballKer (M.φ (M.mot y p)) (M.φ (M.mot y r)) =
      ρ p * ρ r * M.ballKer (M.φ p) (M.φ r)
    generalize ‖M.one - (M.φ p).1‖ ^ 2 = c at hc e1 k1
    generalize ‖M.one - (M.φ r).1‖ ^ 2 = d at hd e2 k1
    generalize ‖M.one - (M.φ (M.mot y p)).1‖ ^ 2 = c' at e1 k2
    generalize ‖M.one - (M.φ (M.mot y r)).1‖ ^ 2 = d' at e2 k2
    generalize M.ballKer (M.φ (M.mot y p)) (M.φ (M.mot y r)) = B' at k2 ⊢
    generalize M.ballKer (M.φ p) (M.φ r) = B at k1 ⊢
    have h0 : a ^ 2 * c * d ≠ 0 := mul_ne_zero (mul_ne_zero (pow_ne_zero 2 ha0) hc) hd
    refine mul_left_cancel₀ h0 ?_
    linear_combination (c' * d' / 4) * k1 - (a ^ 2 * c * d / 4) * k2 -
      (ρ r * (a * d) * B) * e1 - (c' * B) * e2
  · by_cases h : M.one - (M.φ p).1 = 0
    · rw [M.mot_of_not_reg y h, (M.pole_of_not_reg hp h).2.2]
      ring
    · obtain ⟨g1, g2⟩ := mot_spec hy hp h
      have k1 := M.height_cay h
      have k2 := M.height_cay g1
      have k3 := height_trInv (M := M) hy p
      rw [← M.norm_sq_eq] at k1 k2
      rw [g2] at k2
      rw [← ha'] at k3
      linear_combination ρ p * k1 - k2 -
        M.height (M.trInv (M.cay (M.φ y)) (M.cay (M.φ p))) * hρ2 p h +
        ρ p * ‖M.one - (M.φ p).1‖ ^ 2 * k3

theorem factor_eq (hy : ‖y‖ < 1) {ρ : E → ℝ}
    (h1 : ∀ p r, ‖p‖ ≤ 1 → ‖r‖ ≤ 1 → M.q (M.mot y p) (M.mot y r) = ρ p * ρ r * M.q p r)
    (h2 : ∀ p, ‖p‖ ≤ 1 → 1 - ‖M.mot y p‖ ^ 2 = ρ p * (1 - ‖p‖ ^ 2)) (hp : ‖p‖ ≤ 1) :
    ρ p * M.q y p = 1 - ‖y‖ ^ 2 := by
  have h3 := h1 y p hy.le hp
  have h4 := h2 y hy.le
  rw [mot_self hy, M.q_zero_left] at h3
  rw [mot_self hy, norm_zero] at h4
  have h5 : ρ y ≠ 0 := by
    intro h
    rw [h] at h3
    norm_num at h3
  refine mul_left_cancel₀ h5 ?_
  linear_combination h4 - h3

/-- The first rule. -/
theorem q_mot (hy : ‖y‖ < 1) (hp : ‖p‖ ≤ 1) (hr : ‖r‖ ≤ 1) :
    M.q (M.mot y p) (M.mot y r) * (M.q y p * M.q y r) = (1 - ‖y‖ ^ 2) ^ 2 * M.q p r := by
  obtain ⟨ρ, h1, h2⟩ := exists_factor (M := M) hy
  have h3 := factor_eq hy h1 h2 hp
  have h4 := factor_eq hy h1 h2 hr
  calc M.q (M.mot y p) (M.mot y r) * (M.q y p * M.q y r) =
      ρ p * M.q y p * (ρ r * M.q y r) * M.q p r := by
        rw [h1 p r hp hr]
        ring
    _ = (1 - ‖y‖ ^ 2) ^ 2 * M.q p r := by
        rw [h3, h4]
        ring

/-- The second rule. -/
theorem one_sub_norm_mot (hy : ‖y‖ < 1) (hp : ‖p‖ ≤ 1) :
    (1 - ‖M.mot y p‖ ^ 2) * M.q y p = (1 - ‖y‖ ^ 2) * (1 - ‖p‖ ^ 2) := by
  obtain ⟨ρ, h1, h2⟩ := exists_factor (M := M) hy
  have h3 := factor_eq hy h1 h2 hp
  rw [h2 p hp, ← h3]
  ring

theorem norm_mot_le (hy : ‖y‖ < 1) (hp : ‖p‖ ≤ 1) : ‖M.mot y p‖ ≤ 1 := by
  have h1 := one_sub_norm_mot (M := M) hy hp
  have h2 := M.q_pos hy hp
  have h3 : 0 ≤ (1 - ‖y‖ ^ 2) * (1 - ‖p‖ ^ 2) := by
    refine mul_nonneg ?_ ?_
    · nlinarith [norm_nonneg y]
    · nlinarith [norm_nonneg p]
  rw [← h1] at h3
  have h4 := (mul_nonneg_iff_of_pos_right h2).1 h3
  nlinarith [norm_nonneg (M.mot y p)]

theorem norm_mot_lt (hy : ‖y‖ < 1) (hp : ‖p‖ < 1) : ‖M.mot y p‖ < 1 := by
  have h1 := one_sub_norm_mot (M := M) hy hp.le
  have h2 := M.q_pos hy hp.le
  have h3 : 0 < (1 - ‖y‖ ^ 2) * (1 - ‖p‖ ^ 2) := by
    refine mul_pos ?_ ?_
    · nlinarith [norm_nonneg y]
    · nlinarith [norm_nonneg p]
  rw [← h1] at h3
  have h4 := (mul_pos_iff_of_pos_right h2).1 h3
  nlinarith [norm_nonneg (M.mot y p)]

theorem norm_mot_eq (hy : ‖y‖ < 1) (hp : ‖p‖ = 1) : ‖M.mot y p‖ = 1 := by
  have h1 := one_sub_norm_mot (M := M) hy hp.le
  have h2 := M.q_pos hy hp.le
  rw [hp, one_pow, sub_self, mul_zero] at h1
  have h3 := (mul_eq_zero.1 h1).resolve_right h2.ne'
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 (sub_eq_zero.1 h3).symm

/-- The motions form a group that acts simply transitively. -/
theorem mot_mot {x : E} (hy : ‖y‖ < 1) (hx : ‖x‖ < 1) (hp : ‖p‖ ≤ 1) :
    M.mot (M.mot y x) (M.mot y p) = M.mot x p := by
  by_cases h : M.one - (M.φ p).1 = 0
  · rw [M.mot_of_not_reg y h, M.mot_of_not_reg _ h, M.mot_of_not_reg _ h]
  · obtain ⟨g1, g2⟩ := mot_spec hy hp h
    obtain ⟨-, g3⟩ := mot_spec hy hx.le (M.reg_of_lt hx)
    rw [M.mot_of_reg _ g1, g2, g3, M.trInv_trInv (M.height_pos hy) (M.height_pos hx),
      M.mot_of_reg x h]

/-- The inverse of `mot y` is `mot (mot y 0)`. -/
theorem mot_inv_mot (hy : ‖y‖ < 1) (hp : ‖p‖ ≤ 1) : M.mot (M.mot y 0) (M.mot y p) = p := by
  have h0 : ‖(0 : E)‖ < 1 := by
    rw [norm_zero]
    exact one_pos
  rw [mot_mot hy h0 hp, mot_zero_left]

theorem norm_mot_zero (hy : ‖y‖ < 1) : ‖M.mot y 0‖ < 1 :=
  norm_mot_lt hy (by rw [norm_zero]; exact one_pos)

theorem mot_inv_zero (hy : ‖y‖ < 1) : M.mot (M.mot y 0) 0 = y := by
  have h := mot_inv_mot (M := M) hy hy.le
  rwa [mot_self hy] at h

theorem mot_mot_inv (hy : ‖y‖ < 1) (hp : ‖p‖ ≤ 1) : M.mot y (M.mot (M.mot y 0) p) = p := by
  have h := mot_inv_mot (M := M) (norm_mot_zero (M := M) hy) hp
  rwa [mot_inv_zero hy] at h

/-! ### Continuity and smoothness -/

theorem contDiffAt_mot {n : WithTop ℕ∞} (hy : ‖y‖ < 1) (hp : ‖p‖ ≤ 1)
    (h : M.one - (M.φ p).1 ≠ 0) :
    ContDiffAt ℝ n (fun z : E × E => M.mot z.1 z.2) (y, p) := by
  have h1 : ContDiffAt ℝ n (fun z : E × E => M.φ z.1) (y, p) :=
    M.φ.contDiff.contDiffAt.comp (y, p) contDiffAt_fst
  have h2 : ContDiffAt ℝ n (fun z : E × E => M.φ z.2) (y, p) :=
    M.φ.contDiff.contDiffAt.comp (y, p) contDiffAt_snd
  have h3 := M.contDiffAt_trInv (M.contDiffAt_cay h1 (M.reg_of_lt hy)) (M.contDiffAt_cay h2 h)
    (M.height_pos hy)
  have h4 := M.φ.symm.contDiff.contDiffAt.comp (y, p)
    (M.contDiffAt_cayInv h3 (trInv_fst_ne_zero hy hp h))
  refine h4.congr_of_eventuallyEq ?_
  have h5 : ContinuousAt (fun z : E × E => M.one - (M.φ z.2).1) (y, p) :=
    (contDiffAt_const.sub h2.fst).continuousAt
  filter_upwards [h5.eventually_ne h] with z hz
  exact M.mot_of_reg z.1 hz

theorem contDiffAt_mot_right {n : WithTop ℕ∞} (hy : ‖y‖ < 1) (hp : ‖p‖ < 1) :
    ContDiffAt ℝ n (M.mot y) p :=
  (contDiffAt_mot (M := M) hy hp.le (M.reg_of_lt hp)).comp p
    (contDiffAt_const.prodMk contDiffAt_id)

/-- The distance to the pole. -/
theorem norm_sub_pole_sq_le {p₀ : E} (h0 : ‖p₀‖ ≤ 1) (h : M.one - (M.φ p₀).1 = 0)
    (hp : ‖p‖ ≤ 1) : ‖p - p₀‖ ^ 2 ≤ 2 * √(M.q p₀ p) := by
  obtain ⟨h1, h2, h3⟩ := M.pole_of_not_reg h0 h
  have h4 : ⟪p, p₀⟫ = ⟪(M.φ p).1, M.one⟫ := by
    rw [M.inner_φ, h1, h2, inner_zero_right, add_zero]
  have h5 : 1 - ⟪(M.φ p).1, M.one⟫ ≤ ‖M.one - (M.φ p).1‖ := by
    have h6 := real_inner_le_norm (M.one - (M.φ p).1) M.one
    rwa [inner_sub_left, M.inner_one_one, M.norm_one, mul_one] at h6
  have h6 : ‖p‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg p) hp
  rw [M.q_pole h0 h, Real.sqrt_sq (norm_nonneg _), norm_sub_sq_real, h4, h3]
  linarith

theorem continuousOn_mot (hy : ‖y‖ < 1) : ContinuousOn (M.mot y) (closedBall 0 1) := by
  intro p hp
  have hp' : ‖p‖ ≤ 1 := mem_closedBall_zero_iff.1 hp
  by_cases h : M.one - (M.φ p).1 = 0
  · have hq : Continuous fun r => M.q p r := by
      simp only [M.q_pole hp' h]
      exact ((continuous_const.sub (continuous_fst.comp M.φ.continuous)).norm.pow 2)
    have hp0 : M.q p p = 0 := by
      rw [M.q_pole hp' h, h, norm_zero]
      norm_num
    obtain ⟨c, hc, hc'⟩ : ∃ c : ℝ, 0 < c ∧ ∀ r, ‖r‖ ≤ 1 → c ≤ M.q y r := by
      refine ⟨(1 - ‖y‖) ^ 2, pow_pos (sub_pos.2 hy) 2, fun r hr => ?_⟩
      have h1 : ‖y‖ * ‖r‖ ≤ ‖y‖ := mul_le_of_le_one_right (norm_nonneg y) hr
      refine le_trans ?_ (M.one_sub_sq_le_q (h1.trans hy.le))
      exact pow_le_pow_left₀ (sub_nonneg.2 hy.le) (by linarith) 2
    have hb : ∀ r ∈ closedBall (0 : E) 1, ‖M.mot y r - M.mot y p‖ ^ 2 ≤
        2 * √((c * c)⁻¹ * M.q p r) := by
      intro r hr
      have hr' : ‖r‖ ≤ 1 := mem_closedBall_zero_iff.1 hr
      have h1 := q_mot (M := M) hy hp' hr'
      rw [M.mot_of_not_reg y h] at h1 ⊢
      refine (norm_sub_pole_sq_le hp' h (norm_mot_le hy hr')).trans ?_
      refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) zero_le_two
      have h2 : 0 ≤ M.q p (M.mot y r) := by
        rw [M.q_pole hp' h]
        exact sq_nonneg _
      have h3 : 0 ≤ M.q p r := by
        rw [M.q_pole hp' h]
        exact sq_nonneg _
      have h4 : c * c ≤ M.q y p * M.q y r :=
        mul_le_mul (hc' p hp') (hc' r hr') hc.le (hc.le.trans (hc' p hp'))
      have h5 : (1 - ‖y‖ ^ 2) ^ 2 ≤ 1 := by
        refine pow_le_one₀ ?_ ?_
        · nlinarith [norm_nonneg y]
        · linarith [sq_nonneg ‖y‖]
      rw [inv_mul_eq_div, le_div_iff₀ (mul_pos hc hc)]
      calc M.q p (M.mot y r) * (c * c) ≤ M.q p (M.mot y r) * (M.q y p * M.q y r) :=
            mul_le_mul_of_nonneg_left h4 h2
        _ = (1 - ‖y‖ ^ 2) ^ 2 * M.q p r := h1
        _ ≤ 1 * M.q p r := mul_le_mul_of_nonneg_right h5 h3
        _ = M.q p r := one_mul _
    have ht : Tendsto (fun r => 2 * √((c * c)⁻¹ * M.q p r)) (𝓝[closedBall 0 1] p) (𝓝 0) := by
      have h1 : Continuous fun r => 2 * √((c * c)⁻¹ * M.q p r) :=
        continuous_const.mul (continuous_const.mul hq).sqrt
      have h2 := h1.tendsto p
      rw [hp0, mul_zero, Real.sqrt_zero, mul_zero] at h2
      exact h2.mono_left nhdsWithin_le_nhds
    have ht2 : Tendsto (fun r => ‖M.mot y r - M.mot y p‖ ^ 2) (𝓝[closedBall 0 1] p) (𝓝 0) :=
      squeeze_zero' (Eventually.of_forall fun r => sq_nonneg _)
        (by filter_upwards [self_mem_nhdsWithin] with r hr using hb r hr) ht
    have ht3 := ht2.sqrt
    simp only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] at ht3
    exact tendsto_iff_norm_sub_tendsto_zero.2 ht3
  · have h1 := (contDiffAt_mot (M := M) (n := 0) hy hp' h).continuousAt
    have h2 : ContinuousAt (fun r : E => (y, r)) p := by fun_prop
    exact (ContinuousAt.comp (f := fun r : E => (y, r)) (g := fun z : E × E => M.mot z.1 z.2)
      h1 h2).continuousWithinAt

/-- For a fixed point of the closed ball the motion depends continuously on `y`. -/
theorem continuousAt_mot_left (hy : ‖y‖ < 1) (hp : ‖p‖ ≤ 1) :
    ContinuousAt (fun y => M.mot y p) y := by
  by_cases h : M.one - (M.φ p).1 = 0
  · simp only [M.mot_of_not_reg _ h]
    exact continuousAt_const
  · have h1 := (contDiffAt_mot (M := M) (n := 0) hy hp h).continuousAt
    have h2 : ContinuousAt (fun x : E => (x, p)) y := by fun_prop
    exact ContinuousAt.comp (f := fun x : E => (x, p)) (g := fun z : E × E => M.mot z.1 z.2) h1 h2

/-! ### Busemann functions -/

theorem busemann_eq (ξ : Bary.Boundary E) (p : E) :
    M.lines.busemann ξ p = (Real.log (M.q ξ p) - Real.log (1 - ‖p‖ ^ 2)) / 2 := by
  rw [Bary.Lines.busemann, ← M.norm_gap_sq, Real.log_pow]
  push_cast
  ring

/-- The motion on the boundary. -/
noncomputable def bd (hy : ‖y‖ < 1) : Bary.Boundary E ≃ₜ Bary.Boundary E where
  toFun ξ := ⟨M.mot y ξ, mem_sphere_zero_iff_norm.2 (norm_mot_eq hy (norm_eq_of_mem_sphere ξ))⟩
  invFun ξ := ⟨M.mot (M.mot y 0) ξ,
    mem_sphere_zero_iff_norm.2 (norm_mot_eq (norm_mot_zero hy) (norm_eq_of_mem_sphere ξ))⟩
  left_inv ξ := Subtype.ext (mot_inv_mot hy (norm_eq_of_mem_sphere ξ).le)
  right_inv ξ := Subtype.ext (mot_mot_inv hy (norm_eq_of_mem_sphere ξ).le)
  continuous_toFun := ((continuousOn_mot hy).comp_continuous continuous_subtype_val
    fun ξ => sphere_subset_closedBall ξ.2).subtype_mk _
  continuous_invFun := ((continuousOn_mot (norm_mot_zero hy)).comp_continuous
    continuous_subtype_val fun ξ => sphere_subset_closedBall ξ.2).subtype_mk _

theorem coe_bd (hy : ‖y‖ < 1) (ξ : Bary.Boundary E) : (bd (M := M) hy ξ : E) = M.mot y ξ := rfl

/-- Busemann functions go to Busemann functions, up to constants. -/
theorem busemann_mot (hy : ‖y‖ < 1) (hp : ‖p‖ < 1) (ξ : Bary.Boundary E) :
    M.lines.busemann (bd (M := M) hy ξ) (M.mot y p) =
      M.lines.busemann ξ p - M.lines.busemann ξ y := by
  have hξ : ‖(ξ : E)‖ = 1 := norm_eq_of_mem_sphere ξ
  have h1 := q_mot (M := M) hy hξ.le hp.le
  have h2 := one_sub_norm_mot (M := M) hy hp.le
  have q1 : 0 < M.q ξ p := by
    rw [M.q_comm]
    exact M.q_pos hp hξ.le
  have q2 : 0 < M.q y ξ := M.q_pos hy hξ.le
  have q3 : 0 < M.q y p := M.q_pos hy hp.le
  have q4 : 0 < M.q (M.mot y ξ) (M.mot y p) := by
    rw [M.q_comm]
    exact M.q_pos (norm_mot_lt hy hp) (norm_mot_le hy hξ.le)
  have hsq : ∀ {x : E}, ‖x‖ < 1 → 0 < 1 - ‖x‖ ^ 2 := fun {x} hx => by
    nlinarith [norm_nonneg x]
  have l1 := congrArg Real.log h1
  have l2 := congrArg Real.log h2
  rw [Real.log_mul q4.ne' (mul_pos q2 q3).ne', Real.log_mul q2.ne' q3.ne',
    Real.log_mul (pow_pos (hsq hy) 2).ne' q1.ne', Real.log_pow] at l1
  rw [Real.log_mul (hsq (norm_mot_lt hy hp)).ne' q3.ne',
    Real.log_mul (hsq hy).ne' (hsq hp).ne'] at l2
  rw [busemann_eq, busemann_eq, busemann_eq, coe_bd, M.q_comm ξ y]
  push_cast at l1
  linarith

/-- `mot y` as a motion of the space of lines. -/
noncomputable def motion (hy : ‖y‖ < 1) : M.lines.Motion where
  toFun := M.mot y
  invFun := M.mot (M.mot y 0)
  bd := bd (M := M) hy
  mapsTo _ hp := mem_ball_zero_iff.2 (norm_mot_lt hy (mem_ball_zero_iff.1 hp))
  mapsTo_inv _ hp := mem_ball_zero_iff.2
    (norm_mot_lt (norm_mot_zero hy) (mem_ball_zero_iff.1 hp))
  left_inv _ hp := mot_inv_mot hy (mem_ball_zero_iff.1 hp).le
  right_inv _ hp := mot_mot_inv hy (mem_ball_zero_iff.1 hp).le
  smooth _ hp := (contDiffAt_mot_right hy (mem_ball_zero_iff.1 hp)).contDiffWithinAt
  smooth_inv _ hp :=
    (contDiffAt_mot_right (norm_mot_zero hy) (mem_ball_zero_iff.1 hp)).contDiffWithinAt
  busemann_sub ξ x hx p hp := by
    rw [M.busemann_mot hy (mem_ball_zero_iff.1 hp) ξ, M.busemann_mot hy (mem_ball_zero_iff.1 hx) ξ]
    ring

variable (M) in
/-- Every point can be moved to the centre. -/
theorem homogeneous : M.lines.Homogeneous := fun y hy =>
  ⟨M.motion (y := y) (mem_ball_zero_iff.1 hy), by exact M.mot_self (y := y) (mem_ball_zero_iff.1 hy)⟩

end Model

end QuaternionicCayleyMERigidity.Lib.Taut.Plane
