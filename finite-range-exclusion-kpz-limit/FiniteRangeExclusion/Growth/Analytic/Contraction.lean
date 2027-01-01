/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FiniteRangeExclusion.Growth.Analytic.Statement
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Operators with nonpositive real part generate contractions

If `Re ⟨x, A x⟩ ≤ 0` for all `x`, then `‖exp (t A)‖ ≤ 1` for `t ≥ 0` (`norm_exp_smul_le_one`): the
derivative of `‖exp (t A) x‖ ^ 2` in `t` is twice the real part of `⟨u, A u⟩` at `u = exp (t A) x`.

For an evolution that is interrupted by other operators, as in a correlation at several times, the
norm is at most the product of their norms (`norm_evolve_le`).  Along the straight path between two
generators the evolution is an analytic function of the parameter (`differentiable_evolve_mix`).
-/

@[expose] public section

set_option autoImplicit false

open Set

namespace FiniteRangeExclusion.Growth.Analytic

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The evolution solves the differential equation. -/
theorem hasDerivAt_exp_smul_apply (A : H →L[ℂ] H) (x : H) (s : ℝ) :
    HasDerivAt (fun s : ℝ ↦ NormedSpace.exp ((s : ℂ) • A) x)
      (A (NormedSpace.exp ((s : ℂ) • A) x)) s := by
  have h1 : HasDerivAt (fun z : ℂ ↦ NormedSpace.exp (z • A) x)
      (A (NormedSpace.exp ((s : ℂ) • A) x)) (s : ℂ) := by
    refine ((hasDerivAt_exp_smul_const' (𝕂 := ℂ) A (s : ℂ)).clm_apply
      (hasDerivAt_const (s : ℂ) x)).congr_deriv ?_
    have h0 : NormedSpace.exp ((s : ℂ) • A) 0 = 0 := map_zero _
    change A (NormedSpace.exp ((s : ℂ) • A) x) + NormedSpace.exp ((s : ℂ) • A) 0 =
      A (NormedSpace.exp ((s : ℂ) • A) x)
    rw [h0, add_zero]
  have h2 : HasDerivAt (fun y : ℝ ↦ (y : ℂ)) ((1 : ℝ) : ℂ) s := (hasDerivAt_id s).ofReal_comp
  exact (HasDerivAt.scomp s h1 h2).congr_deriv (by rw [Complex.ofReal_one, one_smul])

/-- An operator with nonpositive real part generates contractions, for one vector. -/
theorem norm_exp_smul_apply_le {A : H →L[ℂ] H} (hA : ∀ x, (inner ℂ x (A x)).re ≤ 0) {t : ℝ}
    (ht : 0 ≤ t) (x : H) : ‖NormedSpace.exp ((t : ℂ) • A) x‖ ≤ ‖x‖ := by
  obtain ⟨u, hu⟩ : ∃ u : ℝ → H, u = fun s : ℝ ↦ NormedSpace.exp ((s : ℂ) • A) x :=
    ⟨_, rfl⟩
  have hd : ∀ s, HasDerivAt u (A (u s)) s := by
    intro s
    rw [hu]
    exact hasDerivAt_exp_smul_apply A x s
  have hf : (fun s ↦ ‖u s‖ ^ 2) = fun s ↦ Complex.reCLM (inner ℂ (u s) (u s)) := by
    funext s
    rw [Complex.reCLM_apply]
    exact (inner_self_eq_norm_sq (𝕜 := ℂ) (u s)).symm
  have hn : ∀ s, HasDerivAt (fun s ↦ ‖u s‖ ^ 2) (2 * (inner ℂ (u s) (A (u s))).re) s := by
    intro s
    rw [hf]
    refine (Complex.reCLM.hasFDerivAt.comp_hasDerivAt s
      (HasDerivAt.inner ℂ (hd s) (hd s))).congr_deriv ?_
    have h1 : (inner ℂ (A (u s)) (u s)).re = (inner ℂ (u s) (A (u s))).re :=
      inner_re_symm (𝕜 := ℂ) (A (u s)) (u s)
    rw [Complex.reCLM_apply, Complex.add_re, h1]
    ring
  have hanti : Antitone fun s ↦ ‖u s‖ ^ 2 := by
    refine antitone_of_hasDerivAt_nonpos hn fun s ↦ ?_
    change 2 * (inner ℂ (u s) (A (u s))).re ≤ 0
    linarith [hA (u s)]
  have h0 : u 0 = x := by
    have h : NormedSpace.exp (((0 : ℝ) : ℂ) • A) = 1 := by
      rw [Complex.ofReal_zero, zero_smul, NormedSpace.exp_zero]
    rw [hu]
    exact congrArg (fun E : H →L[ℂ] H ↦ E x) h
  have h2 : ‖u t‖ ^ 2 ≤ ‖u 0‖ ^ 2 := hanti ht
  rw [h0] at h2
  have h3 : ‖u t‖ ≤ ‖x‖ := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h2
  rwa [hu] at h3

/-- An operator with nonpositive real part generates contractions. -/
theorem norm_exp_smul_le_one {A : H →L[ℂ] H} (hA : ∀ x, (inner ℂ x (A x)).re ≤ 0) {t : ℝ}
    (ht : 0 ≤ t) : ‖NormedSpace.exp ((t : ℂ) • A)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
    rw [one_mul]
    exact norm_exp_smul_apply_le hA ht x

/-- The norm of an interrupted evolution is at most the product of the norms of the operators in
between. -/
theorem norm_evolve_le {R : H →L[ℂ] H} (hR : ∀ x, (inner ℂ x (R x)).re ≤ 0)
    (s : List (ℝ × (H →L[ℂ] H))) (hs : ∀ p ∈ s, 0 ≤ p.1) :
    ‖evolve R s‖ ≤ (s.map fun p ↦ ‖p.2‖).prod := by
  induction s with
  | nil =>
    change ‖ContinuousLinearMap.id ℂ H‖ ≤ 1
    exact ContinuousLinearMap.norm_id_le
  | cons p s ih =>
    have h1 : ‖NormedSpace.exp ((p.1 : ℂ) • R)‖ ≤ 1 :=
      norm_exp_smul_le_one hR (hs p List.mem_cons_self)
    have h2 : ‖evolve R s‖ ≤ (s.map fun p ↦ ‖p.2‖).prod :=
      ih fun q hq ↦ hs q (List.mem_cons_of_mem _ hq)
    have h3 : evolve R (p :: s) = NormedSpace.exp ((p.1 : ℂ) • R) * p.2 * evolve R s := rfl
    have h4 : ‖NormedSpace.exp ((p.1 : ℂ) • R) * p.2‖ ≤ ‖p.2‖ :=
      (norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) h1)
    rw [h3, List.map_cons, List.prod_cons]
    exact (norm_mul_le _ _).trans (mul_le_mul h4 h2 (norm_nonneg _) (norm_nonneg _))

/-- Along the straight path between two generators the evolution is analytic. -/
theorem differentiable_evolve_mix (A B : H →L[ℂ] H) (s : List (ℝ × (H →L[ℂ] H))) :
    Differentiable ℂ fun k : ℂ ↦ evolve (mix A B k) s := by
  induction s with
  | nil => exact differentiable_const (1 : H →L[ℂ] H)
  | cons p s ih =>
    have h1 : Differentiable ℂ fun k : ℂ ↦ (p.1 : ℂ) • mix A B k :=
      ((((differentiable_const (1 : ℂ)).sub differentiable_id).smul_const A).add
        (differentiable_id.smul_const B)).const_smul (p.1 : ℂ)
    have h2 : Differentiable ℂ fun k : ℂ ↦ NormedSpace.exp ((p.1 : ℂ) • mix A B k) := fun k ↦
      DifferentiableAt.comp (f := fun k : ℂ ↦ (p.1 : ℂ) • mix A B k) k
        (NormedSpace.exp_analytic (𝕂 := ℂ) ((p.1 : ℂ) • mix A B k)).differentiableAt (h1 k)
    have h3 : (fun k : ℂ ↦ evolve (mix A B k) (p :: s)) = (fun k : ℂ ↦
        NormedSpace.exp ((p.1 : ℂ) • mix A B k) * p.2) * fun k : ℂ ↦ evolve (mix A B k) s := rfl
    rw [h3]
    exact (h2.mul_const p.2).mul ih

/-- A correlation at several times is an analytic function on the path. -/
theorem differentiable_correlation (A B : H →L[ℂ] H) (s : List (ℝ × (H →L[ℂ] H))) (c : ℂ)
    (f g : H) : Differentiable ℂ fun k : ℂ ↦ c * inner ℂ f (evolve (mix A B k) s g) := by
  have h1 : Differentiable ℂ fun k : ℂ ↦ evolve (mix A B k) s g :=
    (differentiable_evolve_mix A B s).clm_apply (differentiable_const g)
  have h2 : Differentiable ℂ fun k : ℂ ↦ innerSL ℂ f (evolve (mix A B k) s g) :=
    (innerSL ℂ f).differentiable.comp h1
  exact h2.const_mul c

end FiniteRangeExclusion.Growth.Analytic
