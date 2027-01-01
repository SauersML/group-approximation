/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FiniteRangeExclusion.Tasep.AiryKernel
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# The heat semigroup applied to the Airy kernel

Averaging `S t (x - L)` over a Gaussian of variance `2 L` gives `S t x`: this is
`exp (L ∂²) S_{t,x-L} = S_{t,x}`.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Complex
open scoped Real NNReal

namespace FiniteRangeExclusion.Airy

theorem norm_integrand (t x u η s : ℝ) :
    ‖integrand t x u η s‖
      = Real.exp (t * η ^ 3 / 3 + x * η ^ 2 - u * η - s ^ 2 * (t * η + x)) := by
  unfold integrand phase
  rw [Complex.norm_exp]
  congr 1
  have e : (t : ℂ) * (η + s * I) ^ 3 / 3 + x * (η + s * I) ^ 2 - u * (η + s * I)
      = ((t * η ^ 3 / 3 + x * η ^ 2 - u * η - s ^ 2 * (t * η + x) : ℝ) : ℂ)
        + ((t * η ^ 2 * s - t * s ^ 3 / 3 + 2 * x * η * s - u * s : ℝ) : ℂ) * I := by
    push_cast
    linear_combination ((t : ℂ) * η * (s : ℂ) ^ 2 + (x : ℂ) * (s : ℂ) ^ 2
      + (t : ℂ) * (s : ℂ) ^ 3 * I / 3) * I_sq
  rw [e, add_re, mul_re, ofReal_re, ofReal_re, ofReal_im, I_re, I_im]
  ring

/-- **The heat semigroup**: `exp (L ∂²) S t (x - L) = S t x`. -/
theorem integral_S_gaussian {t : ℝ} (ht : 0 < t) (x U : ℝ) (L : ℝ≥0) :
    ∫ g, S t (x - L) (U + √2 * g) ∂(gaussianReal 0 L) = S t x U := by
  set η : ℝ := ((L : ℝ) - x + 1) / t with hη
  have h1 : t * η + (x - L) = 1 := by
    rw [hη]
    field_simp
    ring
  have h2 : t * η + x = L + 1 := by linarith
  have hpos1 : 0 < t * η + (x - L) := by rw [h1]; exact one_pos
  have hpos : 0 < t * η + x := by
    rw [h2]
    positivity
  set F : ℝ → ℝ → ℂ := fun g s => integrand t (x - L) (U + √2 * g) η s with hF
  have hint : Integrable (Function.uncurry F) ((gaussianReal 0 L).prod volume) := by
    set C : ℝ := Real.exp (t * η ^ 3 / 3 + (x - L) * η ^ 2 - U * η) with hC
    have hb : Integrable (fun p : ℝ × ℝ => (C * Real.exp (-(√2 * η) * p.1))
        * Real.exp (-1 * p.2 ^ 2)) ((gaussianReal 0 L).prod volume) :=
      Integrable.mul_prod (f := fun g => C * Real.exp (-(√2 * η) * g))
        (g := fun s => Real.exp (-1 * s ^ 2))
        ((integrable_exp_mul_gaussianReal _).const_mul C) (integrable_exp_neg_mul_sq one_pos)
    refine hb.mono' ?_ (ae_of_all _ fun p => le_of_eq ?_)
    · refine Continuous.aestronglyMeasurable ?_
      simp only [hF, Function.uncurry_def, integrand, phase]
      fun_prop
    · simp only [hF, Function.uncurry_apply_pair, Function.uncurry_def]
      rw [norm_integrand, h1, hC, ← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
  have hinner : ∀ s : ℝ, ∫ g, F g s ∂(gaussianReal 0 L) = integrand t x U η s := by
    intro s
    set w : ℂ := η + s * I with hw
    have e : ∀ g : ℝ, F g s
        = cexp (phase t (x - L) U w) * cexp (-(√2 : ℝ) * w * (id g : ℝ)) := by
      intro g
      simp only [hF, integrand, id_eq]
      rw [← Complex.exp_add]
      congr 1
      unfold phase
      rw [← hw]
      push_cast
      ring
    rw [integral_congr_ae (ae_of_all _ e), integral_const_mul]
    have hm := complexMGF_id_gaussianReal (μ := 0) (v := L) (-(√2 : ℝ) * w)
    unfold complexMGF at hm
    rw [hm, ← Complex.exp_add]
    unfold integrand
    congr 1
    unfold phase
    rw [← hw]
    have h2' : ((√2 : ℝ) : ℂ) ^ 2 = 2 := by
      rw [← ofReal_pow, Real.sq_sqrt zero_le_two]
      norm_num
    push_cast
    linear_combination ((L : ℝ) : ℂ) * w ^ 2 / 2 * h2'
  have hswap := integral_integral_swap hint
  have hl : ∫ g, ∫ s, F g s ∂volume ∂(gaussianReal 0 L)
      = ∫ g, lineInt t (x - L) (U + √2 * g) η ∂(gaussianReal 0 L) := rfl
  have hr : ∫ s, ∫ g, F g s ∂(gaussianReal 0 L) = lineInt t x U η :=
    integral_congr_ae (ae_of_all _ hinner)
  rw [hl, hr] at hswap
  have hI : Integrable (fun g => lineInt t (x - L) (U + √2 * g) η) (gaussianReal 0 L) :=
    hint.integral_prod_left
  rw [S_eq ht.le (Or.inl ht) hpos, ← hswap, ← RCLike.re_to_complex, ← integral_re hI,
    ← integral_div]
  refine integral_congr_ae (ae_of_all _ fun g => ?_)
  dsimp only
  rw [S_eq ht.le (Or.inl ht) hpos1, RCLike.re_to_complex]

end FiniteRangeExclusion.Airy
