/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FiniteRangeExclusion.Growth.Analytic.Statement
public import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# The exponential of an operator on `ℓ²`, value by value

Let `R` be a linear map on all real functions on a set of states.  Its semigroup can be defined as a
power series, value by value: `∑ t ^ n / n! * (R ^ n) g x`.  If a bounded operator `Q` on `ℓ²` acts
as `R` on the real functions in `ℓ²`, then `exp (t Q)` is given by this series there
(`hasSum_exp_apply`, `exp_apply_eq_tsum`).
-/

@[expose] public section

set_option autoImplicit false

open scoped Nat

namespace FiniteRangeExclusion.Growth.Analytic

variable {Ω : Type*}

/-- The value at a state, as a continuous linear functional. -/
noncomputable def coord (x : Ω) : lp (fun _ : Ω ↦ ℂ) 2 →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun G ↦ G x
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl } 1 fun G ↦ by
    rw [one_mul]
    exact lp.norm_apply_le_norm (by norm_num) G x

/-- The exponential of `t Q` applied to a real function is the power series of `R`, as a convergent
sum of complex numbers. -/
theorem hasSum_exp_apply {R : Module.End ℝ (Ω → ℝ)}
    {Q : lp (fun _ : Ω ↦ ℂ) 2 →L[ℂ] lp (fun _ : Ω ↦ ℂ) 2}
    (hQ : ∀ (G : lp (fun _ : Ω ↦ ℂ) 2) (g : Ω → ℝ), (∀ x, G x = (g x : ℂ)) →
      ∀ x, Q G x = (R g x : ℂ)) (t : ℝ)
    {G : lp (fun _ : Ω ↦ ℂ) 2} {g : Ω → ℝ} (hg : ∀ x, G x = (g x : ℂ)) (x : Ω) :
    HasSum (fun n : ℕ ↦ ((t ^ n / (n ! : ℝ) * (R ^ n) g x : ℝ) : ℂ))
      (NormedSpace.exp ((t : ℂ) • Q) G x) := by
  have hpow : ∀ (n : ℕ) (y : Ω), (Q ^ n) G y = (((R ^ n) g y : ℝ) : ℂ) := by
    intro n
    induction n with
    | zero =>
      intro y
      rw [pow_zero, pow_zero]
      exact hg y
    | succ n ih =>
      intro y
      rw [pow_succ', pow_succ']
      change Q ((Q ^ n) G) y = ((R ((R ^ n) g) y : ℝ) : ℂ)
      exact hQ ((Q ^ n) G) ((R ^ n) g) ih y
  have h1 := (coord x).hasSum ((ContinuousLinearMap.apply ℂ (lp (fun _ : Ω ↦ ℂ) 2) G).hasSum
    (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) ((t : ℂ) • Q)))
  have e : (fun n : ℕ ↦ ((t ^ n / (n ! : ℝ) * (R ^ n) g x : ℝ) : ℂ)) = fun n : ℕ ↦
      coord x (ContinuousLinearMap.apply ℂ (lp (fun _ : Ω ↦ ℂ) 2) G
        (((n ! : ℂ)⁻¹) • ((t : ℂ) • Q) ^ n)) := by
    funext n
    rw [smul_pow]
    change _ = (n ! : ℂ)⁻¹ * ((t : ℂ) ^ n * (Q ^ n) G x)
    rw [hpow, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_natCast]
    ring
  rw [e]
  exact h1

/-- **The exponential on `ℓ²` is the power series, value by value.** -/
theorem exp_apply_eq_tsum {R : Module.End ℝ (Ω → ℝ)}
    {Q : lp (fun _ : Ω ↦ ℂ) 2 →L[ℂ] lp (fun _ : Ω ↦ ℂ) 2}
    (hQ : ∀ (G : lp (fun _ : Ω ↦ ℂ) 2) (g : Ω → ℝ), (∀ x, G x = (g x : ℂ)) →
      ∀ x, Q G x = (R g x : ℂ)) (t : ℝ)
    {G : lp (fun _ : Ω ↦ ℂ) 2} {g : Ω → ℝ} (hg : ∀ x, G x = (g x : ℂ)) (x : Ω) :
    NormedSpace.exp ((t : ℂ) • Q) G x = ((∑' n : ℕ, t ^ n / (n ! : ℝ) * (R ^ n) g x : ℝ) : ℂ) :=
  (hasSum_exp_apply hQ t hg x).tsum_eq.symm.trans (Complex.ofReal_tsum _).symm

end FiniteRangeExclusion.Growth.Analytic
