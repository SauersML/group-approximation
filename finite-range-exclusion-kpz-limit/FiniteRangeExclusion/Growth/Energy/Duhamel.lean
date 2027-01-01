/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

/-!
# The square of a function along a semigroup of operators

`E` is a commutative Banach algebra, `A` a bounded operator on it, and `g s = exp (s * A) G`.  Then
`g T - g T ^ 2` is `exp (T * A) (G - G ^ 2)` plus the integral over `0 ≤ s ≤ T` of
`exp ((T - s) * A) (carre A (g s))`, where `carre A g = A (g ^ 2) - 2 * g * A g` (`duhamel`; it is
stated for the values of a bounded linear functional).  `hasSum_expo` is the exponential series.
-/

@[expose] public section

set_option autoImplicit false

open Finset MeasureTheory
open scoped Nat

namespace FiniteRangeExclusion.Growth.Energy

/-- The bounded operators on `E`. -/
abbrev Op (E : Type*) [NormedCommRing E] [NormedAlgebra ℝ E] :=
  E →L[ℝ] E

/-- The bounded linear functionals on `E`. -/
abbrev Functional (E : Type*) [NormedCommRing E] [NormedAlgebra ℝ E] :=
  E →L[ℝ] ℝ

variable {E : Type*} [NormedCommRing E] [NormedAlgebra ℝ E]

/-- The value of a functional after an operator has been applied to `f`, as a function of the
operator. -/
noncomputable def probe (ℓ : Functional E) (f : E) : Op E →L[ℝ] ℝ :=
  ℓ.comp (ContinuousLinearMap.apply ℝ E f)

theorem probe_apply (ℓ : Functional E) (f : E) (A : Op E) : probe ℓ f A = ℓ (A f) :=
  rfl

theorem probe_sum {κ : Type*} (ℓ : Functional E) (f : E) (s : Finset κ) (A : κ → Op E) :
    ℓ ((∑ i ∈ s, A i) f) = ∑ i ∈ s, ℓ (A i f) :=
  map_sum (probe ℓ f) A s

/-- By how much `g ^ 2` grows more than the square of `g` under `exp (t * A)`, for small `t`. -/
noncomputable def carre (A : Op E) (g : E) : E :=
  A (g * g) - (g * A g + g * A g)

theorem continuous_carre (A : Op E) : Continuous (carre A) := by
  have h1 : Continuous fun g : E ↦ A (g * g) := A.continuous.comp (continuous_id.mul continuous_id)
  have h2 : Continuous fun g : E ↦ g * A g := continuous_id.mul A.continuous
  exact h1.sub (h2.add h2)

/-- The operator `exp (t * A)`. -/
noncomputable def expo (A : Op E) (t : ℝ) : Op E :=
  NormedSpace.exp (t • A)

theorem expo_zero (A : Op E) : expo A 0 = 1 := by
  have e : (0 : ℝ) • A = 0 := ContinuousLinearMap.ext fun f ↦ zero_smul ℝ (A f)
  rw [expo, e]
  exact NormedSpace.exp_zero

theorem smul_pow_apply (A : Op E) (t : ℝ) (n : ℕ) (f : E) :
    ((t • A) ^ n) f = t ^ n • (A ^ n) f := by
  induction n with
  | zero =>
    have e1 : ((t • A) ^ 0) f = f := congrArg (fun B : Op E ↦ B f) (pow_zero (t • A))
    have e2 : (A ^ 0) f = f := congrArg (fun B : Op E ↦ B f) (pow_zero A)
    rw [e1, e2, pow_zero, one_smul]
  | succ n ih =>
    have e1 : ((t • A) ^ (n + 1)) f = t • A (((t • A) ^ n) f) :=
      congrArg (fun B : Op E ↦ B f) (pow_succ' (t • A) n)
    have e2 : (A ^ (n + 1)) f = A ((A ^ n) f) := congrArg (fun B : Op E ↦ B f) (pow_succ' A n)
    rw [e1, e2, ih, map_smul, smul_smul, ← pow_succ']

variable [CompleteSpace E]

/-- The exponential series. -/
theorem hasSum_expo (A : Op E) (t : ℝ) (f : E) (ℓ : Functional E) :
    HasSum (fun n : ℕ ↦ t ^ n / (n ! : ℝ) * ℓ ((A ^ n) f)) (ℓ (expo A t f)) := by
  have h : HasSum (fun n : ℕ ↦ probe ℓ f ((n ! : ℝ)⁻¹ • (t • A) ^ n)) (probe ℓ f (expo A t)) :=
    (probe ℓ f).hasSum (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (t • A))
  have e : (fun n : ℕ ↦ t ^ n / (n ! : ℝ) * ℓ ((A ^ n) f)) =
      fun n : ℕ ↦ probe ℓ f ((n ! : ℝ)⁻¹ • (t • A) ^ n) := by
    funext n
    have e1 : probe ℓ f ((n ! : ℝ)⁻¹ • (t • A) ^ n) = ℓ ((n ! : ℝ)⁻¹ • ((t • A) ^ n) f) := rfl
    rw [e1, smul_pow_apply, smul_smul, map_smul, smul_eq_mul, div_eq_inv_mul]
  rw [e]
  exact h

theorem continuous_expo (A : Op E) : Continuous (expo A) :=
  continuous_iff_continuousAt.2 fun t ↦
    (hasDerivAt_exp_smul_const (𝕂 := ℝ) A t).continuousAt

theorem hasDerivAt_expo_apply (A : Op E) (f : E) (t : ℝ) :
    HasDerivAt (fun s ↦ expo A s f) (A (expo A t f)) t := by
  have h : HasDerivAt (fun s ↦ expo A s f) ((A * expo A t) f + expo A t 0) t :=
    (hasDerivAt_exp_smul_const' (𝕂 := ℝ) A t).clm_apply (hasDerivAt_const t f)
  have e : (A * expo A t) f + expo A t 0 = A (expo A t f) := by
    rw [map_zero, add_zero]
    rfl
  rw [e] at h
  exact h

/-- The derivative in `s` of a curve `u` after the further time `T - s`. -/
theorem hasDerivAt_expo_sub (A : Op E) (T : ℝ) {u : ℝ → E} {u' : E} {s : ℝ}
    (hu : HasDerivAt u u' s) :
    HasDerivAt (fun s ↦ expo A (T - s) (u s)) (expo A (T - s) (u' - A (u s))) s := by
  have h0 : HasDerivAt (expo A) (expo A (T - s) * A) (T - s) :=
    hasDerivAt_exp_smul_const (𝕂 := ℝ) A (T - s)
  have h1 : HasDerivAt (fun s ↦ expo A (T - s)) (-(expo A (T - s) * A)) s :=
    h0.comp_const_sub T s
  have h2 : HasDerivAt (fun s ↦ expo A (T - s) (u s))
      ((-(expo A (T - s) * A)) (u s) + expo A (T - s) u') s := h1.clm_apply hu
  have e : (-(expo A (T - s) * A)) (u s) + expo A (T - s) u' =
      expo A (T - s) (u' - A (u s)) := by
    have e1 : (-(expo A (T - s) * A)) (u s) = -(expo A (T - s) (A (u s))) := rfl
    rw [e1, map_sub]
    abel
  rw [e] at h2
  exact h2

/-- The derivative in `s` of `g s - g s ^ 2` after the further time `T - s`. -/
theorem hasDerivAt_square (A : Op E) (T : ℝ) (G : E) (s : ℝ) :
    HasDerivAt (fun s ↦ expo A (T - s) (expo A s G - expo A s G * expo A s G))
      (expo A (T - s) (carre A (expo A s G))) s := by
  have h1 := hasDerivAt_expo_apply A G s
  have h2 : HasDerivAt (fun s ↦ expo A s G - expo A s G * expo A s G)
      (A (expo A s G) - (A (expo A s G) * expo A s G + expo A s G * A (expo A s G))) s :=
    h1.sub (h1.mul h1)
  have h3 := hasDerivAt_expo_sub A T h2
  have e : A (expo A s G) - (A (expo A s G) * expo A s G + expo A s G * A (expo A s G)) -
      A (expo A s G - expo A s G * expo A s G) = carre A (expo A s G) := by
    rw [map_sub, carre, mul_comm (A (expo A s G))]
    abel
  rw [e] at h3
  exact h3

theorem continuous_integrand (A : Op E) (T : ℝ) (G : E) (ℓ : Functional E) :
    Continuous fun s ↦ ℓ (expo A (T - s) (carre A (expo A s G))) := by
  have h1 : Continuous fun s ↦ expo A s G := (continuous_expo A).clm_apply continuous_const
  have h2 : Continuous fun s ↦ expo A (T - s) :=
    (continuous_expo A).comp (continuous_const.sub continuous_id)
  exact ℓ.continuous.comp (h2.clm_apply ((continuous_carre A).comp h1))

/-- **The defect at the end is the defect at the beginning plus the integral of `carre`.** -/
theorem duhamel (A : Op E) (T : ℝ) (G : E) (ℓ : Functional E) :
    ∫ s in (0 : ℝ)..T, ℓ (expo A (T - s) (carre A (expo A s G))) =
      ℓ (expo A T G - expo A T G * expo A T G) - ℓ (expo A T (G - G * G)) := by
  have h1 : ∀ s, HasDerivAt
      (fun s ↦ ℓ (expo A (T - s) (expo A s G - expo A s G * expo A s G)))
      (ℓ (expo A (T - s) (carre A (expo A s G)))) s := fun s ↦
    ℓ.hasFDerivAt.comp_hasDerivAt s (hasDerivAt_square A T G s)
  have h2 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := T)
    (fun s _ ↦ h1 s) ((continuous_integrand A T G ℓ).intervalIntegrable 0 T)
  have h3 : ∀ u : E, (1 : Op E) u = u := fun _ ↦ rfl
  rw [sub_self, sub_zero, expo_zero, h3, h3] at h2
  exact h2

end FiniteRangeExclusion.Growth.Energy
