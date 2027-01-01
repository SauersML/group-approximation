/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import FiniteRangeExclusion.Growth.Rings.Order
public import FiniteRangeExclusion.Growth.Energy.Duhamel

/-!
# The mean over the clocks as the exponential of a bounded operator

For bounded functions `f` the mean `R.semi t f` over the rings of finitely many Poisson clocks is
`exp (t * genOp R) f`, where `genOp R f x = ∑ i, rate i * (f (move i x) - f x)` is a bounded operator
on the bounded functions (`semi_eq_flow`).  So `Duhamel.lean` applies to it, and `carre_apply` says
what `carre` is: `∑ i, rate i * (f (move i x) - f x) ^ 2`.

The states carry the discrete topology, so that every function on them is continuous.
-/

@[expose] public section

set_option autoImplicit false

open Finset
open scoped Nat BoundedContinuousFunction

namespace FiniteRangeExclusion.Growth.Energy

variable {Ω I : Type*} [TopologicalSpace Ω]

/-- The value at `x`. -/
noncomputable def evalAt (x : Ω) : Functional (Ω →ᵇ ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ f x
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl } 1 fun f ↦ by
    rw [one_mul]
    exact f.norm_coe_le_norm x

theorem evalAt_apply (x : Ω) (f : Ω →ᵇ ℝ) : evalAt x f = f x :=
  rfl

variable [DiscreteTopology Ω]

/-- A bounded function on the states. -/
noncomputable def toBdd (G : Ω → ℝ) (C : ℝ) (h : ∀ x, |G x| ≤ C) : Ω →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup G continuous_of_discreteTopology C h

/-- Composition with a map of the states. -/
noncomputable def pull (m : Ω → Ω) : Op (Ω →ᵇ ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ f.compContinuous ⟨m, continuous_of_discreteTopology⟩
      map_add' := fun _ _ ↦ by ext; rfl
      map_smul' := fun _ _ ↦ by ext; rfl } 1 fun f ↦ by
    rw [one_mul]
    exact (BoundedContinuousFunction.norm_le (norm_nonneg f)).2 fun x ↦ f.norm_coe_le_norm (m x)

variable [Fintype I] (R : Rings Ω I)

/-- The generator. -/
noncomputable def genOp : Op (Ω →ᵇ ℝ) :=
  ∑ i, R.rate i • (pull (R.move i) - 1)

theorem genOp_apply (f : Ω →ᵇ ℝ) (x : Ω) :
    genOp R f x = ∑ i, R.rate i * (f (R.move i x) - f x) := by
  have h : evalAt x (genOp R f) = ∑ i, evalAt x ((R.rate i • (pull (R.move i) - 1)) f) :=
    probe_sum (evalAt x) f univ fun i ↦ R.rate i • (pull (R.move i) - 1)
  exact h.trans (sum_congr rfl fun i _ ↦ rfl)

theorem carre_apply (g : Ω →ᵇ ℝ) (x : Ω) :
    carre (genOp R) g x = ∑ i, R.rate i * (g (R.move i x) - g x) ^ 2 := by
  have h : carre (genOp R) g x =
      genOp R (g * g) x - (g x * genOp R g x + g x * genOp R g x) := rfl
  rw [h, genOp_apply, genOp_apply, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  have h1 : ∀ y, (g * g) y = g y * g y := fun _ ↦ rfl
  rw [h1, h1]
  ring

/-- The semigroup `exp (t * genOp R)`. -/
noncomputable def flow (t : ℝ) : Op (Ω →ᵇ ℝ) :=
  expo (genOp R) t

theorem genOp_pow_apply (n : ℕ) (f : Ω →ᵇ ℝ) (x : Ω) :
    (genOp R ^ n) f x = (R.gen ^ n) f x := by
  induction n generalizing x with
  | zero =>
    rw [pow_zero, pow_zero]
    rfl
  | succ n ih =>
    have e1 : (genOp R ^ (n + 1)) f = genOp R ((genOp R ^ n) f) := by
      rw [pow_succ']
      rfl
    have e2 : (R.gen ^ (n + 1)) (f : Ω → ℝ) = R.gen ((R.gen ^ n) (f : Ω → ℝ)) := by
      rw [pow_succ']
      rfl
    rw [e1, e2, genOp_apply, R.gen_apply]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [ih, ih]

/-- **The mean over the clocks is the exponential of the generator.** -/
theorem semi_eq_flow (t : ℝ) (f : Ω →ᵇ ℝ) : R.semi t f = flow R t f := by
  funext x
  have hf : R.Tame f := Rings.tame_of_bounded fun x ↦ f.norm_coe_le_norm x
  have h1 := Rings.hasSum_semi hf t x
  have h2 := hasSum_expo (genOp R) t f (evalAt x)
  have e : (fun n : ℕ ↦ t ^ n / (n ! : ℝ) * (R.gen ^ n) f x) =
      fun n : ℕ ↦ t ^ n / (n ! : ℝ) * evalAt x ((genOp R ^ n) f) := by
    funext n
    rw [evalAt_apply, genOp_pow_apply]
  rw [e] at h1
  exact h1.unique h2

variable {R}

theorem flow_nonneg (hR : R.Nonneg) {t : ℝ} (ht : 0 ≤ t) {f : Ω →ᵇ ℝ} (hf : ∀ x, 0 ≤ f x)
    (x : Ω) : 0 ≤ flow R t f x := by
  rw [← semi_eq_flow]
  exact tsum_nonneg fun l ↦ mul_nonneg (Rings.weight_nonneg hR ht l) (hf _)

end FiniteRangeExclusion.Growth.Energy
