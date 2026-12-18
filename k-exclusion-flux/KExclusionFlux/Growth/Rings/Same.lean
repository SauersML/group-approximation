/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import KExclusionFlux.Growth.Rings.Semigroup

/-!
# The generator determines the means

Two rules may have different clocks and even different sets of states.  Suppose that a map `σ` of
the states carries the generator of the one to the generator of the other.  Then it carries the
means as well (`semi_of_gen`), because the mean is the series `∑ t ^ n / n ! * gen ^ n`.  This is
for functions `f` that are tame for the one rule and for which `f ∘ σ` is tame for the other.

With the identity as `σ` this says that clocks whose rings have no effect may be left out.  With a
symmetry of the states it says that the means have this symmetry.
-/

@[expose] public section

set_option autoImplicit false

namespace KExclusionFlux.Growth.Rings

variable {Ω Ω' I I' : Type*} [Fintype I] [Fintype I'] {R : Rings Ω I} {R' : Rings Ω' I'}
  {σ : Ω → Ω'}

theorem gen_pow_of_gen
    (h : ∀ (f : Ω' → ℝ) (x : Ω), R'.gen f (σ x) = R.gen (fun y ↦ f (σ y)) x) (n : ℕ) :
    ∀ (f : Ω' → ℝ) (x : Ω), (R'.gen ^ n) f (σ x) = (R.gen ^ n) (fun y ↦ f (σ y)) x := by
  induction n with
  | zero =>
    intro f x
    simp only [pow_zero, Module.End.one_apply]
  | succ n ih =>
    intro f x
    have h1 : (R'.gen ^ (n + 1)) f = (R'.gen ^ n) (R'.gen f) :=
      LinearMap.congr_fun (pow_succ R'.gen n) f
    have h2 : (R.gen ^ (n + 1)) (fun y ↦ f (σ y)) = (R.gen ^ n) (R.gen fun y ↦ f (σ y)) :=
      LinearMap.congr_fun (pow_succ R.gen n) _
    rw [h1, h2, ih]
    exact congrArg (fun g ↦ (R.gen ^ n) g x) (funext fun y ↦ h f y)

/-- **What the generators have in common, the means have in common.**  Two things are assumed of the
function: `f` is tame for the rule `R'`, and `f ∘ σ` is tame for the rule `R`. -/
theorem semi_of_gen
    (h : ∀ (f : Ω' → ℝ) (x : Ω), R'.gen f (σ x) = R.gen (fun y ↦ f (σ y)) x) {f : Ω' → ℝ}
    (hf' : R'.Tame f) (hf : R.Tame fun y ↦ f (σ y)) (t : ℝ) (x : Ω) :
    R'.semi t f (σ x) = R.semi t (fun y ↦ f (σ y)) x := by
  have h1 := hasSum_semi hf' t (σ x)
  simp only [gen_pow_of_gen h] at h1
  exact h1.unique (hasSum_semi hf t x)

end KExclusionFlux.Growth.Rings
