/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Data.Finsupp.Basic

/-!
# Two lemmas on finitely supported functions
-/

@[expose] public section

set_option autoImplicit false

namespace BieriCentre

/-- The coefficients of a function with at most one coefficient. -/
theorem single_apply_ite {α M : Type*} [Zero M] {a a' : α} {b : M} [Decidable (a = a')] :
    Finsupp.single a b a' = if a = a' then b else 0 := by
  classical
  by_cases h : a = a'
  · subst h
    simp
  · have h' : ¬ a' = a := fun e => h e.symm
    simp [Finsupp.single_apply, h, h']

/-- An injective map moves coefficients without adding any. -/
theorem mapDomain_apply_of_injective {α β : Type} {f : α → β} (hf : Function.Injective f)
    (x : α →₀ ℤ) (a : α) : x.mapDomain f (f a) = x a := by
  classical
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [Finsupp.mapDomain_add, hx, hy]
  | single b m => simp [Finsupp.mapDomain_single, Finsupp.single_apply, hf.eq_iff]

end BieriCentre
