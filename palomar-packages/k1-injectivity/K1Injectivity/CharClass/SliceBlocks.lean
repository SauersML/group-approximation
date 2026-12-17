/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import K1Injectivity.CharClass.SliceEsymm

/-! # Constant blocks of a product of linear factors -/

@[expose] public section

-- Several terms are compared after unfolding the complexes of chains.
set_option backward.isDefEq.respectTransparency.types false

set_option autoImplicit false

namespace K1Injectivity.CharClass

open Polynomial

noncomputable section

variable {A σ : Type*} [CommRing A]

/-- **A constant block is a power.** -/
theorem prod_one_add_C_mul_X_const (s : Finset σ) (y : σ → A) (c : A) (n : ℕ)
    (hy : ∀ l ∈ s, y l = c) (hcard : s.card = n) :
    (∏ l ∈ s, (1 + Polynomial.C (y l) * Polynomial.X))
      = (1 + Polynomial.C c * Polynomial.X) ^ n := by
  rw [Finset.prod_congr rfl (fun l hl => by rw [hy l hl]), Finset.prod_const, hcard]

/-- **A zero block contributes nothing.** -/
theorem prod_one_add_C_mul_X_zero (s : Finset σ) (y : σ → A)
    (hy : ∀ l ∈ s, y l = 0) :
    (∏ l ∈ s, (1 + Polynomial.C (y l) * Polynomial.X)) = 1 := by
  refine Finset.prod_eq_one fun l hl => ?_
  rw [hy l hl, map_zero, zero_mul, add_zero]

end

end K1Injectivity.CharClass
