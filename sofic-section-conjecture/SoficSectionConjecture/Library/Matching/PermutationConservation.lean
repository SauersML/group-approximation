/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

/-!
# Permutation conservation
-/

@[expose] public section

namespace GroupApproximation

open scoped BigOperators

theorem sum_comp_equiv {Y : Type*} [Fintype Y] (π : Y ≃ Y) (f : Y → ℝ) :
    ∑ y, f (π y) = ∑ y, f y := by
  exact Equiv.sum_comp π f

end GroupApproximation
