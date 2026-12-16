/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import KitTest.Solution
import Mathlib.Algebra.Group.End
import Mathlib.Algebra.Group.Int.TypeTags
import Mathlib.Data.Int.Order.Units

/-!
# Tests of the definitions

Each definition of the shared block is tried on objects where the answer is
known, one where it holds and one where it fails. Nothing here is part of the
compared statement.
-/

set_option autoImplicit false

namespace KitTest

/-- The two units of the integers are their own inverses. -/
example : SquaresTrivial ℤˣ :=
  Int.units_mul_self

/-- In the infinite cyclic group a generator is not its own inverse. -/
example : ¬ SquaresTrivial (Multiplicative ℤ) := by
  intro h
  have h2 := congrArg Multiplicative.toAdd (h (Multiplicative.ofAdd 1))
  rw [toAdd_mul, toAdd_ofAdd, toAdd_one] at h2
  omega

/-- An element commutes with itself. -/
example {G : Type*} [Group G] (a : G) : a ∈ commutant a :=
  mem_commutant.mpr rfl

/-- The transpositions `(0 1)` and `(1 2)` do not commute. -/
example : Equiv.swap (0 : Fin 3) 1 ∉ commutant (Equiv.swap (1 : Fin 3) 2) := by
  intro h
  have h0 := congrArg (fun e : Equiv.Perm (Fin 3) => e 0) (mem_commutant.mp h)
  simp [Equiv.Perm.mul_apply, Equiv.swap_apply_def] at h0

end KitTest
