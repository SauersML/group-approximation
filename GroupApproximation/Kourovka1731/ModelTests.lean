/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import GroupApproximation.Kourovka1731.Solution
import Mathlib.Algebra.Ring.Int.Units

/-!
# Tests of the definition

`RightOrderable` is the only definition of the shared block. It is tried on the integers, where it
holds, on groups with an element of order two, where it fails, and on trivial groups, where it holds
although the quotient by the derived subgroup is finite. The last case shows that the hypothesis
`Nontrivial G` of the theorem cannot be left out. Nothing here is part of the compared statement.
-/

set_option autoImplicit false

namespace Kourovka1731

/-- The infinite cyclic group is right-orderable, by the usual order of the integers. -/
example : RightOrderable (Multiplicative ℤ) := by
  refine ⟨fun a b => Multiplicative.toAdd a < Multiplicative.toAdd b, ?_, ?_, ?_, ?_⟩
  · exact fun _ => lt_irrefl _
  · exact fun _ _ _ h1 h2 => lt_trans h1 h2
  · exact fun _ _ h => lt_or_gt_of_ne (fun e => h (Multiplicative.toAdd.injective e))
  · intro a b c h
    change Multiplicative.toAdd a + Multiplicative.toAdd c <
      Multiplicative.toAdd b + Multiplicative.toAdd c
    have h1 : Multiplicative.toAdd a < Multiplicative.toAdd b := h
    omega

/-- A group with an element of order two is not right-orderable. -/
theorem not_rightOrderable_of_mul_self {G : Type*} [Group G] {x : G} (hx : x ≠ 1)
    (h : x * x = 1) : ¬ RightOrderable G := by
  rintro ⟨lt, irrefl, htrans, htotal, hmul⟩
  rcases htotal x 1 hx with h1 | h1
  · have h2 := hmul _ _ x h1
    rw [h, one_mul] at h2
    exact irrefl _ (htrans _ _ _ h1 h2)
  · have h2 := hmul _ _ x h1
    rw [h, one_mul] at h2
    exact irrefl _ (htrans _ _ _ h1 h2)

/-- The group with two elements is not right-orderable. -/
example : ¬ RightOrderable ℤˣ :=
  not_rightOrderable_of_mul_self (x := -1)
    (fun h => absurd (congrArg Units.val h) (by rw [Units.val_neg, Units.val_one]; decide))
    (by rw [neg_mul_neg, one_mul])

/-- A trivial group is right-orderable. -/
example {G : Type*} [Group G] [Subsingleton G] : RightOrderable G :=
  ⟨fun _ _ => False, fun _ h => h, fun _ _ _ h _ => h,
    fun a b h => (h (Subsingleton.elim a b)).elim, fun _ _ _ h => h⟩

/-- The quotient of a trivial group by its derived subgroup is finite. -/
example {G : Type*} [Group G] [Subsingleton G] : ¬ Infinite (G ⧸ commutator G) :=
  not_infinite_iff_finite.2
    (Finite.of_surjective _ (QuotientGroup.mk_surjective (s := commutator G)))

end Kourovka1731
