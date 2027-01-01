/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FiniteRangeExclusion.Growth.Exact.ValleyStatement
public import FiniteRangeExclusion.Growth.Rings.Moves

/-!
# The moves of a front are those of the exclusion process on the integers
-/

@[expose] public section

set_option autoImplicit false

open Function

namespace FiniteRangeExclusion.Growth.Exact

theorem lift_front (h : Front) (y : ℤ) : lift y h.1 = (h.up y).1 := by
  funext s
  have h1 := h.step y
  have h2 := h.step_left y
  rw [Front.up_apply]
  unfold lift
  by_cases e : h (y - 1) = h (y + 1)
  · rw [if_pos e, update_apply]
    have e' : s = y → h s = h y := fun i ↦ by rw [i]
    unfold Front.Valley
    split_ifs <;> omega
  · rw [if_neg e, if_neg (by rintro ⟨⟨i, j⟩, -⟩; exact e (j.trans i.symm))]

theorem drop_front (h : Front) (y : ℤ) : drop y h.1 = (h.down y).1 := by
  funext s
  have h1 := h.step y
  have h2 := h.step_left y
  rw [Front.down_apply]
  unfold drop
  by_cases e : h (y - 1) = h (y + 1)
  · rw [if_pos e, update_apply]
    have e' : s = y → h s = h y := fun i ↦ by rw [i]
    unfold Front.Peak
    split_ifs <;> omega
  · rw [if_neg e, if_neg (by rintro ⟨⟨i, j⟩, -⟩; exact e (j.trans i.symm))]

end FiniteRangeExclusion.Growth.Exact
