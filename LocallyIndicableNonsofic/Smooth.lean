/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import LocallyIndicableNonsofic.Cube

/-!
# A common bound

`exists_unif`: finitely many constants have a common bound.
-/

@[expose] public section

namespace LocallyIndicableNonsofic

set_option linter.unusedSectionVars false

noncomputable section

/-- Finitely many constants have a common bound. -/
theorem exists_unif {κ : Type*} [Finite κ] {P : κ → ℝ → Prop} (hP : ∀ k C C', C ≤ C' → P k C → P k C')
    (h : ∀ k, ∃ C, 0 ≤ C ∧ P k C) : ∃ C, 0 ≤ C ∧ ∀ k, P k C := by
  cases nonempty_fintype κ
  choose C hC h using h
  exact ⟨∑ k, C k, Finset.sum_nonneg fun k _ => hC k,
    fun k => hP k _ _ (Finset.single_le_sum (fun k _ => hC k) (Finset.mem_univ k)) (h k)⟩

end

end LocallyIndicableNonsofic
