/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import K1Injectivity.CharClass.LerayHirschFreeExists

/-! # A column, read as a tower -/

@[expose] public section

-- Several terms are compared after unfolding the complexes of chains.
set_option backward.isDefEq.respectTransparency.types false

set_option autoImplicit false

namespace K1Injectivity
namespace CharClass
namespace LH

open CategoryTheory

noncomputable section

variable (U : Type) [TopologicalSpace U] (d : ℕ)

/-- **A column, read as a tower.**  The tower's `j`-th coefficient is the column's
at index `k - j`, when there is one. -/
def colTower (m k : ℕ) (a : (i : Fin (d + 2)) → Hmod2 (TopCat.of U) (m + 2 * k - 2 * (i : ℕ))) :
    (j : ℕ) → Hmod2 (TopCat.of U) (m + 2 * j) :=
  fun j => if h : j ≤ k ∧ k - j < d + 2 then
      cohCast (show m + 2 * k - 2 * ((⟨k - j, h.2⟩ : Fin (d + 2)) : ℕ) = m + 2 * j by
        have := h.1
        show m + 2 * k - 2 * (k - j) = m + 2 * j
        omega) (a ⟨k - j, h.2⟩)
    else 0

theorem colTower_of (m k : ℕ)
    (a : (i : Fin (d + 2)) → Hmod2 (TopCat.of U) (m + 2 * k - 2 * (i : ℕ)))
    {j : ℕ} (h : j ≤ k ∧ k - j < d + 2) :
    colTower U d m k a j
      = cohCast (show m + 2 * k - 2 * ((⟨k - j, h.2⟩ : Fin (d + 2)) : ℕ) = m + 2 * j by
          have := h.1
          show m + 2 * k - 2 * (k - j) = m + 2 * j
          omega) (a ⟨k - j, h.2⟩) := dite_eq_left h

end

end LH
end CharClass
end K1Injectivity
