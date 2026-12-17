/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import K1Injectivity.CharClass.LerayHirschColTower

/-! # Reading a column back out of its tower -/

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

/-- Transporting a column coefficient along an equality of its index. -/
theorem col_index_congr (m k : ℕ)
    (a : (i : Fin (d + 2)) → Hmod2 (TopCat.of U) (m + 2 * k - 2 * (i : ℕ)))
    {i j : Fin (d + 2)} (h : i = j) {D : ℕ}
    (hD₁ : m + 2 * k - 2 * (i : ℕ) = D) (hD₂ : m + 2 * k - 2 * (j : ℕ) = D) :
    cohCast hD₁ (a i) = cohCast hD₂ (a j) := by
  subst h
  rfl

/-- **Reading the tower back gives the column.** -/
theorem towerCoeff_colTower (m k : ℕ)
    (a : (i : Fin (d + 2)) → Hmod2 (TopCat.of U) (m + 2 * k - 2 * (i : ℕ)))
    {i : ℕ} (hik : i ≤ k) (hid : i < d + 2) :
    towerCoeff U m k (colTower U d m k a) i = a ⟨i, hid⟩ := by
  have hj : k - i ≤ k := by omega
  have hjd : k - (k - i) < d + 2 := by omega
  rw [towerCoeff_of_le U m k _ hik, colTower_of U d m k a ⟨hj, hjd⟩]
  have hfin : (⟨k - (k - i), hjd⟩ : Fin (d + 2)) = ⟨i, hid⟩ := by
    apply Fin.ext
    show k - (k - i) = i
    omega
  rw [cohCast_cohCast]
  exact (col_index_congr U d m k a hfin _ rfl).trans (cohCast_rfl _)

end

end LH
end CharClass
end K1Injectivity
