/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import K1Injectivity.CharClass.LerayHirschFreeTupleExists

/-! # Reading the tower's coefficients at the reflected index -/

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

/-- Transporting a tower coefficient along an equality of its index.  Both sides
land in the same degree, so `subst` and proof irrelevance close it; this is the step
that cannot be done by `rw`, because the coefficient's type moves with the index. -/
theorem tower_index_congr (m : ℕ) (t : (j : ℕ) → Hmod2 (TopCat.of U) (m + 2 * j))
    {i j D : ℕ} (h : i = j) (hD₁ : m + 2 * i = D) (hD₂ : m + 2 * j = D) :
    cohCast hD₁ (t i) = cohCast hD₂ (t j) := by
  subst h
  rfl

/-- **The reflected reading.**  At column index `k - i` sits the tower's `i`-th
coefficient. -/
theorem towerCoeff_rev (m k : ℕ) (t : (j : ℕ) → Hmod2 (TopCat.of U) (m + 2 * j))
    {i : ℕ} (hi : i ≤ k) :
    towerCoeff U m k t (k - i)
      = cohCast (by omega : m + 2 * i = m + 2 * k - 2 * (k - i)) (t i) := by
  rw [towerCoeff_of_le U m k t (show k - i ≤ k by omega)]
  exact tower_index_congr U m t (by omega : k - (k - i) = i) _ _

end

end LH
end CharClass
end K1Injectivity
