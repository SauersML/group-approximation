/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import K1Injectivity.CharClass.CohomologyChartFreeness
public import K1Injectivity.CharClass.LerayHirschColumnPack
public import K1Injectivity.CharClass.LerayHirschRankVanish

/-! # From the tower to the column, in both directions -/

@[expose] public section

-- Several terms are compared after unfolding the complexes of chains.
set_option backward.isDefEq.respectTransparency.types false

set_option autoImplicit false

namespace K1Injectivity
namespace CharClass
namespace LH

open CategoryTheory
open K1Injectivity.STW59

noncomputable section

section Range

variable {X P : TopCat.{0}}

/-- Extending a range of column terms over indices where they vanish. -/
theorem sum_lhTerm_range_le (π : P ⟶ X) (ξ : Hmod2 P 2) (n : ℕ)
    (A : (i : ℕ) → Hmod2 X (n - 2 * i)) (N M : ℕ) (hNM : N ≤ M)
    (hvan : ∀ i, N ≤ i → i < M → lhTerm π ξ n i (A i) = 0) :
    ∑ i ∈ Finset.range N, lhTerm π ξ n i (A i)
      = ∑ i ∈ Finset.range M, lhTerm π ξ n i (A i) :=
  by
  refine Finset.sum_subset
    (fun i hi => Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hi) hNM)) ?_
  intro i hi hni
  simp only [Finset.mem_range, Nat.not_lt] at hni
  exact hvan i hni (Finset.mem_range.mp hi)

end Range

variable (U : Type) [TopologicalSpace U] (d : ℕ)

/-- The tower's coefficients, read at the column's index: the coefficient of the
`i`-th power is the tower's `(k - i)`-th, and there is none once `i` passes `k`. -/
def towerCoeff (m k : ℕ) (t : (j : ℕ) → Hmod2 (TopCat.of U) (m + 2 * j)) :
    (i : ℕ) → Hmod2 (TopCat.of U) (m + 2 * k - 2 * i) :=
  fun i => if h : i ≤ k then cohCast (by omega) (t (k - i)) else 0

theorem towerCoeff_of_le (m k : ℕ) (t : (j : ℕ) → Hmod2 (TopCat.of U) (m + 2 * j))
    {i : ℕ} (h : i ≤ k) :
    towerCoeff U m k t i = cohCast (by omega : m + 2 * (k - i) = m + 2 * k - 2 * i)
      (t (k - i)) := dite_eq_left h

theorem towerCoeff_of_gt (m k : ℕ) (t : (j : ℕ) → Hmod2 (TopCat.of U) (m + 2 * j))
    {i : ℕ} (h : ¬ i ≤ k) : towerCoeff U m k t i = 0 := dite_eq_right h

end

end LH
end CharClass
end K1Injectivity
