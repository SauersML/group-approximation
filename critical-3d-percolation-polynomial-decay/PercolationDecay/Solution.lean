/-
Copyright (c) 2027 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PercolationDecay.Z3.Basic
import PercolationDecay.Scale.Build

/-!
# Proof of the compared theorem
-/

@[expose] public section

namespace PercolationDecay

open MeasureTheory OAI.CriticalZ3

/-- Polynomial decay of the one-arm probability at the critical point of bond
percolation on the cubic lattice. -/
theorem critical_bond_one_arm_polynomial_decay :
    ∃ C α : ℝ, 0 < α ∧ ∀ n : ℕ, 1 ≤ n →
      (bondLaw bondCritical).real {ω | ∃ y ∈ cubeBoundary 0 n, BondConnected ω 0 y}
        ≤ C * (n : ℝ) ^ (-α) :=
  bond_one_arm_decay

end PercolationDecay
