/-
Copyright (c) 2027 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PercolationDecay.Z3.Basic
import PercolationDecay.Scale.Positive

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

/-- The percolation probability grows at most like a power of `p - p_c` above the
critical point. In particular it vanishes at `p_c`. -/
theorem critical_bond_percolation_probability_le_power :
    ∃ C β : ℝ, 0 < β ∧ ∀ p ∈ Set.Icc bondCritical 1,
      (bondLaw p).real (bondInfiniteAt 0) ≤ C * (p - bondCritical) ^ β :=
  bond_theta_le_power

/-- The critical point is neither 0 nor 1, so the two theorems above are about a
genuine phase transition. -/
theorem bond_critical_point_nontrivial : 0 < bondCritical ∧ bondCritical < 1 :=
  ⟨bondCritical_pos, bondCritical_lt_one⟩

end PercolationDecay
