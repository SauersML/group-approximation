/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import K1Injectivity.CharClass.ProjectiveSpaceStable

/-! # The iterated hyperplane inclusion, and stability of the generator along it -/

@[expose] public section

-- Several terms are compared after unfolding the complexes of chains.
set_option backward.isDefEq.respectTransparency.types false

set_option autoImplicit false

namespace K1Injectivity
namespace CharClass
namespace CPn

open CategoryTheory

noncomputable section

/-- The `k`-fold hyperplane inclusion `ℂP^d ⊆ ℂP^{d+k}`. -/
def cpInclIter (d : ℕ) : (k : ℕ) → (CPtop d ⟶ CPtop (d + k))
  | 0 => 𝟙 (CPtop d)
  | (k + 1) => cpInclIter d k ≫ cpIncl (d + k)

@[simp] theorem cpInclIter_zero (d : ℕ) : cpInclIter d 0 = 𝟙 (CPtop d) := rfl

@[simp] theorem cpInclIter_succ (d k : ℕ) :
    cpInclIter d (k + 1) = cpInclIter d k ≫ cpIncl (d + k) := rfl

/-- **Stability of the degree-two generator along the iterated inclusion.** -/
theorem pull_cpInclIter_cpGen (d : ℕ) (hd : 1 ≤ d) (k : ℕ) :
    pull (cpInclIter d k) 2 (cpGen (d + k) (by omega)) = cpGen d hd := by
  induction k with
  | zero => exact pull_id 2 (cpGen d hd)
  | succ k ih =>
    show pull (cpInclIter d k ≫ cpIncl (d + k)) 2 (cpGen (d + k + 1) (by omega))
      = cpGen d hd
    rw [pull_comp, pull_cpIncl_cpGen (d + k) (by omega), ih]

end

end CPn
end CharClass
end K1Injectivity
