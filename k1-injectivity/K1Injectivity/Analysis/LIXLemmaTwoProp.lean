/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import K1Injectivity.Analysis.LIXBlockProjections
public import K1Injectivity.CharClass.LemmaTwoStatement

/-! # The single topological input of the STW Problem LIX endpoint -/

@[expose] public section

namespace K1Injectivity
namespace LIX

/-- The `ℂP` dimensions carried by stage `j` of the LIX tower: `d_i = 2^{i+1}`
for `i < j`. -/
def lixDD (j : ℕ) : Fin j → ℕ := fun i => STW59.stageRank (i : ℕ)

@[simp] theorem lixDD_apply (j : ℕ) (i : Fin j) : lixDD j i = 2 ^ ((i : ℕ) + 1) := rfl

/-- Every dimension is even, which is the hypothesis Step D of Lemma 2 runs on. -/
theorem even_lixDD (j : ℕ) (i : Fin j) : Even (lixDD j i) := by
  refine ⟨2 ^ (i : ℕ), ?_⟩
  rw [lixDD_apply, pow_succ]
  ring

/-- Every dimension is positive. -/
theorem lixDD_pos (j : ℕ) (i : Fin j) : 0 < lixDD j i := by
  rw [lixDD_apply]
  exact Nat.pow_pos (by norm_num)

/-- The one topological input of the endpoint: over `M = S⁵ × ∏_{i<j} ℂP^{d_i}` the
projections `F ⊕ H` and `𝟏² ⊕ H` are not Murray--von Neumann equivalent as
continuous fields.  Both have pointwise rank `2 + m`, so this is not refutable
from the trace; it is the genuinely hard statement, and it is the only one the
C⋆-side takes on faith. -/
def LemmaTwoHolds : Prop :=
  ∀ j : ℕ, ¬ CharClass.ContinuousMvNEquiv
    (CharClass.FHmat (dd := lixDD j)) (CharClass.EHmat (dd := lixDD j))

/-- The stage-`j` instance of `LemmaTwoHolds`, which is the form a stage-level
argument consumes. -/
theorem LemmaTwoHolds.at_stage (h : LemmaTwoHolds) (j : ℕ) :
    ¬ CharClass.ContinuousMvNEquiv
      (CharClass.FHmat (dd := lixDD j)) (CharClass.EHmat (dd := lixDD j)) := h j

end LIX
end K1Injectivity
