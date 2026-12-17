/-
Adapted from https://github.com/akopjan/HamSandwich (Apache License 2.0). Its files have no
copyright line. Copyright (c) 2026 Sauers for the changes.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import K1Injectivity.Singular.InducedOnRPCohomology
public import K1Injectivity.Singular.RealProjectiveSpace

/-! # Nontriviality of the monodromy classifying character of the double cover -/

@[expose] public section

-- Several terms are compared after unfolding the complexes of chains.
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

namespace K1Injectivity.Singular

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

open CategoryTheory unitInterval

/--
For `n ≥ 1`, the ambient Euclidean space `ℝ^{n+1}` of `S^n` has rank `> 1`,
the hypothesis of `isPathConnected_sphere`.
-/
theorem one_lt_rank_euclidean (n : ℕ) (hn : 1 ≤ n) :
    1 < Module.rank ℝ (EuclideanSpace ℝ (Fin (n + 1))) := by
  rw [ ← Module.finrank_eq_rank, finrank_euclideanSpace_fin ] ; norm_cast;
  grind

end K1Injectivity.Singular
