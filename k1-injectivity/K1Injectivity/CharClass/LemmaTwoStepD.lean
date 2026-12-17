/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import K1Injectivity.CharClass.LemmaTwoGlue
public import K1Injectivity.CharClass.ParityInstance
public import K1Injectivity.CharClass.SqDataInstance

/-! # Step D: the even side -/

@[expose] public section

-- Several terms are compared after unfolding the complexes of chains.
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

namespace K1Injectivity.CharClass

open scoped Matrix
open CategoryTheory
open K1Injectivity.STW59

set_option linter.unusedSectionVars false

variable {ℓ : ℕ} {dd : Fin ℓ → ℕ}

/-! ## 1. The degree bridge -/

/-- **Step C's nonvanishing, read in the ring.**  A class concentrated in one degree is
nonzero in `TotalH` exactly when it is nonzero in its own degree. -/
theorem ne_zero_of_degree_ne_zero {X : TopCat.{0}} {n : ℕ} {c : Hmod2 X n} (h : c ≠ 0) :
    TotalH.of X n c ≠ 0 := fun hc => h ((TotalH.of_eq_zero_iff X n c).mp hc)

variable {N Y S₁ S₅ : TopCat.{0}}

variable {p : N ⟶ Y} {q₁ : N ⟶ S₁} {q₅ : N ⟶ S₅} {σ₁ : Hmod2 S₁ 1} {σ₅ : Hmod2 S₅ 5}
  {γ : ℕ → TotalH N}

end K1Injectivity.CharClass
