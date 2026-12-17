/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import AsphericalHopfQuestion.Soft
public import AsphericalHopfQuestion.Construction.Basic
public import AsphericalHopfQuestion.Construction.Definitions

/-!
# A map that kills a loop is not a homotopy equivalence
-/

@[expose] public section

namespace AsphericalHopfQuestion.Construction

open ContinuousMap

/-- A map that kills a loop is not a homotopy equivalence. -/
theorem KillsLoop.not_isHomotopyEquivalence {M : Type} [TopologicalSpace M] {f : C(M, M)}
    (hf : KillsLoop f) : ¬ IsHomotopyEquivalence f := by
  rintro ⟨e, rfl⟩
  exact hf.not_leftInverse e.invFun e.left_inv

end AsphericalHopfQuestion.Construction
