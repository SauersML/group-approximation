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
# Self-dominations that kill a loop, and homotopy equivalences

* `SelfDominationExists`: some finite connected complex dominates itself by a map that kills a loop.
  This file only states it.  `Domination` and `DominationParts` prove it.
* `exists_transport` and `connectedSpace_of_homotopyEquiv`: such a self-domination, and
  connectedness, pass to every homotopy equivalent space.
* `KillsLoop.not_isHomotopyEquivalence`: a map that kills a loop is not a homotopy equivalence.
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
