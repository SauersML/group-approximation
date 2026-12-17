/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import DegreeOneSelfMap.Construction.DominationParts
public import DegreeOneSelfMap.Construction.Realization

/-!
# A finite simplicial complex that dominates itself

`selfDominationExists` is stated for `FinComplex.space`.  Here it is carried over to the space of a
finite simplicial complex in some `ℝᵈ`.
-/

@[expose] public section

set_option autoImplicit false

namespace DegreeOneSelfMap.Construction

/-- **A finite connected simplicial complex can dominate itself by a map that is not a homotopy
equivalence.**  The map has a right inverse up to homotopy, and it is not injective on the
fundamental group. -/
theorem exists_selfDomination :
    ∃ (d : ℕ) (X : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin d)))
      (r s : C(X.space, X.space)),
      X.faces.Finite ∧ ConnectedSpace X.space ∧
        (r.comp s).Homotopic (ContinuousMap.id X.space) ∧
          (∃ x : X.space, ¬ Function.Injective (FundamentalGroup.map r x)) ∧
            ¬ IsHomotopyEquivalence r := by
  obtain ⟨V, _, _, L, r₀, s₀, hL, hrs₀, hr₀⟩ := selfDominationExists
  obtain ⟨d, X, hX, ⟨e⟩⟩ := L.exists_homeomorph_geometric
  obtain ⟨r, s, hrs, hr⟩ := exists_transport e.toHomotopyEquiv r₀ s₀ hrs₀ hr₀
  exact ⟨d, X, r, s, hX, connectedSpace_of_homotopyEquiv e.toHomotopyEquiv hL, hrs,
    hr.exists_not_injective, hr.not_isHomotopyEquivalence⟩

end DegreeOneSelfMap.Construction
