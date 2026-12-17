/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

/-!
# Finite complexes and finite presentations

* `FinComplex V`: a finite simplicial complex with vertex set `V`, and `FinComplex.space`, its
  realization in `V → ℝ`, normalized by `max x = 1`.
* `PresData`: the letters and the relators of a finite presentation.  A relator may be empty; its
  disc is then a sphere.
-/

@[expose] public section

set_option autoImplicit false

namespace BorsukMutualDomination.Construction

/-! ## Finite simplicial complexes -/

/-- A finite simplicial complex with vertex set `V`: a family of finite sets of vertices that is
closed under subsets and contains every single vertex. -/
structure FinComplex (V : Type) where
  faces : Set (Finset V)
  down_closed : ∀ ⦃s t : Finset V⦄, s ∈ faces → t ⊆ s → t ∈ faces
  singleton_mem : ∀ v : V, {v} ∈ faces

/-- The realization of a complex: nonnegative functions on the vertices with largest value `1` that
are positive on a face only. -/
def FinComplex.space {V : Type} [Fintype V] (L : FinComplex V) : Set (V → ℝ) :=
  {x | (∀ v, 0 ≤ x v ∧ x v ≤ 1) ∧ (∃ v, x v = 1) ∧
    ∃ s ∈ L.faces, ∀ v, 0 < x v → v ∈ s}

/-! ## Finite presentations -/

/-- The letters and relators of a finite presentation.  A relator is a list of letters with signs,
`true` for the letter and `false` for its inverse; it need not be reduced and may be empty. -/
structure PresData where
  S : Type
  R : Type
  [fintypeS : Fintype S]
  [fintypeR : Fintype R]
  rel : R → List (S × Bool)

attribute [instance] PresData.fintypeS PresData.fintypeR

namespace PresData

/-- The group of the presentation. -/
abbrev group (P : PresData) : Type := PresentedGroup (Set.range fun r ↦ FreeGroup.mk (P.rel r))

end PresData

end BorsukMutualDomination.Construction
