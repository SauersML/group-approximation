/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

/-!
# The definitions of `BorsukMutualDomination/Challenge.lean`

The shared block repeats them byte for byte, because the Challenge may import nothing but Mathlib.
-/

@[expose] public section

-- BEGIN SHARED BLOCK (byte-identical in `BorsukMutualDomination/Challenge.lean` and `BorsukMutualDomination/Defs.lean`)

set_option autoImplicit false

namespace BorsukMutualDomination

/-- `X` homotopy dominates `Y`: there are maps `r : X → Y` and `s : Y → X` such that `r ∘ s` is
homotopic to the identity of `Y`. -/
def Dominates (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y] : Prop :=
  ∃ (r : C(X, Y)) (s : C(Y, X)), (r.comp s).Homotopic (ContinuousMap.id Y)

/-- A compact absolute neighbourhood retract: a compact metrizable space that is a retract of an
open neighbourhood in every metrizable space that contains it as a closed subspace. -/
structure IsCompactANR (X : Type) [TopologicalSpace X] : Prop where
  /-- `X` is compact. -/
  compact : CompactSpace X
  /-- The topology of `X` comes from a metric. -/
  metrizable : TopologicalSpace.MetrizableSpace X
  /-- Wherever `X` is a closed subspace, it is a retract of an open neighbourhood `W`. -/
  retract : ∀ (Z : Type) [TopologicalSpace Z] [TopologicalSpace.MetrizableSpace Z] (i : X → Z),
    Topology.IsClosedEmbedding i → ∃ (W : Set Z) (ρ : C(W, X)), IsOpen W ∧ Set.range i ⊆ W ∧
      ∀ (x : X) (h : i x ∈ W), ρ ⟨i x, h⟩ = x

/-- **Borsuk's question.** Do any two compact ANRs that homotopy dominate each other have the same
homotopy type? -/
def BorsukQuestion : Prop :=
  ∀ (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y], IsCompactANR X → IsCompactANR Y →
    Dominates X Y → Dominates Y X → Nonempty (ContinuousMap.HomotopyEquiv X Y)

/-- A finite polyhedron: a finite simplicial complex in some Euclidean space. -/
structure FinitePolyhedron where
  /-- The dimension of the Euclidean space. It is not the dimension of the polyhedron. -/
  n : ℕ
  /-- The simplicial complex. -/
  complex : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin n))
  /-- It has finitely many simplices. -/
  finite : complex.faces.Finite

/-- The space of a finite polyhedron: the union of its simplices. -/
abbrev FinitePolyhedron.Space (P : FinitePolyhedron) : Type := P.complex.space

/-- The dimension of `P` is at most `d`: every simplex has at most `d + 1` vertices. -/
def FinitePolyhedron.DimensionAtMost (P : FinitePolyhedron) (d : ℕ) : Prop :=
  ∀ s ∈ P.complex.faces, s.card ≤ d + 1

-- END SHARED BLOCK

end BorsukMutualDomination
