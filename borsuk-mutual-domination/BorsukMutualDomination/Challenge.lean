/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

/-!
# Borsuk's question of 1967: do spaces that dominate each other have the same homotopy type?

K. Borsuk, *Theory of Retracts*, Warsaw, 1967, Chapter IX, Problem (12.7), as quoted by
D. Kołodziejczyk, *2-dimensional polyhedra with finite depth*, Topology Appl. 241 (2018), 50-61,
Problem 2, p. 51:

> Is it true that two ANR's homotopy dominating each other have the same homotopy type?

A problem posed by M. Moron, published in J. M. Sanjurjo, *Problems from the Madrid department of
geometry and topology*, in: E. Pearl (ed.), *Open Problems in Topology II*, 2007, Problem 1436, p. 672,
as quoted in the same paper, Problem 3, p. 51:

> Is there a polyhedron P dominating a sequence of polyhedra {P_i} where P_i homotopy dominates
> P_{i+1}, but P_i and P_{i+1} have different homotopy types, for every i ∈ N?

The answer to the first question is no, already for finite polyhedra, and the answer to the second
one is yes.

## Vocabulary

Simplicial complexes in `ℝⁿ` (`Geometry.SimplicialComplex`), homotopic maps
(`ContinuousMap.Homotopic`) and homotopy equivalences (`ContinuousMap.HomotopyEquiv`) are Mathlib's.
Defined here are `Dominates`, `IsCompactANR`, `BorsukQuestion` and `FinitePolyhedron`, with their
usual meaning. In the paper quoted above every ANR is compact and every polyhedron is finite, as here.

## Scope, mismatches and limitations

* `IsCompactANR` speaks of spaces in `Type`. Nothing is lost: a compact metrizable space is a closed
  subspace of the Hilbert cube, which lies in `Type`; and if it is a retract of an open set there, then
  by Tietze's extension theorem it is one in every metrizable space that contains it as a closed subspace.
* The paper assumes that all its spaces are connected (p. 50). `BorsukQuestion` does not assume it. Since
  the polyhedra in the two existence theorems are connected, the question is answered in both readings.
* The answer to the second question follows from the first theorem: in the proof two polyhedra `P` and `Q`
  take turns, `Q, P, Q, P, …`. The theorem does not say that infinitely many homotopy types occur, and the
  question does not ask for it.
* Problem 4 on the same page, on a polyhedron of infinite depth, is not answered here. It asks for chains
  in which no domination can be reversed, and two polyhedra that dominate each other do not give one.
* The dimension of the polyhedra is not part of the statement.
* The two books of 1967 and 2007 are quoted from the paper of 2018 and were not opened.
* The permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.
* No human expert has reviewed this work; see `README.md` and `formalization.yaml` for how it was made.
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

-- END SHARED BLOCK

/-- **Two polyhedra.** There are two finite connected polyhedra that homotopy dominate each other
and do not have the same homotopy type. -/
theorem exists_polyhedra_pair :
    ∃ P Q : FinitePolyhedron, ConnectedSpace P.Space ∧ ConnectedSpace Q.Space ∧
      Dominates P.Space Q.Space ∧ Dominates Q.Space P.Space ∧
        IsEmpty (ContinuousMap.HomotopyEquiv P.Space Q.Space) := by
  sorry

/-- **The answer to Borsuk's question is no.** -/
theorem borsukQuestion_no : ¬ BorsukQuestion := by
  sorry

/-- **The answer to Moron's question is yes.** There are a finite polyhedron `P` and a sequence of
finite polyhedra `Q 0, Q 1, Q 2, …`, all connected, such that `P` homotopy dominates every `Q i`, and
`Q i` homotopy dominates `Q (i + 1)`, but the two have different homotopy types, for every `i`. -/
theorem exists_moron_sequence :
    ∃ (P : FinitePolyhedron) (Q : ℕ → FinitePolyhedron), ConnectedSpace P.Space ∧
      (∀ i, ConnectedSpace (Q i).Space) ∧ (∀ i, Dominates P.Space (Q i).Space) ∧
        ∀ i, Dominates (Q i).Space (Q (i + 1)).Space ∧
          IsEmpty (ContinuousMap.HomotopyEquiv (Q i).Space (Q (i + 1)).Space) := by
  sorry

end BorsukMutualDomination
