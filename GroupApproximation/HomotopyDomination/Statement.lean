import Mathlib

/-!
# Borsuk's question of 1967 on homotopy domination: the statement

A space `X` *dominates* a space `Y` if there are maps `r : X → Y` and `s : Y → X` with `r ∘ s`
homotopic to the identity of `Y`.  K. Borsuk (*Theory of Retracts*, 1967, Ch. IX, Problem (12.7)),
as quoted by D. Kołodziejczyk (arXiv:1411.1032, p. 1), asks: "Is it true that two ANR's homotopy
dominating each other have the same homotopy type?"  We have not seen the book.

* `BorsukQuestion`: the question, for compact ANRs.
* `PolyhedraAnswer`: there are two finite connected polyhedra that dominate each other and are not
  homotopy equivalent.  Finite polyhedra are compact ANRs, so this answers the question with no.

This file only states these propositions; it proves none of them.

What the words mean here.

* *Finite polyhedron*: the space of a finite simplicial complex in some `ℝⁿ`, Mathlib's
  `Geometry.SimplicialComplex`.
* *Compact ANR*: a compact metrizable space that is a retract of a neighbourhood in every metrizable
  space that contains it as a closed subspace.  The definition below asks this only for spaces in
  `Type`, and nothing is lost: a compact metrizable `X` is a closed subspace of the Hilbert cube,
  which is in `Type`; and if `X` is a retract of an open set there, then by Tietze's extension
  theorem it is one in every metrizable space that contains it as a closed subspace.
* *Same homotopy type*: Mathlib's `ContinuousMap.HomotopyEquiv`, written `X ≃ₕ Y`.

What is not stated here.

* The dimension of the polyhedra.  That it can be two is `PolyhedraAnswerDimTwo` in
  `StatementDimTwo`.
* Without compactness the answer "no" is older: T. E. Stewart (1958) has spaces that are not
  compact, as R. Komendarczyk, S. Kwasik and W. Rosicki report in arXiv:1410.5465.
-/

namespace GroupApproximation.HomotopyDomination

open Topology

/-- `X` dominates `Y`: the identity of `Y` factors through `X` up to homotopy. -/
def Dominates (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y] : Prop :=
  ∃ (r : C(X, Y)) (s : C(Y, X)), (r.comp s).Homotopic (ContinuousMap.id Y)

/-- A compact absolute neighbourhood retract. -/
structure IsCompactANR (X : Type) [TopologicalSpace X] : Prop where
  compact : CompactSpace X
  metrizable : TopologicalSpace.MetrizableSpace X
  /-- Wherever `X` is a closed subspace, it is a retract of an open neighbourhood `W`. -/
  retract : ∀ (Z : Type) [TopologicalSpace Z] [TopologicalSpace.MetrizableSpace Z] (i : X → Z),
    IsClosedEmbedding i → ∃ (W : Set Z) (ρ : C(W, X)), IsOpen W ∧ Set.range i ⊆ W ∧
      ∀ (x : X) (h : i x ∈ W), ρ ⟨i x, h⟩ = x

/-- **Borsuk's question.**  Are two compact ANRs that dominate each other homotopy equivalent? -/
def BorsukQuestion : Prop :=
  ∀ (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y], IsCompactANR X → IsCompactANR Y →
    Dominates X Y → Dominates Y X → Nonempty (ContinuousMap.HomotopyEquiv X Y)

/-- There are two finite connected polyhedra that dominate each other and are not homotopy
equivalent. -/
def PolyhedraAnswer : Prop :=
  ∃ (m n : ℕ) (K : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin m)))
    (L : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin n))),
    K.faces.Finite ∧ L.faces.Finite ∧ ConnectedSpace K.space ∧ ConnectedSpace L.space ∧
      Dominates K.space L.space ∧ Dominates L.space K.space ∧
        IsEmpty (ContinuousMap.HomotopyEquiv K.space L.space)

end GroupApproximation.HomotopyDomination
