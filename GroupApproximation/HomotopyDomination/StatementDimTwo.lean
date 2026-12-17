import GroupApproximation.HomotopyDomination.Statement

/-!
# Borsuk's question in dimension two: the statement

`PolyhedraAnswerDimTwo`: there are two finite connected polyhedra of dimension at most two that
dominate each other and are not homotopy equivalent.

This is `PolyhedraAnswer` with a bound on the dimension: every simplex has at most three vertices.
The other words are explained in `Statement`.  This file only states the proposition; it does not
prove it.

Two is the smallest possible dimension: for polyhedra of dimension at most one the answer to
Borsuk's question is yes (D. Kołodziejczyk, arXiv:1411.1032, pp. 1-2).  That is not stated here.
-/

namespace GroupApproximation.HomotopyDomination

/-- There are two finite connected polyhedra of dimension at most two that dominate each other and
are not homotopy equivalent. -/
def PolyhedraAnswerDimTwo : Prop :=
  ∃ (m n : ℕ) (K : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin m)))
    (L : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin n))),
    K.faces.Finite ∧ L.faces.Finite ∧ (∀ s ∈ K.faces, s.card ≤ 3) ∧ (∀ s ∈ L.faces, s.card ≤ 3) ∧
      ConnectedSpace K.space ∧ ConnectedSpace L.space ∧
        Dominates K.space L.space ∧ Dominates L.space K.space ∧
          IsEmpty (ContinuousMap.HomotopyEquiv K.space L.space)

end GroupApproximation.HomotopyDomination
