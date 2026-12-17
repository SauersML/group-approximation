import GroupApproximation.HomotopyDomination.Assembly
import GroupApproximation.HomotopyDomination.DimTwo
import GroupApproximation.HomotopyDomination.GeometricDim
import GroupApproximation.HomotopyDomination.Invariance
import GroupApproximation.HomotopyDomination.StatementDimTwo
import GroupApproximation.HopfDegreeOne.Triangulate

/-!
# The answer to Borsuk's question in dimension two

`polyhedraAnswerDimTwo`: there are two finite connected polyhedra of dimension at most two that
dominate each other and are not homotopy equivalent.

The two polyhedra are the complexes of the two presentations of `exists_pair`, up to homotopy, as in
`Answer`.  Here each of them is replaced by a finite simplicial complex of dimension at most two
(`exists_finComplex_card_le_three`).  They are not homotopy equivalent because the groups `U(G)` and
`U(G) × G` that they present are not isomorphic (`mulEquiv_of_homotopyEquiv`).  That these are the
fundamental groups is not proved here.
-/

namespace GroupApproximation.HomotopyDomination

open HopfDegreeOne
open scoped ContinuousMap

/-- Two finite complexes, with at most three vertices in each face, that dominate each other and are
not homotopy equivalent. -/
theorem exists_finComplex_pair_card_le_three :
    ∃ (V V' : Type) (_ : Fintype V) (_ : Fintype V') (L : FinComplex V) (L' : FinComplex V'),
      (∀ s ∈ L.faces, s.card ≤ 3) ∧ (∀ s ∈ L'.faces, s.card ≤ 3) ∧
        ConnectedSpace L.space ∧ ConnectedSpace L'.space ∧ Dominates L.space L'.space ∧
          Dominates L'.space L.space ∧ IsEmpty (L.space ≃ₕ L'.space) := by
  obtain ⟨P, P', h1, h2, h3⟩ := exists_pair
  obtain ⟨V, hV, L, hL, ⟨e⟩⟩ := exists_finComplex_card_le_three P.rel
  obtain ⟨V', hV', L', hL', ⟨e'⟩⟩ := exists_finComplex_card_le_three P'.rel
  refine ⟨V, V', hV, hV', L, L', hL, hL', connectedSpace_of_homotopyEquiv e inferInstance,
    connectedSpace_of_homotopyEquiv e' inferInstance, h1.congr e e', h2.congr e' e, ⟨fun E ↦ ?_⟩⟩
  obtain ⟨φ⟩ := mulEquiv_of_homotopyEquiv (e.trans (E.trans e'.symm))
  exact h3.false φ

/-- **There are two finite connected polyhedra of dimension at most two that dominate each other and
are not homotopy equivalent.** -/
theorem polyhedraAnswerDimTwo : PolyhedraAnswerDimTwo := by
  obtain ⟨V, V', _, _, L, L', hd, hd', hL, hL', h1, h2, h3⟩ := exists_finComplex_pair_card_le_three
  obtain ⟨m, K, hK, hKd, ⟨e⟩⟩ := exists_geometric_card_le L hd
  obtain ⟨n, K', hK', hKd', ⟨e'⟩⟩ := exists_geometric_card_le L' hd'
  exact ⟨m, n, K, K', hK, hK', hKd, hKd', connectedSpace_of_homotopyEquiv e.toHomotopyEquiv hL,
    connectedSpace_of_homotopyEquiv e'.toHomotopyEquiv hL',
    h1.congr e.toHomotopyEquiv e'.toHomotopyEquiv, h2.congr e'.toHomotopyEquiv e.toHomotopyEquiv,
    ⟨fun E ↦ h3.false (e.toHomotopyEquiv.trans (E.trans e'.toHomotopyEquiv.symm))⟩⟩

/-- The statement in dimension two contains the one without a bound on the dimension. -/
theorem PolyhedraAnswerDimTwo.polyhedraAnswer (h : PolyhedraAnswerDimTwo) : PolyhedraAnswer := by
  obtain ⟨m, n, K, L, hK, hL, _, _, h⟩ := h
  exact ⟨m, n, K, L, hK, hL, h⟩

#audit_axioms GroupApproximation.HomotopyDomination.polyhedraAnswerDimTwo

end GroupApproximation.HomotopyDomination
