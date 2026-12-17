import GroupApproximation.HomotopyDomination.Assembly
import GroupApproximation.HomotopyDomination.FinitePolyhedron
import GroupApproximation.HomotopyDomination.Geometric
import GroupApproximation.HomotopyDomination.Invariance
import GroupApproximation.HopfDegreeOne.Triangulate

/-!
# The answer to Borsuk's question of 1967

* `polyhedraAnswer`: there are two finite connected polyhedra that dominate each other and are not
  homotopy equivalent.
* `not_borsukQuestion`: so two compact ANRs that dominate each other need not be homotopy
  equivalent.

The two polyhedra are the complexes of the two presentations of `exists_pair`, up to homotopy.  They
are not homotopy equivalent because the groups `U(G)` and `U(G) × G` that they present are not
isomorphic (`mulEquiv_of_homotopyEquiv`).  That these are the fundamental groups is not proved here.
The words of the statements are explained in `Statement`.
-/

namespace GroupApproximation.HomotopyDomination

open HopfDegreeOne
open scoped ContinuousMap

/-- Two finite complexes that dominate each other and are not homotopy equivalent. -/
theorem exists_finComplex_pair :
    ∃ (V V' : Type) (_ : Fintype V) (_ : Fintype V') (L : FinComplex V) (L' : FinComplex V'),
      ConnectedSpace L.space ∧ ConnectedSpace L'.space ∧ Dominates L.space L'.space ∧
        Dominates L'.space L.space ∧ IsEmpty (L.space ≃ₕ L'.space) := by
  obtain ⟨P, P', h1, h2, h3⟩ := exists_pair
  obtain ⟨V, hV, L, ⟨e⟩⟩ := triangulable P
  obtain ⟨V', hV', L', ⟨e'⟩⟩ := triangulable P'
  refine ⟨V, V', hV, hV', L, L', connectedSpace_of_homotopyEquiv e inferInstance,
    connectedSpace_of_homotopyEquiv e' inferInstance, h1.congr e e', h2.congr e' e, ⟨fun E ↦ ?_⟩⟩
  obtain ⟨φ⟩ := mulEquiv_of_homotopyEquiv (e.trans (E.trans e'.symm))
  exact h3.false φ

/-- **There are two finite connected polyhedra that dominate each other and are not homotopy
equivalent.** -/
theorem polyhedraAnswer : PolyhedraAnswer := by
  obtain ⟨V, V', _, _, L, L', hL, hL', h1, h2, h3⟩ := exists_finComplex_pair
  obtain ⟨m, K, hK, ⟨e⟩⟩ := exists_geometric L
  obtain ⟨n, K', hK', ⟨e'⟩⟩ := exists_geometric L'
  exact ⟨m, n, K, K', hK, hK', connectedSpace_of_homotopyEquiv e.toHomotopyEquiv hL,
    connectedSpace_of_homotopyEquiv e'.toHomotopyEquiv hL',
    h1.congr e.toHomotopyEquiv e'.toHomotopyEquiv, h2.congr e'.toHomotopyEquiv e.toHomotopyEquiv,
    ⟨fun E ↦ h3.false (e.toHomotopyEquiv.trans (E.trans e'.toHomotopyEquiv.symm))⟩⟩

/-- **The answer to Borsuk's question is no.** -/
theorem not_borsukQuestion : ¬ BorsukQuestion :=
  not_borsukQuestion_of_polyhedraAnswer polyhedraAnswer

#audit_axioms GroupApproximation.HomotopyDomination.polyhedraAnswer
#audit_axioms GroupApproximation.HomotopyDomination.not_borsukQuestion

end GroupApproximation.HomotopyDomination
