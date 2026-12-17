/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import BorsukMutualDomination.Defs
public import BorsukMutualDomination.Domination.Assembly
public import BorsukMutualDomination.Domination.Geometric
public import BorsukMutualDomination.Domination.Invariance
public import BorsukMutualDomination.Domination.PolyhedronANR
public import BorsukMutualDomination.Construction.Triangulate

/-!
# The two polyhedra

* `exists_pair`: there are two finite connected polyhedra that dominate each other and are not
  homotopy equivalent.
* `FinitePolyhedron.isCompactANR`: a finite polyhedron is a compact ANR.

The polyhedra are the complexes of the two presentations of `exists_presentations`, up to homotopy.
They are not homotopy equivalent, because the two groups that are presented are not isomorphic
(`mulEquiv_of_homotopyEquiv`).
-/

@[expose] public section

set_option autoImplicit false

namespace BorsukMutualDomination

open Construction
open scoped ContinuousMap

/-- Two finite complexes that dominate each other and are not homotopy equivalent. -/
theorem exists_finComplex_pair :
    ∃ (V V' : Type) (_ : Fintype V) (_ : Fintype V') (L : FinComplex V) (L' : FinComplex V'),
      ConnectedSpace L.space ∧ ConnectedSpace L'.space ∧ Dominates L.space L'.space ∧
        Dominates L'.space L.space ∧ IsEmpty (L.space ≃ₕ L'.space) := by
  obtain ⟨P, P', h1, h2, h3⟩ := exists_presentations
  obtain ⟨V, hV, L, ⟨e⟩⟩ := triangulable P
  obtain ⟨V', hV', L', ⟨e'⟩⟩ := triangulable P'
  refine ⟨V, V', hV, hV', L, L', connectedSpace_of_homotopyEquiv e inferInstance,
    connectedSpace_of_homotopyEquiv e' inferInstance, h1.congr e e', h2.congr e' e, ⟨fun E ↦ ?_⟩⟩
  obtain ⟨φ⟩ := mulEquiv_of_homotopyEquiv (e.trans (E.trans e'.symm))
  exact h3.false φ

/-- Two finite connected polyhedra that dominate each other and are not homotopy equivalent. -/
theorem exists_pair :
    ∃ P Q : FinitePolyhedron, ConnectedSpace P.Space ∧ ConnectedSpace Q.Space ∧
      Dominates P.Space Q.Space ∧ Dominates Q.Space P.Space ∧
        IsEmpty (ContinuousMap.HomotopyEquiv P.Space Q.Space) := by
  obtain ⟨V, V', _, _, L, L', hL, hL', h1, h2, h3⟩ := exists_finComplex_pair
  obtain ⟨m, K, hK, ⟨e⟩⟩ := exists_geometric L
  obtain ⟨n, K', hK', ⟨e'⟩⟩ := exists_geometric L'
  exact ⟨⟨m, K, hK⟩, ⟨n, K', hK'⟩, connectedSpace_of_homotopyEquiv e.toHomotopyEquiv hL,
    connectedSpace_of_homotopyEquiv e'.toHomotopyEquiv hL',
    h1.congr e.toHomotopyEquiv e'.toHomotopyEquiv, h2.congr e'.toHomotopyEquiv e.toHomotopyEquiv,
    ⟨fun E ↦ h3.false (e.toHomotopyEquiv.trans (E.trans e'.toHomotopyEquiv.symm))⟩⟩

/-- A finite polyhedron is a compact ANR. -/
theorem FinitePolyhedron.isCompactANR (P : FinitePolyhedron) : IsCompactANR P.Space :=
  isCompactANR_space P.complex P.finite

end BorsukMutualDomination
