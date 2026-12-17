/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import BorsukMutualDomination.Defs
public import BorsukMutualDomination.DimensionTwo.Complex
public import BorsukMutualDomination.DimensionTwo.Geometric
public import BorsukMutualDomination.Domination.Assembly
public import BorsukMutualDomination.Domination.Invariance
public import BorsukMutualDomination.Domination.PolyhedronANR

/-!
# The two polyhedra

* `exists_pair`: there are two finite connected polyhedra of dimension at most two that dominate
  each other and are not homotopy equivalent.  The second one dominates itself by a map that kills
  a loop.
* `FinitePolyhedron.isCompactANR`: a finite polyhedron is a compact ANR.

The polyhedra are the complexes of the two presentations of `exists_presentations`, up to homotopy.
They are not homotopy equivalent, because the two groups that are presented are not isomorphic:
see `mulEquiv_of_homotopyEquiv`.
-/

@[expose] public section

set_option autoImplicit false

namespace BorsukMutualDomination

open Construction
open scoped ContinuousMap

/-- A space that is homotopy equivalent to a connected space is connected. -/
theorem connectedSpace_of_homotopyEquiv {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₕ Y) (hX : ConnectedSpace X) : ConnectedSpace Y := by
  obtain ⟨H⟩ := e.right_inv
  obtain ⟨x₀⟩ := hX.toNonempty
  have h1 : IsPreconnected (Set.range e.toFun) := isPreconnected_range e.toFun.continuous
  have h2 : ∀ y : Y, y ∈ connectedComponent (e.toFun x₀) := by
    intro y
    have h3 : IsPreconnected (Set.range fun t : unitInterval ↦ H (t, y)) :=
      isPreconnected_range ((map_continuous H).comp (continuous_id.prodMk continuous_const))
    have h4 : e.toFun (e.invFun y) ∈ connectedComponent (e.toFun x₀) :=
      h1.subset_connectedComponent ⟨x₀, rfl⟩ ⟨e.invFun y, rfl⟩
    have h5 : y ∈ connectedComponent (e.toFun (e.invFun y)) :=
      h3.subset_connectedComponent ⟨0, H.apply_zero y⟩ ⟨1, H.apply_one y⟩
    rwa [connectedComponent_eq h4]
  have h6 : connectedComponent (e.toFun x₀) = Set.univ := Set.eq_univ_of_forall h2
  have h7 : IsPreconnected (Set.univ : Set Y) := by
    rw [← h6]
    exact isPreconnected_connectedComponent
  exact { toPreconnectedSpace := ⟨h7⟩, toNonempty := ⟨e.toFun x₀⟩ }

/-- Two finite complexes, with at most three vertices in each face, that dominate each other and are
not homotopy equivalent.  The second one dominates itself by a map that kills a loop. -/
theorem exists_finComplex_pair :
    ∃ (V V' : Type) (_ : Fintype V) (_ : Fintype V') (L : FinComplex V) (L' : FinComplex V'),
      (∀ s ∈ L.faces, s.card ≤ 3) ∧ (∀ s ∈ L'.faces, s.card ≤ 3) ∧
        ConnectedSpace L.space ∧ ConnectedSpace L'.space ∧ Dominates L.space L'.space ∧
          Dominates L'.space L.space ∧ IsEmpty (L.space ≃ₕ L'.space) ∧
            DominatesKilling L'.space L'.space := by
  obtain ⟨P, P', h1, h2, h3, h4⟩ := exists_presentations
  obtain ⟨V, hV, L, hL, ⟨e⟩⟩ := exists_finComplex_card_le_three P.rel
  obtain ⟨V', hV', L', hL', ⟨e'⟩⟩ := exists_finComplex_card_le_three P'.rel
  refine ⟨V, V', hV, hV', L, L', hL, hL', connectedSpace_of_homotopyEquiv e inferInstance,
    connectedSpace_of_homotopyEquiv e' inferInstance, h1.congr e e', h2.congr e' e, ⟨fun E ↦ ?_⟩,
    h4.congr_self e'⟩
  obtain ⟨φ⟩ := mulEquiv_of_homotopyEquiv (e.trans (E.trans e'.symm))
  exact h3.false φ

/-- Two finite connected polyhedra of dimension at most two that dominate each other and are not
homotopy equivalent.  The second one dominates itself by a map that kills a loop. -/
theorem exists_pair :
    ∃ P Q : FinitePolyhedron, P.DimensionAtMost 2 ∧ Q.DimensionAtMost 2 ∧
      ConnectedSpace P.Space ∧ ConnectedSpace Q.Space ∧
        Dominates P.Space Q.Space ∧ Dominates Q.Space P.Space ∧
          IsEmpty (ContinuousMap.HomotopyEquiv P.Space Q.Space) ∧
            DominatesKilling Q.Space Q.Space := by
  obtain ⟨V, V', _, _, L, L', hd, hd', hL, hL', h1, h2, h3, h4⟩ := exists_finComplex_pair
  obtain ⟨m, K, hK, hKd, ⟨e⟩⟩ := exists_geometric_card_le L hd
  obtain ⟨n, K', hK', hKd', ⟨e'⟩⟩ := exists_geometric_card_le L' hd'
  exact ⟨⟨m, K, hK⟩, ⟨n, K', hK'⟩, hKd, hKd',
    connectedSpace_of_homotopyEquiv e.toHomotopyEquiv hL,
    connectedSpace_of_homotopyEquiv e'.toHomotopyEquiv hL',
    h1.congr e.toHomotopyEquiv e'.toHomotopyEquiv, h2.congr e'.toHomotopyEquiv e.toHomotopyEquiv,
    ⟨fun E ↦ h3.false (e.toHomotopyEquiv.trans (E.trans e'.toHomotopyEquiv.symm))⟩,
    h4.congr_self e'.toHomotopyEquiv⟩

/-- A finite polyhedron is a compact ANR. -/
theorem FinitePolyhedron.isCompactANR (P : FinitePolyhedron) : IsCompactANR P.Space :=
  isCompactANR_space P.complex P.finite

end BorsukMutualDomination
