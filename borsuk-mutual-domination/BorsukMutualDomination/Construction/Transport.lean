/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import BorsukMutualDomination.Construction.Definitions
public import BorsukMutualDomination.Construction.Basic

/-!
# Self-dominations that kill a loop, and homotopy equivalences

* `SelfDominationExists`: some finite connected complex dominates itself by a map that kills a loop.
  This file only states it.  `Domination` and `DominationParts` prove it.
* `exists_transport` and `connectedSpace_of_homotopyEquiv`: such a self-domination, and
  connectedness, pass to every homotopy equivalent space.
* `KillsLoop.not_isHomotopyEquivalence`: a map that kills a loop is not a homotopy equivalence.
-/

@[expose] public section

set_option autoImplicit false

namespace BorsukMutualDomination.Construction

open ContinuousMap

/-- There is a finite connected complex that dominates itself by a map that kills a loop. -/
def SelfDominationExists : Prop :=
  ∃ (V : Type) (_ : Fintype V) (_ : Nonempty V) (L : FinComplex V) (r s : C(L.space, L.space)),
    ConnectedSpace L.space ∧ (r.comp s).Homotopic (.id L.space) ∧ KillsLoop r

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

/-- A self-domination that kills a loop is carried along a homotopy equivalence. -/
theorem exists_transport {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₕ Y)
    (r s : C(X, X)) (h : (r.comp s).Homotopic (.id X)) (hr : KillsLoop r) :
    ∃ r' s' : C(Y, Y), (r'.comp s').Homotopic (.id Y) ∧ KillsLoop r' := by
  refine ⟨e.toFun.comp (r.comp e.invFun), e.toFun.comp (s.comp e.invFun), ?_, ?_⟩
  · have h1 : ((e.toFun.comp r).comp ((e.invFun.comp e.toFun).comp (s.comp e.invFun))).Homotopic
        ((e.toFun.comp r).comp ((ContinuousMap.id X).comp (s.comp e.invFun))) :=
      (Homotopic.refl _).comp (e.left_inv.comp (Homotopic.refl _))
    have h2 : (e.toFun.comp ((r.comp s).comp e.invFun)).Homotopic
        (e.toFun.comp ((ContinuousMap.id X).comp e.invFun)) :=
      (Homotopic.refl _).comp (h.comp (Homotopic.refl _))
    exact (h1.trans h2).trans e.right_inv
  · refine KillsLoop.of_retract (i := e.toFun) (k := e.invFun) e.left_inv ?_ hr
    have h1 : ((e.toFun.comp r).comp (e.invFun.comp e.toFun)).Homotopic
        ((e.toFun.comp r).comp (ContinuousMap.id X)) :=
      (Homotopic.refl _).comp e.left_inv
    exact h1

/-- A map that kills a loop is not a homotopy equivalence. -/
theorem KillsLoop.not_isHomotopyEquivalence {M : Type} [TopologicalSpace M] {f : C(M, M)}
    (hf : KillsLoop f) : ¬ IsHomotopyEquivalence f := by
  rintro ⟨e, rfl⟩
  exact hf.not_leftInverse e.invFun e.left_inv

end BorsukMutualDomination.Construction
