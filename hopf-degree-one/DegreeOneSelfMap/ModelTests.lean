/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import DegreeOneSelfMap.Solution

/-!
# Tests of the definitions

Each definition of the shared block is tried on spaces and maps where the answer is known, so that a
definition that is accidentally always true or always false is caught.  Nothing here is part of the
compared statement.
-/

set_option autoImplicit false

namespace DegreeOneSelfMap

open CategoryTheory CategoryTheory.Limits
open scoped Manifold ContDiff

/-- One point is a closed connected orientable manifold of dimension zero. -/
theorem isClosedOrientableManifold_unit : IsClosedOrientableManifold 0 Unit where
  compact := inferInstance
  hausdorff := inferInstance
  connected := inferInstance
  charts := by
    have : Unique (EuclideanSpace ℝ (Fin 0)) := (WithLp.equiv 2 (Fin 0 → ℝ)).unique
    exact ⟨(Homeomorph.homeomorphOfUnique Unit
      (EuclideanSpace ℝ (Fin 0))).isOpenEmbedding.singletonChartedSpace⟩
  orientable := by
    have : TotallyDisconnectedSpace (TopCat.of Unit) :=
      inferInstanceAs (TotallyDisconnectedSpace Unit)
    letI : Unique (TopCat.of Unit) := inferInstanceAs (Unique Unit)
    exact ⟨AlgebraicTopology.singularHomologyFunctorZeroOfTotallyDisconnectedSpace
      (ModuleCat.{0} ℤ) (ModuleCat.of ℤ ℤ) (TopCat.of Unit) ≪≫ coproductUniqueIso _⟩

/-- The empty space is not connected, so it is no such manifold. -/
example (n : ℕ) : ¬ IsClosedOrientableManifold n Empty := fun h ↦
  h.connected.toNonempty.elim Empty.elim

/-- The real line is not compact, so it is no such manifold. -/
example (n : ℕ) : ¬ IsClosedOrientableManifold n ℝ := fun h ↦
  not_compactSpace_iff.2 inferInstance h.compact

/-- The identity has degree one, in every dimension and for every space. -/
example (n : ℕ) (M : Type) [TopologicalSpace M] :
    homologyMap n (ContinuousMap.id M) = 𝟙 (Homology n M) :=
  CategoryTheory.Functor.map_id _ (TopCat.of M)

/-- A constant map of a closed manifold of positive dimension does not have degree one: it factors
through a point, whose homology in positive degrees is zero. -/
theorem homologyMap_const_ne_id {n : ℕ} (hn : n ≠ 0) {M : Type} [TopologicalSpace M]
    (hM : IsClosedOrientableManifold n M) (x : M) :
    homologyMap n (ContinuousMap.const M x) ≠ 𝟙 (Homology n M) := by
  intro h0
  have h1 : homologyMap n (ContinuousMap.const M x) =
      homologyMap n (ContinuousMap.const M ()) ≫ homologyMap n (ContinuousMap.const Unit x) :=
    Functor.map_comp _ (TopCat.ofHom (ContinuousMap.const M ()))
      (TopCat.ofHom (ContinuousMap.const Unit x))
  have : TotallyDisconnectedSpace (TopCat.of Unit) :=
    inferInstanceAs (TotallyDisconnectedSpace Unit)
  have hz : IsZero (Homology n Unit) :=
    AlgebraicTopology.isZero_singularHomologyFunctor_of_totallyDisconnectedSpace
      (ModuleCat.{0} ℤ) n (ModuleCat.of ℤ ℤ) (TopCat.of Unit) hn
  have h2 : 𝟙 (Homology n M) = 0 := by
    rw [← h0, h1, hz.eq_of_tgt (homologyMap n (ContinuousMap.const M ())) 0, zero_comp]
  obtain ⟨e⟩ := hM.orientable
  have h3 : IsZero (ModuleCat.of ℤ ℤ) := ((IsZero.iff_id_eq_zero _).2 h2).of_iso e.symm
  have h4 : Subsingleton ℤ := ModuleCat.subsingleton_of_isZero h3
  exact one_ne_zero (h4.elim (1 : ℤ) 0)

/-- The identity is a homotopy equivalence. -/
example (M : Type) [TopologicalSpace M] : IsHomotopyEquivalence (ContinuousMap.id M) :=
  ⟨ContinuousMap.HomotopyEquiv.refl M, rfl⟩

/-- Some map is not a homotopy equivalence: the one of the main theorem. -/
example : ∃ (M : Type) (_ : TopologicalSpace M) (f : C(M, M)), ¬ IsHomotopyEquivalence f := by
  obtain ⟨N, hN⟩ := smoothDegreeOneAnswer
  obtain ⟨M, t, f, -, -, -, -, he⟩ := hN N le_rfl
  exact ⟨M, t, f, he⟩

end DegreeOneSelfMap
