/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import AsphericalHopfQuestion.Solution

/-!
# Tests of the definitions

Each definition of the shared block is tried on spaces, maps and groups where the answer is known, so that
a definition that is accidentally always true or always false is caught.  Nothing here is part of the
compared statement.
-/

set_option autoImplicit false

namespace AsphericalHopfQuestion

open CategoryTheory CategoryTheory.Limits

/-! ## Closed orientable manifolds -/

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
    let : Unique (TopCat.of Unit) := inferInstanceAs (Unique Unit)
    exact ⟨AlgebraicTopology.singularHomologyFunctorZeroOfTotallyDisconnectedSpace
      (ModuleCat.{0} ℤ) (ModuleCat.of ℤ ℤ) (TopCat.of Unit) ≪≫ coproductUniqueIso _⟩

/-- The empty space is not connected, so it is no such manifold. -/
example (n : ℕ) : ¬ IsClosedOrientableManifold n Empty := fun h ↦
  h.connected.toNonempty.elim Empty.elim

/-- The real line is not compact, so it is no such manifold. -/
example (n : ℕ) : ¬ IsClosedOrientableManifold n ℝ := fun h ↦
  not_compactSpace_iff.2 inferInstance h.compact

/-! ## Aspherical spaces -/

/-- One point is aspherical. -/
example : IsAspherical Unit := by
  refine ⟨inferInstance, fun k _ x ↦ ⟨fun a b ↦ ?_⟩⟩
  obtain ⟨p, rfl⟩ := Quotient.exists_rep a
  obtain ⟨q, rfl⟩ := Quotient.exists_rep b
  exact congrArg _ (Subtype.ext (ContinuousMap.ext fun _ ↦ rfl))

/-- Two points are not connected, so they are not aspherical. -/
example : ¬ IsAspherical Bool := fun h ↦ by
  have := h.1
  obtain ⟨x, hx⟩ := (isPreconnected_univ (α := Bool)).subsingleton.eq_empty_or_singleton.resolve_left
    Set.univ_nonempty.ne_empty
  have h1 : (true : Bool) ∈ ({x} : Set Bool) := hx ▸ Set.mem_univ _
  have h2 : (false : Bool) ∈ ({x} : Set Bool) := hx ▸ Set.mem_univ _
  exact Bool.noConfusion ((Set.mem_singleton_iff.1 h1).trans (Set.mem_singleton_iff.1 h2).symm)

/-! ## Hopfian groups -/

/-- A finite group is Hopfian. -/
example (G : Type) [Group G] [Finite G] : IsHopfian G := fun _ h ↦ Finite.injective_iff_surjective.2 h

/-- The group of sequences of integers is not Hopfian: forget the first entry. -/
example : ¬ IsHopfian (ℕ → Multiplicative ℤ) := by
  let φ : (ℕ → Multiplicative ℤ) →* (ℕ → Multiplicative ℤ) :=
    { toFun := fun a n ↦ a (n + 1)
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl }
  intro h
  have h1 : Function.Injective φ := h φ fun b ↦ ⟨fun n ↦ b (n - 1), rfl⟩
  have h2 : (fun n ↦ if n = 0 then Multiplicative.ofAdd (1 : ℤ) else 1) = (1 : ℕ → Multiplicative ℤ) :=
    h1 (funext fun n ↦ by
      change (if n + 1 = 0 then Multiplicative.ofAdd (1 : ℤ) else 1) = (1 : Multiplicative ℤ)
      simp)
  simpa using congrFun h2 0

/-! ## Maps -/

/-- The identity is a homotopy equivalence. -/
example (M : Type) [TopologicalSpace M] : IsHomotopyEquivalence (ContinuousMap.id M) :=
  ⟨ContinuousMap.HomotopyEquiv.refl M, rfl⟩

/-- A constant map of two points is not a homotopy equivalence: a homotopy from it, followed by any map, to
the identity would join the two points. -/
example : ¬ IsHomotopyEquivalence (ContinuousMap.const Bool true) := by
  rintro ⟨e, he⟩
  obtain ⟨F⟩ := e.left_inv
  have h1 : ∀ b : Bool, e.invFun true = b := fun b ↦ by
    have hc : Continuous fun t : unitInterval ↦ F (t, b) := F.continuous.comp (by fun_prop)
    have h2 : F (0, b) = F (1, b) := hc.isConst_of_preconnectedSpace 0 1
    have h3 : e.invFun (e.toFun b) = b := (F.apply_zero b).symm.trans (h2.trans (F.apply_one b))
    rwa [he, ContinuousMap.const_apply] at h3
  exact Bool.noConfusion ((h1 true).symm.trans (h1 false))

/-- A constant map of two points is a covering map with two points over one of them. -/
example : IsHomotopicToNontrivialCovering (ContinuousMap.const Bool true) :=
  ⟨_, .refl _, .of_discreteTopology _, fun h ↦ Bool.noConfusion (h (a₁ := true) (a₂ := false) rfl)⟩

/-- The identity of a point is not homotopic to a non-trivial covering. -/
example : ¬ IsHomotopicToNontrivialCovering (ContinuousMap.id Unit) := fun ⟨_, _, _, h⟩ ↦
  h fun _ _ _ ↦ rfl

end AsphericalHopfQuestion
