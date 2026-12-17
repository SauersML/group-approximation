/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import DegreeOneSelfMap.Construction.BoxDomain
public import DegreeOneSelfMap.Construction.BoxPicture
public import DegreeOneSelfMap.Construction.General
public import DegreeOneSelfMap.Construction.DominationParts
public import DegreeOneSelfMap.Construction.PiecesOfComplex

/-!
# Self-maps of degree one that are not injective on the fundamental group, from dimension ten on

For every `n ≥ 10` there are a closed connected orientable smooth `n`-manifold `M` and a map
`f : M → M` of degree one that is not injective on the fundamental group, and so is not a homotopy
equivalence (`exists_degreeOne_not_homotopyEquivalence`).  Nothing is assumed.

The number ten is twice five.  The complex of every finite presentation, with any number of letters
and relators, is homotopy equivalent to a compact domain in `ℝ⁵` (`exists_domain_of_presentation`),
and a domain in `ℝᵐ` that dominates itself gives closed manifolds in every dimension from `2 m` on
(`General`).
-/

@[expose] public section

set_option autoImplicit false

namespace DegreeOneSelfMap.Construction

open CategoryTheory ContinuousMap
open scoped Manifold ContDiff

variable {S R : Type} [Fintype S] [Fintype R]

/-- **The complex of every finite presentation is homotopy equivalent to a compact domain in
`ℝ⁵`.** -/
theorem exists_domain_of_presentation (rel : R → List (S × Bool)) :
    ∃ D : Domain (Fin 5), Nonempty (PC rel ≃ₕ D.carrier) := by
  classical
  obtain ⟨q⟩ := Cells.exists_sides rel
  obtain ⟨e₁⟩ := Cells.nonempty_homotopyEquiv q
  obtain ⟨l, u, ⟨e₂⟩⟩ := Cells.exists_boxes q (Cells.isClosed_piece q) (Cells.convex_piece q)
  have : Nonempty (Cells.Name q) := ⟨.inl none⟩
  obtain ⟨D, ⟨e₃⟩⟩ := exists_domain_of_boxes l u
  exact ⟨D, ⟨(e₁.trans e₂).trans e₃.symm⟩⟩

/-- **Every self-domination of the complex of a finite presentation sits inside a self-map of degree
`±1` of a closed manifold, in every dimension from ten on.** -/
theorem exists_manifold_of_presentation (rel : R → List (S × Bool)) (r s : C(PC rel, PC rel))
    (hrs : (r.comp s).Homotopic (.id (PC rel))) {n : ℕ} (hn : 10 ≤ n) :
    ∃ (M : Type) (_ : TopologicalSpace M) (f : C(M, M)), IsClosedOrientableManifold n M ∧
      (∃ _ : ChartedSpace (EuclideanSpace ℝ (Fin n)) M, IsManifold (𝓡 n) ∞ M) ∧
        IsIso (homologyMap n f) ∧ HasDegreeOne n (f.comp f) ∧ RestrictsTo f r := by
  obtain ⟨D, ⟨e⟩⟩ := exists_domain_of_presentation rel
  have hcard : Fintype.card (Fin 5) = 5 := Fintype.card_fin 5
  exact D.exists_manifold_of_homotopyEquiv (by omega) e inferInstance r s hrs (by omega)

/-- **In every dimension `n ≥ 10` there is a closed connected orientable smooth manifold with a
self-map of degree one that is not injective on the fundamental group, and so is not a homotopy
equivalence.** -/
theorem exists_degreeOne_not_homotopyEquivalence {n : ℕ} (hn : 10 ≤ n) :
    ∃ (M : Type) (_ : TopologicalSpace M) (f : C(M, M)), IsClosedOrientableManifold n M ∧
      (∃ _ : ChartedSpace (EuclideanSpace ℝ (Fin n)) M, IsManifold (𝓡 n) ∞ M) ∧
        HasDegreeOne n f ∧ (∃ x : M, ¬ Function.Injective (FundamentalGroup.map f x)) ∧
          ¬ IsHomotopyEquivalence f := by
  obtain ⟨P, r, s, hrs, hr⟩ :=
    exists_presData_selfDomination productSplits PresData.tietzeEquivalence letterDetected
  obtain ⟨M, tM, f, hM, hs, -, hdeg, hf⟩ := exists_manifold_of_presentation P.rel r s hrs hn
  have hff : KillsLoop (f.comp f) := (hf.killsLoop hr).comp_left f
  exact ⟨M, tM, f.comp f, hM, hs, hdeg, hff.exists_not_injective, hff.not_isHomotopyEquivalence⟩

end DegreeOneSelfMap.Construction
