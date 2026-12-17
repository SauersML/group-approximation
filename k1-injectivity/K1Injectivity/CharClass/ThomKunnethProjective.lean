/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import K1Injectivity.CharClass.CohomologyProductCover
public import K1Injectivity.CharClass.MayerVietorisVanishing
public import K1Injectivity.CharClass.ProjectiveSpaceCover
public import K1Injectivity.CharClass.ThomKunnethSphere

/-! # Complex projective space is a Künneth factor -/

@[expose] public section

-- Several terms are compared after unfolding the complexes of chains.
set_option backward.isDefEq.respectTransparency.types false

namespace K1Injectivity.CharClass

open CategoryTheory Limits TopologicalSpace
open K1Injectivity.Singular
open K1Injectivity.STW59
open K1Injectivity.CharClass.CPn

noncomputable section

/-- The product cover respects intersections. -/
theorem prodOpen_inf (A : Type) [TopologicalSpace A] {Y : Type} [TopologicalSpace Y]
    (U V : Opens Y) : prodOpen A U ⊓ prodOpen A V = prodOpen A (U ⊓ V) := by
  ext p
  simp [prodOpen]

/-- Vanishing on a piece of the product cover, transported along a homotopy equivalence
of that piece. -/
theorem isZero_prodOpen_of_homotopyEquiv (A : Type) [TopologicalSpace A] {Y : Type}
    [TopologicalSpace Y] (U : Opens Y) {W : Type} [TopologicalSpace W]
    (e : ContinuousMap.HomotopyEquiv ↥(U : Set Y) W) (k : ℕ)
    (h : IsZero (Hmod2 (TopCat.of (A × W)) k)) :
    IsZero (Hmod2 (TopCat.of ↥((prodOpen A U : Opens (A × Y)) : Set (A × Y))) k) := by
  refine thomIsZero_of_linearEquiv (prodOpenCohEquiv A U k).symm ?_
  refine thomIsZero_of_linearEquiv (pullEquivOfHomotopyEquiv
    ((ContinuousMap.HomotopyEquiv.refl A).prodCongr e) k).symm ?_
  exact h

/-- **Complex projective space is a Künneth factor of its real dimension.** -/
theorem kunnethFactor_CP : ∀ d : ℕ, KunnethFactor (CP d) (2 * d) := by
  intro d
  induction d with
  | zero =>
    have : Unique (CP 0) := uniqueOfSubsingleton (Classical.arbitrary (CP 0))
    refine ⟨fun A _ p hA k hk => ?_⟩
    exact thomIsZero_of_linearEquiv
      (pullEquivOfHomeomorph (Homeomorph.prodUnique A (CP 0)) k).symm (hA k (by omega))
  | succ d ih =>
    have := contractibleSpace_chartOpen d
    refine ⟨fun A _ p hA k hk => ?_⟩
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    refine isZero_cohomology_of_cover' (A × CP (d + 1))
      (prodOpen A (chartOpen d)) (prodOpen A (punctOpen d))
      (prodOpen_sup A (chartOpen_sup_punctOpen d)) m ?_ ?_ ?_
    · rw [prodOpen_inf]
      refine isZero_prodOpen_of_homotopyEquiv A (chartOpen d ⊓ punctOpen d)
        (interSphereHomotopyEquiv d) m ?_
      exact (kunnethFactor_sphere (2 * d + 1)).prod A p hA m (by omega)
    · exact isZero_prodOpen_of_contractible A (chartOpen d) (m + 1) (hA (m + 1) (by omega))
    · refine isZero_prodOpen_of_homotopyEquiv A (punctOpen d)
        (punctOpenHomotopyEquiv d) (m + 1) ?_
      exact ih.prod A p hA (m + 1) (by omega)

end

end K1Injectivity.CharClass
