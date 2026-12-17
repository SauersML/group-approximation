/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import K1Injectivity.CharClass.EulerLocalChart
public import K1Injectivity.CharClass.ProjectiveSpaceComputation
public import K1Injectivity.CharClass.ProjectiveSpaceHomogeneous
public import K1Injectivity.CharClass.ThomKunnethProjective
public import K1Injectivity.CharClass.ThomPuncturedPi
public import K1Injectivity.CharClass.ThomToolkitInstance

/-! # Complex projective space, punctured at an arbitrary point -/

@[expose] public section

-- Several terms are compared after unfolding the complexes of chains.
set_option backward.isDefEq.respectTransparency.types false

namespace K1Injectivity.CharClass

open CategoryTheory Limits TopologicalSpace
open K1Injectivity.Singular
open K1Injectivity.STW59
open K1Injectivity.CharClass.CPn

noncomputable section

theorem isZero_cohomology_CP (d k : ℕ) (hk : 2 * d < k) :
    IsZero (cohomologyZMod2 (TopCat.of (CP d)) k) := by
  have h := (hasCPCohomology_CP d).2 k (fun n hn => by omega)
  have : Subsingleton (Hmod2 (CPtop d) k) := ⟨fun a c => by rw [h a, h c]⟩
  exact ModuleCat.isZero_of_subsingleton _

/-- **Being a Künneth factor transports along a homotopy equivalence.** -/
theorem KunnethFactor.congrHomotopy {Y W : Type} [TopologicalSpace Y] [TopologicalSpace W]
    {q : ℕ} (e : ContinuousMap.HomotopyEquiv Y W) (h : KunnethFactor W q) :
    KunnethFactor Y q :=
  ⟨fun A _ p hA k hk => thomIsZero_of_linearEquiv
    (pullEquivOfHomotopyEquiv ((ContinuousMap.HomotopyEquiv.refl A).prodCongr e) k).symm
    (h.prod A p hA k hk)⟩

/-- **`ℂP^d` is top-punctured acyclic at every point.** -/
theorem puncturedAcyclic_CP :
    ∀ d : ℕ, 0 < d → ∀ w : CP d, PuncturedAcyclic (CP d) (2 * d) w := by
  rintro (_ | d) hd w
  · omega
  · obtain ⟨e, he⟩ := exists_homeomorph_mapsTo_basePoint (d + 1) w
    refine PuncturedAcyclic.congr' cohomologyToolkit e he ?_
    refine puncturedAcyclic_of_homotopyEquiv cohomologyToolkit (by omega)
      (fun k hk => isZero_cohomology_CP (d + 1) k hk) ?_
      (fun k hk => isZero_cohomology_CP d k hk) (by omega)
    exact punctOpenHomotopyEquiv d

/-- **The complement of a point in `ℂP^d` is a Künneth factor.** -/
theorem kunnethFactor_CP_punctured :
    ∀ d : ℕ, 0 < d → ∀ w : CP d, KunnethFactor ↥({w}ᶜ : Set (CP d)) (2 * d - 1) := by
  rintro (_ | d) hd w
  · omega
  · obtain ⟨e, he⟩ := exists_homeomorph_mapsTo_basePoint (d + 1) w
    have hset : ({e w}ᶜ : Set (CP (d + 1))) = ({basePoint (d + 1)}ᶜ : Set (CP (d + 1))) := by
      rw [he]
    refine KunnethFactor.congrHomotopy
      (((homeomorphCompl e w).trans (Homeomorph.setCongr hset)).toHomotopyEquiv.trans
        (punctOpenHomotopyEquiv d)) ?_
    exact (kunnethFactor_CP d).mono (by omega)

end

end K1Injectivity.CharClass
