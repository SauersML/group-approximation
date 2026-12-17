/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import K1Injectivity.CharClass.BundleGysinPieces
public import K1Injectivity.CharClass.BundleProjInclRange
public import K1Injectivity.CharClass.BundleTautPieces
public import K1Injectivity.CharClass.RelativeSubspaceIso

/-! # The Thom bridge, step three: the hyperplane replaces the punctured space -/

@[expose] public section

-- Several terms are compared after unfolding the complexes of chains.
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory

namespace K1Injectivity.CharClass

noncomputable section

variable {X : Type} [TopologicalSpace X] {ι : Type} [Fintype ι] [DecidableEq ι]

/-- **The hyperplane misses the zero section.** -/
theorem range_projIncl_subset_notZero (p : Bundle X ι) :
    (Set.range (Bundle.projIncl p) : Set ↥(TopCat.of (Bundle.Proj p.plusOne)))
      ⊆ (Bundle.notZeroOpensSet p : Set ↥(TopCat.of (Bundle.Proj p.plusOne))) := by
  rintro w ⟨z, rfl⟩
  exact (Bundle.projIncl_mem_notZeroSet p z).2

/-- **Step three of the Thom bridge.**  Replacing the punctured projectivisation
by the hyperplane, over the one topological input: that the subspace inclusion is
an isomorphism on cohomology in every degree. -/
theorem bridgeHyperplane (p : Bundle X ι)
    (hsub : ∀ k : ℕ,
      Function.Bijective (pull (subInclusion (range_projIncl_subset_notZero p)) k))
    (n : ℕ) :
    Function.Bijective
      (relPullback (ZMod 2) (𝟙 (TopCat.of (Bundle.Proj p.plusOne)))
        (fun _ hx => range_projIncl_subset_notZero p hx) n).hom :=
  RelativeSupport.relPullback_id_bijective_of_subspace_iso
    (range_projIncl_subset_notZero p) hsub n

/-! ## Discharging the input -/

/-- Both identifications
hold by `rfl`, so the morphism equality is definitional. -/
theorem incl_comp_eq_invFun [CompactSpace X] [T2Space X] (p : Bundle X ι) :
    (cmap (Bundle.projInclHomeoRange p).toHomotopyEquiv.toFun
        ≫ subInclusion (range_projIncl_subset_notZero p))
      = cmap (Bundle.notZeroOpensHomotopyEquivProj p).symm.toFun := rfl

/-- **The named input of `bridgeHyperplane`, discharged.**  The inclusion is a
homotopy equivalence because it is the homotopy inverse composed with a
homeomorphism, so its pullback is bijective in every degree. -/
theorem hyperplane_hsub [CompactSpace X] [T2Space X] (p : Bundle X ι) (k : ℕ) :
    Function.Bijective (pull (subInclusion (range_projIncl_subset_notZero p)) k) := by
  have hcomp : ∀ a, pull (cmap (Bundle.projInclHomeoRange p).toHomotopyEquiv.toFun) k
      (pull (subInclusion (range_projIncl_subset_notZero p)) k a)
      = pull (cmap (Bundle.notZeroOpensHomotopyEquivProj p).symm.toFun) k a := by
    intro a
    rw [← pull_comp]
    exact congrArg (fun f => pull f k a) (incl_comp_eq_invFun p)
  have hhomeo := (pullEquivOfHomeomorph (Bundle.projInclHomeoRange p) k).bijective
  have hinv := (pullEquivOfHomotopyEquiv
    (Bundle.notZeroOpensHomotopyEquivProj p).symm k).bijective
  constructor
  · intro a b hab
    have h1 := congrArg (pull (cmap (Bundle.projInclHomeoRange p).toHomotopyEquiv.toFun) k) hab
    rw [hcomp, hcomp] at h1
    exact hinv.1 h1
  · intro b
    obtain ⟨a, ha⟩ := hinv.2 (pull (cmap (Bundle.projInclHomeoRange p).toHomotopyEquiv.toFun) k b)
    refine ⟨a, hhomeo.1 ?_⟩
    show pull (cmap (Bundle.projInclHomeoRange p).toHomotopyEquiv.toFun) k
        (pull (subInclusion (range_projIncl_subset_notZero p)) k a)
      = pull (cmap (Bundle.projInclHomeoRange p).toHomotopyEquiv.toFun) k b
    rw [hcomp]
    exact ha

end

end K1Injectivity.CharClass
