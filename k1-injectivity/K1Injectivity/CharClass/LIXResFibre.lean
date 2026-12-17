/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import K1Injectivity.CharClass.CohomologyDegreeZero
public import K1Injectivity.CharClass.LIXThomResReduction
public import K1Injectivity.CharClass.ThomCoordinates
public import K1Injectivity.CharClass.ThomJmNatural

/-! # `hres`: the relative Euler class survives the restriction to the ball -/

@[expose] public section

-- Several terms are compared after unfolding the complexes of chains.
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory TopologicalSpace
open K1Injectivity.STW59
open K1Injectivity.CharClass.LH
open K1Injectivity.Singular

namespace K1Injectivity.CharClass

noncomputable section

set_option linter.unusedSectionVars false

/-! ## 1. Restricting a bundle to a smaller subset of the base -/

namespace Bundle

variable {X : Type} [TopologicalSpace X] {ι : Type} [Fintype ι]

theorem totalInclSub_mem (p : Bundle X ι) {W U : Set X} (h : W ⊆ U)
    (w : Total (p.restrictTo W)) :
    (((⟨((w : ↥W × (ι → ℂ)).1 : X), h (w : ↥W × (ι → ℂ)).1.2⟩ : ↥U),
      (w : ↥W × (ι → ℂ)).2) : ↥U × (ι → ℂ)) ∈ totalSet (p.restrictTo U) :=
  w.2

/-- **The inclusion of one restricted total space in another**, over an inclusion
of subsets of the base.  Only the base point's membership proof changes. -/
def totalInclSub (p : Bundle X ι) {W U : Set X} (h : W ⊆ U) :
    C(Total (p.restrictTo W), Total (p.restrictTo U)) where
  toFun w := ⟨(⟨((w : ↥W × (ι → ℂ)).1 : X), h (w : ↥W × (ι → ℂ)).1.2⟩,
    (w : ↥W × (ι → ℂ)).2), totalInclSub_mem p h w⟩
  continuous_toFun :=
    ((((continuous_subtypeVal.comp
      (continuous_fst.comp continuous_subtypeVal)).subtype_mk _).prodMk
        (continuous_snd.comp continuous_subtypeVal))).subtype_mk _

/-- **It is a map of punctured pairs**, in both directions: the fibre coordinate
is untouched. -/
theorem totalInclSub_mem_puncturedSet_iff (p : Bundle X ι) {W U : Set X} (h : W ⊆ U)
    (w : Total (p.restrictTo W)) :
    ((totalInclSub p h w : Total (p.restrictTo U)) : ↥U × (ι → ℂ))
        ∈ puncturedSet (p.restrictTo U)
      ↔ (w : ↥W × (ι → ℂ)) ∈ puncturedSet (p.restrictTo W) :=
  ⟨fun hw => ⟨w.2, hw.2⟩, fun hw => ⟨totalInclSub_mem p h w, hw.2⟩⟩

end Bundle

section Sub

variable {X : Type} [TopologicalSpace X] {ι : Type} [Fintype ι]

/-- The smaller inclusion, as a map of pairs in the form `relPullback` consumes. -/
theorem totalInclSub_mapsTo (p : Bundle X ι) {W U : Set X} (h : W ⊆ U) :
    ∀ v ∈ ((Subtype.val : Bundle.Total (p.restrictTo W) → ↥W × (ι → ℂ)) ⁻¹'
        Bundle.puncturedSet (p.restrictTo W)),
      (ConcreteCategory.hom (cmap (Bundle.totalInclSub p h))) v
        ∈ ((Subtype.val : Bundle.Total (p.restrictTo U) → ↥U × (ι → ℂ)) ⁻¹'
          Bundle.puncturedSet (p.restrictTo U)) :=
  fun v hv => (Bundle.totalInclSub_mem_puncturedSet_iff p h v).mpr hv

theorem cmap_totalInclSub_comp (p : Bundle X ι) {W U : Set X} (h : W ⊆ U) :
    cmap (Bundle.totalInclSub p h) ≫ cmap (Bundle.totalInclOn p U)
      = cmap (Bundle.totalInclOn p W) := by
  apply TopCat.Hom.ext
  exact ContinuousMap.ext fun _ => rfl

/-- **Restricting the bundle pair to `W` factors through restricting it to `U`.**
This is what lets a nonvanishing detected far down — over a point — be read back
as a nonvanishing over the neighbourhood. -/
theorem relPullback_totalInclOn_sub (p : Bundle X ι) {W U : Set X} (h : W ⊆ U)
    (n : ℕ) :
    relPullback (ZMod 2) (cmap (Bundle.totalInclOn p W)) (totalInclOn_mapsTo p W) n
      = relPullback (ZMod 2) (cmap (Bundle.totalInclOn p U))
          (totalInclOn_mapsTo p U) n
        ≫ relPullback (ZMod 2) (cmap (Bundle.totalInclSub p h))
            (totalInclSub_mapsTo p h) n := by
  rw [← relPullback_comp (ZMod 2) (cmap (Bundle.totalInclSub p h))
    (cmap (Bundle.totalInclOn p U)) (totalInclSub_mapsTo p h) (totalInclOn_mapsTo p U)
    (fun v hv => totalInclOn_mapsTo p U _ (totalInclSub_mapsTo p h v hv)) n]
  exact (relPullback_eq_of_eq (ZMod 2) (cmap_totalInclSub_comp p h) _ n).symm

end Sub

/-! ## 2. The top coefficient survives any restriction -/

variable {ℓ : ℕ} {dd : Fin ℓ → ℕ} {G : baseM dd → Matrix (VIdx dd) (VIdx dd) ℂ}

/-- **The generator of the top coefficient group restricts to a nonzero class.**
It is the unit of degree-zero cohomology, and the unit is nonzero over any
nonempty space. -/
theorem pull_lixTopCoeff_ne_zero {Y : TopCat.{0}} [Nonempty Y] (f : Y ⟶ lixN dd) :
    pull f (2 * lixRank dd - 2 * lixRank dd) (ThomChernDeg.lixTopCoeff dd) ≠ 0 := by
  show pull f (2 * lixRank dd - 2 * lixRank dd)
      (cohCast (show (0 : ℕ) = 2 * lixRank dd - 2 * lixRank dd by omega)
        (one (lixN dd))) ≠ 0
  rw [LH.pull_cohCast, pull_one]
  exact ThomChernDeg.cohCast_ne_zero _ (one_ne_zero_cohZero Y)

/-! ## 3. The nonvanishing, and `hres` -/

set_option maxHeartbeats 1000000 in
/-- **The relative Euler class survives the restriction to the trivialising
ball.**  Equivalently: the Thom class of the mapping-torus bundle pair is not
killed by the restriction to the bundle pair over the neighbourhood of the
section's zero.

The proof follows the class one step further, to the fibre over the zero, where
the base is a point and the Leray–Hirsch coordinates are computable; there the top
coordinate is the unit, which is nonzero. -/
theorem lixRes_lixThomClassTerm_ne_zero (hGc : Continuous G)
    (hGu : ∀ m, IsCornerUnitary (Vmat m) (G m)) :
    (lixRes hGc hGu (2 * lixRank dd)).hom (lixThomClassTerm hGc hGu) ≠ 0 := by
  have hnW : Nonempty ↥({lixZero dd} : Set (↥sphereOne × baseM dd)) :=
    ⟨⟨lixZero dd, rfl⟩⟩
  have hnW' : Nonempty
      (TopCat.of ↥({lixZero dd} : Set (↥sphereOne × baseM dd))) :=
    ⟨⟨lixZero dd, rfl⟩⟩
  have hcW : CompactSpace ↥({lixZero dd} : Set (↥sphereOne × baseM dd)) :=
    isCompact_iff_compactSpace.mp isCompact_singleton
  intro h0
  -- the point lies in the ball
  have hzb : lixZero dd ∈ lixTrivBall hGc hGu := lixZero_mem_lixBaseBall _ _ _
  have hWU : ({lixZero dd} : Set (↥sphereOne × baseM dd)) ⊆ lixTrivBall hGc hGu :=
    Set.singleton_subset_iff.mpr hzb
  -- Leray–Hirsch over the point
  have hrankW : ∀ x : ↥({lixZero dd} : Set (↥sphereOne × baseM dd)),
      (((lixBundle G hGc hGu).restrictTo
        ({lixZero dd} : Set (↥sphereOne × baseM dd))).plusOne).rank x
        = lixRank dd + 1 := fun x => rank_lixBundle_plusOne G hGc hGu _
  have LW : LerayHirschGraded
      (projMapOf (((lixBundle G hGc hGu).restrictTo
        ({lixZero dd} : Set (↥sphereOne × baseM dd))).plusOne))
      (tautEulerOf (((lixBundle G hGc hGu).restrictTo
        ({lixZero dd} : Set (↥sphereOne × baseM dd))).plusOne)) (lixRank dd + 1) :=
    lerayHirschGraded_compact _ (lixRank dd + 1) hrankW
      (Nat.succ_le_succ (Nat.zero_le _))
  -- the coordinates of the restricted class
  have hcoord := thomJmTotal_restrict (lixBundle G hGc hGu)
    ({lixZero dd} : Set (↥sphereOne × baseM dd)) (lixLHplus hGc hGu) LW
    (lixThomClassTerm hGc hGu)
  -- the class is killed over the ball, hence over the point
  have h0' : (relPullback (ZMod 2) (cmap (Bundle.totalInclOn (lixBundle G hGc hGu)
        (lixTrivBall hGc hGu))) (totalInclOn_mapsTo _ _) (2 * lixRank dd)).hom
      (lixThomClassTerm hGc hGu) = 0 := h0
  have hzeroW : (relPullback (ZMod 2) (cmap (Bundle.totalInclOn (lixBundle G hGc hGu)
        ({lixZero dd} : Set (↥sphereOne × baseM dd)))) (totalInclOn_mapsTo _ _)
      (2 * lixRank dd)).hom (lixThomClassTerm hGc hGu) = 0 := by
    rw [relPullback_totalInclOn_sub (lixBundle G hGc hGu) hWU (2 * lixRank dd)]
    simp only [ModuleCat.hom_comp, LinearMap.coe_comp, Function.comp_apply]
    rw [h0', map_zero]
  -- the top coordinate is the unit, restricted
  have htop : ThomChernDeg.thomJmTotal (lixBundle G hGc hGu) (lixLHplus hGc hGu)
        (lixThomClassTerm hGc hGu) (Fin.last (lixRank dd))
      = ThomChernDeg.lixTopCoeff dd := by
    rw [thomJmTotal_lixThomClassTerm hGc hGu]
    exact ThomDeg.thomLift_last _ _
  have hfin := congrFun hcoord (Fin.last (lixRank dd))
  simp only [hzeroW, map_zero, Pi.zero_apply, htop] at hfin
  exact pull_lixTopCoeff_ne_zero
    (inclSubtype ({lixZero dd} : Set (↥sphereOne × baseM dd))) hfin.symm

/-- **`hres`.**  The injectivity `lix_topClass_ne_zero_of_thom` takes, with no
hypothesis beyond `hGc` and `hGu`. -/
theorem injective_lixRes (hGc : Continuous G)
    (hGu : ∀ m, IsCornerUnitary (Vmat m) (G m)) :
    Function.Injective (lixRes hGc hGu (2 * lixRank dd)).hom :=
  ThomChernDeg.injective_lixRes_of_ne_zero hGc hGu
    (lixRes_lixThomClassTerm_ne_zero hGc hGu)

end

end K1Injectivity.CharClass
