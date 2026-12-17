/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import K1Injectivity.CharClass.LIXStepEPunctured
public import K1Injectivity.CharClass.LemmaTwoStepD

/-! # `topClass`: the one object both steps of Lemma 2 speak about -/

@[expose] public section

-- Several terms are compared after unfolding the complexes of chains.
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

namespace K1Injectivity.CharClass

open scoped Matrix
open CategoryTheory Limits
open K1Injectivity.STW59
open K1Injectivity.Singular

set_option linter.unusedSectionVars false

variable {ℓ : ℕ} {dd : Fin ℓ → ℕ}

/-! ## 1. The definition -/

/-- The base `N = S¹ × S⁵ × ∏ⱼ ℂP^{dⱼ}`, as an object of `TopCat`. -/
def lixN (dd : Fin ℓ → ℕ) : TopCat.{0} := TopCat.of (↥sphereOne × baseM dd)

/-- The rank `r = (∑ⱼ dⱼ) + 3` of the mapping torus, which `trace_Vmat` computes. -/
def lixRank (dd : Fin ℓ → ℕ) : ℕ := (∑ j, dd j) + 3

theorem lixTopDegree_eq_two_mul_lixRank (dd : Fin ℓ → ℕ) :
    lixTopDegree dd = 2 * lixRank dd := lixTopDegree_eq_two_mul_rank dd

/-- A family of matrices on `N`. -/
abbrev LixFamily (dd : Fin ℓ → ℕ) : Type :=
  ↥sphereOne × baseM dd → Matrix (VIdx dd ⊕ VIdx dd) (VIdx dd ⊕ VIdx dd) ℂ

abbrev LixChernDeg (dd : Fin ℓ → ℕ) : Type :=
  ∀ P : LixFamily dd, Continuous P → (∀ p, IsStarProjection (P p)) →
    ∀ k : ℕ, Hmod2 (lixN dd) (2 * k)

open Classical in
/-- The mod-2 Chern classes of a family, in the ring, **totally** defined: `0` on families
that are not continuous projection-valued.  The branch condition is not decidable, so the
`dite` runs on `Classical.propDecidable`; that is invisible downstream, since every use
goes through `dite_eq_left`. -/
def lixChernOf (chern : LixChernDeg dd) (P : LixFamily dd) (k : ℕ) : TotalH (lixN dd) :=
  if h : Continuous P ∧ (∀ p, IsStarProjection (P p))
  then TotalH.of (lixN dd) (2 * k) (chern P h.1 h.2 k)
  else 0

/-- **`topClass`.**  The one object both steps of Lemma 2 speak about. -/
def lixTopClass (chern : LixChernDeg dd) (P : LixFamily dd) : TotalH (lixN dd) :=
  lixChernOf chern P (lixRank dd)

/-! ## 2. The identification on a mapping torus -/

variable {G : baseM dd → Matrix (VIdx dd) (VIdx dd) ℂ}

theorem continuous_mappingTorus_lix (hGc : Continuous G) :
    Continuous (mappingTorus Vmat G circHoriz circHeight) :=
  mappingTorus_continuous continuous_Vmat hGc isCircleChart_sphereOne

theorem isStarProjection_mappingTorus_lix (hGu : ∀ m, IsCornerUnitary (Vmat m) (G m))
    (p : ↥sphereOne × baseM dd) :
    IsStarProjection (mappingTorus Vmat G circHoriz circHeight p) :=
  mappingTorus_isStarProjection hGu isCircleChart_sphereOne p

/-- **The branch is always taken on a mapping torus.**  Proof irrelevance does the rest:
the two arguments `chern` takes are `Prop`s, so which proofs are supplied does not
matter. -/
theorem lixChernOf_mappingTorus (chern : LixChernDeg dd) (hGc : Continuous G)
    (hGu : ∀ m, IsCornerUnitary (Vmat m) (G m)) (k : ℕ) :
    lixChernOf chern (mappingTorus Vmat G circHoriz circHeight) k
      = TotalH.of (lixN dd) (2 * k)
        (chern (mappingTorus Vmat G circHoriz circHeight)
          (continuous_mappingTorus_lix hGc) (isStarProjection_mappingTorus_lix hGu) k) := by
  rw [lixChernOf,
    dite_eq_left (And.intro (continuous_mappingTorus_lix hGc)
      (isStarProjection_mappingTorus_lix hGu))]

/-! ## 3. Step C -/

/-- **Step C for `lixTopClass`.** -/
theorem stepC_of_chain (chern : LixChernDeg dd)
    (hchain : ∀ (G : baseM dd → Matrix (VIdx dd) (VIdx dd) ℂ) (hGc : Continuous G)
      (hGu : ∀ m, IsCornerUnitary (Vmat m) (G m)),
      (∀ m, G m *ᵥ Sum.elim (aVec m) 0 = Sum.elim (bVec m) 0) →
      chern (mappingTorus Vmat G circHoriz circHeight)
        (continuous_mappingTorus_lix hGc) (isStarProjection_mappingTorus_lix hGu)
        (lixRank dd) ≠ 0) :
    ∀ G : baseM dd → Matrix (VIdx dd) (VIdx dd) ℂ, Continuous G →
      (∀ m, IsCornerUnitary (Vmat m) (G m)) →
      (∀ m, G m *ᵥ Sum.elim (aVec m) 0 = Sum.elim (bVec m) 0) →
      lixTopClass chern (mappingTorus Vmat G circHoriz circHeight) ≠ 0 := by
  intro G hGc hGu hGe
  rw [lixTopClass, lixChernOf_mappingTorus chern hGc hGu]
  exact ne_zero_of_degree_ne_zero (hchain G hGc hGu hGe)

/-! ## 4. Step D, for the same `topClass` -/

variable {N Y S₁ S₅ : TopCat.{0}}

end K1Injectivity.CharClass
