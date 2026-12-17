/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import K1Injectivity.CharClass.BundleSpace
public import K1Injectivity.CharClass.CohomologyBridge
public import K1Injectivity.CharClass.LIXBundleModel
public import K1Injectivity.CharClass.LemmaTwoStepC
public import K1Injectivity.CharClass.RelativeFunctorial

/-! # The pair `(E, E ∖ 0)` at the real base, and the section as a map of pairs -/

@[expose] public section

-- Several terms are compared after unfolding the complexes of chains.
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

namespace K1Injectivity.CharClass

open scoped Matrix
open CategoryTheory
open K1Injectivity.STW59

set_option linter.unusedSectionVars false

variable {ℓ : ℕ} {dd : Fin ℓ → ℕ} {G : baseM dd → Matrix (VIdx dd) (VIdx dd) ℂ}

/-! ## 1. The pair -/

/-- The total space of the mapping torus, as a `TopCat` object. -/
def lixTotalPair (hGc : Continuous G) (hGu : ∀ m, IsCornerUnitary (Vmat m) (G m)) :
    TopCat.{0} :=
  TopCat.of (Bundle.Total (lixBundle G hGc hGu))

/-- The complement of the zero section, as a subset of the total space. -/
def lixPuncturedInTotal (hGc : Continuous G)
    (hGu : ∀ m, IsCornerUnitary (Vmat m) (G m)) :
    Set (Bundle.Total (lixBundle G hGc hGu)) :=
  (Subtype.val : Bundle.Total (lixBundle G hGc hGu) → _) ⁻¹'
    Bundle.puncturedSet (lixBundle G hGc hGu)

/-! ## 2. The section into the total space -/

/-- **The section, into the total space of the bundle.**  Membership is `lixSection_mem`,
which is `Bundle.totalSet` on the nose. -/
def lixSectionTotal (hGc : Continuous G) (hGu : ∀ m, IsCornerUnitary (Vmat m) (G m))
    (hGe : ∀ m, G m *ᵥ Sum.elim (aVec m) 0 = Sum.elim (bVec m) 0) :
    C(↥sphereOne × baseM dd, Bundle.Total (lixBundle G hGc hGu)) where
  toFun x := ⟨(x, lixSection G x), lixSection_mem hGu x⟩
  continuous_toFun :=
    (continuous_id.prodMk (lixSection_continuous hGc hGu hGe)).subtype_mk _

@[simp] theorem lixSectionTotal_coe (hGc : Continuous G)
    (hGu : ∀ m, IsCornerUnitary (Vmat m) (G m))
    (hGe : ∀ m, G m *ᵥ Sum.elim (aVec m) 0 = Sum.elim (bVec m) 0)
    (x : ↥sphereOne × baseM dd) :
    ((lixSectionTotal hGc hGu hGe x : Bundle.Total (lixBundle G hGc hGu)) :
      (↥sphereOne × baseM dd) × (VIdx dd ⊕ VIdx dd → ℂ)) = (x, lixSection G x) := rfl

/-! ## 3. It is a map of pairs -/

/-- **The section carries the punctured base into the punctured total space.**  Away from
its single zero the section is nonzero, which is the second conjunct of
`Bundle.puncturedSet`; the first is `lixSection_mem`. -/
theorem lixSectionTotal_mapsTo (hGc : Continuous G)
    (hGu : ∀ m, IsCornerUnitary (Vmat m) (G m))
    (hGe : ∀ m, G m *ᵥ Sum.elim (aVec m) 0 = Sum.elim (bVec m) 0) :
    ∀ x ∈ ({lixZero dd}ᶜ : Set (↥sphereOne × baseM dd)),
      (ConcreteCategory.hom (cmap (lixSectionTotal hGc hGu hGe))) x ∈
        lixPuncturedInTotal hGc hGu := by
  intro x hx
  refine ⟨lixSection_mem hGu x, ?_⟩
  intro hzero
  exact hx (by
    have := (lixSection_eq_zero_iff hGe x).mp hzero
    simpa [lixZero] using this)

/-! ## 4. `sRel` -/

/-- The section pulled back on relative
cohomology, from the pair of the bundle to the pair of the base. -/
def lixSRel (hGc : Continuous G) (hGu : ∀ m, IsCornerUnitary (Vmat m) (G m))
    (hGe : ∀ m, G m *ᵥ Sum.elim (aVec m) 0 = Sum.elim (bVec m) 0) (n : ℕ) :
    relCohomology (ZMod 2) (lixTotalPair hGc hGu) (lixPuncturedInTotal hGc hGu) n ⟶
      relCohomology (ZMod 2) (lixN dd)
        ({lixZero dd}ᶜ : Set (↥sphereOne × baseM dd)) n :=
  relPullback (ZMod 2) (cmap (lixSectionTotal hGc hGu hGe))
    (lixSectionTotal_mapsTo hGc hGu hGe) n

end K1Injectivity.CharClass
