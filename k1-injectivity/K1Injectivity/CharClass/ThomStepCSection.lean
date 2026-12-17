/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import K1Injectivity.CharClass.ThomFreeDegreewise
public import K1Injectivity.CharClass.ThomStepCEuler

/-! # The residual of Step C, named exactly -/

@[expose] public section

-- Several terms are compared after unfolding the complexes of chains.
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory Limits
open K1Injectivity.Singular

namespace K1Injectivity.CharClass

noncomputable section

/-! ## 1. The Thom class is nonzero, for free -/

/-- **The Thom class is nonzero.**  `thomEquiv` identifies the relative group of
the pair with the top Leray–Hirsch coefficient group, so a nonzero coefficient
gives a nonzero class.  No topology: this is the linear algebra of
`ThomFreeDegreewise` read backwards. -/
theorem thomClass_ne_zero {R : Type} [CommRing R] {r : ℕ} {M : Fin (r + 1) → Type}
    [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)]
    (g : ∀ i : Fin r, M (Fin.last r) →ₗ[R] M i.castSucc)
    {P : Type} [AddCommGroup P] [Module R P]
    (jm : P →ₗ[R] (∀ i, M i)) (hinj : Function.Injective jm)
    (hrange : LinearMap.range jm = LinearMap.ker (ThomDeg.restrictMap g))
    {x : M (Fin.last r)} (hx : x ≠ 0) :
    (ThomDeg.thomEquiv g jm hinj hrange).symm x ≠ 0 := by
  intro h
  refine hx ?_
  have := congrArg (ThomDeg.thomEquiv g jm hinj hrange) h
  rwa [LinearEquiv.apply_symm_apply, map_zero] at this

/-! ## 2. The residual, named -/

/-- **The residual of Step C.**  The section pullback does not kill the Thom
class.  This is deliberately weaker than injectivity of `sRel`: only the value on
the Thom line is ever used, and only that value is what the local homeomorphism
at the zero controls. -/
def SectionDetectsThom {HrelE rel : ModuleCat.{0} (ZMod 2)}
    (sRel : HrelE ⟶ rel) (u : HrelE) : Prop :=
  sRel.hom u ≠ 0

/-- The relative Euler class is nonzero exactly when the section detects the Thom
class.  This is a restatement, and it is the point: the residual is a property of
the *section*, not of the Thom class or of the excision chain. -/
theorem su_ne_zero_of_section {HrelE rel : ModuleCat.{0} (ZMod 2)}
    (sRel : HrelE ⟶ rel) {u : HrelE} (h : SectionDetectsThom sRel u) :
    sRel.hom u ≠ 0 := h

/-! ## 3. Step C over the named residual -/

variable {N : Type} [TopologicalSpace N] {twoR : ℕ} {z : N}

/-- **Step C over the residual list.** -/
theorem topChernClass_ne_zero_of_section (hacyclic : PuncturedAcyclic N twoR z)
    {rel chart HrelE : ModuleCat.{0} (ZMod 2)} {r : ℕ}
    (j : rel ⟶ cohomologyZMod2 (TopCat.of N) twoR)
    (i : cohomologyZMod2 (TopCat.of N) twoR
          ⟶ cohomologyZMod2 (TopCat.of ↥({z}ᶜ : Set N)) twoR)
    (hexact : LinearMap.range j.hom = LinearMap.ker i.hom)
    (absLine : Nonempty (cohomologyZMod2 (TopCat.of N) twoR ≃ₗ[ZMod 2] ZMod 2))
    (exc : rel ≅ chart)
    (chartIso : chart ≅
      relCohomology (ZMod 2) (TopCat.of (Fin r → ℂ)) (puncturedSet r) (2 * r))
    (sRel : HrelE ⟶ rel) {u : HrelE} (hdetect : SectionDetectsThom sRel u)
    {gamma : cohomologyZMod2 (TopCat.of N) twoR} (hgamma : gamma = j.hom (sRel.hom u)) :
    gamma ≠ 0 :=
  topChernClass_ne_zero_of_su_ne_zero_line hacyclic j i hexact absLine exc chartIso
    (su_ne_zero_of_section sRel hdetect) hgamma

end

end K1Injectivity.CharClass
