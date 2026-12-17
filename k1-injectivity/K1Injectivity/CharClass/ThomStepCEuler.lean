/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import K1Injectivity.CharClass.MayerVietorisElement
public import K1Injectivity.CharClass.ThomStepCLocal

/-! # `hsu` is exactly the nonvanishing of the relative Euler class -/

@[expose] public section

-- Several terms are compared after unfolding the complexes of chains.
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory Limits
open K1Injectivity.Singular

namespace K1Injectivity.CharClass

noncomputable section

variable {N : Type} [TopologicalSpace N] {twoR : ℕ} {z : N}

/-! ## 1. The local model has one nonzero element -/

/-- **The local model is a line, so its only nonzero element is the generator.** -/
theorem eq_localGenerator_of_ne_zero (r : ℕ)
    {a : relCohomology (ZMod 2) (TopCat.of (Fin r → ℂ)) (puncturedSet r) (2 * r)}
    (ha : a ≠ 0) : a = localGenerator r := by
  have hone : ∀ c : ZMod 2, c ≠ 0 → c = 1 := by decide
  have h0 : localEquiv r a ≠ 0 := by
    intro h0
    exact ha (by rw [eq_smul_localGenerator r a, h0, zero_smul])
  calc a = (localEquiv r a) • localGenerator r := eq_smul_localGenerator r a
    _ = (1 : ZMod 2) • localGenerator r := by rw [hone _ h0]
    _ = localGenerator r := one_smul _ _

/-! ## 2. The reduction -/

/-- **`hsu` is exactly `su ≠ 0`.**  The excision and chart isomorphisms compose to
an isomorphism onto a one-dimensional space, so a nonzero class has nowhere to go
but the generator. -/
theorem hsu_of_ne_zero {rel chart : ModuleCat.{0} (ZMod 2)} {r : ℕ}
    (exc : rel ≅ chart)
    (chartIso : chart ≅
      relCohomology (ZMod 2) (TopCat.of (Fin r → ℂ)) (puncturedSet r) (2 * r))
    {su : rel} (hne : su ≠ 0) :
    (exc ≪≫ chartIso).hom.hom su = localGenerator r := by
  refine eq_localGenerator_of_ne_zero r ?_
  intro h
  exact hne (eq_zero_of_iso_hom_eq_zero (exc ≪≫ chartIso) h)

/-! ## 3. Step C over the nonvanishing -/

/-- **Step C with `hsu` replaced by the nonvanishing of the relative Euler class.** -/
theorem topChernClass_ne_zero_of_su_ne_zero (hacyclic : PuncturedAcyclic N twoR z)
    {rel chart : ModuleCat.{0} (ZMod 2)} {r : ℕ}
    (j : rel ⟶ cohomologyZMod2 (TopCat.of N) twoR)
    (i : cohomologyZMod2 (TopCat.of N) twoR
          ⟶ cohomologyZMod2 (TopCat.of ↥({z}ᶜ : Set N)) twoR)
    (hexact : LinearMap.range j.hom = LinearMap.ker i.hom)
    (absEquiv : cohomologyZMod2 (TopCat.of N) twoR ≃ₗ[ZMod 2] ZMod 2)
    (exc : rel ≅ chart)
    (chartIso : chart ≅
      relCohomology (ZMod 2) (TopCat.of (Fin r → ℂ)) (puncturedSet r) (2 * r))
    {su : rel} (hne : su ≠ 0)
    {gamma : cohomologyZMod2 (TopCat.of N) twoR} (hgamma : gamma = j.hom su) :
    gamma ≠ 0 :=
  topChernClass_ne_zero_of_local hacyclic j i hexact absEquiv exc chartIso
    (hsu_of_ne_zero exc chartIso hne) hgamma

/-- The same with the top line as a `Nonempty`, so a consumer holding a
`HasTopLine` need not perform a `Nonempty.some` of its own.

This is **hygiene, not foundations.** It does not make anything choice-free:
the mod-2 cohomology development and the Mathlib beneath it use `Classical.choice`
throughout, and `#print axioms` reports it for every theorem here. What it
removes is a gratuitous `Nonempty.some` in the *consumer's* own code, which is
the consumer's responsibility in a way that Mathlib's use is not. -/
theorem topChernClass_ne_zero_of_su_ne_zero_line (hacyclic : PuncturedAcyclic N twoR z)
    {rel chart : ModuleCat.{0} (ZMod 2)} {r : ℕ}
    (j : rel ⟶ cohomologyZMod2 (TopCat.of N) twoR)
    (i : cohomologyZMod2 (TopCat.of N) twoR
          ⟶ cohomologyZMod2 (TopCat.of ↥({z}ᶜ : Set N)) twoR)
    (hexact : LinearMap.range j.hom = LinearMap.ker i.hom)
    (absLine : Nonempty (cohomologyZMod2 (TopCat.of N) twoR ≃ₗ[ZMod 2] ZMod 2))
    (exc : rel ≅ chart)
    (chartIso : chart ≅
      relCohomology (ZMod 2) (TopCat.of (Fin r → ℂ)) (puncturedSet r) (2 * r))
    {su : rel} (hne : su ≠ 0)
    {gamma : cohomologyZMod2 (TopCat.of N) twoR} (hgamma : gamma = j.hom su) :
    gamma ≠ 0 := by
  obtain ⟨absEquiv⟩ := absLine
  exact topChernClass_ne_zero_of_su_ne_zero hacyclic j i hexact absEquiv exc chartIso
    hne hgamma

end

end K1Injectivity.CharClass
