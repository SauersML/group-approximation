/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import K1Injectivity.CharClass.EulerLocalChart
public import K1Injectivity.CharClass.EulerLocalNonvanishing
public import K1Injectivity.CharClass.ThomToolkitInstance

/-! # Step C assembled against the local model -/

@[expose] public section

-- Several terms are compared after unfolding the complexes of chains.
set_option backward.isDefEq.respectTransparency.types false

namespace K1Injectivity.CharClass

open CategoryTheory Limits
open K1Injectivity.Singular

noncomputable section

variable {N : Type} [TopologicalSpace N] {twoR : ℕ} {z : N}

/-- One-dimensionality of `H^{2r}(N, N ∖ z)` transported from the local model along
excision and the chart. -/
def rankOneOfIsoChain {rel chart loc : ModuleCat.{0} (ZMod 2)}
    (exc : rel ≅ chart) (chartIso : chart ≅ loc) (locEquiv : loc ≃ₗ[ZMod 2] ZMod 2) :
    rel ≃ₗ[ZMod 2] ZMod 2 :=
  rankOneOfIso (exc ≪≫ chartIso) locEquiv

/-- **Step C, in one application.**  A rank-`r` bundle over `N` whose section has `z` as
its only zero, and which is a local homeomorphism there, has nonzero top mod-2 Chern
class. -/
theorem topChernClass_ne_zero_of_chain (hacyclic : PuncturedAcyclic N twoR z)
    {rel chart loc : ModuleCat.{0} (ZMod 2)}
    (j : rel ⟶ cohomologyZMod2 (TopCat.of N) twoR)
    (i : cohomologyZMod2 (TopCat.of N) twoR
          ⟶ cohomologyZMod2 (TopCat.of ↥({z}ᶜ : Set N)) twoR)
    (hexact : LinearMap.range j.hom = LinearMap.ker i.hom)
    (absEquiv : cohomologyZMod2 (TopCat.of N) twoR ≃ₗ[ZMod 2] ZMod 2)
    (exc : rel ≅ chart) (chartIso : chart ≅ loc) (locEquiv : loc ≃ₗ[ZMod 2] ZMod 2)
    {su : rel} {g : loc} (hsu : (exc ≪≫ chartIso).hom.hom su = g) (hg : g ≠ 0)
    {gamma : cohomologyZMod2 (TopCat.of N) twoR} (hgamma : gamma = j.hom su) :
    gamma ≠ 0 := by
  refine topChernClass_ne_zero hacyclic j i hexact
    (rankOneOfIsoChain exc chartIso locEquiv) absEquiv (exc ≪≫ chartIso).hom
    (su := su) (g := g) hsu hg hgamma

end

end K1Injectivity.CharClass
