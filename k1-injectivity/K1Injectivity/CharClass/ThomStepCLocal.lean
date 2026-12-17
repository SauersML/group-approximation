/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import K1Injectivity.CharClass.EulerLocalAssembly
public import K1Injectivity.CharClass.RelativeLocalModel
public import K1Injectivity.CharClass.ThomEulerNaturality

/-! # Step C, with the local model and the naturality square -/

@[expose] public section

-- Several terms are compared after unfolding the complexes of chains.
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory Limits
open K1Injectivity.Singular

namespace K1Injectivity.CharClass

noncomputable section

variable {N : Type} [TopologicalSpace N] {twoR : ℕ} {z : N}

/-- **The top Chern class does not vanish**, from the behaviour of the section near its zero.
The local model is `H^{2r}(ℂ^r, ℂ^r ∖ 0; F₂)`, its
one-dimensionality is `localEquiv r`, and the generator is nonzero by
`localGenerator_ne_zero r`. -/
theorem topChernClass_ne_zero_of_local (hacyclic : PuncturedAcyclic N twoR z)
    {rel chart : ModuleCat.{0} (ZMod 2)} {r : ℕ}
    (j : rel ⟶ cohomologyZMod2 (TopCat.of N) twoR)
    (i : cohomologyZMod2 (TopCat.of N) twoR
          ⟶ cohomologyZMod2 (TopCat.of ↥({z}ᶜ : Set N)) twoR)
    (hexact : LinearMap.range j.hom = LinearMap.ker i.hom)
    (absEquiv : cohomologyZMod2 (TopCat.of N) twoR ≃ₗ[ZMod 2] ZMod 2)
    (exc : rel ≅ chart)
    (chartIso : chart ≅
      relCohomology (ZMod 2) (TopCat.of (Fin r → ℂ)) (puncturedSet r) (2 * r))
    {su : rel} (hsu : (exc ≪≫ chartIso).hom.hom su = localGenerator r)
    {gamma : cohomologyZMod2 (TopCat.of N) twoR} (hgamma : gamma = j.hom su) :
    gamma ≠ 0 :=
  topChernClass_ne_zero_of_chain hacyclic j i hexact absEquiv exc chartIso
    (localEquiv r) hsu (localGenerator_ne_zero r) hgamma

end

end K1Injectivity.CharClass
