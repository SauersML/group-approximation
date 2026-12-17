/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import K1Injectivity.CharClass.ThomStepCOdd

/-! # `hinj` from a local restriction, which need only be injective -/

@[expose] public section

-- Several terms are compared after unfolding the complexes of chains.
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory
open K1Injectivity.Singular

namespace K1Injectivity.CharClass

noncomputable section

/-- **A composite that factors through an injective map and an isomorphism is
injective.**  Neither factor of the composite need be invertible. -/
theorem injective_comp_of_square {A B C D : ModuleCat.{0} (ZMod 2)}
    (f : A ⟶ B) (t : B ⟶ D) (res : A ⟶ C) (loc : C ≅ D)
    (hsq : f ≫ t = res ≫ loc.hom) (hres : Function.Injective res.hom) :
    Function.Injective (f ≫ t).hom := by
  intro x y hxy
  rw [hsq] at hxy
  have h1 : loc.hom.hom (res.hom x) = loc.hom.hom (res.hom y) := hxy
  have h2 := congrArg (fun w : D => loc.inv.hom w) h1
  simp only [iso_inv_hom_apply] at h2
  exact hres h2

variable {N : Type} [TopologicalSpace N] {twoR : ℕ} {z : N}

/-- **Step C's odd side, with `hinj` given by a local restriction.**

`res` restricts the bundle pair to a trivialising neighbourhood of the section's
zero and `loc` identifies that with the local model; `hsq` says sectioning then
charting is restricting then trivialising.  Only **injectivity** of `res` is
used; see the header for why that is a connectedness statement about the base
and not an excision. -/
theorem topChernClass_ne_zero_odd_local (hacyclic : PuncturedAcyclic N twoR z)
    {rel chart HrelE HE W HlocE : ModuleCat.{0} (ZMod 2)} {r : ℕ}
    (j : rel ⟶ cohomologyZMod2 (TopCat.of N) twoR)
    (i : cohomologyZMod2 (TopCat.of N) twoR
          ⟶ cohomologyZMod2 (TopCat.of ↥({z}ᶜ : Set N)) twoR)
    (hexact : LinearMap.range j.hom = LinearMap.ker i.hom)
    (absLine : Nonempty (cohomologyZMod2 (TopCat.of N) twoR ≃ₗ[ZMod 2] ZMod 2))
    (exc : rel ≅ chart)
    (chartIso : chart ≅
      relCohomology (ZMod 2) (TopCat.of (Fin r → ℂ)) (puncturedSet r) (2 * r))
    (jE : HrelE ⟶ HE) (sRel : HrelE ⟶ rel)
    (sAbs : HE ⟶ cohomologyZMod2 (TopCat.of N) twoR)
    (piStar : cohomologyZMod2 (TopCat.of N) twoR ⟶ HE)
    (hnat : sRel ≫ j = jE ≫ sAbs)
    (hsection : piStar ≫ sAbs = 𝟙 (cohomologyZMod2 (TopCat.of N) twoR))
    (t : rel ⟶ W) (res : HrelE ⟶ HlocE) (loc : HlocE ≅ W)
    (hsq : sRel ≫ t = res ≫ loc.hom) (hres : Function.Injective res.hom)
    {u : HrelE} (hu : u ≠ 0)
    {gamma : cohomologyZMod2 (TopCat.of N) twoR}
    (hclass : jE.hom u = piStar.hom gamma) :
    gamma ≠ 0 :=
  topChernClass_ne_zero_odd hacyclic j i hexact absLine exc chartIso jE sRel sAbs
    piStar hnat hsection t (injective_comp_of_square sRel t res loc hsq hres) hu hclass

end

end K1Injectivity.CharClass
