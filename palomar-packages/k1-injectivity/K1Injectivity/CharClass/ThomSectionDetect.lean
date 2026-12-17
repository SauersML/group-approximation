/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import K1Injectivity.CharClass.CohomologyKunnethDecomp
public import K1Injectivity.CharClass.RelativeLES
public import K1Injectivity.CharClass.ThomStepCSection

/-! # Closing the section predicate -/

@[expose] public section

-- Several terms are compared after unfolding the complexes of chains.
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory Limits
open K1Injectivity.Singular

namespace K1Injectivity.CharClass

noncomputable section

/-! ## 1. Detecting the class -/

/-- **Any map that detects the relative Euler class closes the predicate.** -/
theorem sectionDetectsThom_of_detect {HrelE rel W : ModuleCat.{0} (ZMod 2)}
    (sRel : HrelE ⟶ rel) (t : rel ⟶ W) {u : HrelE}
    (h : t.hom (sRel.hom u) ≠ 0) : SectionDetectsThom sRel u :=
  ne_zero_of_map_ne_zero t h

/-- **The predicate is injectivity of the chart composite.**

`u ≠ 0` is free, so all that is left is that restricting to the chart and
identifying with the local model does not kill it.  That is the one place the
section's zero has to be nondegenerate, and it is a statement about the section
rather than about the Thom class. -/
theorem sectionDetectsThom_of_injective {HrelE rel W : ModuleCat.{0} (ZMod 2)}
    (sRel : HrelE ⟶ rel) (t : rel ⟶ W)
    (hinj : Function.Injective (sRel ≫ t).hom) {u : HrelE} (hu : u ≠ 0) :
    SectionDetectsThom sRel u := by
  refine sectionDetectsThom_of_detect sRel t ?_
  intro h
  refine hu (hinj ?_)
  rw [map_zero]
  rw [ModuleCat.comp_apply]
  exact h

/-! ## 2. Step C over the chart injectivity -/

variable {N : Type} [TopologicalSpace N] {twoR : ℕ} {z : N}

/-- **Step C, with the odd side resting on one geometric statement.** -/
theorem topChernClass_ne_zero_of_chartInjective (hacyclic : PuncturedAcyclic N twoR z)
    {rel chart HrelE W : ModuleCat.{0} (ZMod 2)} {r : ℕ}
    (j : rel ⟶ cohomologyZMod2 (TopCat.of N) twoR)
    (i : cohomologyZMod2 (TopCat.of N) twoR
          ⟶ cohomologyZMod2 (TopCat.of ↥({z}ᶜ : Set N)) twoR)
    (hexact : LinearMap.range j.hom = LinearMap.ker i.hom)
    (absLine : Nonempty (cohomologyZMod2 (TopCat.of N) twoR ≃ₗ[ZMod 2] ZMod 2))
    (exc : rel ≅ chart)
    (chartIso : chart ≅
      relCohomology (ZMod 2) (TopCat.of (Fin r → ℂ)) (puncturedSet r) (2 * r))
    (sRel : HrelE ⟶ rel) (t : rel ⟶ W)
    (hinj : Function.Injective (sRel ≫ t).hom) {u : HrelE} (hu : u ≠ 0)
    {gamma : cohomologyZMod2 (TopCat.of N) twoR} (hgamma : gamma = j.hom (sRel.hom u)) :
    gamma ≠ 0 :=
  topChernClass_ne_zero_of_section hacyclic j i hexact absLine exc chartIso sRel
    (sectionDetectsThom_of_injective sRel t hinj hu) hgamma

end

end K1Injectivity.CharClass
