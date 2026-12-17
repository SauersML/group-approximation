/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import K1Injectivity.CharClass.CohomologyContractible
public import K1Injectivity.CharClass.MayerVietorisVanishing
public import K1Injectivity.CharClass.ThomKunnethSphere

/-! # The cohomology toolkit, instantiated -/

@[expose] public section

-- Several terms are compared after unfolding the complexes of chains.
set_option backward.isDefEq.respectTransparency.types false

namespace K1Injectivity.CharClass

open CategoryTheory Limits TopologicalSpace
open K1Injectivity.Singular

/-- **The cohomology toolkit of the punctured-product recursion, as a term.** -/
theorem cohomologyToolkit : CohomologyToolkit :=
  ⟨fun Z _ U V hUV m hI hU hV => isZero_cohomology_of_cover' Z U V hUV m hI hU hV,
   fun _ _ _ _ e n h => thomIsZero_of_linearEquiv (pullEquivOfHomeomorph e n).symm h,
   fun _ _ _ _ e n h => thomIsZero_of_linearEquiv (pullEquivOfHomotopyEquiv e n).symm h,
   fun A _ hc n hn => by
     have := hc
     exact cohomology_isZero_of_contractible A n hn⟩

/-- The punctured-product recursion, with the toolkit discharged. -/
theorem puncturedAcyclic_prod {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [T1Space X] [T1Space Y] {dX dY : ℕ} {x₀ : X} {y₀ : Y}
    (kY : KunnethFactor Y dY) (kY' : KunnethFactor ↥({y₀}ᶜ : Set Y) (dY - 1))
    (hX : PuncturedAcyclic X dX x₀) (hY : PuncturedAcyclic Y dY y₀) :
    PuncturedAcyclic (X × Y) (dX + dY) (x₀, y₀) :=
  PuncturedAcyclic.prod cohomologyToolkit kY kY' hX hY

/-- The sphere base case, with the toolkit discharged. -/
theorem puncturedAcyclic_sphere' {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℕ} (hn : 0 < n) (v : Metric.sphere (0 : E) 1)
    (hvanish : ∀ k, n < k →
      IsZero (cohomologyZMod2 (TopCat.of ↥(Metric.sphere (0 : E) 1)) k)) :
    PuncturedAcyclic ↥(Metric.sphere (0 : E) 1) n v :=
  puncturedAcyclic_sphere cohomologyToolkit hn v hvanish

end K1Injectivity.CharClass
