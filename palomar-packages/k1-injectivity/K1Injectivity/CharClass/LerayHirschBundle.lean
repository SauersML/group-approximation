/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import K1Injectivity.CharClass.BundleLocal
public import K1Injectivity.CharClass.CohomologyProductBase
public import K1Injectivity.CharClass.LIXSectionManuscript
public import K1Injectivity.CharClass.LerayHirschUnion

/-! # Leray–Hirsch for a bundle over a compact base -/

@[expose] public section

-- Several terms are compared after unfolding the complexes of chains.
set_option backward.isDefEq.respectTransparency.types false

set_option autoImplicit false

namespace K1Injectivity
namespace CharClass

open CategoryTheory TopologicalSpace

noncomputable section

/-! ## 1. The base of the program has no odd cohomology -/

/-- **The program's base has no odd cohomology.** -/
theorem noOddCohomology_baseY {ℓ : ℕ} (dd : Fin ℓ → ℕ) :
    KnHemi.NoOddCohomology (baseY dd) :=
  KnCP.noOddCohomology_piCP ℓ dd

/-! ## 2. Leray–Hirsch over a trivialising cover -/

namespace LH

variable {X : Type} [TopologicalSpace X] {ι : Type} [Fintype ι] [DecidableEq ι]

/-- A trivialising set of the bundle, as an open set. -/
def trivOpen (p : Bundle X ι) (x₀ : X) : Opens (TopCat.of X) :=
  ⟨Bundle.trivSet p x₀, Bundle.isOpen_trivSet p x₀⟩

variable {P : TopCat.{0}}

/-- **Leray–Hirsch for a bundle over a compact base.**  The trivialising sets cover
and compactness makes the cover finite; the predicate "contained in a trivialising
set" is closed under intersection, which is what the induction on the cover
demands. -/
theorem lerayHirschGraded_of_trivializing_cover [CompactSpace X] [Nonempty X]
    (p : Bundle X ι) (f : P ⟶ TopCat.of X) (ξ : Hmod2 P 2) (r : ℕ)
    (hLH : ∀ (x₀ : X) (W : Opens (TopCat.of X)), LHOver f ξ r (trivOpen p x₀ ⊓ W)) :
    LerayHirschGraded f ξ r := by
  classical
  obtain ⟨s, hs⟩ := Bundle.exists_finite_trivializing_cover p
  refine lerayHirschGraded_of_finite_cover f ξ r
    (fun A => ∃ (x₀ : X) (W : Opens (TopCat.of X)), A = trivOpen p x₀ ⊓ W)
    ?_ ?_ (s.toList.map (fun x₀ => trivOpen p x₀)) ?_ ⊥ ?_ ?_
  · rintro A W ⟨x₀, W', rfl⟩
    exact ⟨x₀, W' ⊓ W, by rw [inf_assoc]⟩
  · rintro A ⟨x₀, W, rfl⟩
    exact hLH x₀ W
  · intro B hB
    obtain ⟨x₀, _, rfl⟩ := List.mem_map.mp hB
    exact ⟨x₀, ⊤, by rw [inf_top_eq]⟩
  · exact ⟨Classical.arbitrary X, ⊥, by rw [inf_bot_eq]⟩
  · refine foldr_sup_eq_top _ _ fun x => ?_
    obtain ⟨t, ht, hxt⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ x))
    exact Or.inr ⟨trivOpen p t,
      List.mem_map.mpr ⟨t, Finset.mem_toList.mpr ht, rfl⟩, hxt⟩

end LH

end

end CharClass
end K1Injectivity
