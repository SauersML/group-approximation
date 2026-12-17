/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import K1Injectivity.CharClass.CohomologyLHRingSurj

/-! # `LerayHirschData` from `LerayHirschGraded` -/

@[expose] public section

-- Several terms are compared after unfolding the complexes of chains.
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory

namespace K1Injectivity.CharClass

noncomputable section

namespace LHCast

open LH

variable {X P : TopCat.{0}}

/-- **Leray–Hirsch data from the degreewise statement.**  The projection, the rank
and the class are carried across unchanged; the freeness field is the ring-level
bijectivity, which is the two halves of the bridge. -/
def lerayHirschData_of_graded {π : P ⟶ X} {ξ : Hmod2 P 2} {r : ℕ}
    (L : LerayHirschGraded π ξ r) : LerayHirschData X P where
  proj := π
  rank := r
  taut := ξ
  free := ⟨lhFun_injective L, lhFun_surjective L⟩

@[simp] theorem lerayHirschData_of_graded_proj {π : P ⟶ X} {ξ : Hmod2 P 2} {r : ℕ}
    (L : LerayHirschGraded π ξ r) : (lerayHirschData_of_graded L).proj = π := rfl

@[simp] theorem lerayHirschData_of_graded_rank {π : P ⟶ X} {ξ : Hmod2 P 2} {r : ℕ}
    (L : LerayHirschGraded π ξ r) : (lerayHirschData_of_graded L).rank = r := rfl

@[simp] theorem lerayHirschData_of_graded_taut {π : P ⟶ X} {ξ : Hmod2 P 2} {r : ℕ}
    (L : LerayHirschGraded π ξ r) : (lerayHirschData_of_graded L).taut = ξ := rfl

end LHCast

end

end K1Injectivity.CharClass
