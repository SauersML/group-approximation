/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import K1Injectivity.CharClass.CupVanishCover
public import K1Injectivity.CharClass.LerayHirschRel

/-! # The two-set theorem over an ambient open set -/

@[expose] public section

-- Several terms are compared after unfolding the complexes of chains.
set_option backward.isDefEq.respectTransparency.types false

set_option autoImplicit false

namespace K1Injectivity.CharClass

open CategoryTheory TopologicalSpace
open K1Injectivity.CharClass.LH

noncomputable section

variable {X : TopCat.{0}}

/-- **The two-set theorem over an ambient open set.**  If `a` vanishes on `A` and
`b` vanishes on `B`, then `a ⌣ b` vanishes on `A ⊔ B`. -/
theorem pull_cup_eq_zero_of_sup (A B : Opens X) {p q : ℕ} (hpq : 0 < p + q)
    (a : Hmod2 X p) (b : Hmod2 X q)
    (ha : pull (opIncl A) p a = 0) (hb : pull (opIncl B) q b = 0) :
    pull (opIncl (A ⊔ B)) (p + q) (cup a b) = 0 := by
  have hA : A ≤ A ⊔ B := le_sup_left
  have hB : B ≤ A ⊔ B := le_sup_right
  rw [pull_cup]
  refine cup_eq_zero_of_absToSub_eq_zero (opRel A (A ⊔ B)) (opRel B (A ⊔ B))
    (opRel_sup_eq_top A B) hpq _ _ ?_ ?_
  · show pull (opIncl (opRel A (A ⊔ B))) p (pull (opIncl (A ⊔ B)) p a) = 0
    rw [← pull_comp, ← relIso_hom_comp_opIncl A (A ⊔ B) hA, pull_comp, ha, pull_zero]
  · show pull (opIncl (opRel B (A ⊔ B))) q (pull (opIncl (A ⊔ B)) q b) = 0
    rw [← pull_comp, ← relIso_hom_comp_opIncl B (A ⊔ B) hB, pull_comp, hb, pull_zero]

end

end K1Injectivity.CharClass
