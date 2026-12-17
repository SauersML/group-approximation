/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import K1Injectivity.CharClass.SteenrodFourfoldB

/-! # The two composites agree in degree zero -/

@[expose] public section

-- Several terms are compared after unfolding the complexes of chains.
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory
open K1Injectivity.Singular

namespace K1Injectivity
namespace CharClass
namespace Steenrod

noncomputable section

/-- **The two composites agree in degree zero.**  Both take the value
`x ⊗ x ⊗ x ⊗ x` on the only kind of basis element there is. -/
theorem compA_eq_compB_zero (X : TopCat.{0}) : compA X 0 = compB X 0 := by
  apply Finsupp.lhom_ext'
  intro b
  apply LinearMap.ext_ring
  obtain ⟨n, φ⟩ := b
  revert φ
  induction n using Fin.cases with
  | succ i => exact i.elim0
  | zero =>
      intro φ
      show compA X 0 (Finsupp.single
          (⟨0, φ⟩ : Σ m : Fin (0 + 1), stdSimplexTop m.val ⟶ X) (1 : GroupRingZ2))
        = compB X 0 (Finsupp.single
          (⟨0, φ⟩ : Σ m : Fin (0 + 1), stdSimplexTop m.val ⟶ X) (1 : GroupRingZ2))
      rw [compA_zero, compB_zero]

end

end Steenrod
end CharClass
end K1Injectivity
