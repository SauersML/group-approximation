/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import K1Injectivity.CharClass.BundleStabilize

/-! # Complex vector bundles in the projection model, XIII: the block inclusion -/

@[expose] public section

-- Several terms are compared after unfolding the complexes of chains.
set_option backward.isDefEq.respectTransparency.types false

set_option autoImplicit false

namespace K1Injectivity
namespace CharClass

open scoped Matrix
open K1Injectivity.STW59

namespace Bundle

/-! ### Entries of the block isometry -/

section Entries

variable {ι κ ρ : Type} [Fintype ι] [Fintype κ] [DecidableEq ρ]

omit [Fintype ι] [Fintype κ] in
theorem sumInclLeft_apply (eqv : ι ⊕ κ ≃ ρ) (s : ρ) (i : ι) :
    sumInclLeft eqv s i = if s = eqv (Sum.inl i) then (1 : ℂ) else 0 := by
  rw [sumInclLeft, Matrix.submatrix_apply, Matrix.one_apply]
  rfl

end Entries

end Bundle

end CharClass
end K1Injectivity
