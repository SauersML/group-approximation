/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import K1Injectivity.CharClass.SteenrodFourfoldBDecomp

/-! # The characteristic-two cancellation -/

@[expose] public section

-- Several terms are compared after unfolding the complexes of chains.
set_option backward.isDefEq.respectTransparency.types false

namespace K1Injectivity
namespace CharClass
namespace Steenrod

/-- Any module over `ZMod 2` has characteristic two. -/
theorem add_self_zmod2 {M : Type} [AddCommGroup M] [Module (ZMod 2) M] (x : M) :
    x + x = 0 := by
  rw [← two_smul (ZMod 2) x, show (2 : ZMod 2) = 0 from by decide, zero_smul]

/-- **The cancellation.**  If the second family is the first read one step
later, and the first vanishes at `0`, the two sums cancel.

This is the shape the computation produces: the left block of the Leibniz rule
contributes at index `p + 1` exactly what the right block contributes at index
`p`, and contributes nothing at index `0` because there is no boundary to take
in degree zero. -/
theorem sum_shift_cancel {M : Type} [AddCommGroup M] [Module (ZMod 2) M]
    (n : ℕ) (A B : ℕ → M) (h : ∀ p, A (p + 1) = B p) (h0 : A 0 = 0) :
    (∑ p ∈ Finset.range (n + 1), A p) + (∑ p ∈ Finset.range n, B p) = 0 := by
  rw [Finset.sum_range_succ', h0, add_zero,
    Finset.sum_congr rfl (fun p (_ : p ∈ Finset.range n) => h p)]
  exact add_self_zmod2 _

end Steenrod
end CharClass
end K1Injectivity
