/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FiniteRangeExclusion.Growth.Exact.RingStatement

/-!
# The fluctuations at one site for all asymmetries: statement

`RingPoint`: for a closed path of length `N ≥ 7` that starts in equilibrium, the standard deviation
of `h_T(x)` around any number `k` for the parameter `c` is at least that for the parameter `0`, and
at most that for the parameter `0` plus `2 * √R + √(4 * c * T / R)`, for every whole number `R` up
to the length of the ring.  With `R` close to `√(c * T)` this is a constant times
`(c * T) ^ (1 / 4)`.

On long rings, and at sites up to the order `T ^ (2 / 3)`, the fluctuations themselves have the
order `T ^ (1 / 3)`; this is not proved here.  So to leading order they are the same for all
asymmetries that are fixed, or grow more slowly than `T ^ (1 / 3)`.
-/

@[expose] public section

set_option autoImplicit false

namespace FiniteRangeExclusion.Growth.Exact

/-- **The fluctuations at one site hardly depend on the asymmetry.** -/
def RingPoint : Prop :=
  ∀ (N : ℕ) [NeZero N], 7 ≤ N → ∀ ⦃c T : ℝ⦄, 0 ≤ c → 0 ≤ T → ∀ (k : ℝ) (x : ZMod N) (R : ℕ),
    0 < R → R ≤ N →
      √(spread N 0 k T x) ≤ √(spread N c k T x) ∧
        √(spread N c k T x) ≤ √(spread N 0 k T x) + 2 * √R + √(4 * c * T / R)

end FiniteRangeExclusion.Growth.Exact
