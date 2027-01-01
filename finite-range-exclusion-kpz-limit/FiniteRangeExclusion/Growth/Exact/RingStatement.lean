/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FiniteRangeExclusion.Growth.Exact.Arcs

/-!
# The fluctuations with parameter `c` against those with parameter `0`: statement

The surface is a closed path on the integers modulo `N`, and every site `x` has the two clocks of
the exclusion process: a minimum rises at rate `1 + c`, a maximum falls at rate `c`.  The path
starts in equilibrium: all closed paths with the height `0` at the site `0` are equally likely.

`spread N c k T x` is the mean of `(h_T(x) - k) ^ 2` for this start, so for
`k = E (h_T(x) - h_0(0))` it is the variance of `h_T(x) - h_0(0)`.

`RingSpread`: this second moment is at least as large for the parameter `c` as for the parameter
`0`, at every site, and the sum of the differences over **all** sites is at most `4 * c * T`, for
every length `N ≥ 7` of the ring.  Both hold for every `k`, so the means of `h_T(x) - h_0(0)` are
the same for all asymmetries.
-/

@[expose] public section

set_option autoImplicit false

open Finset

namespace FiniteRangeExclusion.Growth.Exact

/-- The exclusion process on the integers modulo `N` with parameter `c`. -/
abbrev ringRule (N : ℕ) (c : ℝ) : Rings (ZMod N → ℤ) (ZMod N ⊕ ZMod N) :=
  exclusionOn (fun x ↦ x) c

/-- The closed paths with the height `0` at the site `0`. -/
def Shape (N : ℕ) : Type :=
  {h : ZMod N → ℤ // IsLoop h ∧ h 0 = 0}

noncomputable instance {N : ℕ} [NeZero N] : Fintype (Shape N) :=
  Set.Finite.fintype (finite_loops (0 : ZMod N) 0)

/-- The mean of `(h_T(x) - k) ^ 2`, where the start `h_0` is any closed path with `h_0(0) = 0`, all
equally likely. -/
noncomputable def spread (N : ℕ) [NeZero N] (c k T : ℝ) (x : ZMod N) : ℝ :=
  (∑ s : Shape N, (ringRule N c).semi T (fun h ↦ ((h x : ℝ) - k) ^ 2) s.1) /
    Fintype.card (Shape N)

/-- **Asymmetry `c` against parameter `0`.** -/
def RingSpread : Prop :=
  ∀ (N : ℕ) [NeZero N], 7 ≤ N → ∀ ⦃c T : ℝ⦄, 0 ≤ c → 0 ≤ T → ∀ k : ℝ,
    (∀ x, spread N 0 k T x ≤ spread N c k T x) ∧
      ∑ x, (spread N c k T x - spread N 0 k T x) ≤ 4 * c * T

end FiniteRangeExclusion.Growth.Exact
