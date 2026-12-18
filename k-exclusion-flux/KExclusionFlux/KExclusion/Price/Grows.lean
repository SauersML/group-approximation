/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import KExclusionFlux.KExclusion.Price.Contact

/-!
# The variance grows with the distance: statement

This file contains one definition only.  Nothing is proved here.

`flat K p ω 0 N x` is the least price of a way from the place `x` to a flat end at the time `N`.
`VarianceGrows K p` says: if the distance `l` of two places grows by some small number `m`, then the
mean square of the difference of their prices grows by at least `L ^ (-e)`.  This is for all
distances `l` between `L ^ e` and `L`, for each `e > 0` and each large `L`, and at all late times.

It is what the noise from `m` fresh places gives where two families of best ways meet.
`KExclusion/Price/RowsGrow` derives from it that the rows are rough.
-/

@[expose] public section

set_option autoImplicit false

open Filter MeasureTheory

namespace KExclusionFlux.KExclusion.Price

/-- **The variance grows with the distance.** -/
def VarianceGrows (K p : ℝ) : Prop :=
  ∀ e : ℝ, 0 < e → ∀ᶠ L : ℕ in atTop, ∃ m : ℕ, 1 ≤ m ∧ (m : ℝ) ≤ (L : ℝ) ^ e ∧
    ∀ᶠ N : ℕ in atTop, ∀ l : ℕ, (L : ℝ) ^ e ≤ l → l + m ≤ L →
      ∫ ω, (flat K p ω 0 N l - flat K p ω 0 N 0) ^ 2 ∂blockLaw + (L : ℝ) ^ (-e) ≤
        ∫ ω, (flat K p ω 0 N (l + m : ℕ) - flat K p ω 0 N 0) ^ 2 ∂blockLaw

end KExclusionFlux.KExclusion.Price
