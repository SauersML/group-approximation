/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FiniteRangeExclusion.Growth.Exact.RingBoxStatement

/-!
# The law of one height difference hardly depends on the asymmetry: statements

The exclusion process with parameter `c` (minima rise at rate `1 + c`, maxima fall at rate `c`)
starts in equilibrium at slope `0`.  One looks at the
height of the site `z` at the time `T` above the height of the site `x` at the start,
`Y = h_T(z) - h_0(x)`.

* `BoxOrder`: if `ψ` is convex, then the mean of `ψ Y` is at least as large for the parameter `c` as
  for the parameter `0`.  This is said for functions that are zero far to the right and linear far
  to the left (`Bowl`, which asks a little less than convexity), in every box.  It is the order
  between the rules (`Falls`) for the two indicators that the first height is at least `r` and the
  second one at least `t`.
* `OneHeight`: let `φ` be zero outside a bounded set, with second differences at most `B`.  Then the
  means of `φ Y` for the asymmetries `c` and `0` differ by at most `B / 4` times the difference of
  the second moments of `Y`.  Because `B / 4` times the square plus or minus `φ` is convex.
* `OneHeightBound`: with `LinePoint` the bound is explicit, and it contains the parameter `0` only.

If the fluctuations have the order `T ^ (1 / 3)`, then for a fixed smooth function of
`(Y - k) / T ^ (1 / 3)` the bound tends to zero like `T ^ (- 1 / 12)`.  So the limit law of one
height, for every fixed asymmetry, is the one of the totally asymmetric process.
-/

@[expose] public section

set_option autoImplicit false

namespace FiniteRangeExclusion.Growth.Exact

/-- `ψ` is convex, zero to the right of `K`, and falls by `S` in two steps to the left of `-K`. -/
structure Bowl (K : ℤ) (S : ℝ) (ψ : ℤ → ℝ) : Prop where
  convex : ∀ y, 0 ≤ ψ y - ψ (y + 1) - ψ (y + 2) + ψ (y + 3)
  right : ∀ y, K ≤ y → ψ y = 0
  left : ∀ y, y ≤ -K → ψ y - ψ (y + 2) = S

/-- **Convex functions of one height difference have larger means for larger `c`.** -/
def BoxOrder : Prop :=
  ∀ ⦃N m : ℕ⦄ ⦃c T : ℝ⦄, 0 < N → 0 ≤ c → 0 ≤ T → ∀ (x z : ℤ) ⦃K : ℤ⦄ ⦃S : ℝ⦄ ⦃ψ : ℤ → ℝ⦄, 0 < S →
    Variance.Mild ψ → Bowl K S ψ → gapMean N m 0 T x z ψ ≤ gapMean N m c T x z ψ

/-- **Second moments decide the law.** -/
def OneHeight : Prop :=
  ∀ ⦃c T : ℝ⦄, 0 ≤ c → 0 ≤ T → ∀ (x z : ℤ) ⦃φ : ℤ → ℝ⦄ ⦃K : ℤ⦄ ⦃B : ℝ⦄, 0 < B →
    (∀ y, K ≤ |y| → φ y = 0) → (∀ y, |φ y - φ (y + 1) - φ (y + 2) + φ (y + 3)| ≤ B) → ∀ k : ℝ,
      |lineMean c T x z φ - lineMean 0 T x z φ| ≤
        B / 4 * (lineMean c T x z (fun u ↦ ((u : ℝ) - k) ^ 2) -
          lineMean 0 T x z (fun u ↦ ((u : ℝ) - k) ^ 2))

/-- **The law of one height difference hardly depends on the asymmetry.**  Here `V` is a bound for
the second moment of `Y` around some number `k`, for the parameter `0`. -/
def OneHeightBound : Prop :=
  ∀ ⦃c T : ℝ⦄, 0 ≤ c → 0 ≤ T → ∀ (x z : ℤ) ⦃φ : ℤ → ℝ⦄ ⦃K : ℤ⦄ ⦃B : ℝ⦄, 0 < B →
    (∀ y, K ≤ |y| → φ y = 0) → (∀ y, |φ y - φ (y + 1) - φ (y + 2) + φ (y + 3)| ≤ B) →
      ∀ ⦃k V : ℝ⦄, lineMean 0 T x z (fun u ↦ ((u : ℝ) - k) ^ 2) ≤ V → ∀ ⦃R : ℕ⦄, 0 < R →
        |lineMean c T x z φ - lineMean 0 T x z φ| ≤
          B / 4 * ((2 * √R + √(4 * c * T / R)) * (2 * √V + (2 * √R + √(4 * c * T / R))))

end FiniteRangeExclusion.Growth.Exact
