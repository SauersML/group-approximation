import Mathlib.Analysis.SpecialFunctions.Pow.Real
import GroupApproximation.Growth.Frame.Defs

/-!
# The variance of the height of an exclusion process: statements

`boxRule N m 0 0 (1 + c) c 0` is the exclusion process in the box of size `N`, seen as a growing
front: local minima rise at rate `1 + c`, local maxima fall at rate `c`.  It starts in equilibrium at
slope `0` (density `1/2`): the steps are independent and fair.  `spread N m c T k` is the mean of
`(X - k) ^ 2`, where `X` is the height at the site `0` at time `T`, for the start with height `0`
there.

* `VarianceBound`: `spread N m c T (T / 2) ≤ (1 + 2 * c) * C * T ^ (2 / 3)` for `T ≥ 1` in all large
  boxes.  The order is due to M. Balázs and T. Seppäläinen, *Order of current variance and
  diffusivity in the asymmetric simple exclusion process*, Ann. of Math. 171 (2010), Corollary 2.3:
  on the line, for all large times, with constants for fixed rates and a fixed density.  At density
  `1/2` the characteristic speed is `0`.  Here the bound is for large boxes and all `T ≥ 1`, and the
  dependence on the rates is written out as the factor `1 + 2 * c`.  The proof is a different one: it
  uses exact exponential moments for starts with a corner, and no second class particles.
* `Comparison`: the step from `c = 0` to all `c`.  It has the factor `1 + 2 * c` and no other
  constant, and it holds in every box, for every time and every number `k`.
* `GrowthBound`: the case `c = 0`, in which heights only rise.
* `SizeBound`: what follows for `boxSize`, the mean of `|X - T / 2|`.

No theorem of the literature is a hypothesis.  The proofs are in the other files of this folder.
-/

set_option autoImplicit false

namespace GroupApproximation.Growth.Variance

/-- The mean of `(X - k) ^ 2`, where `X` is the height at the site `0` at time `T`, for the exclusion
process with rates `1 + c` and `c` in the box of size `N`, started in equilibrium at height `0`. -/
noncomputable def spread (N m : ℕ) (c T k : ℝ) : ℝ :=
  cornerMean N 0 0 ((boxRule N m 0 0 (1 + c) c 0).semi T fun h ↦ (((h 0 : ℤ) : ℝ) - k) ^ 2)

/-- **From `c = 0` to every `c`.** -/
def Comparison : Prop :=
  ∀ (N m : ℕ) (c T k : ℝ), 0 < N → 0 ≤ c → 0 ≤ T →
    spread N m c T k ≤ (1 + 2 * c) * spread N m 0 T k

/-- **The case in which heights only rise.**  The size of the box from which on the bound holds
depends on the time only. -/
def GrowthBound : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ T : ℝ, 1 ≤ T → ∃ N₀ : ℕ, 0 < N₀ ∧ ∀ N m : ℕ, N₀ ≤ N →
    spread N m 0 T (T / 2) ≤ C * T ^ (2 / 3 : ℝ)

/-- **The variance of the height at the origin is at most of the order `T ^ (2 / 3)`.** -/
def VarianceBound : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ T : ℝ, 1 ≤ T → ∃ N₀ : ℕ, 0 < N₀ ∧ ∀ N m : ℕ, N₀ ≤ N → ∀ c : ℝ, 0 ≤ c →
    spread N m c T (T / 2) ≤ (1 + 2 * c) * C * T ^ (2 / 3 : ℝ)

/-- **The size of the fluctuations is at most of the order `T ^ (1 / 3)`.** -/
def SizeBound : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ T : ℝ, 1 ≤ T → ∃ N₀ : ℕ, 0 < N₀ ∧ ∀ N m : ℕ, N₀ ≤ N → ∀ c : ℝ, 0 ≤ c →
    boxSize N (boxRule N m 0 0 (1 + c) c 0) T ≤ √(1 + 2 * c) * C * T ^ (1 / 3 : ℝ)

/-- The two steps give the result. -/
theorem varianceBound_of (h₁ : Comparison) (h₂ : GrowthBound) : VarianceBound := by
  obtain ⟨C, hC0, hC⟩ := h₂
  refine ⟨C, hC0, fun T hT ↦ ?_⟩
  obtain ⟨N₀, h0, hN₀⟩ := hC T hT
  refine ⟨N₀, h0, fun N m hN c hc ↦ ?_⟩
  calc spread N m c T (T / 2) ≤ (1 + 2 * c) * spread N m 0 T (T / 2) :=
        h₁ N m c T (T / 2) (h0.trans_le hN) hc (zero_le_one.trans hT)
    _ ≤ (1 + 2 * c) * (C * T ^ (2 / 3 : ℝ)) :=
        mul_le_mul_of_nonneg_left (hN₀ N m hN) (by linarith)
    _ = (1 + 2 * c) * C * T ^ (2 / 3 : ℝ) := by ring

end GroupApproximation.Growth.Variance
