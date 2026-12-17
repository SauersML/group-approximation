import Mathlib.Analysis.SpecialFunctions.Pow.Real
import GroupApproximation.Growth.Rings.Model

/-!
# The variance of the height of an exclusion process: statements

The rule `rule hm (1 + c) c 0` is the exclusion process on a ring of `N` sites, seen as a growing
height function: local minima rise at rate `1 + c`, local maxima fall at rate `c`.  It starts in
equilibrium: every shape has the same probability, so for a large ring neighbouring steps are nearly
independent and fair (density `1/2`).  `spread hm c T k` is the mean of `(X - k) ^ 2`, where `X` is
the change of the height at the origin up to time `T`.

* `VarianceBound`: `spread hm c T (T / 2) ≤ (1 + 2 * c) * C * T ^ (2 / 3)` for `T ≥ 1` on all large
  rings.  This is the upper bound of M. Balázs and T. Seppäläinen, *Order of current variance and
  diffusivity in the asymmetric simple exclusion process*, Ann. of Math. 171 (2010), Corollary 2.3, at
  density `1/2`, where the characteristic speed is `0`.  The proof here is a different one: it uses
  exact exponential moments for starts with a corner, and no second class particles.
* `Comparison`: the step from `c = 0` to all `c`.  It has no constant, and it holds on every ring, for
  every time and every number `k`.
* `GrowthBound`: the case `c = 0`, in which heights only rise.

No theorem of the literature is a hypothesis.  The proofs are in the other files of this folder.
-/

set_option autoImplicit false

namespace GroupApproximation.Growth.Variance

/-- The mean of `(X - k) ^ 2`, where `X` is the change of the height at the origin up to time `T`, for
the exclusion process with rates `1 + c` and `c` that starts from a uniform shape. -/
noncomputable def spread {N m : ℕ} [NeZero N] (hm : m < N) (c T k : ℝ) : ℝ :=
  Height.shapeMean fun h ↦
    (rule hm (1 + c) c 0).semi T (fun g ↦ (((g 0 : ℤ) : ℝ) - ((h 0 : ℤ) : ℝ) - k) ^ 2) h

/-- **From `c = 0` to every `c`.** -/
def Comparison : Prop :=
  ∀ {N m : ℕ} [NeZero N] (hm : m < N) (c T k : ℝ), 0 ≤ c → 0 ≤ T →
    spread hm c T k ≤ (1 + 2 * c) * spread hm 0 T k

/-- **The case in which heights only rise.**  The size of the ring from which on the bound holds
depends on the time only. -/
def GrowthBound : Prop :=
  ∃ C : ℝ, ∀ T : ℝ, 1 ≤ T → ∃ N₀ : ℕ, ∀ {N m : ℕ} [NeZero N] (hm : m < N), N₀ ≤ N → Even N →
    spread hm 0 T (T / 2) ≤ C * T ^ (2 / 3 : ℝ)

/-- **The variance of the height at the origin is at most of the order `T ^ (2 / 3)`.** -/
def VarianceBound : Prop :=
  ∃ C : ℝ, ∀ T : ℝ, 1 ≤ T → ∃ N₀ : ℕ, ∀ {N m : ℕ} [NeZero N] (hm : m < N), N₀ ≤ N → Even N →
    ∀ c : ℝ, 0 ≤ c → spread hm c T (T / 2) ≤ (1 + 2 * c) * C * T ^ (2 / 3 : ℝ)

/-- The two steps give the result. -/
theorem varianceBound_of (h₁ : Comparison) (h₂ : GrowthBound) : VarianceBound := by
  obtain ⟨C, hC⟩ := h₂
  refine ⟨C, fun T hT ↦ ?_⟩
  obtain ⟨N₀, hN₀⟩ := hC T hT
  refine ⟨N₀, fun {N m} _ hm hN hE c hc ↦ ?_⟩
  calc spread hm c T (T / 2) ≤ (1 + 2 * c) * spread hm 0 T (T / 2) :=
        h₁ hm c T (T / 2) hc (zero_le_one.trans hT)
    _ ≤ (1 + 2 * c) * (C * T ^ (2 / 3 : ℝ)) :=
        mul_le_mul_of_nonneg_left (hN₀ hm hN hE) (by linarith)
    _ = (1 + 2 * c) * C * T ^ (2 / 3 : ℝ) := by ring

end GroupApproximation.Growth.Variance
