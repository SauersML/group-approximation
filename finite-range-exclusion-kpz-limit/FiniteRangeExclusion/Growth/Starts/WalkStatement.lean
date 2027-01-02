/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.Real.Sqrt

/-!
# Walks with a small drift: statements

A walk has independent steps `1` and `-1`; for the slope `tanh q` a step is `1` with probability
`exp q / (2 * cosh q)`.  The first `n` steps are a list `l` of truth values, `true` for a step up,
and `mean q n F` is the mean of `F l`.  It is a finite sum, defined by looking at the first step.

Heights are measured in units of `ρ`, numbers of steps in units of `ρ ^ 2`, and the slopes are of
the order `1 / ρ`.  On this scale:

* `StaysAbove`: a walk of slope `A + 1` hardly ever falls far below the line of slope `A`.
* `StaysBelow`: a walk whose slope is at most `Q` hardly ever rises far above the line of slope
  `Q + 1`.
* `MovesLittle`: in a short time a walk hardly ever moves far.
* `Hits`: at the end of a short time it is in a given small interval near `0` with a probability that
  is at least a constant times the length of the interval, on the scale of the walk.

The first three are one maximal inequality for products of independent factors.  The last one is an
elementary bound for binomial coefficients near the middle.  They are proved in `Walk.lean` and
`Hit.lean`.  They serve to hold a corner, which is a pair of such walks, close to a given height
function.
-/

@[expose] public section


set_option autoImplicit false

namespace FiniteRangeExclusion.Growth.Walk

/-- The probability of a step up for the slope `tanh q`.  A step down has probability
`prob (-q)`. -/
noncomputable def prob (q : ℝ) : ℝ :=
  Real.exp q / (2 * Real.cosh q)

/-- The height after the steps `l`; `true` is a step up, `false` a step down. -/
def rise : List Bool → ℤ
  | [] => 0
  | s :: l => (if s then 1 else -1) + rise l

/-- The mean of `F` over the first `n` steps of a walk of slope `tanh q`. -/
noncomputable def mean (q : ℝ) : ℕ → (List Bool → ℝ) → ℝ
  | 0, F => F []
  | n + 1, F =>
    prob q * mean q n (fun l ↦ F (true :: l)) + prob (-q) * mean q n (fun l ↦ F (false :: l))

open Classical in
/-- The probability that the first `n` steps lie in `A`. -/
noncomputable def chance (q : ℝ) (n : ℕ) (A : Set (List Bool)) : ℝ :=
  mean q n fun l ↦ if l ∈ A then 1 else 0

/-- A walk of slope `A + 1` falls below the line of slope `A` by `L` with probability at most
`exp (-L)`. -/
def StaysAbove : Prop :=
  ∀ A : ℝ, 0 ≤ A → ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ ρ ≥ ρ₀, ∀ (n : ℕ) (L : ℝ),
    chance ((A + 1) / ρ) n {l | ∃ x ≤ n, (rise (l.take x) : ℝ) ≤ A * (x : ℕ) / ρ - L * ρ} ≤
      Real.exp (-L)

/-- A walk whose slope is at most `Q` rises above the line of slope `Q + 1` by `L` with probability at
most `exp (-L)`. -/
def StaysBelow : Prop :=
  ∀ (Q q ρ L : ℝ) (n : ℕ), 0 < ρ → |q| ≤ Q →
    chance (q / ρ) n {l | ∃ x ≤ n, (Q + 1) * (x : ℕ) / ρ + L * ρ ≤ (rise (l.take x) : ℝ)} ≤
      Real.exp (-L)

/-- The probability to move by `D` within `n` steps.  The number `γ ≥ 0` is free; for `n` near
`ρ ^ 2 / K` one takes `γ = D * K`. -/
def MovesLittle : Prop :=
  ∀ (Q q ρ D γ : ℝ) (n : ℕ), 0 < ρ → |q| ≤ Q → 0 ≤ γ →
    chance (q / ρ) n {l | ∃ x ≤ n, D * ρ ≤ |(rise (l.take x) : ℝ)|} ≤
      2 * Real.exp (n * ((Q * γ + γ ^ 2 / 2) / ρ ^ 2) - γ * D)

/-- After about `ρ ^ 2 / K` steps the walk is within `η` of `δ` with probability at least a constant
times `η * √K`.  The constant does not depend on anything. -/
def Hits : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ Q M : ℝ, 0 ≤ Q → 0 ≤ M → ∃ K₁ : ℝ, 0 < K₁ ∧ ∀ K ≥ K₁, ∀ η δ : ℝ,
    0 < η → η ≤ 1 / K → |δ| ≤ M / K → ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ ρ ≥ ρ₀, ∀ n : ℕ,
      |(n : ℝ) - ρ ^ 2 / K| ≤ 1 → ∀ q : ℝ, |q| ≤ Q →
        c * η * √K ≤ chance (q / ρ) n {l | |(rise l : ℝ) / ρ - δ| ≤ η}

end FiniteRangeExclusion.Growth.Walk
