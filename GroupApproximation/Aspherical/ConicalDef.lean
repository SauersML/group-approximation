import Mathlib

/-!
# Conical spaces

A space is *conical* if the monoid `[0, ∞)` acts on it, with a proper function `ρ` to `[0, ∞)` such
that `ρ (c • x) = c * ρ x`, and such that the points of the *core* `ρ = 0` do not move.  See
`Conical.lean` for what this is good for, and `FanCone.lean` for the example we need.
-/

namespace GroupApproximation.Aspherical

open scoped NNReal

/-- **A conical space**, with the core `ρ = 0`. -/
structure IsConical {O : Type*} [TopologicalSpace O] [MulAction ℝ≥0 O] (ρ : O → ℝ≥0) : Prop where
  continuous_act : Continuous fun q : ℝ≥0 × O ↦ q.1 • q.2
  continuous : Continuous ρ
  smul : ∀ (c : ℝ≥0) (x : O), ρ (c • x) = c * ρ x
  fixed : ∀ (c : ℝ≥0) (x : O), ρ x = 0 → c • x = x
  compact : ∀ s : ℝ≥0, IsCompact {x | ρ x ≤ s}

end GroupApproximation.Aspherical
