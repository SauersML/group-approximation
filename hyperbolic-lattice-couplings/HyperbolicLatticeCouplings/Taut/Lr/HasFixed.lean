/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Group.Action

/-!
# Fixed points for all actions that preserve a measure

`HasFixedLp K H p` says: whenever the group `K` acts on a space `Y` and preserves a σ-finite
measure, every affine action of `K` on `L ^ p` of `Y` with values in `H` has a fixed point, if its
linear part moves the norms of the values by the action on `Y`. It is used to pass from one group to
another.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory

namespace HyperbolicLatticeCouplings.Lib.Taut.Lr

/-- Every affine action of `K` on `L ^ p`, with values in `H`, whose linear part moves the norms of
the values by an action that preserves the measure has a fixed point. -/
def HasFixedLp (K : Type*) [Group K] (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (p : ENNReal) [Fact (1 ≤ p)] : Prop :=
  ∀ (Y : Type) [MeasurableSpace Y] (n : Measure Y) [SigmaFinite n] [MulAction K Y]
    [MeasurableConstSMul K Y] [SMulInvariantMeasure K Y n] (π : K →* (Lp H p n ≃ₗᵢ[ℝ] Lp H p n))
    (a : K → Lp H p n), (∀ γ f, ∀ᵐ y ∂n, ‖π γ f y‖ = ‖f (γ⁻¹ • y)‖) →
      (∀ γ δ, a (γ * δ) = π γ (a δ) + a γ) → ∃ f : Lp H p n, ∀ γ, π γ f + a γ = f

end HyperbolicLatticeCouplings.Lib.Taut.Lr
