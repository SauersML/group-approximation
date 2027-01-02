/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FiniteRangeExclusion.Growth.Law.CornerStatement
public import FiniteRangeExclusion.Growth.Law.StartCurve

/-!
# Corner starts are tight: statement

The start is a corner with the slopes `a / ρ` and `b / ρ`, summed over all heights.  The total mass
is infinite.  It is infinite on one side only, and there one looks only at the starts for which one
of finitely many heights is not far out.

`StartsControlled`: all these starts but a part of mass `ε * ρ` lie in one compact set of rescaled
starts.
-/

@[expose] public section


set_option autoImplicit false

namespace FiniteRangeExclusion.Growth.Law

/-- One of the heights at the sites `site x` is not further out than `K` on the side where the
weight of a corner with the slopes `a` and `b` grows. -/
def Reaches {S : Type} (a b K : ℝ) (site : S → ℤ) (h : Front) : Prop :=
  if b < a then ∃ x, -K ≤ (h (site x) : ℝ) else ∃ x, (h (site x) : ℝ) ≤ K

/-- The starts that count and that are not in the compact set. -/
def Stray {S : Type} (a b K A : ℝ) (δ : ℕ → ℝ) (y : S → ℝ) (ρ : ℝ) : Set Front :=
  {h | Reaches a b (K * ρ) (place y ρ) h ∧ curve ρ h ∉ Controlled A δ}

/-- **Corner starts are tight.** -/
def StartsControlled : Prop :=
  ∀ (a b K : ℝ) ⦃S : Type⦄ [Fintype S] (y : S → ℝ), a ≠ b → ∀ ε > 0,
    ∃ (A : ℝ) (δ : ℕ → ℝ), (∀ k, 0 < δ k) ∧ ∀ (ρ : ℝ) (N : ℕ), 1 ≤ ρ →
      (∑ x, |y x| + 1) * ρ ^ 2 ≤ N →
        Summable ((Stray a b K A δ y ρ).indicator (boxWeight N (a / ρ) (b / ρ))) ∧
          ∑' h, (Stray a b K A δ y ρ).indicator (boxWeight N (a / ρ) (b / ρ)) h ≤ ε * ρ

end FiniteRangeExclusion.Growth.Law
