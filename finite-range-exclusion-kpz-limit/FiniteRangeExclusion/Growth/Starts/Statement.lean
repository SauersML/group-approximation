/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FiniteRangeExclusion.Growth.Law.CornerStatement

/-!
# A corner that stands for a given start: statement

Corners are starts with independent steps, of one slope on the left and of another one on the right.
A given start of linear growth is no corner.  But among all corners there are some that lie above
it and are close to it on a long interval, and some that lie below it and are close to it.  They can
be picked out by a weight that is a Lipschitz function with compact support of finitely many heights
of the corner (`Encloses`).  The weight has a total mass of the order `ρ`, the order of the number
of heights in an interval of length `ρ`, and all but a small part of it is on corners that do what
they should (`StandsFor`).

Since a growing front keeps the order of two starts, this carries statements about corners over to
every start.  No limit of the corners is used.
-/

@[expose] public section


set_option autoImplicit false

open Filter
open scoped NNReal

namespace FiniteRangeExclusion.Growth.Starts

open Law

/-- The sign that belongs to a truth value. -/
def sgn (s : Bool) : ℝ :=
  if s = true then 1 else -1

/-- On the scale `ρ` the start `h` is within `δ` of `f` up to the distance `B`, and it has linear
growth with the constant `A`. -/
structure IsNear (A δ B ρ : ℝ) (f : ℝ → ℝ) (h : Front) : Prop where
  near : ∀ x : ℤ, |(x : ℝ)| ≤ B * ρ ^ 2 → |(h x : ℝ) / ρ - f (x / ρ ^ 2)| ≤ δ
  growth : ∀ x : ℤ, |(h x : ℝ)| ≤ A * ρ * (1 + |(x : ℝ)| / ρ ^ 2)

/-- The front `V` stands for the start `h`: in the box of size `N` it lies above `h` (for `true`) or
below `h` (for `false`), it is within `d` of `h` up to the distance `B`, and it has linear growth
with the constant `A'`. -/
structure StandsFor (s : Bool) (N : ℕ) (A' d B ρ : ℝ) (h V : Front) : Prop where
  order : ∀ x : ℤ, |x| ≤ N → sgn s * h x ≤ sgn s * V x
  near : ∀ x : ℤ, |(x : ℝ)| ≤ B * ρ ^ 2 → |(V x : ℝ) - h x| ≤ d * ρ
  growth : ∀ x : ℤ, |(V x : ℝ)| ≤ A' * ρ * (1 + |(x : ℝ)| / ρ ^ 2)

/-- **A given start can be enclosed by corners.**  The growth constant `A'` of the corners depends
on that of the start only.  The weight `g` depends on the limit `f` of the start and on the
precision, but neither on the start itself nor on the scale.  It may depend on further places `y`;
this makes room for functions of the front at later times. -/
def Encloses : Prop :=
  ∀ A : ℝ, 0 ≤ A → ∃ A' : ℝ, ∀ f : ℝ → ℝ, Continuous f → (∀ x, |f x| ≤ A * (1 + |x|)) →
    ∀ (s : Bool) (d B e : ℝ), 0 < d → 0 < e → ∀ ⦃S : Type⦄ [Fintype S] (y : S → ℝ),
      ∃ (S' : Type) (_ : Fintype S') (_ : Nonempty S') (y' : S' → ℝ) (g : (S' ⊕ S → ℝ) → ℝ)
        (δ B' p : ℝ), (∃ L : ℝ≥0, LipschitzWith L g) ∧ HasCompactSupport g ∧ (∀ z, 0 ≤ g z) ∧
          0 < δ ∧ 0 < p ∧ ∀ᶠ ρ : ℝ in atTop, ∀ᶠ N : ℕ in atTop, ∀ h : Front, IsNear A δ B' ρ f h →
            let w := boxWeight N (-(sgn s * (A + 1)) / ρ) (sgn s * (A + 1) / ρ)
            let G := onFront (place (Sum.elim y' y) ρ) ρ 0 g
            (Summable fun V ↦ w V * G V) ∧ p * ρ ≤ ∑' V, w V * G V ∧
              open Classical in
              ∑' V, w V * (G V * if StandsFor s N A' d B ρ h V then 0 else 1) ≤
                e * ∑' V, w V * G V

end FiniteRangeExclusion.Growth.Starts
