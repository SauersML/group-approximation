/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import KExclusionFlux.KExclusion.Price.Rate

/-!
# One cheap way against two: the statement

Take the chord from the place `z` at the time `m` to the place `z + Y` at the time `m + L`.
`chordTube z m L Y d` is the set of the clocks that are at most `d` away from it.
`along z m L Y d` has all clocks before the time `m` and from the time `m + L` on, too, so that a
price in this region is the price of the best way that stays in the tube in the meantime.

`Serves a b M x β θ h₁ V` is what the comparison of one cheap way with two needs.  Let `h ≥ h₁`, let
`L` be `M * h / x`, rounded up, and let the chord have a direction in `V`.  Then

* `wide`: the tube has a clock in every unit of time, so a price in it is never infinite;
* `one`: with probability at least `exp (-1.05 * β * h)` a way in the tube from end to end saves
  `M * h`, compared with the typical price;
* `single`: for any two points of the tube of double width the best way from one to the other
  saves `(M - 4) * h` with probability at most `exp (-0.9 * β * h)`;
* `large`: it saves `2.2 * M * h` with probability at most `exp (-1.9 * β * h)`.

So two ways that listen to different clocks are rarer than one.  This is the paragraph "One cheap
path against two" of the page `k-exclusion-is-rough-at-every-density-proof` of this repository,
Section 3.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory

namespace KExclusionFlux.KExclusion.Price

/-- The clocks at a distance of at most `d` from the chord from `(z, m)` to `(z + Y, m + L)`. -/
def chordTube (z : ℤ) (m L : ℕ) (Y : ℤ) (d : ℝ) : Set (ℤ × ℕ) :=
  {e | m ≤ e.2 ∧ e.2 ≤ m + L ∧ |(e.1 : ℝ) - z - Y / L * ((e.2 : ℝ) - m)| ≤ d}

/-- The tube and all clocks outside its time. -/
def along (z : ℤ) (m L : ℕ) (Y : ℤ) (d : ℝ) : Set (ℤ × ℕ) :=
  {e | m ≤ e.2 → e.2 < m + L → |(e.1 : ℝ) - z - Y / L * ((e.2 : ℝ) - m)| ≤ d}

/-- For chords with a direction in `V` the saving `x` per unit of time has the rate `β * x / M`, and
one way that saves `M * h` in the time `M * h / x` is less rare than two. -/
structure Serves (a b M x β θ h₁ : ℝ) (V : Set ℝ) : Prop where
  /-- The tube has a clock in every unit of time.  Without one the price in the tube would be `0` by
  convention, and `one` would say nothing. -/
  wide : ∀ h, h₁ ≤ h → ∀ L : ℕ, L = ⌈M * h / x⌉₊ → 1 ≤ θ * L
  /-- One cheap way along the chord. -/
  one : ∀ h, h₁ ≤ h → ∀ (L : ℕ) (Y : ℤ), L = ⌈M * h / x⌉₊ → (Y : ℝ) / L ∈ V →
    ∀ (z : ℤ) (m : ℕ), Real.exp (-(21 / 20 * (β * h))) ≤
      blockLaw.real {ω | price a b (along z m L Y (θ * L)) ω m L z (z + Y) <
        typical a b L Y - M * h}
  /-- A single cheap way between two points of the tube of double width. -/
  single : ∀ h, h₁ ≤ h → ∀ (L : ℕ) (Y : ℤ), L = ⌈M * h / x⌉₊ → (Y : ℝ) / L ∈ V →
    ∀ (z : ℤ) (m : ℕ), ∀ e ∈ chordTube z m L Y (2 * θ * L),
      ∀ e' ∈ chordTube z m L Y (2 * θ * L), e.2 ≤ e'.2 →
      blockLaw.real {ω | price a b Set.univ ω e.2 (e'.2 - e.2) e.1 e'.1 <
        typical a b (e'.2 - e.2) (e'.1 - e.1) - (M - 4) * h} ≤ Real.exp (-(9 / 10 * (β * h)))
  /-- A way between two points of the tube of double width with a large saving. -/
  large : ∀ h, h₁ ≤ h → ∀ (L : ℕ) (Y : ℤ), L = ⌈M * h / x⌉₊ → (Y : ℝ) / L ∈ V →
    ∀ (z : ℤ) (m : ℕ), ∀ e ∈ chordTube z m L Y (2 * θ * L),
      ∀ e' ∈ chordTube z m L Y (2 * θ * L), e.2 ≤ e'.2 →
      blockLaw.real {ω | price a b Set.univ ω e.2 (e'.2 - e.2) e.1 e'.1 <
        typical a b (e'.2 - e.2) (e'.1 - e.1) - 11 / 5 * (M * h)} ≤
          Real.exp (-(19 / 10 * (β * h)))

end KExclusionFlux.KExclusion.Price
