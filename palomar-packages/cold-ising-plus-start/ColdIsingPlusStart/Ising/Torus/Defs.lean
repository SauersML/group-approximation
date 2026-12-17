/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import ColdIsingPlusStart.Ising.Frame.Theorems

/-!
# The Ising model on the torus: definitions and statements

The sites are the points of `(ℤ/n)^d`, and each site is a neighbour of the `2 * d` sites next to it.
A configuration gives each site a spin, `true` for plus and `false` for minus.  Its weight is
`exp (-b * k)`, where `k` is the number of pairs of neighbours with unequal spins.  In the Glauber
dynamics each spin is drawn anew at rate one from its conditional law, given the other spins.

* `RandomStart d`: started from all plus or from all minus, with probability `1 / 2` each, the
  dynamics at low temperature is within `ε` of its equilibrium after a time that is a power of
  `n / ε`.  The exponent depends on `d` alone.
* `PlusPhase`: what the proof needs to know about the configurations that are plus with small
  islands: a set `G` that a single flip leaves only through rare configurations, and in which the
  chance of a plus is almost as large as in a small box with plus outside.
* `HasPlusPhase d`: at low temperature there is such a set.

These are definitions of propositions, not theorems.
-/

@[expose] public section

set_option autoImplicit false

open Finset FiniteMarkov

namespace ColdIsing.Torus

noncomputable section

/-! ## 1. The model -/

/-- The sites of the torus. -/
abbrev Site (d n : ℕ) : Type := Fin d → ZMod n

/-- The bond from `e.1` to its neighbour in the direction `e.2`. -/
abbrev Bond (d n : ℕ) : Type := Site d n × Fin d

/-- A spin at each site. -/
abbrev Config (d n : ℕ) : Type := Site d n → Bool

variable {d n : ℕ}

/-- The other end of a bond. -/
def tip (e : Bond d n) : Site d n :=
  e.1 + (Pi.single e.2 1 : Site d n)

/-- The bonds between unequal spins. -/
def unequal [NeZero n] (σ : Config d n) : Finset (Bond d n) :=
  univ.filter fun e ↦ σ e.1 ≠ σ (tip e)

/-- The weight of a configuration at inverse temperature `b`. -/
def weight [NeZero n] (b : ℝ) (σ : Config d n) : ℝ :=
  Real.exp (-(b * ((unequal σ).card : ℝ)))

/-- The equilibrium. -/
def gibbs [NeZero n] (b : ℝ) : Config d n → ℝ :=
  normalized (weight b)

/-- The generator of the Glauber dynamics. -/
def glauber [NeZero n] (b : ℝ) : Matrix (Config d n) (Config d n) ℝ :=
  heatBath (rule (weight b))

/-- The law of the dynamics at time `t`, started from all plus or from all minus, with probability
`1 / 2` each. -/
def lawFromBoth [NeZero n] (b t : ℝ) (τ : Config d n) : ℝ :=
  (semigroup (glauber (d := d) (n := n) b) t (fun _ ↦ true) τ +
    semigroup (glauber (d := d) (n := n) b) t (fun _ ↦ false) τ) / 2

/-- **The theorem on the torus.**  There are `b₁` and an exponent `c` such that the following holds
for each `b ≥ b₁` and all large `n`, and for each `ε` between `exp (-a * n)` and `1`, where `a > 0`
may depend on `b`: started from all plus or from all minus, with probability `1 / 2` each, the
dynamics is within `ε` of its equilibrium at all times `t ≥ (n / ε) ^ c`. -/
def RandomStart (d : ℕ) : Prop :=
  ∃ b₁ c : ℝ, ∀ b ≥ b₁, ∃ a : ℝ, 0 < a ∧ ∃ n₀ : ℕ, ∀ (n : ℕ) [NeZero n], n₀ ≤ n →
    ∀ ε : ℝ, Real.exp (-(a * n)) ≤ ε → ε ≤ 1 → ∀ t : ℝ, ((n : ℝ) / ε) ^ c ≤ t →
      tv (lawFromBoth (d := d) (n := n) b t) (gibbs b) ≤ ε

/-! ## 2. A small box with plus outside -/

/-- The box of the sites of `ℤ^d` with all coordinates between `-r` and `r`. -/
def box (d r : ℕ) : Finset (Contours.Site d) :=
  Fintype.piFinset fun _ ↦ Finset.Icc (-(r : ℤ)) (r : ℤ)

/-- The site in the middle of the box. -/
def centre (d r : ℕ) : box d r :=
  ⟨0, Fintype.mem_piFinset.2 fun i ↦ by
    rw [Pi.zero_apply, Finset.mem_Icc]
    omega⟩

/-- The probability of a plus in the middle of the box, in equilibrium with plus outside. -/
def plusInBox (d r : ℕ) (b : ℝ) : ℝ :=
  mean (Frame.gibbs b (fun _ ↦ true) (box d r)) (spinAt (centre d r))

/-! ## 3. The plus phase -/

/-- All spins changed. -/
def mirror (σ : Config d n) : Config d n :=
  fun v ↦ !σ v

/-- The probability of a set of configurations. -/
def chance [NeZero n] (b : ℝ) (G : Finset (Config d n)) : ℝ :=
  ∑ σ ∈ G, gibbs b σ

/-- The set `G` is a *plus phase*, up to the error `δ`.

* `disjoint`: no configuration of `G` has its mirror image in `G`.
* `apart`: a flip of one spin does not lead from `G` to the mirror image of `G`.
* `rest`: the configurations that are neither in `G` nor in its mirror image are rare.
* `above`: given `G`, the chance of a plus at any site is almost as large as in the middle of the
  box of radius `r` with plus outside. -/
structure PlusPhase [NeZero n] (b : ℝ) (r : ℕ) (δ : ℝ) (G : Finset (Config d n)) : Prop where
  disjoint : ∀ σ ∈ G, mirror σ ∉ G
  apart : ∀ σ ∈ G, ∀ v, mirror (Function.update σ v (!σ v)) ∉ G
  rest : chance b (univ.filter fun σ ↦ σ ∉ G ∧ mirror σ ∉ G) ≤ δ
  above : ∀ v, plusInBox d r b * chance b G ≤ ∑ σ ∈ G, gibbs b σ * spinAt v σ + δ

/-- At low temperature there is a plus phase for each error `δ` between `exp (-a * n)` and `1`, with
a box whose radius is at most a multiple of `log (n / δ)`. -/
def HasPlusPhase (d : ℕ) : Prop :=
  ∃ b₁ C : ℝ, ∀ b ≥ b₁, ∃ a : ℝ, 0 < a ∧ ∃ n₀ : ℕ, ∀ (n : ℕ) [NeZero n], n₀ ≤ n →
    ∀ δ : ℝ, Real.exp (-(a * n)) ≤ δ → δ ≤ 1 → ∃ (r : ℕ) (G : Finset (Config d n)),
      (r : ℝ) ≤ C * Real.log (n / δ) ∧ PlusPhase b r δ G

end

end ColdIsing.Torus
