/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Set.Card

/-!
# The cold Ising model in a box with plus boundary mixes in polynomial time

The Ising model in the box `{1, …, L}^d`, `d ≥ 3`, with all spins outside equal to plus, at low
temperature. Each site has a clock of rate one; when it rings the spin is drawn anew from its
conditional law. The statement: from every start the law is within `1/4` of equilibrium in total
variation at all times from `L ^ (c * b)` on.

This is a case of a question of F. Martinelli and F. L. Toninelli, *On the mixing time of the 2D
stochastic Ising model with "plus" boundary conditions at low temperature*, arXiv:0905.3040.

The theorem below is **not yet proved** in this package; see `PROGRESS.md`. The number `b` is the
coefficient of the number of unequal pairs, twice the `β` of the usual notation.
-/

@[expose] public section

-- BEGIN SHARED BLOCK (byte-identical in `Challenge.lean` and `Defs.lean`)

set_option autoImplicit false

namespace ColdIsingBox

/-! ### Spins on a finite set of sites

`V` is a finite set of sites, a configuration `σ : V → Bool` gives each site a spin, `true` for plus
and `false` for minus, and `w` gives each configuration a positive weight. -/

section Spins

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The equilibrium: the probability of a configuration is proportional to its weight. -/
noncomputable def gibbs (w : (V → Bool) → ℝ) (σ : V → Bool) : ℝ :=
  w σ / ∑ τ, w τ

/-- The probability that the spin at `v` is plus in equilibrium, given all other spins of `σ`. -/
noncomputable def plusChance (w : (V → Bool) → ℝ) (σ : V → Bool) (v : V) : ℝ :=
  w (Function.update σ v true) / (w (Function.update σ v true) + w (Function.update σ v false))

/-- The generator of the Glauber (heat bath) dynamics. Each site is updated at rate one, and an
update at `v` gives it plus with probability `plusChance w σ v`. -/
noncomputable def glauber (w : (V → Bool) → ℝ) : Matrix (V → Bool) (V → Bool) ℝ :=
  Matrix.of fun σ τ ↦ ∑ v, (if σ v then 1 - plusChance w σ v else plusChance w σ v) *
    ((if Function.update σ v (!σ v) = τ then 1 else 0) - if σ = τ then 1 else 0)

/-- The law of the Glauber dynamics at time `t`, if it starts from the configuration `σ`. -/
noncomputable def lawAt (w : (V → Bool) → ℝ) (σ : V → Bool) (t : ℝ) (τ : V → Bool) : ℝ :=
  NormedSpace.exp (t • glauber w) σ τ

end Spins

/-- Plus everywhere. -/
def plus {V : Type*} (_ : V) : Bool := true

/-- The total variation distance of two laws. -/
noncomputable def tvDist {Ω : Type*} [Fintype Ω] (μ ν : Ω → ℝ) : ℝ :=
  (∑ x, |μ x - ν x|) / 2

/-! ### The Ising model in a finite part of `ℤ^d` -/

/-- The sites of the lattice `ℤ^d`. -/
abbrev Site (d : ℕ) : Type := Fin d → ℤ

/-- The spin at the site `x`: it is given by `σ` in `Λ` and by `η` outside. -/
def spin {d : ℕ} (η : Site d → Bool) (Λ : Finset (Site d)) (σ : Λ → Bool) (x : Site d) : Bool :=
  if h : x ∈ Λ then σ ⟨x, h⟩ else η x

/-- The number of pairs of neighbours `x`, `x + eᵢ` in `ℤ^d` with at least one of the two in `Λ`
and with unequal spins. -/
noncomputable def unequalPairs {d : ℕ} (η : Site d → Bool) (Λ : Finset (Site d)) (σ : Λ → Bool) :
    ℕ :=
  Set.ncard {p : Site d × Fin d | (p.1 ∈ Λ ∨ p.1 + (Pi.single p.2 1 : Site d) ∈ Λ) ∧
    spin η Λ σ p.1 ≠ spin η Λ σ (p.1 + (Pi.single p.2 1 : Site d))}

/-- The weight of a configuration in `Λ`, with the spins `η` outside, at inverse temperature `b`. -/
noncomputable def weight {d : ℕ} (b : ℝ) (η : Site d → Bool) (Λ : Finset (Site d))
    (σ : Λ → Bool) : ℝ :=
  Real.exp (-(b * (unequalPairs η Λ σ : ℝ)))

/-- The box `{1, …, L}^d`. -/
noncomputable def cube (d L : ℕ) : Finset (Site d) :=
  Fintype.piFinset fun _ ↦ Finset.Icc 1 (L : ℤ)

-- END SHARED BLOCK

/-- **The box with plus outside, worst start.** For `d ≥ 3` there are `b₀` and `c` such that for
each `b ≥ b₀` and all large `L`, the mixing time of the Glauber dynamics in the box of side `L`
with plus boundary is at most `L ^ (c * b)`. -/
theorem plus_boundary_mixing (d : ℕ) (hd : 3 ≤ d) :
    ∃ b₀ c : ℝ, ∀ b : ℝ, b₀ ≤ b → ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L →
      ∀ (σ : cube d L → Bool) (t : ℝ), (L : ℝ) ^ (c * b) ≤ t →
        tvDist (lawAt (weight b plus (cube d L)) σ t) (gibbs (weight b plus (cube d L))) ≤
          1 / 4 := by
  sorry

end ColdIsingBox
