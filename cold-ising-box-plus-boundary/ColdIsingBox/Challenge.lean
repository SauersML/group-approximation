/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ColdIsingBox.Defs

/-!
# The cold Ising model in a box with plus boundary mixes in polynomial time

The Ising model in the box `{1, …, L}^d`, `d ≥ 3`, with all spins outside equal to plus, at low
temperature. Each site has a clock of rate one; when it rings the spin is drawn anew from its
conditional law. The statement: from every start the law is within `1/4` of equilibrium in total
variation at all times from `L ^ (c * b)` on.

This is a case of a question of F. Martinelli and F. L. Toninelli, *On the mixing time of the 2D
stochastic Ising model with "plus" boundary conditions at low temperature*, arXiv:0905.3040.

The statement is **not yet proved** in this package, so it is written as a `Prop`; see
`PROGRESS.md`. The number `b` is the
coefficient of the number of unequal pairs, twice the `β` of the usual notation.
-/

@[expose] public section

set_option autoImplicit false

namespace ColdIsingBox

/-- **The box with plus outside, worst start.** The statement to be proved for `d ≥ 3`: there are
`b₀` and `c` such that for each `b ≥ b₀` and all large `L`, the mixing time of the Glauber dynamics
in the box of side `L` with plus boundary is at most `L ^ (c * b)`. -/
def PlusBoundaryMixing (d : ℕ) : Prop :=
  ∃ b₀ c : ℝ, ∀ b : ℝ, b₀ ≤ b → ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L →
    ∀ (σ : cube d L → Bool) (t : ℝ), (L : ℝ) ^ (c * b) ≤ t →
      tvDist (lawAt (weight b plus (cube d L)) σ t) (gibbs (weight b plus (cube d L))) ≤ 1 / 4

end ColdIsingBox
