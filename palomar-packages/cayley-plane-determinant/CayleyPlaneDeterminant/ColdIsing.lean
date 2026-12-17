/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Set.Card
public import Mathlib.Data.ZMod.Defs

/-!
# The Ising model at low temperature: polynomial bounds for the Glauber dynamics

Each site of a finite set carries a spin, plus or minus. In the Glauber dynamics each site has a
clock that rings at rate one; when it rings, the spin there is drawn anew from its conditional law
given all other spins. At low temperature this can be very slow: large regions of plus and of minus
block each other.

* `torus_random_start`: on the torus `(ℤ/n)^d`, started from all plus or from all minus with
  probability `1/2` each, the dynamics is within `ε` of its equilibrium after a time that is a power
  of `n / ε`. The exponent depends on the dimension only.
* `plus_start`: in the box of side `L` with plus outside, started from all plus, the dynamics is
  close to its equilibrium after a time that is a power of `L`. The exponent depends on the
  dimension and on the accuracy, and not on the temperature.
* `flat_interface`: in dimension three, with minus outside below a level and plus outside above it,
  the equilibrium satisfies a weak Poincaré inequality with a constant that is a power of `L`. Here
  the exponent grows with `b`.

## The question

R. Gheissari and A. Sinclair, *Low-temperature Ising dynamics with random initializations*,
arXiv:2106.11296v4 (22 December 2024), study the torus with `N` sites, started from all plus or all
minus, with probability `1/2` each. Their Theorem 1.1 bounds the mixing time from this start by
`N ^ (1 + o(1))` for `d = 2` and by `N ^ O((log N) ^ (d - 1))` for `d ≥ 3`, at every temperature
below the critical one. Section 1.4 lists open problems, and the first one is:

> The most immediate such extension is of course improving the quasi-polynomial bounds of
> Theorem 1.1 in d≥3 to polynomial, or even N^{1+o(1)} bounds.

`torus_random_start` is the answer "polynomial" for low temperatures, that is for large `b`. The
question for all temperatures below the critical one stays open, and so does `N ^ (1 + o(1))`. A
bound of this kind was stated in the first version of the paper and replaced in the second.

T. Helmuth, W. Perkins and G. Regts, *Algorithmic Pirogov-Sinai theory*, arXiv:1806.11548v4
(16 June 2023), section 7.3, consider the algorithm that picks a ground state at random and runs the
Glauber dynamics from it, and write:

> Open Problem. Prove that the above algorithm is an efficient sampling algorithm for the Potts
> model below the critical temperature or the hard-core model at sufficiently high fugacity.

`torus_random_start` is about one case, the Potts model with two spins, which is the Ising model, on
the torus and at low temperature. The other cases stay open.

## What is known

In dimension two more is known for the box. S. Ganguly and R. Gheissari, *Polynomial mixing for 2D
Ising with plus boundary conditions*, arXiv:2611.31180, prove in Lemma 3.9 a polynomial bound from
the start from all plus for every domain and at every temperature below the critical one, and in
Theorem 1.1 one from the worst start in a square. The plan of the proof of `plus_start` is the one
of their Lemma 3.9: the box grows by one site at a time, and each step uses a weak Poincaré
inequality. The comparison of the torus with a small box around each site is due to Gheissari and
Sinclair.

There are other algorithms that sample this model in polynomial time at low temperature, for example
the one of Helmuth, Perkins and Regts. All theorems here are only about the dynamics that updates
one spin at a time.

## Vocabulary

`Finset`, `Matrix`, `NormedSpace.exp`, `Set.ncard` and `ZMod` are Mathlib's. The weight, the
equilibrium and the dynamics are those of section 2 of the paper of Gheissari and Sinclair: the
weight is `exp (-b * k)`, where `k` is the number of pairs of neighbours with unequal spins, and
time is continuous. The number `b` is twice the `β` of papers in which the weight is
`exp (β * ∑ σ u * σ v)` with spins `1` and `-1`. The boundary condition of `flat_interface` is the
one of R. L. Dobrushin (1972). Weak Poincaré inequalities are due to M. Röckner and F.-Y. Wang
(2001); theirs hold for every error `r > 0`, with a constant that depends on `r`, and here there is
one fixed error.

## Scope, mismatches and limitations

* All theorems hold at low temperature only, that is for large `b`, and not up to the critical
  temperature. In `plus_start` the bound for `b` is explicit.
* Time is continuous here, with one update per site and unit of time on average. Theorem 1.1 of
  Gheissari and Sinclair counts single updates, which gives a further factor of about the number of
  sites. The theorems are not about a fixed number of updates.
* `torus_random_start` does not cover errors `ε` below `exp (-a * n)`, where `a` may depend on `b`.
* `torus_random_start` and `plus_start` are about particular starts. The mixing time is about the
  worst start, and no theorem here says anything about it.
* `flat_interface` has the error term `L ^ (-60) * (M - m) ^ 2`. So it is not a lower bound for the
  spectral gap, and it gives fast convergence only for a start whose density with respect to the
  equilibrium is far below `L ^ 30`.
* `n₀` and `L₀` may depend on all numbers that stand before them, and no value is given for them.
* The permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.
* No human expert has reviewed this work; see `README.md` and `formalization.yaml` for how it was
  made.
-/

@[expose] public section


set_option autoImplicit false

namespace ColdIsingPlusStart

/-! ### Spins on a finite set of sites

`V` is a finite set of sites, a configuration `σ : V → Bool` gives each site a spin, `true` for plus
and `false` for minus, and `w` gives each configuration a positive weight. -/

section Spins

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The equilibrium: the probability of a configuration is proportional to its weight. -/
noncomputable def gibbs (w : (V → Bool) → ℝ) (σ : V → Bool) : ℝ :=
  w σ / ∑ τ, w τ

/-- One update at the site `v`: the entry at `σ`, `τ` is the probability to go from `σ` to `τ`, if
the spin at `v` is drawn from its conditional law in equilibrium, given the other spins of `σ`. -/
noncomputable def resample (w : (V → Bool) → ℝ) (v : V) : Matrix (V → Bool) (V → Bool) ℝ :=
  Matrix.of fun σ τ ↦ if ∀ u, u ≠ v → τ u = σ u then
    w τ / (w (Function.update σ v true) + w (Function.update σ v false)) else 0

/-- The generator of the Glauber dynamics: each site is updated at rate one. -/
noncomputable def glauber (w : (V → Bool) → ℝ) : Matrix (V → Bool) (V → Bool) ℝ :=
  ∑ v, (resample w v - 1)

/-- The law of the Glauber dynamics at time `t`, if it starts from the configuration `σ`. -/
noncomputable def lawAt (w : (V → Bool) → ℝ) (σ : V → Bool) (t : ℝ) (τ : V → Bool) : ℝ :=
  NormedSpace.exp (t • glauber w) σ τ

end Spins

/-- Plus everywhere. -/
def plus {V : Type*} (_ : V) : Bool := true

/-- Minus everywhere. -/
def minus {V : Type*} (_ : V) : Bool := false

/-! ### Laws on a finite set -/

/-- The total variation distance of two laws. -/
noncomputable def tvDist {Ω : Type*} [Fintype Ω] (μ ν : Ω → ℝ) : ℝ :=
  (∑ x, |μ x - ν x|) / 2

/-- The variance of `f` under the law `μ`. -/
noncomputable def variance {Ω : Type*} [Fintype Ω] (μ f : Ω → ℝ) : ℝ :=
  ∑ x, μ x * (f x - ∑ y, μ y * f y) ^ 2

/-- The energy (Dirichlet form) of `f` for the law `μ` and the generator `Q`. -/
noncomputable def energy {Ω : Type*} [Fintype Ω] (μ : Ω → ℝ) (Q : Matrix Ω Ω ℝ) (f : Ω → ℝ) : ℝ :=
  (∑ x, ∑ y, μ x * Q x y * (f x - f y) ^ 2) / 2

/-! ### The Ising model on the torus -/

/-- The sites of the torus `(ℤ/n)^d`. -/
abbrev TorusSite (d n : ℕ) : Type := Fin d → ZMod n

/-- The number of pairs of neighbours `x`, `x + eᵢ` on the torus with unequal spins. For `n ≥ 3`
each pair is counted once. -/
def torusUnequalPairs {d n : ℕ} [NeZero n] (σ : TorusSite d n → Bool) : ℕ :=
  (Finset.univ.filter fun e : TorusSite d n × Fin d ↦
    σ e.1 ≠ σ (e.1 + (Pi.single e.2 1 : TorusSite d n))).card

/-- The weight of a configuration on the torus at inverse temperature `b`. -/
noncomputable def torusWeight {d n : ℕ} [NeZero n] (b : ℝ) (σ : TorusSite d n → Bool) : ℝ :=
  Real.exp (-(b * (torusUnequalPairs σ : ℝ)))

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

/-- The box in `ℤ^3` of the sites `x` with `-p ≤ x 0 < q` and with `x 1` and `x 2` in
`{1, …, L}`. The coordinate `x 0` is the height. -/
noncomputable def tower (L p q : ℕ) : Finset (Site 3) :=
  Fintype.piFinset fun i ↦ if i = 0 then Finset.Ico (-(p : ℤ)) (q : ℤ) else Finset.Icc 1 (L : ℤ)

/-- The flat boundary condition: minus at the heights below `0`, plus from `0` on. -/
def flat (x : Site 3) : Bool :=
  if 0 ≤ x 0 then true else false


/-- **The torus, started from all plus or all minus.** Let `d ≥ 2`. There are `b₁` and an exponent
`c` such that the following holds for each `b ≥ b₁`, for all large `n` and for each `ε` between
`exp (-a * n)` and `1`, where `a > 0` may depend on `b`. Start the Glauber dynamics on the torus
`(ℤ/n)^d` from all plus or from all minus, with probability `1/2` each. Then at all times
`t ≥ (n / ε) ^ c` its law is within `ε` of the equilibrium in total variation. -/
def torus_random_start_statement : Prop :=
  ∀ (d : ℕ) (hd : 2 ≤ d),
    ∃ b₁ c : ℝ, ∀ b : ℝ, b₁ ≤ b → ∃ a : ℝ, 0 < a ∧ ∃ n₀ : ℕ, ∀ (n : ℕ) [NeZero n], n₀ ≤ n →
      ∀ ε : ℝ, Real.exp (-(a * n)) ≤ ε → ε ≤ 1 → ∀ t : ℝ, ((n : ℝ) / ε) ^ c ≤ t →
        tvDist (fun τ : TorusSite d n → Bool ↦
            (lawAt (torusWeight b) plus t τ + lawAt (torusWeight b) minus t τ) / 2)
          (gibbs (torusWeight b)) ≤ ε

/-- **The box with plus outside, started from all plus.** Let `d ≥ 2`, and let the temperature be
low: `b` is at least `2 * log (128 * d ^ 2)`. Then for each `K ≥ 0` and all large `L` the Glauber
dynamics in the box of side `L` with plus outside, started from all plus, is within `L ^ (-K)` of
its equilibrium in total variation, at all times from `L ^ (33 * d + 12 * K + 14)` on. The exponent
does not depend on `b`. -/
def plus_start_statement : Prop :=
  ∀ (d : ℕ) (hd : 2 ≤ d) (b K : ℝ) (hb : 2 * Real.log (128 * (d : ℝ) ^ 2) ≤ b)
    (hK : 0 ≤ K),
    ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ t : ℝ, (L : ℝ) ^ (33 * (d : ℝ) + 12 * K + 14) ≤ t →
      tvDist (lawAt (weight b plus (cube d L)) plus t) (gibbs (weight b plus (cube d L))) ≤
        (L : ℝ) ^ (-K)

/-- **A flat interface in dimension three.** There are numbers `C`, `b₀` and `c` such that for each
`b ≥ b₀` and all large `L` the following holds in the box with a square base of side `L` that ends
at two heights with distances `p` and `q` from the level, both between `C * log L` and `2 * L`. With
the flat boundary condition, the variance of a function with values in `[m, M]` is at most
`L ^ (c * b)` times its energy for the Glauber dynamics, plus `L ^ (-60) * (M - m) ^ 2`. -/
def flat_interface_statement : Prop :=
  ∃ C b₀ c : ℝ, ∀ b : ℝ, b₀ ≤ b → ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ p q : ℕ,
      C * Real.log L ≤ p → C * Real.log L ≤ q → p ≤ 2 * L → q ≤ 2 * L →
        ∀ (f : (tower L p q → Bool) → ℝ) (m M : ℝ), (∀ σ, m ≤ f σ ∧ f σ ≤ M) →
          variance (gibbs (weight b flat (tower L p q))) f ≤
            (L : ℝ) ^ (c * b) * energy (gibbs (weight b flat (tower L p q)))
                (glauber (weight b flat (tower L p q))) f +
              (L : ℝ) ^ (-60 : ℝ) * (M - m) ^ 2

end ColdIsingPlusStart
