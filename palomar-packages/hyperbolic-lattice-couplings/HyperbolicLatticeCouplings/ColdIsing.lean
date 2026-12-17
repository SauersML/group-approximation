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
# The Ising model at low temperature: two polynomial bounds for the Glauber dynamics

Each site of a finite set `Λ` in `ℤ^d` carries a spin, plus or minus, and the spins outside `Λ` are
frozen. In the Glauber dynamics each site of `Λ` has a clock that rings at rate one; when it rings,
the spin there is drawn anew from its conditional law given all other spins. At low temperature
this can be very slow: large regions of plus and of minus block each other.

* `plus_start`: in the box of side `L` with plus outside, started from all plus, the dynamics is
  close to its equilibrium after a time that is a power of `L`, in every dimension `d ≥ 2`. The
  exponent depends on the dimension and on the accuracy, and not on the temperature.
* `flat_interface`: in dimension three, with minus outside below a level and plus outside above it,
  the equilibrium satisfies a weak Poincaré inequality with a constant that is a power of `L`.

## Where this stands in the literature

R. Gheissari and A. Sinclair, *Low-temperature Ising dynamics with random initializations*,
arXiv:2106.11296v4 (22 December 2024), study the torus with `N` sites, started from all plus or all
minus, with probability `1/2` each. Section 1.4 lists open problems, and the first one is:

> The most immediate such extension is of course improving the quasi-polynomial bounds of
> Theorem 1.1 in d≥3 to polynomial, or even N^{1+o(1)} bounds.

`plus_start` is about the same start in a box with plus outside. It is not a statement about the
torus, so by itself it does not answer this question.

## Vocabulary

`Finset`, `Matrix`, `NormedSpace.exp` and `Set.ncard` are Mathlib's. The weight, the equilibrium and
the dynamics are those of section 2 of the paper above: the weight is `exp (-b * n)`, where `n` is
the number of pairs of neighbours with unequal spins, and time is continuous. The number `b` is twice
the `β` of papers in which the weight is `exp (β * ∑ σ u * σ v)` with spins `1` and `-1`. The
boundary condition of `flat_interface` is the one of R. L. Dobrushin (1972). Weak Poincaré
inequalities are due to M. Röckner and F.-Y. Wang (2001).

## Scope, mismatches and limitations

* Both theorems hold at low temperature only, that is for large `b`, and not up to the critical
  temperature. In `plus_start` the bound for `b` is explicit.
* `plus_start` is about one start. The mixing time of the box is about the worst start, and neither
  theorem says anything about it.
* `flat_interface` has the error term `L ^ (-60) * (M - m) ^ 2`. So it is not a lower bound for the
  spectral gap, and it gives fast convergence only for a start whose density with respect to the
  equilibrium is far below `L ^ 30`.
* `L₀` may depend on all numbers that stand before it, and no value is given for it.
* The permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.
* No human expert has reviewed this work; see `README.md` and `formalization.yaml` for how it was
  made.
-/

@[expose] public section


set_option autoImplicit false

namespace ColdIsingPlusStart

/-! ### The model -/

/-- The sites of the lattice `ℤ^d`. -/
abbrev Site (d : ℕ) : Type := Fin d → ℤ

/-- The spin at the site `x`: it is given by `σ` in `Λ` and by `η` outside. Plus is `true`. -/
def spin {d : ℕ} (η : Site d → Bool) (Λ : Finset (Site d)) (σ : Λ → Bool) (x : Site d) : Bool :=
  if h : x ∈ Λ then σ ⟨x, h⟩ else η x

/-- The number of pairs of neighbours `x`, `x + eᵢ` in `ℤ^d` with at least one of the two in `Λ`
and with unequal spins. -/
noncomputable def unequalPairs {d : ℕ} (η : Site d → Bool) (Λ : Finset (Site d)) (σ : Λ → Bool) :
    ℕ :=
  Set.ncard {p : Site d × Fin d | (p.1 ∈ Λ ∨ p.1 + (Pi.single p.2 1 : Site d) ∈ Λ) ∧
    spin η Λ σ p.1 ≠ spin η Λ σ (p.1 + (Pi.single p.2 1 : Site d))}

/-- The weight of a configuration at inverse temperature `b`. -/
noncomputable def weight {d : ℕ} (b : ℝ) (η : Site d → Bool) (Λ : Finset (Site d))
    (σ : Λ → Bool) : ℝ :=
  Real.exp (-(b * (unequalPairs η Λ σ : ℝ)))

/-- The equilibrium: the probability of a configuration is proportional to its weight. -/
noncomputable def gibbs {d : ℕ} (b : ℝ) (η : Site d → Bool) (Λ : Finset (Site d))
    (σ : Λ → Bool) : ℝ :=
  weight b η Λ σ / ∑ τ : Λ → Bool, weight b η Λ τ

/-- One update at the site `v`: the entry at `σ`, `τ` is the probability to go from `σ` to `τ`, if
the spin at `v` is drawn from its conditional law in equilibrium, given the other spins of `σ`. -/
noncomputable def resample {d : ℕ} (b : ℝ) (η : Site d → Bool) (Λ : Finset (Site d)) (v : Λ) :
    Matrix (Λ → Bool) (Λ → Bool) ℝ :=
  Matrix.of fun σ τ ↦ if ∀ w, w ≠ v → τ w = σ w then
    weight b η Λ τ / (weight b η Λ (Function.update σ v true) +
      weight b η Λ (Function.update σ v false)) else 0

/-- The generator of the Glauber dynamics: each site of `Λ` is updated at rate one. -/
noncomputable def glauber {d : ℕ} (b : ℝ) (η : Site d → Bool) (Λ : Finset (Site d)) :
    Matrix (Λ → Bool) (Λ → Bool) ℝ :=
  ∑ v : Λ, (resample b η Λ v - 1)

/-- The law of the Glauber dynamics at time `t`, if it starts from the configuration `σ`. -/
noncomputable def lawAt {d : ℕ} (b : ℝ) (η : Site d → Bool) (Λ : Finset (Site d)) (σ : Λ → Bool)
    (t : ℝ) (τ : Λ → Bool) : ℝ :=
  NormedSpace.exp (t • glauber b η Λ) σ τ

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

/-! ### Two boxes and their boundary conditions -/

/-- The box `{1, …, L}^d`. -/
noncomputable def cube (d L : ℕ) : Finset (Site d) :=
  Fintype.piFinset fun _ ↦ Finset.Icc 1 (L : ℤ)

/-- Plus everywhere. -/
def plus {α : Type*} (_ : α) : Bool := true

/-- The box in `ℤ^3` of the sites `x` with `-p ≤ x 0 < q` and with `x 1` and `x 2` in
`{1, …, L}`. The coordinate `x 0` is the height. -/
noncomputable def tower (L p q : ℕ) : Finset (Site 3) :=
  Fintype.piFinset fun i ↦ if i = 0 then Finset.Ico (-(p : ℤ)) (q : ℤ) else Finset.Icc 1 (L : ℤ)

/-- The flat boundary condition: minus at the heights below `0`, plus from `0` on. -/
def flat (x : Site 3) : Bool :=
  if 0 ≤ x 0 then true else false


/-- **The start from all plus.** Let `d ≥ 2`, and let the temperature be low: `b` is at least
`2 * log (128 * d ^ 2)`. Then for each `K ≥ 0` and all large `L` the Glauber dynamics in the box of
side `L` with plus outside, started from all plus, is within `L ^ (-K)` of its equilibrium in total
variation, at all times from `L ^ (33 * d + 12 * K + 14)` on. The exponent does not depend on `b`. -/
def plus_start_statement : Prop :=
  ∀ (d : ℕ) (hd : 2 ≤ d) (b K : ℝ) (hb : 2 * Real.log (128 * (d : ℝ) ^ 2) ≤ b)
    (hK : 0 ≤ K),
    ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ t : ℝ, (L : ℝ) ^ (33 * (d : ℝ) + 12 * K + 14) ≤ t →
      tvDist (lawAt b plus (cube d L) plus t) (gibbs b plus (cube d L)) ≤ (L : ℝ) ^ (-K)

/-- **A flat interface in dimension three.** There are numbers `C`, `b₀` and `c` such that for each
`b ≥ b₀` and all large `L` the following holds in the box with a square base of side `L` that ends at
two heights with distances `p` and `q` from the level, both between `C * log L` and `2 * L`. With the
flat boundary condition, the variance of a function with values in `[m, M]` is at most
`L ^ (c * b)` times its energy for the Glauber dynamics, plus `L ^ (-60) * (M - m) ^ 2`. -/
def flat_interface_statement : Prop :=
  ∃ C b₀ c : ℝ, ∀ b : ℝ, b₀ ≤ b → ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ p q : ℕ,
      C * Real.log L ≤ p → C * Real.log L ≤ q → p ≤ 2 * L → q ≤ 2 * L →
        ∀ (f : (tower L p q → Bool) → ℝ) (m M : ℝ), (∀ σ, m ≤ f σ ∧ f σ ≤ M) →
          variance (gibbs b flat (tower L p q)) f ≤
            (L : ℝ) ^ (c * b) *
                energy (gibbs b flat (tower L p q)) (glauber b flat (tower L p q)) f +
              (L : ℝ) ^ (-60 : ℝ) * (M - m) ^ 2

end ColdIsingPlusStart
