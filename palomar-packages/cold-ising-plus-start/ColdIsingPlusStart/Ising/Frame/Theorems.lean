/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import ColdIsingPlusStart.Ising.Contours
public import ColdIsingPlusStart.MarkovChain.Attractive
public import ColdIsingPlusStart.MarkovChain.WeakPoincare

/-!
# Two theorems about the Ising model at low temperature: the statements

Each site `v` of a finite set `Λ` in `ℤ^d` carries a spin `σ v`, which is `true` (plus) or `false`
(minus).  The spins outside `Λ` are fixed; they are given by `η`.  At inverse temperature `b` a
configuration has a probability proportional to `exp (-b * n)`, where `n` is the number of pairs of
neighbours in `ℤ^d` with at least one site in `Λ` and with unequal spins.  In the *Glauber dynamics*
each site of `Λ` has a clock that rings at rate one, and when it rings, the spin there is drawn anew
from its conditional law given all other spins.

* `PlusStart d`: in the box `{1, …, L}^d` with plus outside, started from all plus, the dynamics is
  within `1/4` of its equilibrium at all times `t ≥ L ^ (c * b)`.
* `FlatInterface d`: with minus outside below a level and plus outside above it, the equilibrium
  satisfies a weak Poincaré inequality with the constant `L ^ (c * b)` and the error `L ^ (-60)`.

What they do not say:

* `PlusStart` is about one start only.  The mixing time is about the worst start, and neither of the
  two statements answers the open question about it.
* `FlatInterface` has an error term.  So it gives fast convergence only from a start whose density
  with respect to the equilibrium is well below `L ^ 30`.

The number `b` belongs to the number of unequal pairs.  It is twice the `β` of the papers in which
the weight is `exp (β * ∑ σ u σ v)`, with spins `1` and `-1`.

## How to read the definitions

`FiniteMarkov.pairWeight` counts pairs with *equal* spins, with a factor `J`, and sites with the
spin `true`, with a factor `h`.  Here `J` is `b` for two neighbours in `Λ`.  A neighbour outside `Λ`
adds `b` to `h v` if it is plus, and `-b` if it is minus.  The number of all pairs is fixed, and
`b * [σ v = false] = b - b * [σ v = true]`.  So `spinWeight` is `exp (-b * n)` times a number that
does not depend on `σ`, and it has the same probabilities and conditional probabilities.  The exact
statement is `WeightAgrees` in `Ising/Frame/Laws`, with `Contours.cost` as the number `n`.
-/

@[expose] public section

set_option autoImplicit false

namespace ColdIsing.Frame

open Contours FiniteMarkov

variable {d : ℕ}

/-- The influence of the site `x` on a neighbour in `Λ`, if `x` lies outside `Λ`: `1` if the spin
at `x` is plus, and `-1` if it is minus.  It is `0` if `x` lies in `Λ`. -/
def pull (η : Site d → Bool) (Λ : Finset (Site d)) (x : Site d) : ℝ :=
  if x ∈ Λ then 0 else if η x then 1 else -1

/-- The sum of the influences of the `2 * d` neighbours of `v`. -/
def outerField (η : Site d → Bool) (Λ : Finset (Site d)) (v : Site d) : ℝ :=
  ∑ i, (pull η Λ (v + (Pi.single i 1 : Site d)) + pull η Λ (v - (Pi.single i 1 : Site d)))

/-- The weight of a configuration in `Λ` at inverse temperature `b`, with the spins `η` outside.
Each pair of neighbours in `Λ` is counted once, as `(u, u + eᵢ)`. -/
noncomputable def spinWeight (b : ℝ) (η : Site d → Bool) (Λ : Finset (Site d)) :
    (Λ → Bool) → ℝ :=
  pairWeight (E := Λ × Λ) Prod.fst Prod.snd
    (fun e ↦ if ∃ i, (e.2 : Site d) = (e.1 : Site d) + (Pi.single i 1 : Site d) then b else 0)
    fun v ↦ b * outerField η Λ v

/-- The equilibrium. -/
noncomputable def gibbs (b : ℝ) (η : Site d → Bool) (Λ : Finset (Site d)) : (Λ → Bool) → ℝ :=
  normalized (spinWeight b η Λ)

/-- The generator of the Glauber dynamics. -/
noncomputable def glauber (b : ℝ) (η : Site d → Bool) (Λ : Finset (Site d)) :
    Matrix (Λ → Bool) (Λ → Bool) ℝ :=
  heatBath (rule (spinWeight b η Λ))

/-- The box `{1, …, L}^d`. -/
noncomputable def cube (d L : ℕ) : Finset (Site d) :=
  Fintype.piFinset fun _ ↦ Finset.Icc 1 (L : ℤ)

/-- **T1.**  In the box with plus outside, started from all plus, the Glauber dynamics is close to
its equilibrium at all times `t ≥ L ^ (c * b)`.  The numbers `b₀` and `c` depend on the dimension
only, and `L₀` may depend on `b`. -/
def PlusStart (d : ℕ) : Prop :=
  ∃ b₀ c : ℝ, ∀ b ≥ b₀, ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ t : ℝ, (L : ℝ) ^ (c * b) ≤ t →
    tv (fun τ ↦ semigroup (glauber b (fun _ ↦ true) (cube d L)) t (fun _ ↦ true) τ)
      (gibbs b (fun _ ↦ true) (cube d L)) ≤ 1 / 4

/-- The sites `x` with `-p ≤ x 0 < q` and all other coordinates in `{1, …, L}`.  The
coordinate `x 0` is the height. -/
noncomputable def tower (d L p q : ℕ) : Finset (Site d) :=
  Fintype.piFinset fun i ↦
    if (i : ℕ) = 0 then Finset.Ico (-(p : ℤ)) (q : ℤ) else Finset.Icc 1 (L : ℤ)

/-- The flat boundary condition of level `0`: minus at the heights below `0`, plus from `0` on. -/
def flatSpins (x : Site d) : Bool :=
  decide (∀ i : Fin d, (i : ℕ) = 0 → 0 ≤ x i)

/-- **T2.**  With the flat boundary condition the equilibrium satisfies a weak Poincaré inequality
with a constant that is a power of `L`: the variance of a function with values in `[a, b']` is at
most `L ^ (c * b)` times its energy plus `L ^ (-60) * (b' - a) ^ 2`.  The box may end at any two
heights that are at least `C * log L` and at most `2 * L` away from the level.  The numbers `b₀`,
`c` and `C` depend on the dimension only, and `L₀` may depend on `b`. -/
def FlatInterface (d : ℕ) : Prop :=
  ∃ C b₀ c : ℝ, ∀ b ≥ b₀, ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ p q : ℕ,
    C * Real.log L ≤ p → C * Real.log L ≤ q → p ≤ 2 * L → q ≤ 2 * L →
      WeakPoincare (gibbs b flatSpins (tower d L p q)) (glauber b flatSpins (tower d L p q))
        ((L : ℝ) ^ (c * b)) ((L : ℝ) ^ (-60 : ℝ))

/-- The first theorem, for every dimension from two on. -/
def T1 : Prop := ∀ d, 2 ≤ d → PlusStart d

/-- The second theorem, for dimension three. -/
def T2 : Prop := FlatInterface 3

end ColdIsing.Frame
