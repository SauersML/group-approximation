import GroupApproximation.Growth.Rings.Defs
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Int.Interval

set_option autoImplicit false

/-!
# K-exclusion with jumps in both directions: particle numbers stay close to their mean, statement

This file contains definitions only.  `NumbersStayClose` is the statement.  Whether it is proved is
not said here.

*The process.*  At every place of `ℤ` there are at most `K` particles.  The bond `i` joins the
places `i` and `i + 1`.  It has two clocks, which ring at the rates `p` and `q`, independently of
each other and of all other clocks.  When the first one rings, one particle moves from `i` to
`i + 1`, and when the second one rings, one particle moves from `i + 1` to `i`.  In both cases it
moves only if there is a particle and if there are fewer than `K` particles where it goes; otherwise
nothing happens (`leap`).  Only the bonds from `-m` to `m` have clocks here (`clocks`).

*The statement.*  Let the start be even: any `l` neighbouring places have `ρ * l` particles
together, up to one.  Then at every time the number of particles in `k` neighbouring places differs
from `ρ * k` by about `√k` at most: for every `n` the mean of the `n`-th power of the difference is
at most `C * √k ^ n + ε`, if the places are far enough from both ends `-m` and `m`.

*What the constants depend on.*
* `C` depends on `K` and `n` only.  It is the same for all rates `p` and `q`, so for every drift,
  for all densities `ρ`, all times and all places.
* `m₀` tells how far the ends have to be.  It may depend on everything else, on the rates and on a
  bound `T` for the times as well, but not on the start `x` and not on the time `t ≤ T`.

*The mean* is `Rings.semi` of `Growth/Rings/Defs`: a sum over all lists of rings, with the weights
of independent Poisson clocks.  Here it is a sum of numbers `≥ 0` that converges, because there are
never more than `K` particles at a place: `tame_excess` in `KExclusion/Both/Leap`, together with
`Tame.summable` in `Growth/Rings/Semigroup`.

*What is not stated.*  Nothing is said about the process with clocks at all bonds of the line, about
its equilibria, or about jumps over more than one place.

*Known here.*  For jumps in one direction, `p = 0` and `q = 1`, there is `distance_moments` in
`KExclusion/Numbers/Moments`, which says this for the heights that start on a straight line.
-/

open Finset

namespace GroupApproximation.KExclusion.Both

open Growth (Rings)

/-- The row after one particle has tried to move from the place `a` to the place `b`: it moves if
there is a particle at `a` and if there are fewer than `K` at `b`. -/
def leap (K : ℕ) (a b : ℤ) (x : ℤ → ℕ) (l : ℤ) : ℕ :=
  if 0 < x a ∧ x b < K then
    if l = b then x b + 1 else if l = a then x a - 1 else x l
  else x l

/-- Rows with two clocks at each bond in `A`.  The clock `(i, true)` rings at the rate `p` and moves
a particle from `i` to `i + 1`, the clock `(i, false)` rings at the rate `q` and moves a particle
from `i + 1` to `i`. -/
def clocks (K : ℕ) (p q : ℝ) (A : Finset ℤ) : Rings (ℤ → ℕ) (A × Bool) where
  rate c := if c.2 then p else q
  move c x := if c.2 then leap K c.1 ((c.1 : ℤ) + 1) x else leap K ((c.1 : ℤ) + 1) c.1 x

/-- The number of particles in the `k` places from `z` on, less `ρ * k`. -/
noncomputable def excess (ρ : ℝ) (z : ℤ) (k : ℕ) (x : ℤ → ℕ) : ℝ :=
  ∑ i ∈ range k, (x (z + i) : ℝ) - ρ * k

/-- An even start of the density `ρ`: at most `K` particles at each place, and `ρ * l` in any `l`
neighbouring places, up to one. -/
structure IsEven (K : ℕ) (ρ : ℝ) (x : ℤ → ℕ) : Prop where
  room : ∀ j, x j ≤ K
  even : ∀ (a : ℤ) (l : ℕ), |excess ρ a l x| ≤ 1

/-- **Particle numbers stay close to their mean**, for all times and with one constant for all
drifts: `C` is chosen before the rates `p` and `q`. -/
def NumbersStayClose : Prop :=
  ∀ K n : ℕ, ∃ C : ℝ, 0 ≤ C ∧
    ∀ p q ρ : ℝ, 0 ≤ p → 0 ≤ q → 0 ≤ ρ → ρ ≤ K →
      ∀ (T : ℝ) (z : ℤ) (k : ℕ), 1 ≤ k → ∀ ε : ℝ, 0 < ε → ∃ m₀ : ℤ, ∀ m : ℤ, m₀ ≤ m →
        ∀ x : ℤ → ℕ, IsEven K ρ x → ∀ t ∈ Set.Icc (0 : ℝ) T,
          (clocks K p q (Icc (-m) m)).semi t (fun y ↦ |excess ρ z k y| ^ n) x ≤
            C * √(k : ℝ) ^ n + ε

end GroupApproximation.KExclusion.Both
