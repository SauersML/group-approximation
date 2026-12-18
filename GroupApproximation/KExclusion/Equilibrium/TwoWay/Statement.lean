import GroupApproximation.KExclusion.Both.Statement
import GroupApproximation.KExclusion.Equilibrium.Statement

/-!
# K-exclusion with jumps in both directions: one ergodic equilibrium at every density, statement

This file contains definitions only.  `Statement` is the statement.  Whether it is proved is not
said here.

*The process.*  At every place of `ℤ` there are at most `K` particles.  The bond `i` joins the
places `i` and `i + 1`.  At the rate `p` one particle moves from `i` to `i + 1`, and at the rate `q`
one particle moves from `i + 1` to `i`.  In both cases it moves only if there is a particle and if
there are fewer than `K` particles where it goes (`Both.leap`).  All bonds act independently.  The
rates are not negative, and at least one of them is positive (the first two parts do not need this).
The process on the whole line is the limit of those in which only the bonds from `-n` to `n` act.
That this limit exists for every start is a part of the statement (`LimitExists`).

*An equilibrium* is defined here by the rates alone.  Let `f` be a function of a row that depends on
the places from `a` to `b` only.  Then `change K p q a b f η` is the rate at which the process
changes the value of `f` in the row `η`: the sum over all bonds that touch these places, and over
both directions, of the rate times the change of `f`.  The law `ν` of a random row with at most `K`
particles at every place is an equilibrium if the mean of this is `0` for every such `f`
(`IsEquilibrium`).

That this is the same as being kept by the process at all times is a general fact, see Chapter I of
T. M. Liggett, *Interacting Particle Systems* (1985).  It is not taken for granted here but is a
part of the statement (`KeptByProcess`): `ν` is an equilibrium if and only if at each time `t ≥ 0`
the mean of `f` is the one at the start.

*The statement* has five parts.  The first two are the ones just described.  For every whole number
`K ≥ 1`, all such rates `p` and `q` and every `ρ` in `[0, K]` there is a spatially ergodic
equilibrium of the density `ρ` (`EveryDensity`), and there is only one (`OnlyOne`).  These are
exactly the extremal elements of the set of all equilibria that the shift keeps
(`ExtremalAreErgodic`).

*The sources.*  C. Bahadoran, H. Guiol, K. Ravishankar and E. Saada, "Constructive Euler
hydrodynamics for one-dimensional attractive particle systems", arXiv:1701.07994.  Proposition 2.1,
for a larger class of processes (there `p + q = 1`, which only fixes the unit of time): among the
laws that the process and the shift both keep, the extremal ones have different densities, one for
each `ρ` in a closed set `R`.  Page 24 asks whether `R` "covers the whole range of possible
densities, or if it contains gaps".  M. Balázs and R. Bowen, arXiv:1606.00639, Section 4.2, on
asymmetric K-exclusion: "even the existence of extremal stationary and translation-invariant
measures for all densities between 0 and K is not established".  For jumps in one direction see
`KExclusion/Equilibrium/Statement`.

*Known cases.*  For `K = 1` the tosses of a coin are an equilibrium for all `p` and `q`.  For
`p = q` and every `K` there are equilibria with independent places, one for each density.

*What is not stated.*  Longer jumps, other rates and `K = ∞` are not covered.  Nothing is said about
a formula for the equilibrium or about convergence to it from other starts.
-/

set_option autoImplicit false

open Filter MeasureTheory
open scoped ENNReal Topology

namespace GroupApproximation.KExclusion.Equilibrium.TwoWay

/-- The value of `f` depends on the numbers of particles at the places from `a` to `b` only. -/
def LooksAt (a b : ℤ) (f : (ℤ → ℕ) → ℝ) : Prop :=
  ∀ η η' : ℤ → ℕ, (∀ i ∈ Set.Icc a b, η i = η' i) → f η = f η'

/-- The rate at which the process changes the value of `f`, a function of the places from `a` to
`b`, if the row is `η`.  The bonds from `a - 1` to `b` are the ones that touch these places. -/
noncomputable def change (K : ℕ) (p q : ℝ) (a b : ℤ) (f : (ℤ → ℕ) → ℝ) (η : ℤ → ℕ) : ℝ :=
  ∑ i ∈ Finset.Icc (a - 1) b,
    (p * (f (Both.leap K i (i + 1) η) - f η) + q * (f (Both.leap K (i + 1) i η) - f η))

/-- `ν` is an equilibrium: the law of a random row with at most `K` particles at every place, for
which the mean rate of change is `0` for every function of finitely many places.  (Such a function
takes only finitely many values on rows with at most `K` particles at every place, so the mean
exists.) -/
structure IsEquilibrium (K : ℕ) (p q : ℝ) (ν : Measure (ℤ → ℕ)) : Prop where
  prob : IsProbabilityMeasure ν
  room : ∀ᵐ η ∂ν, ∀ i, η i ≤ K
  stays : ∀ (a b : ℤ) (f : (ℤ → ℕ) → ℝ), LooksAt a b f → ∫ η, change K p q a b f η ∂ν = 0

/-- **The process on the line exists**, as the limit of those with finitely many bonds: for every
start the means of `f` converge. -/
def LimitExists : Prop :=
  ∀ (K : ℕ) (p q : ℝ), 0 ≤ p → 0 ≤ q → ∀ η : ℤ → ℕ, (∀ i, η i ≤ K) →
    ∀ t : ℝ, 0 ≤ t → ∀ (a b : ℤ) (f : (ℤ → ℕ) → ℝ), LooksAt a b f → ∃ y : ℝ,
      Tendsto (fun n : ℕ ↦ (Both.clocks K p q (Finset.Icc (-(n : ℤ)) n)).semi t f η) atTop (𝓝 y)

/-- **The equilibria are the laws that the process keeps:** at each time `t` the mean of `f` is the
one at the start, in the limit in which all bonds act. -/
def KeptByProcess : Prop :=
  ∀ (K : ℕ) (p q : ℝ) (ν : Measure (ℤ → ℕ)), 0 ≤ p → 0 ≤ q → IsProbabilityMeasure ν →
    (∀ᵐ η ∂ν, ∀ i, η i ≤ K) →
      (IsEquilibrium K p q ν ↔ ∀ t : ℝ, 0 ≤ t → ∀ (a b : ℤ) (f : (ℤ → ℕ) → ℝ), LooksAt a b f →
        Tendsto (fun n : ℕ ↦ ∫ η, (Both.clocks K p q (Finset.Icc (-(n : ℤ)) n)).semi t f η ∂ν)
          atTop (𝓝 (∫ η, f η ∂ν)))

/-- `ν` is a spatially ergodic equilibrium of the density `ρ`. -/
structure IsErgodicEquilibrium (K : ℕ) (p q ρ : ℝ) (ν : Measure (ℤ → ℕ)) : Prop
    extends IsEquilibrium K p q ν where
  ergodic : Ergodic shift ν
  density : ∫ η, (η 0 : ℝ) ∂ν = ρ

/-- **Every density has a spatially ergodic equilibrium**, for every whole number `K ≥ 1` and every
drift. -/
def EveryDensity : Prop :=
  ∀ (K : ℕ) (p q : ℝ), 1 ≤ K → 0 ≤ p → 0 ≤ q → 0 < p + q →
    ∀ ρ ∈ Set.Icc (0 : ℝ) K, ∃ ν, IsErgodicEquilibrium K p q ρ ν

/-- For each density there is at most one. -/
def OnlyOne : Prop :=
  ∀ (K : ℕ) (p q ρ : ℝ) (ν ν' : Measure (ℤ → ℕ)), 1 ≤ K → 0 ≤ p → 0 ≤ q → 0 < p + q →
    IsErgodicEquilibrium K p q ρ ν → IsErgodicEquilibrium K p q ρ ν' → ν = ν'

/-- All equilibria that the shift keeps. -/
def Equilibria (K : ℕ) (p q : ℝ) : Set (Measure (ℤ → ℕ)) :=
  {ν | IsEquilibrium K p q ν ∧ MeasurePreserving shift ν ν}

/-- The extremal elements of this set, those that are no mixture of two others, are exactly the
spatially ergodic equilibria with a density in `[0, K]`. -/
def ExtremalAreErgodic : Prop :=
  ∀ (K : ℕ) (p q : ℝ) (ν : Measure (ℤ → ℕ)), 1 ≤ K → 0 ≤ p → 0 ≤ q → 0 < p + q →
    (ν ∈ Set.extremePoints ℝ≥0∞ (Equilibria K p q) ↔
      ∃ ρ ∈ Set.Icc (0 : ℝ) K, IsErgodicEquilibrium K p q ρ ν)

/-- **The whole statement:** the process on the line exists, the equilibria are the laws that it
keeps, for each density in `[0, K]` there is exactly one spatially ergodic equilibrium, and these
are exactly the extremal elements of the set of equilibria that the shift keeps. -/
def Statement : Prop :=
  LimitExists ∧ KeptByProcess ∧ EveryDensity ∧ OnlyOne ∧ ExtremalAreErgodic

end GroupApproximation.KExclusion.Equilibrium.TwoWay
