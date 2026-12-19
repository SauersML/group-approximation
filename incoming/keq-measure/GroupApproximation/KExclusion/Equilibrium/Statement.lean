import GroupApproximation.KExclusion.Whole.Statement
import Mathlib.Analysis.Convex.Extreme
import Mathlib.Dynamics.Ergodic.Ergodic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Totally asymmetric K-exclusion has exactly one ergodic equilibrium at every density: statement

This file contains definitions only.  `Statement` is the statement.  Whether it is proved is not
said here.

*The process* is the one of `KExclusion/Whole/Statement`, which uses nothing but Mathlib.  At every
place of `ℤ` there are at most `K` particles.  The bond `i` joins the places `i` and `i + 1` and has
a clock that rings at rate one, independently of the others.  When it rings, one particle moves from
`i` to `i + 1`, if there is a particle at `i` and there are fewer than `K` at `i + 1`; otherwise
nothing happens.  A *row* `η` says how many particles there are at each place, and `rowAt K η ω t`
is the row at the time `t`, if the start is `η` and the clocks show `ω`.

*An equilibrium* is the law `ν` of a random row with at most `K` particles at every place that the
process doesn't change: if the start has the law `ν` and is independent of the clocks, then the row
at each later time has the law `ν`, too (`IsEquilibrium`).  It is *spatially ergodic* if the shift
by one place keeps `ν`, and every set of rows that the shift keeps has the probability `0` or `1`.
Its *density* is the mean number of particles at a place.

*The statement* has four parts.  For almost all readings of the clocks there is exactly one course
of events, so `rowAt` is what it should be.  For every whole number `K ≥ 1` and every `ρ` in
`[0, K]` there is a spatially ergodic equilibrium of the density `ρ` (`EveryDensity`), and there is
only one (`OnlyOne`).  These are exactly the extremal elements of the set of all equilibria that the
shift keeps (`ExtremalAreErgodic`).

*Two notions in print.*  The first source below asks for equilibria that are spatially ergodic, the
second for the densities of the extremal elements of the set of laws that the process and the shift
both keep.  The last part says that this is the same.

*The source.*  T. Seppäläinen, "Second class particles as microscopic characteristics in totally
asymmetric nearest-neighbor K-exclusion processes", Trans. Amer. Math. Soc. 353 (2001), 4801-4829,
arXiv:math/0009040.  Section 2.1 defines the process by independent Poisson processes `D_i` of rate
one: "At each epoch of `D_i` a jump from site `i` to site `i+1` is attempted, and successfully
executed if the rules permit."  Then, for `2 ≤ K < ∞`: "For this case the existence of spatially
ergodic invariant measures for all densities has not been proved."  For `K = 1` the tosses of a coin
are an equilibrium, one for each density.

C. Bahadoran, H. Guiol, K. Ravishankar and E. Saada, "Constructive Euler hydrodynamics for
one-dimensional attractive particle systems", arXiv:1701.07994.  Proposition 2.1, for a larger class
of processes: among the laws that the process and the shift both keep, the extremal ones have
different densities, one for each `ρ` in a closed set `R`.  A spatially ergodic equilibrium is
extremal among these laws, so it follows that there is at most one for each density.  Page 24 asks
whether `R` "covers the whole range of possible densities, or if it contains gaps".

*What is not stated.*  Here all jumps go in one direction, from `i` to `i + 1`.  Jumps in both
directions are not covered, nor are longer jumps, other rates and `K = ∞`.  Nothing is said about a
formula for the equilibrium or about convergence to it from other starts.
-/

set_option autoImplicit false

open MeasureTheory Set
open scoped ENNReal NNReal

namespace GroupApproximation.KExclusion.Equilibrium

open scoped Classical in
/-- The number of particles at the place `i` at the time `t`, if the start is `η` and the clocks
show `ω`.  In the exceptional cases of probability zero in which the course of events is not
determined it is the number at the start. -/
noncomputable def rowAt (K : ℕ) (η : ℤ → ℕ) (ω : Whole.Clocks) (t : ℝ≥0) (i : ℤ) : ℕ :=
  if h : ∃! c, Whole.Runs K η ω c then (Whole.load η (h.choose t) i).toNat else η i

/-- The row seen from the next place. -/
def shift (η : ℤ → ℕ) (i : ℤ) : ℕ :=
  η (i + 1)

/-- `ν` is an equilibrium: the law of a random row with at most `K` particles at every place, such
that the row at each later time has the law `ν` again, if the start is independent of the clocks.
(By definition the image of a law under a map is the measure `0` if the map is not measurable up to
a set of measure zero for that law.  So the last line says as well that the row at the time `t` is
measurable in this sense.) -/
structure IsEquilibrium (K : ℕ) (ν : Measure (ℤ → ℕ)) : Prop where
  prob : IsProbabilityMeasure ν
  room : ∀ᵐ η ∂ν, ∀ i, η i ≤ K
  stays : ∀ t : ℝ≥0, (ν.prod Whole.law).map (fun x ↦ rowAt K x.1 x.2 t) = ν

/-- `ν` is a spatially ergodic equilibrium of the density `ρ`. -/
structure IsErgodicEquilibrium (K : ℕ) (ρ : ℝ) (ν : Measure (ℤ → ℕ)) : Prop
    extends IsEquilibrium K ν where
  ergodic : Ergodic shift ν
  density : ∫ η, (η 0 : ℝ) ∂ν = ρ

/-- **Every density has a spatially ergodic equilibrium**, for every whole number `K ≥ 1`. -/
def EveryDensity : Prop :=
  ∀ K : ℕ, 1 ≤ K → ∀ ρ ∈ Icc (0 : ℝ) K, ∃ ν, IsErgodicEquilibrium K ρ ν

/-- For each density there is at most one. -/
def OnlyOne : Prop :=
  ∀ (K : ℕ) (ρ : ℝ) (ν ν' : Measure (ℤ → ℕ)), 1 ≤ K →
    IsErgodicEquilibrium K ρ ν → IsErgodicEquilibrium K ρ ν' → ν = ν'

/-- All equilibria that the shift keeps. -/
def Equilibria (K : ℕ) : Set (Measure (ℤ → ℕ)) :=
  {ν | IsEquilibrium K ν ∧ MeasurePreserving shift ν ν}

/-- The extremal elements of this set, those that are no mixture of two others, are exactly the
spatially ergodic equilibria with a density in `[0, K]`. -/
def ExtremalAreErgodic : Prop :=
  ∀ (K : ℕ) (ν : Measure (ℤ → ℕ)), 1 ≤ K →
    (ν ∈ extremePoints ℝ≥0∞ (Equilibria K) ↔ ∃ ρ ∈ Icc (0 : ℝ) K, IsErgodicEquilibrium K ρ ν)

/-- **The whole statement:** the process is determined by its clocks, for each density in `[0, K]`
there is exactly one spatially ergodic equilibrium, and these are exactly the extremal elements of
the set of equilibria that the shift keeps. -/
def Statement : Prop :=
  Whole.PathsExist ∧ EveryDensity ∧ OnlyOne ∧ ExtremalAreErgodic

end GroupApproximation.KExclusion.Equilibrium
