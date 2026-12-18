/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import KExclusionFlux.Growth.Line.Field

/-!
# The flux of K-exclusion is strictly concave: statements

These are definitions, among them definitions of propositions.  Nothing is proved in this file.

*The process.*  At every place of `ℤ` there are at most `K` particles.  The bond `i` joins the
places `i` and `i + 1`.  Every bond has a clock that rings at rate one, independently of the
others.  When the clock of the bond `i` rings, one particle moves from `i + 1` to `i`, if there is a
particle at `i + 1` and there are fewer than `K` at `i`; otherwise nothing happens.

*The flux.*  The process starts with evenly spread particles of the density `ρ`: the number of
particles in `k` neighbouring places differs from `ρ * k` by at most a constant.  Let `N` be the
number of particles that have crossed the bond `0` up to the time `T`.  The flux at the density `ρ`
is the limit of the mean of `N / T` as `T` goes to infinity.

*The statements.*  `PathsExist`: for almost all readings of the clocks there is exactly one course
of events.  `FluxIsLimit`: the mean number of crossings is finite, its quotient by `T` converges for
every evenly spread start, and the limit depends on the density only.  `FluxStrictlyConcave`: the
flux is strictly concave on `[0, K]`, for every finite `K ≥ 1`.  `FluxTheorem` is all three
together, because only the first two make sure that `flux` is what it should be.

That the flux is concave is due to T. Seppäläinen (Ann. Probab. 27 (1999), 361-415), who leaves
strict concavity open in arXiv:math/0009040, Section 2.3.4.  Not stated here: a bound from below
for the bend of the flux, the size of the fluctuations of the current, differentiability, longer
jumps, jumps in both directions.
-/

@[expose] public section

set_option autoImplicit false

open Filter MeasureTheory Set
open scoped NNReal Topology

namespace KExclusionFlux.KExclusion

open Growth.Line (Reading field)

/-! ### The clocks -/

/-- What all clocks show.  The entry `(i, n)` lists the rings of the bond `i` in the time from `n`
to `n + 1`. -/
abbrev Clocks : Type :=
  ℤ × ℕ → Reading

/-- The law of the clocks: independent Poisson processes with rate one, one for each bond.  For the
bond `i` and the time from `n` to `n + 1` the mean number of rings in a set of times is the length
of its part in this unit of time. -/
noncomputable def law : Measure Clocks :=
  field fun e : ℤ × ℕ ↦ volume.restrict (Ioc (e.2 : ℝ) (e.2 + 1))

/-- The clock of the bond `i` rings at the time `t`. -/
def RingsAt (ω : Clocks) (i : ℤ) (t : ℝ≥0) : Prop :=
  ∃ (n : ℕ) (k : Fin (ω (i, n)).1), (ω (i, n)).2 k = t

/-! ### The particles -/

/-- The number of particles at the place `i`, if there were `η i` at the start and `c j` particles
have crossed the bond `j`, for every `j`: those that crossed the bond `i` have come, those that
crossed the bond `i - 1` have left. -/
def load (η : ℤ → ℕ) (c : ℤ → ℕ) (i : ℤ) : ℤ :=
  η i + c i - c (i - 1)

/-- A ring of the bond `i` would move a particle: there is one at `i + 1`, and room at `i`. -/
def CanMove (K : ℕ) (η : ℤ → ℕ) (c : ℤ → ℕ) (i : ℤ) : Prop :=
  0 < load η c (i + 1) ∧ load η c i < K

open Classical in
/-- `c t i` is the number of particles that have crossed the bond `i` up to the time `t`, if the
start is `η` and the clocks show `ω`.  This number changes only when the bond `i` rings.  At a ring
it goes up by one if a particle can move just before the ring, and stays otherwise. -/
structure Runs (K : ℕ) (η : ℤ → ℕ) (ω : Clocks) (c : ℝ≥0 → ℤ → ℕ) : Prop where
  start : ∀ i, c 0 i = 0
  still : ∀ i s t, s ≤ t → (∀ r, s < r → r ≤ t → ¬ RingsAt ω i r) → c t i = c s i
  ring : ∀ i t, RingsAt ω i t →
    ∀ᶠ s in 𝓝[<] t, c t i = if CanMove K η (c s) i then c s i + 1 else c s i

/-- Almost surely the clocks and the start determine what happens, for all times. -/
def PathsExist : Prop :=
  ∀ (K : ℕ) (η : ℤ → ℕ), (∀ i, η i ≤ K) → ∀ᵐ ω ∂law, ∃! c, Runs K η ω c

open Classical in
/-- The number of particles that have crossed the bond `0` up to the time `T`; zero in the
exceptional cases of probability zero in which the course of events is not determined. -/
noncomputable def crossed (K : ℕ) (η : ℤ → ℕ) (T : ℝ≥0) (ω : Clocks) : ℕ :=
  if h : ∃! c, Runs K η ω c then h.choose T 0 else 0

/-! ### The flux -/

/-- Evenly spread particles of the density `ρ`: the number of particles in `k` neighbouring places
differs from `ρ * k` by at most a constant. -/
def Evenly (ρ : ℝ) (η : ℤ → ℕ) : Prop :=
  ∃ D : ℝ, ∀ (i : ℤ) (k : ℕ), |∑ j ∈ Finset.range k, (η (i + j) : ℝ) - ρ * k| ≤ D

/-- The mean number of particles that cross the bond `0` in a unit of time, up to the time `T`. -/
noncomputable def rateUpTo (K : ℕ) (η : ℤ → ℕ) (T : ℝ≥0) : ℝ :=
  (∫ ω, (crossed K η T ω : ℝ) ∂law) / T

/-- One evenly spread start of the density `ρ ≥ 0`: the places from `1` to `i` have `⌊ρ * i⌋`
particles together. -/
noncomputable def evenStart (ρ : ℝ) (i : ℤ) : ℕ :=
  (⌊ρ * i⌋ - ⌊ρ * (i - 1)⌋).toNat

/-- The flux at the density `ρ`: the limit of the mean number of crossings in a unit of time, for
the start `evenStart ρ`.  By `FluxIsLimit` the limit exists, and every evenly spread start gives
it. -/
noncomputable def flux (K : ℕ) (ρ : ℝ) : ℝ :=
  limUnder atTop (rateUpTo K (evenStart ρ))

/-- The flux is a limit, for every evenly spread start, and the means in it are finite. -/
def FluxIsLimit : Prop :=
  ∀ (K : ℕ) (ρ : ℝ) (η : ℤ → ℕ), (∀ i, η i ≤ K) → Evenly ρ η →
    (∀ T, Integrable (fun ω ↦ (crossed K η T ω : ℝ)) law) ∧
      Tendsto (rateUpTo K η) atTop (𝓝 (flux K ρ))

/-- **The flux of K-exclusion is strictly concave.** -/
def FluxStrictlyConcave : Prop :=
  ∀ K : ℕ, 1 ≤ K → StrictConcaveOn ℝ (Icc (0 : ℝ) K) (flux K)

/-- The three statements together: the process is determined by its clocks, the flux exists as a
limit, and it is strictly concave. -/
def FluxTheorem : Prop :=
  PathsExist ∧ FluxIsLimit ∧ FluxStrictlyConcave

end KExclusionFlux.KExclusion
