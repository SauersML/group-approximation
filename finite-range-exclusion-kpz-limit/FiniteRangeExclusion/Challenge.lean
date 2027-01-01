/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Probability.ProductMeasure
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.Basic
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import Mathlib.Topology.CompactOpen
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Order.PiLex
public import Mathlib.Order.Prod.Lex.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Data.Finset.Sort
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Topology.LocallyFinite

/-!
# Finite-range exclusion with drift converges to the KPZ fixed point

This file states the theorems, with all their definitions; it uses nothing but Mathlib.

In the exclusion process a particle jumps from `x` to `x + v` at rate `p v`, if `x + v` is empty;
`p` has finite support, the mean jump is not zero, and the jumps generate `ℤ`. Started at density
one half, the rescaled height converges to the KPZ fixed point started from Brownian motion
(`ExclusionEquilibriumStatement`); from every start of linear growth the heights at finitely many
points converge to the KPZ fixed point from the limit of the start
(`ExclusionEveryStartStatement`, `ExclusionRandomStartStatement`); and the same limit holds for
the rules `L + V`, in which several particles may move at once
(`GeneralEquilibriumStatement`, `GeneralCornerStatement`).

The process is given by its graphical construction (`Rule`, `state`). The KPZ fixed point is given
by the variational formula (`kpz`) in the directed landscape of Dauvergne, Ortmann and Virág
(`IsDirectedLandscape`), which is built on the Airy sheet and the Airy line ensemble; that these
objects exist is part of the statement (`LandscapeExists`).
-/

@[expose] public section

-- BEGIN SHARED BLOCK (byte-identical in `Challenge.lean` and `Defs.lean`)

set_option autoImplicit false

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology BoundedContinuousFunction

namespace FiniteRangeExclusion

/-! ## Rules and their graphical construction

A configuration says for every site of `ℤ` whether there is a particle. A *rule* has finitely many
types of moves. A move of type `i` at the place `x` changes the occupation of the sites `x + d`,
`d ∈ flip i`, at a rate that depends on the configuration seen from `x`. Exclusion processes and the
more general rules `L + V` are rules of this form. -/

/-- The occupation of the sites: `true` is a particle. -/
abbrev Config : Type := ℤ → Bool

/-- A rule with finitely many types of moves. -/
structure Rule (ι : Type) where
  /-- The types of moves. -/
  types : Finset ι
  /-- The sites, counted from the place of the move, whose occupation a move changes. -/
  flip : ι → Finset ℤ
  /-- The rate of a move, as a function of the configuration seen from its place. -/
  rate : ι → Config → ℝ
  /-- A bound for all rates: the rate of the clocks. -/
  bound : ℝ

/-- For every place, type and number `n`: the `n`-th waiting time of a clock of rate one, and a
uniform mark. -/
abbrev Marks (ι : Type) : Type := ℤ × ι × ℕ → ℝ × unitInterval

/-- All waiting times are exponential of rate one, all marks are uniform on `[0,1]`, and all of
them are independent. -/
noncomputable def clockLaw (ι : Type) : Measure (Marks ι) :=
  Measure.infinitePi fun _ => (expMeasure 1).prod (volume : Measure unitInterval)

section Dynamics

variable {ι : Type} [LinearOrder ι]

/-- The time of the ring number `n` of the clock of type `i` at `x`. -/
noncomputable def ringTime (R : Rule ι) (ω : Marks ι) (x : ℤ) (i : ι) (n : ℕ) : ℝ :=
  (∑ k ∈ Finset.range (n + 1), (ω (x, i, k)).1) / R.bound

/-- A ring: its time, place, type and number, ordered in this order. -/
abbrev Ring (ι : Type) : Type := Lex (ℝ × Lex (ℤ × Lex (ι × ℕ)))

/-- The place of a ring. -/
def Ring.place (e : Ring ι) : ℤ := (ofLex (ofLex e).2).1

/-- The type of a ring. -/
def Ring.type (e : Ring ι) : ι := (ofLex (ofLex (ofLex e).2).2).1

/-- The number of a ring. -/
def Ring.number (e : Ring ι) : ℕ := (ofLex (ofLex (ofLex e).2).2).2

/-- The rings up to time `t` of the clocks at the places `x` with `|x| ≤ N`. -/
def ringSet (R : Rule ι) (ω : Marks ι) (N : ℕ) (t : ℝ) : Set (Ring ι) :=
  {e | (ofLex e).1 = ringTime R ω e.place e.type e.number ∧
    (ofLex e).1 ≤ t ∧ e.place.natAbs ≤ N ∧ e.type ∈ R.types}

open scoped Classical in
/-- The same rings as a finite set. Almost surely there are only finitely many. -/
noncomputable def rings (R : Rule ι) (ω : Marks ι) (N : ℕ) (t : ℝ) : Finset (Ring ι) :=
  if h : (ringSet R ω N t).Finite then h.toFinset else ∅

/-- The change of the number of particles at the sites `≥ 0` if the sites of `s` are flipped. -/
def gain (η : Config) (s : Finset ℤ) : ℤ :=
  ∑ y ∈ s.filter (fun y => 0 ≤ y), if η y then -1 else 1

/-- Flip the occupation of the sites of `s`. -/
def flipSites (η : Config) (s : Finset ℤ) : Config :=
  fun y => if y ∈ s then !η y else η y

open scoped Classical in
/-- One ring. The state is the configuration and the net number of particles that have gone from the
negative sites to the sites `≥ 0`. The move is made if the mark, times the rate of the clock, is
below the rate of the move. -/
noncomputable def ringStep (R : Rule ι) (ω : Marks ι) (S : Config × ℤ) (e : Ring ι) :
    Config × ℤ :=
  if ((ω (e.place, e.type, e.number)).2 : ℝ) * R.bound <
      R.rate e.type (fun y => S.1 (e.place + y)) then
    let s := (R.flip e.type).image (fun d => e.place + d)
    (flipSites S.1 s, S.2 + gain S.1 s)
  else S

/-- The process in which only the clocks with `|x| ≤ N` ring, at time `t`. -/
noncomputable def runFinite (R : Rule ι) (ω : Marks ι) (N : ℕ) (t : ℝ) (η : Config) :
    Config × ℤ :=
  ((rings R ω N t).sort (· ≤ ·)).foldl (ringStep R ω) (η, 0)

/-- The process on `ℤ` at time `t`: the limit of `runFinite` as `N → ∞`. Almost surely every site
eventually does not depend on `N` (Harris). -/
noncomputable def state (R : Rule ι) (ω : Marks ι) (t : ℝ) (η : Config) : Config × ℤ :=
  limUnder atTop (fun N => runFinite R ω N t η)

end Dynamics

/-! ## Heights and scaling -/

/-- The step of the height at an occupied site is `-1`, at an empty site `+1`. -/
def stepOf (b : Bool) : ℤ := if b then -1 else 1

/-- The height with the configuration `η`, if the height at `0` is `a`. -/
def heightOf (η : Config) (a x : ℤ) : ℤ :=
  if 0 ≤ x then a + ∑ y ∈ Finset.Ico 0 x, stepOf (η y)
  else a - ∑ y ∈ Finset.Ico x 0, stepOf (η y)

/-- Linear interpolation of a function on `ℤ`. -/
noncomputable def interp (f : ℤ → ℝ) (z : ℝ) : ℝ :=
  f ⌊z⌋ + (z - ⌊z⌋) * (f (⌊z⌋ + 1) - f ⌊z⌋)

theorem continuous_interp (f : ℤ → ℝ) : Continuous (interp f) := by
  refine LocallyFinite.continuous (f := fun n : ℤ => Icc (n : ℝ) (n + 1)) ?_ ?_
    (fun _ => isClosed_Icc) (fun n => ?_)
  · intro x
    refine ⟨Ioo (x - 1) (x + 1), Ioo_mem_nhds (by linarith) (by linarith),
      (finite_Icc (⌊x⌋ - 3) (⌊x⌋ + 3)).subset ?_⟩
    rintro n ⟨z, ⟨h1, h2⟩, h3, h4⟩
    have h5 := Int.floor_le x
    have h6 := Int.lt_floor_add_one x
    constructor
    · have : ((⌊x⌋ - 3 : ℤ) : ℝ) ≤ (n : ℝ) := by push_cast; linarith
      exact_mod_cast this
    · have : (n : ℝ) ≤ ((⌊x⌋ + 3 : ℤ) : ℝ) := by push_cast; linarith
      exact_mod_cast this
  · refine eq_univ_of_forall fun z => mem_iUnion.2 ⟨⌊z⌋, Int.floor_le z, ?_⟩
    exact (Int.lt_floor_add_one z).le
  · have hc : Continuous fun z : ℝ => f n + (z - n) * (f (n + 1) - f n) := by fun_prop
    refine hc.continuousOn.congr fun z hz => ?_
    rcases eq_or_lt_of_le hz.2 with h | h
    · have h1 : ⌊z⌋ = n + 1 := by
        rw [h, Int.floor_add_one, Int.floor_intCast]
      unfold interp
      rw [h1, h]
      push_cast
      ring
    · have h1 : ⌊z⌋ = n := Int.floor_eq_iff.2 ⟨hz.1, h⟩
      simp only [interp, h1]

/-- `(T/2)^(-1/3) (h(2 X (T/2)^(2/3)) - c)` for a height `h`, linear in between. -/
noncomputable def rescale (T c : ℝ) (h : ℤ → ℤ) (X : ℝ) : ℝ :=
  (T / 2) ^ (-(1 / 3 : ℝ)) * (interp (fun x => (h x : ℝ)) (2 * X * (T / 2) ^ (2 / 3 : ℝ)) - c)

theorem continuous_rescale (T c : ℝ) (h : ℤ → ℤ) : Continuous (rescale T c h) := by
  have := (continuous_interp fun x => (h x : ℝ)).comp
    (show Continuous fun X : ℝ => 2 * X * (T / 2) ^ (2 / 3 : ℝ) by fun_prop)
  exact continuous_const.mul (this.sub continuous_const)

section Heights

variable {ι : Type} [LinearOrder ι]

/-- `rescale` of the height at the macroscopic time `t`, for a process with mean speed of the
particles `d`: the microscopic time is `t T / d`, and `t T / 2` is subtracted. The process starts
from the configuration `η` with height `a` at `0`. -/
noncomputable def scaledHeight (R : Rule ι) (d T : ℝ) (ω : Marks ι) (η : Config) (a : ℤ)
    (t X : ℝ) : ℝ :=
  rescale T (t * T / 2)
    (heightOf (state R ω (t * T / d) η).1 (a + 2 * (state R ω (t * T / d) η).2)) X

/-- The function `H_T(·, t) = - scaledHeight` as a continuous function. -/
noncomputable def minusHeight (R : Rule ι) (d T : ℝ) (ω : Marks ι) (η : Config) (a : ℤ)
    (t : ℝ) : C(ℝ, ℝ) :=
  ⟨fun X => - scaledHeight R d T ω η a t X, (continuous_rescale _ _ _).neg⟩

/-- The functions `H_T(·,0), H_T(·,t 0), …, H_T(·,t (n-1))`. -/
noncomputable def heightVector (R : Rule ι) (d T : ℝ) {n : ℕ} (t : Fin n → ℝ)
    (ω : Config × Marks ι) : Fin (n + 1) → C(ℝ, ℝ) :=
  Fin.cons (minusHeight R d T ω.2 ω.1 0 0) (fun i => minusHeight R d T ω.2 ω.1 0 (t i))

end Heights

/-! ## Product initial laws -/

/-- The law on `{true, false}` that gives `true` the probability `e^(-s) / (2 cosh s)`, so that the
step of the height has mean `tanh s`. -/
noncomputable def siteLaw (s : ℝ) : Measure Bool :=
  ENNReal.ofReal (Real.exp (-s) / (2 * Real.cosh s)) • Measure.dirac true +
    ENNReal.ofReal (Real.exp s / (2 * Real.cosh s)) • Measure.dirac false

/-- Independent fair steps: every site is occupied with probability one half. -/
noncomputable def fairLaw : Measure Config :=
  Measure.infinitePi fun _ : ℤ => siteLaw 0

/-- The corner start: independent steps with mean `tanh a` left of `0` and `tanh b` right of it. -/
noncomputable def cornerLaw (a b : ℝ) : Measure Config :=
  Measure.infinitePi fun y : ℤ => siteLaw (if y < 0 then a else b)

/-! ## The directed landscape and the KPZ fixed point -/

/-- The Airy function, as the integral of `exp (i (z^3/3 + x z)) / 2π` on the line `Im z = 1`. -/
noncomputable def airy (x : ℝ) : ℝ :=
  (∫ s : ℝ, Complex.exp (Complex.I * (((s : ℂ) + Complex.I) ^ 3 / 3 +
    (x : ℂ) * ((s : ℂ) + Complex.I)))).re / (2 * Real.pi)

/-- The extended Airy kernel of Prähofer and Spohn. -/
noncomputable def airyKernel (s x t y : ℝ) : ℝ :=
  if t ≤ s then ∫ l in Ioi (0 : ℝ), Real.exp (-l * (s - t)) * airy (x + l) * airy (y + l)
  else - ∫ l in Iic (0 : ℝ), Real.exp (-l * (s - t)) * airy (x + l) * airy (y + l)

/-- `A ω k` is the line number `k` (counted from `0`) of the parabolic Airy line ensemble: the lines
are continuous and strictly ordered, and the points `(t, A_k(t) + t^2)`, for finitely many times
`t`, form the determinantal point process with the extended Airy kernel. -/
structure IsAiryLineEnsemble {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (A : Ω → ℕ → ℝ → ℝ) : Prop where
  measurable : ∀ k t, Measurable fun ω => A ω k t
  continuous : ∀ᵐ ω ∂P, ∀ k, Continuous (A ω k)
  ordered : ∀ᵐ ω ∂P, ∀ k t, A ω (k + 1) t < A ω k t
  determinantal : ∀ (m n : ℕ) (t : Fin m → ℝ), Function.Injective t →
    ∀ φ : (Fin n → Fin m × ℝ) → ℝ≥0∞, Measurable φ →
      ∫⁻ ω, ∑' q : {q : Fin n → ℕ × Fin m // Function.Injective q},
          φ (fun a => ((q.1 a).2, A ω (q.1 a).1 (t (q.1 a).2) + t (q.1 a).2 ^ 2)) ∂P =
        ∑ j : Fin n → Fin m, ∫⁻ x : Fin n → ℝ, φ (fun a => (j a, x a)) *
          ENNReal.ofReal (Matrix.det (Matrix.of fun a b =>
            airyKernel (t (j a)) (x a) (t (j b)) (x b)))

/-- The last passage value across the lines of `A` from `(x, k - 1)` up to `(z, 0)`. -/
noncomputable def lastPassage (A : ℕ → ℝ → ℝ) (k : ℕ) (x z : ℝ) : ℝ :=
  sSup {v | ∃ τ : ℕ → ℝ, Antitone τ ∧ τ 0 = z ∧ τ k = x ∧
    v = ∑ i ∈ Finset.range k, (A i (τ i) - A i (τ (i + 1)))}

/-- The Airy sheet, Dauvergne–Ortmann–Virág, Definition 1.2. -/
structure IsAirySheet {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (S : Ω → ℝ × ℝ → ℝ) : Prop where
  measurable : ∀ p, Measurable fun ω => S ω p
  continuous : ∀ᵐ ω ∂P, Continuous (S ω)
  stationary : ∀ t : ℝ,
    Measure.map (fun ω p => S ω (p.1 + t, p.2 + t)) P = Measure.map S P
  coupling : ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (P' : Measure Ω') (S' : Ω' → ℝ × ℝ → ℝ)
      (A : Ω' → ℕ → ℝ → ℝ),
    IsProbabilityMeasure P' ∧ IsAiryLineEnsemble P' A ∧ (∀ p, Measurable fun ω => S' ω p) ∧
    Measure.map S' P' = Measure.map S P ∧
    ∀ᵐ ω ∂P', Continuous (S' ω) ∧ (∀ y, S' ω (0, y) = A ω 0 y) ∧
      ∀ x y z : ℚ, 0 < x → ∀ᶠ k : ℕ in atTop,
        lastPassage (A ω) k (-Real.sqrt ((k : ℝ) / (2 * x))) z -
            lastPassage (A ω) k (-Real.sqrt ((k : ℝ) / (2 * x))) y =
          S' ω (x, z) - S' ω (x, y)

/-- The directed landscape, Dauvergne–Ortmann–Virág, Definition 1.4. `L ω (x, s, y, t)` is the
value from `x` at time `s` to `y` at time `t > s`. -/
structure IsDirectedLandscape {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (L : Ω → ℝ × ℝ × ℝ × ℝ → ℝ) : Prop where
  measurable : ∀ p, Measurable fun ω => L ω p
  continuous : ∀ᵐ ω ∂P, ContinuousOn (L ω) {p | p.2.1 < p.2.2.2}
  independent : ∀ (n : ℕ) (s t : Fin n → ℝ), (∀ i, s i < t i) → (∀ i j, i < j → t i ≤ s j) →
    iIndepFun (fun i ω (q : ℝ × ℝ) => L ω (q.1, s i, q.2, t i)) P
  sheet : ∀ (s r : ℝ), 0 < r →
    IsAirySheet P (fun ω q => r⁻¹ * L ω (q.1 * r ^ 2, s, q.2 * r ^ 2, s + r ^ 3))
  composition : ∀ᵐ ω ∂P, ∀ x y r s t : ℝ, r < s → s < t →
    IsGreatest (range fun z => L ω (x, r, z, s) + L ω (z, s, y, t)) (L ω (x, r, y, t))

/-- Two-sided Brownian motion of diffusivity `2`. -/
structure IsBrownian {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (B : Ω → ℝ → ℝ) : Prop where
  measurable : ∀ x, Measurable fun ω => B ω x
  continuous : ∀ᵐ ω ∂P, Continuous (B ω)
  zero : ∀ᵐ ω ∂P, B ω 0 = 0
  independent : ∀ (n : ℕ) (τ : Fin (n + 1) → ℝ), Monotone τ →
    iIndepFun (fun (i : Fin n) ω => B ω (τ i.succ) - B ω (τ i.castSucc)) P
  gaussian : ∀ x y : ℝ, x ≤ y →
    Measure.map (fun ω => B ω y - B ω x) P = gaussianReal 0 (2 * (y - x)).toNNReal

/-- The KPZ fixed point from `h₀`, by the variational formula in the directed landscape `L`:
the value at `y` at time `t > 0`. -/
noncomputable def kpz (h₀ : ℝ → ℝ) (L : ℝ × ℝ × ℝ × ℝ → ℝ) (t y : ℝ) : ℝ :=
  ⨆ x : ℝ, h₀ x + L (x, 0, y, t)

/-- A directed landscape and an independent Brownian motion exist. -/
def LandscapeExists : Prop :=
  ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (L : Ω → ℝ × ℝ × ℝ × ℝ → ℝ)
    (B : Ω → ℝ → ℝ), IsProbabilityMeasure P ∧ IsDirectedLandscape P L ∧ IsBrownian P B ∧
      IndepFun (fun ω p => L ω p) (fun ω x => B ω x) P

/-! ## Convergence from product starts -/

/-- The rule, started from independent fair steps with height `0` at `0`, converges to the KPZ
fixed point from Brownian motion: jointly at the times `0, t₁ < ⋯ < tₙ`, in law, uniformly on
compact sets; also with a bounded continuous density of the start against equilibrium. `d` is the
factor in the time. -/
def EquilibriumLimit {ι : Type} [LinearOrder ι] (R : Rule ι) (d : ℝ) : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (L : Ω → ℝ × ℝ × ℝ × ℝ → ℝ) (B : Ω → ℝ → ℝ),
    IsDirectedLandscape P L → IsBrownian P B →
    IndepFun (fun ω p => L ω p) (fun ω x => B ω x) P →
    ∀ (n : ℕ) (t : Fin n → ℝ), (∀ i, 0 < t i) → StrictMono t →
    ∃ Y : Ω → Fin (n + 1) → C(ℝ, ℝ),
      (∀ᵐ ω ∂P, ∀ x, Y ω 0 x = B ω x ∧ ∀ i : Fin n, Y ω i.succ x = kpz (B ω) (L ω) (t i) x) ∧
      (∀ F : (Fin (n + 1) → C(ℝ, ℝ)) →ᵇ ℝ,
        Tendsto (fun T => ∫ ω, F (heightVector R d T t ω) ∂(fairLaw.prod (clockLaw ι)))
          atTop (𝓝 (∫ ω, F (Y ω) ∂P))) ∧
      ∀ ρ : C(ℝ, ℝ) →ᵇ ℝ, (∀ f, 0 ≤ ρ f) → (∫ ω, ρ (Y ω 0) ∂P) ≠ 0 →
        ∀ F : (Fin (n + 1) → C(ℝ, ℝ)) →ᵇ ℝ,
          Tendsto (fun T =>
              (∫ ω, ρ (heightVector R d T t ω 0) * F (heightVector R d T t ω)
                  ∂(fairLaw.prod (clockLaw ι))) /
                ∫ ω, ρ (heightVector R d T t ω 0) ∂(fairLaw.prod (clockLaw ι)))
            atTop (𝓝 ((∫ ω, ρ (Y ω 0) * F (Y ω) ∂P) / ∫ ω, ρ (Y ω 0) ∂P))

/-! ## Exclusion processes of finite range -/

/-- The exclusion process in which a particle jumps from `x` to `x + v` at rate `p v`, if `x + v`
is empty. A move of type `v` at `x` exchanges the particle at `x` with the hole at `x + v`. -/
noncomputable def exclusion (p : ℤ →₀ ℝ≥0) : Rule ℤ where
  types := p.support
  flip v := {0, v}
  rate v η := if η 0 = true ∧ η v = false then (p v : ℝ) else 0
  bound := ∑ v ∈ p.support, (p v : ℝ)

/-- The mean jump `d = ∑ v p(v)`. -/
noncomputable def drift (p : ℤ →₀ ℝ≥0) : ℝ := ∑ v ∈ p.support, (v : ℝ) * (p v : ℝ)

/-- The reflected jump law `v ↦ p(-v)`. -/
noncomputable def mirror (p : ℤ →₀ ℝ≥0) : ℤ →₀ ℝ≥0 :=
  Finsupp.equivMapDomain (Equiv.neg ℤ) p

/-- `p` after the reflection that makes the drift positive. -/
noncomputable def oriented (p : ℤ →₀ ℝ≥0) : ℤ →₀ ℝ≥0 :=
  if 0 < drift p then p else mirror p

/-- The jumps that can occur, in either direction, generate `ℤ`. -/
def Generates (p : ℤ →₀ ℝ≥0) : Prop :=
  AddSubgroup.closure {v : ℤ | 0 < p v + p (-v)} = ⊤

/-- **Equilibrium.** Every exclusion process of finite range with drift, whose jumps generate `ℤ`,
started at density one half, has the KPZ fixed point as its limit. -/
def ExclusionEquilibriumStatement : Prop :=
  LandscapeExists ∧
    ∀ p : ℤ →₀ ℝ≥0, drift p ≠ 0 → Generates p →
      EquilibriumLimit (exclusion (oriented p)) |drift p|

/-- **Every start of linear growth.** `η T` and `a T` are the configuration and the height at `0`
at the start of the process number `T`. Here the positive jumps alone generate `ℤ` as a group, and
the drift is positive (otherwise mirror the line). -/
def ExclusionEveryStartStatement : Prop :=
  ∀ p : ℤ →₀ ℝ≥0, 0 < drift p → AddSubgroup.closure {v : ℤ | 0 < p v} = ⊤ →
    ∀ (η : ℝ → Config) (a : ℝ → ℤ), (∀ T, Even (a T)) →
    ∀ (A : ℝ), (∀ᶠ T in atTop, ∀ X,
        |rescale T 0 (heightOf (η T) (a T)) X| ≤ A * (1 + |X|)) →
    ∀ h₀ : C(ℝ, ℝ), (∀ K : ℝ, TendstoUniformlyOn
        (fun T => rescale T 0 (heightOf (η T) (a T))) h₀ atTop (Icc (-K) K)) →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (L : Ω → ℝ × ℝ × ℝ × ℝ → ℝ), IsDirectedLandscape P L →
    ∀ (n : ℕ) (X t : Fin n → ℝ), (∀ i, 0 < t i) →
    ∀ F : (Fin n → ℝ) →ᵇ ℝ,
      Tendsto (fun T => ∫ ω, F (fun i =>
          - scaledHeight (exclusion p) (drift p) T ω (η T) (a T) (t i) (X i))
            ∂(clockLaw ℤ))
        atTop (𝓝 (∫ ω, F (fun i => kpz (fun x => - h₀ x) (L ω) (t i) (X i)) ∂P))

/-- **Random starts**, independent of the clocks, whose rescaled height divided by `1 + |X|`
converges in law in the uniform norm (with lower integrals, as the functions need not be
measurable) to a random element `G` with separable range. -/
def ExclusionRandomStartStatement : Prop :=
  ∀ p : ℤ →₀ ℝ≥0, 0 < drift p → AddSubgroup.closure {v : ℤ | 0 < p v} = ⊤ →
    ∀ μ : ℝ → Measure (Config × ℤ), (∀ T, IsProbabilityMeasure (μ T)) →
    (∀ T, ∀ᵐ s ∂(μ T), Even s.2) →
    ∀ W : ℝ → Config × ℤ → (ℝ →ᵇ ℝ),
      (∀ T s X, W T s X = rescale T 0 (heightOf s.1 s.2) X / (1 + |X|)) →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (L : Ω → ℝ × ℝ × ℝ × ℝ → ℝ) (G : Ω → (ℝ →ᵇ ℝ)),
      IsDirectedLandscape P L → AEStronglyMeasurable G P →
      IndepFun (fun ω p => L ω p) (fun ω x => G ω x) P →
      (∀ F : (ℝ →ᵇ ℝ) →ᵇ ℝ≥0,
        Tendsto (fun T => ∫⁻ s, (F (W T s) : ℝ≥0∞) ∂(μ T))
          atTop (𝓝 (∫⁻ ω, (F (G ω) : ℝ≥0∞) ∂P))) →
    ∀ (n : ℕ) (X t : Fin n → ℝ), (∀ i, 0 < t i) →
    ∀ F : (Fin n → ℝ) →ᵇ ℝ,
      Tendsto (fun T => ∫ w, F (fun i =>
          - scaledHeight (exclusion p) (drift p) T w.2 w.1.1 w.1.2 (t i) (X i))
            ∂((μ T).prod (clockLaw ℤ)))
        atTop (𝓝 (∫ ω, F (fun i =>
          kpz (fun x => -((1 + |x|) * G ω x)) (L ω) (t i) (X i)) ∂P))

/-! ## More general rules `L + V` -/

/-- A pattern of the sites `0, …, m` of a window. -/
abbrev Pattern (m : ℕ) : Type := Fin (m + 1) → Bool

/-- The pattern of `η` in the window at `y`. -/
def window (m : ℕ) (y : ℤ) (η : Config) : Pattern m := fun i => η (y + (i : ℕ))

/-- The changes a move can make, counted from its leftmost changed site: the words `w` with
`w 0 = true`. -/
def moveTypes (m : ℕ) : Finset (Lex (Pattern m)) :=
  Finset.univ.filter fun w => ofLex w 0 = true

/-- The sites changed by a move of type `w`. -/
def moveSites (m : ℕ) (w : Lex (Pattern m)) : Finset ℤ :=
  (Finset.univ.filter fun i => ofLex w i = true).image fun i : Fin (m + 1) => ((i : ℕ) : ℤ)

/-- The rate, in the rule `L + V`, of the move that changes the sites of type `w` at `0`: the jump
of a particle from `0` to an empty site `1` (that is `L`), plus the entries of `V` of all windows
that contain the changed sites. -/
noncomputable def generalRate (m : ℕ) (V : Pattern m → Pattern m → ℝ)
    (w : Lex (Pattern m)) (η : Config) : ℝ :=
  (if moveSites m w = {0, 1} ∧ η 0 = true ∧ η 1 = false then 1 else 0) +
    ∑ y ∈ Finset.Icc (-(m : ℤ)) 0,
      if ∀ d ∈ moveSites m w, d ∈ Finset.Icc y (y + m) then
        V (window m y η) (window m y (flipSites η (moveSites m w)))
      else 0

/-- The rule `L + V`: `L` is the totally asymmetric exclusion process, and `V` is the sum of all
shifts of the matrix `V` on the patterns of a window. -/
noncomputable def generalRule (m : ℕ) (V : Pattern m → Pattern m → ℝ) : Rule (Lex (Pattern m)) where
  types := moveTypes m
  flip := moveSites m
  rate := generalRate m V
  bound := 1 + (m + 1) * ∑ u, ∑ v, |V u v|

open scoped Classical in
/-- The rate of `L + V` from the configuration `η` to the configuration `ζ`. -/
noncomputable def moveRate (m : ℕ) (V : Pattern m → Pattern m → ℝ) (η ζ : Config) : ℝ :=
  ∑ᶠ q : ℤ × Lex (Pattern m),
    if q.2 ∈ moveTypes m ∧ ζ = flipSites η ((moveSites m q.2).image fun d => q.1 + d) then
      generalRate m V q.2 (fun y => η (q.1 + y))
    else 0

/-- The conditions (V1), (V2), (V3). -/
structure Admissible (m : ℕ) (V : Pattern m → Pattern m → ℝ) : Prop where
  one_le : 1 ≤ m
  /-- (V1): `V` connects only patterns with the same number of particles, that is, paths with the
  same ends. -/
  sameClass : ∀ u v : Pattern m,
    (Finset.univ.filter fun i => u i = true).card ≠
      (Finset.univ.filter fun i => v i = true).card → V u v = 0
  /-- (V2), rows. -/
  rows : ∀ u, ∑ v, V u v = 0
  /-- (V2), columns. -/
  columns : ∀ v, ∑ u, V u v = 0
  /-- (V3), first part: the rates of `L + V` are nonnegative. -/
  nonneg : ∀ w ∈ moveTypes m, ∀ η, 0 ≤ generalRate m V w η
  /-- (V3), second part: the symmetric part can make every exchange of two neighbours by a bounded
  chain of moves of rate bounded below, inside a bounded set. -/
  irreducible : ∃ (n₂ : ℕ) (ε : ℝ), 0 < ε ∧ ∀ (η : Config) (x : ℤ), η x ≠ η (x + 1) →
    ∃ l : ℕ, l ≤ n₂ ∧ ∃ ζ : ℕ → Config, ζ 0 = η ∧ ζ l = flipSites η {x, x + 1} ∧
      ∀ i < l, (∀ y, ζ (i + 1) y ≠ ζ i y → y ∈ Finset.Icc (x - n₂) (x + n₂)) ∧
        ε ≤ (moveRate m V (ζ i) (ζ (i + 1)) + moveRate m V (ζ (i + 1)) (ζ i)) / 2

/-- **More general rules**, from equilibrium and from densities against it. -/
def GeneralEquilibriumStatement : Prop :=
  ∀ (m : ℕ) (V : Pattern m → Pattern m → ℝ), Admissible m V →
    EquilibriumLimit (generalRule m V) 1

/-- **More general rules**, from corner starts: drifts `a' T^(-1/3)` left and `b' T^(-1/3)` right
of `0`. The limit starts from Brownian motion with drift. -/
def GeneralCornerStatement : Prop :=
  ∀ (m : ℕ) (V : Pattern m → Pattern m → ℝ), Admissible m V → ∀ a' b' : ℝ, a' ≠ b' →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (L : Ω → ℝ × ℝ × ℝ × ℝ → ℝ) (B : Ω → ℝ → ℝ),
      IsDirectedLandscape P L → IsBrownian P B →
      IndepFun (fun ω p => L ω p) (fun ω x => B ω x) P →
    ∀ (n : ℕ) (X t : Fin n → ℝ), (∀ i, 0 ≤ t i) →
    ∀ F : (Fin n → ℝ) →ᵇ ℝ,
      let h₀ := fun ω x => B ω x - 2 ^ (2 / 3 : ℝ) * (if x < 0 then a' else b') * x
      Tendsto (fun T => ∫ w, F (fun i =>
          - scaledHeight (generalRule m V) 1 T w.2 w.1 0 (t i) (X i))
            ∂((cornerLaw (a' * T ^ (-(1 / 3 : ℝ))) (b' * T ^ (-(1 / 3 : ℝ)))).prod
              (clockLaw (Lex (Pattern m)))))
        atTop (𝓝 (∫ ω, F (fun i =>
          if t i = 0 then h₀ ω (X i) else kpz (h₀ ω) (L ω) (t i) (X i)) ∂P))

-- END SHARED BLOCK

end FiniteRangeExclusion
