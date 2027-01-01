/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Algebra.Exponential

/-!
# From small perturbations to all perturbations: statements

A Markov generator `R₀` is moved along the straight path `(1 - k) R₀ + k R₁` to a generator `R₁`.
Both leave the counting measure on the states invariant.  Both have an energy of at least a constant
times one and the same quadratic form `D`, and the form of their difference is at most a constant
times `D`.  Then the evolution is a contraction of `ℓ²`, not only for real `k` in `[0, 1]` but in a
complex neighbourhood of this interval that depends only on these constants.  So correlations are
bounded analytic functions of `k`, uniformly in the size of the system and in time, and a limit that
is known for small `k` is the limit for all `k` in `[0, 1]`.

* `Vitali`: bounded analytic functions that converge near one point converge everywhere.
* `Contracts`: an operator with nonpositive real part generates contractions.
* `StripIsDomain`, `NonpositiveInStrip`: the neighbourhood of `[0, 1]`, and the sign there.
* `EnergyOfKernel`, `ChainComparison`: how the hypotheses in `EnergyBounds` are obtained for the
  generators of jump processes.
* `FromSmallToAll`: the conclusion, for one time and for several times.

Nothing from the literature is assumed.  The limit for small `k` is a hypothesis of
`FromSmallToAll`, and so is the limit in `N` for each `k` in `[0, 1]`; no limit theorem for a growth
rule is proved here.

Vitali's theorem is classical (G. Vitali 1903, M. B. Porter 1904).  The comparison of
energies along chains is that of P. Diaconis and L. Saloff-Coste.  The use of a complex
neighbourhood of a segment of generators is that of analytic perturbation theory.

They are proved in the other files of this folder.
-/

@[expose] public section

set_option autoImplicit false

open Filter Set Topology

namespace FiniteRangeExclusion.Growth.Analytic

universe u v w

/-! ### Bounded analytic functions -/

/-- **Vitali's theorem** for uniformly bounded functions, along any filter.  Let `U` be open and
connected, and let the functions `F i` be analytic on `U` and bounded there by `C`, for all late
`i`. If `F i z` converges for points `z ≠ z₀` as close to `z₀ ∈ U` as one likes, then `F i`
converges on all of `U`, locally uniformly, and the limit is analytic and bounded by `C`. -/
def Vitali : Prop :=
  ∀ ⦃ι : Type u⦄ ⦃l : Filter ι⦄ [l.NeBot] ⦃U : Set ℂ⦄ ⦃F : ι → ℂ → ℂ⦄ ⦃C : ℝ⦄ ⦃z₀ : ℂ⦄,
    IsOpen U → IsPreconnected U →
    (∀ᶠ i in l, DifferentiableOn ℂ (F i) U ∧ ∀ z ∈ U, ‖F i z‖ ≤ C) → z₀ ∈ U →
    (∃ᶠ z in 𝓝[≠] z₀, ∃ a, Tendsto (fun i ↦ F i z) l (𝓝 a)) →
    ∃ f : ℂ → ℂ, DifferentiableOn ℂ f U ∧ (∀ z ∈ U, ‖f z‖ ≤ C) ∧
      TendstoLocallyUniformlyOn F f l U

/-! ### Contractions -/

section Operators

variable {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The point `k` of the straight path from `A` to `B`, for complex `k`. -/
def mix (A B : H →L[ℂ] H) (k : ℂ) : H →L[ℂ] H :=
  (1 - k) • A + k • B

/-- The evolution with generator `R`, interrupted by the operators in the list:
`exp (t₁ R) M₁ exp (t₂ R) M₂ ⋯` for the list `(t₁, M₁), (t₂, M₂), …`.  For one time this is
`exp (t R)`, with the list `[(t, 1)]`.  For several times the `M`'s are multiplications by bounded
functions. -/
noncomputable def evolve (R : H →L[ℂ] H) (s : List (ℝ × (H →L[ℂ] H))) : H →L[ℂ] H :=
  (s.map fun p ↦ NormedSpace.exp ((p.1 : ℂ) • R) * p.2).prod

/-- The energies of `A` and of `B` are at least `ε * D`, and the quadratic form of `B - A` is at
most `C * D` in absolute value. -/
structure EnergyBounds (A B : H →L[ℂ] H) (D : H → ℝ) (ε C : ℝ) : Prop where
  /-- the energy at the beginning of the path -/
  start : ∀ G, (inner ℂ G (A G)).re ≤ -(ε * D G)
  /-- the energy at its end -/
  finish : ∀ G, (inner ℂ G (B G)).re ≤ -(ε * D G)
  /-- the difference of the two generators -/
  change : ∀ G, ‖inner ℂ G (B G - A G)‖ ≤ C * D G

end Operators

/-- A bounded operator `A` with `Re ⟨x, A x⟩ ≤ 0` for all `x` generates contractions. -/
def Contracts : Prop :=
  ∀ ⦃H : Type v⦄ [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (A : H →L[ℂ] H), (∀ x, (inner ℂ x (A x)).re ≤ 0) →
    ∀ t : ℝ, 0 ≤ t → ‖NormedSpace.exp ((t : ℂ) • A)‖ ≤ 1

/-! ### The neighbourhood of the interval -/

/-- All complex numbers at distance less than `δ` from the interval `[0, 1]`. -/
noncomputable def strip (δ : ℝ) : Set ℂ :=
  Metric.thickening δ (Complex.ofReal '' Icc (0 : ℝ) 1)

/-- The neighbourhood is open, connected, and contains the interval. -/
def StripIsDomain : Prop :=
  ∀ δ : ℝ, 0 < δ → IsOpen (strip δ) ∧ IsPreconnected (strip δ) ∧
    ∀ k ∈ Icc (0 : ℝ) 1, (k : ℂ) ∈ strip δ

/-- On the path from `A` to `B` the real part stays nonpositive for all complex `k` at distance less
than `ε / C` from `[0, 1]`.  The neighbourhood depends on the two constants alone, so it is the same
for systems of all sizes. -/
def NonpositiveInStrip : Prop :=
  ∀ ⦃H : Type v⦄ [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    ⦃A B : H →L[ℂ] H⦄ ⦃D : H → ℝ⦄ ⦃ε C : ℝ⦄, 0 < C → EnergyBounds A B D ε C →
    ∀ k ∈ strip (ε / C), ∀ G, (inner ℂ G (mix A B k G)).re ≤ 0

/-! ### Energies of jump processes -/

/-- A real kernel on a set of states whose rows and columns all have the sum `0`, with a common
bound for the sums of the absolute values.  Example: the generator of a jump process with bounded
rates that leaves the counting measure invariant, with minus the total rate on the diagonal. -/
structure Balanced {Ω : Type u} (q : Ω → Ω → ℝ) (c : ℝ) : Prop where
  /-- the bound is positive -/
  pos : 0 < c
  /-- rows have the sum `0` -/
  row : ∀ x, HasSum (fun y ↦ q x y) 0
  /-- columns have the sum `0` -/
  col : ∀ y, HasSum (fun x ↦ q x y) 0
  /-- rows are bounded -/
  row_le : ∀ x, ∑' y, |q x y| ≤ c
  /-- columns are bounded -/
  col_le : ∀ y, ∑' x, |q x y| ≤ c

/-- A balanced kernel is a bounded operator on `ℓ²`, and the real part of its quadratic form is
minus half the sum of `q x y * |G y - G x| ^ 2`.  The kernel need not be symmetric, and its entries
may have any sign. -/
def EnergyOfKernel : Prop :=
  ∀ ⦃Ω : Type u⦄ ⦃q : Ω → Ω → ℝ⦄ ⦃c : ℝ⦄, Balanced q c →
    ∃ Q : lp (fun _ : Ω ↦ ℂ) 2 →L[ℂ] lp (fun _ : Ω ↦ ℂ) 2, ‖Q‖ ≤ c ∧
      (∀ G x, Q G x = ∑' y, (q x y : ℂ) * G y) ∧
      ∀ G, Summable (fun p : Ω × Ω ↦ q p.1 p.2 * ‖G p.2 - G p.1‖ ^ 2) ∧
        (inner ℂ G (Q G)).re = -(1 / 2 * ∑' p : Ω × Ω, q p.1 p.2 * ‖G p.2 - G p.1‖ ^ 2)

/-- **Comparison along chains.**  Let `r` be nonnegative off the diagonal.  For each `e` let
`γ e 0, …, γ e n` be a chain of states in which each step stays where it is or has a symmetrised
rate of at least `ε`.  Let each pair of different states be step number `i` for at most `m` of the
chains. Then the sum over `e` of the squared differences between the ends of the chains is at most
`n ^ 2 * m / ε` times the sum of `r x y * |G y - G x| ^ 2`. -/
def ChainComparison : Prop :=
  ∀ ⦃Ω : Type u⦄ ⦃E : Type w⦄ ⦃r : Ω → Ω → ℝ⦄ ⦃ε : ℝ⦄ ⦃n m : ℕ⦄ ⦃γ : E → ℕ → Ω⦄ ⦃G : Ω → ℂ⦄,
    (∀ x y, x ≠ y → 0 ≤ r x y) → 0 < ε →
    (∀ e, ∀ i < n, γ e i = γ e (i + 1) ∨
      ε ≤ (r (γ e i) (γ e (i + 1)) + r (γ e (i + 1)) (γ e i)) / 2) →
    (∀ i < n, ∀ x y, x ≠ y → ∀ s : Finset E,
      (∀ e ∈ s, γ e i = x ∧ γ e (i + 1) = y) → s.card ≤ m) →
    Summable (fun p : Ω × Ω ↦ r p.1 p.2 * ‖G p.2 - G p.1‖ ^ 2) →
    Summable (fun e ↦ ‖G (γ e n) - G (γ e 0)‖ ^ 2) ∧
      ε * ∑' e, ‖G (γ e n) - G (γ e 0)‖ ^ 2 ≤
        (n : ℝ) ^ 2 * m * ∑' p : Ω × Ω, r p.1 p.2 * ‖G p.2 - G p.1‖ ^ 2

/-! ### The conclusion -/

/-- **A limit for small `k` is the limit for all `k` in `[0, 1]`.**  `N` is the size of the system
and `T` the time.  For each `N` the generators `A N` and `B N` satisfy `EnergyBounds` with constants
that do not depend on `N`.  The correlation at `(T, N, k)` is
`c T * ⟨f, exp (t₁ R) M₁ ⋯ exp (tₙ R) Mₙ g⟩` with `R = (1 - k) A + k B`, where `f`, `g`, the times
and the operators `M` may depend on `T` and `N`.  The times are at least `0`, and `|c T|` times the
product of all norms is bounded for late `T` and then late `N`.  Suppose
that for each `T` and each `k` in `[0, 1]` the correlation has a limit `φ T k` as `N → ∞`.  If then
`φ T k` tends to `a` as `T → ∞` for all `k` in some interval `[0, k₁]`, `k₁ > 0`, with the same `a`,
it does so for all `k` in `[0, 1]`.

The two limits are taken along any two filters `lN`, `lT`. -/
def FromSmallToAll : Prop :=
  ∀ ⦃τ : Type u⦄ ⦃ν : Type w⦄ ⦃lT : Filter τ⦄ ⦃lN : Filter ν⦄ [lT.NeBot] [lN.NeBot]
    ⦃H : ν → Type v⦄ [∀ N, NormedAddCommGroup (H N)] [∀ N, InnerProductSpace ℂ (H N)]
    [∀ N, CompleteSpace (H N)] ⦃A B : ∀ N, H N →L[ℂ] H N⦄ ⦃D : ∀ N, H N → ℝ⦄ ⦃ε C K k₁ : ℝ⦄
    ⦃c : τ → ℝ⦄ ⦃f g : τ → ∀ N, H N⦄ ⦃s : τ → ∀ N, List (ℝ × (H N →L[ℂ] H N))⦄
    ⦃φ : τ → ℝ → ℂ⦄ ⦃a : ℂ⦄,
    0 < ε → 0 < C → (∀ N, EnergyBounds (A N) (B N) (D N) ε C) →
    (∀ T N, ∀ p ∈ s T N, 0 ≤ p.1) →
    (∀ᶠ T in lT, ∀ᶠ N in lN,
      |c T| * (‖f T N‖ * (((s T N).map fun p ↦ ‖p.2‖).prod * ‖g T N‖)) ≤ K) →
    (∀ᶠ T in lT, ∀ k ∈ Icc (0 : ℝ) 1,
      Tendsto (fun N ↦ (c T : ℂ) * inner ℂ (f T N) (evolve (mix (A N) (B N) k) (s T N) (g T N)))
        lN (𝓝 (φ T k))) →
    0 < k₁ → (∀ k ∈ Icc (0 : ℝ) k₁, Tendsto (fun T ↦ φ T k) lT (𝓝 a)) →
    ∀ k ∈ Icc (0 : ℝ) 1, Tendsto (fun T ↦ φ T k) lT (𝓝 a)

end FiniteRangeExclusion.Growth.Analytic
