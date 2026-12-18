/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Convex.Function
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.ProductMeasure

/-!
# The definitions of the statement

The block below is the same as in `Challenge.lean`.
-/

@[expose] public section

-- BEGIN SHARED BLOCK (byte-identical in `KExclusionFlux/Challenge.lean` and `KExclusionFlux/Defs.lean`)

set_option autoImplicit false

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace KExclusionFlux

/-! ## The attempts to jump -/

/-- What a clock shows in a stretch of time: how often it rings, and the times, in no particular
order. -/
abbrev Reading : Type :=
  Σ k : ℕ, (Fin k → ℝ)

/-- The law of a Poisson process whose mean number of points in a set `A` is `ν A`: there are `k`
points, and they lie in `A₁, …, A_k`, with probability `exp (-ν ℝ) * ν A₁ * ⋯ * ν A_k / k!`. -/
noncomputable def poisson (ν : Measure ℝ) : Measure Reading :=
  Measure.sum fun k : ℕ ↦
    (ENNReal.ofReal (Real.exp (-ν.real univ)) / (k.factorial : ℝ≥0∞)) •
      (Measure.pi fun _ : Fin k ↦ ν).map (@Sigma.mk ℕ (fun k ↦ Fin k → ℝ) k)

/-- All attempts. The entry `(i, n)` lists the points of `D_i` in the time from `n` to `n + 1`. -/
abbrev Clocks : Type :=
  ℤ × ℕ → Reading

/-- The law of the family `{D_i : i ∈ ℤ}`, [S], Section 4.1 (Section 2.1 says the same in slightly
different words): "a collection of mutually independent rate 1 Poisson jump time processes on the
time line (0,∞)". Each process is put together from independent ones on the stretches from `n` to
`n + 1`. -/
noncomputable def law : Measure Clocks :=
  Measure.infinitePi fun e : ℤ × ℕ ↦ poisson (volume.restrict (Ioc (e.2 : ℝ) (e.2 + 1)))

/-- `t` is an epoch of `D_i`, [S], Section 2.1: "At each epoch of D_i a jump from site i to site i+1
is attempted". -/
def Epoch (ω : Clocks) (i : ℤ) (t : ℝ≥0) : Prop :=
  ∃ (n : ℕ) (k : Fin (ω (i, n)).1), (ω (i, n)).2 k = t

/-! ## The flux `f` as it is defined in the paper -/

/-- The start `ξ^k(i, 0)`, [S], Section 4.1, the formula after (4.6): `0` for `i ≥ 0` and `-K i` for
`i < 0`. It does not depend on `k`. -/
def wedge (K : ℕ) (i : ℤ) : ℤ :=
  if 0 ≤ i then 0 else -(K * i)

/-- `ξ` is the process `ξ^k`, [S], Section 4.1, the formulas before (4.7): "at epochs t of D_{i+k},
ξ^k(i,t) = min{ξ^k(i,t-)+1, ξ^k(i-1,t-), ξ^k(i+1,t-)+K}". Between the epochs of `D_{i+k}` the number
`ξ^k(i, t)` stays (`still`), and at an epoch `t-` stands for all times shortly before `t`
(`jump`). -/
structure WedgeRuns (K : ℕ) (k : ℤ) (ω : Clocks) (ξ : ℝ≥0 → ℤ → ℤ) : Prop where
  start : ∀ i, ξ 0 i = wedge K i
  still : ∀ i s t, s ≤ t → (∀ r, s < r → r ≤ t → ¬ Epoch ω (i + k) r) → ξ t i = ξ s i
  jump : ∀ i t, Epoch ω (i + k) t →
    ∀ᶠ s in 𝓝[<] t, ξ t i = min (ξ s i + 1) (min (ξ s (i - 1)) (ξ s (i + 1) + K))

/-- `g` is the function defined by [S], (5.2): almost surely "lim_{n→∞} (1/n) ξ^{[nr]}([nx], nt) =
t g(x/t) for all x, r ∈ ℝ and t > 0". Here `[x]` is read as the largest whole number that is at
most `x`. -/
def IsShape (K : ℕ) (g : ℝ → ℝ) : Prop :=
  ∀ᵐ ω ∂law, ∀ ξ : ℤ → ℝ≥0 → ℤ → ℤ, (∀ k, WedgeRuns K k ω (ξ k)) →
    ∀ (x r : ℝ) (t : ℝ≥0), 0 < t →
      Tendsto (fun n : ℕ ↦ (ξ ⌊n * r⌋ (n * t) ⌊n * x⌋ : ℝ) / n) atTop (𝓝 (t * g (x / t)))

/-- `f` is the conjugate of `g` on `[0, K]`. By [S], (2.8), `g(x)` is the supremum of `f(ρ) - x ρ`
over `0 ≤ ρ ≤ K`; so `f(ρ)` is the infimum of `g(x) + x ρ` over all real `x`. -/
def IsConjugate (K : ℕ) (g f : ℝ → ℝ) : Prop :=
  ∀ ρ ∈ Icc (0 : ℝ) K, IsGLB (range fun x : ℝ ↦ g x + x * ρ) (f ρ)

/-- **`f` is the flux**, [S], Section 5, after (5.3): "f is defined as the conjugate of g". Only the
values on `[0, K]` matter. -/
def IsFlux (K : ℕ) (f : ℝ → ℝ) : Prop :=
  ∃ g : ℝ → ℝ, IsShape K g ∧ IsConjugate K g f

-- END SHARED BLOCK

end KExclusionFlux
