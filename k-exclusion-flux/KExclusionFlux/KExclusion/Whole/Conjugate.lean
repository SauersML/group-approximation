/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import KExclusionFlux.KExclusion.Whole.Statement

/-!
# The flux in Seppäläinen's paper: definition, and the statement that it is our flux

This file contains definitions only.  `SameFlux` and `PaperFluxStrictlyConcave` are statements, for
every whole number `K ≥ 1`.  Whether they are proved is not said here.

`KExclusion/Whole/Statement` defines the flux by the crossings from evenly spread starts.  The paper
with the question defines it in another way: T. Seppäläinen, "Second class particles as microscopic
characteristics in totally asymmetric nearest-neighbor K-exclusion processes", Trans. Amer. Math.
Soc. 353 (2001), 4801-4829, arXiv:math/0009040.  Its definition has three steps, which are copied
here one by one.

*The processes `ξ^k`* (Section 4.1, after Lemma 4.1).  At the start `ξ^k(i, 0)` is `0` for `i ≥ 0`
and `-K i` for `i < 0`.  "Dynamically, at epochs `t` of `D_{i+k}`,

`ξ^k(i, t) = min {ξ^k(i, t-) + 1, ξ^k(i-1, t-), ξ^k(i+1, t-) + K}`."

Here `D_i` are independent Poisson processes with rate one; at each epoch of `D_i` a jump from the
place `i` to the place `i + 1` is attempted (Section 2.1).  So `D_i` is the clock of the bond `i`.

*The function `g`* (Section 5, formula (5.2)).  "The following statements all hold almost surely:
[...]

`lim (1/n) ξ^{[nr]}([nx], nt) = t g(x/t)` for all `x, r ∈ ℝ` and `t > 0`",

and "this limit defines `g`".  Here `[x]` is
read as the largest whole number that is at most `x`.

*The flux `f`* (Section 5, after (5.3)).  "Lastly, `f` is defined as the conjugate of `g`".  The two
are related by formula (2.8): `g(x)` is the supremum of `f(ρ) - x ρ` over `0 ≤ ρ ≤ K`.  So `f(ρ)` is
the infimum of `g(x) + x ρ` over all real `x`.

`SameFlux` says: almost surely there is exactly one process `ξ^k` for each `k`; there is exactly one
function `g` with (5.2); (2.8) holds with our flux in the place of `f`; and on `[0, K]` our flux is
the conjugate of `g`.

`PaperFluxStrictlyConcave` speaks about the `f` of the paper alone (`IsPaperFlux`), without our
flux: there is such a function, and every such function is strictly concave on `[0, K]`.  That there
is only one such function on `[0, K]` follows from `SameFlux`.  For `2 ≤ K < ∞` the paper expects
strict concavity (after (2.6)) and leaves it open (Section 2.3.4).

*What is not stated.*  The case without a bound on the number of particles at a place, `K = ∞`, is
not treated.  By Theorem 1 of the paper the same `f` stands in the equation for the density
on large scales.  That is a theorem of the paper about its `f`, not its definition, and it is not
part of this statement.
-/

@[expose] public section

set_option autoImplicit false

open Filter MeasureTheory Set
open scoped NNReal Topology

namespace KExclusionFlux.KExclusion.Whole

/-! ### The processes `ξ^k` -/

/-- The start of the processes `ξ^k`: `0` at the places `i ≥ 0` and `-K i` at the places `i < 0`. -/
def wedge (K : ℕ) (i : ℤ) : ℤ :=
  if 0 ≤ i then 0 else -(K * i)

/-- `ξ` is the process `ξ^k` for the reading `ω` of the clocks.  The number at the place `i` changes
only when the bond `i + k` rings.  At a ring it becomes the least of three numbers just before the
ring: its own plus one, that on the left, and that on the right plus `K`. -/
structure WedgeRuns (K : ℕ) (k : ℤ) (ω : Clocks) (ξ : ℝ≥0 → ℤ → ℤ) : Prop where
  start : ∀ i, ξ 0 i = wedge K i
  still : ∀ i s t, s ≤ t → (∀ r, s < r → r ≤ t → ¬ RingsAt ω (i + k) r) → ξ t i = ξ s i
  ring : ∀ i t, RingsAt ω (i + k) t →
    ∀ᶠ s in 𝓝[<] t, ξ t i = min (ξ s i + 1) (min (ξ s (i - 1)) (ξ s (i + 1) + K))

/-- Almost surely the clocks determine all processes `ξ^k`. -/
def WedgesExist (K : ℕ) : Prop :=
  ∀ᵐ ω ∂law, ∀ k, ∃! ξ, WedgeRuns K k ω ξ

/-! ### The function `g` -/

/-- Formula (5.2), which defines `g`: almost surely `ξ^{[nr]}([nx], nt) / n` tends to `t g(x/t)`,
for all real `x` and `r` and all `t > 0`. -/
def IsShape (K : ℕ) (g : ℝ → ℝ) : Prop :=
  ∀ᵐ ω ∂law, ∀ ξ : ℤ → ℝ≥0 → ℤ → ℤ, (∀ k, WedgeRuns K k ω (ξ k)) →
    ∀ (x r : ℝ) (t : ℝ≥0), 0 < t →
      Tendsto (fun n : ℕ ↦ (ξ ⌊n * r⌋ (n * t) ⌊n * x⌋ : ℝ) / n) atTop (𝓝 (t * g (x / t)))

/-! ### The flux of the paper -/

/-- `f` is the conjugate of `g` on `[0, K]`: `f ρ` is the infimum of `g x + x * ρ` over all
real `x`. -/
def IsConjugate (K : ℕ) (g f : ℝ → ℝ) : Prop :=
  ∀ ρ ∈ Icc (0 : ℝ) K, IsGLB (range fun x : ℝ ↦ g x + x * ρ) (f ρ)

/-- `f` is the flux of the paper, on `[0, K]`: the conjugate of a function `g` with (5.2). -/
def IsPaperFlux (K : ℕ) (f : ℝ → ℝ) : Prop :=
  ∃ g : ℝ → ℝ, IsShape K g ∧ IsConjugate K g f

/-- **Our flux is the flux of the paper.** -/
def SameFlux : Prop :=
  ∀ K : ℕ, 1 ≤ K → WedgesExist K ∧ ∃ g : ℝ → ℝ, IsShape K g ∧ (∀ g', IsShape K g' → g' = g) ∧
    (∀ x, IsLUB ((fun ρ ↦ flux K ρ - x * ρ) '' Icc (0 : ℝ) K) (g x)) ∧ IsConjugate K g (flux K)

/-- **The flux of the paper is strictly concave.** -/
def PaperFluxStrictlyConcave : Prop :=
  ∀ K : ℕ, 1 ≤ K → (∃ f, IsPaperFlux K f) ∧
    ∀ f, IsPaperFlux K f → StrictConcaveOn ℝ (Icc (0 : ℝ) K) f

end KExclusionFlux.KExclusion.Whole
