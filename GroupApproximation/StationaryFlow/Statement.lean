import Mathlib

/-!
# Stationary flows of divergence one: the statements

Let `G` be a group and `S` a finite set of generators.  The Cayley graph has the vertices `g : G`
and the edges from `g` to `g * s`, for `s ∈ S`; the group acts on it by multiplication from the
left.  A random flow gives every edge a real number `v g s ω`, the amount that runs from `g` to
`g * s` (a negative number runs the other way).  It is stationary if the joint law of all these
numbers does not change under translation by the group.

If the numbers have a finite first moment, then the divergence has mean zero.  Without this it can
be `1` almost surely, at every vertex: everything is sent to infinity.  B. Weiss (1997) found this
phenomenon, and B. Tsirelson (arXiv:0709.1270, 2007) gave a short construction on `ℤ²`, in which
the tail of the flow is `O(1/√C)`.  Tsirelson's Question 1 asks whether `E √|v| < ∞` is possible.

This file holds only definitions and statements.

* `LowerBound`: if the balls have at most `C n ^ D` elements, then a stationary flow with divergence
  `1` has an infinite moment of every order `p ≥ 1 - 1 / D`, on the edges of at least one generator.
  The order `1 - 1 / D` itself is included.
* `LowerBoundAction`: the same for a measure-preserving action on a probability space.
* `TsirelsonQuestionOne`: the question on `ℤ²`, in elementary words.  `LowerBound` says no.
-/

open MeasureTheory
open scoped Pointwise

namespace GroupApproximation.StationaryFlow

universe u w

variable {G : Type u} [Group G] {Ω : Type w}

open Classical in
/-- The ball of radius `n` in the word metric of `S`: all products of `n` factors, each of which is
`1`, an element of `S` or the inverse of one. -/
noncomputable def ball (S : Finset G) (n : ℕ) : Finset G :=
  (insert 1 (S ∪ S⁻¹)) ^ n

/-- The divergence at the vertex `g`: for every generator `s`, what leaves along the edge from `g`
to `g * s`, minus what arrives along the edge from `g * s⁻¹` to `g`. -/
def divergence (S : Finset G) (v : G → G → Ω → ℝ) (g : G) (ω : Ω) : ℝ :=
  ∑ s ∈ S, (v g s ω - v (g * s⁻¹) s ω)

/-- `v` is a stationary random flow on the Cayley graph of `S`: every edge carries a random
variable, and the joint law of all of them is invariant under left translation by every `h`.
Nothing is said about `v g s` for `s ∉ S`, and no moment is assumed. -/
structure IsStationaryFlow [MeasurableSpace Ω] (S : Finset G) (μ : Measure Ω)
    (v : G → G → Ω → ℝ) : Prop where
  measurable : ∀ g, ∀ s ∈ S, Measurable (v g s)
  shift : ∀ h : G, μ.map (fun ω (e : G × S) ↦ v (h * e.1) e.2 ω) =
    μ.map (fun ω (e : G × S) ↦ v e.1 e.2 ω)

/-- **The price of sending everything to infinity, lower bound.**  If the balls of radius `n ≥ 1`
have at most `C n ^ D` elements, `D ≥ 1`, and a stationary flow has divergence `1` almost surely,
then for every `p ≥ 1 - 1 / D` there is at least one generator `s` such that the value on the edges
from `g` to `g * s` has an infinite moment of order `p`.  By stationarity `g = 1` is enough.

That `S` generates `G` is not needed.  For `D = 1` and `p = 0` the moment is always finite, so
there is no such flow at all. -/
def LowerBound : Prop :=
  ∀ (G : Type u) [Group G] (S : Finset G) (C D p : ℝ), 1 ≤ D → 1 - 1 / D ≤ p →
    (∀ n : ℕ, 1 ≤ n → ((ball S n).card : ℝ) ≤ C * (n : ℝ) ^ D) →
    ∀ (Ω : Type w) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (v : G → G → Ω → ℝ), IsStationaryFlow S μ v →
      (∀ g, ∀ᵐ ω ∂μ, divergence S v g ω = 1) →
      ¬ ∀ s ∈ S, Integrable (fun ω ↦ |v 1 s ω| ^ p) μ

/-- The lower bound for an action.  Let `G` act on a probability space and preserve the measure.
Then `1` is not a sum of differences `f s - f s ∘ s` over `s ∈ S`, with all `f s` of finite moment
of order `p ≥ 1 - 1 / D`.  Here `f s ω` is the flow from `1` to `s`, and `f s (g⁻¹ • ω)` the one
from `g` to `g * s`.  With `S⁻¹` in the place of `S`, which has the same balls, this is the equation
`∑ s, (h s ω - h s (s⁻¹ • ω)) = 1`. -/
def LowerBoundAction : Prop :=
  ∀ (G : Type u) [Group G] (S : Finset G) (C D p : ℝ), 1 ≤ D → 1 - 1 / D ≤ p →
    (∀ n : ℕ, 1 ≤ n → ((ball S n).card : ℝ) ≤ C * (n : ℝ) ^ D) →
    ∀ (Ω : Type w) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] [MulAction G Ω]
      [MeasurableConstSMul G Ω] [SMulInvariantMeasure G Ω μ] (f : G → Ω → ℝ),
      (∀ s ∈ S, Measurable (f s)) →
      (∀ᵐ ω ∂μ, ∑ s ∈ S, (f s ω - f s (s • ω)) = 1) →
      ¬ ∀ s ∈ S, Integrable (fun ω ↦ |f s ω| ^ p) μ

/-- Tsirelson's Question 1 (arXiv:0709.1270): is `E √|v| < ∞` compatible with `div v = 1`, for a
stationary random vector field on the graph `ℤ²`?  Here `a x` is the value on the edge from `x` to
`x + (1, 0)` and `b x` the value on the edge from `x` to `x + (0, 1)`.

The paper asks this after restricting to integer-valued fields.  Here all real values are allowed,
so a "no" to this question answers the printed one, while a "yes" would not. -/
def TsirelsonQuestionOne : Prop :=
  ∃ (Ω : Type w) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
    (a b : ℤ × ℤ → Ω → ℝ),
    (∀ x, Measurable (a x)) ∧ (∀ x, Measurable (b x)) ∧
    (∀ h : ℤ × ℤ, μ.map (fun ω x ↦ (a (h + x) ω, b (h + x) ω)) =
      μ.map (fun ω x ↦ (a x ω, b x ω))) ∧
    (∀ x, ∀ᵐ ω ∂μ, (a x ω - a (x - (1, 0)) ω) + (b x ω - b (x - (0, 1)) ω) = 1) ∧
    (∀ x, Integrable (fun ω ↦ √|a x ω|) μ) ∧ ∀ x, Integrable (fun ω ↦ √|b x ω|) μ

end GroupApproximation.StationaryFlow
