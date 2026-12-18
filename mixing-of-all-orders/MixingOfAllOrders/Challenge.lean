/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Topology.Instances.Matrix

/-!
# Mixing of all orders for actions of `ℝⁿ` and of connected groups of matrices

A group acts on a probability space and preserves the measure. The action is *mixing* if any two
events become independent when one of them is looked at a long time later. It is *mixing of all
orders* if the same holds for any number of events, looked at at times that are far from each
other. Does the first imply the second? The answer is yes for continuous actions of

* `euclidean_space`: the space `ℝⁿ`, for every `n`;
* `commutative_group`: every commutative, locally compact, second countable group without a compact
  open subgroup;
* `matrix_group`: every connected closed subgroup of `GL_n(ℝ)`, for every `n`.

## The question

V. A. Rokhlin asked it in 1949 for a single transformation. For `ℝⁿ` it is a conjecture of
V. V. Ryzhikov. In *Multiple mixing, 75 years of Rokhlin's problem*, arXiv:2411.07234v2
(12 November 2024), section 3, page 8, he writes:

> One can safely conjecture (the author did this more than 30 years ago in one of his publications)
> that for flows, the Rokhlin problem has positive solution even in the class of R^n-actions.

For translations of homogeneous spaces of Lie groups it is a conjecture of A. N. Starkov, *New
progress in the theory of homogeneous flows*, Russian Math. Surveys 52:4 (1997), page 790:

> Conjecture. The Rokhlin problem has positive solution for all homogeneous actions of the form
> (Γ \ G, F), where F is a closed subgroup of G and Γ is a lattice in G.

`matrix_group` is about all continuous actions, homogeneous or not, but only about those groups `F`
that are connected and isomorphic to a closed subgroup of some `GL_n(ℝ)`.

## What is known

* One transformation, and one real time, which is the case `n = 1` of `euclidean_space`: the answer
  is yes, by OpenAI, *Rokhlin's multiple-mixing problem for one transformation* (23 September 2026),
  Theorem 1.1 and Corollary 8.1. The proof here builds on that paper and on its formal proof.
* One real time on homogeneous spaces, the case `F = ℝ` of Starkov's conjecture: A. N. Starkov,
  Dokl. Akad. Nauk 333 (1993); for all semisimple groups `G`, and not only for the horocycle flow,
  B. Marcus, Invent. Math. 46 (1978), 201-209.
* The real Heisenberg group: A. I. Danilenko, arXiv:1112.5248 (2011), Remark 3.9, reduces it to its
  centre, without a written proof. The centre is one real time, so the answer is yes by OpenAI's
  Corollary 8.1.
* `ℝⁿ` under additional conditions: V. V. Ryzhikov, for example Funct. Anal. Appl. 34:1 (2000),
  73-75. S. V. Tikhonov, Math. Notes 97 (2015), 652-656, excluded the extreme kinds of failure for
  `ℝⁿ`.
* Two commuting transformations: the answer is no, by an example of F. Ledrappier (1978).
* Lie groups with finite centre for which the adjoint representation is a proper map: S. Mozes,
  *Mixing of all orders of Lie groups actions*, Invent. Math. 107 (1992), 235-241, with an erratum,
  Invent. Math. 119 (1995), 399. Semisimple groups with finite centre are of this kind.

## Scope

* The probability space is arbitrary; it need not be a standard one.
* Continuity is assumed in this form: a small time changes a measurable set only by a set of small
  measure. On a standard probability space every action that is measurable in both variables is
  continuous in this sense. Without continuity the answer is no for `n ≥ 2`: Ledrappier's action of
  `ℤ²` gives an action of `ℝⁿ` on a product of copies of his system.
* A time `g` moves a set `A` to its preimage `{x | g • x ∈ A}`. So the times `g i` and `g j` are far
  from each other when `g i * (g j)⁻¹` lies outside a large compact set.
* In a compact group no two times are far from each other. There the assumption of mixing is empty,
  and so is the conclusion for two or more events.
* Noncommutative connected groups that are not isomorphic to a closed group of matrices are not
  covered, for example the universal covering of `SL_2(ℝ)`. Groups that are neither connected nor
  commutative, such as `GL_n(ℝ)` for `n ≥ 2`, and groups with a compact open subgroup, such as
  discrete groups, are not covered either.
-/

@[expose] public section

-- BEGIN SHARED BLOCK (byte-identical in `Challenge.lean` and `CompactForm.lean`)

set_option autoImplicit false

open MeasureTheory Filter
open scoped Topology

namespace MixingOfAllOrders

/-- The group `G` acts on the probability space `(Ω, μ)`, and the action
* preserves the measure,
* is continuous: `μ (A ∩ g⁻¹ A)` tends to `μ A` when `g` tends to `1`,
* is mixing: `μ (A ∩ g⁻¹ B)` tends to `μ A * μ B` when `g` leaves every compact set. -/
structure IsContinuousMixing (G : Type*) {Ω : Type*} [Group G] [TopologicalSpace G]
    [MulAction G Ω] [MeasurableSpace Ω] (μ : Measure Ω) : Prop where
  measurePreserving : ∀ g : G, MeasurePreserving (fun x : Ω => g • x) μ μ
  continuous : ∀ A : Set Ω, MeasurableSet A →
    Tendsto (fun g : G => μ (A ∩ (fun x => g • x) ⁻¹' A)) (𝓝 1) (𝓝 (μ A))
  mixing : ∀ A B : Set Ω, MeasurableSet A → MeasurableSet B →
    Tendsto (fun g : G => μ (A ∩ (fun x => g • x) ⁻¹' B)) (cocompact G) (𝓝 (μ A * μ B))

/-- For any number `k` of events `A i` and any error `ε` there is a compact set `K` of times such
that the events, looked at at times `g i` with `g i * (g j)⁻¹ ∉ K` for `i ≠ j`, are independent up
to the error `ε`. -/
def IsMixingOfAllOrders (G : Type*) {Ω : Type*} [Group G] [TopologicalSpace G]
    [MulAction G Ω] [MeasurableSpace Ω] (μ : Measure Ω) : Prop :=
  ∀ (k : ℕ) (A : Fin k → Set Ω), (∀ i, MeasurableSet (A i)) → ∀ ε : ℝ, 0 < ε →
    ∃ K : Set G, IsCompact K ∧ ∀ g : Fin k → G, (∀ i j, i ≠ j → g i * (g j)⁻¹ ∉ K) →
      |μ.real (⋂ i, (fun x => g i • x) ⁻¹' A i) - ∏ i, μ.real (A i)| < ε

-- END SHARED BLOCK

/-- **Every continuous mixing action of `ℝⁿ` is mixing of all orders.** This is written out without
the two definitions above. The space `ℝⁿ` acts by `v +ᵥ x`, preserves the probability measure `μ`,
and is continuous and mixing. Then for any measurable sets `A i`, finitely many, and any `ε > 0`
there is a distance `R` such that the sets, looked at at times `v i` with mutual distances at least
`R`, are independent up to `ε`. -/
theorem euclidean_space (n : ℕ) {Ω : Type*} [MeasurableSpace Ω]
    [AddAction (EuclideanSpace ℝ (Fin n)) Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hmp : ∀ v : EuclideanSpace ℝ (Fin n), MeasurePreserving (fun x : Ω => v +ᵥ x) μ μ)
    (hcont : ∀ A : Set Ω, MeasurableSet A →
      Tendsto (fun v : EuclideanSpace ℝ (Fin n) => μ (A ∩ (fun x => v +ᵥ x) ⁻¹' A))
        (𝓝 0) (𝓝 (μ A)))
    (hmix : ∀ A B : Set Ω, MeasurableSet A → MeasurableSet B →
      Tendsto (fun v : EuclideanSpace ℝ (Fin n) => μ (A ∩ (fun x => v +ᵥ x) ⁻¹' B))
        (cocompact (EuclideanSpace ℝ (Fin n))) (𝓝 (μ A * μ B)))
    {k : ℕ} {A : Fin k → Set Ω} (hA : ∀ i, MeasurableSet (A i)) {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℝ, ∀ v : Fin k → EuclideanSpace ℝ (Fin n), (∀ i j, i ≠ j → R ≤ ‖v i - v j‖) →
      |μ.real (⋂ i, (fun x => v i +ᵥ x) ⁻¹' A i) - ∏ i, μ.real (A i)| < ε := by
  sorry

/-- **Commutative groups.** Let `G` be a commutative, locally compact, second countable Hausdorff
group without a compact open subgroup. Then every continuous mixing action of `G` on a probability
space is mixing of all orders. -/
theorem commutative_group {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [SecondCountableTopology G] [T2Space G]
    (hG : ∀ H : Subgroup G, IsOpen (H : Set G) → ¬ IsCompact (H : Set G))
    {Ω : Type*} [MeasurableSpace Ω] [MulAction G Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (h : IsContinuousMixing G μ) : IsMixingOfAllOrders G μ := by
  sorry

/-- **Connected groups of matrices.** Let `G` be a closed connected subgroup of `GL_n(ℝ)`. Then
every continuous mixing action of `G` on a probability space is mixing of all orders. -/
theorem matrix_group {n : ℕ} (G : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℝ))
    (hclosed : IsClosed (G : Set (Matrix.GeneralLinearGroup (Fin n) ℝ)))
    (hconn : IsConnected (G : Set (Matrix.GeneralLinearGroup (Fin n) ℝ)))
    {Ω : Type*} [MeasurableSpace Ω] [MulAction G Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (h : IsContinuousMixing G μ) : IsMixingOfAllOrders G μ := by
  sorry

end MixingOfAllOrders
