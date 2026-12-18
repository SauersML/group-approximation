/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MixingOfAllOrders.CompactForm
public import MixingOfAllOrders.MatrixGroups

/-!
# Mixing of all orders: the three theorems

The proofs are in the other files of this folder: `Euclidean.lean` has the theorems on `ℝⁿ` and on
commutative groups, `MatrixGroups.lean` the one on matrices, and `CompactForm.lean` the definitions.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Filter
open scoped Topology

namespace MixingOfAllOrders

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
      |μ.real (⋂ i, (fun x => v i +ᵥ x) ⁻¹' A i) - ∏ i, μ.real (A i)| < ε :=
  mixing_of_all_orders_euclidean n hmp hcont hmix hA hε

/-- **Commutative groups.** Let `G` be a commutative, locally compact, second countable Hausdorff
group without a compact open subgroup. Then every continuous mixing action of `G` on a probability
space is mixing of all orders. -/
theorem commutative_group {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [SecondCountableTopology G] [T2Space G]
    (hG : ∀ H : Subgroup G, IsOpen (H : Set G) → ¬ IsCompact (H : Set G))
    {Ω : Type*} [MeasurableSpace Ω] [MulAction G Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (h : IsContinuousMixing G μ) : IsMixingOfAllOrders G μ :=
  isMixingOfAllOrders_of_tendsto fun _ _ hA =>
    mixing_of_all_orders_of_commGroup hG h.measurePreserving h.continuous h.mixing hA

/-- **Connected groups of matrices.** Let `G` be a closed connected subgroup of `GL_n(ℝ)`. Then
every continuous mixing action of `G` on a probability space is mixing of all orders. -/
theorem matrix_group {n : ℕ} (G : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℝ))
    (hclosed : IsClosed (G : Set (Matrix.GeneralLinearGroup (Fin n) ℝ)))
    (hconn : IsConnected (G : Set (Matrix.GeneralLinearGroup (Fin n) ℝ)))
    {Ω : Type*} [MeasurableSpace Ω] [MulAction G Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (h : IsContinuousMixing G μ) : IsMixingOfAllOrders G μ := by
  have : ConnectedSpace G := isConnected_iff_connectedSpace.1 hconn
  exact isMixingOfAllOrders_of_tendsto fun _ _ hA =>
    mixing_of_all_orders_of_matrices G.subtype hclosed.isClosedEmbedding_subtypeVal
      h.measurePreserving h.continuous h.mixing hA

end MixingOfAllOrders
