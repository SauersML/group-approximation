module

public import Mathlib

/-!
# Time in a countable topological group

`Γ` is a countable group with a topology. It is not assumed to be commutative. A family
`t : Γ → Y → Y` of maps is a left action: `t (g * h) = t g ∘ t h`. The topology of `Γ` says what
a small time is, a filter on `Γ` says what a time far away is.
-/

@[expose] public section

namespace MixingOfAllOrders

open MeasureTheory Filter
open scoped Topology

variable {Γ Y : Type*} [MeasurableSpace Y]

/-- A small time moves every measurable set only a little. -/
def ContinuousTime [Group Γ] [TopologicalSpace Γ] (t : Γ → Y → Y) (ν : Measure Y) : Prop :=
  ∀ A : Set Y, MeasurableSet A →
    Tendsto (fun g => ν (A ∩ t g ⁻¹' A)) (𝓝 1) (𝓝 (ν A))

/-- Mixing (of order two) when the time goes along the filter `F`. -/
def MixingAlong (t : Γ → Y → Y) (ν : Measure Y) (F : Filter Γ) : Prop :=
  ∀ A B : Set Y, MeasurableSet A → MeasurableSet B →
    Tendsto (fun g => ν (A ∩ t g ⁻¹' B)) F (𝓝 (ν A * ν B))

/-- Every open subgroup contains a sequence of times that goes along the filter `F`. -/
def OpenSubgroupsReach [Group Γ] [TopologicalSpace Γ] (F : Filter Γ) : Prop :=
  ∀ H : Subgroup Γ, IsOpen (H : Set Γ) → ∃ h : ℕ → Γ, (∀ n, h n ∈ H) ∧ Tendsto h atTop F

/-- Conjugation by the times `a b` tends to the identity, one element at a time. -/
def AsymptoticallyCentral [Group Γ] [TopologicalSpace Γ] (a : ℕ → Γ) : Prop :=
  ∀ g, Tendsto (fun b => a b * g * (a b)⁻¹) atTop (𝓝 g)

section Laws
variable [Group Γ] {t : Γ → Y ≃ᵐ Y} (ht : ∀ g h, ⇑(t (g * h)) = t g ∘ t h)
include ht

lemma time_one : ⇑(t 1) = id := by
  funext y
  have h := congrFun (ht 1 1) y
  rw [mul_one] at h
  exact ((t 1).injective h).symm

lemma time_inv (g : Γ) : ⇑(t g⁻¹) = (t g).symm := by
  funext y
  apply (t g).injective
  have h := congrFun (ht g g⁻¹) y
  rw [mul_inv_cancel, time_one ht] at h
  exact h.symm.trans ((t g).apply_symm_apply y).symm

end Laws

end MixingOfAllOrders
