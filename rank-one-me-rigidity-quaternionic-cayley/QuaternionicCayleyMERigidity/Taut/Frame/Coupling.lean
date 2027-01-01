/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import QuaternionicCayleyMERigidity.Taut.Frame.Defs
public import Mathlib.Dynamics.Ergodic.Action.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.SFinite

/-!
# First facts about couplings

* The definitions of `QuaternionicCayleyMERigidity.Lib.Taut.Frame.Defs` in the terms of Mathlib: the group
  `A × B` acts by measurable maps that preserve the measure, and it acts ergodically
  (`IsErgodic.ergodicSMul`). A coupling of countable groups is `σ`-finite.
* `Swapped Ω` is the same space with the two groups exchanged. So a statement about the direction from
  the first group to the second one gives the other direction.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace QuaternionicCayleyMERigidity.Lib.Taut

section Mathlib

variable {A B : Type*} [Group A] [Group B] {Ω : Type*} [MeasurableSpace Ω] [MulAction (A × B) Ω]
  {m : Measure Ω}

theorem IsCoupling.measurePreserving (h : IsCoupling A B m) (g : A × B) :
    MeasurePreserving (fun ω : Ω => g • ω) m m :=
  ⟨h.measurable_smul g, h.invariant g⟩

theorem IsCoupling.measurableConstSMul (h : IsCoupling A B m) : MeasurableConstSMul (A × B) Ω :=
  ⟨h.measurable_smul⟩

theorem IsCoupling.smulInvariantMeasure (h : IsCoupling A B m) :
    SMulInvariantMeasure (A × B) Ω m :=
  ⟨fun g _ hs => (h.measurePreserving g).measure_preimage hs.nullMeasurableSet⟩

/-- An ergodic coupling of countable groups is ergodic in the sense of Mathlib: a set that is invariant
up to null sets is null or has a null complement. -/
theorem IsErgodic.ergodicSMul [Countable A] [Countable B] (he : IsErgodic A B m)
    (h : IsCoupling A B m) : ErgodicSMul (A × B) Ω m := by
  refine { toSMulInvariantMeasure := h.smulInvariantMeasure
           aeconst_of_forall_preimage_smul_ae_eq := fun {s} hs hinv => ?_ }
  have hE : MeasurableSet (⋂ g : A × B, (fun ω : Ω => g • ω) ⁻¹' s) :=
    MeasurableSet.iInter fun g => h.measurable_smul g hs
  have hEs : (⋂ g : A × B, (fun ω : Ω => g • ω) ⁻¹' s) =ᵐ[m] s := by
    have h1 : (⋂ g : A × B, (fun ω : Ω => g • ω) ⁻¹' s) =ᵐ[m] ⋂ _ : A × B, s :=
      Filter.EventuallyEqSet.countable_iInter hinv
    rwa [iInter_const] at h1
  have hEi : ∀ k : A × B, (fun ω : Ω => k • ω) ⁻¹' (⋂ g : A × B, (fun ω : Ω => g • ω) ⁻¹' s) =
      ⋂ g : A × B, (fun ω : Ω => g • ω) ⁻¹' s := by
    intro k
    ext ω
    simp only [mem_preimage, mem_iInter]
    refine ⟨fun hω g => ?_, fun hω g => ?_⟩
    · have h1 := hω (g * k⁻¹)
      rwa [smul_smul, inv_mul_cancel_right] at h1
    · rw [smul_smul]
      exact hω (g * k)
  rw [Filter.eventuallyEmptyOrUniv_iff]
  rcases he _ hE hEi with h0 | h0
  · refine Or.inr ?_
    have h1 : m s = 0 := by rw [← measure_congr hEs, h0]
    exact measure_eq_zero_iff_ae_notMem.1 h1
  · refine Or.inl ?_
    have h1 : ∀ᵐ ω ∂m, ω ∈ ⋂ g : A × B, (fun ω : Ω => g • ω) ⁻¹' s := mem_ae_iff.2 h0
    filter_upwards [h1, hEs.mem_iff] with ω h2 h3
    exact h3.1 h2

/-- A coupling with a countable second group is `σ`-finite. -/
theorem IsCoupling.sigmaFinite [Countable B] (h : IsCoupling A B m) : SigmaFinite m := by
  obtain ⟨X, hX⟩ := h.right
  obtain ⟨f, hf⟩ := exists_surjective_nat B
  refine ⟨⟨⟨fun n => (⋃ b : B, (fun ω : Ω => ((1 : A), b) • ω) ⁻¹' X)ᶜ ∪
    (fun ω : Ω => ((1 : A), f n) • ω) ⁻¹' X, fun _ => mem_univ _, fun n => ?_, ?_⟩⟩⟩
  · have h1 : m (⋃ b : B, (fun ω : Ω => ((1 : A), b) • ω) ⁻¹' X)ᶜ = 0 := by
      rw [← mem_ae_iff]
      filter_upwards [hX.existsUnique] with ω hω
      exact mem_iUnion.2 hω.exists
    refine (measure_union_le _ _).trans_lt ?_
    rw [h1, zero_add, (h.measurePreserving _).measure_preimage hX.measurableSet.nullMeasurableSet]
    exact hX.measure_ne_top.lt_top
  · refine eq_univ_of_forall fun ω => ?_
    by_cases hω : ω ∈ ⋃ b : B, (fun ω : Ω => ((1 : A), b) • ω) ⁻¹' X
    · obtain ⟨b, hb⟩ := mem_iUnion.1 hω
      obtain ⟨n, rfl⟩ := hf b
      exact mem_iUnion.2 ⟨n, Or.inr hb⟩
    · exact mem_iUnion.2 ⟨0, Or.inl hω⟩

end Mathlib

/-! ### Exchange of the two groups -/

/-- The space `Ω` with the two groups exchanged. -/
def Swapped (Ω : Type*) : Type _ := Ω

section Swap

variable {A B : Type*} [Group A] [Group B] {Ω : Type*} [MeasurableSpace Ω] [MulAction (A × B) Ω]

instance : MeasurableSpace (Swapped Ω) := inferInstanceAs (MeasurableSpace Ω)

instance [StandardBorelSpace Ω] : StandardBorelSpace (Swapped Ω) :=
  inferInstanceAs (StandardBorelSpace Ω)

instance : MulAction (B × A) (Swapped Ω) :=
  MulAction.compHom Ω (MulEquiv.prodComm : B × A ≃* A × B).toMonoidHom

/-- The measure of `Ω` on `Swapped Ω`. -/
def swapMeasure (m : Measure Ω) : Measure (Swapped Ω) := m

variable {m : Measure Ω}

theorem IsLeftDomain.swap {Y : Set Ω} (h : IsLeftDomain A B m Y) :
    IsRightDomain (Ω := Swapped Ω) B A (swapMeasure m) Y :=
  ⟨h.measurableSet, h.measure_ne_top, h.existsUnique⟩

theorem IsRightDomain.swap {X : Set Ω} (h : IsRightDomain A B m X) :
    IsLeftDomain (Ω := Swapped Ω) B A (swapMeasure m) X :=
  ⟨h.measurableSet, h.measure_ne_top, h.existsUnique⟩

theorem IsCoupling.swap (h : IsCoupling A B m) :
    IsCoupling (Ω := Swapped Ω) B A (swapMeasure m) where
  measurable_smul g := h.measurable_smul (g.2, g.1)
  invariant g := h.invariant (g.2, g.1)
  ne_zero := h.ne_zero
  left := h.right.imp fun _ hX => hX.swap
  right := h.left.imp fun _ hY => hY.swap

theorem IsErgodic.swap (h : IsErgodic A B m) :
    IsErgodic (Ω := Swapped Ω) B A (swapMeasure m) :=
  fun E hE hinv => h E hE fun g => hinv (g.2, g.1)

theorem IsIntegrable.swap (h : IsIntegrable A B m) :
    IsIntegrable (Ω := Swapped Ω) B A (swapMeasure m) := by
  obtain ⟨⟨S, X, hS, hX, hi⟩, ⟨S', Y, hS', hY, hi'⟩⟩ := h
  exact ⟨⟨S', Y, hS', hY.swap, hi'⟩, ⟨S, X, hS, hX.swap, hi⟩⟩

end Swap

end QuaternionicCayleyMERigidity.Lib.Taut
