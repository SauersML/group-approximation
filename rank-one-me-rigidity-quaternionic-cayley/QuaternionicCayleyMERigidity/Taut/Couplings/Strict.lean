/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import QuaternionicCayleyMERigidity.Taut.Couplings.Statement
public import QuaternionicCayleyMERigidity.Taut.Couplings.Quotient
public import Mathlib.GroupTheory.GroupAction.SubMulAction

/-!
# Couplings with exact fundamental domains

In the definition of a coupling the fundamental domains meet almost every orbit once. After a null
set is removed they meet every orbit once (`exists_strict`), and then the quotients are
honest spaces with honest actions.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace QuaternionicCayleyMERigidity.Lib.Taut.Couplings

/-- A coupling in which `Y` meets every orbit of `A` once and `X` meets every orbit of `B` once. -/
structure StrictCoupling (A B : Type*) [Group A] [Group B] {Ω : Type*} [MeasurableSpace Ω]
    [MulAction (A × B) Ω] (m : Measure Ω) (Y X : Set Ω) : Prop where
  measurable_smul : ∀ g : A × B, Measurable fun ω : Ω => g • ω
  invariant : ∀ g : A × B, m.map (fun ω => g • ω) = m
  ne_zero : m ≠ 0
  measY : MeasurableSet Y
  finY : m Y ≠ ∞
  domY : ∀ ω, ∃! a : A, (a, (1 : B)) • ω ∈ Y
  measX : MeasurableSet X
  finX : m X ≠ ∞
  domX : ∀ ω, ∃! b : B, ((1 : A), b) • ω ∈ X

section

variable {A B : Type*} [Group A] [Group B] {Ω : Type*} [MeasurableSpace Ω] [MulAction (A × B) Ω]
  {m : Measure Ω} {Y X : Set Ω}

namespace StrictCoupling

variable (h : StrictCoupling A B m Y X)

include h

theorem mp (g : A × B) : MeasurePreserving (fun ω : Ω => g • ω) m m :=
  ⟨h.measurable_smul g, h.invariant g⟩

theorem isCoupling : IsCoupling A B m where
  measurable_smul := h.measurable_smul
  invariant := h.invariant
  ne_zero := h.ne_zero
  left := ⟨Y, ⟨h.measY, h.finY, Filter.Eventually.of_forall h.domY⟩⟩
  right := ⟨X, ⟨h.measX, h.finX, Filter.Eventually.of_forall h.domX⟩⟩

theorem measY_ne_zero [Countable A] : m Y ≠ 0 := by
  intro h0
  refine h.ne_zero (Measure.measure_univ_eq_zero.1 ?_)
  refine measure_mono_null (t := ⋃ a : A, (fun ω => (a, (1 : B)) • ω) ⁻¹' Y) (fun ω _ => ?_)
    (measure_iUnion_null fun a => ?_)
  · obtain ⟨a, ha, -⟩ := h.domY ω
    exact mem_iUnion.2 ⟨a, ha⟩
  · rw [(h.mp _).measure_preimage h.measY.nullMeasurableSet, h0]

theorem measX_ne_zero [Countable B] : m X ≠ 0 := by
  intro h0
  refine h.ne_zero (Measure.measure_univ_eq_zero.1 ?_)
  refine measure_mono_null (t := ⋃ b : B, (fun ω => ((1 : A), b) • ω) ⁻¹' X) (fun ω _ => ?_)
    (measure_iUnion_null fun b => ?_)
  · obtain ⟨b, hb, -⟩ := h.domX ω
    exact mem_iUnion.2 ⟨b, hb⟩
  · rw [(h.mp _).measure_preimage h.measX.nullMeasurableSet, h0]

theorem sigmaFinite [Countable A] : SigmaFinite m := by
  refine Measure.sigmaFinite_of_countable
    (countable_range fun a : A => (fun ω => (a, (1 : B)) • ω) ⁻¹' Y) ?_ ?_
  · rintro _ ⟨a, rfl⟩
    rw [(h.mp _).measure_preimage h.measY.nullMeasurableSet]
    exact h.finY.lt_top
  · refine eq_univ_of_forall fun ω => ?_
    obtain ⟨a, ha, -⟩ := h.domY ω
    exact mem_sUnion.2 ⟨_, ⟨a, rfl⟩, ha⟩

end StrictCoupling

/-- The set of points at which exactly one element of a countable family of sets holds. -/
theorem measurableSet_existsUnique {ι α : Type*} [Countable ι] [MeasurableSpace α]
    {P : ι → α → Prop} (hP : ∀ i, MeasurableSet {x | P i x}) :
    MeasurableSet {x | ∃! i, P i x} := by
  have h : {x | ∃! i, P i x} =
      ⋃ i, {x | P i x} ∩ ⋂ j, ({x | P j x}ᶜ ∪ {_x | j = i}) := by
    ext x
    simp only [mem_setOf_eq, mem_iUnion, mem_inter_iff, mem_iInter, mem_union, mem_compl_iff]
    constructor
    · rintro ⟨i, hi, hu⟩
      refine ⟨i, hi, fun j => ?_⟩
      by_cases hj : P j x
      · exact Or.inr (hu j hj)
      · exact Or.inl hj
    · rintro ⟨i, hi, hu⟩
      exact ⟨i, hi, fun j hj => (hu j).resolve_left fun h => h hj⟩
  rw [h]
  exact MeasurableSet.iUnion fun i => (hP i).inter
    (MeasurableSet.iInter fun j => (hP j).compl.union (MeasurableSet.const _))

/-- Every coupling of countable groups has an invariant measurable set of full measure on which the
fundamental domains are exact. -/
theorem exists_strict [Countable A] [Countable B] (h : IsCoupling A B m) :
    ∃ S : SubMulAction (A × B) Ω, MeasurableSet (S : Set Ω) ∧ m (S : Set Ω)ᶜ = 0 ∧
      ∃ Y X : Set S, StrictCoupling A B (m.comap ((↑) : S → Ω)) Y X := by
  obtain ⟨Y, ⟨hY, hYfin, hYd⟩⟩ := h.left
  obtain ⟨X, ⟨hX, hXfin, hXd⟩⟩ := h.right
  let S : SubMulAction (A × B) Ω :=
    { carrier := {ω | ∀ g : A × B, (∃! a : A, (a, (1 : B)) • g • ω ∈ Y) ∧
        ∃! b : B, ((1 : A), b) • g • ω ∈ X}
      smul_mem' := fun c ω hω g => by
        have := hω (g * c)
        rwa [mul_smul] at this }
  have hmem : ∀ ω : Ω, ω ∈ S ↔ ∀ g : A × B, (∃! a : A, (a, (1 : B)) • g • ω ∈ Y) ∧
      ∃! b : B, ((1 : A), b) • g • ω ∈ X := fun ω => Iff.rfl
  have hEY : MeasurableSet {ω | ∃! a : A, (a, (1 : B)) • ω ∈ Y} :=
    measurableSet_existsUnique fun a => h.measurable_smul _ hY
  have hEX : MeasurableSet {ω | ∃! b : B, ((1 : A), b) • ω ∈ X} :=
    measurableSet_existsUnique fun b => h.measurable_smul _ hX
  have hSset : (S : Set Ω) = ⋂ g : A × B, (fun ω => g • ω) ⁻¹'
      ({ω | ∃! a : A, (a, (1 : B)) • ω ∈ Y} ∩ {ω | ∃! b : B, ((1 : A), b) • ω ∈ X}) := by
    ext ω
    rw [SetLike.mem_coe, hmem, mem_iInter]
    exact Iff.rfl
  have hS : MeasurableSet (S : Set Ω) := by
    rw [hSset]
    exact MeasurableSet.iInter fun g => h.measurable_smul g (hEY.inter hEX)
  have hmp : ∀ g : A × B, MeasurePreserving (fun ω : Ω => g • ω) m m := fun g =>
    ⟨h.measurable_smul g, h.invariant g⟩
  have hSc : m (S : Set Ω)ᶜ = 0 := by
    have h1 : ∀ᵐ ω ∂m, ∀ g : A × B, (∃! a : A, (a, (1 : B)) • g • ω ∈ Y) ∧
        ∃! b : B, ((1 : A), b) • g • ω ∈ X := by
      rw [ae_all_iff]
      exact fun g => (hmp g).quasiMeasurePreserving.ae (hYd.and hXd)
    exact ae_iff.1 h1
  have hone : ∀ ω ∈ S, (∃! a : A, (a, (1 : B)) • ω ∈ Y) ∧ ∃! b : B, ((1 : A), b) • ω ∈ X := by
    intro ω hω
    have := (hmem ω).1 hω 1
    rwa [one_smul] at this
  have happ : ∀ E : Set S, m.comap ((↑) : S → Ω) E = m (((↑) : S → Ω) '' E) := fun E =>
    comap_subtype_coe_apply hS m E
  have hms : ∀ g : A × B, Measurable fun ω : S => g • ω := fun g =>
    ((h.measurable_smul g).comp measurable_subtype_coe).subtype_mk
  refine ⟨S, hS, hSc, ((↑) : S → Ω) ⁻¹' Y, ((↑) : S → Ω) ⁻¹' X, ?_⟩
  refine ⟨hms, fun g => ?_, fun h0 => h.ne_zero ?_, measurable_subtype_coe hY, ?_,
    fun ω => (hone ω ω.2).1, measurable_subtype_coe hX, ?_, fun ω => (hone ω ω.2).2⟩
  · refine Measure.ext fun E hE => ?_
    have himg : ((↑) : S → Ω) '' ((fun ω : S => g • ω) ⁻¹' E) =
        (fun ω : Ω => g • ω) ⁻¹' (((↑) : S → Ω) '' E) := by
      ext ω
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨g • x, hx, rfl⟩
      · rintro ⟨x, hx, hxω⟩
        have hω : ω = ((g⁻¹ • x : S) : Ω) := by
          rw [SubMulAction.val_smul, hxω]
          exact (inv_smul_smul g ω).symm
        refine ⟨g⁻¹ • x, ?_, hω.symm⟩
        rw [mem_preimage, smul_inv_smul]
        exact hx
    rw [Measure.map_apply (hms g) hE, happ, happ, himg]
    exact (hmp g).measure_preimage (MeasurableSet.subtype_image hS hE).nullMeasurableSet
  · refine Measure.measure_univ_eq_zero.1 (le_antisymm ?_ zero_le)
    have h1 : m (S : Set Ω) = 0 := by
      have h2 := happ univ
      rw [h0, image_univ] at h2
      rw [show (S : Set Ω) = range ((↑) : S → Ω) from Subtype.range_coe.symm, ← h2]
      simp
    calc m univ = m ((S : Set Ω) ∪ (S : Set Ω)ᶜ) := by rw [union_compl_self]
      _ ≤ m (S : Set Ω) + m (S : Set Ω)ᶜ := measure_union_le _ _
      _ = 0 := by rw [h1, hSc, add_zero]
  · rw [happ]
    exact ne_top_of_le_ne_top hYfin (measure_mono (image_preimage_subset _ _))
  · rw [happ]
    exact ne_top_of_le_ne_top hXfin (measure_mono (image_preimage_subset _ _))

end

end QuaternionicCayleyMERigidity.Lib.Taut.Couplings
