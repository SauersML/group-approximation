/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import TreeableNotStronglyTreeable.Minimal

/-!
# Leaving out a null set

The theorems on costs are proved for actions that are free at every point. Here they are carried over
to actions that are free almost everywhere, by passing to an invariant measurable set of full measure
(`exists_good_set`). The set is a space of its own, with the restricted measure (`IsFreeSpace.restrict`).
-/

@[expose] public section

set_option autoImplicit false

namespace TreeableNotStronglyTreeable

open MeasureTheory
open scoped ENNReal

variable {G : Type*} [Group G] {X : Type*} [MulAction G X]

/-! ### Paths in an invariant set -/

section Paths

variable {Y : SubMulAction G X} {E : X → G → Prop}

theorem allowed_restrict (w : List (G × Bool)) (y : Y) :
    Allowed (fun (y : Y) g => E y.1 g) w y ↔ Allowed E w y.1 := by
  induction w with
  | nil => exact Iff.rfl
  | cons a w ih =>
    refine and_congr ih ?_
    obtain ⟨g, b⟩ := a
    cases b <;> exact Iff.rfl

theorem path_restrict (y : Y) (φ : FreeGroup G) :
    Path (fun (y : Y) g => E y.1 g) y φ ↔ Path E y.1 φ :=
  exists_congr fun w => and_congr (allowed_restrict w y) Iff.rfl

theorem gen_restrict (y : Y) (g : G) : Gen (fun (y : Y) g => E y.1 g) y g ↔ Gen E y.1 g :=
  exists_congr fun φ => and_congr (path_restrict y φ) Iff.rfl

end Paths

/-! ### The space -/

variable [MeasurableSpace X] {μ : Measure X}

/-- A property that holds almost everywhere holds on an invariant measurable set of full measure. -/
theorem exists_good_set [Countable G] (hμ : Invariant G μ) {q : X → Prop} (h : ∀ᵐ x ∂μ, q x) :
    ∃ Y : SubMulAction G X, MeasurableSet (Y : Set X) ∧ μ (Y : Set X)ᶜ = 0 ∧ ∀ x ∈ Y, q x := by
  let N : Set X := toMeasurable μ {x | ¬ q x}
  have hN : MeasurableSet N := measurableSet_toMeasurable _ _
  have hN0 : μ N = 0 := (measure_toMeasurable _).trans (ae_iff.1 h)
  have hNq : ∀ x, x ∉ N → q x := fun x hx => by_contra fun h1 => hx (subset_toMeasurable _ _ h1)
  let Y : SubMulAction G X :=
    { carrier := {x | ∀ g : G, g • x ∉ N}
      smul_mem' := fun c x hx g => by
        rw [← mul_smul]
        exact hx (g * c) }
  have hY : (Y : Set X) = ⋂ g : G, (fun x => g • x) ⁻¹' Nᶜ := by
    ext x
    simp only [Set.mem_iInter]
    exact Iff.rfl
  refine ⟨Y, ?_, ?_, fun x hx => ?_⟩
  · rw [hY]
    exact MeasurableSet.iInter fun g => hμ.measurable g hN.compl
  · rw [hY, Set.compl_iInter]
    refine measure_iUnion_null fun g => ?_
    rw [← Set.preimage_compl, compl_compl, (hμ g).measure_preimage hN.nullMeasurableSet, hN0]
  · refine hNq x ?_
    have h1 : (1 : G) • x ∉ N := hx 1
    rwa [one_smul] at h1

/-- The restricted measure. -/
noncomputable def restrictTo (μ : Measure X) (Y : SubMulAction G X) : Measure Y :=
  μ.comap (Subtype.val : Y → X)

variable {Y : SubMulAction G X}

theorem restrictTo_apply (hY : MeasurableSet (Y : Set X)) (S : Set Y) :
    restrictTo μ Y S = μ (Subtype.val '' S) :=
  (MeasurableEmbedding.subtypeVal hY).comap_apply μ S

theorem restrictTo_setOf (hY : MeasurableSet (Y : Set X)) (hY0 : μ (Y : Set X)ᶜ = 0) (p : X → Prop) :
    restrictTo μ Y {y | p y.1} = μ {x | p x} := by
  rw [restrictTo_apply hY]
  refine le_antisymm (measure_mono ?_) ?_
  · rintro _ ⟨y, hy, rfl⟩
    exact hy
  · have h1 : {x | p x} ⊆ (Subtype.val '' {y : Y | p y.1}) ∪ (Y : Set X)ᶜ := by
      intro x hx
      by_cases h : x ∈ Y
      · exact Or.inl ⟨⟨x, h⟩, hx, rfl⟩
      · exact Or.inr h
    refine (measure_mono h1).trans ((measure_union_le _ _).trans ?_)
    rw [hY0, add_zero]

theorem restrictTo_univ (hY : MeasurableSet (Y : Set X)) (hY0 : μ (Y : Set X)ᶜ = 0) :
    restrictTo μ Y Set.univ = μ Set.univ := by
  have h := restrictTo_setOf (μ := μ) hY hY0 fun _ => True
  rwa [Set.ofPred_true, Set.ofPred_true] at h

theorem wordCost_restrict (hY : MeasurableSet (Y : Set X)) (hY0 : μ (Y : Set X)ᶜ = 0)
    (E : X → G → Prop) : wordCost (restrictTo μ Y) (fun y g => E y.1 g) = wordCost μ E :=
  tsum_congr fun g => restrictTo_setOf hY hY0 fun x => E x g

theorem isFiniteMeasure_restrictTo [IsFiniteMeasure μ] (hY : MeasurableSet (Y : Set X)) :
    IsFiniteMeasure (restrictTo μ Y) := by
  refine ⟨?_⟩
  rw [restrictTo_apply hY]
  exact measure_lt_top μ _

theorem IsFreeSpace.restrict (hμ : Invariant G μ) (hY : MeasurableSet (Y : Set X))
    (hfree : ∀ x ∈ Y, ∀ g : G, g • x = x → g = 1) {r : X → ℝ} (hr : Measurable r)
    (hr' : Function.Injective r) : IsFreeSpace G (restrictTo μ Y) := by
  have hm : ∀ g : G, Measurable fun y : Y => g • y := fun g =>
    ((hμ.measurable g).comp measurable_subtypeVal).subtype_mk
  refine ⟨fun g => ⟨hm g, Measure.ext fun S hS => ?_⟩, fun y g h => ?_, ?_⟩
  · rw [Measure.map_apply (hm g) hS, restrictTo_apply hY, restrictTo_apply hY]
    have h1 : MeasurableSet (Subtype.val '' S : Set X) :=
      (MeasurableEmbedding.subtypeVal hY).measurableSet_image.2 hS
    rw [← (hμ g).measure_preimage h1.nullMeasurableSet]
    refine congrArg μ (Set.ext fun x => ⟨?_, ?_⟩)
    · rintro ⟨y, hy, rfl⟩
      exact ⟨g • y, hy, rfl⟩
    · rintro ⟨y, hy, h2⟩
      have h3 : y.1 = g • x := h2
      have h4 : x ∈ Y := by
        have h5 := Y.smul_mem g⁻¹ y.2
        rwa [h3, inv_smul_smul] at h5
      refine ⟨⟨x, h4⟩, ?_, rfl⟩
      have h6 : g • (⟨x, h4⟩ : Y) = y := Subtype.ext h3.symm
      change g • (⟨x, h4⟩ : Y) ∈ S
      rwa [h6]
  · exact hfree y.1 y.2 g (congrArg Subtype.val h)
  · refine ⟨fun y => (1 + Real.exp (r y.1))⁻¹, ?_, ?_, fun y => ⟨?_, ?_⟩⟩
    · exact (measurable_const.add
        (Real.measurable_exp.comp (hr.comp measurable_subtypeVal))).inv
    · intro y y' h
      have h1 : (1 + Real.exp (r y.1))⁻¹ = (1 + Real.exp (r y'.1))⁻¹ := h
      exact Subtype.ext (hr' (Real.exp_injective (add_left_cancel (inv_injective h1))))
    · have := Real.exp_pos (r y.1)
      positivity
    · have := Real.exp_pos (r y.1)
      exact inv_lt_one_of_one_lt₀ (by linarith)

/-! ### Treeings have minimal cost -/

/-- **Treeings have minimal cost**, for actions that are free almost everywhere. -/
theorem wordCost_le_of_ae [Countable G] [IsFiniteMeasure μ] (hμ : Invariant G μ) {r : X → ℝ}
    (hr : Measurable r) (hr' : Function.Injective r) (hfree : ∀ᵐ x ∂μ, ∀ g : G, g • x = x → g = 1)
    {T E : X → G → Prop} (hTm : ∀ g, Meas fun x => T x g) (hE : ∀ g, Meas fun x => E x g)
    (hT : ∀ᵐ x ∂μ, ∀ φ, Path T x φ → FreeGroup.prod φ = 1 → φ = 1)
    (hTg : ∀ᵐ x ∂μ, ∀ g, Gen T x g) (hEg : ∀ᵐ x ∂μ, ∀ g, Gen E x g) :
    wordCost μ T ≤ wordCost μ E := by
  obtain ⟨Y, hY, hY0, hYq⟩ := exists_good_set hμ (hfree.and (hT.and (hTg.and hEg)))
  have := isFiniteMeasure_restrictTo (μ := μ) hY
  have hF := IsFreeSpace.restrict hμ hY (fun x hx => (hYq x hx).1) hr hr'
  rw [← wordCost_restrict hY hY0 T, ← wordCost_restrict hY hY0 E]
  refine IsForest.wordCost_le hF (fun y φ h => ?_)
    (fun g => (hTm g).comp measurable_subtypeVal) (fun g => (hE g).comp measurable_subtypeVal)
    (fun y g _ => ?_) fun y g _ => ?_
  · exact (hYq y.1 y.2).2.1 φ ((path_restrict y φ).1 h)
  · exact (gen_restrict y g).2 ((hYq y.1 y.2).2.2.1 g)
  · exact (gen_restrict y g).2 ((hYq y.1 y.2).2.2.2 g)

end TreeableNotStronglyTreeable
