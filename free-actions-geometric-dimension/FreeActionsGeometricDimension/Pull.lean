/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FreeActionsGeometricDimension.Amalgam

/-!
# Relations on a larger space, and the double of a space

`pull q π ρ P` is the relation `P` on a space `Z'` over `Z`, if the point `z` of `Z'` is thought to
lie over the point `ρ z • π z`. Amalgams stay amalgams (`IsAmalgam.pull`).

The *double* of a space `Z` with an action of `G` is `Z × Bool` with the action of `G × Perm Bool`
and twice the measure. It is used to add one new point for every point of `Z`: this is how an edge is
divided into two edges without leaving the setting of a free action of a countable group.
-/

@[expose] public section

set_option autoImplicit false

namespace FreeActionsGeometricDimension

open MeasureTheory
open scoped ENNReal

/-! ### Pulling back relations -/

section Pull

variable {G G' Z Z' : Type*} [Group G] [Group G'] [MulAction G Z] [MulAction G' Z']

/-- The relation `P` on the space `Z'`, if `z` is thought to lie over `ρ z • π z`. -/
def pull (q : G' →* G) (π : Z' → Z) (ρ : Z' → G) (P : Z → G → Prop) (z : Z') (g : G') : Prop :=
  P (ρ z • π z) (ρ (g • z) * q g * (ρ z)⁻¹)

variable {q : G' →* G} {π : Z' → Z} {ρ : Z' → G}

theorem pull_move (hπ : ∀ (g : G') (z : Z'), π (g • z) = q g • π z) (z : Z') (g : G') :
    (ρ (g • z) * q g * (ρ z)⁻¹) • ρ z • π z = ρ (g • z) • π (g • z) := by
  rw [mul_smul, inv_smul_smul, mul_smul, hπ]

theorem pull_mul (z : Z') (g h : G') :
    ρ (g • h • z) * q g * (ρ (h • z))⁻¹ * (ρ (h • z) * q h * (ρ z)⁻¹)
      = ρ ((g * h) • z) * q (g * h) * (ρ z)⁻¹ := by
  rw [map_mul, mul_smul]
  group

theorem IsSubrel.pull (hπ : ∀ (g : G') (z : Z'), π (g • z) = q g • π z) {P : Z → G → Prop}
    (hP : IsSubrel P) : IsSubrel (pull q π ρ P) where
  one z := by
    have h : ρ ((1 : G') • z) * q 1 * (ρ z)⁻¹ = 1 := by
      rw [one_smul, map_one, mul_one, mul_inv_cancel]
    change P _ (ρ ((1 : G') • z) * q 1 * (ρ z)⁻¹)
    rw [h]
    exact hP.one _
  mul := by
    intro z g h h1 h2
    change P _ (ρ ((g * h) • z) * q (g * h) * (ρ z)⁻¹)
    rw [← pull_mul]
    refine hP.mul h1 ?_
    rw [pull_move hπ]
    exact h2
  inv := by
    intro z h h1
    have h2 := hP.inv h1
    rw [pull_move hπ] at h2
    have e : (ρ (h • z) * q h * (ρ z)⁻¹)⁻¹ = ρ (h⁻¹ • h • z) * q h⁻¹ * (ρ (h • z))⁻¹ := by
      rw [inv_smul_smul, map_inv]
      group
    rw [e] at h2
    exact h2

theorem Alt.of_pull (hπ : ∀ (g : G') (z : Z'), π (g • z) = q g • π z)
    {P : Bool → Z → G → Prop} {P₀ : Z → G → Prop} {i : Bool} {z : Z'} {g : G'}
    (h : Alt (fun i => FreeActionsGeometricDimension.pull q π ρ (P i))
      (FreeActionsGeometricDimension.pull q π ρ P₀) i z g) :
    Alt P P₀ i (ρ z • π z) (ρ (g • z) * q g * (ρ z)⁻¹) := by
  induction h with
  | single h1 h2 => exact Alt.single h1 h2
  | @cons i z g h _ h2 h3 ih =>
    rw [← pull_mul]
    refine Alt.cons ih ?_ ?_
    · rw [pull_move hπ]
      exact h2
    · rw [pull_move hπ]
      exact h3

theorem IsAmalgam.pull (hπ : ∀ (g : G') (z : Z'), π (g • z) = q g • π z)
    {P : Bool → Z → G → Prop} {P₀ : Z → G → Prop} (hP : IsAmalgam P P₀) :
    IsAmalgam (fun i => FreeActionsGeometricDimension.pull q π ρ (P i))
      (FreeActionsGeometricDimension.pull q π ρ P₀) where
  subrel i := (hP.subrel i).pull hπ
  subrel₀ := hP.subrel₀.pull hπ
  le i _ _ h := hP.le i _ _ h
  inter _ _ h h' := hP.inter _ _ h h'
  alt i _ _ h := hP.alt i _ _ (h.of_pull hπ)

theorem meas_pull [Countable G] [MeasurableSpace Z] [MeasurableSpace Z']
    (hact : ∀ g : G, Measurable fun z : Z => g • z)
    (hact' : ∀ g : G', Measurable fun z : Z' => g • z) (hπm : Measurable π) (hρ : Meas ρ)
    {P : Z → G → Prop} (hP : ∀ g, Meas fun z => P z g) (g : G') :
    Meas fun z => pull q π ρ P z g := by
  have h1 : Meas fun z => ρ (g • z) * q g * (ρ z)⁻¹ :=
    (hρ.comp (hact' g)).map₂ hρ fun a b => a * q g * b⁻¹
  exact Meas.bind hρ (h := fun a z => P (a • π z) (ρ (g • z) * q g * (ρ z)⁻¹)) fun a =>
    Meas.bind h1 (h := fun b z => P (a • π z) b) fun b => (hP b).comp ((hact a).comp hπm)

end Pull

/-! ### Free spaces -/

/-- A free action that preserves the measure, on a space with an injective measurable function to the
interval `[0, 1)`. -/
structure IsFreeSpace (G : Type*) [Group G] {Z : Type*} [MulAction G Z] [MeasurableSpace Z]
    (μ : Measure Z) : Prop where
  inv : Invariant G μ
  free : ∀ (z : Z) (g : G), g • z = z → g = 1
  order : ∃ r : Z → ℝ, Measurable r ∧ Function.Injective r ∧ ∀ z, 0 ≤ r z ∧ r z < 1

/-! ### The double -/

section Double

variable {G Z : Type*} [Group G] [MulAction G Z]

theorem perm_eq {p p' : Equiv.Perm Bool} {b : Bool} (h : p b = p' b) : p = p' := by
  refine Equiv.ext fun c => ?_
  by_cases hc : c = b
  · rw [hc, h]
  · have h1 : p c ≠ p b := fun e => hc (p.injective e)
    have h2 : p' c ≠ p b := fun e => hc (p'.injective (e.trans h))
    revert h1 h2
    generalize p c = x
    generalize p' c = y
    generalize p b = t
    revert x y t
    decide

/-- The group `G × Perm Bool` acts on the double `Z × Bool`. -/
instance doubleAction : MulAction (G × Equiv.Perm Bool) (Z × Bool) where
  smul g z := (g.1 • z.1, g.2 z.2)
  one_smul z := Prod.ext (one_smul G z.1) rfl
  mul_smul g h z := Prod.ext (mul_smul g.1 h.1 z.1) rfl

theorem double_smul (g : G) (p : Equiv.Perm Bool) (z : Z) (b : Bool) :
    ((g, p) : G × Equiv.Perm Bool) • ((z, b) : Z × Bool) = (g • z, p b) := rfl

variable [MeasurableSpace Z] {μ : Measure Z}

/-- The measure of the double. -/
noncomputable def doubleMeasure (μ : Measure Z) : Measure (Z × Bool) :=
  μ.map (fun z => (z, false)) + μ.map fun z => (z, true)

omit [Group G] [MulAction G Z] in
theorem measurable_sheet (b : Bool) : Measurable fun z : Z => (z, b) :=
  measurable_id.prodMk measurable_const

omit [Group G] [MulAction G Z] in
theorem doubleMeasure_apply {S : Set (Z × Bool)} (hS : MeasurableSet S) :
    doubleMeasure μ S = μ {z | (z, false) ∈ S} + μ {z | (z, true) ∈ S} := by
  rw [doubleMeasure, add_apply, Measure.map_apply (measurable_sheet false) hS,
    Measure.map_apply (measurable_sheet true) hS]
  rfl

omit [Group G] [MulAction G Z] in
theorem meas_double {α : Type*} {f : Z × Bool → α} (h : ∀ b, Meas fun z => f (z, b)) : Meas f := by
  have h1 : Meas (Prod.snd : Z × Bool → Bool) := fun b => measurable_snd (measurableSet_singleton b)
  exact Meas.bind h1 (h := fun b z => f (z.1, b)) fun b => (h b).comp measurable_fst

omit [Group G] [MulAction G Z] in
theorem doubleMeasure_setOf {p : Z × Bool → Prop} (hp : ∀ b, Meas fun z => p (z, b)) :
    doubleMeasure μ {z | p z} = μ {z | p (z, false)} + μ {z | p (z, true)} :=
  doubleMeasure_apply (meas_double hp).measurableSet

omit [Group G] [MulAction G Z] in
theorem doubleMeasure_univ : doubleMeasure μ Set.univ = μ Set.univ + μ Set.univ :=
  doubleMeasure_apply MeasurableSet.univ

instance [IsFiniteMeasure μ] : IsFiniteMeasure (doubleMeasure μ) := by
  refine ⟨?_⟩
  rw [doubleMeasure_univ]
  exact ENNReal.add_lt_top.2 ⟨measure_lt_top μ _, measure_lt_top μ _⟩

theorem measurable_double_smul (hact : ∀ g : G, Measurable fun z : Z => g • z)
    (g : G × Equiv.Perm Bool) : Measurable fun z : Z × Bool => g • z :=
  ((hact g.1).comp measurable_fst).prodMk ((measurable_of_countable g.2).comp measurable_snd)

theorem IsFreeSpace.double (h : IsFreeSpace G μ) :
    IsFreeSpace (G × Equiv.Perm Bool) (doubleMeasure μ) := by
  have hact := h.inv.measurable
  refine ⟨fun g => ⟨measurable_double_smul hact g, Measure.ext fun S hS => ?_⟩, ?_, ?_⟩
  · have hS' : MeasurableSet ((fun z : Z × Bool => g • z) ⁻¹' S) := measurable_double_smul hact g hS
    rw [Measure.map_apply (measurable_double_smul hact g) hS, doubleMeasure_apply hS',
      doubleMeasure_apply hS]
    have h1 : ∀ b, μ {z : Z | (g.1 • z, b) ∈ S} = μ {z | (z, b) ∈ S} := fun b =>
      (h.inv g.1).measure_preimage (measurable_sheet b hS).nullMeasurableSet
    change μ {z : Z | (g.1 • z, g.2 false) ∈ S} + μ {z : Z | (g.1 • z, g.2 true) ∈ S} = _
    rw [h1, h1]
    have h2 : g.2 false ≠ g.2 true := fun e => Bool.false_ne_true (g.2.injective e)
    cases h3 : g.2 false <;> cases h4 : g.2 true
    · exact absurd (h3.trans h4.symm) h2
    · rfl
    · exact add_comm _ _
    · exact absurd (h3.trans h4.symm) h2
  · rintro ⟨z, b⟩ ⟨g, p⟩ e
    have h1 : g • z = z := congrArg Prod.fst e
    have h2 : p b = (1 : Equiv.Perm Bool) b := congrArg Prod.snd e
    exact Prod.ext (h.free z g h1) (perm_eq h2)
  · obtain ⟨r, hr, hr', hr01⟩ := h.order
    refine ⟨fun z => (r z.1 + if z.2 = true then 1 else 0) / 2, ?_, ?_, ?_⟩
    · refine ((hr.comp measurable_fst).add ?_).div_const 2
      exact (measurable_of_countable fun b : Bool => if b = true then (1 : ℝ) else 0).comp
        measurable_snd
    · rintro ⟨z, b⟩ ⟨z', b'⟩ e
      have e1 : r z + (if b = true then 1 else 0) = r z' + if b' = true then (1 : ℝ) else 0 := by
        have e2 : (r z + (if b = true then 1 else 0)) / 2
            = (r z' + if b' = true then (1 : ℝ) else 0) / 2 := e
        linarith
      have h1 := hr01 z
      have h2 := hr01 z'
      cases b <;> cases b' <;> simp only [Bool.false_eq_true, ite_true, ite_false] at e1
      · rw [hr' (by linarith : r z = r z')]
      · linarith
      · linarith
      · rw [hr' (by linarith : r z = r z')]
    · rintro ⟨z, b⟩
      have h1 := hr01 z
      have h2 : (0 : ℝ) ≤ (if b = true then 1 else 0) ∧ (if b = true then (1 : ℝ) else 0) ≤ 1 := by
        cases b <;> norm_num
      change 0 ≤ (r z + if b = true then 1 else 0) / 2 ∧ (r z + if b = true then 1 else 0) / 2 < 1
      constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

end Double

end FreeActionsGeometricDimension
