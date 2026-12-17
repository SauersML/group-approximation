/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import JewettKriegerFreeGroups.Solution

/-!
# Tests of the definitions

Each definition of the shared block is tried on one case where it holds and on one where it fails.
The cases are as simple as possible: a group acts on itself, on one point, or on two points with
the measure `coin`. Nothing here is part of the compared statements.
-/

set_option autoImplicit false

open MeasureTheory Filter Topology TopologicalSpace
open scoped ENNReal Pointwise symmDiff

namespace JewettKriegerFreeGroups

/-- The action in which every element of the group fixes every point. -/
@[reducible] def trivialAction (G X : Type) [Group G] : MulAction G X where
  smul _ x := x
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

/-- Two points of measure `1/2`. -/
noncomputable def coin : Measure Bool :=
  (2⁻¹ : ℝ≥0∞) • (Measure.dirac true + Measure.dirac false)

theorem coin_singleton (b : Bool) : coin {b} = 2⁻¹ := by
  cases b <;> simp [coin, Set.indicator]

instance : IsProbabilityMeasure coin := by
  refine ⟨?_⟩
  unfold coin
  rw [smul_apply, add_apply, measure_univ, measure_univ, smul_eq_mul, one_add_one_eq_two]
  exact ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top

theorem coin_singleton_ne_zero (b : Bool) : coin {b} ≠ 0 := by
  rw [coin_singleton]
  exact ENNReal.inv_ne_zero.mpr ENNReal.ofNat_ne_top

/-! ### `EssentiallyFree` -/

/-- A group acts on itself by multiplication, and this action is essentially free. -/
example (G : Type) [Group G] [MeasurableSpace G] (μ : Measure G) : EssentiallyFree G μ :=
  fun g hg => ae_of_all _ fun x h => hg (by rwa [smul_eq_mul, mul_eq_right] at h)

/-- The trivial action of a group with more than one element is not essentially free. -/
example (G X : Type) [Group G] [Nontrivial G] [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] :
    letI := trivialAction G X
    ¬EssentiallyFree G μ := by
  intro h
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  obtain ⟨x, hx⟩ := (h g hg).exists
  exact hx rfl

/-! ### `Isomorphic` -/

/-- Every action is isomorphic to itself. -/
example (G X : Type) [Group G] [MeasurableSpace X] [MulAction G X] (μ : Measure X) :
    Isomorphic G μ μ :=
  ⟨id, id, MeasurePreserving.id μ, MeasurePreserving.id μ, ae_of_all _ fun _ => rfl,
    ae_of_all _ fun _ => rfl, fun _ => ae_of_all _ fun _ => rfl⟩

/-- One point and two points of measure `1/2` are not isomorphic. -/
example (G : Type) [Group G] [MulAction G Unit] [MulAction G Bool] :
    ¬Isomorphic G (Measure.dirac () : Measure Unit) coin := by
  rintro ⟨φ, -, hφ, -⟩
  have h := hφ.measure_preimage (measurableSet_singleton (φ ())).nullMeasurableSet
  have h1 : φ ⁻¹' {φ ()} = Set.univ :=
    Set.eq_univ_of_forall fun x =>
      Set.mem_singleton_iff.mpr (congrArg φ (Subsingleton.elim x ()))
  rw [h1, measure_univ, coin_singleton] at h
  have h2 : (2 : ℝ≥0∞) = 1 := by rw [← inv_inv (2 : ℝ≥0∞), ← h, inv_one]
  norm_num at h2

/-! ### `IsTheOnlyInvariantMeasure` -/

/-- One point has only one probability measure. -/
theorem isTheOnlyInvariantMeasure_point (G : Type) [Group G] :
    letI := trivialAction G Unit
    IsTheOnlyInvariantMeasure G (Measure.dirac () : Measure Unit) := by
  refine ⟨inferInstance, ⟨fun _ _ _ => rfl⟩, fun ν' _ _ => Measure.ext fun s _ => ?_⟩
  rcases Set.eq_empty_or_nonempty s with hs | hs
  · rw [hs, measure_empty, measure_empty]
  · rw [Subsingleton.eq_univ_of_nonempty hs, measure_univ, measure_univ]

/-- If a group fixes two points, then there is more than one invariant probability measure. -/
example (G : Type) [Group G] :
    letI := trivialAction G Bool
    ¬IsTheOnlyInvariantMeasure G coin := by
  let := trivialAction G Bool
  rintro ⟨-, -, h⟩
  have hinv : SMulInvariantMeasure G Bool (Measure.dirac true) := ⟨fun _ _ _ => rfl⟩
  have h1 : (Measure.dirac true : Measure Bool) = coin := h _ inferInstance hinv
  have h2 : (Measure.dirac true : Measure Bool) {false} = 0 := by simp [Set.indicator]
  rw [h1] at h2
  exact coin_singleton_ne_zero false h2

/-! ### `HasUniquelyErgodicModel` and `HasUniquelyErgodicCompactModel` -/

/-- The action on one point is its own model, also for the weaker definition. -/
example (G : Type) [Group G] :
    letI := trivialAction G Unit
    HasUniquelyErgodicModel.{0, 0, 0} G (Measure.dirac () : Measure Unit) ∧
      HasUniquelyErgodicCompactModel.{0, 0, 0} G (Measure.dirac () : Measure Unit) := by
  let := trivialAction G Unit
  have : ContinuousConstSMul G Unit := ⟨fun _ => continuous_id⟩
  have h := hasUniquelyErgodicModel_self G _ (isTheOnlyInvariantMeasure_point G)
  exact ⟨h, h.compact⟩

/-- If a group fixes two points, then the action is not ergodic, and it has no model. For ergodic
actions without a model see the first two theorems of the Solution. -/
example (G : Type) [Group G] :
    letI := trivialAction G Bool
    ¬HasUniquelyErgodicModel.{0, 0, 0} G coin := by
  let := trivialAction G Bool
  have : SMulInvariantMeasure G Bool coin := ⟨fun _ _ _ => rfl⟩
  intro h
  have := h.ergodic
  have h1 := ErgodicSMul.aeconst_of_forall_preimage_smul_ae_eq (G := G) (μ := coin)
    (measurableSet_singleton true) fun _ => eventuallyEqSet_iff.mpr (ae_of_all _ fun _ => Iff.rfl)
  rcases eventuallyEmptyOrUniv_iff.mp h1 with h2 | h2
  · refine coin_singleton_ne_zero false (measure_eq_zero_iff_ae_notMem.mpr (h2.mono ?_))
    intro x (hx : x = true) (hx' : x = false)
    exact absurd (hx.symm.trans hx') (by decide)
  · exact coin_singleton_ne_zero true (measure_eq_zero_iff_ae_notMem.mpr h2)

/-! ### `AsymptoticallyInvariant` -/

/-- The whole space is invariant. For sets whose measures tend to zero see
`asymptoticallyInvariant_level` and `CircleExample.asymptoticallyInvariant_piece`. -/
example (G X : Type) [Group G] [MeasurableSpace X] [MulAction G X] (μ : Measure X)
    [IsProbabilityMeasure μ] : AsymptoticallyInvariant G μ fun _ => Set.univ := by
  refine ⟨fun _ => MeasurableSet.univ, fun _ => ?_, fun g => ?_⟩
  · rw [measure_univ]
    exact one_ne_zero
  · simp only [Set.smul_set_univ, symmDiff_self, Set.bot_eq_empty, measureReal_empty, zero_div]
    exact tendsto_const_nhds

/-- One of two points that are exchanged is not asymptotically invariant. -/
example : ¬AsymptoticallyInvariant (Equiv.Perm Bool) coin fun _ => {true} := by
  rintro ⟨-, -, h⟩
  have e : (Equiv.boolNot • ({true} : Set Bool)) ∆ {true} = Set.univ := by
    rw [Set.smul_set_singleton]
    ext b
    cases b <;> simp [Set.mem_symmDiff, Equiv.Perm.smul_def]
  have h1 := h Equiv.boolNot
  simp only [e] at h1
  have h2 := tendsto_nhds_unique h1 tendsto_const_nhds
  rw [probReal_univ, measureReal_def, coin_singleton, ENNReal.toReal_inv,
    ENNReal.toReal_ofNat] at h2
  norm_num at h2

/-! ### `ReappearsInAlmostInvariantParts` -/

/-- The action on one point reappears in its almost invariant parts. -/
example (G : Type) [Group G] :
    letI := trivialAction G Unit
    ReappearsInAlmostInvariantParts G (Measure.dirac () : Measure Unit) := by
  let := trivialAction G Unit
  have : ContinuousConstSMul G Unit := ⟨fun _ => continuous_id⟩
  have : MeasurableConstSMul G Unit := ⟨fun _ => measurable_id⟩
  have : SMulInvariantMeasure G Unit (Measure.dirac ()) := ⟨fun _ _ _ => rfl⟩
  exact reappears_of_hasUniquelyErgodicCompactModel.{0, 0, 0}
    (hasUniquelyErgodicModel_self G _ (isTheOnlyInvariantMeasure_point G)).compact

/-- The essentially free example does not. -/
example : ¬ReappearsInAlmostInvariantParts FN mu :=
  not_reappears (MonoidHom.id FN) (a := FreeGroup.of 1) (b := FreeGroup.of 0) rfl rfl

end JewettKriegerFreeGroups
