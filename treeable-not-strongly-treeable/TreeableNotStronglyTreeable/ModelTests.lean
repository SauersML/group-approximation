/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import TreeableNotStronglyTreeable.Solution

/-!
# Tests of the definitions

Each definition is tried on objects where the answer is known, at least one where it holds and one where it fails, so
that a definition that is accidentally always true or always false is caught. Nothing here is part of the compared
statement, and nothing here is used in its proof.

* `IsAction`: holds for the trivial action; fails if `1` moves a point.
* `IsFree`: holds for the Bernoulli shift; fails for the trivial action of a group with more than one element.
* `IsGraphing`: the graph without edges is a graphing of the trivial action, and of no free action of a group with more
  than one element. The complete graph on two points is no graphing of the trivial action.
* `IsTreeable`: holds for all free actions of free groups. A graphing with a cycle is no treeing: the complete graph on
  `ℤ/3`. That an action can fail to be treeable is the theorem itself.
* `cost`: is `0` for the trivial action, `1` for every free action of `ℤ`, and `n` for every free action of the free group
  with `n` generators.
* `shift`, `shiftMeasure`: the space is a standard probability space, and the shift by `g` moves the coordinate at `1` to
  the place `g`.

That a treeing attains the cost, and with it the cost of the free groups, is due to D. Gaboriau, *Coût des relations
d'équivalence et des groupes*, Invent. Math. 139 (2000).
-/

set_option autoImplicit false

open MeasureTheory
open scoped ENNReal

namespace TreeableNotStronglyTreeable.ModelTests

section Trivial

variable {Γ : Type*} [Group Γ] {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- The trivial action: no point moves. -/
def still (Γ X : Type*) (_ : Γ) (x : X) : X := x

/-- The trivial action is an action. -/
example : IsAction (still Γ X) μ :=
  ⟨fun _ => rfl, fun _ _ _ => rfl, fun _ => MeasurePreserving.id μ⟩

/-- Sending all points to one point is not an action: `1` has to fix every point. -/
example (x y : X) (h : x ≠ y) : ¬ IsAction (fun (_ : Γ) (_ : X) => x) μ := fun H => h (H.one y)

/-- The trivial action of a group with more than one element is not free. -/
example [Nontrivial Γ] [IsProbabilityMeasure μ] : ¬ IsFree (still Γ X) μ := by
  intro h
  obtain ⟨g, hg⟩ := exists_ne (1 : Γ)
  have h' : ∀ᵐ x ∂μ, ∀ g : Γ, still Γ X g x = x → g = 1 := h
  obtain ⟨x, hx⟩ := h'.exists
  exact hg (hx g rfl)

/-- The graph without edges is a graphing of the trivial action. -/
theorem isGraphing_bot : IsGraphing (still Γ X) μ (⊥ : SimpleGraph X) where
  measurableSet_adj := by
    have e : {p : X × X | (⊥ : SimpleGraph X).Adj p.1 p.2} = ∅ :=
      Set.eq_empty_iff_forall_notMem.2 fun p hp => (SimpleGraph.bot_adj p.1 p.2).1 hp
    rw [e]
    exact MeasurableSet.empty
  reachable_iff := Filter.Eventually.of_forall fun x y => by
    rw [SimpleGraph.reachable_bot]
    exact ⟨fun h => ⟨1, h⟩, fun ⟨_, h⟩ => h⟩

/-- The complete graph on two points is not a graphing of the trivial action: its component is no orbit. -/
example : ¬ IsGraphing (still Γ Bool) (Measure.dirac true) (⊤ : SimpleGraph Bool) := by
  intro h
  have hne : ∀ x : Bool, x ≠ !x := by decide
  obtain ⟨x, hx⟩ := h.reachable_iff.exists
  have hadj : (⊤ : SimpleGraph Bool).Adj x (!x) := (SimpleGraph.top_adj x (!x)).2 (hne x)
  obtain ⟨g, hg⟩ := (hx (!x)).1 hadj.reachable
  exact hne x hg

/-- The trivial action is treeable: every orbit is a tree with one point. -/
example : IsTreeable (still Γ X) μ :=
  ⟨⊥, isGraphing_bot, Filter.Eventually.of_forall fun _ c => SimpleGraph.isAcyclic_bot c⟩

/-- The trivial action has cost `0`. -/
example : cost (still Γ X) μ = 0 := by
  have h : graphCost μ (⊥ : SimpleGraph X) = 0 := by
    have h1 : ∀ x, ((((⊥ : SimpleGraph X).neighborSet x).encard : ℕ∞) : ℝ≥0∞) = 0 := by
      intro x
      have e : (⊥ : SimpleGraph X).neighborSet x = ∅ :=
        Set.eq_empty_iff_forall_notMem.2 fun y hy => (SimpleGraph.bot_adj x y).1 hy
      rw [e, Set.encard_empty, ENat.toENNReal_zero]
    rw [graphCost, lintegral_congr h1, lintegral_zero, ENNReal.zero_div]
  exact le_antisymm ((cost_le isGraphing_bot).trans h.le) zero_le

/-- The graph without edges is no graphing of a free action of a group with more than one element. -/
theorem not_isGraphing_bot [Nontrivial Γ] [IsProbabilityMeasure μ] {a : Γ → X → X}
    (ha : IsFree a μ) : ¬ IsGraphing a μ (⊥ : SimpleGraph X) := by
  intro h
  obtain ⟨g, hg⟩ := exists_ne (1 : Γ)
  have h' : ∀ᵐ x ∂μ, ∀ g : Γ, a g x = x → g = 1 := ha
  obtain ⟨x, h1, h2⟩ := (h'.and h.reachable_iff).exists
  have h3 := (h2 (a g x)).2 ⟨g, rfl⟩
  rw [SimpleGraph.reachable_bot] at h3
  exact hg (h1 g h3.symm)

end Trivial

section Shift

variable {Γ : Type*} [Group Γ]

/-- The Bernoulli shift is free. -/
example [Countable Γ] : IsFree (shift Γ) (shiftMeasure Γ) := isFree_shift Γ

/-- The shift by `g` moves the coordinate at `1` to the place `g`. -/
example (g : Γ) (z : Γ → unitInterval) : shift Γ g z g = z 1 := congrArg z (inv_mul_cancel g)

/-- The measure of the Bernoulli shift is a probability measure. -/
instance (Γ : Type*) : IsProbabilityMeasure (shiftMeasure Γ) :=
  inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi fun _ : Γ => (volume : Measure unitInterval)))

/-- The space of the Bernoulli shift of a countable group is standard. -/
example [Countable Γ] : StandardBorelSpace (Γ → unitInterval) := inferInstance

end Shift

section Cycle

/-- The complete graph on three points has a cycle. -/
theorem exists_isCycle_top {X : Type*} {a b c : X} (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) :
    ∃ w : (⊤ : SimpleGraph X).Walk a a, w.IsCycle := by
  have h1 : (⊤ : SimpleGraph X).Adj a b := (SimpleGraph.top_adj a b).2 hab
  have h2 : (⊤ : SimpleGraph X).Adj b c := (SimpleGraph.top_adj b c).2 hbc
  have h3 : (⊤ : SimpleGraph X).Adj c a := (SimpleGraph.top_adj c a).2 hca
  refine ⟨.cons h1 (.cons h2 (.cons h3 .nil)),
    (SimpleGraph.Walk.cons_isCycle_iff _ _).2 ⟨?_, ?_⟩⟩
  · rw [SimpleGraph.Walk.cons_isPath_iff, SimpleGraph.Walk.cons_isPath_iff]
    refine ⟨⟨SimpleGraph.Walk.IsPath.nil, ?_⟩, ?_⟩
    · simp [hca]
    · simp [hbc, hab.symm]
  · simp [hab, hbc, hab.symm, hbc.symm, hca.symm]

variable {Γ : Type*} [Group Γ] [MeasurableSpace Γ] [DiscreteMeasurableSpace Γ]

/-- The complete graph is a graphing of the action of a countable group on itself, with the counting measure. -/
theorem isGraphing_top [Countable Γ] :
    IsGraphing (fun g x : Γ => g * x) Measure.count (⊤ : SimpleGraph Γ) where
  measurableSet_adj := (Set.to_countable _).measurableSet
  reachable_iff := Filter.Eventually.of_forall fun x y => by
    refine ⟨fun _ => ⟨y * x⁻¹, inv_mul_cancel_right y x⟩, fun _ => ?_⟩
    by_cases h : x = y
    · exact (congrArg ((⊤ : SimpleGraph Γ).Reachable x) h).mp (SimpleGraph.Reachable.refl x)
    · exact ((SimpleGraph.top_adj x y).2 h).reachable

/-- But it is no treeing if the group has three elements, because of the cycle. -/
theorem not_treeing_top {a b c : Γ} (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) :
    ¬ ∀ᵐ x ∂(Measure.count : Measure Γ), ∀ w : (⊤ : SimpleGraph Γ).Walk x x, ¬ w.IsCycle := by
  intro h
  obtain ⟨w, hw⟩ := exists_isCycle_top hab hbc hca
  exact Measure.ae_count_iff.1 h a w hw

/-- For example, the complete graph on `ℤ/3` is a graphing and no treeing. -/
example [MeasurableSpace (Multiplicative (ZMod 3))]
    [DiscreteMeasurableSpace (Multiplicative (ZMod 3))] :
    IsGraphing (fun g x : Multiplicative (ZMod 3) => g * x) Measure.count ⊤ ∧
      ¬ ∀ᵐ x ∂(Measure.count : Measure (Multiplicative (ZMod 3))),
        ∀ w : (⊤ : SimpleGraph (Multiplicative (ZMod 3))).Walk x x, ¬ w.IsCycle := by
  have h : ∀ i j : ZMod 3, i ≠ j → Multiplicative.ofAdd i ≠ Multiplicative.ofAdd j :=
    fun _ _ hij e => hij (Multiplicative.ofAdd.injective e)
  exact ⟨isGraphing_top, not_treeing_top (h 0 1 (by decide)) (h 1 2 (by decide)) (h 2 0 (by decide))⟩

end Cycle

section Treeing

variable {Γ : Type*} [Group Γ] {X : Type*} [MeasurableSpace X] {μ : Measure X} {a : Γ → X → X}

/-- An action given by maps, as an action in the sense of Mathlib. -/
@[reducible]
def mulActionOf (h : IsAction a μ) : MulAction Γ X where
  smul := a
  one_smul := h.one
  mul_smul := h.mul

variable [Countable Γ] [StandardBorelSpace X]

/-- A free action with a treeing in the language of words is treeable. -/
theorem isTreeable_of_wordTreeing (h : IsAction a μ) (ha : IsFree a μ) {T : X → Γ → Prop}
    (hT : letI := mulActionOf h; IsWordTreeing μ T) : IsTreeable a μ := by
  letI : MulAction Γ X := mulActionOf h
  have hμ : Invariant Γ μ := h.measurePreserving
  have hr := measurableEmbedding_embeddingReal X
  obtain ⟨h1, h2, h3⟩ := treeing_graphOf hμ hr.measurable hr.injective ha hT
  exact ⟨graphOf T, ⟨h1, h2⟩, h3⟩

/-- A treeing attains the cost. -/
theorem cost_eq_wordCost [IsFiniteMeasure μ] (h : IsAction a μ) (ha : IsFree a μ) {T : X → Γ → Prop}
    (hT : letI := mulActionOf h; IsWordTreeing μ T) : cost a μ = wordCost μ T := by
  letI : MulAction Γ X := mulActionOf h
  have hμ : Invariant Γ μ := h.measurePreserving
  have hr := measurableEmbedding_embeddingReal X
  obtain ⟨h1, h2, -⟩ := treeing_graphOf hμ hr.measurable hr.injective ha hT
  have h3 : IsGraphing a μ (graphOf T) := ⟨h1, h2⟩
  refine le_antisymm ((cost_le h3).trans (graphCost_graphOf_le hμ hT.meas)) ?_
  rw [cost]
  refine le_iInf₂ fun K hK => ?_
  have h4 := graphCost_eq_wordCost_orient hμ hr.measurable hr.injective ha hK.measurableSet_adj
    hK.reachable_iff
  exact (wordCost_le_of_ae hμ hr.measurable hr.injective ha hT.meas
    (fun g => meas_orient hμ.measurable hr.measurable hK.measurableSet_adj g)
    (Filter.Eventually.of_forall fun x φ h h' => hT.forest x φ h h') hT.conn
    (gen_orient hμ hr.injective ha hK.reachable_iff)).trans (le_of_eq h4.symm)

end Treeing

section FreeGroup

/-- The steps along the basis elements form a treeing. -/
theorem isWordTreeing_basis {S X : Type*} [MeasurableSpace X] (μ : Measure X)
    [MulAction (FreeGroup S) X] :
    IsWordTreeing μ fun (_ : X) (g : FreeGroup S) => ∃ s, FreeGroup.of s = g := by
  refine ⟨fun g => meas_const _, ?_, Filter.Eventually.of_forall fun x g => ?_⟩
  · refine isForest_of_cocycleOn (σ := fun _ g => FreeGroup.map FreeGroup.of g)
      (fun _ g h => map_mul _ g h) ?_
    rintro _ _ ⟨s, rfl⟩
    exact FreeGroup.map.of
  · induction g using FreeGroup.induction_on generalizing x with
    | one => exact (isSubrel_gen _).one x
    | of s => exact Gen.edge ⟨s, rfl⟩
    | inv_of s ih =>
      have h := (isSubrel_gen _).inv (ih ((FreeGroup.of s)⁻¹ • x))
      rwa [smul_inv_smul] at h
    | mul g h hg hh => exact (isSubrel_gen _).mul (hh x) (hg _)

variable {S X : Type*} [MeasurableSpace X] [StandardBorelSpace X] {μ : Measure X}
  {a : FreeGroup S → X → X}

/-- Every free action of a free group with a countable basis is treeable. -/
theorem isTreeable_freeGroup [Countable S] (h : IsAction a μ) (ha : IsFree a μ) : IsTreeable a μ := by
  letI : MulAction (FreeGroup S) X := mulActionOf h
  exact isTreeable_of_wordTreeing h ha (isWordTreeing_basis μ)

/-- The cost of a free action of a free group is the number of basis elements. -/
theorem cost_freeGroup [Fintype S] [IsProbabilityMeasure μ] (h : IsAction a μ) (ha : IsFree a μ) :
    cost a μ = Fintype.card S := by
  letI : MulAction (FreeGroup S) X := mulActionOf h
  have hsupp : Function.support (fun g : FreeGroup S => μ {_x : X | ∃ s, FreeGroup.of s = g}) ⊆
      Set.range FreeGroup.of := by
    intro g hg
    by_contra h
    refine hg ?_
    have e : {_x : X | ∃ s, FreeGroup.of s = g} = ∅ :=
      Set.eq_empty_iff_forall_notMem.2 fun _ hx => h hx
    change μ {_x : X | ∃ s, FreeGroup.of s = g} = 0
    rw [e, measure_empty]
  have h0 := (FreeGroup.of_injective (α := S)).tsum_eq hsupp
  have h1 : ∀ s : S, μ {_x : X | ∃ s', FreeGroup.of s' = FreeGroup.of s} = 1 := by
    intro s
    have e : {_x : X | ∃ s', FreeGroup.of s' = FreeGroup.of s} = Set.univ :=
      Set.eq_univ_of_forall fun _ => ⟨s, rfl⟩
    rw [e, measure_univ]
  refine (cost_eq_wordCost h ha (isWordTreeing_basis μ)).trans
    (h0.symm.trans ((tsum_congr h1).trans ?_))
  rw [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]

/-- Every free action of `ℤ`, the free group with one generator, has cost `1`. -/
example {a : FreeGroup Unit → X → X} [IsProbabilityMeasure μ] (h : IsAction a μ) (ha : IsFree a μ) :
    cost a μ = 1 := by
  rw [cost_freeGroup h ha, Fintype.card_unit, Nat.cast_one]

/-- For example, the Bernoulli shift of `ℤ` is treeable and has cost `1`. -/
example : IsTreeable (shift (FreeGroup Unit)) (shiftMeasure (FreeGroup Unit)) ∧
    cost (shift (FreeGroup Unit)) (shiftMeasure (FreeGroup Unit)) = 1 := by
  refine ⟨isTreeable_freeGroup (isAction_shift _) (isFree_shift _), ?_⟩
  rw [cost_freeGroup (isAction_shift _) (isFree_shift _), Fintype.card_unit, Nat.cast_one]

/-- But there is a Bernoulli shift that is not treeable. -/
example : ∃ (Γ : Type) (_ : Group Γ), ¬ IsTreeable (shift Γ) (shiftMeasure Γ) := by
  obtain ⟨Γ, h1, -, -, -, -, -, h2, -⟩ := question_VI_2
  exact ⟨Γ, h1, h2⟩

end FreeGroup

end TreeableNotStronglyTreeable.ModelTests
