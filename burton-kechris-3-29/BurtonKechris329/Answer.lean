/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import BurtonKechris329.Graphs
public import BurtonKechris329.Limit

/-!
# Treeability goes up under weak containment: the proof

This file proves the statement of `BurtonKechris329/Challenge.lean`. The shared block repeats its
definitions.

The steps are

1. `exists_wordTreeing_of_treeing` (`Graphs.lean`): a treeing of a free action is a *word treeing*, a
   family of labelled edges for which only trivial words in the free group on `Γ` lead back;
2. `exists_extension` (`Extension.lean`): the second action has an extension with a word treeing that
   can be imitated in the second action. This is a compactness argument, as in the work of Goldbring,
   Seward and Tucker-Drob;
3. `stability` (`Stability.lean`): graphs that look like a treeing in a finite window are close to a
   treeing;
4. `exists_wordTreeing_of_imitates` (`Limit.lean`): a sequence of imitations converges to a word
   treeing of the second action;
5. `treeing_graphOf` (`Graphs.lean`): a word treeing gives a treeing.

Finite groups are treated by `exists_wordTreeing_of_finite` (`Graphs.lean`).
-/

@[expose] public section

-- BEGIN SHARED BLOCK (byte-identical in `Challenge.lean` and `Solution.lean`)

set_option autoImplicit false

open MeasureTheory

namespace BurtonKechris329

/-- An action of the group `Γ` on `X` that preserves the measure `μ`. -/
structure PMPAction (Γ : Type*) [Group Γ] {X : Type*} [MeasurableSpace X] (μ : Measure X) where
  /-- The action. -/
  act : Γ → X → X
  act_one : ∀ x, act 1 x = x
  act_mul : ∀ g h x, act (g * h) x = act g (act h x)
  measurePreserving : ∀ g, MeasurePreserving (act g) μ μ

section Definitions

variable {Γ : Type*} [Group Γ] {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} {ν : Measure Y}

/-- The action is free: almost every point is fixed by no group element except `1`. -/
def IsFree (a : PMPAction Γ μ) : Prop := ∀ᵐ x ∂μ, ∀ g, a.act g x = x → g = 1

/-- The action `a` is weakly contained in the action `b`. -/
def WeaklyContained (a : PMPAction Γ μ) (b : PMPAction Γ ν) : Prop :=
  ∀ (n : ℕ) (A : Fin n → Set X), (∀ i, MeasurableSet (A i)) →
    ∀ (F : Finset Γ) (ε : ℝ), 0 < ε →
      ∃ B : Fin n → Set Y, (∀ i, MeasurableSet (B i)) ∧
        ∀ g ∈ F, ∀ i j, |μ.real (a.act g '' A i ∩ A j) - ν.real (b.act g '' B i ∩ B j)| < ε

/-- The graph `K` is a treeing of the action `a`: its set of edges is measurable, and for almost
every `x` the connected component of `x` is the orbit of `x`, and no cycle passes through `x`. -/
structure IsTreeing (a : PMPAction Γ μ) (K : SimpleGraph X) : Prop where
  measurableSet_adj : MeasurableSet {p : X × X | K.Adj p.1 p.2}
  reachable_iff : ∀ᵐ x ∂μ, ∀ y, K.Reachable x y ↔ ∃ g, a.act g x = y
  no_cycle : ∀ᵐ x ∂μ, ∀ c : K.Walk x x, ¬ c.IsCycle

/-- The action `a` is treeable. -/
def IsTreeable (a : PMPAction Γ μ) : Prop := ∃ K : SimpleGraph X, IsTreeing a K

end Definitions

-- END SHARED BLOCK

/-- An action in the sense of `PMPAction` as an action in the sense of Mathlib. -/
abbrev mulActionOf {Γ : Type*} [Group Γ] {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (a : PMPAction Γ μ) : MulAction Γ X where
  smul := a.act
  one_smul := a.act_one
  mul_smul := a.act_mul

/-- **Burton and Kechris, Problem 3.29.** The answer is yes: if a free action `a` is treeable and
weakly contained in the free action `b`, then `b` is treeable. -/
theorem problem_3_29 (Γ : Type) [Group Γ] [Countable Γ]
    (X Y : Type) [MeasurableSpace X] [StandardBorelSpace X] [MeasurableSpace Y]
    [StandardBorelSpace Y] (μ : Measure X) [IsProbabilityMeasure μ]
    (ν : Measure Y) [IsProbabilityMeasure ν] (a : PMPAction Γ μ) (b : PMPAction Γ ν)
    (ha : IsFree a) (hb : IsFree b) (hab : WeaklyContained a b) (h : IsTreeable a) :
    IsTreeable b := by
  letI : MulAction Γ X := mulActionOf a
  letI : MulAction Γ Y := mulActionOf b
  have hμ : Invariant Γ μ := a.measurePreserving
  have hν : Invariant Γ ν := b.measurePreserving
  have hrX := measurableEmbedding_embeddingReal X
  have hrY := measurableEmbedding_embeddingReal Y
  have hT : ∃ T : Y → Γ → Prop, IsWordTreeing ν T := by
    rcases finite_or_infinite Γ with hΓ | hΓ
    · exact exists_wordTreeing_of_finite hν.measurable hrY.measurable hrY.injective hb
    · obtain ⟨K, hK⟩ := h
      obtain ⟨T, hT, -⟩ := exists_wordTreeing_of_treeing hμ hrX.measurable hrX.injective ha
        hK.measurableSet_adj hK.reachable_iff hK.no_cycle
      exact exists_wordTreeing_of_weakIn hμ hν hab hT
  obtain ⟨T, hT⟩ := hT
  obtain ⟨h1, h2, h3⟩ := treeing_graphOf hν hrY.measurable hrY.injective hb hT
  exact ⟨graphOf T, h1, h2, h3⟩

end BurtonKechris329
