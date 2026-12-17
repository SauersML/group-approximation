/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

/-!
# Treeability goes up under weak containment

P. Burton and A. S. Kechris, *Weak containment of measure preserving group actions*,
arXiv:1611.07921v5, page 22, Problem 3.29:

> Let `a, b ∈ FR(Γ, X, μ)`, `a ≼ b` and assume that `E_a` is treeable. Is `E_b` treeable?

The answer is yes.

## How the words of the question are read

* **Action**: a countable group `Γ` acts on a standard Borel space by maps that preserve a
  probability measure. `FR(Γ, X, μ)` is the set of the free ones: almost every point is fixed by no
  group element except `1`. In the article `a` and `b` live on the same space without atoms. Here
  the two spaces may differ, and atoms are allowed.
* **Weakly contained**, `a ≼ b` (page 7, Definition 2.1): for measurable sets `A 1, ..., A n`, a
  finite `F ⊆ Γ` and `ε > 0` there are measurable sets `B 1, ..., B n` in the space of `b` with
  `|μ(γ(A i) ∩ A j) - ν(γ(B i) ∩ B j)| < ε` for all `γ ∈ F` and all `i, j`.
* **Treeable**: `E_a` is the relation "in the same orbit". It is treeable if there is a graph on the
  space with a measurable set of edges such that, up to a null set, the connected components are the
  orbits and there are no cycles. Such a graph is a *treeing*.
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

/-- **Burton and Kechris, Problem 3.29.** The answer is yes: if a free action `a` is treeable and
weakly contained in the free action `b`, then `b` is treeable. -/
theorem problem_3_29 (Γ : Type) [Group Γ] [Countable Γ]
    (X Y : Type) [MeasurableSpace X] [StandardBorelSpace X] [MeasurableSpace Y]
    [StandardBorelSpace Y] (μ : Measure X) [IsProbabilityMeasure μ]
    (ν : Measure Y) [IsProbabilityMeasure ν] (a : PMPAction Γ μ) (b : PMPAction Γ ν)
    (ha : IsFree a) (hb : IsFree b) (hab : WeaklyContained a b) (h : IsTreeable a) :
    IsTreeable b := by
  sorry

end BurtonKechris329
