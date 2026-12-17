/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import JewettKriegerFreeGroups.Necessary

/-!
# Elements that act trivially on almost invariant sets

Let an action of any group on a probability space have a uniquely ergodic model, and let `A_n` be
asymptotically invariant sets. If the proportion of the points of `A_n` that are moved by an element
`g` of the group tends to zero, then `g` acts trivially on the whole space, in this sense: every
measurable set is invariant under `g` up to a null set.

* `HasUniquelyErgodicCompactModel.measure_change_eq_zero`: this theorem.
* `HasUniquelyErgodicCompactModel.measure_change_eq_zero_of_fixed`: the case where `g` fixes every
  point of every `A_n`.
* `ReappearsInAlmostInvariantParts.measure_change_eq_zero`: the same conclusion for an action that
  reappears in its almost invariant parts, which is what the proof uses of the model.

The theorem is about the space itself. Nothing is stated about its factors.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Filter Topology ProbabilityTheory
open scoped Pointwise symmDiff

namespace JewettKriegerFreeGroups

universe u v w

variable {G : Type u} [Group G] {X : Type w} [MeasurableSpace X] [MulAction G X]
  [MeasurableConstSMul G X] {μ : Measure X} [IsProbabilityMeasure μ]

/-- Two colours are different if and only if exactly one of them is `1`. -/
theorem ne_iff_fin_two : ∀ a b : Fin 2,
    a ≠ b ↔ (b = 1 ∧ ¬a = 1) ∨ (a = 1 ∧ ¬b = 1) := by decide

/-- **Elements that act trivially on almost invariant sets act trivially.** If the action reappears
in its almost invariant parts, and if the proportion of the points of `A_n` that are moved by `g`
tends to zero, then every measurable set is invariant under `g` up to a null set. -/
theorem ReappearsInAlmostInvariantParts.measure_change_eq_zero
    (h : ReappearsInAlmostInvariantParts G μ) {A : ℕ → Set X} (hA : AsymptoticallyInvariant G μ A)
    {g : G} (hg : Tendsto (fun n => (μ[|A n]).real {x | g • x ≠ x}) atTop (𝓝 0)) {S : Set X}
    (hS : MeasurableSet S) : μ.real (((fun x : X => g • x) ⁻¹' S) ∆ S) = 0 := by
  classical
  let α : X → Fin 2 := fun x => if x ∈ S then 1 else 0
  have hα : Measurable α := Measurable.ite hS measurable_const measurable_const
  let F : Finset G := {1, g⁻¹}
  have h1 : (1 : G) ∈ F := Finset.mem_insert_self _ _
  have h2 : g⁻¹ ∈ F := Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  let W : Finset ({g // g ∈ F} → Fin 2) := Finset.univ.filter fun w => w ⟨1, h1⟩ ≠ w ⟨g⁻¹, h2⟩
  have hW : ∀ (γ : X → Fin 2) (x : X), patternAt F γ x ∈ W ↔ γ x ≠ γ (g • x) := by
    intro γ x
    have h3 : patternAt F γ x ∈ W ↔ patternAt F γ x ⟨1, h1⟩ ≠ patternAt F γ x ⟨g⁻¹, h2⟩ :=
      Finset.mem_filter_univ _
    have h4 : patternAt F γ x ⟨1, h1⟩ = γ x := by
      change γ ((1 : G)⁻¹ • x) = γ x
      rw [inv_one, one_smul]
    have h5 : patternAt F γ x ⟨g⁻¹, h2⟩ = γ (g • x) := by
      change γ ((g⁻¹)⁻¹ • x) = γ (g • x)
      rw [inv_inv]
    rw [h4, h5] at h3
    exact h3
  have hαS : ∀ x, α x = 1 ↔ x ∈ S := by
    intro x
    change (if x ∈ S then (1 : Fin 2) else 0) = 1 ↔ x ∈ S
    by_cases h' : x ∈ S <;> simp [h']
  have hset : {x | patternAt F α x ∈ W} = ((fun x : X => g • x) ⁻¹' S) ∆ S := by
    ext x
    have h3 := (hW α x).trans (ne_iff_fin_two (α x) (α (g • x)))
    rw [hαS, hαS] at h3
    exact h3
  have hsub : ∀ γ : X → Fin 2, {x | patternAt F γ x ∈ W} ⊆ {x | g • x ≠ x} := by
    intro γ x hx hx'
    have h3 : γ x ≠ γ (g • x) := (hW γ x).mp hx
    exact h3 (congrArg γ hx').symm
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) measureReal_nonneg
  have hε2 : 0 < ε / 2 := half_pos hε
  obtain ⟨n, ⟨γ, -, hγ⟩, hn⟩ := ((h.eventually_exists hA hα F hε2).and
    ((tendsto_order.1 hg).2 _ hε2)).exists
  have hprob : IsProbabilityMeasure (μ[|A n]) := cond_isProbabilityMeasure (hA.2.1 n)
  have h3 := (abs_le.mp (hγ W)).1
  rw [hset] at h3
  have h4 : (μ[|A n]).real {x | patternAt F γ x ∈ W} ≤ (μ[|A n]).real {x | g • x ≠ x} :=
    measureReal_mono (hsub γ)
  have h5 : (μ[|A n]).real {x | g • x ≠ x} < ε / 2 := hn
  linarith

/-- **Elements that act trivially on almost invariant sets act trivially**, for an action that has a
uniquely ergodic model: if the proportion of the points of the asymptotically invariant sets `A_n`
that are moved by `g` tends to zero, then every measurable set is invariant under `g` up to a null
set. -/
theorem HasUniquelyErgodicCompactModel.measure_change_eq_zero [SMulInvariantMeasure G X μ]
    (h : HasUniquelyErgodicCompactModel.{u, v, w} G μ) {A : ℕ → Set X}
    (hA : AsymptoticallyInvariant G μ A) {g : G}
    (hg : Tendsto (fun n => (μ[|A n]).real {x | g • x ≠ x}) atTop (𝓝 0)) {S : Set X}
    (hS : MeasurableSet S) : μ.real (((fun x : X => g • x) ⁻¹' S) ∆ S) = 0 :=
  h.reappears.measure_change_eq_zero hA hg hS

/-- The case where `g` fixes every point of every `A_n`. -/
theorem HasUniquelyErgodicCompactModel.measure_change_eq_zero_of_fixed
    [SMulInvariantMeasure G X μ] (h : HasUniquelyErgodicCompactModel.{u, v, w} G μ)
    {A : ℕ → Set X} (hA : AsymptoticallyInvariant G μ A) {g : G}
    (hg : ∀ n, ∀ x ∈ A n, g • x = x) {S : Set X} (hS : MeasurableSet S) :
    μ.real (((fun x : X => g • x) ⁻¹' S) ∆ S) = 0 := by
  refine h.measure_change_eq_zero hA ?_ hS
  have e : ∀ n, (μ[|A n]).real {x | g • x ≠ x} = 0 := by
    intro n
    have h1 : A n ∩ {x | g • x ≠ x} = ∅ :=
      Set.eq_empty_of_forall_notMem fun x hx => hx.2 (hg n x hx.1)
    rw [cond_real_eq μ (hA.1 n), h1, measureReal_empty, zero_div]
  simp only [e]
  exact tendsto_const_nhds

end JewettKriegerFreeGroups
