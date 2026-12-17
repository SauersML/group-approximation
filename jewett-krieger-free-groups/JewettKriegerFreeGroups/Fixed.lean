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

/-- **Elements that act trivially on almost invariant sets act trivially.** If the action reappears
in its almost invariant parts, and if the proportion of the points of `A_n` that are moved by `g`
tends to zero, then every measurable set is invariant under `g` up to a null set. -/
theorem ReappearsInAlmostInvariantParts.measure_change_eq_zero
    (h : ReappearsInAlmostInvariantParts G μ) {A : ℕ → Set X} (hA : AsymptoticallyInvariant G μ A)
    {g : G} (hg : Tendsto (fun n => (μ[|A n]).real {x | g • x ≠ x}) atTop (𝓝 0)) {S : Set X}
    (hS : MeasurableSet S) : μ.real (((fun x : X => g • x) ⁻¹' S) ∆ S) = 0 := by
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) measureReal_nonneg
  have hε2 : 0 < ε / 2 := half_pos hε
  obtain ⟨n, ⟨C, -, -, hC⟩, hn⟩ := ((h.eventually_exists_set hA hS (fun _ : Unit => g) hε2).and
    ((tendsto_order.1 hg).2 _ hε2)).exists
  have hprob : IsProbabilityMeasure (μ[|A n]) := cond_isProbabilityMeasure (hA.2.1 n)
  have h3 := (abs_le.mp (hC ())).1
  have h4 : (μ[|A n]).real (((fun x : X => g • x) ⁻¹' C) ∆ C) ≤ (μ[|A n]).real {x | g • x ≠ x} := by
    refine measureReal_mono ?_
    intro x hx hx'
    rcases Set.mem_symmDiff.mp hx with ⟨h5, h6⟩ | ⟨h5, h6⟩
    · have h7 : g • x ∈ C := h5
      rw [hx'] at h7
      exact h6 h7
    · have h7 : g • x ∉ C := h6
      rw [hx'] at h7
      exact h7 h5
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
