/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Adapted from `GroupApproximation/NaiveEntropy/Answer.lean` in the repository
SauersML/group-approximation (commit 59ef215f2).
-/
module

public import NaiveEntropy.Countable
public import NaiveEntropy.Topological
public import Mathlib.Dynamics.Ergodic.Action.Basic

/-!
# Infinite stabilizers force naive entropy zero

The three compared theorems.  Their definitions are in the file `Defs`, and the statements are those of the Challenge.

* `naiveEntropy_eq_zero_of_infinite_stabilizers` is the general theorem.  Its proof is in the files before this one.
* `finite_stabilizers_of_naiveEntropy_pos` answers Bowen's Question 9 (arXiv:1704.06349v3, page 59) for measure naive
  entropy.  The points with finite stabilizer form a measurable invariant set.  For an ergodic action this set or its
  complement has measure `0`, and in the first case the naive entropy is `0` by the general theorem.
* `not_topologicalVersion` answers it for topological naive entropy, by the example in the file `Topological`.

The proof of the general theorem is written out in this repository on the page
`positive-naive-entropy-finite-stabilizers-one-doubling`.  The files here follow it with two changes: slow growth is
proved by counting words, without amenability, and the sets of fixed points may overlap.
-/

@[expose] public section

set_option autoImplicit false

namespace NaiveEntropy

open MeasureTheory Filter

/-- **Infinite stabilizers force naive entropy zero.** Let a countable group `Γ` act on a standard
probability space `(X, μ)` and preserve `μ`. If the stabilizer of almost every point is infinite,
then the measure naive entropy of the action is `0`. The action need not be ergodic, and there is no
other condition on the group. -/
theorem naiveEntropy_eq_zero_of_infinite_stabilizers {Γ X : Type} [Group Γ] [Countable Γ]
    [MeasurableSpace X] [StandardBorelSpace X] [MulAction Γ X] [MeasurableConstSMul Γ X]
    (μ : Measure X) [IsProbabilityMeasure μ] [SMulInvariantMeasure Γ X μ]
    (h : ∀ᵐ x ∂μ, (MulAction.stabilizer Γ x : Set Γ).Infinite) : naiveEntropy Γ μ = 0 :=
  naiveEntropy_eq_zero μ (h.mono fun _ hx => Set.not_finite.2 hx)

section Stabilizers

variable {Γ X : Type*} [Group Γ] [MulAction Γ X]

theorem finite_stabilizer_smul (g : Γ) {x : X} (hx : (MulAction.stabilizer Γ x : Set Γ).Finite) :
    (MulAction.stabilizer Γ (g • x) : Set Γ).Finite := by
  refine (hx.image fun h => g * h * g⁻¹).subset fun k hk => ?_
  have h1 : k • g • x = g • x := MulAction.mem_stabilizer_iff.1 hk
  refine ⟨g⁻¹ * k * g, MulAction.mem_stabilizer_iff.2 ?_, ?_⟩
  · rw [mul_smul, mul_smul, h1, inv_smul_smul]
  · show g * (g⁻¹ * k * g) * g⁻¹ = k
    simp only [mul_assoc, mul_inv_cancel_left, mul_inv_cancel, mul_one]

theorem measurableSet_finite_stabilizer [Countable Γ] [MeasurableSpace X] [StandardBorelSpace X]
    [MeasurableConstSMul Γ X] : MeasurableSet {x : X | (MulAction.stabilizer Γ x : Set Γ).Finite} := by
  have h : {x : X | (MulAction.stabilizer Γ x : Set Γ).Finite}
      = ⋃ D : Finset Γ, ⋂ g : Γ, {x : X | g • x = x → g ∈ D} := by
    ext x
    rw [Set.mem_iUnion]
    constructor
    · intro hx
      have hx' : (MulAction.stabilizer Γ x : Set Γ).Finite := hx
      refine ⟨hx'.toFinset, Set.mem_iInter.2 fun g => ?_⟩
      show g • x = x → g ∈ hx'.toFinset
      exact fun hg => hx'.mem_toFinset.2 (MulAction.mem_stabilizer_iff.2 hg)
    · rintro ⟨D, hD⟩
      show (MulAction.stabilizer Γ x : Set Γ).Finite
      exact D.finite_toSet.subset fun g hg =>
        Finset.mem_coe.2 (Set.mem_iInter.1 hD g (MulAction.mem_stabilizer_iff.1 hg))
  rw [h]
  exact MeasurableSet.iUnion fun D => MeasurableSet.iInter fun g => measurableSet_fix_imp g _

end Stabilizers

/-- **Bowen's Question 9 for measure naive entropy: yes.** If an ergodic action of a countable group
has positive measure naive entropy, then almost every point has a finite stabilizer. -/
theorem finite_stabilizers_of_naiveEntropy_pos {Γ X : Type} [Group Γ] [Countable Γ]
    [MeasurableSpace X] [StandardBorelSpace X] [MulAction Γ X] [MeasurableConstSMul Γ X]
    (μ : Measure X) [IsProbabilityMeasure μ] [ErgodicSMul Γ X μ] (h : 0 < naiveEntropy Γ μ) :
    ∀ᵐ x ∂μ, (MulAction.stabilizer Γ x : Set Γ).Finite := by
  have hinv : ∀ g : Γ, (fun x : X => g • x) ⁻¹' {x : X | (MulAction.stabilizer Γ x : Set Γ).Finite}
      = {x : X | (MulAction.stabilizer Γ x : Set Γ).Finite} := fun g => Set.ext fun x => by
    show (MulAction.stabilizer Γ (g • x) : Set Γ).Finite ↔ (MulAction.stabilizer Γ x : Set Γ).Finite
    refine ⟨fun hx => ?_, finite_stabilizer_smul g⟩
    have h1 := finite_stabilizer_smul g⁻¹ hx
    rwa [inv_smul_smul] at h1
  have hconst := ErgodicSMul.aeconst_of_forall_preimage_smul_ae_eq (G := Γ) (μ := μ)
    measurableSet_finite_stabilizer fun g => EventuallyEqSet.of_eq (hinv g)
  rcases eventuallyEmptyOrUniv_iff.1 hconst with h1 | h1
  · exact h1
  · rw [naiveEntropy_eq_zero (Γ := Γ) μ h1] at h
    exact absurd h (lt_irrefl 0)

/-- **Bowen's Question 9 for topological naive entropy: no.** -/
theorem not_topologicalVersion : ¬ TopologicalVersion := by
  intro h
  have h1 := h Z Seqs (Measure.dirac still) topologicalNaiveEntropy_pos
  rw [ae_dirac_eq, eventually_pure] at h1
  refine Set.infinite_univ (α := Z) (h1.subset fun g _ => ?_)
  exact MulAction.mem_stabilizer_iff.2 (smul_still g)

end NaiveEntropy
