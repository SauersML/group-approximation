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
# Bowen's Question 9

The question is on page 59 of L. Bowen, *Examples in the entropy theory of countable group actions*,
arXiv:1704.06349v3.  The definitions are in the file `Defs`.

`question_9`: the measure version is true, and the topological version is false.

The points with finite stabilizer form a measurable invariant set.  For an ergodic action it has measure `0` or
its complement has measure `0`.  In the first case the measure naive entropy is `0` by `naiveEntropy_eq_zero`.

Two proofs of the measure version are written out in this repository.  The first one is on the page
`positive-naive-entropy-forces-finite-stabilizers-proof`.  The files here follow the shorter one, on the page
`positive-naive-entropy-finite-stabilizers-one-doubling`, with two changes: slow growth is proved by counting
words, without amenability, and the sets of fixed points may overlap.
-/

@[expose] public section

set_option autoImplicit false

namespace NaiveEntropy

open MeasureTheory Filter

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

/-- **The measure version is true.** If an ergodic action of a countable group has positive measure naive entropy,
then almost every point has a finite stabilizer. -/
theorem measureVersion : MeasureVersion := by
  intro Γ X _ _ _ _ _ _ μ _ _ hpos
  have hinv : ∀ g : Γ, (fun x : X => g • x) ⁻¹' {x : X | (MulAction.stabilizer Γ x : Set Γ).Finite}
      = {x : X | (MulAction.stabilizer Γ x : Set Γ).Finite} := fun g => Set.ext fun x => by
    show (MulAction.stabilizer Γ (g • x) : Set Γ).Finite ↔ (MulAction.stabilizer Γ x : Set Γ).Finite
    refine ⟨fun hx => ?_, finite_stabilizer_smul g⟩
    have h1 := finite_stabilizer_smul g⁻¹ hx
    rwa [inv_smul_smul] at h1
  have hconst := ErgodicSMul.aeconst_of_forall_preimage_smul_ae_eq (G := Γ) (μ := μ)
    measurableSet_finite_stabilizer fun g => EventuallyEqSet.of_eq (hinv g)
  rcases eventuallyEmptyOrUniv_iff.1 hconst with h | h
  · exact h
  · rw [naiveEntropy_eq_zero (Γ := Γ) μ h] at hpos
    exact absurd hpos (lt_irrefl 0)

/-- **Bowen's Question 9** (version 3 of the article). The measure version is true. The topological version is
false as printed, by a trivial example: the point mass at a fixed point of the shift. -/
theorem question_9 : MeasureVersion ∧ ¬ TopologicalVersion := ⟨measureVersion, not_topologicalVersion⟩

end NaiveEntropy
