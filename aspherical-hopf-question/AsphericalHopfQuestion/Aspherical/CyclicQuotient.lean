/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import AsphericalHopfQuestion.Soft
public import AsphericalHopfQuestion.Aspherical.Bridge

/-!
# The quotient of an acyclic space by an infinite cyclic group

An infinite cyclic group acts freely on the integer points and on the edges of the line, so its homology
vanishes from degree two on (`isZero_groupHomology_of_infinite_cyclic`).  Therefore the quotient of an
acyclic space by such a group has no homology from degree two on
(`isZero_homology_quotient_of_infinite_cyclic`).
-/

@[expose] public section

-- Several terms are compared after unfolding definitions in their types.
set_option backward.isDefEq.respectTransparency.types false

namespace AsphericalHopfQuestion.Aspherical

open CategoryTheory CategoryTheory.Limits groupHomology
open AsphericalHopfQuestion.Construction PermHomology

noncomputable section

/-! ## The line -/

/-- The edges between `0` and `n`, each from `i` to `i + 1`, with a minus sign for negative `n`. -/
def lineChain (n : ℤ) : ℤ →₀ ℤ :=
  ∑ i ∈ Finset.Ico 0 n, Finsupp.single i 1 - ∑ i ∈ Finset.Ico n 0, Finsupp.single i 1

theorem lineChain_succ (n : ℤ) : lineChain (n + 1) - lineChain n = Finsupp.single n 1 := by
  unfold lineChain
  rcases le_or_gt 0 n with h | h
  · have h1 : Finset.Ico 0 (n + 1) = insert n (Finset.Ico 0 n) := by
      ext i
      simp only [Finset.mem_Ico, Finset.mem_insert]
      omega
    have h2 : Finset.Ico (n + 1) 0 = ∅ := Finset.Ico_eq_empty (by omega)
    have h3 : Finset.Ico n 0 = ∅ := Finset.Ico_eq_empty (by omega)
    have h4 : n ∉ Finset.Ico 0 n := by simp
    rw [h1, h2, h3, Finset.sum_insert h4, Finset.sum_empty]
    abel
  · have h1 : Finset.Ico n 0 = insert n (Finset.Ico (n + 1) 0) := by
      ext i
      simp only [Finset.mem_Ico, Finset.mem_insert]
      omega
    have h2 : Finset.Ico 0 (n + 1) = ∅ := Finset.Ico_eq_empty (by omega)
    have h3 : Finset.Ico 0 n = ∅ := Finset.Ico_eq_empty (by omega)
    have h4 : n ∉ Finset.Ico (n + 1) 0 := by simp
    rw [h1, h2, h3, Finset.sum_insert h4, Finset.sum_empty]
    abel

/-- The line is a tree: the vertices are the integers, and the edge `i` leads from `i` to `i + 1`. -/
theorem isTree_line : IsTree (fun i : ℤ ↦ i) fun i : ℤ ↦ i + 1 := by
  refine ⟨0, lineChain, lineChain_succ, ?_⟩
  -- one step along the line changes both sides by the same amount
  have hstep : ∀ n : ℤ, bd (fun i : ℤ ↦ i) (fun i : ℤ ↦ i + 1) (lineChain (n + 1)) =
      bd (fun i : ℤ ↦ i) (fun i : ℤ ↦ i + 1) (lineChain n) +
        (Finsupp.single (n + 1) 1 - Finsupp.single n 1) := fun n ↦ by
    have h1 : lineChain (n + 1) = lineChain n + Finsupp.single n 1 := by
      rw [← lineChain_succ n]
      abel
    rw [h1, map_add]
    congr 1
    rw [bd, Finsupp.linearCombination_single, one_smul]
  have h0 : lineChain 0 = 0 := by
    unfold lineChain
    rw [Finset.Ico_self, Finset.sum_empty, sub_zero]
  intro v
  induction v using Int.induction_on with
  | zero => rw [h0, map_zero, sub_self]
  | succ i ih =>
    rw [hstep, ih]
    abel
  | pred i ih =>
    have h1 := hstep (-(i : ℤ) - 1)
    rw [sub_add_cancel, ih] at h1
    rw [eq_sub_of_add_eq h1.symm]
    abel

/-! ## The homology of an infinite cyclic group -/

/-- The homology of an infinite cyclic group vanishes from degree two on. -/
theorem isZero_groupHomology_of_infinite_cyclic {Q : Type} [Group Q] (e : Q ≃* Multiplicative ℤ)
    (n : ℕ) : IsZero (groupHomology (Rep.trivial ℤ Q ℤ) (n + 2)) := by
  -- the group moves the line
  letI : MulAction Q ℤ := MulAction.compHom ℤ e.toMonoidHom
  have hst : ∀ x : ℤ, Subsingleton (MulAction.stabilizer Q x) := fun x ↦ by
    have h : ∀ q : MulAction.stabilizer Q x, (q : Q) = 1 := fun q ↦ by
      have h1 : Multiplicative.toAdd (e q) + x = x := MulAction.mem_stabilizer_iff.1 q.2
      have h2 : Multiplicative.toAdd (e q) = 0 := add_eq_right.1 h1
      have h3 : e q = 1 := Multiplicative.toAdd.injective h2
      exact e.injective (h3.trans (map_one e).symm)
    exact ⟨fun a b ↦ Subtype.ext ((h a).trans (h b).symm)⟩
  refine isZero_of_tree' isTree_line (fun _ _ ↦ rfl) (fun q x ↦ ?_) (n + 1) (fun x ↦ ?_) fun x ↦ ?_
  · change Multiplicative.toAdd (e q) + x + 1 = Multiplicative.toAdd (e q) + (x + 1)
    exact add_assoc _ _ _
  · haveI := hst x
    exact isZero_groupHomology_succ_of_subsingleton _ (n + 1)
  · haveI := hst x
    exact isZero_groupHomology_succ_of_subsingleton _ n

/-! ## The quotient -/

/-- **The quotient of an acyclic space by an infinite cyclic group.**  Let an infinite cyclic group `Q`
act on a path connected space `E` without homology in positive degrees, such that `p : E → X` is a
quotient covering with group `Q`.  Then `X` has no homology from degree two on. -/
theorem isZero_homology_quotient_of_infinite_cyclic {Q E X : Type} [Group Q] [TopologicalSpace E]
    [TopologicalSpace X] [MulAction Q E] {p : E → X} (e : Q ≃* Multiplicative ℤ)
    (hp : IsQuotientCoveringMap p Q) (hc : PathConnectedSpace E)
    (hE : ∀ i : ℕ, 0 < i → IsZero (Homology i E)) (i : ℕ) (hi : 2 ≤ i) : IsZero (Homology i X) := by
  obtain ⟨n, rfl⟩ : ∃ n, i = n + 2 := ⟨i - 2, by omega⟩
  exact isZero_homology_quotient_of_isZero hp hc hE (n + 2) (by omega)
    (isZero_groupHomology_of_infinite_cyclic e n)

end

end AsphericalHopfQuestion.Aspherical
