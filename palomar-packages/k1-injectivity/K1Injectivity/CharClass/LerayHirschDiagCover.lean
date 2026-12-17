/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import K1Injectivity.CharClass.BundleBasic
public import K1Injectivity.CharClass.LerayHirschUnion

/-! # The diagonal cover of a projection-valued bundle -/

@[expose] public section

-- Several terms are compared after unfolding the complexes of chains.
set_option backward.isDefEq.respectTransparency.types false

set_option autoImplicit false

namespace K1Injectivity
namespace CharClass
namespace LH

open CategoryTheory TopologicalSpace

noncomputable section

variable {X : Type} [TopologicalSpace X] {ι : Type} [Fintype ι] {P : TopCat.{0}}

/-- The open set of the base where the `i`-th diagonal entry does not vanish. -/
def diagOpen (p : Bundle X ι) (i : ι) : Opens (TopCat.of X) :=
  ⟨{x : X | p x i i ≠ 0},
    (p.continuous.matrix_elem i i).isOpen_preimage {0}ᶜ isOpen_compl_singleton⟩

@[simp] theorem mem_diagOpen {p : Bundle X ι} {i : ι} {x : X} :
    x ∈ diagOpen p i ↔ p x i i ≠ 0 := Iff.rfl

/-- **The diagonal sets cover the base.**  A projection of trace one cannot have
all its diagonal entries vanish. -/
theorem exists_mem_diagOpen (p : Bundle X ι) (hp : ∀ x, (p x).trace = 1) (x : X) :
    ∃ i : ι, x ∈ diagOpen p i := by
  by_contra h
  have hall : ∀ i : ι, p x i i = 0 := by
    intro i
    by_contra hne
    exact h ⟨i, hne⟩
  have htr : (p x).trace = 0 := by
    show (∑ i, p x i i) = 0
    exact Finset.sum_eq_zero fun i _ => hall i
  rw [hp x] at htr
  exact one_ne_zero htr

/-- **Leray–Hirsch from the diagonal cover.**  No compactness: the index type is
finite, so the cover is finite for free. -/
theorem lerayHirschGraded_of_diagCover [Nonempty ι] (p : Bundle X ι)
    (hp : ∀ x, (p x).trace = 1) (f : P ⟶ TopCat.of X) (ξ : Hmod2 P 2) (r : ℕ)
    (hLH : ∀ (i : ι) (W : Opens (TopCat.of X)), LHOver f ξ r (diagOpen p i ⊓ W)) :
    LerayHirschGraded f ξ r := by
  classical
  refine lerayHirschGraded_of_finite_cover f ξ r
    (fun A => ∃ (i : ι) (W : Opens (TopCat.of X)), A = diagOpen p i ⊓ W)
    ?_ ?_ ((Finset.univ : Finset ι).toList.map (fun i => diagOpen p i)) ?_ ⊥ ?_ ?_
  · rintro A W ⟨i, W', rfl⟩
    exact ⟨i, W' ⊓ W, by rw [inf_assoc]⟩
  · rintro A ⟨i, W, rfl⟩
    exact hLH i W
  · intro B hB
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hB
    exact ⟨i, ⊤, by rw [inf_top_eq]⟩
  · exact ⟨Classical.arbitrary ι, ⊥, by rw [inf_bot_eq]⟩
  · refine foldr_sup_eq_top _ _ fun x => ?_
    obtain ⟨i, hi⟩ := exists_mem_diagOpen p hp x
    exact Or.inr ⟨diagOpen p i,
      List.mem_map.mpr ⟨i, Finset.mem_toList.mpr (Finset.mem_univ i), rfl⟩, hi⟩

end

end LH
end CharClass
end K1Injectivity
