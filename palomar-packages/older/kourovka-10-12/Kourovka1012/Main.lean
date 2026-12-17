/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Kourovka1012.FreePair
public import Kourovka1012.Quotients

/-!
# Kourovka Notebook, Problem 10.12: the answer is yes

`answerYes` proves the statement of `Kourovka1012/Statement.lean`: there is a
finitely generated cancellative semigroup of subexponential growth whose group of left quotients
has exponential growth. The group contains a free semigroup on two generators
(`Kourovka1012.val_injective`).
-/

@[expose] public section

namespace Kourovka1012

open Function Equiv

theorem genF_mul_self : genF * genF = 1 := by
  unfold genF
  rw [← map_mul, ← drv_add]
  have h : drv ((0, 0, 1) + (0, 0, 1)) = 1 := by
    funext m d
    change drv (0, 0, 2) m d = 1
    unfold drv
    split_ifs
    · simp [shift_zero]
    · exact flip_sq _
    · rfl
  rw [h, map_one]

theorem one_mem_closure_gens : (1 : Perm X) ∈ Subsemigroup.closure (gens : Set (Perm X)) := by
  have h : genF ∈ Subsemigroup.closure (gens : Set (Perm X)) :=
    Subsemigroup.subset_closure (mem_gens.2 (Or.inr (Or.inr (Or.inr rfl))))
  rw [← genF_mul_self]
  exact mul_mem h h

open scoped Classical in
/-- The four generators and their inverses. -/
noncomputable def gensInv : Finset (Perm X) := gens ∪ gens.image fun g => g⁻¹

theorem mem_gensInv (g : Perm X) : g ∈ gensInv ↔ g ∈ gens ∨ g⁻¹ ∈ gens := by
  classical
  unfold gensInv
  rw [Finset.mem_union, Finset.mem_image]
  refine or_congr Iff.rfl ⟨?_, fun h => ⟨g⁻¹, h, inv_inv g⟩⟩
  rintro ⟨h, hh, rfl⟩
  rwa [inv_inv]

theorem genG_eq : genG = genB * genC⁻¹ := eq_mul_inv_of_mul_eq genG_mul_genC

theorem two_mem_ball (b : Bool) : two b ∈ ball gensInv 4 := by
  have hA : genA ∈ ball gensInv 1 :=
    mem_ball_one ((mem_gensInv _).2 (Or.inl (mem_gens.2 (Or.inl rfl))))
  have hB : genB ∈ ball gensInv 1 :=
    mem_ball_one ((mem_gensInv _).2 (Or.inl (mem_gens.2 (Or.inr (Or.inl rfl)))))
  have hC : genC⁻¹ ∈ ball gensInv 1 := by
    refine mem_ball_one ((mem_gensInv _).2 (Or.inr ?_))
    rw [inv_inv]
    exact mem_gens.2 (Or.inr (Or.inr (Or.inl rfl)))
  have hF : genF ∈ ball gensInv 1 :=
    mem_ball_one ((mem_gensInv _).2 (Or.inl (mem_gens.2 (Or.inr (Or.inr (Or.inr rfl))))))
  have hAG : genA * genG ∈ ball gensInv 3 := by
    rw [genG_eq]
    exact mul_mem_ball hA (mul_mem_ball hB hC)
  cases b with
  | false => exact ball_mono (by omega) hAG
  | true => exact mul_mem_ball hAG hF

theorem val_eq_prodRev : val two = prodRev two := by
  funext l
  induction l with
  | nil => rfl
  | cons b l ih =>
    change val two l * two b = prodRev two l * two b
    rw [ih]

theorem hasExponentialGrowth_gensInv : HasExponentialGrowth gensInv := by
  have hinj : Injective (prodRev two) := by
    rw [← val_eq_prodRev]
    exact val_injective
  exact hasExponentialGrowth_of_two_pow
    (two_pow_le_growth hinj (prodRev_mem_ball two_mem_ball))

/-- **Kourovka Notebook, Problem 10.12, answered yes.** There is a finitely generated cancellative
semigroup of subexponential growth whose group of left quotients is a finitely generated group of
exponential growth. -/
theorem answerYes : AnswerYes :=
  answerYes_of one_mem_closure_gens hasSubexponentialGrowth_gens mem_gensInv
    hasExponentialGrowth_gensInv

end Kourovka1012

end
