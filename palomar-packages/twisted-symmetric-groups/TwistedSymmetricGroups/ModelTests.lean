/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import TwistedSymmetricGroups.Solution

/-!
# Tests of the definitions

`C(S_n)` itself satisfies all three conditions of the question: it is a finite quantum group, a
twist of `C(S_n)`, and a quantum permutation algebra with `m = n`. So the definitions can hold
together. Each definition except `IsFiniteQuantumGroup` is also shown to fail somewhere. Nothing
here is part of the compared statement.
-/

set_option autoImplicit false

namespace TwistedSymmetricGroups

open Coalgebra KleinPair
open scoped TensorProduct

noncomputable section

namespace FunctionAlgebra

variable {G : Type}

instance : StarRing (FunctionAlgebra G) := inferInstanceAs (StarRing (G → ℂ))

instance : StarModule ℂ (FunctionAlgebra G) := inferInstanceAs (StarModule ℂ (G → ℂ))

lemma fn_star (f : FunctionAlgebra G) (g : G) : fn (star f) g = star (fn f g) := rfl

lemma evalTwo_star (g h : G) (X : FunctionAlgebra G ⊗[ℂ] FunctionAlgebra G) :
    evalTwo fn g h (star X) = star (evalTwo fn g h X) := by
  induction X using TensorProduct.induction_on with
  | zero => simp only [star_zero, map_zero]
  | add X Y hX hY => rw [star_add, map_add, map_add, hX, hY, star_add]
  | tmul x y =>
    rw [TensorProduct.star_tmul, evalTwo_tmul, evalTwo_tmul, fn_star, fn_star, star_mul']

variable [Group G] [Fintype G] [DecidableEq G]

/-- `C(G)` is the algebra of functions on a finite quantum group. -/
theorem isFiniteQuantumGroup : IsFiniteQuantumGroup (FunctionAlgebra G) where
  finite := Module.Finite.equiv (fn (G := G)).symm
  cstar := ⟨G → ℂ, inferInstance, ⟨StarAlgEquiv.refl ℂ (G → ℂ)⟩⟩
  comul_star f := tensor_ext fn fun g h => by
    rw [evalTwo_star, evalTwo_comul, evalTwo_comul, fn_star]
  counit_star _ := rfl
  antipode_star f := ext_fn fun g => by
    rw [fn_antipode, fn_star, fn_star, fn_antipode]

/-- The pair `(1, 1)`. -/
def trivialPair (G : Type) [Group G] : KleinPair G where
  x := 1
  y := 1
  hx := one_mul 1
  hy := one_mul 1
  hxy := rfl

omit [Fintype G] [DecidableEq G] in
lemma mulFun_trivialPair (f g : G → ℂ) (t : G) : (trivialPair G).mulFun f g t = f t * g t := by
  have ha (p : Fin 4) : (trivialPair G).a p = 1 := by
    match p with
    | 0 => rfl
    | 1 => rfl
    | 2 => rfl
    | 3 => rfl
  have hb (p : Fin 4) : (trivialPair G).b p = 1 := by
    match p with
    | 0 => rfl
    | 1 => rfl
    | 2 => rfl
    | 3 => rfl
  simp only [mulFun, ha, hb, one_mul, mul_one, Fin.sum_univ_four, c_zero, c_one, c_two, c_three]
  ring

/-- `C(G)` is a twist of itself. -/
theorem isTwistOf_self : IsTwistOf (FunctionAlgebra G) (FunctionAlgebra G) :=
  ⟨KleinTwist.sigma (trivialPair G), KleinTwist.sigma (trivialPair G),
    KleinTwist.isTwoCocycle _, KleinTwist.isConvolutionInverse _, CoalgEquiv.refl ℂ _, rfl,
    fun x y => ext_fn fun t =>
      ((KleinTwist.fn_twistedMul (trivialPair G) x y t).trans (mulFun_trivialPair _ _ t)).symm⟩

/-- The permutation matrices as a matrix of functions: `v_{ij}(g) = 1` if `g j = i`. -/
def permMatrix (n : ℕ) (i j : Fin n) : FunctionAlgebra (Equiv.Perm (Fin n)) :=
  fn.symm fun g => if g j = i then 1 else 0

lemma fn_permMatrix {n : ℕ} (i j : Fin n) (g : Equiv.Perm (Fin n)) :
    fn (permMatrix n i j) g = if g j = i then 1 else 0 := rfl

lemma isMagic_permMatrix (n : ℕ) : IsMagic (permMatrix n) where
  row i j k := ext_fn fun g => by
    rw [fn_mul, fn_permMatrix, fn_permMatrix]
    rcases eq_or_ne j k with rfl | h
    · rw [if_pos rfl, fn_permMatrix]
      by_cases h1 : g j = i <;> simp [h1]
    · rw [if_neg h, map_zero, Pi.zero_apply]
      by_cases h1 : g j = i
      · rw [if_neg (fun h2 : g k = i => h (g.injective (h1.trans h2.symm))), mul_zero]
      · rw [if_neg h1, zero_mul]
  col i j k := ext_fn fun g => by
    rw [fn_mul, fn_permMatrix, fn_permMatrix]
    rcases eq_or_ne i k with rfl | h
    · rw [if_pos rfl, fn_permMatrix]
      by_cases h1 : g j = i <;> simp [h1]
    · rw [if_neg h, map_zero, Pi.zero_apply]
      by_cases h1 : g j = i
      · rw [if_neg (fun h2 : g j = k => h (h1.symm.trans h2)), mul_zero]
      · rw [if_neg h1, zero_mul]
  row_sum i := ext_fn fun g => by
    have e1 : g (g⁻¹ i) = i := ((Equiv.Perm.inv_eq_iff_eq (f := g)).1 rfl).symm
    have e2 (j : Fin n) (h : g j = i) : j = g⁻¹ i := (Equiv.Perm.eq_inv_iff_eq (f := g)).2 h
    rw [fn_sum, fn_one, Finset.sum_eq_single (g⁻¹ i)]
    · rw [fn_permMatrix, if_pos e1]
    · intro j _ hj
      rw [fn_permMatrix, if_neg fun h => hj (e2 j h)]
    · intro h
      exact absurd (Finset.mem_univ _) h
  col_sum i := ext_fn fun g => by
    rw [fn_sum, fn_one, Finset.sum_eq_single (g i)]
    · rw [fn_permMatrix, if_pos rfl]
    · intro j _ hj
      rw [fn_permMatrix, if_neg (Ne.symm hj)]
    · intro h
      exact absurd (Finset.mem_univ _) h

/-- `S_n` is a quantum permutation group on `n` points. -/
theorem isQuantumPermutationAlgebra (n : ℕ) :
    IsQuantumPermutationAlgebra (FunctionAlgebra (Equiv.Perm (Fin n))) := by
  refine ⟨n, permMatrix n, ⟨isMagic_permMatrix n, fun i j => ?_, fun i j => ?_⟩, ?_⟩
  · refine tensor_ext fn fun g h => ?_
    rw [evalTwo_comul, map_sum, Finset.sum_eq_single (h j)]
    · rw [evalTwo_tmul, fn_permMatrix, fn_permMatrix, fn_permMatrix, if_pos (rfl : h j = h j),
        mul_one, Equiv.Perm.mul_apply]
    · intro k _ hk
      rw [evalTwo_tmul, fn_permMatrix, fn_permMatrix, if_neg (Ne.symm hk), mul_zero]
    · intro hk
      exact absurd (Finset.mem_univ _) hk
  · rw [counit_eq, fn_permMatrix, Equiv.Perm.one_apply]
    exact if_congr eq_comm rfl rfl
  · refine (Algebra.eq_top_iff).mpr fun f => ?_
    have hpt (g : Equiv.Perm (Fin n)) : pt fn g ∈ Algebra.adjoin ℂ
        (Set.range fun p : Fin n × Fin n => permMatrix n p.1 p.2) := by
      have e : pt fn g = ∏ j, permMatrix n (g j) j := ext_fn fun h => by
        have e1 : fn (∏ j, permMatrix n (g j) j) h = ∏ j, fn (permMatrix n (g j) j) h :=
          Finset.prod_apply h Finset.univ fun j => permMatrix n (g j) j
        rw [e1, apply_pt]
        simp only [fn_permMatrix]
        rcases eq_or_ne h g with rfl | hne
        · simp
        · obtain ⟨j, hj⟩ : ∃ j, h j ≠ g j := by
            by_contra hno
            exact hne (Equiv.ext fun j => not_not.mp fun hj => hno ⟨j, hj⟩)
          rw [if_neg hne, Finset.prod_eq_zero (Finset.mem_univ j) (if_neg hj)]
      rw [e]
      exact Subalgebra.prod_mem _ fun j _ => Algebra.subset_adjoin ⟨(g j, j), rfl⟩
    rw [← sum_pt fn f]
    exact Subalgebra.sum_mem _ fun g _ => Subalgebra.smul_mem _ (hpt g) _

/-- All conditions of the question hold together for `C(S_n)`. -/
example (n : ℕ) : IsFiniteQuantumGroup (FunctionAlgebra (Equiv.Perm (Fin n))) ∧
    IsTwistOfGroup (Equiv.Perm (Fin n)) (FunctionAlgebra (Equiv.Perm (Fin n))) ∧
    IsQuantumPermutationAlgebra (FunctionAlgebra (Equiv.Perm (Fin n))) :=
  ⟨isFiniteQuantumGroup, ⟨_, _, _, isFunctionAlgebra, isTwistOf_self⟩,
    isQuantumPermutationAlgebra n⟩

end FunctionAlgebra

/-- The zero matrix of size one is not magic: its row does not have the sum `1`. -/
example : ¬ IsMagic (fun _ _ : Fin 1 => (0 : ℂ)) := fun h => by
  have e := h.row_sum 0
  simp at e

/-- The twist of `S_7` in the proof is not a quantum permutation algebra. -/
example : ¬ IsQuantumPermutationAlgebra
    (KleinTwist (kleinPair (Function.Embedding.refl (Fin 7)))) :=
  not_isQuantumPermutationAlgebra _

/-- Every quantum group has the trivial action: all points are fixed. -/
example {H : Type} [Ring H] [HopfAlgebra ℂ H] (m : ℕ) :
    IsAction fun i j : Fin m => if i = j then (1 : H) else 0 where
  magic :=
    { row := fun i j k => by
        rcases eq_or_ne j k with rfl | h
        · by_cases h' : i = j <;> simp [h']
        · by_cases h' : i = j
          · subst h'
            simp [h]
          · simp [h', h]
      col := fun i j k => by
        rcases eq_or_ne i k with rfl | h
        · by_cases h' : i = j <;> simp [h']
        · by_cases h' : i = j
          · subst h'
            simp [h, h.symm]
          · simp [h', h]
      row_sum := fun i => by simp
      col_sum := fun i => by simp }
  comul_eq i j := by
    rw [Finset.sum_eq_single i]
    · by_cases h : i = j <;> simp [h, Algebra.TensorProduct.one_def]
    · intro k _ hk
      simp [Ne.symm hk]
    · intro h
      exact absurd (Finset.mem_univ i) h
  counit_eq i j := by
    by_cases h : i = j <;> simp [h]

/-- The functions on a group with one element are not the function algebra of a group with two
elements: the dimensions differ. -/
example : ¬ IsFunctionAlgebra (Equiv.Perm (Fin 2)) (FunctionAlgebra (Equiv.Perm (Fin 1))) := by
  rintro ⟨e, -⟩
  have h := (FunctionAlgebra.fn.symm.trans e.toLinearEquiv).finrank_eq
  rw [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card, Fintype.card_perm,
    Fintype.card_perm] at h
  simp at h

/-- For the same reason one is not a twist of the other. -/
example : ¬ IsTwistOf (FunctionAlgebra (Equiv.Perm (Fin 1)))
    (FunctionAlgebra (Equiv.Perm (Fin 2))) := by
  rintro ⟨_, _, _, _, φ, -⟩
  have h := (FunctionAlgebra.fn.symm.trans
    (φ.toLinearEquiv.trans FunctionAlgebra.fn)).finrank_eq
  rw [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card, Fintype.card_perm,
    Fintype.card_perm] at h
  simp at h

end

end TwistedSymmetricGroups
