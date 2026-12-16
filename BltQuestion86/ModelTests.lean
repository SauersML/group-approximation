/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import Mathlib
import BltQuestion86.Solution

/-!
# Tests of the definitions

Each definition of the shared block is tried on objects where the answer is known, at least one where
it holds and one where it fails, so that a definition that is accidentally always true or always
false is caught. Nothing here is part of the compared statement.
-/

set_option autoImplicit false

namespace BltQuestion86

/-! ### `permDist` -/

/-- A transposition of two points moves all of them. -/
example : permDist (Equiv.swap (0 : Fin 2) 1) 1 = 1 := by
  have h : (Finset.univ.filter fun x : Fin 2 =>
      Equiv.swap (0 : Fin 2) 1 x ≠ (1 : Equiv.Perm (Fin 2)) x).card = 2 := by decide
  unfold permDist
  rw [h]
  norm_num

/-- A transposition of two of four points moves half of them. -/
example : permDist (Equiv.swap (0 : Fin 4) 1) 1 = 1 / 2 := by
  have h : (Finset.univ.filter fun x : Fin 4 =>
      Equiv.swap (0 : Fin 4) 1 x ≠ (1 : Equiv.Perm (Fin 4)) x).card = 2 := by decide
  unfold permDist
  rw [h]
  norm_num

/-! ### `IsLERF` -/

/-- Finite groups are LERF. -/
example (Γ : Type) [Group Γ] [Finite Γ] : IsLERF Γ := fun H _ g hg =>
  ⟨H, finiteIndex_of_map H id fun p q (h : p = q) => by
    rw [h, inv_mul_cancel]; exact H.one_mem, le_rfl, hg⟩

/-- The rational numbers are not LERF: they have no proper subgroup of finite index, so `1/2` is not
separated from the integers. -/
example : ¬ IsLERF (Multiplicative ℚ) := by
  intro h
  obtain ⟨K, hK, -, hgK⟩ := h (Subgroup.zpowers (Multiplicative.ofAdd (1 : ℚ)))
    ((Subgroup.fg_iff _).2 ⟨{Multiplicative.ofAdd (1 : ℚ)}, (Subgroup.zpowers_eq_closure _).symm,
      Set.finite_singleton _⟩) (Multiplicative.ofAdd (1 / 2 : ℚ)) (by
      rintro ⟨n, hn⟩
      have h1 : (n : ℚ) * 1 = 1 / 2 := by
        have h2 := congrArg Multiplicative.toAdd hn
        change Multiplicative.toAdd (Multiplicative.ofAdd (1 : ℚ) ^ n) = 1 / 2 at h2
        rwa [toAdd_zpow, toAdd_ofAdd, zsmul_eq_mul] at h2
      have h3 : ((2 * n : ℤ) : ℚ) = ((1 : ℤ) : ℚ) := by push_cast; linarith
      have h4 : 2 * n = 1 := Int.cast_injective h3
      omega)
  refine hgK ?_
  have h1 := K.pow_index_mem (Multiplicative.ofAdd (1 / 2 / (K.index : ℚ)))
  have h2 : ((K.index : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hK.index_ne_zero
  have h3 : Multiplicative.ofAdd (1 / 2 / (K.index : ℚ)) ^ K.index =
      Multiplicative.ofAdd (1 / 2 : ℚ) := by
    rw [← ofAdd_nsmul, nsmul_eq_mul]
    congr 1
    field_simp
  rwa [h3] at h1

/-! ### `IsAmenable` -/

/-- Finite groups are amenable. -/
example (Γ : Type) [Group Γ] [Finite Γ] : IsAmenable Γ := by
  classical
  intro S ε hε
  have := Fintype.ofFinite Γ
  refine ⟨Finset.univ, ⟨1, Finset.mem_univ _⟩, fun g _ => ?_⟩
  rw [Finset.filter_false_of_mem fun x _ h => h (Finset.mem_univ _), Finset.card_empty,
    Nat.cast_zero]
  exact mul_nonneg hε.le (Nat.cast_nonneg _)

/-- The first letter of a reduced word. -/
def firstLetter (x : FreeGroup (Fin 2)) : Option (Fin 2 × Bool) := x.toWord.head?

theorem firstLetter_mul (i : Fin 2) (x : FreeGroup (Fin 2)) (hx : firstLetter x ≠ some (i, false)) :
    firstLetter (FreeGroup.of i * x) = some (i, true) := by
  unfold firstLetter at hx ⊢
  rw [FreeGroup.toWord_mul, FreeGroup.toWord_of, List.singleton_append, FreeGroup.reduce.cons,
    FreeGroup.reduce_toWord]
  cases h : x.toWord with
  | nil => rfl
  | cons a l =>
    rw [h] at hx
    have h1 : ¬ (i = a.1 ∧ true = !a.2) := by
      rintro ⟨rfl, h2⟩
      refine hx ?_
      obtain ⟨j, b⟩ := a
      cases b
      · rfl
      · change true = false at h2
        cases h2
    change List.head? (if i = a.1 ∧ true = !a.2 then l else (i, true) :: a :: l) = _
    rw [ite_eq_right h1]
    rfl

/-- The free group on two generators is not amenable. -/
example : ¬ IsAmenable (FreeGroup (Fin 2)) := by
  classical
  intro h
  obtain ⟨A, hA, hS⟩ := h (Finset.univ.image FreeGroup.of) (1 / 4) (by norm_num)
  let B : Fin 2 × Bool → Finset (FreeGroup (Fin 2)) := fun l => A.filter fun x =>
    firstLetter x = some l
  have h1 : ∀ i : Fin 2, (A.card : ℝ) ≤ (B (i, false)).card + 1 / 4 * A.card +
      (B (i, true)).card := by
    intro i
    have h2 := hS (FreeGroup.of i) (Finset.mem_image_of_mem _ (Finset.mem_univ i))
    have h3 : A ⊆ B (i, false) ∪ A.filter (fun a => FreeGroup.of i * a ∉ A) ∪
        A.filter (fun a => FreeGroup.of i * a ∈ B (i, true)) := by
      intro x hx
      by_cases h4 : firstLetter x = some (i, false)
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hx, h4⟩))
      by_cases h5 : FreeGroup.of i * x ∈ A
      · exact Finset.mem_union_right _ (Finset.mem_filter.2
          ⟨hx, Finset.mem_filter.2 ⟨h5, firstLetter_mul i x h4⟩⟩)
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hx, h5⟩))
    have h4 : (A.filter (fun a => FreeGroup.of i * a ∈ B (i, true))).card ≤ (B (i, true)).card :=
      Finset.card_le_card_of_injOn (FreeGroup.of i * ·)
        (fun x hx => (Finset.mem_filter.1 (Finset.mem_coe.1 hx)).2)
        fun x _ y _ hxy => mul_left_cancel hxy
    have h5 := (Finset.card_le_card h3).trans ((Finset.card_union_le _ _).trans
      (add_le_add (Finset.card_union_le _ _) h4))
    have h6 : (A.card : ℝ) ≤ (B (i, false)).card +
        (A.filter (fun a => FreeGroup.of i * a ∉ A)).card + (B (i, true)).card := by
      exact_mod_cast h5
    have h7 : ((A.filter (fun a => FreeGroup.of i * a ∉ A)).card : ℝ) ≤ 1 / 4 * A.card := by
      convert h2
    linarith
  have h2 : (Finset.univ.biUnion B).card ≤ A.card := Finset.card_le_card fun x hx => by
    obtain ⟨l, -, hl⟩ := Finset.mem_biUnion.1 hx
    exact (Finset.mem_filter.1 hl).1
  rw [Finset.card_biUnion fun l _ l' _ hne => Finset.disjoint_left.2 fun x hx hx' => hne
    (Option.some.inj ((Finset.mem_filter.1 hx).2.symm.trans (Finset.mem_filter.1 hx').2)),
    Fintype.sum_prod_type, Fin.sum_univ_two, Fintype.sum_bool, Fintype.sum_bool] at h2
  have h3 : ((B (0, true)).card : ℝ) + (B (0, false)).card +
      ((B (1, true)).card + (B (1, false)).card) ≤ A.card := by exact_mod_cast h2
  have h4 : (0 : ℝ) < A.card := Nat.cast_pos.2 hA.card_pos
  have h5 := h1 0
  have h6 := h1 1
  linarith

/-! ### `IsStablePresentation` and `IsPermutationStable` -/

/-- The trivial group, presented without generators, is permutation stable. -/
example : IsPermutationStable (Multiplicative Unit) :=
  ⟨0, 1, fun _ => ⟨1, rfl⟩, fun ε hε => ⟨1, one_pos, ∅, fun _ hw => absurd hw (Finset.notMem_empty _),
    fun _ σ _ => ⟨σ, fun w _ => by rw [Subsingleton.elim w 1, map_one], by
      rw [Finset.univ_eq_empty, Finset.sum_empty]; exact hε.le⟩⟩⟩

/-- The free group on two generators is permutation stable: there are no equations. -/
example : IsPermutationStable (FreeGroup (Fin 2)) :=
  ⟨2, MonoidHom.id _, fun x => ⟨x, rfl⟩, fun ε hε => ⟨1, one_pos, ∅,
    fun _ hw => absurd hw (Finset.notMem_empty _),
    fun _ σ _ => ⟨σ, fun w hw => by rw [show w = 1 from hw, map_one], by
      rw [Finset.sum_eq_zero fun i _ => permDist_self _]; exact hε.le⟩⟩⟩

/-- The group of the main theorem is not permutation stable. -/
example : ¬ IsPermutationStable G := not_isPermutationStable_G

end BltQuestion86
