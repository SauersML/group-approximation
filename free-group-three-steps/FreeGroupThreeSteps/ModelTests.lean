/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FreeGroupThreeSteps.Main

/-!
# Tests of the definitions in the statement

* `alternatingProduct_three` (in `Main.lean`): for `k = 3` the product is `f_1 f_2⁻¹ f_3`.
* `not_reaches_one`: one factor is never enough for a proper subsemigroup, so the property is not
  empty of content.
* `question_one`: for `n = 1` the answer is yes too, with the positive powers of the generator.
-/

@[expose] public section

namespace DeroinNavasRivas

/-! ## One factor -/

theorem alternatingProduct_one {G : Type*} [Group G] (f : Fin 1 → G) :
    alternatingProduct f = f 0 := by
  simp only [alternatingProduct, List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil]
  change f 0 ^ ((-1 : ℤ) ^ 0) * 1 = _
  rw [pow_zero, zpow_one, mul_one]

/-- One factor is not enough, whatever proper subsemigroup one takes. -/
theorem not_reaches_one {n : ℕ} (hn : 1 ≤ n) {P : Subsemigroup (FreeGroup (Fin n))} (hP : P ≠ ⊤) :
    ¬ Reaches n 1 P := by
  intro h
  have k : ∀ g : FreeGroup (Fin n), g ∈ P ∨ g = 1 := by
    intro g
    obtain ⟨f, hf, e⟩ := h g
    rw [← e, alternatingProduct_one]
    exact hf 0
  have x1 : FreeGroup.of (⟨0, hn⟩ : Fin n) ≠ 1 := FreeGroup.of_ne_one _
  have hx := (k (FreeGroup.of (⟨0, hn⟩ : Fin n))).resolve_right x1
  have hy := (k (FreeGroup.of (⟨0, hn⟩ : Fin n))⁻¹).resolve_right fun e ↦ x1 (inv_eq_one.mp e)
  have h1 : (1 : FreeGroup (Fin n)) ∈ P := by
    have h2 := P.mul_mem hx hy
    rwa [mul_inv_cancel] at h2
  refine hP (top_unique fun g _ ↦ ?_)
  rcases k g with hg | hg
  · exact hg
  · rw [hg]
    exact h1

/-! ## Rank one -/

/-- The positive powers of the generator of the free group of rank one. -/
def positivePowers : Subsemigroup (FreeGroup (Fin 1)) where
  carrier := {g | ∃ n : ℕ, g = (FreeGroup.of 0 : FreeGroup (Fin 1)) ^ (n + 1)}
  mul_mem' := by
    rintro _ _ ⟨m, rfl⟩ ⟨n, rfl⟩
    exact ⟨m + 1 + n, (pow_add _ (m + 1) (n + 1)).symm⟩

theorem mem_positivePowers {g : FreeGroup (Fin 1)} :
    g ∈ positivePowers ↔ ∃ n : ℕ, g = (FreeGroup.of 0 : FreeGroup (Fin 1)) ^ (n + 1) := Iff.rfl

theorem closure_generator :
    Subsemigroup.closure {(FreeGroup.of 0 : FreeGroup (Fin 1))} = positivePowers := by
  have h0 : (FreeGroup.of 0 : FreeGroup (Fin 1)) ∈
      Subsemigroup.closure {(FreeGroup.of 0 : FreeGroup (Fin 1))} :=
    Subsemigroup.subset_closure (Set.mem_singleton _)
  apply le_antisymm
  · refine Subsemigroup.closure_le.mpr (Set.singleton_subset_iff.mpr ?_)
    exact mem_positivePowers.mpr ⟨0, (pow_one _).symm⟩
  · intro g hg
    obtain ⟨n, e⟩ := mem_positivePowers.mp hg
    rw [e]
    clear e hg
    induction n with
    | zero =>
      rw [zero_add, pow_one]
      exact h0
    | succ n ih =>
      rw [pow_succ]
      exact mul_mem ih h0

theorem positivePowers_ne_top : positivePowers ≠ ⊤ := by
  intro h
  have k : (1 : FreeGroup (Fin 1)) ∈ positivePowers := by
    rw [h]
    exact Subsemigroup.mem_top _
  obtain ⟨n, e⟩ := mem_positivePowers.mp k
  have l : (FreeGroup.toWord (1 : FreeGroup (Fin 1))).length =
      (FreeGroup.toWord ((FreeGroup.of 0 : FreeGroup (Fin 1)) ^ (n + 1))).length :=
    congrArg (fun g ↦ (FreeGroup.toWord g).length) e
  rw [FreeGroup.toWord_one, FreeGroup.toWord_of_pow, List.length_replicate] at l
  exact absurd l (Nat.succ_ne_zero n).symm

theorem exists_zpow (g : FreeGroup (Fin 1)) :
    ∃ m : ℤ, g = (FreeGroup.of 0 : FreeGroup (Fin 1)) ^ m := by
  induction g using FreeGroup.induction_on with
  | one => exact ⟨0, (zpow_zero _).symm⟩
  | of i => exact ⟨1, by rw [Subsingleton.elim i 0, zpow_one]⟩
  | inv_of i h =>
    obtain ⟨m, e⟩ := h
    exact ⟨-m, by rw [e, zpow_neg]⟩
  | mul x y h h' =>
    obtain ⟨m, e⟩ := h
    obtain ⟨n, e'⟩ := h'
    exact ⟨m + n, by rw [e, e', zpow_add]⟩

/-- For `n = 1` the answer is yes as well. -/
theorem question_one : Question 1 := by
  refine ⟨3, Nat.lt_succ_self 2, positivePowers, ⟨{FreeGroup.of 0}, ?_⟩, positivePowers_ne_top,
    reaches_three fun g ↦ ?_⟩
  · rw [Finset.coe_singleton]
    exact closure_generator
  · have h : ∀ n : ℕ, (FreeGroup.of 0 : FreeGroup (Fin 1)) ^ n ∈ positivePowers ∨
        (FreeGroup.of 0 : FreeGroup (Fin 1)) ^ n = 1 := by
      intro n
      cases n with
      | zero => exact Or.inr (pow_zero _)
      | succ n => exact Or.inl (mem_positivePowers.mpr ⟨n, rfl⟩)
    obtain ⟨m, e⟩ := exists_zpow g
    obtain ⟨n, hm | hm⟩ := m.eq_nat_or_neg
    · refine ⟨(FreeGroup.of 0 : FreeGroup (Fin 1)) ^ n, 1, 1, h n, Or.inr rfl, Or.inr rfl, ?_⟩
      rw [e, hm, zpow_natCast, inv_one, mul_one, mul_one]
    · refine ⟨1, (FreeGroup.of 0 : FreeGroup (Fin 1)) ^ n, 1, Or.inr rfl, h n, Or.inr rfl, ?_⟩
      rw [e, hm, zpow_neg, zpow_natCast, one_mul, mul_one]

end DeroinNavasRivas
