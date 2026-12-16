/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FreeGroupThreeSteps.Semigroup
public import FreeGroupThreeSteps.Statement

/-!
# The answer to the question of Deroin, Navas and Rivas

The proof on paper is
the page `research/free-group-p-pinverse-p-fg-semigroup-proof.md`
of the repository SauersML/group-approximation. In rank two the semigroup here is the one of that
page. In rank three and higher it is a different one, because here one rule for the letters serves
all ranks.

* `strongAnswer`: for every `n ≥ 2` there is a finitely generated subsemigroup `P` of `F_n` that
  contains `1`, contains no other element together with its inverse, and satisfies `F_n = P P⁻¹ P`.
* `answer`: the printed question has the answer yes for every `n ≥ 2`, with `k = 3`.
-/

@[expose] public section

namespace DeroinNavasRivas

/-- For three factors the alternating product is `f_1 f_2⁻¹ f_3`. -/
theorem alternatingProduct_three {G : Type*} [Group G] (f : Fin 3 → G) :
    alternatingProduct f = f 0 * (f 1)⁻¹ * f 2 := by
  simp only [alternatingProduct, List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil]
  change f 0 ^ ((-1 : ℤ) ^ 0) * (f 1 ^ ((-1 : ℤ) ^ 1) * (f 2 ^ ((-1 : ℤ) ^ 2) * 1)) = _
  simp only [pow_zero, pow_one, neg_one_sq, zpow_one, zpow_neg_one, mul_one, mul_assoc]

/-- Three factors from `P` or `1` for every element: this is the property of the question for
`k = 3`. -/
theorem reaches_three {n : ℕ} {P : Subsemigroup (FreeGroup (Fin n))}
    (h : ∀ g : FreeGroup (Fin n), ∃ p q r : FreeGroup (Fin n),
      (p ∈ P ∨ p = 1) ∧ (q ∈ P ∨ q = 1) ∧ (r ∈ P ∨ r = 1) ∧ g = p * q⁻¹ * r) :
    Reaches n 3 P := by
  intro g
  obtain ⟨p, q, r, hp, hq, hr, e⟩ := h g
  refine ⟨![p, q, r], ?_, ?_⟩
  · intro i
    match i with
    | 0 => exact hp
    | 1 => exact hq
    | 2 => exact hr
  · rw [alternatingProduct_three]
    exact e.symm

/-! ## Rank at least two -/

theorem strongAnswer : StrongAnswer := by
  intro n hn
  haveI : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  exact DeroinNavasRivas.ThreeSteps.exists_pointed (Fin n)

theorem answer_of_strongAnswer : StrongAnswer → Answer := by
  intro h n hn
  obtain ⟨P, hS, -, hinv, h3⟩ := h n hn
  refine ⟨3, Nat.lt_succ_self 2, P, hS, ?_, reaches_three fun g ↦ ?_⟩
  · intro hP
    have hx : ∀ g : FreeGroup (Fin n), g ∈ P := fun g ↦ by
      rw [hP]
      exact Subsemigroup.mem_top g
    exact FreeGroup.of_ne_one (⟨0, by omega⟩ : Fin n) (hinv _ (hx _) (hx _))
  · obtain ⟨p, hp, q, hq, r, hr, e⟩ := h3 g
    exact ⟨p, q, r, Or.inl hp, Or.inl hq, Or.inl hr, e⟩

theorem answer : Answer := answer_of_strongAnswer strongAnswer

end DeroinNavasRivas
