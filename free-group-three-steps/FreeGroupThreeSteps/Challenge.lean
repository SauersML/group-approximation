/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Algebra.Group.Subsemigroup.Basic
public import Mathlib.Algebra.Ring.Int.Defs
public import Mathlib.Data.Finset.Defs
public import Mathlib.GroupTheory.Finiteness
public import Mathlib.GroupTheory.FreeGroup.Basic
public import Mathlib.GroupTheory.QuotientGroup.Defs

/-!
# A question of Deroin, Navas and Rivas on free groups

B. Deroin, A. Navas and C. Rivas, *Groups, Orders, and Dynamics*, arXiv:1408.5805,
version 3, page 93, Question 2.2.45:

> Do there exist `k > 2` and a finitely-generated, proper subsemigroup `P` of `F_n` such that
> every element of `F_n` can be written in the form `f_1 f_2^{-1} f_3 ⋯ f_k^{(-1)^{k+1}}`, with all
> `f_1, …, f_k` belonging to `P ∪ {id}`?

The authors write that they "conjecture a negative answer".

`question_2_2_45` says that the answer is yes, and `three_factors` is a stronger form. `of_quotient` is
about all groups: the property passes from a quotient by a finitely generated normal subgroup to the group.

## How the words of the question are read

* **`F_n`** is the free group of rank `n`, here `FreeGroup (Fin n)`. The book does not write a
  condition on `n` in the question. For `n = 1` the answer is yes at once (take the positive
  integers in `ℤ`), and the theorem of Kielak just before the question also needs `n ≥ 2`, so the
  question is about `n ≥ 2`.
* **Finitely generated subsemigroup `P`**: a finite set `S` generates `P` as a semigroup. `P` need
  not contain `1`.
* **Proper**: `P` is not the whole group.
* **Any group `G`**: `HasProperty G k` asks for a finitely generated submonoid `P`, so `P` contains `1`, and
  the factors are taken from `P` itself. This is the same as factors from `P ∪ {1}`.
* **The product**: there are exactly `k` factors, each of them in `P` or equal to `1`, and the
  exponents are `1, -1, 1, …`. The indices in Lean start at `0`, so the factor with index `i` has
  the exponent `(-1)^i`.
-/

@[expose] public section

-- BEGIN SHARED BLOCK

set_option autoImplicit false

namespace DeroinNavasRivas

/-- The product `f_1 f_2^{-1} f_3 ⋯ f_k^{(-1)^{k+1}}`. The indices here start at `0`, so the factor
with index `i` has the exponent `(-1)^i`. -/
def alternatingProduct {G : Type*} [Group G] {k : ℕ} (f : Fin k → G) : G :=
  (List.ofFn fun i : Fin k => f i ^ ((-1 : ℤ) ^ (i : ℕ))).prod

/-- The property that the question asks for, for the free group of rank `n`, with exactly `k`
factors and the subsemigroup `P`. -/
def Reaches (n k : ℕ) (P : Subsemigroup (FreeGroup (Fin n))) : Prop :=
  ∀ g : FreeGroup (Fin n), ∃ f : Fin k → FreeGroup (Fin n),
    (∀ i, f i ∈ P ∨ f i = 1) ∧ alternatingProduct f = g

/-- The property of the question for any group `G`, with exactly `k` factors: there is a finitely
generated submonoid `P` of `G`, not the whole group, such that every element of `G` is a product
`f_1 f_2⁻¹ f_3 ⋯` of `k` factors from `P`. -/
def HasProperty (G : Type*) [Group G] (k : ℕ) : Prop :=
  ∃ P : Submonoid G, P.FG ∧ P ≠ ⊤ ∧
    ∀ g : G, ∃ f : Fin k → G, (∀ i, f i ∈ P) ∧ alternatingProduct f = g

/-- Question 2.2.45 for the free group of rank `n`. -/
def Question (n : ℕ) : Prop :=
  ∃ k : ℕ, 2 < k ∧ ∃ P : Subsemigroup (FreeGroup (Fin n)),
    (∃ S : Finset (FreeGroup (Fin n)), Subsemigroup.closure (S : Set (FreeGroup (Fin n))) = P) ∧
    P ≠ ⊤ ∧ Reaches n k P

-- END SHARED BLOCK

/-- **Question 2.2.45 of Deroin, Navas and Rivas, answered yes**, for the free group of every finite
rank `n ≥ 2`. -/
theorem question_2_2_45 :
    ∀ n : ℕ, 2 ≤ n → Question n := by
  sorry

/-- **The stronger form.** Three factors are enough: for every `n ≥ 2` there is a finitely generated
subsemigroup `P` of `F_n` with `F_n = P P⁻¹ P` that contains `1` and contains no other element
together with its inverse. -/
theorem three_factors :
    ∀ n : ℕ, 2 ≤ n → ∃ P : Subsemigroup (FreeGroup (Fin n)),
      (∃ S : Finset (FreeGroup (Fin n)), Subsemigroup.closure (S : Set (FreeGroup (Fin n))) = P) ∧
      (1 : FreeGroup (Fin n)) ∈ P ∧ (∀ g, g ∈ P → g⁻¹ ∈ P → g = 1) ∧
      ∀ g : FreeGroup (Fin n), ∃ p ∈ P, ∃ q ∈ P, ∃ r ∈ P, g = p * q⁻¹ * r := by
  sorry

/-- **From a quotient to the group.** Let `N` be a finitely generated normal subgroup of a group `G`. If
`G ⧸ N` has a finitely generated submonoid, not the whole group, such that every element is a product
`f_1 f_2⁻¹ f_3 ⋯` of `k` factors from it, then `G` has one too, with the same `k`. -/
theorem of_quotient {G : Type*} [Group G] (N : Subgroup G) [N.Normal] (hN : N.FG) {k : ℕ}
    (h : HasProperty (G ⧸ N) k) : HasProperty G k := by
  sorry

end DeroinNavasRivas
