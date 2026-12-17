import Mathlib

/-!
# A question of Deroin, Navas and Rivas on free groups

B. Deroin, A. Navas and C. Rivas, *Groups, Orders, and Dynamics*, arXiv:1408.5805,
Question 2.2.45:

> Do there exist `k > 2` and a finitely-generated, proper subsemigroup `P` of `F_n` such that
> every element of `F_n` can be written in the form `f_1 f_2^{-1} f_3 ⋯ f_k^{(-1)^{k+1}}`, with all
> `f_1, …, f_k` belonging to `P ∪ {id}`?

The authors write that they "conjecture a negative answer".

`F_n` is the free group of rank `n`. The book does not write a condition on `n` in the question.
For `n = 1` the answer is yes at once (take the positive integers in `ℤ`), and the theorem of
Kielak just before the question also needs `n ≥ 2`, so the question is about `n ≥ 2`.
-/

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

/-- The answer is yes for every rank `n ≥ 2`. -/
def Answer : Prop := ∀ n : ℕ, 2 ≤ n → Question n

/-- A stronger form: three factors are enough, and `P` can be chosen such that it contains `1` and
no other element together with its inverse. -/
def StrongAnswer : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∃ P : Subsemigroup (FreeGroup (Fin n)),
    (∃ S : Finset (FreeGroup (Fin n)), Subsemigroup.closure (S : Set (FreeGroup (Fin n))) = P) ∧
    (1 : FreeGroup (Fin n)) ∈ P ∧ (∀ g, g ∈ P → g⁻¹ ∈ P → g = 1) ∧
    ∀ g : FreeGroup (Fin n), ∃ p ∈ P, ∃ q ∈ P, ∃ r ∈ P, g = p * q⁻¹ * r

/-
To be proved, with these exact types:

theorem strongAnswer : StrongAnswer
theorem answer_of_strongAnswer : StrongAnswer → Answer
theorem answer : Answer

Tests that must compile next to them:

example {G : Type*} [Group G] (f : Fin 3 → G) :
    alternatingProduct f = f 0 * (f 1)⁻¹ * f 2
example : Question 1
-/

end DeroinNavasRivas
