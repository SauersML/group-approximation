import GroupApproximation.ThreeSteps.Semigroup
import GroupApproximation.ThreeSteps.Statement

/-!
# The answer to the question of Deroin, Navas and Rivas

The statements are in `GroupApproximation.ThreeSteps.Statement` (written by pal-lead), the
semigroup is in `GroupApproximation.ThreeSteps.Semigroup`.  The proof on paper, by ga-lists-dyn, is
the page `research/free-group-p-pinverse-p-fg-semigroup-proof.md`.  In rank two the semigroup here
is the one of that page.  In rank three and higher it is a different one, because here one rule for
the letters serves all ranks.

* `strongAnswer`: for every `n ≥ 2` there is a finitely generated subsemigroup `P` of `F_n` that
  contains `1`, contains no other element together with its inverse, and satisfies `F_n = P P⁻¹ P`.
* `answer`: the printed question has the answer yes for every `n ≥ 2`, with `k = 3`.
* `question_one`: for `n = 1` the answer is yes too, with the positive powers of the generator.
-/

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
  exact GroupApproximation.ThreeSteps.exists_pointed (Fin n)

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
  | C1 => exact ⟨0, (zpow_zero _).symm⟩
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

/-! ## The two tests of the statement file -/

example {G : Type*} [Group G] (f : Fin 3 → G) :
    alternatingProduct f = f 0 * (f 1)⁻¹ * f 2 := alternatingProduct_three f

example : Question 1 := question_one

end DeroinNavasRivas
