import GroupApproximation.Dye.Actions

/-!
# The word length `len A`

Facts on the word length for a finite set `A` that generates the group: triangle inequality,
inverses, words, finite balls; and for `ℤ` the word length is the absolute value.
-/

open Set
open scoped Pointwise

namespace NoQuantitativeDye

open GroupApproximation.WordMetric

variable {Γ : Type} [Group Γ] {A : Finset Γ}

theorem isSymmetricGeneratingSet (hA : Subgroup.closure (A : Set Γ) = ⊤) :
    IsSymmetricGeneratingSet ((A : Set Γ) ∪ (A : Set Γ)⁻¹) where
  inv_mem := by
    rintro x (h | h)
    · exact Or.inr (by rwa [Set.mem_inv, inv_inv])
    · exact Or.inl (Set.mem_inv.1 h)
  closure_eq := by
    rw [eq_top_iff, ← hA]
    exact Subgroup.closure_mono subset_union_left

theorem len_one (A : Finset Γ) : len A 1 = 0 := wordNorm_one _

theorem len_mul_le (hA : Subgroup.closure (A : Set Γ) = ⊤) (g h : Γ) :
    len A (g * h) ≤ len A g + len A h :=
  wordNorm_mul_le (isSymmetricGeneratingSet hA) g h

theorem len_inv (hA : Subgroup.closure (A : Set Γ) = ⊤) (g : Γ) : len A g⁻¹ = len A g :=
  wordNorm_inv (isSymmetricGeneratingSet hA) g

/-- The letters of a word: generators and their inverses. -/
def IsLetter (A : Finset Γ) (x : Γ) : Prop := x ∈ A ∨ x⁻¹ ∈ A

theorem exists_word (hA : Subgroup.closure (A : Set Γ) = ⊤) (g : Γ) :
    ∃ l : List Γ, (∀ x ∈ l, IsLetter A x) ∧ l.prod = g ∧ l.length = len A g := by
  obtain ⟨l, hl, hlen⟩ := exists_isWord_length_eq (isSymmetricGeneratingSet hA) g
  exact ⟨l, fun x hx ↦ hl.letters x hx, hl.prod_eq, hlen⟩

theorem len_prod_le {l : List Γ} (hl : ∀ x ∈ l, IsLetter A x) : len A l.prod ≤ l.length :=
  wordNorm_le_length ⟨fun x hx ↦ hl x hx, rfl⟩

theorem finite_ball (hA : Subgroup.closure (A : Set Γ) = ⊤) (r : ℕ) :
    {g : Γ | len A g ≤ r}.Finite := by
  induction r with
  | zero =>
    refine (Set.finite_singleton (1 : Γ)).subset fun g hg ↦ ?_
    exact (wordNorm_eq_zero_iff (isSymmetricGeneratingSet hA) g).1 (Nat.le_zero.1 hg)
  | succ r ih =>
    have hS : ((A : Set Γ) ∪ (A : Set Γ)⁻¹).Finite := A.finite_toSet.union A.finite_toSet.inv
    refine ((hS.mul ih).union ih).subset fun g hg ↦ ?_
    obtain ⟨l, hl, hprod, hlen⟩ := exists_word hA g
    have hg' : l.length ≤ r + 1 := hlen.trans_le hg
    cases l with
    | nil =>
      refine Or.inr ?_
      rw [← hprod, List.prod_nil, Set.mem_setOf_eq, len_one]
      exact Nat.zero_le r
    | cons c l =>
      refine Or.inl (Set.mem_mul.2 ⟨c, hl c List.mem_cons_self, l.prod, ?_, ?_⟩)
      · refine (len_prod_le fun x hx ↦ hl x (List.mem_cons_of_mem c hx)).trans ?_
        rw [List.length_cons] at hg'
        omega
      · rw [← hprod, List.prod_cons]

theorem countable_of_closure (hA : Subgroup.closure (A : Set Γ) = ⊤) : Countable Γ := by
  rw [← Set.countable_univ_iff]
  refine (Set.countable_iUnion fun r : ℕ ↦ (finite_ball hA r).countable).mono fun g _ ↦ ?_
  exact Set.mem_iUnion.2 ⟨len A g, le_refl (len A g)⟩

/-- The generator of `ℤ`. -/
def one : Finset (Multiplicative ℤ) := {Multiplicative.ofAdd 1}

theorem closure_one : Subgroup.closure (one : Set (Multiplicative ℤ)) = ⊤ := by
  rw [eq_top_iff]
  intro n _
  have h1 : Multiplicative.ofAdd (1 : ℤ) ∈ Subgroup.closure (one : Set (Multiplicative ℤ)) :=
    Subgroup.subset_closure (Finset.mem_coe.2 (Finset.mem_singleton_self _))
  have h2 : n = Multiplicative.ofAdd (1 : ℤ) ^ n.toAdd := by
    rw [← ofAdd_zsmul, smul_eq_mul, mul_one, ofAdd_toAdd]
  rw [h2]
  exact Subgroup.zpow_mem _ h1 _

theorem natAbs_prod_le (l : List (Multiplicative ℤ)) (hl : ∀ x ∈ l, IsLetter one x) :
    l.prod.toAdd.natAbs ≤ l.length := by
  induction l with
  | nil => simp
  | cons c l ih =>
    have h1 := ih fun x hx ↦ hl x (List.mem_cons_of_mem c hx)
    have h2 : c.toAdd = 1 ∨ c.toAdd = -1 := by
      rcases hl c List.mem_cons_self with h | h
      · refine Or.inl ?_
        rw [Finset.mem_singleton.1 h, toAdd_ofAdd]
      · refine Or.inr ?_
        have h3 : c⁻¹.toAdd = 1 := by rw [Finset.mem_singleton.1 h, toAdd_ofAdd]
        rw [toAdd_inv] at h3
        omega
    rw [List.prod_cons, List.length_cons, toAdd_mul]
    omega

theorem natAbs_le_len (n : Multiplicative ℤ) : n.toAdd.natAbs ≤ len one n := by
  obtain ⟨l, hl, hprod, hlen⟩ := exists_word closure_one n
  rw [← hlen, ← hprod]
  exact natAbs_prod_le l hl

theorem len_ofAdd_natCast_le (k : ℕ) : len one (Multiplicative.ofAdd (k : ℤ)) ≤ k := by
  have h1 : (List.replicate k (Multiplicative.ofAdd (1 : ℤ))).prod =
      Multiplicative.ofAdd (k : ℤ) := by
    rw [List.prod_replicate, ← ofAdd_nsmul]
    exact congrArg (fun z : ℤ ↦ Multiplicative.ofAdd z) (nsmul_one k)
  have h2 : ∀ x ∈ List.replicate k (Multiplicative.ofAdd (1 : ℤ)), IsLetter one x :=
    fun x hx ↦ Or.inl (Finset.mem_singleton.2 (List.eq_of_mem_replicate hx))
  have h3 := len_prod_le h2
  rwa [h1, List.length_replicate] at h3

/-- For `ℤ` the word length is the absolute value. -/
theorem len_eq_natAbs (n : Multiplicative ℤ) : len one n = n.toAdd.natAbs := by
  refine le_antisymm ?_ (natAbs_le_len n)
  obtain ⟨k, hk | hk⟩ := Int.eq_nat_or_neg n.toAdd
  · have h1 : n = Multiplicative.ofAdd (k : ℤ) := by rw [← hk, ofAdd_toAdd]
    have h2 : n.toAdd.natAbs = k := by omega
    rw [h2, h1]
    exact len_ofAdd_natCast_le k
  · have h1 : n = (Multiplicative.ofAdd (k : ℤ))⁻¹ := by rw [← ofAdd_neg, ← hk, ofAdd_toAdd]
    have h2 : n.toAdd.natAbs = k := by omega
    rw [h2, h1, len_inv closure_one]
    exact len_ofAdd_natCast_le k

end NoQuantitativeDye
