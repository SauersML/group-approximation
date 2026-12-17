/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

/-!
# Finite degree stages of a free algebra over finite coefficients

After M. Kassabov, *Universal lattices and unbounded rank expanders*.
-/

@[expose] public noncomputable section

namespace GroupApproximation

namespace FreeAlgebraDegree

variable (X : Type*) [Fintype X]
variable (k : Type*) [CommSemiring k]

/-- Add one letter to the front of a list, as an embedding. -/
def consEmbedding (x : X) : List X ↪ List X where
  toFun := List.cons x
  inj' := fun _ _ h ↦ List.cons.inj h |>.2

/-- All words whose length is at most `n`. -/
noncomputable def listWordsLE : ℕ → Finset (List X)
  | 0 => {[]}
  | n + 1 => by
      classical
      exact listWordsLE n ∪
        (Finset.univ : Finset X).biUnion fun x ↦
          (listWordsLE n).map (consEmbedding X x)

@[simp] theorem mem_listWordsLE (w : List X) (n : ℕ) :
    w ∈ listWordsLE X n ↔ w.length ≤ n := by
  induction n generalizing w with
  | zero =>
      simp [listWordsLE]
  | succ n ih =>
      cases w with
      | nil =>
          have hnil : [] ∈ listWordsLE X n :=
            (ih []).2 (Nat.zero_le n)
          simp [listWordsLE, hnil]
      | cons x w =>
          simp only [listWordsLE, Finset.mem_union, ih, Finset.mem_biUnion]
          constructor
          · rintro (h | ⟨y, -, h⟩)
            · exact h.trans (Nat.le_succ n)
            · obtain ⟨u, hu, huw⟩ := Finset.mem_map.1 h
              have hl : u.length ≤ n := (ih u).1 hu
              have he : x :: w = y :: u := huw.symm
              rw [he, List.length_cons]
              exact Nat.add_le_add_right hl 1
          · intro h
            rw [List.length_cons] at h
            exact Or.inr ⟨x, Finset.mem_univ x,
              Finset.mem_map.2 ⟨w, (ih w).2 (Nat.le_of_add_le_add_right h), rfl⟩⟩

/-- Word length on the free monoid, transported from lists. -/
def freeWordLength (w : FreeMonoid X) : ℕ :=
  w.toList.length

/-- The finite set of free-monoid words of length at most `n`. -/
noncomputable def freeWordsLE (n : ℕ) : Finset (FreeMonoid X) :=
  (listWordsLE X n).map ⟨FreeMonoid.ofList, fun _ _ h ↦ congrArg FreeMonoid.toList h⟩

@[simp] theorem mem_freeWordsLE (w : FreeMonoid X) (n : ℕ) :
    w ∈ freeWordsLE X n ↔ freeWordLength X w ≤ n := by
  unfold freeWordsLE freeWordLength
  rw [Finset.mem_map]
  constructor
  · rintro ⟨l, hl, rfl⟩
    exact (mem_listWordsLE X l n).1 hl
  · intro h
    exact ⟨w.toList, (mem_listWordsLE X _ n).2 h, rfl⟩

omit [Fintype X] in
/-- Free-word length is additive under multiplication. -/
theorem freeWordLength_mul (u v : FreeMonoid X) :
    freeWordLength X (u * v) =
      freeWordLength X u + freeWordLength X v := by
  unfold freeWordLength
  rw [FreeMonoid.toList_mul, List.length_append]

omit [Fintype X] in
/-- The only free word of length zero is the identity word. -/
theorem freeWordLength_eq_zero_iff (w : FreeMonoid X) :
    freeWordLength X w = 0 ↔ w = 1 := by
  unfold freeWordLength
  rw [List.length_eq_zero_iff]
  constructor
  · intro hl
    exact congrArg FreeMonoid.ofList (hl.trans FreeMonoid.toList_one.symm)
  · rintro rfl
    exact FreeMonoid.toList_one

omit [Fintype X] in
@[simp] theorem freeWordLength_of (x : X) :
    freeWordLength X (FreeMonoid.of x) = 1 := by
  unfold freeWordLength
  rw [FreeMonoid.toList_of]
  rfl

/-- Polynomials supported on words of degree at most `n`. -/
noncomputable def degreeLE (n : ℕ) :
    Submodule k (FreeAlgebra k X) :=
  (MonoidAlgebra.supported k k
      (freeWordsLE X n : Set (FreeMonoid X))).comap
    (FreeAlgebra.equivMonoidAlgebraFreeMonoid
      (R := k) (X := X)).toLinearMap

theorem mem_degreeLE_iff (p : FreeAlgebra k X) (n : ℕ) :
    p ∈ degreeLE X k n ↔
      ∀ w ∈ (FreeAlgebra.equivMonoidAlgebraFreeMonoid
        (R := k) (X := X) p).coeff.support,
        freeWordLength X w ≤ n := by
  rw [degreeLE, Submodule.mem_comap, MonoidAlgebra.mem_supported]
  change
    (∀ w ∈ (FreeAlgebra.equivMonoidAlgebraFreeMonoid
      (R := k) (X := X) p).coeff.support,
      w ∈ freeWordsLE X n) ↔ _
  simp only [mem_freeWordsLE]

/-- Every degree stage over finite coefficients is a finite additive
group. -/
noncomputable instance finite_degreeLE [Finite k] (n : ℕ) :
    Finite (degreeLE X k n) := by
  let S : Set (FreeMonoid X) := freeWordsLE X n
  let V := MonoidAlgebra.supported k k S
  let toV : degreeLE X k n → V := fun p ↦
    ⟨FreeAlgebra.equivMonoidAlgebraFreeMonoid
      (R := k) (X := X) p.1, p.2⟩
  letI : Fintype S := Fintype.ofFinset (freeWordsLE X n) (by
    intro w
    rfl)
  let e := MonoidAlgebra.supportedEquivFinsupp
    (R := k) (S := k) S
  let coeffs : V → S → k := fun p w ↦ e p w
  letI : Finite V := Finite.of_injective coeffs fun p q h ↦ by
    apply e.injective
    ext w
    exact congrFun h w
  exact Finite.of_injective toV fun a b h ↦ by
    apply Subtype.ext
    apply (FreeAlgebra.equivMonoidAlgebraFreeMonoid
      (R := k) (X := X)).injective
    exact congrArg Subtype.val h

/-- The canonical basis monomial belonging to a free word. -/
noncomputable def wordMonomial (w : FreeMonoid X) :
    FreeAlgebra k X :=
  (FreeAlgebra.equivMonoidAlgebraFreeMonoid
    (R := k) (X := X)).symm (MonoidAlgebra.single w 1)

theorem wordMonomial_mem_degreeLE {w : FreeMonoid X} {n : ℕ}
    (hw : freeWordLength X w ≤ n) : wordMonomial X k w ∈ degreeLE X k n := by
  rw [mem_degreeLE_iff]
  intro v hv
  simp [wordMonomial] at hv
  rcases Finset.mem_singleton.mp
    (Finsupp.support_single_subset (Finsupp.mem_support_iff.mpr hv)) with rfl
  exact hw

/-- A total degree-stage version of a word monomial. Words outside the stage
are sent to zero; on words of length at most `n` this is the genuine basis
monomial. -/
noncomputable def wordMonomialInDegree (n : ℕ) (w : FreeMonoid X) :
    degreeLE X k n :=
  if hw : freeWordLength X w ≤ n then
    ⟨wordMonomial X k w, wordMonomial_mem_degreeLE X k hw⟩
  else 0

@[simp] theorem wordMonomialInDegree_of_le {n : ℕ} (w : FreeMonoid X)
    (hw : freeWordLength X w ≤ n) :
    wordMonomialInDegree X k n w =
      ⟨wordMonomial X k w, wordMonomial_mem_degreeLE X k hw⟩ := by
  simp [wordMonomialInDegree, hw]

@[simp] theorem wordMonomialInDegree_of_not_le {n : ℕ} (w : FreeMonoid X)
    (hw : ¬ freeWordLength X w ≤ n) :
    wordMonomialInDegree X k n w = 0 := by
  simp [wordMonomialInDegree, hw]

omit [Fintype X] in
/-- Multiplication of basis monomials is free-word concatenation. -/
theorem wordMonomial_mul (u v : FreeMonoid X) :
    wordMonomial X k u * wordMonomial X k v = wordMonomial X k (u * v) := by
  apply (FreeAlgebra.equivMonoidAlgebraFreeMonoid
    (R := k) (X := X)).injective
  simp [wordMonomial]

omit [Fintype X] in
@[simp] theorem wordMonomial_one : wordMonomial X k 1 = 1 := by
  unfold wordMonomial
  rw [← MonoidAlgebra.one_def]
  exact (FreeAlgebra.equivMonoidAlgebraFreeMonoid
    (R := k) (X := X)).symm.map_one

/-- The empty-word monomial has coefficient value one in every finite degree
stage. -/
@[simp] theorem wordMonomialInDegree_one_val (n : ℕ) :
    (wordMonomialInDegree X k n 1).1 = 1 := by
  have hlen : freeWordLength X (1 : FreeMonoid X) ≤ n := by
    rw [(freeWordLength_eq_zero_iff X 1).2 rfl]
    exact Nat.zero_le n
  rw [wordMonomialInDegree_of_le X k 1 hlen]
  change wordMonomial X k 1 = 1
  exact wordMonomial_one X k

omit [Fintype X] in
/-- A one-letter basis monomial is the corresponding canonical free-algebra
generator. -/
theorem wordMonomial_of (x : X) :
    wordMonomial X k (FreeMonoid.of x) = FreeAlgebra.ι k x := by
  apply (FreeAlgebra.equivMonoidAlgebraFreeMonoid
    (R := k) (X := X)).injective
  simp [wordMonomial, FreeAlgebra.equivMonoidAlgebraFreeMonoid]

omit [Fintype X] in
/-- Every nonempty free word has a first letter and a tail, with the exact
length relation needed for induction over the degree filtration. -/
theorem exists_of_mul_of_freeWordLength_pos (w : FreeMonoid X)
    (hw : 0 < freeWordLength X w) :
    ∃ x : X, ∃ v : FreeMonoid X,
      w = FreeMonoid.of x * v ∧
      freeWordLength X v + 1 = freeWordLength X w := by
  obtain ⟨l⟩ := w
  cases l with
  | nil => exact absurd hw (lt_irrefl 0)
  | cons x l =>
      have h : (FreeMonoid.of x * ⟨l⟩ : FreeMonoid X).toList = x :: l := by
        rw [FreeMonoid.toList_mul, FreeMonoid.toList_of]
        rfl
      exact ⟨x, ⟨l⟩, (congrArg FreeMonoid.ofList h).symm, rfl⟩

omit [Fintype X] in
/-- A positive-degree word monomial is a free generator times the monomial
of its tail. -/
theorem wordMonomial_eq_generator_mul_of_freeWordLength_pos
    (w : FreeMonoid X) (hw : 0 < freeWordLength X w) :
    ∃ x : X, ∃ v : FreeMonoid X,
      w = FreeMonoid.of x * v ∧
      wordMonomial X k w = FreeAlgebra.ι k x * wordMonomial X k v := by
  obtain ⟨x, v, hword, _⟩ := exists_of_mul_of_freeWordLength_pos X w hw
  refine ⟨x, v, hword, ?_⟩
  rw [hword, ← wordMonomial_mul X k (FreeMonoid.of x) v, wordMonomial_of]

omit [Fintype X] in
/-- Every free polynomial is the finite sum of its supported word terms. -/
theorem eq_sum_support_smul_wordMonomial (p : FreeAlgebra k X) :
    p = ∑ w ∈ (FreeAlgebra.equivMonoidAlgebraFreeMonoid
        (R := k) (X := X) p).coeff.support,
      ((FreeAlgebra.equivMonoidAlgebraFreeMonoid
        (R := k) (X := X) p).coeff w) • wordMonomial X k w := by
  apply (FreeAlgebra.equivMonoidAlgebraFreeMonoid
    (R := k) (X := X)).injective
  ext v
  simp [wordMonomial]
  have h := congrArg (fun f : FreeMonoid X →₀ k ↦ f v)
    (Finsupp.sum_single
      (FreeAlgebra.equivMonoidAlgebraFreeMonoid
        (R := k) (X := X) p).coeff)
  simpa [Finsupp.sum] using h.symm

/-- Every free polynomial lies in some finite degree stage. -/
theorem exists_mem_degreeLE (p : FreeAlgebra k X) :
    ∃ n, p ∈ degreeLE X k n := by
  let q := FreeAlgebra.equivMonoidAlgebraFreeMonoid
    (R := k) (X := X) p
  let n := ∑ w ∈ q.coeff.support, freeWordLength X w
  refine ⟨n, (mem_degreeLE_iff X k p n).2 ?_⟩
  intro w hw
  dsimp [n]
  exact Finset.single_le_sum
    (fun z hz ↦ Nat.zero_le (freeWordLength X z)) hw

end FreeAlgebraDegree

end GroupApproximation
