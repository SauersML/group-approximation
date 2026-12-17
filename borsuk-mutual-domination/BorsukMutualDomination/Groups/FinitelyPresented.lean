/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import BorsukMutualDomination.Groups.KervaireSteinberg

/-!
# The Steinberg group of a free algebra is finitely presented

For the free algebra `ℤ⟨X⟩` on a finite alphabet `X`, in rank at least five.
-/

@[expose] public section

set_option autoImplicit false

section

namespace BorsukMutualDomination

namespace FreeAlgebraDegree

variable (X : Type*) [Fintype X]
variable (k : Type*) [CommSemiring k]

/-- The canonical basis monomial belonging to a free word. -/
noncomputable def wordMonomial (w : FreeMonoid X) :
    FreeAlgebra k X :=
  (FreeAlgebra.equivMonoidAlgebraFreeMonoid
    (R := k) (X := X)).symm (MonoidAlgebra.single w 1)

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

omit [Fintype X] in
/-- A one-letter basis monomial is the corresponding canonical free-algebra
generator. -/
theorem wordMonomial_of (x : X) :
    wordMonomial X k (FreeMonoid.of x) = FreeAlgebra.ι k x := by
  apply (FreeAlgebra.equivMonoidAlgebraFreeMonoid
    (R := k) (X := X)).injective
  simp [wordMonomial, FreeAlgebra.equivMonoidAlgebraFreeMonoid]

end FreeAlgebraDegree

end BorsukMutualDomination

end

section

namespace BorsukMutualDomination.FreeSteinberg

open scoped commutatorElement

noncomputable section

variable (X : Type*) (d : ℕ)

/-! ## Generators and relators -/

/-- Generators: an ordered pair of indices and an optional letter. -/
abbrev Gen := Fin (d + 5) × Fin (d + 5) × Option X

/-- Index data of the commutation relators. -/
abbrev R1Dom :=
  {q : Gen X d × Gen X d //
    q.1.1 ≠ q.1.2.1 ∧ q.2.1 ≠ q.2.2.1 ∧ q.1.2.1 ≠ q.2.1 ∧ q.1.1 ≠ q.2.2.1}

/-- Index data of the adjacent relators with unit left entry. -/
abbrev R2Dom :=
  {q : Fin (d + 5) × Fin (d + 5) × Fin (d + 5) × Option X //
    q.1 ≠ q.2.1 ∧ q.2.1 ≠ q.2.2.1 ∧ q.1 ≠ q.2.2.1}

/-- Index data of the adjacent relators with a letter as left entry. -/
abbrev R3Dom :=
  {q : Fin (d + 5) × Fin (d + 5) × Fin (d + 5) × X //
    q.1 ≠ q.2.1 ∧ q.2.1 ≠ q.2.2.1 ∧ q.1 ≠ q.2.2.1}

/-- Diagonal generators are trivial. -/
def r0 (p : Fin (d + 5) × Option X) : FreeGroup (Gen X d) :=
  FreeGroup.of (p.1, p.1, p.2)

/-- Commutation relators. -/
def r1 (q : R1Dom X d) : FreeGroup (Gen X d) :=
  ⁅FreeGroup.of q.1.1, FreeGroup.of q.1.2⁆

/-- Adjacent relators `⁅g(i, j, none), g(j, k, t)⁆ g(i, k, t)⁻¹`. -/
def r2 (q : R2Dom X d) : FreeGroup (Gen X d) :=
  ⁅FreeGroup.of ((q.1.1, q.1.2.1, none) : Gen X d),
      FreeGroup.of ((q.1.2.1, q.1.2.2.1, q.1.2.2.2) : Gen X d)⁆ *
    (FreeGroup.of ((q.1.1, q.1.2.2.1, q.1.2.2.2) : Gen X d))⁻¹

/-- Adjacent relators `⁅g(i, j, some a), g(j, k, none)⁆ g(i, k, some a)⁻¹`. -/
def r3 (q : R3Dom X d) : FreeGroup (Gen X d) :=
  ⁅FreeGroup.of ((q.1.1, q.1.2.1, some q.1.2.2.2) : Gen X d),
      FreeGroup.of ((q.1.2.1, q.1.2.2.1, none) : Gen X d)⁆ *
    (FreeGroup.of ((q.1.1, q.1.2.2.1, some q.1.2.2.2) : Gen X d))⁻¹

/-- The relator set. -/
def rels : Set (FreeGroup (Gen X d)) :=
  Set.range (r0 X d) ∪ Set.range (r1 X d) ∪ Set.range (r2 X d) ∪ Set.range (r3 X d)

instance rels_finite [Finite X] : Finite ↥(rels X d) :=
  ((((Set.finite_range (r0 X d)).union (Set.finite_range (r1 X d))).union
    (Set.finite_range (r2 X d))).union (Set.finite_range (r3 X d))).to_subtype

/-- The presented group. -/
abbrev KMGroup := PresentedGroup (rels X d)

/-- For finite `X`, the presented group is finitely presented. -/
theorem kmGroup_isFinitelyPresented [Finite X] : Group.IsFinitelyPresented (KMGroup X d) :=
  inferInstance

/-- The generator `g(i, j, s)`. -/
def gen (i j : Fin (d + 5)) (s : Option X) : KMGroup X d :=
  PresentedGroup.of ((i, j, s) : Gen X d)

/-! ## The relations in `KMGroup X d` -/

theorem gen_diag (i : Fin (d + 5)) (s : Option X) : gen X d i i s = 1 := by
  have h : FreeGroup.of ((i, i, s) : Gen X d) ∈ rels X d :=
    Set.mem_union_left _ (Set.mem_union_left _ (Set.mem_union_left _
      (Set.mem_range_self (f := r0 X d) (i, s))))
  exact PresentedGroup.one_of_mem h

theorem gen_commute (i j k l : Fin (d + 5)) (s t : Option X) (hij : i ≠ j) (hkl : k ≠ l)
    (hjk : j ≠ k) (hil : i ≠ l) : Commute (gen X d i j s) (gen X d k l t) := by
  have h : ⁅FreeGroup.of ((i, j, s) : Gen X d), FreeGroup.of ((k, l, t) : Gen X d)⁆ ∈
      rels X d :=
    Set.mem_union_left _ (Set.mem_union_left _ (Set.mem_union_right _
      (Set.mem_range_self (f := r1 X d)
        (⟨((i, j, s), (k, l, t)), hij, hkl, hjk, hil⟩ : R1Dom X d))))
  have h1 := PresentedGroup.one_of_mem h
  rw [map_commutatorElement] at h1
  exact commutatorElement_eq_one_iff_mul_comm.mp h1

theorem gen_adj_none (i j k : Fin (d + 5)) (t : Option X) (hij : i ≠ j) (hjk : j ≠ k)
    (hik : i ≠ k) : ⁅gen X d i j none, gen X d j k t⁆ = gen X d i k t := by
  have h : ⁅FreeGroup.of ((i, j, none) : Gen X d), FreeGroup.of ((j, k, t) : Gen X d)⁆ *
      (FreeGroup.of ((i, k, t) : Gen X d))⁻¹ ∈ rels X d :=
    Set.mem_union_left _ (Set.mem_union_right _
      (Set.mem_range_self (f := r2 X d) (⟨(i, j, k, t), hij, hjk, hik⟩ : R2Dom X d)))
  have h1 := PresentedGroup.one_of_mem h
  rw [map_mul, map_inv, map_commutatorElement] at h1
  exact mul_inv_eq_one.mp h1

theorem gen_adj_some (i j k : Fin (d + 5)) (a : X) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    ⁅gen X d i j (some a), gen X d j k none⁆ = gen X d i k (some a) := by
  have h : ⁅FreeGroup.of ((i, j, some a) : Gen X d), FreeGroup.of ((j, k, none) : Gen X d)⁆ *
      (FreeGroup.of ((i, k, some a) : Gen X d))⁻¹ ∈ rels X d :=
    Set.mem_union_right _
      (Set.mem_range_self (f := r3 X d) (⟨(i, j, k, a), hij, hjk, hik⟩ : R3Dom X d))
  have h1 := PresentedGroup.one_of_mem h
  rw [map_mul, map_inv, map_commutatorElement] at h1
  exact mul_inv_eq_one.mp h1

/-! ## Spare indices and iterated commutator words -/

variable {d} in
/-- An index different from `i` and `j`. -/
def spare (i j : Fin (d + 5)) : Fin (d + 5) :=
  Classical.choose (KervaireSteinberg.fin_exists_spare_index (Nat.le_add_left 5 d) i j i j)

variable {d} in
theorem spare_ne_left (i j : Fin (d + 5)) : spare i j ≠ i :=
  (Classical.choose_spec
    (KervaireSteinberg.fin_exists_spare_index (Nat.le_add_left 5 d) i j i j)).1

variable {d} in
theorem spare_ne_right (i j : Fin (d + 5)) : spare i j ≠ j :=
  (Classical.choose_spec
    (KervaireSteinberg.fin_exists_spare_index (Nat.le_add_left 5 d) i j i j)).2.1

/-- The word representing `x_{ij}(a₁ ⋯ aₙ)`: `x_{ij}(1)` for the empty word, and
`⁅x_{ip}(a₁), x_{pj}(a₂ ⋯ aₙ)⁆` with `p = spare i j` otherwise. -/
def word : List X → Fin (d + 5) → Fin (d + 5) → KMGroup X d
  | [], i, j => gen X d i j none
  | a :: u, i, j => ⁅gen X d i (spare i j) (some a), word u (spare i j) j⁆

theorem word_nil (i j : Fin (d + 5)) : word X d [] i j = gen X d i j none := rfl

theorem word_cons (a : X) (u : List X) (i j : Fin (d + 5)) :
    word X d (a :: u) i j = ⁅gen X d i (spare i j) (some a), word X d u (spare i j) j⁆ := rfl

end

end BorsukMutualDomination.FreeSteinberg

end

section

namespace BorsukMutualDomination.FreeSteinberg

open scoped commutatorElement
open BorsukMutualDomination.Commutators
  (comm_assoc commute_commutatorElement_right commute_commutatorElement_left)

noncomputable section

variable (X : Type*) (d : ℕ)

/-- Generators commute with words at non-addable index pairs. -/
def Cgw (v : List X) : Prop :=
  ∀ (i j k l : Fin (d + 5)) (s : Option X), i ≠ j → k ≠ l → j ≠ k → i ≠ l →
    Commute (gen X d i j s) (word X d v k l)

/-- Words commute with words at non-addable index pairs. -/
def Cww (u v : List X) : Prop :=
  ∀ i j k l : Fin (d + 5), i ≠ j → k ≠ l → j ≠ k → i ≠ l →
    Commute (word X d u i j) (word X d v k l)

/-- The adjacent relation with unit left entry, for a word. -/
def A0 (v : List X) : Prop :=
  ∀ i j k : Fin (d + 5), i ≠ j → j ≠ k → i ≠ k →
    ⁅gen X d i j none, word X d v j k⁆ = word X d v i k

/-- Independence of the intermediate index for a word with a first letter. -/
def Ins (w : List X) : Prop :=
  ∀ (a : X) (i j m : Fin (d + 5)), i ≠ j → m ≠ i → m ≠ j →
    word X d (a :: w) i j = ⁅gen X d i m (some a), word X d w m j⁆

theorem ins_of (w : List X) (hC : Cgw X d w) (hA : A0 X d w) (hW : Cww X d w w) :
    Ins X d w := by
  have claim : ∀ (a : X) (i j m l : Fin (d + 5)), i ≠ j → m ≠ i → m ≠ j → l ≠ i → l ≠ j →
      m ≠ l →
      ⁅gen X d i m (some a), word X d w m j⁆ = ⁅gen X d i l (some a), word X d w l j⁆ := by
    intro a i j m l hij hmi hmj hli hlj hml
    have e : word X d w m j = ⁅gen X d m l none, word X d w l j⁆ :=
      (hA m l j hml hlj hmj).symm
    have hr : ⁅gen X d i m (some a), gen X d m l none⁆ = gen X d i l (some a) :=
      gen_adj_some X d i m l a (Ne.symm hmi) hml (Ne.symm hli)
    have hxc : Commute (gen X d i m (some a)) (word X d w l j) :=
      hC i m l j (some a) (Ne.symm hmi) hlj hml hij
    have hde : Commute (gen X d i l (some a)) (word X d w m j) :=
      hC i l m j (some a) (Ne.symm hli) hmj (Ne.symm hml) hij
    have heh : Commute (word X d w m j) ⁅gen X d i l (some a), word X d w l j⁆ :=
      commute_commutatorElement_right hde.symm (hW m j l j hmj hlj (Ne.symm hlj) hmj)
    rw [e, comm_assoc (gen X d i m (some a)) (gen X d m l none) (word X d w l j) hxc
      (by rw [hr, ← e]; exact hde) (by rw [hr, ← e]; exact heh), hr]
  intro a i j m hij hmi hmj
  rw [word_cons]
  by_cases hm : m = spare i j
  · subst hm
    rfl
  · exact (claim a i j m (spare i j) hij hmi hmj (spare_ne_left i j) (spare_ne_right i j)
      hm).symm

theorem cgw_cons (b : X) (v : List X) (hC : Cgw X d v) (hI : Ins X d v) :
    Cgw X d (b :: v) := by
  intro i j k l s hij hkl hjk hil
  obtain ⟨p, hpi, hpj, hpk, hpl⟩ :=
    KervaireSteinberg.fin_exists_spare_index (n := d + 5) (Nat.le_add_left 5 d) i j k l
  rw [hI b k l p hkl hpk hpl]
  exact commute_commutatorElement_right
    (gen_commute X d i j k p s (some b) hij (Ne.symm hpk) hjk (Ne.symm hpi))
    (hC i j p l s hij hpl (Ne.symm hpj) hil)

theorem cww_cons (a : X) (u v : List X) (hI : Ins X d u) (hW : Cww X d u v)
    (hv : Cgw X d v) : Cww X d (a :: u) v := by
  intro i j k l hij hkl hjk hil
  obtain ⟨p, hpi, hpj, hpk, hpl⟩ :=
    KervaireSteinberg.fin_exists_spare_index (n := d + 5) (Nat.le_add_left 5 d) i j k l
  rw [hI a i j p hij hpi hpj]
  exact commute_commutatorElement_left (hv i p k l (some a) (Ne.symm hpi) hkl hpk hil)
    (hW p j k l hpj hkl hjk hpl)

theorem a0_cons (b : X) (w : List X) (hC : Cgw X d w) (hI : Ins X d w)
    (hC' : Cgw X d (b :: w)) (hW' : Cww X d (b :: w) (b :: w)) : A0 X d (b :: w) := by
  intro i j k hij hjk hik
  obtain ⟨l, hli, hlj, hlk, -⟩ :=
    KervaireSteinberg.fin_exists_spare_index (n := d + 5) (Nat.le_add_left 5 d) i j k k
  have e1 : word X d (b :: w) j k = ⁅gen X d j l (some b), word X d w l k⁆ :=
    hI b j k l hjk hlj hlk
  have e2 : word X d (b :: w) i k = ⁅gen X d i l (some b), word X d w l k⁆ :=
    hI b i k l hik hli hlk
  have hr : ⁅gen X d i j none, gen X d j l (some b)⁆ = gen X d i l (some b) :=
    gen_adj_none X d i j l (some b) hij (Ne.symm hlj) (Ne.symm hli)
  have hxc : Commute (gen X d i j none) (word X d w l k) :=
    hC i j l k none hij hlk (Ne.symm hlj) hik
  have hde : Commute (gen X d i l (some b)) (word X d (b :: w) j k) :=
    hC' i l j k (some b) (Ne.symm hli) hjk hlj hik
  have heh : Commute (word X d (b :: w) j k) (word X d (b :: w) i k) :=
    hW' j k i k hjk hik (Ne.symm hik) hjk
  rw [e1, e2, comm_assoc (gen X d i j none) (gen X d j l (some b)) (word X d w l k) hxc
    (by rw [hr, ← e1]; exact hde) (by rw [hr, ← e1, ← e2]; exact heh), hr]

end

end BorsukMutualDomination.FreeSteinberg

end

section

namespace BorsukMutualDomination.FreeSteinberg

open scoped commutatorElement
open BorsukMutualDomination.Commutators
  (comm_assoc commute_commutatorElement_right)

noncomputable section

variable (X : Type*) (d : ℕ)

/-- The four word statements, by induction on the word. -/
theorem word_package (u : List X) :
    Cgw X d u ∧ (∀ v, Cgw X d v → Cww X d u v) ∧ A0 X d u ∧ Ins X d u := by
  induction u with
  | nil =>
      have hC : Cgw X d [] := by
        intro i j k l s hij hkl hjk hil
        rw [word_nil]
        exact gen_commute X d i j k l s none hij hkl hjk hil
      have hW : ∀ v, Cgw X d v → Cww X d [] v := by
        intro v hv i j k l hij hkl hjk hil
        rw [word_nil]
        exact hv i j k l none hij hkl hjk hil
      have hA : A0 X d [] := by
        intro i j k hij hjk hik
        rw [word_nil, word_nil]
        exact gen_adj_none X d i j k none hij hjk hik
      exact ⟨hC, hW, hA, ins_of X d [] hC hA (hW [] hC)⟩
  | cons b w ih =>
      obtain ⟨hC, hW, -, hI⟩ := ih
      have hC' : Cgw X d (b :: w) := cgw_cons X d b w hC hI
      have hW' : ∀ v, Cgw X d v → Cww X d (b :: w) v := fun v hv =>
        cww_cons X d b w v hI (hW v hv) hv
      have hA' : A0 X d (b :: w) := a0_cons X d b w hC hI hC' (hW' (b :: w) hC')
      exact ⟨hC', hW', hA', ins_of X d (b :: w) hC' hA' (hW' (b :: w) hC')⟩

theorem word_commute_gen (v : List X) (i j k l : Fin (d + 5)) (s : Option X) (hij : i ≠ j)
    (hkl : k ≠ l) (hjk : j ≠ k) (hil : i ≠ l) : Commute (gen X d i j s) (word X d v k l) :=
  (word_package X d v).1 i j k l s hij hkl hjk hil

theorem word_commute_word (u v : List X) (i j k l : Fin (d + 5)) (hij : i ≠ j) (hkl : k ≠ l)
    (hjk : j ≠ k) (hil : i ≠ l) : Commute (word X d u i j) (word X d v k l) :=
  (word_package X d u).2.1 v (word_package X d v).1 i j k l hij hkl hjk hil

theorem gen_none_word (v : List X) (i j k : Fin (d + 5)) (hij : i ≠ j) (hjk : j ≠ k)
    (hik : i ≠ k) : ⁅gen X d i j none, word X d v j k⁆ = word X d v i k :=
  (word_package X d v).2.2.1 i j k hij hjk hik

theorem word_cons_eq (a : X) (w : List X) (i j m : Fin (d + 5)) (hij : i ≠ j) (hmi : m ≠ i)
    (hmj : m ≠ j) : word X d (a :: w) i j = ⁅gen X d i m (some a), word X d w m j⁆ :=
  (word_package X d w).2.2.2 a i j m hij hmi hmj

/-- `⁅x_{ij}(u), x_{jk}(v)⁆ = x_{ik}(u v)` for words. -/
theorem word_append (u v : List X) (i j k : Fin (d + 5)) (hij : i ≠ j) (hjk : j ≠ k)
    (hik : i ≠ k) : ⁅word X d u i j, word X d v j k⁆ = word X d (u ++ v) i k := by
  induction u generalizing i j k with
  | nil =>
      rw [word_nil, List.nil_append]
      exact gen_none_word X d v i j k hij hjk hik
  | cons a u ih =>
      rw [List.cons_append]
      obtain ⟨l, hli, hlj, hlk, -⟩ :=
        KervaireSteinberg.fin_exists_spare_index (n := d + 5) (Nat.le_add_left 5 d) i j k k
      have e1 : word X d (a :: u) i j = ⁅gen X d i l (some a), word X d u l j⁆ :=
        word_cons_eq X d a u i j l hij hli hlj
      have e2 : word X d (a :: (u ++ v)) i k =
          ⁅gen X d i l (some a), word X d (u ++ v) l k⁆ :=
        word_cons_eq X d a (u ++ v) i k l hik hli hlk
      have hbc : ⁅word X d u l j, word X d v j k⁆ = word X d (u ++ v) l k :=
        ih l j k hlj hjk hlk
      have hxc : Commute (gen X d i l (some a)) (word X d v j k) :=
        word_commute_gen X d v i l j k (some a) (Ne.symm hli) hjk hlj hik
      have hde : Commute (word X d (a :: u) i j) (word X d (u ++ v) l k) :=
        word_commute_word X d (a :: u) (u ++ v) i j l k hij hlk (Ne.symm hlj) hik
      have heh : Commute (word X d (u ++ v) l k) ⁅word X d (a :: u) i j, word X d v j k⁆ :=
        commute_commutatorElement_right
          (word_commute_word X d (u ++ v) (a :: u) l k i j hlk hij (Ne.symm hik) hlj)
          (word_commute_word X d (u ++ v) v l k j k hlk hjk (Ne.symm hjk) hlk)
      have key : ⁅gen X d i l (some a), ⁅word X d u l j, word X d v j k⁆⁆ =
          ⁅⁅gen X d i l (some a), word X d u l j⁆, word X d v j k⁆ :=
        comm_assoc (gen X d i l (some a)) (word X d u l j) (word X d v j k) hxc
          (by rw [← e1, hbc]; exact hde) (by rw [← e1, hbc]; exact heh)
      rw [hbc, ← e2, ← e1] at key
      exact key.symm

end

end BorsukMutualDomination.FreeSteinberg

end

section

namespace BorsukMutualDomination.FreeSteinberg

open scoped commutatorElement
open FreeAlgebraDegree

noncomputable section

variable (X : Type*) (d : ℕ)

/-! ## The homomorphism to `St_{d+5}(ℤ⟨X⟩)` -/

/-- The coefficient of a generator. -/
def coef : Option X → FreeAlgebra ℤ X
  | none => 1
  | some a => FreeAlgebra.ι ℤ a

theorem coef_none : coef X none = 1 := rfl

theorem coef_some (a : X) : coef X (some a) = FreeAlgebra.ι ℤ a := rfl

/-- Images of the generators. -/
def phiGen (g : Gen X d) : SteinbergGroup (Fin (d + 5)) (FreeAlgebra ℤ X) :=
  if h : g.1 = g.2.1 then 1 else SteinbergGroup.x g.1 g.2.1 h (coef X g.2.2)

theorem phiGen_diag (i : Fin (d + 5)) (s : Option X) : phiGen X d (i, i, s) = 1 := by
  unfold phiGen
  exact dite_eq_left rfl

theorem phiGen_of_ne (i j : Fin (d + 5)) (s : Option X) (h : i ≠ j) :
    phiGen X d (i, j, s) = SteinbergGroup.x i j h (coef X s) := by
  unfold phiGen
  exact dite_eq_right h

theorem phi_rels : ∀ r ∈ rels X d, FreeGroup.lift (phiGen X d) r = 1 := by
  intro r hr
  rcases hr with ((⟨⟨i, s⟩, rfl⟩ | ⟨⟨⟨⟨i, j, s⟩, ⟨k, l, t⟩⟩, hij, hkl, hjk, hil⟩, rfl⟩) |
      ⟨⟨⟨i, j, k, t⟩, hij, hjk, hik⟩, rfl⟩) | ⟨⟨⟨i, j, k, a⟩, hij, hjk, hik⟩, rfl⟩
  · change FreeGroup.lift (phiGen X d) (FreeGroup.of ((i, i, s) : Gen X d)) = 1
    rw [FreeGroup.lift_apply_of]
    exact phiGen_diag X d i s
  · change FreeGroup.lift (phiGen X d)
      ⁅FreeGroup.of ((i, j, s) : Gen X d), FreeGroup.of ((k, l, t) : Gen X d)⁆ = 1
    simp only [map_commutatorElement, FreeGroup.lift_apply_of]
    rw [phiGen_of_ne X d i j s hij, phiGen_of_ne X d k l t hkl]
    exact (SteinbergGroup.x_commute_of_ne i j k l hij hkl hjk (Ne.symm hil) _ _).commutator_eq
  · change FreeGroup.lift (phiGen X d)
      (⁅FreeGroup.of ((i, j, none) : Gen X d), FreeGroup.of ((j, k, t) : Gen X d)⁆ *
        (FreeGroup.of ((i, k, t) : Gen X d))⁻¹) = 1
    simp only [map_mul, map_inv, map_commutatorElement, FreeGroup.lift_apply_of]
    rw [phiGen_of_ne X d i j none hij, phiGen_of_ne X d j k t hjk, phiGen_of_ne X d i k t hik,
      SteinbergGroup.x_commutator i j k hij hjk hik, coef_none, one_mul (coef X t),
      mul_inv_cancel]
  · change FreeGroup.lift (phiGen X d)
      (⁅FreeGroup.of ((i, j, some a) : Gen X d), FreeGroup.of ((j, k, none) : Gen X d)⁆ *
        (FreeGroup.of ((i, k, some a) : Gen X d))⁻¹) = 1
    simp only [map_mul, map_inv, map_commutatorElement, FreeGroup.lift_apply_of]
    rw [phiGen_of_ne X d i j (some a) hij, phiGen_of_ne X d j k none hjk,
      phiGen_of_ne X d i k (some a) hik, SteinbergGroup.x_commutator i j k hij hjk hik,
      coef_none, mul_one (coef X (some a)), mul_inv_cancel]

/-- The homomorphism `φ : KMGroup X d → St_{d+5}(ℤ⟨X⟩)`. -/
def phi : KMGroup X d →* SteinbergGroup (Fin (d + 5)) (FreeAlgebra ℤ X) :=
  PresentedGroup.toGroup (phi_rels X d)

theorem phi_gen (i j : Fin (d + 5)) (s : Option X) (h : i ≠ j) :
    phi X d (gen X d i j s) = SteinbergGroup.x i j h (coef X s) := by
  change PresentedGroup.toGroup (phi_rels X d) (PresentedGroup.of ((i, j, s) : Gen X d)) = _
  rw [PresentedGroup.toGroup.of]
  exact phiGen_of_ne X d i j s h

/-- `φ` sends the word of `u` to the Steinberg generator of the monomial `u`. -/
theorem phi_word (u : List X) (i j : Fin (d + 5)) (h : i ≠ j) :
    phi X d (word X d u i j) =
      SteinbergGroup.x i j h (wordMonomial X ℤ (FreeMonoid.ofList u)) := by
  induction u generalizing i j with
  | nil =>
      rw [word_nil, phi_gen X d i j none h, coef_none, FreeMonoid.ofList_nil, wordMonomial_one]
  | cons a u ih =>
      have hip : i ≠ spare i j := (spare_ne_left i j).symm
      have hpj : spare i j ≠ j := spare_ne_right i j
      rw [word_cons, map_commutatorElement, phi_gen X d i (spare i j) (some a) hip,
        ih (spare i j) j hpj, SteinbergGroup.x_commutator i (spare i j) j hip hpj h, coef_some,
        FreeMonoid.ofList_cons, ← wordMonomial_mul, wordMonomial_of]

end

end BorsukMutualDomination.FreeSteinberg

end

section

namespace BorsukMutualDomination.FreeSteinberg

open scoped commutatorElement
open FreeAlgebraDegree
open BorsukMutualDomination.Commutators
  (comm_mul_left comm_mul_right commute_of_mem_closure)

noncomputable section

variable (X : Type*) (d : ℕ)

/-- The words at the index pair `(i, j)`. -/
def rootWords (i j : Fin (d + 5)) : Set (KMGroup X d) :=
  Set.range fun u : List X => word X d u i j

theorem closure_commute (i j k l : Fin (d + 5)) (hij : i ≠ j) (hkl : k ≠ l) (hjk : j ≠ k)
    (hil : i ≠ l) {g h : KMGroup X d} (hg : g ∈ Subgroup.closure (rootWords X d i j))
    (hh : h ∈ Subgroup.closure (rootWords X d k l)) : Commute g h := by
  refine commute_of_mem_closure ?_ hg hh
  rintro _ ⟨u, rfl⟩ _ ⟨v, rfl⟩
  exact word_commute_word X d u v i j k l hij hkl hjk hil

/-- The root subgroup generated by the words at `(i, j)`. -/
def RootGroup (i j : Fin (d + 5)) (_hij : i ≠ j) : Type _ :=
  ↥(Subgroup.closure (rootWords X d i j))

instance rootGroup_commGroup (i j : Fin (d + 5)) (hij : i ≠ j) :
    CommGroup (RootGroup X d i j hij) :=
  { (inferInstanceAs (Group ↥(Subgroup.closure (rootWords X d i j))) :
      Group ↥(Subgroup.closure (rootWords X d i j))) with
    mul_comm := fun a b => Subtype.ext
      (closure_commute X d i j i j hij hij (Ne.symm hij) hij (Subtype.property a)
        (Subtype.property b)).eq }

/-- The word of a monomial, as an element of the root subgroup. -/
def rootElem (i j : Fin (d + 5)) (hij : i ≠ j) (w : FreeMonoid X) : RootGroup X d i j hij :=
  Subtype.mk (word X d (FreeMonoid.toList w) i j)
    (Subgroup.subset_closure
      (Set.mem_range_self (f := fun u : List X => word X d u i j) (FreeMonoid.toList w)))

/-- The additive extension of `rootElem` to `ℤ⟨X⟩`. -/
def rootSum (i j : Fin (d + 5)) (hij : i ≠ j) (p : FreeAlgebra ℤ X) :
    Additive (RootGroup X d i j hij) :=
  Finsupp.liftAddHom (α := FreeMonoid X) (M := ℤ) (N := Additive (RootGroup X d i j hij))
    (fun w => zmultiplesHom (Additive (RootGroup X d i j hij))
      (Additive.ofMul (rootElem X d i j hij w)))
    (FreeAlgebra.equivMonoidAlgebraFreeMonoid (R := ℤ) (X := X) p).coeff

theorem rootSum_add (i j : Fin (d + 5)) (hij : i ≠ j) (p q : FreeAlgebra ℤ X) :
    rootSum X d i j hij (p + q) = rootSum X d i j hij p + rootSum X d i j hij q := by
  unfold rootSum
  simp only [map_add, MonoidAlgebra.coeff_add]

theorem rootSum_monomial (i j : Fin (d + 5)) (hij : i ≠ j) (w : FreeMonoid X) :
    rootSum X d i j hij (wordMonomial X ℤ w) = Additive.ofMul (rootElem X d i j hij w) := by
  unfold rootSum wordMonomial
  rw [AlgEquiv.apply_symm_apply, MonoidAlgebra.coeff_single, Finsupp.liftAddHom_apply_single,
    zmultiplesHom_apply]
  exact one_zsmul (Additive.ofMul (rootElem X d i j hij w))

/-- The root map `ψ_{ij} : ℤ⟨X⟩ → KMGroup X d`. -/
def psiRoot (i j : Fin (d + 5)) (hij : i ≠ j) (p : FreeAlgebra ℤ X) : KMGroup X d :=
  Subtype.val (Additive.toMul (rootSum X d i j hij p))

theorem psiRoot_add (i j : Fin (d + 5)) (hij : i ≠ j) (p q : FreeAlgebra ℤ X) :
    psiRoot X d i j hij (p + q) = psiRoot X d i j hij p * psiRoot X d i j hij q := by
  exact congrArg (fun z : Additive (RootGroup X d i j hij) => Subtype.val (Additive.toMul z))
    (rootSum_add X d i j hij p q)

theorem psiRoot_monomial (i j : Fin (d + 5)) (hij : i ≠ j) (w : FreeMonoid X) :
    psiRoot X d i j hij (wordMonomial X ℤ w) = word X d (FreeMonoid.toList w) i j := by
  exact congrArg (fun z : Additive (RootGroup X d i j hij) => Subtype.val (Additive.toMul z))
    (rootSum_monomial X d i j hij w)

theorem psiRoot_mem (i j : Fin (d + 5)) (hij : i ≠ j) (p : FreeAlgebra ℤ X) :
    psiRoot X d i j hij p ∈ Subgroup.closure (rootWords X d i j) :=
  Subtype.property (Additive.toMul (rootSum X d i j hij p))

theorem psiRoot_commute (i j k l : Fin (d + 5)) (hij : i ≠ j) (hkl : k ≠ l) (hjk : j ≠ k)
    (hil : i ≠ l) (p q : FreeAlgebra ℤ X) :
    Commute (psiRoot X d i j hij p) (psiRoot X d k l hkl q) :=
  closure_commute X d i j k l hij hkl hjk hil (psiRoot_mem X d i j hij p)
    (psiRoot_mem X d k l hkl q)

theorem psiRoot_zero (i j : Fin (d + 5)) (hij : i ≠ j) : psiRoot X d i j hij 0 = 1 := by
  have h : psiRoot X d i j hij 0 * psiRoot X d i j hij 0 = psiRoot X d i j hij 0 * 1 := by
    rw [← psiRoot_add, add_zero, mul_one]
  exact mul_left_cancel h

theorem psiRoot_neg (i j : Fin (d + 5)) (hij : i ≠ j) (p : FreeAlgebra ℤ X) :
    psiRoot X d i j hij (-p) = (psiRoot X d i j hij p)⁻¹ := by
  have h : psiRoot X d i j hij p * psiRoot X d i j hij (-p) = 1 := by
    rw [← psiRoot_add, add_neg_cancel, psiRoot_zero]
  exact eq_inv_of_mul_eq_one_right h

/-- Induction over `ℤ⟨X⟩`: sums, negatives and monomials. -/
@[elab_as_elim]
theorem freeAlgebra_induction {P : FreeAlgebra ℤ X → Prop}
    (hadd : ∀ p q, P p → P q → P (p + q)) (hneg : ∀ p, P p → P (-p))
    (hw : ∀ w, P (wordMonomial X ℤ w)) (p : FreeAlgebra ℤ X) : P p := by
  have h0 : P 0 := by
    have h := hadd _ _ (hw 1) (hneg _ (hw 1))
    rwa [add_neg_cancel] at h
  have key : ∀ q : MonoidAlgebra ℤ (FreeMonoid X),
      P ((FreeAlgebra.equivMonoidAlgebraFreeMonoid (R := ℤ) (X := X)).symm q) := by
    intro q
    induction q using MonoidAlgebra.induction_linear with
    | zero => rwa [map_zero]
    | add x y hx hy =>
        rw [map_add]
        exact hadd _ _ hx hy
    | single m r =>
        induction r using Int.induction_on with
        | zero => rwa [MonoidAlgebra.single_zero, map_zero]
        | succ i ih =>
            rw [MonoidAlgebra.single_add, map_add]
            exact hadd _ _ ih (hw m)
        | pred i ih =>
            rw [sub_eq_add_neg, MonoidAlgebra.single_add, map_add,
              MonoidAlgebra.single_neg m (1 : ℤ), map_neg]
            exact hadd _ _ ih (hneg _ (hw m))
  have h := key (FreeAlgebra.equivMonoidAlgebraFreeMonoid (R := ℤ) (X := X) p)
  rwa [AlgEquiv.symm_apply_apply] at h

/-- The adjacent relation with a word as right entry. -/
theorem adj_word (i j k : Fin (d + 5)) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (v : List X)
    (a : FreeAlgebra ℤ X) :
    ⁅psiRoot X d i j hij a, word X d v j k⁆ =
      psiRoot X d i k hik (a * wordMonomial X ℤ (FreeMonoid.ofList v)) := by
  refine freeAlgebra_induction X ?_ ?_ ?_ a
  · intro p q hp hq
    rw [psiRoot_add X d i j hij p q, comm_mul_left, hp, hq,
      (psiRoot_commute X d i j i k hij hik (Ne.symm hij) hik p
        (q * wordMonomial X ℤ (FreeMonoid.ofList v))).eq,
      mul_inv_cancel_right, add_mul,
      psiRoot_add X d i k hik (p * wordMonomial X ℤ (FreeMonoid.ofList v))
        (q * wordMonomial X ℤ (FreeMonoid.ofList v))]
    exact (psiRoot_commute X d i k i k hik hik (Ne.symm hik) hik _ _).eq
  · intro p hp
    rw [psiRoot_neg X d i j hij p, commutatorElement_inv_left, ← commutatorElement_inv, hp,
      (psiRoot_commute X d i j i k hij hik (Ne.symm hij) hik p
        (p * wordMonomial X ℤ (FreeMonoid.ofList v))).inv_right.inv_left.eq,
      inv_mul_cancel_right, neg_mul,
      psiRoot_neg X d i k hik (p * wordMonomial X ℤ (FreeMonoid.ofList v))]
  · intro w
    rw [psiRoot_monomial X d i j hij w,
      word_append X d (FreeMonoid.toList w) v i j k hij hjk hik,
      wordMonomial_mul, psiRoot_monomial X d i k hik, FreeMonoid.toList_mul,
      FreeMonoid.toList_ofList]

end

end BorsukMutualDomination.FreeSteinberg

end

section

namespace BorsukMutualDomination.FreeSteinberg

open scoped commutatorElement
open FreeAlgebraDegree
open BorsukMutualDomination.Commutators (comm_mul_right)

noncomputable section

variable (X : Type*) (d : ℕ)

/-- The adjacent Steinberg relation for the root maps. -/
theorem psiRoot_adjacent (i j k : Fin (d + 5)) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (a b : FreeAlgebra ℤ X) :
    ⁅psiRoot X d i j hij a, psiRoot X d j k hjk b⁆ = psiRoot X d i k hik (a * b) := by
  refine freeAlgebra_induction X ?_ ?_ ?_ b
  · intro q r hq hr
    rw [psiRoot_add X d j k hjk q r, comm_mul_right, hq, hr,
      mul_assoc (psiRoot X d i k hik (a * q)) (psiRoot X d j k hjk q)
        (psiRoot X d i k hik (a * r)),
      (psiRoot_commute X d j k i k hjk hik (Ne.symm hik) hjk q (a * r)).eq, ← mul_assoc,
      mul_inv_cancel_right, mul_add, psiRoot_add X d i k hik (a * q) (a * r)]
  · intro q hq
    rw [psiRoot_neg X d j k hjk q, commutatorElement_inv_right, ← commutatorElement_inv, hq,
      (psiRoot_commute X d j k i k hjk hik (Ne.symm hik) hjk q (a * q)).inv_right.inv_left.eq,
      inv_mul_cancel_right, mul_neg, psiRoot_neg X d i k hik (a * q)]
  · intro w
    rw [psiRoot_monomial X d j k hjk w]
    have h := adj_word X d i j k hij hjk hik (FreeMonoid.toList w) a
    rwa [FreeMonoid.ofList_toList] at h

/-- Images of the Steinberg generators. -/
def psiGen (g : SteinbergGenerator (Fin (d + 5)) (FreeAlgebra ℤ X)) : KMGroup X d :=
  psiRoot X d g.row g.column g.row_ne_column g.coefficient

theorem psi_rels : ∀ r ∈ SteinbergGroup.relations (I := Fin (d + 5)) (R := FreeAlgebra ℤ X),
    FreeGroup.lift (psiGen X d) r = 1 := by
  intro r hr
  change SteinbergGroup.IsRelation r at hr
  cases hr with
  | add i j hij a b =>
      simp only [map_mul, map_inv, FreeGroup.lift_apply_of]
      exact mul_inv_eq_one.mpr (psiRoot_add X d i j hij a b).symm
  | commute i j k l hij hkl hjk hli a b =>
      simp only [map_commutatorElement, FreeGroup.lift_apply_of]
      exact (psiRoot_commute X d i j k l hij hkl hjk (Ne.symm hli) a b).commutator_eq
  | adjacent i j k hij hjk hik a b =>
      simp only [map_mul, map_inv, map_commutatorElement, FreeGroup.lift_apply_of]
      exact mul_inv_eq_one.mpr (psiRoot_adjacent X d i j k hij hjk hik a b)

/-- The homomorphism `ψ : St_{d+5}(ℤ⟨X⟩) → KMGroup X d`. -/
def psi : SteinbergGroup (Fin (d + 5)) (FreeAlgebra ℤ X) →* KMGroup X d :=
  PresentedGroup.toGroup (psi_rels X d)

theorem psi_x (i j : Fin (d + 5)) (h : i ≠ j) (a : FreeAlgebra ℤ X) :
    psi X d (SteinbergGroup.x i j h a) = psiRoot X d i j h a := by
  exact PresentedGroup.toGroup.of (psi_rels X d)

theorem psi_comp_phi : (psi X d).comp (phi X d) = MonoidHom.id (KMGroup X d) := by
  apply PresentedGroup.ext
  rintro ⟨i, j, s⟩
  change psi X d (phi X d (gen X d i j s)) = gen X d i j s
  by_cases h : i = j
  · subst h
    rw [gen_diag, map_one, map_one]
  · rw [phi_gen X d i j s h, psi_x]
    cases s with
    | none =>
        have h1 := psiRoot_monomial X d i j h 1
        rw [wordMonomial_one, FreeMonoid.toList_one, word_nil] at h1
        exact h1
    | some a =>
        have h1 := psiRoot_monomial X d i j h (FreeMonoid.of a)
        rw [wordMonomial_of, FreeMonoid.toList_of, word_cons, word_nil,
          gen_adj_some X d i (spare i j) j a (spare_ne_left i j).symm (spare_ne_right i j) h]
          at h1
        exact h1

theorem phi_psiRoot (i j : Fin (d + 5)) (h : i ≠ j) (p : FreeAlgebra ℤ X) :
    phi X d (psiRoot X d i j h p) = SteinbergGroup.x i j h p := by
  refine freeAlgebra_induction X ?_ ?_ ?_ p
  · intro q r hq hr
    rw [psiRoot_add, map_mul, hq, hr, SteinbergGroup.x_mul]
  · intro q hq
    rw [psiRoot_neg, map_inv, hq, SteinbergGroup.x_neg]
  · intro w
    rw [psiRoot_monomial, phi_word X d (FreeMonoid.toList w) i j h, FreeMonoid.ofList_toList]

theorem phi_comp_psi :
    (phi X d).comp (psi X d) =
      MonoidHom.id (SteinbergGroup (Fin (d + 5)) (FreeAlgebra ℤ X)) := by
  apply PresentedGroup.ext
  rintro ⟨i, j, h, a⟩
  change phi X d (psi X d (SteinbergGroup.x i j h a)) = SteinbergGroup.x i j h a
  rw [psi_x]
  exact phi_psiRoot X d i j h a

/-- `KMGroup X d ≅ St_{d+5}(ℤ⟨X⟩)`. -/
def kmEquiv : KMGroup X d ≃* SteinbergGroup (Fin (d + 5)) (FreeAlgebra ℤ X) :=
  MonoidHom.toMulEquiv (phi X d) (psi X d) (psi_comp_phi X d) (phi_comp_psi X d)

/-- For a finite alphabet `X`, the Steinberg group `St_{d+5}(ℤ⟨X⟩)` is finitely presented. -/
theorem steinbergFreeAlgebra_isFinitelyPresented [Finite X] :
    Group.IsFinitelyPresented (SteinbergGroup (Fin (d + 5)) (FreeAlgebra ℤ X)) := by
  have := kmGroup_isFinitelyPresented X d
  exact Group.IsFinitelyPresented.equiv (kmEquiv X d)

end

end BorsukMutualDomination.FreeSteinberg

end
