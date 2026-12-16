import GroupApproximation.TwoTapes.Lamps.Signed
import Mathlib.Data.Nat.Pairing

/-!
# Copies of a program

`T` is a set with a bijection `cons : ℕ × T ≃ T`, "write the letter `i` in front of the word `t`".
So `T` consists of infinitely many copies of itself, and a program can be run on any set of copies.

* `fan f` runs `f i` on the copy number `i`, for all `i` at once;
* `part Q a` runs `a` on the copies in `Q`; the text writes `a_Q`;
* `letter π` permutes the first letters, and `letter_part` says how it moves the copies;
* `join` reads the first two letters as one, and `join_part` is formula (1) of the text:
  copies of copies are copies.
-/

set_option linter.unusedSectionVars false

namespace GroupApproximation.TwoTapes.Lamps

open Equiv SPerm

/-- Words with a first letter, and one word. -/
structure Letters (T : Type*) where
  /-- write a letter in front of a word -/
  cons : ℕ × T ≃ T
  /-- a word -/
  o : T

/-- The numbers themselves are such a set, by Cantor's pairing. -/
def Letters.nat : Letters ℕ := ⟨Nat.pairEquiv, 0⟩

namespace Letters

variable {T : Type*} (L : Letters T)

/-- Run `f i` on the copy number `i`, for all `i`. -/
def fan : (ℕ → SPerm T) →* SPerm T := (relabel L.cons).comp fibre

@[simp] theorem fan_perm (f : ℕ → SPerm T) (i : ℕ) (t : T) :
    (L.fan f).perm (L.cons (i, t)) = L.cons (i, (f i).perm t) := by
  show (relabel L.cons (fibre f)).perm (L.cons (i, t)) = _
  rw [relabel_perm, fibre_perm]

@[simp] theorem fan_sgn (f : ℕ → SPerm T) (i : ℕ) (t : T) :
    (L.fan f).sgn (L.cons (i, t)) = (f i).sgn t := by
  show (relabel L.cons (fibre f)).sgn (L.cons (i, t)) = _
  rw [relabel_sgn, fibre_sgn]

open Classical in
/-- The family that is `a` on `Q` and trivial elsewhere. -/
noncomputable def only (Q : Set ℕ) : SPerm T →* (ℕ → SPerm T) where
  toFun a i := if i ∈ Q then a else 1
  map_one' := funext fun i => by
    show (if i ∈ Q then (1 : SPerm T) else 1) = 1
    split_ifs <;> rfl
  map_mul' a b := funext fun i => by
    show (if i ∈ Q then a * b else 1) = (if i ∈ Q then a else 1) * (if i ∈ Q then b else 1)
    split_ifs
    · rfl
    · exact (mul_one 1).symm

theorem only_of_mem {Q : Set ℕ} {i : ℕ} (h : i ∈ Q) (a : SPerm T) : only Q a i = a := if_pos h
theorem only_of_notMem {Q : Set ℕ} {i : ℕ} (h : i ∉ Q) (a : SPerm T) : only Q a i = 1 := if_neg h

/-- Run `a` on the copies in `Q`. -/
noncomputable def part (Q : Set ℕ) : SPerm T →* SPerm T := L.fan.comp (only Q)

theorem part_apply (Q : Set ℕ) (a : SPerm T) : L.part Q a = L.fan (only Q a) := rfl

theorem part_perm_of_mem {Q : Set ℕ} {i : ℕ} (h : i ∈ Q) (a : SPerm T) (t : T) :
    (L.part Q a).perm (L.cons (i, t)) = L.cons (i, a.perm t) := by
  rw [part_apply, fan_perm, only_of_mem h]
theorem part_sgn_of_mem {Q : Set ℕ} {i : ℕ} (h : i ∈ Q) (a : SPerm T) (t : T) :
    (L.part Q a).sgn (L.cons (i, t)) = a.sgn t := by
  rw [part_apply, fan_sgn, only_of_mem h]
theorem part_perm_of_notMem {Q : Set ℕ} {i : ℕ} (h : i ∉ Q) (a : SPerm T) (t : T) :
    (L.part Q a).perm (L.cons (i, t)) = L.cons (i, t) := by
  rw [part_apply, fan_perm, only_of_notMem h, one_perm, Perm.one_apply]
theorem part_sgn_of_notMem {Q : Set ℕ} {i : ℕ} (h : i ∉ Q) (a : SPerm T) (t : T) :
    (L.part Q a).sgn (L.cons (i, t)) = 1 := by
  rw [part_apply, fan_sgn, only_of_notMem h, one_sgn]

/-! ## Permutations of the first letter -/

/-- Permute the first letters. -/
def letter (π : Perm ℕ) : Perm T := L.cons.permCongr (Equiv.prodCongr π (Equiv.refl T))

@[simp] theorem letter_cons (π : Perm ℕ) (i : ℕ) (t : T) :
    L.letter π (L.cons (i, t)) = L.cons (π i, t) := by
  show L.cons (Equiv.prodCongr π (Equiv.refl T) (L.cons.symm (L.cons (i, t)))) = _
  rw [symm_apply_apply]; rfl

theorem letter_fan (π : Perm ℕ) (f : ℕ → SPerm T) :
    ofPerm (L.letter π) * L.fan (fun i => f (π i)) = L.fan f * ofPerm (L.letter π) := by
  refine ext_of_equiv L.cons ?_ ?_
  · rintro ⟨i, t⟩
    simp only [mul_perm, Perm.mul_apply, ofPerm_perm, fan_perm, letter_cons]
  · rintro ⟨i, t⟩
    simp only [mul_sgn, ofPerm_perm, ofPerm_sgn, fan_sgn, letter_cons, mul_one, one_mul]

/-- A permutation of the first letters moves the copies. -/
theorem letter_part (π : Perm ℕ) (P : Set ℕ) (a : SPerm T) :
    ofPerm (L.letter π) * L.part P a = L.part (π '' P) a * ofPerm (L.letter π) := by
  have h : (fun i => only (π '' P) a (π i)) = only P a := by
    funext i
    by_cases hi : i ∈ P
    · rw [only_of_mem hi, only_of_mem (Set.mem_image_of_mem π hi)]
    · have hi' : π i ∉ π '' P := fun h => hi (π.injective.mem_set_image.1 h)
      rw [only_of_notMem hi, only_of_notMem hi']
  have h1 := L.letter_fan π (only (π '' P) a)
  rw [h] at h1
  exact h1

/-! ## Copies of copies -/

/-- The numbers of the pairs with the first letter in `P` and the second in `Q`. -/
def star (P Q : Set ℕ) : Set ℕ := {k | (Nat.unpair k).1 ∈ P ∧ (Nat.unpair k).2 ∈ Q}

theorem pair_mem_star {P Q : Set ℕ} {i j : ℕ} : Nat.pair i j ∈ star P Q ↔ i ∈ P ∧ j ∈ Q := by
  show (Nat.unpair (Nat.pair i j)).1 ∈ P ∧ (Nat.unpair (Nat.pair i j)).2 ∈ Q ↔ _
  rw [Nat.unpair_pair]

/-- The words by their first two letters. -/
def two : ℕ × (ℕ × T) ≃ T := (Equiv.prodCongr (Equiv.refl ℕ) L.cons).trans L.cons

theorem two_apply (i j : ℕ) (t : T) : L.two (i, (j, t)) = L.cons (i, L.cons (j, t)) := rfl

/-- Read the first two letters as one. -/
def join : Perm T := L.two.symm.trans
  ((Equiv.prodAssoc ℕ ℕ T).symm.trans ((Equiv.prodCongr Nat.pairEquiv (Equiv.refl T)).trans L.cons))

@[simp] theorem join_cons (i j : ℕ) (t : T) :
    L.join (L.cons (i, L.cons (j, t))) = L.cons (Nat.pair i j, t) := by
  rw [← two_apply]
  show L.cons (Equiv.prodCongr Nat.pairEquiv (Equiv.refl T)
    ((Equiv.prodAssoc ℕ ℕ T).symm (L.two.symm (L.two (i, (j, t)))))) = _
  rw [symm_apply_apply]; rfl

theorem join_fan (f : ℕ → SPerm T) :
    ofPerm L.join * L.fan (fun i => L.fan fun j => f (Nat.pair i j)) = L.fan f * ofPerm L.join := by
  refine ext_of_equiv L.two ?_ ?_
  · rintro ⟨i, j, t⟩
    simp only [two_apply, mul_perm, Perm.mul_apply, ofPerm_perm, fan_perm, join_cons]
  · rintro ⟨i, j, t⟩
    simp only [two_apply, mul_sgn, ofPerm_perm, ofPerm_sgn, fan_sgn, join_cons, mul_one, one_mul]

/-- Formula (1): copies of copies are copies. -/
theorem join_part (P Q : Set ℕ) (a : SPerm T) :
    ofPerm L.join * L.part P (L.part Q a) = L.part (star P Q) a * ofPerm L.join := by
  have h : (fun i => L.fan fun j => only (star P Q) a (Nat.pair i j)) = only P (L.part Q a) := by
    funext i
    by_cases hi : i ∈ P
    · rw [only_of_mem hi, part_apply]
      refine congrArg L.fan (funext fun j => ?_)
      by_cases hj : j ∈ Q
      · have hj' : Nat.pair i j ∈ star P Q := pair_mem_star.2 ⟨hi, hj⟩
        rw [only_of_mem hj, only_of_mem hj']
      · have hj' : Nat.pair i j ∉ star P Q := fun h => hj (pair_mem_star.1 h).2
        rw [only_of_notMem hj, only_of_notMem hj']
    · have hi' : ∀ j, Nat.pair i j ∉ star P Q := fun j h => hi (pair_mem_star.1 h).1
      have h1 : (fun j => only (star P Q) a (Nat.pair i j)) = 1 :=
        funext fun j => only_of_notMem (hi' j) a
      rw [only_of_notMem hi, h1, map_one]
  have h1 := L.join_fan (only (star P Q) a)
  rw [h] at h1
  exact h1

end Letters

end GroupApproximation.TwoTapes.Lamps
