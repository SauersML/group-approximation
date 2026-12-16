import GroupApproximation.TwoTapes.Lamps.Exchange
import GroupApproximation.TwoTapes.Lamps.Generate
import Mathlib.Algebra.Group.Subgroup.Map
import Mathlib.Tactic.DeriveFintype

/-!
# Finitely many programs are enough

This is Lemma `fg` of the text, with the proof of Detail A.  The room `k + 1` of the text has the number `k`
here.  So the even rooms `2, 4, 6, ...` of the text have the odd numbers here, and room `1` has the number `0`.

* `Five` and `five` are the five programs `z`, `W₁₂`, `f`, `f'`, `ι` of the text; `ten` adds their copies in the
  even rooms;
* `ι` depends on a bijection from the pairs of even rooms to the odd rooms.  It is given by a bijection
  `e : ℕ × ℕ ≃ ℕ`: the even rooms `2 (a + 1)` and `2 (b + 1)` go to the odd room `2 e(a, b) + 1`;
* `progs` is the group `A` of all products of the ten programs;
* `swap_mem`: `A` contains the swap of the first room with any other room;
* `room_mem`, `all_mem`: with a program, `A` contains its copy in any one room; with each of the ten programs,
  it contains the program that runs a copy in every room.
-/

namespace GroupApproximation.TwoTapes.Thirteen

open Equiv Lamps Lamps.SPerm Lamps.Letters

variable {T : Type*} (L : Letters T) (e : ℕ × ℕ ≃ ℕ)

/-! ### Even and odd rooms -/

/-- The rooms with an even number in the text. -/
def evens : Set ℕ := {k | k % 2 = 1}

/-- The rooms with an odd number in the text. -/
def odds : Set ℕ := {k | k % 2 = 0}

/-- All even rooms but the first one. -/
def evens' : Set ℕ := {k | k % 2 = 1 ∧ k ≠ 1}

theorem odd_mem_evens (i : ℕ) : 2 * i + 1 ∈ evens := by show (2 * i + 1) % 2 = 1; omega
theorem even_notMem_evens (i : ℕ) : 2 * i ∉ evens := by show ¬ (2 * i) % 2 = 1; omega
theorem even_mem_odds (i : ℕ) : 2 * i ∈ odds := by show (2 * i) % 2 = 0; omega
theorem odd_notMem_odds (i : ℕ) : 2 * i + 1 ∉ odds := by show ¬ (2 * i + 1) % 2 = 0; omega

theorem evens_union_odds : evens ∪ odds = Set.univ := Set.eq_univ_of_forall fun k => by
  show k % 2 = 1 ∨ k % 2 = 0
  omega

theorem first_union_evens' : ({1} ∪ evens' : Set ℕ) = evens := Set.ext fun k => by
  show k = 1 ∨ (k % 2 = 1 ∧ k ≠ 1) ↔ k % 2 = 1
  constructor
  · rintro (h | ⟨h, _⟩) <;> omega
  · intro h
    by_cases h1 : k = 1
    · exact Or.inl h1
    · exact Or.inr ⟨h, h1⟩

/-- The reflection `f` exchanges the even and the odd rooms. -/
theorem image_stepEven : stepEven '' odds = evens := Set.ext fun k => by
  constructor
  · rintro ⟨m, hm, rfl⟩
    have hm' : m % 2 = 0 := hm
    show (if m % 2 = 0 then m + 1 else m - 1) % 2 = 1
    rw [if_pos hm']
    omega
  · intro hk
    have hk' : k % 2 = 1 := hk
    have h1 : (k - 1) % 2 = 0 := by omega
    refine ⟨k - 1, h1, ?_⟩
    show (if (k - 1) % 2 = 0 then k - 1 + 1 else k - 1 - 1) = k
    rw [if_pos h1]
    omega

/-- First `f'`, then `f`: an even room goes to the next even room. -/
theorem step_right {m : ℕ} (h : m % 2 = 1) : (stepEven * stepOdd) m = m + 2 := by
  have h1 : stepOdd m = m + 1 := by
    show (if m = 0 then 0 else if m % 2 = 0 then m - 1 else m + 1) = m + 1
    split_ifs <;> omega
  have h2 : stepEven (m + 1) = m + 2 := by
    show (if (m + 1) % 2 = 0 then m + 1 + 1 else m + 1 - 1) = m + 2
    split_ifs <;> omega
  rw [Perm.mul_apply, h1, h2]

theorem image_right : (stepEven * stepOdd : Perm ℕ) '' evens = evens' := Set.ext fun k => by
  constructor
  · rintro ⟨m, hm, rfl⟩
    have hm' : m % 2 = 1 := hm
    rw [step_right hm']
    exact ⟨show (m + 2) % 2 = 1 by omega, by omega⟩
  · intro hk
    have hk' : k % 2 = 1 ∧ k ≠ 1 := hk
    have h1 : (k - 2) % 2 = 1 := by omega
    exact ⟨k - 2, h1, by rw [step_right h1]; omega⟩

/-! ### Involutions -/

theorem stepEven_sq : stepEven * stepEven = 1 := Equiv.ext fun k => stepEven.symm_apply_apply k
theorem stepOdd_sq : stepOdd * stepOdd = 1 := Equiv.ext fun k => stepOdd.symm_apply_apply k

theorem ofPerm_sq {X : Type*} {g : Perm X} (h : g * g = 1) : ofPerm g * ofPerm g = 1 := by
  rw [← map_mul, h, map_one]

theorem letter_one : L.letter 1 = 1 := Equiv.ext fun x => by
  obtain ⟨⟨k, t⟩, rfl⟩ := L.cons.surjective x
  simp only [letter_cons, Perm.one_apply]

theorem letter_mul (π ρ : Perm ℕ) : L.letter (π * ρ) = L.letter π * L.letter ρ := Equiv.ext fun x => by
  obtain ⟨⟨k, t⟩, rfl⟩ := L.cons.surjective x
  simp only [letter_cons, Perm.mul_apply]

theorem letter_sq {π : Perm ℕ} (h : π * π = 1) : L.letter π * L.letter π = 1 := by
  rw [← letter_mul, h, letter_one]

/-- A permutation of square `1` carries the swap of two rooms to the swap of their images. -/
theorem swap_conj {π : Perm ℕ} (h : π * π = 1) (i j : ℕ) : swap (π i) (π j) = π * swap i j * π := by
  rw [mul_swap_eq_swap_mul, mul_assoc, h, mul_one]

/-! ### The program `ι` -/

/-- The lamps in an even room of an even room. -/
def deep (q : (ℕ × ℕ) × T) : T := L.cons (2 * q.1.1 + 1, L.cons (2 * q.1.2 + 1, q.2))

/-- The lamps in an odd room. -/
def flat (q : (ℕ × ℕ) × T) : T := L.cons (2 * e q.1, q.2)

theorem deep_injective : Function.Injective (deep L) := by
  rintro ⟨⟨i, j⟩, t⟩ ⟨⟨i', j'⟩, t'⟩ h
  have h1 : (2 * i + 1, L.cons (2 * j + 1, t)) = (2 * i' + 1, L.cons (2 * j' + 1, t')) := L.cons.injective h
  obtain ⟨h2, h3⟩ := Prod.mk.inj h1
  have h4 : (2 * j + 1, t) = (2 * j' + 1, t') := L.cons.injective h3
  obtain ⟨h5, h6⟩ := Prod.mk.inj h4
  have e1 : i = i' := by omega
  have e2 : j = j' := by omega
  subst e1; subst e2; subst h6; rfl

theorem flat_injective : Function.Injective (flat L e) := by
  rintro ⟨q, t⟩ ⟨q', t'⟩ h
  have h1 : (2 * e q, t) = (2 * e q', t') := L.cons.injective h
  obtain ⟨h2, h3⟩ := Prod.mk.inj h1
  have e1 : q = q' := e.injective (by omega)
  subst e1; subst h3; rfl

theorem deep_ne_flat (q q' : (ℕ × ℕ) × T) : deep L q ≠ flat L e q' := fun h => by
  have h1 : (2 * q.1.1 + 1, L.cons (2 * q.1.2 + 1, q.2)) = (2 * e q'.1, q'.2) := L.cons.injective h
  have h2 := (Prod.mk.inj h1).1
  omega

/-- The program `ι`: it exchanges "an even room of an even room" with an odd room. -/
noncomputable def iota : Perm T :=
  exch (deep L) (flat L e) (deep_injective L) (flat_injective L e) (deep_ne_flat L e)

theorem iota_sq : iota L e * iota L e = 1 := Equiv.ext fun x => (iota L e).symm_apply_apply x

theorem iota_deep (i j : ℕ) (t : T) :
    iota L e (L.cons (2 * i + 1, L.cons (2 * j + 1, t))) = L.cons (2 * e (i, j), t) :=
  exchFun_left (f := deep L) (g := flat L e) (deep_injective L) ((i, j), t)

theorem iota_flat (m : ℕ) (t : T) :
    iota L e (L.cons (2 * m, t)) = L.cons (2 * (e.symm m).1 + 1, L.cons (2 * (e.symm m).2 + 1, t)) := by
  have h1 : flat L e (e.symm m, t) = L.cons (2 * m, t) := by
    show L.cons (2 * e (e.symm m), t) = _
    rw [apply_symm_apply]
  have h2 := exchFun_right (f := deep L) (g := flat L e) (flat_injective L e) (deep_ne_flat L e) (e.symm m, t)
  rw [h1] at h2
  exact h2

theorem iota_other (i j : ℕ) (t : T) :
    iota L e (L.cons (2 * i + 1, L.cons (2 * j, t))) = L.cons (2 * i + 1, L.cons (2 * j, t)) := by
  refine exchFun_other (f := deep L) (g := flat L e) (fun q h => ?_) fun q h => ?_
  · have h1 : (2 * q.1.1 + 1, L.cons (2 * q.1.2 + 1, q.2)) = (2 * i + 1, L.cons (2 * j, t)) :=
      L.cons.injective h
    have h2 : (2 * q.1.2 + 1, q.2) = (2 * j, t) := L.cons.injective (Prod.mk.inj h1).2
    have h3 := (Prod.mk.inj h2).1
    omega
  · have h1 : (2 * e q.1, q.2) = (2 * i + 1, L.cons (2 * j, t)) := L.cons.injective h
    have h2 := (Prod.mk.inj h1).1
    omega

/-- To compare two programs, look at the lamps in even rooms of even rooms, in odd rooms of even rooms, and in
odd rooms. -/
theorem ext_two {u v : SPerm T}
    (h1 : ∀ i j t, u.perm (L.cons (2 * i + 1, L.cons (2 * j + 1, t)))
        = v.perm (L.cons (2 * i + 1, L.cons (2 * j + 1, t))) ∧
      u.sgn (L.cons (2 * i + 1, L.cons (2 * j + 1, t))) = v.sgn (L.cons (2 * i + 1, L.cons (2 * j + 1, t))))
    (h2 : ∀ i j t, u.perm (L.cons (2 * i + 1, L.cons (2 * j, t)))
        = v.perm (L.cons (2 * i + 1, L.cons (2 * j, t))) ∧
      u.sgn (L.cons (2 * i + 1, L.cons (2 * j, t))) = v.sgn (L.cons (2 * i + 1, L.cons (2 * j, t))))
    (h3 : ∀ m t, u.perm (L.cons (2 * m, t)) = v.perm (L.cons (2 * m, t)) ∧
      u.sgn (L.cons (2 * m, t)) = v.sgn (L.cons (2 * m, t))) : u = v := by
  have key : ∀ x, u.perm x = v.perm x ∧ u.sgn x = v.sgn x := by
    intro x
    obtain ⟨⟨k, s⟩, rfl⟩ := L.cons.surjective x
    obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' k
    · exact h3 m s
    · obtain ⟨⟨l, t⟩, rfl⟩ := L.cons.surjective s
      obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' l
      · exact h2 m j t
      · exact h1 m j t
  exact SPerm.ext (Equiv.ext fun x => (key x).1) (funext fun x => (key x).2)

/-- `ι` carries what runs in all even rooms of all even rooms to what runs in all odd rooms. -/
theorem iota_part (a : SPerm T) :
    ofPerm (iota L e) * L.part evens (L.part evens a) = L.part odds a * ofPerm (iota L e) := by
  refine ext_two L (fun i j t => ⟨?_, ?_⟩) (fun i j t => ⟨?_, ?_⟩) fun m t => ⟨?_, ?_⟩
  · show iota L e ((L.part evens (L.part evens a)).perm (L.cons (2 * i + 1, L.cons (2 * j + 1, t))))
      = (L.part odds a).perm (iota L e (L.cons (2 * i + 1, L.cons (2 * j + 1, t))))
    rw [L.part_perm_of_mem (odd_mem_evens i), L.part_perm_of_mem (odd_mem_evens j), iota_deep, iota_deep,
      L.part_perm_of_mem (even_mem_odds _)]
  · show (L.part evens (L.part evens a)).sgn (L.cons (2 * i + 1, L.cons (2 * j + 1, t))) * 1
      = 1 * (L.part odds a).sgn (iota L e (L.cons (2 * i + 1, L.cons (2 * j + 1, t))))
    rw [L.part_sgn_of_mem (odd_mem_evens i), L.part_sgn_of_mem (odd_mem_evens j), iota_deep,
      L.part_sgn_of_mem (even_mem_odds _), one_mul, mul_one]
  · show iota L e ((L.part evens (L.part evens a)).perm (L.cons (2 * i + 1, L.cons (2 * j, t))))
      = (L.part odds a).perm (iota L e (L.cons (2 * i + 1, L.cons (2 * j, t))))
    rw [L.part_perm_of_mem (odd_mem_evens i), L.part_perm_of_notMem (even_notMem_evens j), iota_other,
      L.part_perm_of_notMem (odd_notMem_odds i)]
  · show (L.part evens (L.part evens a)).sgn (L.cons (2 * i + 1, L.cons (2 * j, t))) * 1
      = 1 * (L.part odds a).sgn (iota L e (L.cons (2 * i + 1, L.cons (2 * j, t))))
    rw [L.part_sgn_of_mem (odd_mem_evens i), L.part_sgn_of_notMem (even_notMem_evens j), iota_other,
      L.part_sgn_of_notMem (odd_notMem_odds i)]
  · show iota L e ((L.part evens (L.part evens a)).perm (L.cons (2 * m, t)))
      = (L.part odds a).perm (iota L e (L.cons (2 * m, t)))
    rw [L.part_perm_of_notMem (even_notMem_evens m), iota_flat, L.part_perm_of_notMem (odd_notMem_odds _)]
  · show (L.part evens (L.part evens a)).sgn (L.cons (2 * m, t)) * 1
      = 1 * (L.part odds a).sgn (iota L e (L.cons (2 * m, t)))
    rw [L.part_sgn_of_notMem (even_notMem_evens m), iota_flat, L.part_sgn_of_notMem (odd_notMem_odds _)]

/-! ### The ten programs -/

/-- Names for the first five programs. -/
inductive Five
  | z | w | f | f' | ι
  deriving Fintype, DecidableEq

/-- The check `z`, the swap `W₁₂`, the reflections `f` and `f'`, and `ι`. -/
noncomputable def five : Five → SPerm T
  | .z => neg T
  | .w => ofPerm (L.letter (swap 0 1))
  | .f => ofPerm (L.letter stepEven)
  | .f' => ofPerm (L.letter stepOdd)
  | .ι => ofPerm (iota L e)

/-- The set `S` of the text: the five programs, and their copies in the even rooms. -/
noncomputable def ten : Bool × Five → SPerm T
  | (false, i) => five L e i
  | (true, i) => L.part evens (five L e i)

theorem five_sq : ∀ i, five L e i * five L e i = 1
  | .z => neg_mul_self
  | .w => ofPerm_sq (letter_sq L (swap_mul_self 0 1))
  | .f => ofPerm_sq (letter_sq L stepEven_sq)
  | .f' => ofPerm_sq (letter_sq L stepOdd_sq)
  | .ι => ofPerm_sq (iota_sq L e)

theorem ten_sq : ∀ q, ten L e q * ten L e q = 1
  | (false, i) => five_sq L e i
  | (true, i) => by
    show L.part evens (five L e i) * L.part evens (five L e i) = 1
    rw [← map_mul, five_sq, map_one]

/-- The group `A` of all products of the ten programs. -/
def progs : Subgroup (SPerm T) := Subgroup.closure (Set.range (ten L e))

theorem ten_mem (q : Bool × Five) : ten L e q ∈ progs L e := Subgroup.subset_closure ⟨q, rfl⟩

theorem z_mem : neg T ∈ progs L e := ten_mem L e (false, .z)
theorem w_mem : ofPerm (L.letter (swap 0 1)) ∈ progs L e := ten_mem L e (false, .w)
theorem f_mem : ofPerm (L.letter stepEven) ∈ progs L e := ten_mem L e (false, .f)
theorem f'_mem : ofPerm (L.letter stepOdd) ∈ progs L e := ten_mem L e (false, .f')
theorem iota_mem : ofPerm (iota L e) ∈ progs L e := ten_mem L e (false, .ι)

/-! ### Swaps of rooms -/

section Mem

variable {L} {A : Subgroup (SPerm T)}

theorem letter_mul_mem {π ρ : Perm ℕ} (h : ofPerm (L.letter π) ∈ A) (h' : ofPerm (L.letter ρ) ∈ A) :
    ofPerm (L.letter (π * ρ)) ∈ A := by
  rw [letter_mul, map_mul]
  exact mul_mem h h'

theorem mem_of_conj {u a b : SPerm T} (hu : u ∈ A) (ha : a ∈ A) (h : u * a = b * u) : b ∈ A := by
  have h1 : b = u * a * u⁻¹ := by rw [h, mul_inv_cancel_right]
  rw [h1]
  exact mul_mem (mul_mem hu ha) (inv_mem hu)

/-- Programs in two disjoint sets of rooms. -/
theorem part_mul_part {P Q : Set ℕ} (h : ∀ k, k ∈ P → k ∉ Q) (a : SPerm T) :
    L.part P a * L.part Q a = L.part (P ∪ Q) a := by
  have h1 : only P a * only Q a = only (P ∪ Q) a := by
    funext k
    show only P a k * only Q a k = only (P ∪ Q) a k
    by_cases hP : k ∈ P
    · have hU : k ∈ P ∪ Q := Or.inl hP
      rw [only_of_mem hP, only_of_notMem (h k hP), only_of_mem hU, mul_one]
    · by_cases hQ : k ∈ Q
      · have hU : k ∈ P ∪ Q := Or.inr hQ
        rw [only_of_notMem hP, only_of_mem hQ, only_of_mem hU, one_mul]
      · have hU : k ∉ P ∪ Q := fun h' => h'.elim hP hQ
        rw [only_of_notMem hP, only_of_notMem hQ, only_of_notMem hU, mul_one]
  rw [part_apply, part_apply, part_apply, ← map_mul, h1]

end Mem

/-- `A` contains the swap of the first room with any other room. -/
theorem swap_mem (k : ℕ) : ofPerm (L.letter (swap 0 k)) ∈ progs L e := by
  have hw := w_mem L e
  have hf := f_mem L e
  have hf' := f'_mem L e
  induction k with
  | zero =>
    have h : (swap 0 0 : Perm ℕ) = 1 := swap_self 0
    rw [h, letter_one, map_one]
    exact one_mem _
  | succ k ih =>
    rcases step_succ k with hk | hk
    · have h1 : stepEven k = k + 1 := by
        have h2 := stepEven.symm_apply_apply (k + 1)
        rw [hk] at h2
        exact h2
      by_cases h0 : k = 0
      · subst h0; exact hw
      · have h3 : (swap 1 (k + 1) : Perm ℕ) = stepEven * swap 0 k * stepEven := by
          have h5 : stepEven 0 = 1 := rfl
          rw [← swap_conj stepEven_sq, h5, h1]
        have h4 : (swap 0 (k + 1) : Perm ℕ) = swap 0 1 * swap 1 (k + 1) * swap 0 1 := by
          rw [← swap_conj (swap_mul_self 0 1), swap_apply_right,
            swap_apply_of_ne_of_ne (by omega : k + 1 ≠ 0) (by omega : k + 1 ≠ 1)]
        rw [h4, h3]
        exact letter_mul_mem (letter_mul_mem hw (letter_mul_mem (letter_mul_mem hf ih) hf)) hw
    · have h1 : stepOdd k = k + 1 := by
        have h2 := stepOdd.symm_apply_apply (k + 1)
        rw [hk] at h2
        exact h2
      have h3 : (swap 0 (k + 1) : Perm ℕ) = stepOdd * swap 0 k * stepOdd := by
        have h5 : stepOdd 0 = 0 := rfl
        rw [← swap_conj stepOdd_sq, h5, h1]
      rw [h3]
      exact letter_mul_mem (letter_mul_mem hf' ih) hf'

/-- `A` contains the swap of any two rooms. -/
theorem swap_mem' (i j : ℕ) : ofPerm (L.letter (swap i j)) ∈ progs L e := by
  by_cases hj : j = 0
  · subst hj
    rw [swap_comm]
    exact swap_mem L e i
  by_cases hij : i = j
  · subst hij
    have h : (swap i i : Perm ℕ) = 1 := swap_self i
    rw [h, letter_one, map_one]
    exact one_mem _
  have h : (swap i j : Perm ℕ) = swap 0 i * swap 0 j * swap 0 i := by
    rw [← swap_conj (swap_mul_self 0 i), swap_apply_left, swap_apply_of_ne_of_ne hj (Ne.symm hij)]
  rw [h]
  exact letter_mul_mem (letter_mul_mem (swap_mem L e i) (swap_mem L e j)) (swap_mem L e i)

/-! ### Copies in one room and in all rooms -/

theorem odds_mem {g : SPerm T} (h : L.part evens g ∈ progs L e) : L.part odds g ∈ progs L e := by
  have h1 := L.letter_part stepEven odds g
  rw [image_stepEven] at h1
  exact mem_of_mul_eq (f_mem L e) h h1

/-- If `A` contains the copies of `g` in the even rooms, it contains the copies in all rooms. -/
theorem univ_mem {g : SPerm T} (h : L.part evens g ∈ progs L e) : L.part Set.univ g ∈ progs L e := by
  have h1 := part_mul_part (L := L) (P := evens) (Q := odds) (fun k hk hk' => by
    have h2 : k % 2 = 1 := hk
    have h3 : k % 2 = 0 := hk'
    omega) g
  rw [evens_union_odds] at h1
  rw [← h1]
  exact mul_mem h (odds_mem L e h)

/-- If `A` contains the copies of `g` in the even rooms, it contains the copy in any one room. -/
theorem single_mem {g : SPerm T} (h : L.part evens g ∈ progs L e) (k : ℕ) : L.part {k} g ∈ progs L e := by
  -- all even rooms but the first one
  have h1 : L.part evens' g ∈ progs L e := by
    have h2 := L.letter_part (stepEven * stepOdd) evens g
    rw [image_right] at h2
    exact mem_of_conj (letter_mul_mem (f_mem L e) (f'_mem L e)) h h2
  -- the first even room
  have h3 : L.part {1} g ∈ progs L e := by
    have h4 := part_mul_part (L := L) (P := {1}) (Q := evens') (fun k hk hk' =>
      (show k % 2 = 1 ∧ k ≠ 1 from hk').2 hk) g
    rw [first_union_evens'] at h4
    have h5 : L.part {1} g = L.part evens g * (L.part evens' g)⁻¹ := by rw [← h4, mul_inv_cancel_right]
    rw [h5]
    exact mul_mem h (inv_mem h1)
  -- the first room, and then any other
  have h6 : L.part {0} g ∈ progs L e := by
    have h7 := L.letter_part (swap 0 1) {1} g
    rw [Set.image_singleton, swap_apply_right] at h7
    exact mem_of_conj (swap_mem L e 1) h3 h7
  have h8 := L.letter_part (swap 0 k) {0} g
  rw [Set.image_singleton, swap_apply_left] at h8
  exact mem_of_conj (swap_mem L e k) h6 h8

/-- `A` contains the copies of each of the ten programs in the even rooms. -/
theorem evens_mem : ∀ q, L.part evens (ten L e q) ∈ progs L e
  | (false, i) => ten_mem L e (true, i)
  | (true, i) => mem_of_mul_eq (iota_mem L e) (odds_mem L e (g := five L e i) (ten_mem L e (true, i)))
      (iota_part L e (five L e i))

/-- With a program, `A` contains its copy in any one room. -/
theorem room_mem (k : ℕ) {a : SPerm T} (ha : a ∈ progs L e) : L.part {k} a ∈ progs L e := by
  have h : progs L e ≤ (progs L e).comap (L.part {k}) := by
    refine (Subgroup.closure_le _).2 ?_
    rintro _ ⟨q, rfl⟩
    exact single_mem L e (evens_mem L e q) k
  exact h ha

/-- For each of the ten programs, `A` contains the program that runs a copy in every room. -/
theorem all_mem (q : Bool × Five) : L.part Set.univ (ten L e q) ∈ progs L e :=
  univ_mem L e (evens_mem L e q)

end GroupApproximation.TwoTapes.Thirteen
