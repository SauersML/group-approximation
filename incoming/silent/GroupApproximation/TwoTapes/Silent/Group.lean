import GroupApproximation.TwoTapes.Eleven.Words
import GroupApproximation.TwoTapes.Lamps.Usual
import GroupApproximation.TwoTapes.Silent.Models
import GroupApproximation.TwoTapes.Unseen.Ten
import GroupApproximation.TwoTapes.Unseen.Words
import Mathlib.GroupTheory.FinitelyPresentedGroup

/-!
# One room is silent: a finitely presented group that is not MF

`SilentGroup` is given by eight letters and seventy relations.  `silentGroup_not_mf`: it is finitely presented, and it is not MF.
Nothing is assumed.

The letters are three jobs `f`, `f'`, `w`, the same three with a plus, a switch `x`, and a move `m`.  So there are six programs `s`:
the three jobs and the three with a plus.  These words are made of the letters:

* `plusOf`: `s_+` is a letter if `s` is a job, and `(s_+)_+ = w f s_+ f w`;
* `stepOf`: the step `τ = f' f` along the corridor;
* `corrOf`, `restOf`, `roomOf`: `s_c = τ s_+ τ⁻¹`, `s_r = τ s_c τ⁻¹` and `s_1 = s_c s_r`;
* `lampOf`: `h = f'_+ τ f'_+ τ⁻¹`;
* `signOf`: `c = h x h⁻¹ x⁻¹`.

The relations, for all programs `s` and `s'` and every letter `a`:

| relations | number |
|---|---|
| `s_+ s_+ = 1` | 6 |
| `s_1 s'_r = s'_r s_1` | 36 |
| `s_1 x = x s_1`, `s_1 h = h s_1`, `h h = 1` | 6 + 6 + 1 |
| `m s = s_1 m` | 6 |
| `c c = 1`, `c a = a c` | 1 + 8 |

That `c ≠ 1` is seen in a hotel, with a room for every integer `k` and one more room `*` as large as all of them together.  A lamp
in the rooms `k` is an infinite sequence of integers, and the first one is its room.  A state consists of finitely many lit lamps and
a sign.  The letters are moves of the states:

* `f` carries the lamp `k t` to `(-1 - k) t`;
* `f'` carries `k t` to `(-k) t`, and every lit lamp in room `0` changes the sign;
* `w` exchanges the lamps `k l t`, for `k, l ≥ 0`, with the lamps in the rooms `k < 0`;
* `s_+` runs `s` in every room `k ≥ 0`;
* `x` switches the lamp `000…`, and `m` carries all the rooms `k` together to room `1`.

So `s_c` runs `s` in the rooms `1, 2, 3, …`, `s_r` in the rooms `2, 3, 4, …`, `s_1` in room `1` alone, and `h` runs `f'` in
room `0`.  All relations hold (`relator_hotel`), and `c` changes the sign (`sign_hotel`).
-/

set_option autoImplicit false

namespace GroupApproximation.TwoTapes.Silent

open Equiv Lamps Lamps.SPerm Lamps.Letters Thirteen
open Eleven (turn turn_sq stepEven_odd shift_odd image_shift words)
open Unseen (part_comm part_plus_plus part_comm_switch)

noncomputable section

/-! ### Letters, words and relations -/

/-- The names of the three jobs. -/
inductive Job
  | f | f' | w
  deriving Fintype, DecidableEq

/-- The six programs: `(false, j)` is the job `j`, and `(true, j)` is `j_+`. -/
abbrev Program : Type := Bool × Job

/-- The eight letters. -/
inductive Letter
  | prog (p : Program) | x | m
  deriving Fintype, DecidableEq

/-- The names of the seventy relations. -/
inductive Rule
  | plusSq (p : Program)
  | rooms (p q : Program)
  | roomX (p : Program)
  | roomH (p : Program)
  | hSq
  | carry (p : Program)
  | signSq
  | sign (l : Letter)
  deriving Fintype, DecidableEq

theorem card_letter : Fintype.card Letter = 8 := rfl

theorem card_rule : Fintype.card Rule = 70 := rfl

section Words

variable {G : Type*} [Group G] (a : Letter → G)

/-- The step `τ = f' f`. -/
def stepOf : G := a (.prog (false, .f')) * a (.prog (false, .f))

/-- The word `s_+`. -/
def plusOf : Program → G
  | (false, j) => a (.prog (true, j))
  | (true, j) => a (.prog (false, .w)) * a (.prog (false, .f)) * a (.prog (true, j)) * a (.prog (false, .f))
      * a (.prog (false, .w))

/-- The word `s_c = τ s_+ τ⁻¹`. -/
def corrOf (p : Program) : G := stepOf a * plusOf a p * (stepOf a)⁻¹

/-- The word `s_r = τ s_c τ⁻¹`. -/
def restOf (p : Program) : G := stepOf a * corrOf a p * (stepOf a)⁻¹

/-- The word `s_1 = s_c s_r`. -/
def roomOf (p : Program) : G := corrOf a p * restOf a p

/-- The word `h = f'_+ τ f'_+ τ⁻¹`. -/
def lampOf : G := a (.prog (true, .f')) * corrOf a (false, .f')

/-- The word `c = h x h⁻¹ x⁻¹`. -/
def signOf : G := lampOf a * a .x * (lampOf a)⁻¹ * (a .x)⁻¹

/-- The relations: each of these words is to be `1`. -/
def relator : Rule → G
  | .plusSq p => plusOf a p * plusOf a p
  | .rooms p q => roomOf a p * restOf a q * (restOf a q * roomOf a p)⁻¹
  | .roomX p => roomOf a p * a .x * (a .x * roomOf a p)⁻¹
  | .roomH p => roomOf a p * lampOf a * (lampOf a * roomOf a p)⁻¹
  | .hSq => lampOf a * lampOf a
  | .carry p => a .m * a (.prog p) * (roomOf a p * a .m)⁻¹
  | .signSq => signOf a * signOf a
  | .sign l => signOf a * a l * (a l * signOf a)⁻¹

/-! A homomorphism carries each of these words to the same word in the images of the letters. -/

variable {H : Type*} [Group H] (φ : G →* H)

theorem map_stepOf : φ (stepOf a) = stepOf fun l => φ (a l) := by simp only [stepOf, map_mul]

theorem map_plusOf (p : Program) : φ (plusOf a p) = plusOf (fun l => φ (a l)) p := by
  obtain ⟨b, j⟩ := p
  cases b
  · rfl
  · simp only [plusOf, map_mul]

theorem map_corrOf (p : Program) : φ (corrOf a p) = corrOf (fun l => φ (a l)) p := by
  simp only [corrOf, map_mul, map_inv, map_stepOf, map_plusOf]

theorem map_restOf (p : Program) : φ (restOf a p) = restOf (fun l => φ (a l)) p := by
  simp only [restOf, map_mul, map_inv, map_stepOf, map_corrOf]

theorem map_roomOf (p : Program) : φ (roomOf a p) = roomOf (fun l => φ (a l)) p := by
  simp only [roomOf, map_mul, map_corrOf, map_restOf]

theorem map_lampOf : φ (lampOf a) = lampOf fun l => φ (a l) := by simp only [lampOf, map_mul, map_corrOf]

theorem map_signOf : φ (signOf a) = signOf fun l => φ (a l) := by simp only [signOf, map_mul, map_inv, map_lampOf]

theorem map_relator (r : Rule) : φ (relator a r) = relator (fun l => φ (a l)) r := by
  cases r <;> simp only [relator, map_mul, map_inv, map_plusOf, map_restOf, map_roomOf, map_lampOf, map_signOf]

end Words

/-! ### The hotel

As in `Unseen/Ten.lean`, room `k ≥ 0` has the number `2 k + 1`, and room `-1 - k < 0` has the number `2 k`.  So `evens` is the set
of the rooms `k ≥ 0`, `evens'` is the set of the rooms `k ≥ 1`, room `0` has the number `1`, and room `1` has the number `3`. -/

section Hotel

/-- The rooms `k ≥ 2`. -/
def evens2 : Set ℕ := {k | k % 2 = 1 ∧ k ≠ 1 ∧ k ≠ 3}

theorem image_shift_two : (turn * stepEven : Perm ℕ) '' evens' = evens2 := Set.ext fun k => by
  constructor
  · rintro ⟨m, hm, rfl⟩
    have hm' : m % 2 = 1 ∧ m ≠ 1 := hm
    obtain ⟨i, rfl⟩ : ∃ i, m = 2 * i + 1 := ⟨m / 2, by omega⟩
    rw [shift_odd]
    exact ⟨show (2 * i + 3) % 2 = 1 by omega, by omega, by omega⟩
  · intro hk
    have hk' : k % 2 = 1 ∧ k ≠ 1 ∧ k ≠ 3 := hk
    obtain ⟨i, rfl⟩ : ∃ i, k = 2 * i + 3 := ⟨(k - 3) / 2, by omega⟩
    exact ⟨2 * i + 1, ⟨show (2 * i + 1) % 2 = 1 by omega, by omega⟩, shift_odd i⟩

theorem second_union : ({3} ∪ evens2 : Set ℕ) = evens' := Set.ext fun k => by
  show k = 3 ∨ (k % 2 = 1 ∧ k ≠ 1 ∧ k ≠ 3) ↔ k % 2 = 1 ∧ k ≠ 1
  constructor
  · rintro (h | h)
    · exact ⟨by omega, by omega⟩
    · exact ⟨h.1, h.2.1⟩
  · intro h
    by_cases h1 : k = 3
    · exact Or.inl h1
    · exact Or.inr ⟨h.1, h.2, h1⟩

theorem evens'_subset : evens' ⊆ evens := fun k hk => (show k % 2 = 1 ∧ k ≠ 1 from hk).1

theorem turn_one : turn 1 = 1 := rfl

variable {T : Type*} (L : Letters T) (e : ℕ × ℕ ≃ ℕ)

/-- The three jobs.  In the job `f'` the lamps in room `0` count. -/
def job : Job → SPerm T
  | .f => ofPerm (L.letter stepEven)
  | .f' => ofPerm (L.letter turn) * L.part {1} (neg T)
  | .w => ofPerm (iota L e)

/-- The six programs. -/
def program : Program → SPerm T
  | (false, j) => job L e j
  | (true, j) => L.part evens (job L e j)

theorem job_sq : ∀ j, job L e j * job L e j = 1
  | .f => ofPerm_sq (letter_sq L stepEven_sq)
  | .f' => by
    have h1 : ofPerm (L.letter turn) * ofPerm (L.letter turn) = 1 := ofPerm_sq (letter_sq L turn_sq)
    have h2 : L.part {1} (neg T) * L.part {1} (neg T) = 1 := by rw [← map_mul, neg_mul_self, map_one]
    have h3 := L.letter_part turn {1} (neg T)
    rw [Set.image_singleton, turn_one] at h3
    show ofPerm (L.letter turn) * L.part {1} (neg T) * (ofPerm (L.letter turn) * L.part {1} (neg T)) = 1
    calc ofPerm (L.letter turn) * L.part {1} (neg T) * (ofPerm (L.letter turn) * L.part {1} (neg T))
        = ofPerm (L.letter turn) * (L.part {1} (neg T) * ofPerm (L.letter turn)) * L.part {1} (neg T) := by
          simp only [mul_assoc]
      _ = ofPerm (L.letter turn) * ofPerm (L.letter turn) * (L.part {1} (neg T) * L.part {1} (neg T)) := by
          rw [← h3]
          simp only [mul_assoc]
      _ = 1 := by rw [h1, h2, mul_one]
  | .w => ofPerm_sq (iota_sq L e)

theorem program_sq (p : Program) : program L e p * program L e p = 1 := by
  obtain ⟨b, j⟩ := p
  cases b
  · exact job_sq L e j
  · show L.part evens (job L e j) * L.part evens (job L e j) = 1
    rw [← map_mul, job_sq, map_one]

/-- The step `τ` carries what runs in some of the rooms `k ≥ 0` to the next rooms.  The lamps that count for `f'` are not
among them. -/
theorem step_part {Q : Set ℕ} (hQ : Q ⊆ evens) (b : SPerm T) : job L e .f' * job L e .f * L.part Q b
    = L.part ((turn * stepEven : Perm ℕ) '' Q) b * (job L e .f' * job L e .f) := by
  have h1 := L.letter_part stepEven Q b
  have h2 := L.letter_part turn (stepEven '' Q) b
  have h3 : Commute (L.part {1} (neg T)) (L.part (stepEven '' Q) b) := part_comm L (fun k hk hk' => by
    obtain ⟨m, hm, rfl⟩ := hk'
    have h4 : m % 2 = 1 := hQ hm
    obtain ⟨i, rfl⟩ : ∃ i, m = 2 * i + 1 := ⟨m / 2, by omega⟩
    rw [stepEven_odd] at hk
    have h5 := Set.mem_singleton_iff.1 hk
    omega) _ _
  have h4 : (turn * stepEven : Perm ℕ) '' Q = turn '' (stepEven '' Q) := Set.image_comp turn stepEven Q
  rw [h4]
  show ofPerm (L.letter turn) * L.part {1} (neg T) * ofPerm (L.letter stepEven) * L.part Q b
    = L.part (turn '' (stepEven '' Q)) b * (ofPerm (L.letter turn) * L.part {1} (neg T) * ofPerm (L.letter stepEven))
  calc ofPerm (L.letter turn) * L.part {1} (neg T) * ofPerm (L.letter stepEven) * L.part Q b
      = ofPerm (L.letter turn) * (L.part {1} (neg T) * (ofPerm (L.letter stepEven) * L.part Q b)) := by
        simp only [mul_assoc]
    _ = ofPerm (L.letter turn) * (L.part {1} (neg T) * L.part (stepEven '' Q) b) * ofPerm (L.letter stepEven) := by
        rw [h1]
        simp only [mul_assoc]
    _ = ofPerm (L.letter turn) * L.part (stepEven '' Q) b * (L.part {1} (neg T) * ofPerm (L.letter stepEven)) := by
        rw [h3.eq]
        simp only [mul_assoc]
    _ = _ := by
        rw [h2]
        simp only [mul_assoc]

/-- What runs in all rooms of `Q` and once more in all of them but room `k`, runs in room `k` alone. -/
theorem part_cancel {k : ℕ} {Q Q' : Set ℕ} (hk : k ∉ Q') (hQ : {k} ∪ Q' = Q) {b : SPerm T} (hb : b * b = 1) :
    L.part Q b * L.part Q' b = L.part {k} b := by
  have h1 : L.part {k} b * L.part Q' b = L.part ({k} ∪ Q') b := part_mul_part (L := L) (fun i hi hi' => hk (by
    rwa [Set.mem_singleton_iff.1 hi] at hi')) b
  rw [← hQ, ← h1, mul_assoc, ← map_mul, hb, map_one, mul_one]

/-- If the lamp `o` is `0 o`, then the job `f'` leaves it in its place. -/
theorem lamp_perm (ho : L.cons (1, L.o) = L.o) : (job L e .f').perm L.o = L.o := by
  rw [← ho]
  show L.letter turn ((L.part {1} (neg T)).perm (L.cons (1, L.o))) = L.cons (1, L.o)
  rw [L.part_perm_of_mem (Set.mem_singleton 1), neg_perm, Perm.one_apply, letter_cons, turn_one]

/-- And it counts for `f'`. -/
theorem lamp_sgn (ho : L.cons (1, L.o) = L.o) : (job L e .f').sgn L.o = -1 := by
  rw [← ho]
  show (L.part {1} (neg T)).sgn (L.cons (1, L.o)) * 1 = -1
  rw [L.part_sgn_of_mem (Set.mem_singleton 1), neg_sgn, mul_one]

variable [DecidableEq T]

/-- The eight moves of the hotel. -/
def hotelMove : Letter → Perm (State (Bool × T))
  | .prog p => run (program L e p)
  | .x => switch (false, L.cons (1, L.o))
  | .m => move (ofPerm (swp L 3)) * move (ofPerm (swapHalves T))

omit [DecidableEq T] in
theorem conj_run {t a b : SPerm T} (h : t * a = b * t) : run t * run a * (run t)⁻¹ = run b := by
  rw [← map_mul, h, map_mul, mul_inv_cancel_right]

theorem step_hotel : stepOf (hotelMove L e) = run (job L e .f' * job L e .f) := (map_mul run _ _).symm

theorem plus_hotel (p : Program) : plusOf (hotelMove L e) p = run (L.part evens (program L e p)) := by
  obtain ⟨b, j⟩ := p
  cases b
  · rfl
  · have h : L.part evens (L.part evens (job L e j)) = ofPerm (iota L e) * (ofPerm (L.letter stepEven)
        * L.part evens (job L e j) * ofPerm (L.letter stepEven)) * ofPerm (iota L e) := part_plus_plus L e (job L e j)
    show run (ofPerm (iota L e)) * run (ofPerm (L.letter stepEven)) * run (L.part evens (job L e j))
      * run (ofPerm (L.letter stepEven)) * run (ofPerm (iota L e)) = run (L.part evens (L.part evens (job L e j)))
    rw [h]
    simp only [map_mul, mul_assoc]

theorem corr_hotel (p : Program) : corrOf (hotelMove L e) p = run (L.part evens' (program L e p)) := by
  rw [corrOf, step_hotel, plus_hotel]
  refine conj_run ?_
  rw [step_part L e (Set.Subset.refl evens), image_shift]

theorem rest_hotel (p : Program) : restOf (hotelMove L e) p = run (L.part evens2 (program L e p)) := by
  rw [restOf, step_hotel, corr_hotel]
  refine conj_run ?_
  rw [step_part L e evens'_subset, image_shift_two]

theorem room_hotel (p : Program) : roomOf (hotelMove L e) p = run (L.part {3} (program L e p)) := by
  have h : 3 ∉ evens2 := fun h' => (show 3 % 2 = 1 ∧ 3 ≠ 1 ∧ 3 ≠ 3 from h').2.2 rfl
  rw [roomOf, corr_hotel, rest_hotel, ← map_mul, part_cancel L h second_union (program_sq L e p)]

theorem lamp_hotel : lampOf (hotelMove L e) = run (L.part {1} (job L e .f')) := by
  have h : 1 ∉ evens' := fun h' => (show 1 % 2 = 1 ∧ 1 ≠ 1 from h').2 rfl
  rw [lampOf, corr_hotel]
  show run (L.part evens (job L e .f')) * run (L.part evens' (job L e .f')) = _
  rw [← map_mul, part_cancel L h first_union_evens' (job_sq L e .f')]

/-- The move `h` notices the lamp. -/
theorem notice_hotel (ho : L.cons (1, L.o) = L.o) : lampOf (hotelMove L e) * switch (false, L.cons (1, L.o))
    = central (Bool × T) * (switch (false, L.cons (1, L.o)) * lampOf (hotelMove L e)) := by
  rw [lamp_hotel]
  have h1 : (side false (L.part {1} (job L e .f'))).sgn (false, L.cons (1, L.o)) = -1 := by
    rw [side_sgn_self, L.part_sgn_of_mem (Set.mem_singleton 1), lamp_sgn L e ho]
  have h2 : (side false (L.part {1} (job L e .f'))).perm (false, L.cons (1, L.o)) = (false, L.cons (1, L.o)) := by
    rw [side_perm_self, L.part_perm_of_mem (Set.mem_singleton 1), lamp_perm L e ho]
  have h3 := move_switch_of_neg h1
  rw [h2] at h3
  exact h3

/-- **The word `c` changes the sign.** -/
theorem sign_hotel (ho : L.cons (1, L.o) = L.o) : signOf (hotelMove L e) = central (Bool × T) := by
  show lampOf (hotelMove L e) * switch (false, L.cons (1, L.o)) * (lampOf (hotelMove L e))⁻¹
    * (switch (false, L.cons (1, L.o)))⁻¹ = central (Bool × T)
  rw [notice_hotel L e ho, ← mul_assoc, mul_inv_cancel_right, mul_inv_cancel_right]

/-- The move `m` carries all the rooms together to room `1`. -/
theorem carry_hotel (p : Program) : hotelMove L e .m * hotelMove L e (.prog p)
    = roomOf (hotelMove L e) p * hotelMove L e .m := by
  have h1 : move (ofPerm (swp L 3)) * move (ofPerm (swp L 3)) = 1 := move_sq (ofPerm_sq (swp_sq L 3))
  have h2 : move (ofPerm (swapHalves T)) * move (ofPerm (swapHalves T)) = 1 := move_sq (ofPerm_sq swapHalves_sq)
  rw [room_hotel, ← run_copy L 3 (program L e p)]
  show move (ofPerm (swp L 3)) * move (ofPerm (swapHalves T)) * run (program L e p)
    = move (ofPerm (swp L 3)) * (move (ofPerm (swapHalves T)) * run (program L e p) * move (ofPerm (swapHalves T)))
      * move (ofPerm (swp L 3)) * (move (ofPerm (swp L 3)) * move (ofPerm (swapHalves T)))
  refine Eq.symm ?_
  calc move (ofPerm (swp L 3)) * (move (ofPerm (swapHalves T)) * run (program L e p) * move (ofPerm (swapHalves T)))
        * move (ofPerm (swp L 3)) * (move (ofPerm (swp L 3)) * move (ofPerm (swapHalves T)))
      = move (ofPerm (swp L 3)) * (move (ofPerm (swapHalves T)) * (run (program L e p) * (move (ofPerm (swapHalves T))
        * (move (ofPerm (swp L 3)) * move (ofPerm (swp L 3)) * move (ofPerm (swapHalves T)))))) := by
        simp only [mul_assoc]
    _ = move (ofPerm (swp L 3)) * move (ofPerm (swapHalves T)) * run (program L e p) := by
        rw [h1, one_mul, h2, mul_one, mul_assoc]

/-- **All seventy relations hold in the hotel.** -/
theorem relator_hotel (ho : L.cons (1, L.o) = L.o) (r : Rule) : relator (hotelMove L e) r = 1 := by
  cases r with
  | plusSq p =>
    show plusOf (hotelMove L e) p * plusOf (hotelMove L e) p = 1
    rw [plus_hotel, ← map_mul, ← map_mul, program_sq, map_one, map_one]
  | rooms p q =>
    refine mul_inv_eq_one.2 ?_
    rw [room_hotel, rest_hotel]
    exact ((part_comm L (fun k hk hk' => (show k % 2 = 1 ∧ k ≠ 1 ∧ k ≠ 3 from hk').2.2 (Set.mem_singleton_iff.1 hk))
      (program L e p) (program L e q)).map run).eq
  | roomX p =>
    refine mul_inv_eq_one.2 ?_
    rw [room_hotel]
    exact (part_comm_switch L (by decide : (1 : ℕ) ≠ 3) (program L e p)).eq
  | roomH p =>
    refine mul_inv_eq_one.2 ?_
    rw [room_hotel, lamp_hotel]
    refine ((part_comm L (fun k hk hk' => ?_) (program L e p) (job L e .f')).map run).eq
    have h1 := Set.mem_singleton_iff.1 hk
    have h2 := Set.mem_singleton_iff.1 hk'
    omega
  | hSq =>
    show lampOf (hotelMove L e) * lampOf (hotelMove L e) = 1
    rw [lamp_hotel, ← map_mul, ← map_mul, job_sq, map_one, map_one]
  | carry p => exact mul_inv_eq_one.2 (carry_hotel L e p)
  | signSq =>
    show signOf (hotelMove L e) * signOf (hotelMove L e) = 1
    rw [sign_hotel L e ho, central_mul_self]
  | sign l =>
    refine mul_inv_eq_one.2 ?_
    rw [sign_hotel L e ho]
    cases l with
    | prog p => exact (central_comm_move _).eq
    | x => exact (central_comm_switch _).eq
    | m => exact ((central_comm_move _).mul_right (central_comm_move _)).eq

end Hotel

/-! ### The group -/

/-- The seventy relations, as words in the free group. -/
abbrev relations : Set (FreeGroup Letter) := Set.range (relator FreeGroup.of)

/-- **The group,** with the eight letters of `Letter` and the seventy relations `relator r = 1`. -/
abbrev SilentGroup : Type := PresentedGroup relations

/-- The letters as elements of the group. -/
def letter (l : Letter) : SilentGroup := PresentedGroup.of l

theorem relator_letter (r : Rule) : relator letter r = 1 :=
  (map_relator FreeGroup.of (PresentedGroup.mk relations) r).symm.trans (PresentedGroup.one_of_mem ⟨r, rfl⟩)

theorem letter_mem (p : Program) : letter (.prog p) ∈ Subgroup.closure (Set.range fun p => letter (.prog p)) :=
  Subgroup.subset_closure ⟨p, rfl⟩

theorem step_mem : stepOf letter ∈ Subgroup.closure (Set.range fun p => letter (.prog p)) :=
  mul_mem (letter_mem (false, .f')) (letter_mem (false, .f))

theorem plus_mem : ∀ p, plusOf letter p ∈ Subgroup.closure (Set.range fun p => letter (.prog p))
  | (false, j) => letter_mem (true, j)
  | (true, j) => mul_mem (mul_mem (mul_mem (mul_mem (letter_mem (false, .w)) (letter_mem (false, .f)))
      (letter_mem (true, j))) (letter_mem (false, .f))) (letter_mem (false, .w))

/-- The word `c` commutes with all letters, so with everything. -/
theorem sign_comm (g : SilentGroup) : Commute (signOf letter) g := by
  have h : (⊤ : Subgroup SilentGroup) ≤ Subgroup.centralizer {signOf letter} := by
    rw [← PresentedGroup.closure_range_of relations, Subgroup.closure_le]
    rintro _ ⟨l, rfl⟩
    exact Subgroup.mem_centralizer_singleton_iff.2 (mul_inv_eq_one.1 (relator_letter (.sign l))).symm
  exact (Subgroup.mem_centralizer_singleton_iff.1 (h (Subgroup.mem_top g))).symm

theorem corr_mem (p : Program) : corrOf letter p ∈ Subgroup.closure (Set.range fun p => letter (.prog p)) :=
  mul_mem (mul_mem step_mem (plus_mem p)) (inv_mem step_mem)

/-- The group has a hotel with a lamp. -/
def lampHotel : LampHotel Program SilentGroup where
  s p := letter (.prog p)
  corr := corrOf letter
  τ := stepOf letter
  h := lampOf letter
  x := letter .x
  m := letter .m
  c := signOf letter
  corr_mem := corr_mem
  τ_mem := step_mem
  h_mem := mul_mem (letter_mem (true, .f')) (corr_mem (false, .f'))
  corr_sq p := Corridor.conj_sq (relator_letter (.plusSq p))
  room_comm p q := mul_inv_eq_one.1 (relator_letter (.rooms p q))
  room_comm_x p := mul_inv_eq_one.1 (relator_letter (.roomX p))
  room_comm_h p := mul_inv_eq_one.1 (relator_letter (.roomH p))
  h_sq := relator_letter .hSq
  notice := by
    rw [signOf]
    simp only [mul_assoc, inv_mul_cancel_left, inv_mul_cancel, mul_one]
  carry p := mul_inv_eq_one.1 (relator_letter (.carry p))
  c_sq := relator_letter .signSq
  c_comm := sign_comm

attribute [local instance] Eleven.decSeq

/-- **The word `c` is not `1`,** because it changes the sign in the hotel. -/
theorem sign_ne_one : signOf letter ≠ 1 := by
  have ho : words.cons (1, words.o) = words.o := Unseen.zero_lamp
  have e1 : (fun l => FreeGroup.lift (hotelMove words Nat.pairEquiv) (FreeGroup.of l)) = hotelMove words Nat.pairEquiv :=
    funext fun _ => FreeGroup.lift_apply_of
  have h : ∀ r ∈ relations, FreeGroup.lift (hotelMove words Nat.pairEquiv) r = 1 := by
    rintro _ ⟨r, rfl⟩
    rw [map_relator, e1]
    exact relator_hotel words Nat.pairEquiv ho r
  have e2 : (fun l => PresentedGroup.toGroup h (letter l)) = hotelMove words Nat.pairEquiv :=
    funext fun _ => PresentedGroup.toGroup.of h
  intro h1
  have h2 := map_signOf letter (PresentedGroup.toGroup h)
  rw [h1, map_one, e2, sign_hotel words Nat.pairEquiv ho] at h2
  exact central_ne_one h2.symm

instance silentGroup_countable : Countable SilentGroup := (PresentedGroup.mk_surjective _).countable

/-- **A finitely presented group that is not MF.**  It has eight letters and seventy relations.  It is not MF in the sense that one
sequence of unitary matrices sees all its elements (`Text.MF`), and not in the usual sense of Carrión, Dadarlat and Eckhardt. -/
theorem silentGroup_not_mf :
    Group.IsFinitelyPresented SilentGroup ∧ ¬ Text.MF SilentGroup ∧ ¬ IsCDEOperatorMF SilentGroup := by
  have h : ¬ Text.MF SilentGroup := lampHotel.not_mf ⟨(false, .f)⟩ sign_ne_one
  exact ⟨inferInstance, h, fun h' => h (Text.MF.of_isCDEOperatorMF h')⟩

end

end GroupApproximation.TwoTapes.Silent
