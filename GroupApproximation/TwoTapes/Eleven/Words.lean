import GroupApproximation.TwoTapes.Eleven.Moves

/-!
# The hotel with a room for every integer

Here the words are the infinite sequences `t` of integers.  For an integer `k`, `push k t` is the sequence `k t`.  There is
one lamp for every sequence `t`, written `(false, t)`, and one more lamp `*t`, written `(true, t)`.  Room `k` consists of
the lamps `k t`, and room `*` of the lamps `*t`.

`num` numbers the integers, and `words` puts the integer with a given number in front of a sequence.  The group of the
eleven moves is `PaperGroup e`, which is `hotelGroup words e`.  The rest of the file says what the eleven moves do, without numbers:

| move | what it does | theorem |
|---|---|---|
| `z` | nothing moves, every lit lamp in `T` flips the sign | `z_spec` |
| `f` | `k t` goes to `(-1 - k) t` | `f_push` |
| `f'` | `k t` goes to `(-k) t` | `f'_push` |
| `ι` | `k l t` and `β(k, l) t` change places, for `k, l ≥ 0`; other lamps stay | `ι_deep`, `ι_flat`, `ι_other` |
| `s_+` | `s` in every room `k ≥ 0`, and nothing in the rooms `k < 0` | `plus_nonneg`, `plus_neg` |
| `σ` | `*t` and `t` change places | `σ_spec` |
| `p₀` | `*t` and `0 t` change places; other lamps stay | `p_star`, `p_room`, `p_other` |
| `x` | switches the lamp `*000…` | `x_spec` |

Here `β(k, l) = -1 - e(k, l)`.  Every bijection from the pairs of integers `k, l ≥ 0` to the negative integers has this
form, for one bijection `e : ℕ × ℕ ≃ ℕ`.  (The text uses the letter `e` for the program `f' f`, which is something else.)

A program `b` is given by `b.perm`, how it rearranges the lamps, and by `b.sgn`, which is `-1` at the lamps that count.
`move_apply` in `Lamps/Signed.lean` says what the move `move b` does with a state: the lit lamps are carried along by
`b.perm`, and each lit lamp multiplies the sign of the state by its `b.sgn`.
-/

namespace GroupApproximation.TwoTapes.Eleven

open Equiv Lamps Lamps.SPerm Lamps.Letters Thirteen

/-- The sequence `k t`: first the integer `k`, then the sequence `t`. -/
def push (k : ℤ) (t : ℕ → ℤ) : ℕ → ℤ
  | 0 => k
  | n + 1 => t n

/-- Every sequence has a first integer, and then goes on. -/
def pushEquiv : ℤ × (ℕ → ℤ) ≃ (ℕ → ℤ) where
  toFun q := push q.1 q.2
  invFun t := (t 0, fun n => t (n + 1))
  left_inv _ := rfl
  right_inv t := funext fun n => by
    cases n with
    | zero => rfl
    | succ n => rfl

/-- The integer with the number `m`: the integers `0, 1, 2, …` have the numbers `1, 3, 5, …`, and `-1, -2, -3, …` have the
numbers `0, 2, 4, …`. -/
def num : ℕ ≃ ℤ where
  toFun m := if m % 2 = 1 then ((m / 2 : ℕ) : ℤ) else -1 - ((m / 2 : ℕ) : ℤ)
  invFun k := if 0 ≤ k then 2 * k.toNat + 1 else 2 * (-1 - k).toNat
  left_inv m := by dsimp only; split_ifs <;> omega
  right_inv k := by dsimp only; split_ifs <;> omega

theorem num_odd (i : ℕ) : num (2 * i + 1) = (i : ℤ) := by
  show (if (2 * i + 1) % 2 = 1 then (((2 * i + 1) / 2 : ℕ) : ℤ) else -1 - (((2 * i + 1) / 2 : ℕ) : ℤ)) = (i : ℤ)
  split_ifs <;> omega

theorem num_even (i : ℕ) : num (2 * i) = -1 - (i : ℤ) := by
  show (if (2 * i) % 2 = 1 then (((2 * i) / 2 : ℕ) : ℤ) else -1 - (((2 * i) / 2 : ℕ) : ℤ)) = -1 - (i : ℤ)
  split_ifs <;> omega

/-- The infinite sequences of integers, and the sequence `0, 0, 0, …`. -/
def words : Letters (ℕ → ℤ) := ⟨(num.prodCongr (Equiv.refl (ℕ → ℤ))).trans pushEquiv, fun _ => 0⟩

theorem words_cons (m : ℕ) (t : ℕ → ℤ) : words.cons (m, t) = push (num m) t := rfl

theorem push_nonneg (i : ℕ) (t : ℕ → ℤ) : push (i : ℤ) t = words.cons (2 * i + 1, t) := by
  rw [words_cons, num_odd]

theorem push_neg (i : ℕ) (t : ℕ → ℤ) : push (-1 - (i : ℤ)) t = words.cons (2 * i, t) := by
  rw [words_cons, num_even]

theorem int_cases (k : ℤ) : (∃ i : ℕ, k = (i : ℤ)) ∨ ∃ i : ℕ, k = -1 - (i : ℤ) := by
  rcases le_or_gt 0 k with h | h
  · exact Or.inl ⟨k.toNat, by omega⟩
  · exact Or.inr ⟨(-1 - k).toNat, by omega⟩

variable (e : ℕ × ℕ ≃ ℕ)

/-! ### The programs `z`, `f`, `f'` and `ι` -/

/-- The check `z` moves no lamp, and every lit lamp in `T` flips the sign. -/
theorem z_spec (t : ℕ → ℤ) : (four words e .z).perm t = t ∧ (four words e .z).sgn t = -1 := ⟨rfl, rfl⟩

/-- `f` exchanges the rooms `k` and `-1 - k`. -/
theorem f_push (k : ℤ) (t : ℕ → ℤ) : (four words e .f).perm (push k t) = push (-1 - k) t := by
  show words.letter stepEven (push k t) = push (-1 - k) t
  rcases int_cases k with ⟨i, rfl⟩ | ⟨i, rfl⟩
  · rw [push_nonneg, letter_cons, stepEven_odd, push_neg]
  · have h : -1 - (-1 - (i : ℤ)) = (i : ℤ) := by omega
    rw [h, push_neg, letter_cons, stepEven_even, push_nonneg]

/-- `f'` exchanges the rooms `k` and `-k`. -/
theorem f'_push (k : ℤ) (t : ℕ → ℤ) : (four words e .f').perm (push k t) = push (-k) t := by
  show words.letter turn (push k t) = push (-k) t
  rcases int_cases k with ⟨i, rfl⟩ | ⟨i, rfl⟩
  · rcases Nat.eq_zero_or_pos i with rfl | hi
    · have h : turn (2 * 0 + 1) = 2 * 0 + 1 := rfl
      have h' : -((0 : ℕ) : ℤ) = ((0 : ℕ) : ℤ) := by omega
      rw [h', push_nonneg, letter_cons, h]
    · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      have h : turn (2 * (j + 1) + 1) = 2 * j := by
        show (if 2 * (j + 1) + 1 = 1 then 1 else if (2 * (j + 1) + 1) % 2 = 0 then 2 * (j + 1) + 1 + 3
          else 2 * (j + 1) + 1 - 3) = 2 * j
        split_ifs <;> omega
      have h' : -((j + 1 : ℕ) : ℤ) = -1 - (j : ℤ) := by omega
      rw [h', push_nonneg, letter_cons, h, push_neg]
  · have h : -(-1 - (i : ℤ)) = ((i + 1 : ℕ) : ℤ) := by omega
    have h' : 2 * i + 3 = 2 * (i + 1) + 1 := by omega
    rw [h, push_neg, letter_cons, turn_even, h', push_nonneg]

/-- `f`, `f'` and `ι` do not touch the sign. -/
theorem sgn_eq_one (t : ℕ → ℤ) :
    (four words e .f).sgn t = 1 ∧ (four words e .f').sgn t = 1 ∧ (four words e .ι).sgn t = 1 := ⟨rfl, rfl, rfl⟩

/-- For `k, l ≥ 0`, `ι` carries the lamp `k l t` to the lamp `β(k, l) t`. -/
theorem ι_deep (k l : ℕ) (t : ℕ → ℤ) :
    (four words e .ι).perm (push k (push l t)) = push (-1 - (e (k, l) : ℤ)) t := by
  show iota words e (push k (push l t)) = push (-1 - (e (k, l) : ℤ)) t
  rw [push_nonneg k, push_nonneg l, iota_deep, push_neg]

/-- For `k, l ≥ 0`, `ι` carries the lamp `β(k, l) t` to the lamp `k l t`. -/
theorem ι_flat (k l : ℕ) (t : ℕ → ℤ) :
    (four words e .ι).perm (push (-1 - (e (k, l) : ℤ)) t) = push k (push l t) := by
  show iota words e (push (-1 - (e (k, l) : ℤ)) t) = push k (push l t)
  have h := iota_flat words e (e (k, l)) t
  rw [symm_apply_apply] at h
  rw [push_nonneg k, push_nonneg l, push_neg]
  exact h

/-- `ι` leaves the lamp `k l t` alone if `k ≥ 0` and `l < 0`. -/
theorem ι_other (k : ℕ) {l : ℤ} (hl : l < 0) (t : ℕ → ℤ) :
    (four words e .ι).perm (push k (push l t)) = push k (push l t) := by
  obtain ⟨j, rfl⟩ : ∃ j : ℕ, l = -1 - (j : ℤ) := ⟨(-1 - l).toNat, by omega⟩
  show iota words e (push k (push (-1 - (j : ℤ)) t)) = push k (push (-1 - (j : ℤ)) t)
  rw [push_nonneg k, push_neg j, iota_other]

/-! ### The programs `s_+` -/

/-- `s_+` runs `s` in every room `k ≥ 0`. -/
theorem plus_nonneg (q : Four) {k : ℤ} (hk : 0 ≤ k) (t : ℕ → ℤ) :
    (eight words e (true, q)).perm (push k t) = push k ((four words e q).perm t) ∧
      (eight words e (true, q)).sgn (push k t) = (four words e q).sgn t := by
  obtain ⟨i, rfl⟩ := Int.eq_ofNat_of_zero_le hk
  rw [push_nonneg, push_nonneg]
  exact ⟨words.part_perm_of_mem (odd_mem_evens i) _ t, words.part_sgn_of_mem (odd_mem_evens i) _ t⟩

/-- `s_+` does nothing in the rooms `k < 0`. -/
theorem plus_neg (q : Four) {k : ℤ} (hk : k < 0) (t : ℕ → ℤ) :
    (eight words e (true, q)).perm (push k t) = push k t ∧ (eight words e (true, q)).sgn (push k t) = 1 := by
  obtain ⟨i, rfl⟩ : ∃ i : ℕ, k = -1 - (i : ℤ) := ⟨(-1 - k).toNat, by omega⟩
  rw [push_neg]
  exact ⟨words.part_perm_of_notMem (even_notMem_evens i) _ t, words.part_sgn_of_notMem (even_notMem_evens i) _ t⟩

/-! ### The moves `σ`, `p₀` and `x` -/

/-- `σ` exchanges the lamps `*t` and `t`. -/
theorem σ_spec (t : ℕ → ℤ) :
    swapHalves (ℕ → ℤ) (true, t) = (false, t) ∧ swapHalves (ℕ → ℤ) (false, t) = (true, t) := ⟨rfl, rfl⟩

/-- `p_k` carries the lamp `*t` to the lamp `k t`. -/
theorem p_star (k : ℕ) (t : ℕ → ℤ) : swp words (2 * k + 1) (true, t) = (false, push k t) := by
  rw [push_nonneg, swp_zero]

/-- `p_k` carries the lamp `k t` to the lamp `*t`. -/
theorem p_room (k : ℕ) (t : ℕ → ℤ) : swp words (2 * k + 1) (false, push k t) = (true, t) := by
  rw [push_nonneg, swp_same]

/-- `p_k` leaves the lamps in the other rooms alone. -/
theorem p_other (k : ℕ) {l : ℤ} (hl : l ≠ k) (t : ℕ → ℤ) :
    swp words (2 * k + 1) (false, push l t) = (false, push l t) := by
  rcases int_cases l with ⟨i, rfl⟩ | ⟨i, rfl⟩
  · have h : 2 * i + 1 ≠ 2 * k + 1 := by omega
    rw [push_nonneg, swp_other words h]
  · have h : 2 * i ≠ 2 * k + 1 := by omega
    rw [push_neg, swp_other words h]

noncomputable section

/-- Whether two sequences are equal is decided by the law of excluded middle. -/
local instance decSeq : DecidableEq (ℕ → ℤ) := Classical.decEq _

/-- The eleven moves in the order of the table: programs, `σ`, `p₀`, `x`.  A program `b` permutes the states by
`move (side false b)`: it works on the lamps `t`, and it leaves the lamps `*t` alone. -/
theorem eleven_spec :
    (∀ q, eleven words e (.inl q) = move (side false (eight words e q))) ∧
      eleven words e (.inr .σ) = move (ofPerm (swapHalves (ℕ → ℤ))) ∧
      eleven words e (.inr .p) = move (ofPerm (swp words (2 * 0 + 1))) ∧
      eleven words e (.inr .x) = switch (true, fun _ => 0) := ⟨fun _ => rfl, rfl, rfl, rfl⟩

/-- `x` switches the lamp `*000…` on or off: it is lit afterwards if and only if it was not lit before.  Other lamps and the
sign stay. -/
theorem x_spec (F : State (Bool × (ℕ → ℤ))) (a : Bool × (ℕ → ℤ)) :
    (a ∈ (eleven words e (.inr .x) F).1 ↔ (a ∈ F.1 ↔ a ≠ (true, fun _ => 0))) ∧
      (eleven words e (.inr .x) F).2 = F.2 := by
  refine ⟨?_, rfl⟩
  show a ∈ symmDiff F.1 {(true, fun _ => 0)} ↔ _
  rw [Finset.mem_symmDiff, Finset.mem_singleton]
  tauto

/-! ### The group of the paper -/

/-- **The group `G` of the paper:** all products of the eleven moves. -/
abbrev PaperGroup : Type := hotelGroup words e

/-- It satisfies all conditions that the proof uses. -/
def paperHotel : Hotel (Bool × Four) (PaperGroup e) := hotel words e

theorem paperHotel_c_ne_one : (paperHotel e).c ≠ 1 := hotel_c_ne_one words e

/-- `G` is generated by eleven elements, each of which undoes itself: the eleven moves. -/
theorem exists_eleven : ∃ m : Fin 11 → PaperGroup e, (∀ i, m i * m i = 1) ∧ Subgroup.closure (Set.range m) = ⊤ := by
  refine ⟨hotelMove words e ∘ (Fintype.equivFinOfCardEq card_eleven).symm, fun i => hotelMove_sq words e _, ?_⟩
  rw [(Fintype.equivFinOfCardEq card_eleven).symm.surjective.range_comp (hotelMove words e)]
  exact closure_hotelMove words e

end

end GroupApproximation.TwoTapes.Eleven
