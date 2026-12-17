import GroupApproximation.TwoTapes.Eleven.Moves
import GroupApproximation.TwoTapes.Unseen.Statement

/-!
# The group of the ten moves

This is the hotel of the paper.  It has a room for every integer `k`, and one more room `*`.  A lamp is a pair: `(false, t)`
is the lamp `t`, and `(true, t)` is the lamp `*t`.  So the rooms `k` together are the set `T` of all words `t`, and room `*` is
as large as all of them together.

The integers are numbered: room `k ≥ 0` has the number `2 k + 1`, and room `-1 - k < 0` has the number `2 k`.  So `evens` is
the set of the rooms `k ≥ 0`, and room `0` has the number `1`.  In `Words.lean` the words are the infinite sequences of
integers.

* `seven`: the set `S` of the programs `f`, `f'`, `ι`, `f_+`, `f'_+`, `ι_+` and `z_+`;
* `progs`: the group `A` of all products of elements of `S`;
* `room_mem`, `z₀_mem`: with a program, `A` contains its copy in any one room, and `A` contains the check of room `0`;
* `plus_mem`, `plusWord`: `A` contains `s_+` for every `s` in `S`, and `s_+` is a product of at most five elements of `S`;
* `ten`: the ten moves, that is, `S` and `σ`, `p₀`, `x`; `hotelGroup` is the group of all their products;
* `rules`: in this group the rules (1) to (4) of the structure `Rules` hold;
* `rooms`: for every `n` it has `n` rooms with copies, where every `s_+` is a product of at most five elements of `S`.

The bijection `β` from the pairs of integers `k, l ≥ 0` to the negative integers is given by a bijection `e : ℕ × ℕ ≃ ℕ`, by
`β(k, l) = -1 - e(k, l)`.
-/

namespace GroupApproximation.TwoTapes.Unseen

open Equiv Lamps Lamps.SPerm Lamps.Letters Thirteen
open Eleven (Four four eight turn shift_odd image_shift stepEven_odd swp_letter)

variable {T : Type*} (L : Letters T) (e : ℕ × ℕ ≃ ℕ)

/-! ### Programs in some of the rooms -/

/-- What runs in some rooms and what runs in other rooms commute. -/
theorem part_comm {P Q : Set ℕ} (h : ∀ k, k ∈ P → k ∉ Q) (a b : SPerm T) : Commute (L.part P a) (L.part Q b) := by
  have h1 : Commute (only P a) (only Q b) := funext fun k => by
    show only P a k * only Q b k = only Q b k * only P a k
    by_cases hk : k ∈ P
    · rw [only_of_notMem (h k hk), mul_one, one_mul]
    · rw [only_of_notMem hk, mul_one, one_mul]
  exact h1.map L.fan

/-- If `b` has square `1`, then running `b` in all rooms of `Q` and once more in room `k` of `Q` does nothing in room `k`. -/
theorem part_comm_rest {Q : Set ℕ} {k : ℕ} (hk : k ∈ Q) (a : SPerm T) {b : SPerm T} (hb : b * b = 1) :
    Commute (L.part {k} a) (L.part Q b * L.part {k} b) := by
  have h1 : Commute (only {k} a) (only Q b * only {k} b) := funext fun i => by
    show only {k} a i * (only Q b i * only {k} b i) = only Q b i * only {k} b i * only {k} a i
    by_cases hi : i ∈ ({k} : Set ℕ)
    · have hi' : i ∈ Q := by rwa [Set.mem_singleton_iff.1 hi]
      rw [only_of_mem hi', only_of_mem hi b, hb, mul_one, one_mul]
    · rw [only_of_notMem hi, only_of_notMem hi, one_mul, mul_one, mul_one]
  have h2 := h1.map L.fan
  rw [map_mul] at h2
  exact h2

/-! ### The seven programs -/

/-- Names for the elements of `S`. -/
inductive Seven
  | f | f' | ι | fPlus | f'Plus | ιPlus | zPlus
  deriving Fintype, DecidableEq

/-- Four programs `b` and their `b_+` have names in `Eleven/Moves.lean`; `S` has all of these eight programs but `z`. -/
def Seven.name : Seven → Bool × Four
  | .f => (false, .f)
  | .f' => (false, .f')
  | .ι => (false, .ι)
  | .fPlus => (true, .f)
  | .f'Plus => (true, .f')
  | .ιPlus => (true, .ι)
  | .zPlus => (true, .z)

/-- **The set `S`:** the reflections `f` and `f'` of the rooms, `ι`, and the programs that run `f`, `f'`, `ι` and the check
`z` in all rooms `k ≥ 0` at once. -/
noncomputable def seven (i : Seven) : SPerm T := eight L e i.name

theorem seven_sq (i : Seven) : seven L e i * seven L e i = 1 := Eleven.eight_sq L e i.name

/-- The group `A` of all products of elements of `S`. -/
def progs : Subgroup (SPerm T) := Subgroup.closure (Set.range (seven L e))

theorem seven_mem (i : Seven) : seven L e i ∈ progs L e := Subgroup.subset_closure ⟨i, rfl⟩

theorem f_mem : ofPerm (L.letter stepEven) ∈ progs L e := seven_mem L e .f
theorem f'_mem : ofPerm (L.letter turn) ∈ progs L e := seven_mem L e .f'
theorem iota_mem : ofPerm (iota L e) ∈ progs L e := seven_mem L e .ι

/-- `b_+` is in `S` for `b = z`, `f`, `f'` and `ι`. -/
theorem four_plus_mem : ∀ b : Four, L.part evens (four L e b) ∈ progs L e
  | .z => seven_mem L e .zPlus
  | .f => seven_mem L e .fPlus
  | .f' => seven_mem L e .f'Plus
  | .ι => seven_mem L e .ιPlus

/-! ### `A` contains all copies -/

/-- `b_-`, which runs `b` in all rooms `k < 0`, is `f b_+ f`. -/
theorem part_minus (a : SPerm T) : L.part odds a = four L e .f * L.part evens a * four L e .f := by
  have h1 := L.letter_part stepEven odds a
  rw [image_stepEven] at h1
  have h2 := Eleven.four_sq L e .f
  change four L e .f * L.part odds a = L.part evens a * four L e .f at h1
  rw [mul_assoc, ← h1, ← mul_assoc, h2, one_mul]

/-- `(b_+)_+ = ι f b_+ f ι`. -/
theorem part_plus_plus (a : SPerm T) : L.part evens (L.part evens a)
    = four L e .ι * (four L e .f * L.part evens a * four L e .f) * four L e .ι := by
  have h1 := iota_part L e a
  have h2 := Eleven.four_sq L e .ι
  change four L e .ι * L.part evens (L.part evens a) = L.part odds a * four L e .ι at h1
  rw [← part_minus L e a, mul_assoc, ← h1, ← mul_assoc, h2, one_mul]

/-- The factors of `s_+`: one of them if `s` is `f`, `f'` or `ι`, and five if `s = b_+`. -/
def plusWord : Seven → List Seven
  | .f => [.fPlus]
  | .f' => [.f'Plus]
  | .ι => [.ιPlus]
  | .fPlus => [.ι, .f, .fPlus, .f, .ι]
  | .f'Plus => [.ι, .f, .f'Plus, .f, .ι]
  | .ιPlus => [.ι, .f, .ιPlus, .f, .ι]
  | .zPlus => [.ι, .f, .zPlus, .f, .ι]

theorem plusWord_length (i : Seven) : (plusWord i).length ≤ 5 := by cases i <;> decide

/-- The product of these factors is `s_+`. -/
theorem plusWord_prod (i : Seven) : ((plusWord i).map (seven L e)).prod = L.part evens (seven L e i) := by
  have h : ∀ b : Four, four L e .ι * (four L e .f * (L.part evens (four L e b) * (four L e .f * four L e .ι)))
      = L.part evens (L.part evens (four L e b)) := fun b => by
    rw [part_plus_plus L e]
    simp only [mul_assoc]
  cases i <;> simp only [plusWord, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  · rfl
  · rfl
  · rfl
  · exact h .f
  · exact h .f'
  · exact h .ι
  · exact h .z

/-- `A` contains `s_+` for every `s` in `S`. -/
theorem plus_mem (i : Seven) : L.part evens (seven L e i) ∈ progs L e := by
  rw [← plusWord_prod]
  refine Subgroup.list_prod_mem _ fun x hx => ?_
  obtain ⟨j, _, rfl⟩ := List.mem_map.1 hx
  exact seven_mem L e j

/-- Products of the two reflections carry room `0`, which has the number `1`, to every other room. -/
theorem reach (m : ℕ) : ∃ π : Perm ℕ, ofPerm (L.letter π) ∈ progs L e ∧ π 1 = m := by
  have h : ∀ i, ∃ π : Perm ℕ, ofPerm (L.letter π) ∈ progs L e ∧ π 1 = 2 * i + 1 := by
    intro i
    induction i with
    | zero =>
      refine ⟨1, ?_, rfl⟩
      rw [letter_one, map_one]
      exact one_mem _
    | succ i ih =>
      obtain ⟨π, h1, h2⟩ := ih
      refine ⟨turn * stepEven * π, letter_mul_mem (letter_mul_mem (f'_mem L e) (f_mem L e)) h1, ?_⟩
      have h3 : (turn * stepEven * π) 1 = 2 * i + 3 := by rw [Perm.mul_apply, h2, shift_odd]
      omega
  obtain ⟨i, rfl | rfl⟩ := Nat.even_or_odd' m
  · obtain ⟨π, h1, h2⟩ := h i
    refine ⟨stepEven * π, letter_mul_mem (f_mem L e) h1, ?_⟩
    rw [Perm.mul_apply, h2, stepEven_odd]
  · exact h i

/-- If `A` contains `b_+`, then also the copy `b_k` in any one room. -/
theorem single_mem {g : SPerm T} (h : L.part evens g ∈ progs L e) (k : ℕ) : L.part {k} g ∈ progs L e := by
  -- the rooms `1, 2, 3, …`
  have h1 : L.part evens' g ∈ progs L e := by
    have h2 := L.letter_part (turn * stepEven) evens g
    rw [image_shift] at h2
    exact mem_of_conj (letter_mul_mem (f'_mem L e) (f_mem L e)) h h2
  -- room `0`
  have h3 : L.part {1} g ∈ progs L e := by
    have h4 := part_mul_part (L := L) (P := {1}) (Q := evens') (fun k hk hk' =>
      (show k % 2 = 1 ∧ k ≠ 1 from hk').2 hk) g
    rw [first_union_evens'] at h4
    have h5 : L.part {1} g = L.part evens g * (L.part evens' g)⁻¹ := by rw [← h4, mul_inv_cancel_right]
    rw [h5]
    exact mul_mem h (inv_mem h1)
  -- any other room
  obtain ⟨π, h6, h7⟩ := reach L e k
  have h8 := L.letter_part π {1} g
  rw [Set.image_singleton, h7] at h8
  exact mem_of_conj h6 h3 h8

/-- With a program, `A` contains its copy in any one room. -/
theorem room_mem (k : ℕ) {a : SPerm T} (ha : a ∈ progs L e) : L.part {k} a ∈ progs L e := by
  have h : progs L e ≤ (progs L e).comap (L.part {k}) := by
    refine (Subgroup.closure_le _).2 ?_
    rintro _ ⟨i, rfl⟩
    exact single_mem L e (plus_mem L e i) k
  exact h ha

/-- `A` contains the check of room `0`. -/
theorem z₀_mem : L.part {1} (neg T) ∈ progs L e := single_mem L e (four_plus_mem L e .z) 1

/-! ### The ten moves -/

variable [DecidableEq T]

/-- **The ten moves:** the seven programs in `S`, and `σ`, `p₀` and `x`.  The switch `x` is for the lamp `0 o` in room `0`,
which is the lamp `000…` if `o = 000…`. -/
noncomputable def ten : Seven ⊕ Extra → Perm (State (Bool × T))
  | .inl i => run (seven L e i)
  | .inr .σ => move (ofPerm (swapHalves T))
  | .inr .p => move (ofPerm (swp L 1))
  | .inr .x => switch (false, L.cons (1, L.o))

theorem card_ten : Fintype.card (Seven ⊕ Extra) = 10 := rfl

/-- Each of the ten moves undoes itself. -/
theorem ten_sq : ∀ i, ten L e i * ten L e i = 1
  | .inl i => by
    show run (seven L e i) * run (seven L e i) = 1
    rw [← map_mul, seven_sq, map_one]
  | .inr .σ => move_sq (ofPerm_sq swapHalves_sq)
  | .inr .p => move_sq (ofPerm_sq (swp_sq L 1))
  | .inr .x => switch_mul_self _

/-- **The group `G`:** all products of the ten moves. -/
def hotelGroup : Subgroup (Perm (State (Bool × T))) := Subgroup.closure (Set.range (ten L e))

theorem ten_mem (i : Seven ⊕ Extra) : ten L e i ∈ hotelGroup L e := Subgroup.subset_closure ⟨i, rfl⟩

theorem σ_mem : move (ofPerm (swapHalves T)) ∈ hotelGroup L e := ten_mem L e (.inr .σ)
theorem x_mem : switch (false, L.cons (1, L.o)) ∈ hotelGroup L e := ten_mem L e (.inr .x)

theorem run_mem {a : SPerm T} (ha : a ∈ progs L e) : run a ∈ hotelGroup L e := by
  have h : progs L e ≤ (hotelGroup L e).comap run := by
    refine (Subgroup.closure_le _).2 ?_
    rintro _ ⟨i, rfl⟩
    exact ten_mem L e (.inl i)
  exact h ha

/-- `G` contains the swaps `p_k` for all rooms `k`. -/
theorem swp_mem (m : ℕ) : move (ofPerm (swp L m)) ∈ hotelGroup L e := by
  obtain ⟨π, h1, h2⟩ := reach L e m
  have h3 := swp_letter L π 1
  rw [h2] at h3
  have h4 : run (ofPerm (L.letter π)) * move (ofPerm (swp L 1))
      = move (ofPerm (swp L m)) * run (ofPerm (L.letter π)) := by
    rw [run_apply, ← map_mul, ← map_mul, h3]
  have h5 : move (ofPerm (swp L m)) = run (ofPerm (L.letter π)) * move (ofPerm (swp L 1))
      * (run (ofPerm (L.letter π)))⁻¹ := by rw [h4, mul_inv_cancel_right]
  rw [h5]
  exact mul_mem (mul_mem (run_mem L e h1) (ten_mem L e (.inr .p))) (inv_mem (run_mem L e h1))

/-- **The switch is noticed:** `z₀ x = c x z₀`. -/
theorem check_room : run (L.part {1} (neg T)) * switch (false, L.cons (1, L.o))
    = central (Bool × T) * (switch (false, L.cons (1, L.o)) * run (L.part {1} (neg T))) := by
  have h1 : (side false (L.part {1} (neg T))).sgn (false, L.cons (1, L.o)) = -1 := by
    rw [side_sgn_self, L.part_sgn_of_mem (Set.mem_singleton 1), neg_sgn]
  have h2 : (side false (L.part {1} (neg T))).perm (false, L.cons (1, L.o)) = (false, L.cons (1, L.o)) := by
    rw [side_perm_self, L.part_perm_of_mem (Set.mem_singleton 1), neg_perm, Perm.one_apply]
  have h3 := move_switch_of_neg h1
  rw [h2] at h3
  exact h3

theorem c_mem : central (Bool × T) ∈ hotelGroup L e := by
  have h1 := run_mem L e (z₀_mem L e)
  have h2 : central (Bool × T) = run (L.part {1} (neg T)) * switch (false, L.cons (1, L.o))
      * (switch (false, L.cons (1, L.o)) * run (L.part {1} (neg T)))⁻¹ := by rw [check_room, mul_inv_cancel_right]
  rw [h2]
  exact mul_mem (mul_mem h1 (x_mem L e)) (inv_mem (mul_mem (x_mem L e) h1))

/-- `c` commutes with everything in `G`. -/
theorem c_central {g : Perm (State (Bool × T))} (hg : g ∈ hotelGroup L e) :
    central (Bool × T) * g = g * central (Bool × T) := by
  have h : hotelGroup L e ≤ Subgroup.centralizer {central (Bool × T)} := by
    refine (Subgroup.closure_le _).2 ?_
    rintro _ ⟨i, rfl⟩
    refine Subgroup.mem_centralizer_singleton_iff.2 ?_
    match i with
    | .inl i => exact (central_comm_move (side false (seven L e i))).eq.symm
    | .inr .σ => exact (central_comm_move (ofPerm (swapHalves T))).eq.symm
    | .inr .p => exact (central_comm_move (ofPerm (swp L 1))).eq.symm
    | .inr .x => exact (central_comm_switch (false, L.cons (1, L.o))).eq.symm
  exact (Subgroup.mem_centralizer_singleton_iff.1 (h hg)).symm

/-- What does not run in room `0` commutes with the switch. -/
theorem part_comm_switch {k : ℕ} (hk : 1 ≠ k) (a : SPerm T) :
    Commute (run (L.part {k} a)) (switch (false, L.cons (1, L.o))) := by
  have h : 1 ∉ ({k} : Set ℕ) := fun h' => hk (Set.mem_singleton_iff.1 h')
  exact move_comm_switch (by rw [side_sgn_self, L.part_sgn_of_notMem h])
    (by rw [side_perm_self, L.part_perm_of_notMem h])

/-! ### The rules -/

section Group

variable {T : Type} [DecidableEq T] (L : Letters T) (e : ℕ × ℕ ≃ ℕ)

/-- The move made by a program in `A`, as an element of `G`. -/
def inG (a : SPerm T) (ha : a ∈ progs L e) : hotelGroup L e := ⟨run a, run_mem L e ha⟩

/-- The elements of `S`, as elements of `G`. -/
noncomputable def prog (i : Seven) : hotelGroup L e := inG L e (seven L e i) (seven_mem L e i)

/-- `σ`, as an element of `G`. -/
def sig : hotelGroup L e := ⟨move (ofPerm (swapHalves T)), σ_mem L e⟩

/-- The swap of room `*` with the room that has the number `k`, as an element of `G`. -/
noncomputable def pg (k : ℕ) : hotelGroup L e := ⟨move (ofPerm (swp L k)), swp_mem L e k⟩

/-- `x`, as an element of `G`. -/
def xg : hotelGroup L e := ⟨switch (false, L.cons (1, L.o)), x_mem L e⟩

/-- The check `z₀` of room `0`, as an element of `G`. -/
noncomputable def zg : hotelGroup L e := inG L e (L.part {1} (neg T)) (z₀_mem L e)

/-- `c`, as an element of `G`. -/
def cg : hotelGroup L e := ⟨central (Bool × T), c_mem L e⟩

/-- Two elements of `G` commute if the moves commute. -/
theorem commute_of_coe {a b : hotelGroup L e}
    (h : (a : Perm (State (Bool × T))) * (b : Perm (State (Bool × T)))
      = (b : Perm (State (Bool × T))) * (a : Perm (State (Bool × T)))) : Commute a b := by
  unfold Commute SemiconjBy
  exact Subtype.ext h

theorem inG_commute {a b : SPerm T} (ha : a ∈ progs L e) (hb : b ∈ progs L e) (h : Commute a b) :
    Commute (inG L e a ha) (inG L e b hb) := commute_of_coe L e (h.map run).eq

theorem inG_mul {a b : SPerm T} (ha : a ∈ progs L e) (hb : b ∈ progs L e) :
    inG L e a ha * inG L e b hb = inG L e (a * b) (mul_mem ha hb) := Subtype.ext (map_mul run a b).symm

theorem inG_sq {a : SPerm T} (ha : a ∈ progs L e) (h : a * a = 1) : inG L e a ha * inG L e a ha = 1 :=
  Subtype.ext (by
    show run a * run a = 1
    rw [← map_mul, h, map_one])

/-- The copy of a program: `b_k = p_k σ b σ p_k`. -/
theorem copyBy_inG (k : ℕ) {a : SPerm T} (ha : a ∈ progs L e) :
    copyBy (sig L e) (pg L e k) (inG L e a ha) = inG L e (L.part {k} a) (room_mem L e k ha) :=
  Subtype.ext (run_copy L k a)

theorem prod_prog (w : List Seven) : ((((w.map (prog L e)).prod : hotelGroup L e)) : Perm (State (Bool × T)))
    = run ((w.map (seven L e)).prod) := by
  induction w with
  | nil => exact (map_one (run (T := T))).symm
  | cons i w ih =>
    refine Eq.trans ?_ (map_mul run (seven L e i) ((w.map (seven L e)).prod)).symm
    exact congrArg (fun y => run (seven L e i) * y) ih

/-- The elements of the group generated by `S` are the moves made by the programs in `A`. -/
theorem inG_mem {a : SPerm T} (ha : a ∈ progs L e) : inG L e a ha ∈ Subgroup.closure (Set.range (prog L e)) := by
  have h : progs L e ≤ ((Subgroup.closure (Set.range (prog L e))).map (hotelGroup L e).subtype).comap run := by
    refine (Subgroup.closure_le _).2 ?_
    rintro _ ⟨i, rfl⟩
    exact Subgroup.mem_map.2 ⟨prog L e i, Subgroup.subset_closure ⟨i, rfl⟩, rfl⟩
  obtain ⟨g, hg, hga⟩ := Subgroup.mem_map.1 (h ha)
  have h2 : g = inG L e a ha := Subtype.ext hga
  rwa [h2] at hg

theorem exists_inG {g : hotelGroup L e} (hg : g ∈ Subgroup.closure (Set.range (prog L e))) :
    ∃ (a : SPerm T) (ha : a ∈ progs L e), g = inG L e a ha := by
  have h : Subgroup.closure (Set.range (prog L e)) ≤ ((progs L e).map run).comap (hotelGroup L e).subtype := by
    refine (Subgroup.closure_le _).2 ?_
    rintro _ ⟨i, rfl⟩
    exact Subgroup.mem_map.2 ⟨seven L e i, seven_mem L e i, rfl⟩
  obtain ⟨a, ha, hga⟩ := Subgroup.mem_map.1 (h hg)
  exact ⟨a, ha, Subtype.ext hga.symm⟩

/-- `p_j` commutes with what runs in one other room. -/
theorem pg_comm {j k : ℕ} (h : j ≠ k) {a : SPerm T} (ha : L.part {k} a ∈ progs L e) :
    Commute (pg L e j) (inG L e (L.part {k} a) ha) := commute_of_coe L e (by
  show move (ofPerm (swp L j)) * run (L.part {k} a) = run (L.part {k} a) * move (ofPerm (swp L j))
  rw [run_apply, ← map_mul move, ← map_mul move, swp_comm L h])

/-- **The rules (1) to (4) of the structure `Rules` hold in the hotel.**  The room `i` of `Rules` is the room `i + 1` of the
hotel, which has the number `2 i + 3`. -/
noncomputable def rules : Rules Seven (hotelGroup L e) where
  s := prog L e
  plus i := inG L e (L.part evens (seven L e i)) (plus_mem L e i)
  σ := sig L e
  x := xg L e
  c := cg L e
  z₀ := zg L e
  p i := pg L e (2 * i + 3)
  copy_mem i t := by
    rw [prog, copyBy_inG]
    exact inG_mem L e _
  plus_mem t := inG_mem L e _
  z₀_mem := inG_mem L e _
  copy_comm i j h t t' := by
    rw [prog, prog, copyBy_inG, copyBy_inG]
    refine inG_commute L e _ _ (part_comm L (fun k hk hk' => ?_) _ _)
    have h1 := Set.mem_singleton_iff.1 hk
    have h2 := Set.mem_singleton_iff.1 hk'
    omega
  copy_comm_rest i t t' := by
    have h : 2 * i + 3 ∈ evens := odd_mem_evens (i + 1)
    rw [prog, prog, copyBy_inG, copyBy_inG, inG_mul]
    exact inG_commute L e _ _ (part_comm_rest L h _ (seven_sq L e t'))
  copy_comm_p i j h t := by
    rw [prog, copyBy_inG]
    exact (pg_comm L e (by omega) _).symm
  copy_comm_x i t := by
    rw [prog, copyBy_inG]
    exact commute_of_coe L e (part_comm_switch L (by omega) _).eq
  copy_comm_z₀ i t := by
    rw [prog, copyBy_inG]
    refine inG_commute L e _ _ (part_comm L (fun k hk hk' => ?_) _ _)
    have h1 := Set.mem_singleton_iff.1 hk
    have h2 := Set.mem_singleton_iff.1 hk'
    omega
  z₀_comm_p j := (pg_comm L e (by omega) _).symm
  notice := by
    rw [mul_assoc]
    exact Subtype.ext (check_room L)
  c_comm g := commute_of_coe L e (c_central L e g.2)
  c_sq := Subtype.ext central_mul_self
  σ_sq := Subtype.ext (move_sq (ofPerm_sq swapHalves_sq))
  x_sq := Subtype.ext (switch_mul_self _)
  z₀_sq := inG_sq L e _ (by rw [← map_mul, neg_mul_self, map_one])
  p_sq i := Subtype.ext (move_sq (ofPerm_sq (swp_sq L (2 * i + 3))))
  s_sq t := inG_sq L e _ (seven_sq L e t)
  plus_sq t := inG_sq L e _ (by rw [← map_mul, seven_sq, map_one])

/-- `c` flips the sign, so it is not `1`. -/
theorem cg_ne_one : cg L e ≠ 1 := fun h => central_ne_one (X := Bool × T) (congrArg Subtype.val h)

/-! ### Cheap copies in the hotel -/

/-- What runs in the rooms `k` and what runs in room `*` commute. -/
theorem mirror_comm (a : hotelGroup L e) (ha : a ∈ Subgroup.closure (Set.range (prog L e))) (b : hotelGroup L e)
    (hb : b ∈ Subgroup.closure (Set.range (prog L e))) : Commute a (sig L e * b * sig L e) := by
  obtain ⟨a, _, rfl⟩ := exists_inG L e ha
  obtain ⟨b, _, rfl⟩ := exists_inG L e hb
  refine commute_of_coe L e ?_
  show run a * (move (ofPerm (swapHalves T)) * run b * move (ofPerm (swapHalves T)))
    = move (ofPerm (swapHalves T)) * run b * move (ofPerm (swapHalves T)) * run a
  rw [run_mirror, run_apply]
  exact ((side_comm a b).map move).eq

/-- **The hotel has cheap copies:** for every `n` the rooms `0, …, n`, where every `s_+` is a product of at most five elements
of `S`. -/
noncomputable def rooms (n : ℕ) : Rooms (prog L e) (sig L e) n 5 where
  p i := pg L e (2 * i + 1)
  plus i := inG L e (L.part evens (seven L e i)) (plus_mem L e i)
  p_sq i _ := Subtype.ext (move_sq (ofPerm_sq (swp_sq L (2 * i + 1))))
  plus_sq t := inG_sq L e _ (by rw [← map_mul, seven_sq, map_one])
  copy_mem i _ a ha := by
    obtain ⟨a, ha', rfl⟩ := exists_inG L e ha
    rw [copyBy_inG]
    exact inG_mem L e _
  p_comm i _ j _ _ h a ha := by
    obtain ⟨a, ha', rfl⟩ := exists_inG L e ha
    rw [copyBy_inG]
    exact pg_comm L e (by omega) _
  rest_comm t a ha i _ _ := by
    obtain ⟨a, ha', rfl⟩ := exists_inG L e ha
    rw [prog, copyBy_inG, copyBy_inG, inG_mul]
    exact (inG_commute L e _ _ (part_comm_rest L (odd_mem_evens i) _ (seven_sq L e t))).symm
  price t := ⟨plusWord t, plusWord_length t, Subtype.ext (by
    rw [prod_prog, plusWord_prod]
    rfl)⟩

/-! ### Ten generators -/

/-- The ten moves as elements of `G`. -/
noncomputable def hotelMove (i : Seven ⊕ Extra) : hotelGroup L e := ⟨ten L e i, ten_mem L e i⟩

theorem hotelMove_sq (i : Seven ⊕ Extra) : hotelMove L e i * hotelMove L e i = 1 := Subtype.ext (ten_sq L e i)

/-- The ten moves generate the group. -/
theorem closure_hotelMove : Subgroup.closure (Set.range (hotelMove L e)) = ⊤ := by
  have h : Set.range (hotelMove L e) = ((↑) : hotelGroup L e → Perm (State (Bool × T))) ⁻¹' Set.range (ten L e) :=
    Set.ext fun _ =>
      ⟨fun ⟨i, hi⟩ => ⟨i, congrArg Subtype.val hi⟩, fun ⟨i, hi⟩ => ⟨i, Subtype.ext hi⟩⟩
  rw [h]
  exact Subgroup.closure_closure_coe_preimage (k := Set.range (ten L e))

/-- The group is countable. -/
instance hotelGroup_countable : Countable (hotelGroup L e) := by
  haveI := (Set.countable_range (ten L e)).to_subtype
  have h : ((hotelGroup L e : Subgroup _) : Set (Perm (State (Bool × T)))).Countable := by
    rw [hotelGroup, FreeGroup.closure_eq_range, MonoidHom.coe_range]
    exact Set.countable_range _
  exact h.to_subtype

end Group

end GroupApproximation.TwoTapes.Unseen
