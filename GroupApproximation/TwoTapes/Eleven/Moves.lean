import GroupApproximation.TwoTapes.Hotel.Thirteen

/-!
# The group of the eleven moves

The hotel has a room for every integer `k`, and one more room `*`.  A lamp is a pair: `(false, t)` is the lamp `t`, and
`(true, t)` is the lamp `*t`.  So the rooms `k` together are the set `T` of all words `t`, and room `*` is as large as all
of them together.

The integers are numbered: the room `k ≥ 0` has the number `2 k + 1`, and the room `-1 - k < 0` has the number `2 k`.  So
`evens` is the set of the rooms `k ≥ 0`, and `odds` is the set of the rooms `k < 0`.  In `Words.lean` the words are the
infinite sequences of integers, and everything is said again without these numbers.

* `four`: the programs `z`, `f`, `f'` and `ι`; `eight` adds the programs that run them in all rooms `k ≥ 0` at once;
* `progs`: the group `A` of all products of the eight programs;
* `room_mem`, `all_mem`: with a program, `A` contains its copy in any one room; with each of the eight programs, it
  contains the program that runs it in all rooms at once;
* `eleven`: the eight programs, `σ`, `p₀` and `x`; `hotelGroup` is the group of all their products;
* `hotel`: this group satisfies all conditions of the structure `Hotel`, which is all that the proof uses.

The bijection `β` from the pairs of integers `k, l ≥ 0` to the negative integers is given by a bijection
`e : ℕ × ℕ ≃ ℕ`, by `β(k, l) = -1 - e(k, l)`.
-/

namespace GroupApproximation.TwoTapes.Eleven

open Equiv Lamps Lamps.SPerm Lamps.Letters Thirteen

variable {T : Type*} (L : Letters T) (e : ℕ × ℕ ≃ ℕ)

/-! ### Two reflections -/

/-- The reflection `k ↦ -k` of the integers, for the numbers of the rooms.  The reflection `k ↦ -1 - k` is
`stepEven`. -/
def turn : Perm ℕ where
  toFun m := if m = 1 then 1 else if m % 2 = 0 then m + 3 else m - 3
  invFun m := if m = 1 then 1 else if m % 2 = 0 then m + 3 else m - 3
  left_inv m := by dsimp only; split_ifs <;> omega
  right_inv m := by dsimp only; split_ifs <;> omega

theorem turn_sq : turn * turn = 1 := Equiv.ext fun k => turn.symm_apply_apply k

theorem stepEven_odd (i : ℕ) : stepEven (2 * i + 1) = 2 * i := by
  show (if (2 * i + 1) % 2 = 0 then 2 * i + 1 + 1 else 2 * i + 1 - 1) = 2 * i
  split_ifs <;> omega

theorem stepEven_even (i : ℕ) : stepEven (2 * i) = 2 * i + 1 := by
  show (if (2 * i) % 2 = 0 then 2 * i + 1 else 2 * i - 1) = 2 * i + 1
  split_ifs <;> omega

theorem turn_even (i : ℕ) : turn (2 * i) = 2 * i + 3 := by
  show (if 2 * i = 1 then 1 else if (2 * i) % 2 = 0 then 2 * i + 3 else 2 * i - 3) = 2 * i + 3
  split_ifs <;> omega

/-- First `k ↦ -1 - k`, then `k ↦ -k`: every room `k ≥ 0` goes to the room `k + 1`. -/
theorem shift_odd (i : ℕ) : (turn * stepEven) (2 * i + 1) = 2 * i + 3 := by
  rw [Perm.mul_apply, stepEven_odd, turn_even]

theorem image_shift : (turn * stepEven : Perm ℕ) '' evens = evens' := Set.ext fun k => by
  constructor
  · rintro ⟨m, hm, rfl⟩
    have hm' : m % 2 = 1 := hm
    obtain ⟨i, rfl⟩ : ∃ i, m = 2 * i + 1 := ⟨m / 2, by omega⟩
    rw [shift_odd]
    exact ⟨show (2 * i + 3) % 2 = 1 by omega, by omega⟩
  · intro hk
    have hk' : k % 2 = 1 ∧ k ≠ 1 := hk
    obtain ⟨i, rfl⟩ : ∃ i, k = 2 * i + 3 := ⟨(k - 3) / 2, by omega⟩
    exact ⟨2 * i + 1, odd_mem_evens i, shift_odd i⟩

/-! ### The eight programs -/

/-- Names for the first four programs. -/
inductive Four
  | z | f | f' | ι
  deriving Fintype, DecidableEq

/-- The check `z`, the reflections `f` and `f'` of the rooms, and `ι`. -/
noncomputable def four : Four → SPerm T
  | .z => neg T
  | .f => ofPerm (L.letter stepEven)
  | .f' => ofPerm (L.letter turn)
  | .ι => ofPerm (iota L e)

/-- The set `S`: the four programs, and the programs that run them in all rooms `k ≥ 0` at once. -/
noncomputable def eight : Bool × Four → SPerm T
  | (false, i) => four L e i
  | (true, i) => L.part evens (four L e i)

theorem four_sq : ∀ i, four L e i * four L e i = 1
  | .z => neg_mul_self
  | .f => ofPerm_sq (letter_sq L stepEven_sq)
  | .f' => ofPerm_sq (letter_sq L turn_sq)
  | .ι => ofPerm_sq (iota_sq L e)

theorem eight_sq : ∀ q, eight L e q * eight L e q = 1
  | (false, i) => four_sq L e i
  | (true, i) => by
    show L.part evens (four L e i) * L.part evens (four L e i) = 1
    rw [← map_mul, four_sq, map_one]

/-- The group `A` of all products of the eight programs. -/
def progs : Subgroup (SPerm T) := Subgroup.closure (Set.range (eight L e))

theorem eight_mem (q : Bool × Four) : eight L e q ∈ progs L e := Subgroup.subset_closure ⟨q, rfl⟩

theorem z_mem : neg T ∈ progs L e := eight_mem L e (false, .z)
theorem f_mem : ofPerm (L.letter stepEven) ∈ progs L e := eight_mem L e (false, .f)
theorem f'_mem : ofPerm (L.letter turn) ∈ progs L e := eight_mem L e (false, .f')
theorem iota_mem : ofPerm (iota L e) ∈ progs L e := eight_mem L e (false, .ι)

/-! ### Eight programs are enough -/

/-- If `A` contains `b_+`, then also `b_-`. -/
theorem odds_mem {g : SPerm T} (h : L.part evens g ∈ progs L e) : L.part odds g ∈ progs L e := by
  have h1 := L.letter_part stepEven odds g
  rw [image_stepEven] at h1
  exact mem_of_mul_eq (f_mem L e) h h1

/-- If `A` contains `b_+`, then also `b_∞`. -/
theorem univ_mem {g : SPerm T} (h : L.part evens g ∈ progs L e) : L.part Set.univ g ∈ progs L e := by
  have h1 := part_mul_part (L := L) (P := evens) (Q := odds) (fun k hk hk' => by
    have h2 : k % 2 = 1 := hk
    have h3 : k % 2 = 0 := hk'
    omega) g
  rw [evens_union_odds] at h1
  rw [← h1]
  exact mul_mem h (odds_mem L e h)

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

/-- `A` contains `s_+` for each of the eight programs `s`.  For `s = b_+` this is what `ι` is for. -/
theorem evens_mem : ∀ q, L.part evens (eight L e q) ∈ progs L e
  | (false, i) => eight_mem L e (true, i)
  | (true, i) => mem_of_mul_eq (iota_mem L e) (odds_mem L e (g := four L e i) (eight_mem L e (true, i)))
      (iota_part L e (four L e i))

/-- With a program, `A` contains its copy in any one room. -/
theorem room_mem (k : ℕ) {a : SPerm T} (ha : a ∈ progs L e) : L.part {k} a ∈ progs L e := by
  have h : progs L e ≤ (progs L e).comap (L.part {k}) := by
    refine (Subgroup.closure_le _).2 ?_
    rintro _ ⟨q, rfl⟩
    exact single_mem L e (evens_mem L e q) k
  exact h ha

/-- For each of the eight programs, `A` contains the program that runs it in all rooms at once. -/
theorem all_mem (q : Bool × Four) : L.part Set.univ (eight L e q) ∈ progs L e :=
  univ_mem L e (evens_mem L e q)

/-- A permutation of the rooms carries the swap `p_k` to the swap for the image of `k`. -/
theorem swp_letter (π : Perm ℕ) (k : ℕ) : side false (ofPerm (L.letter π)) * ofPerm (swp L k)
    = ofPerm (swp L (π k)) * side false (ofPerm (L.letter π)) := by
  have hf : ∀ i t, (side false (ofPerm (L.letter π))).perm (false, L.cons (i, t)) = (false, L.cons (π i, t)) :=
    fun i t => by rw [side_perm_self, ofPerm_perm, letter_cons]
  have ht : ∀ t, (side false (ofPerm (L.letter π))).perm (true, t) = (true, t) := fun t => side_perm_ne ne_tf _ t
  have hs : ∀ x, (side false (ofPerm (L.letter π))).sgn x = 1 := by
    rintro ⟨b, t⟩
    cases b
    · rw [side_sgn_self, ofPerm_sgn]
    · exact side_sgn_ne ne_tf _ t
  have hsgn : ∀ x, (side false (ofPerm (L.letter π)) * ofPerm (swp L k)).sgn x
      = (ofPerm (swp L (π k)) * side false (ofPerm (L.letter π))).sgn x := fun x => by
    simp only [mul_sgn, hs, ofPerm_sgn]
  refine ext_rooms L (fun t => ⟨?_, hsgn _⟩) fun i t => ⟨?_, hsgn _⟩
  · show (side false (ofPerm (L.letter π))).perm (swp L k (true, t))
      = swp L (π k) ((side false (ofPerm (L.letter π))).perm (true, t))
    rw [swp_zero, hf, ht, swp_zero]
  · show (side false (ofPerm (L.letter π))).perm (swp L k (false, L.cons (i, t)))
      = swp L (π k) ((side false (ofPerm (L.letter π))).perm (false, L.cons (i, t)))
    by_cases h : i = k
    · subst h
      rw [swp_same, ht, hf, swp_same]
    · rw [swp_other L h, hf, swp_other L fun h' => h (π.injective h')]

/-! ### The eleven moves -/

variable [DecidableEq T]

/-- The eleven moves: eight programs, `σ`, `p₀` and `x`. -/
noncomputable def eleven : (Bool × Four) ⊕ Extra → Perm (State (Bool × T))
  | .inl q => run (eight L e q)
  | .inr .σ => move (ofPerm (swapHalves T))
  | .inr .p => move (ofPerm (swp L 1))
  | .inr .x => switch (true, L.o)

theorem card_eleven : Fintype.card ((Bool × Four) ⊕ Extra) = 11 := rfl

/-- Each of the eleven moves undoes itself. -/
theorem eleven_sq : ∀ i, eleven L e i * eleven L e i = 1
  | .inl q => by
    show run (eight L e q) * run (eight L e q) = 1
    rw [← map_mul, eight_sq, map_one]
  | .inr .σ => move_sq (ofPerm_sq swapHalves_sq)
  | .inr .p => move_sq (ofPerm_sq (swp_sq L 1))
  | .inr .x => switch_mul_self _

/-- The group `G`: all products of the eleven moves. -/
def hotelGroup : Subgroup (Perm (State (Bool × T))) := Subgroup.closure (Set.range (eleven L e))

theorem eleven_mem (i : (Bool × Four) ⊕ Extra) : eleven L e i ∈ hotelGroup L e :=
  Subgroup.subset_closure ⟨i, rfl⟩

theorem σ_mem : move (ofPerm (swapHalves T)) ∈ hotelGroup L e := eleven_mem L e (.inr .σ)
theorem x_mem : switch (true, L.o) ∈ hotelGroup L e := eleven_mem L e (.inr .x)

theorem run_mem {a : SPerm T} (ha : a ∈ progs L e) : run a ∈ hotelGroup L e := by
  have h : progs L e ≤ (hotelGroup L e).comap run := by
    refine (Subgroup.closure_le _).2 ?_
    rintro _ ⟨q, rfl⟩
    exact eleven_mem L e (.inl q)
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
  exact mul_mem (mul_mem (run_mem L e h1) (eleven_mem L e (.inr .p))) (inv_mem (run_mem L e h1))

theorem c_mem : central (Bool × T) ∈ hotelGroup L e := by
  have h1 : move (side true (neg T)) ∈ hotelGroup L e := by
    rw [← run_mirror]
    exact mul_mem (mul_mem (σ_mem L e) (run_mem L e (z_mem L e))) (σ_mem L e)
  have h2 : central (Bool × T) = move (side true (neg T)) * switch (true, L.o)
      * (switch (true, L.o) * move (side true (neg T)))⁻¹ := by rw [check_switch, mul_inv_cancel_right]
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
    | .inl q => exact (central_comm_move (side false (eight L e q))).eq.symm
    | .inr .σ => exact (central_comm_move (ofPerm (swapHalves T))).eq.symm
    | .inr .p => exact (central_comm_move (ofPerm (swp L 1))).eq.symm
    | .inr .x => exact (central_comm_switch (true, L.o)).eq.symm
  exact (Subgroup.mem_centralizer_singleton_iff.1 (h hg)).symm

/-! ### The conditions -/

/-- The eight programs as elements of `G`. -/
noncomputable def prog (q : Bool × Four) : hotelGroup L e := ⟨run (eight L e q), run_mem L e (eight_mem L e q)⟩

/-- The elements of the group generated by the eight programs. -/
theorem mem_closure_prog (g : hotelGroup L e) :
    g ∈ Subgroup.closure (Set.range (prog L e))
      ↔ ∃ a ∈ progs L e, run a = (g : Perm (State (Bool × T))) := by
  have h : (Subgroup.closure (Set.range (prog L e))).map (hotelGroup L e).subtype = (progs L e).map run := by
    have h1 : (hotelGroup L e).subtype '' Set.range (prog L e) = run '' Set.range (eight L e) := by
      refine Set.Subset.antisymm ?_ ?_
      · rintro _ ⟨_, ⟨q, rfl⟩, rfl⟩
        exact ⟨eight L e q, ⟨q, rfl⟩, rfl⟩
      · rintro _ ⟨_, ⟨q, rfl⟩, rfl⟩
        exact ⟨prog L e q, ⟨q, rfl⟩, rfl⟩
    rw [MonoidHom.map_closure, h1, progs, MonoidHom.map_closure]
  constructor
  · intro hg
    have h1 : (g : Perm (State (Bool × T))) ∈ (progs L e).map run := by
      rw [← h]
      exact Subgroup.mem_map.2 ⟨g, hg, rfl⟩
    exact Subgroup.mem_map.1 h1
  · intro hg
    have h1 : (g : Perm (State (Bool × T))) ∈
        (Subgroup.closure (Set.range (prog L e))).map (hotelGroup L e).subtype := by
      rw [h]
      exact Subgroup.mem_map.2 hg
    obtain ⟨g', hg', hgg⟩ := Subgroup.mem_map.1 h1
    have h2 : g' = g := Subtype.ext hgg
    rwa [h2] at hg'

section Hotel

variable {T : Type} [DecidableEq T] (L : Letters T) (e : ℕ × ℕ ≃ ℕ)

/-- Two elements of `G` commute if the moves commute. -/
theorem commute_of_coe {a b : hotelGroup L e}
    (h : (a : Perm (State (Bool × T))) * (b : Perm (State (Bool × T)))
      = (b : Perm (State (Bool × T))) * (a : Perm (State (Bool × T)))) : Commute a b := by
  unfold Commute SemiconjBy
  exact Subtype.ext h

/-- **The group of the eleven moves satisfies all conditions that the proof uses.**  The proof looks at rooms `k ≥ 0`
only. -/
noncomputable def hotel : Hotel (Bool × Four) (hotelGroup L e) where
  s := prog L e
  s_sq q := Subtype.ext (eleven_sq L e (.inl q))
  σ := ⟨move (ofPerm (swapHalves T)), σ_mem L e⟩
  σ_sq := Subtype.ext (eleven_sq L e (.inr .σ))
  p k := ⟨move (ofPerm (swp L (2 * k + 1))), swp_mem L e (2 * k + 1)⟩
  p_sq k := Subtype.ext (move_sq (ofPerm_sq (swp_sq L (2 * k + 1))))
  x := ⟨switch (true, L.o), x_mem L e⟩
  x_sq := Subtype.ext (switch_mul_self _)
  c := ⟨central (Bool × T), c_mem L e⟩
  c_sq := Subtype.ext central_mul_self
  c_comm g := commute_of_coe L e (c_central L e g.2)
  z := prog L e (false, .z)
  z_sq := Subtype.ext (eleven_sq L e (.inl (false, .z)))
  z_mem := Subgroup.subset_closure ⟨(false, .z), rfl⟩
  inf q := ⟨run (L.part Set.univ (eight L e q)), run_mem L e (all_mem L e q)⟩
  inf_mem q := (mem_closure_prog L e _).2 ⟨L.part Set.univ (eight L e q), all_mem L e q, rfl⟩
  inf_sq q := Subtype.ext (by
    show run (L.part Set.univ (eight L e q)) * run (L.part Set.univ (eight L e q)) = 1
    rw [← map_mul run, ← map_mul (L.part Set.univ), eight_sq, map_one, map_one])
  mirror_comm a ha b hb := by
    obtain ⟨a', _, ha'⟩ := (mem_closure_prog L e a).1 ha
    obtain ⟨b', _, hb'⟩ := (mem_closure_prog L e b).1 hb
    refine commute_of_coe L e ?_
    show (a : Perm (State (Bool × T))) * (move (ofPerm (swapHalves T)) * b * move (ofPerm (swapHalves T)))
      = move (ofPerm (swapHalves T)) * b * move (ofPerm (swapHalves T)) * a
    rw [← ha', ← hb', run_mirror, run_apply]
    exact ((side_comm a' b').map move).eq
  x_comm a ha := by
    obtain ⟨a', _, ha'⟩ := (mem_closure_prog L e a).1 ha
    refine commute_of_coe L e ?_
    show (a : Perm (State (Bool × T))) * switch (true, L.o) = switch (true, L.o) * a
    rw [← ha', run_apply]
    exact (move_comm_switch (side_sgn_ne ne_tf a' L.o) (side_perm_ne ne_tf a' L.o)).eq
  sign := Subtype.ext (by
    show move (ofPerm (swapHalves T)) * run (neg T) * move (ofPerm (swapHalves T)) * switch (true, L.o)
      = central (Bool × T) * (switch (true, L.o)
        * (move (ofPerm (swapHalves T)) * run (neg T) * move (ofPerm (swapHalves T))))
    rw [run_mirror]
    exact check_switch L)
  copy_mem k b hb := by
    obtain ⟨b', hb1, hb'⟩ := (mem_closure_prog L e b).1 hb
    refine (mem_closure_prog L e _).2 ⟨L.part {2 * k + 1} b', room_mem L e (2 * k + 1) hb1, ?_⟩
    show run (L.part {2 * k + 1} b') = move (ofPerm (swp L (2 * k + 1)))
      * (move (ofPerm (swapHalves T)) * b * move (ofPerm (swapHalves T))) * move (ofPerm (swp L (2 * k + 1)))
    rw [← hb', run_copy]
  p_comm j k h b hb := by
    obtain ⟨b', _, hb'⟩ := (mem_closure_prog L e b).1 hb
    refine commute_of_coe L e ?_
    have h' : 2 * j + 1 ≠ 2 * k + 1 := by omega
    show move (ofPerm (swp L (2 * j + 1))) * (move (ofPerm (swp L (2 * k + 1)))
        * (move (ofPerm (swapHalves T)) * b * move (ofPerm (swapHalves T))) * move (ofPerm (swp L (2 * k + 1))))
      = move (ofPerm (swp L (2 * k + 1))) * (move (ofPerm (swapHalves T)) * b * move (ofPerm (swapHalves T)))
        * move (ofPerm (swp L (2 * k + 1))) * move (ofPerm (swp L (2 * j + 1)))
    rw [← hb', run_copy, run_apply, ← map_mul move, ← map_mul move, swp_comm L h']
  inf_copy t k b hb := Subtype.ext (by
    obtain ⟨b', _, hb'⟩ := (mem_closure_prog L e b).1 hb
    show run (L.part Set.univ (eight L e t)) * (move (ofPerm (swp L (2 * k + 1)))
        * (move (ofPerm (swapHalves T)) * b * move (ofPerm (swapHalves T))) * move (ofPerm (swp L (2 * k + 1))))
        * run (L.part Set.univ (eight L e t))
      = move (ofPerm (swp L (2 * k + 1))) * (move (ofPerm (swapHalves T))
        * (run (eight L e t) * b * run (eight L e t)) * move (ofPerm (swapHalves T)))
        * move (ofPerm (swp L (2 * k + 1)))
    have h1 : run (eight L e t) * run b' * run (eight L e t) = run (eight L e t * b' * eight L e t) := by
      rw [map_mul, map_mul]
    rw [← hb', h1, run_copy, run_copy, ← map_mul run, ← map_mul run, all_part L (eight_sq L e t)])

/-- `c` flips the sign, so it is not `1`. -/
theorem hotel_c_ne_one : (hotel L e).c ≠ 1 := fun h =>
  central_ne_one (X := Bool × T) (congrArg Subtype.val h)

/-- The eleven moves as elements of `G`. -/
noncomputable def hotelMove (i : (Bool × Four) ⊕ Extra) : hotelGroup L e := ⟨eleven L e i, eleven_mem L e i⟩

theorem hotelMove_sq (i : (Bool × Four) ⊕ Extra) : hotelMove L e i * hotelMove L e i = 1 :=
  Subtype.ext (eleven_sq L e i)

/-- The eleven moves generate the group. -/
theorem closure_hotelMove : Subgroup.closure (Set.range (hotelMove L e)) = ⊤ := by
  have h : Set.range (hotelMove L e)
      = ((↑) : hotelGroup L e → Perm (State (Bool × T))) ⁻¹' Set.range (eleven L e) :=
    Set.ext fun _ =>
      ⟨fun ⟨i, hi⟩ => ⟨i, congrArg Subtype.val hi⟩, fun ⟨i, hi⟩ => ⟨i, Subtype.ext hi⟩⟩
  rw [h]
  exact Subgroup.closure_closure_coe_preimage (k := Set.range (eleven L e))

/-- The group is countable. -/
instance hotelGroup_countable : Countable (hotelGroup L e) := by
  haveI := (Set.countable_range (eleven L e)).to_subtype
  have h : ((hotelGroup L e : Subgroup _) : Set (Perm (State (Bool × T)))).Countable := by
    rw [hotelGroup, FreeGroup.closure_eq_range, MonoidHom.coe_range]
    exact Set.countable_range _
  exact h.to_subtype

end Hotel

end GroupApproximation.TwoTapes.Eleven
