import GroupApproximation.TwoTapes.Hotel.Rooms
import GroupApproximation.TwoTapes.Hotel.Ten
import GroupApproximation.TwoTapes.Lamps.Data
import Mathlib.GroupTheory.Subgroup.Centralizer

/-!
# The group of the thirteen moves

This is Section 1 of the text.  `T` is the set of the infinite sequences of positive integers.  There is a lamp
for every `t` in `T`, here `(false, t)`, and a lamp for every `0t`, here `(true, t)`.  Room `0` is the set of the
lamps `0t`, and the room `k + 1` of the text has the number `k` here: it consists of the lamps
`(false, L.cons (k, t))`.

* `thirteen` are the moves that generate the group: the ten programs, which work outside room `0`; the swap `σ` of
  room `0` with all the other rooms together; the swap `p₁` of room `0` with room `1`; and the switch `x` of
  the lamp `0111...`;
* `hotelGroup` is the group of all their products;
* `hotel`: this group satisfies all conditions of the structure `Hotel`, which is all that the proof uses;
* `hotel_c_ne_one`, `closure_thirteen`, `closure_hotel`, `card_thirteen`, `hotelGroup_countable`: `c ≠ 1`, these
  thirteen moves generate the group, and it is countable.

Everything is done for any set `T` of words with a first letter (`Letters T`) and any choice of the bijection in
the program `ι`.  The file `Words` has the infinite sequences of positive integers and the bijection that the text
gives as an example.
-/

namespace GroupApproximation.TwoTapes.Thirteen

open Equiv Lamps Lamps.SPerm Lamps.Letters

variable {T : Type*} (L : Letters T) (e : ℕ × ℕ ≃ ℕ)

/-! ### The swaps `σ` and `p_k` -/

theorem ne_ft : (false : Bool) ≠ true := by decide
theorem ne_tf : (true : Bool) ≠ false := by decide

theorem swapHalves_false (t : T) : swapHalves T (false, t) = (true, t) := rfl
theorem swapHalves_true (t : T) : swapHalves T (true, t) = (false, t) := rfl
theorem swapHalves_sq : swapHalves T * swapHalves T = 1 :=
  Equiv.ext fun x => (swapHalves T).symm_apply_apply x

/-- Exchange room `0` with the room `k`. -/
noncomputable def swp (k : ℕ) : Perm (Bool × T) :=
  exch (fun t => (true, t)) (fun t => (false, L.cons (k, t))) (fun _ _ h => (Prod.mk.inj h).2)
    (word_injective L false k) fun _ _ h => ne_tf (Prod.mk.inj h).1

theorem swp_sq (k : ℕ) : swp L k * swp L k = 1 := Equiv.ext fun x => (swp L k).symm_apply_apply x

theorem swp_zero (k : ℕ) (t : T) : swp L k (true, t) = (false, L.cons (k, t)) :=
  exchFun_left (f := fun t => (true, t)) (g := fun t => (false, L.cons (k, t)))
    (fun _ _ h => (Prod.mk.inj h).2) t

theorem swp_same (k : ℕ) (t : T) : swp L k (false, L.cons (k, t)) = (true, t) :=
  exchFun_right (f := fun t => (true, t)) (g := fun t => (false, L.cons (k, t)))
    (word_injective L false k) (fun _ _ h => ne_tf (Prod.mk.inj h).1) t

theorem swp_other {k i : ℕ} (h : i ≠ k) (t : T) :
    swp L k (false, L.cons (i, t)) = (false, L.cons (i, t)) :=
  exchFun_other (f := fun t => (true, t)) (g := fun t => (false, L.cons (k, t)))
    (fun _ h' => ne_tf (Prod.mk.inj h').1) fun s => ne_word h.symm false s t

/-- To compare two moves of the lamps, look at every room. -/
theorem ext_rooms {u v : SPerm (Bool × T)}
    (h0 : ∀ t, u.perm (true, t) = v.perm (true, t) ∧ u.sgn (true, t) = v.sgn (true, t))
    (h1 : ∀ i t, u.perm (false, L.cons (i, t)) = v.perm (false, L.cons (i, t)) ∧
      u.sgn (false, L.cons (i, t)) = v.sgn (false, L.cons (i, t))) : u = v := by
  have key : ∀ x, u.perm x = v.perm x ∧ u.sgn x = v.sgn x := by
    rintro ⟨b, s⟩
    cases b
    · obtain ⟨⟨i, t⟩, rfl⟩ := L.cons.surjective s
      exact h1 i t
    · exact h0 s
  exact SPerm.ext (Equiv.ext fun x => (key x).1) (funext fun x => (key x).2)

/-! ### Programs work outside room `0` -/

/-- What works outside room `0` and what works in room `0` commute. -/
theorem side_comm (a b : SPerm T) : Commute (side false a) (side true b) := by
  have h : Commute (Pi.mulSingle false a : Bool → SPerm T) (Pi.mulSingle true b) :=
    Pi.mulSingle_commute (f := fun _ : Bool => SPerm T) ne_ft a b
  exact h.map fibre

/-- `σ` brings a program into room `0`. -/
theorem mirror (a : SPerm T) :
    ofPerm (swapHalves T) * side false a * ofPerm (swapHalves T) = side true a := by
  have key : ∀ x, (ofPerm (swapHalves T) * side false a * ofPerm (swapHalves T)).perm x = (side true a).perm x ∧
      (ofPerm (swapHalves T) * side false a * ofPerm (swapHalves T)).sgn x = (side true a).sgn x := by
    rintro ⟨b, t⟩
    cases b
    · constructor
      · show swapHalves T ((side false a).perm (swapHalves T (false, t))) = (side true a).perm (false, t)
        rw [swapHalves_false, side_perm_ne ne_tf, swapHalves_true, side_perm_ne ne_ft]
      · show (1 : ℤˣ) * ((side false a).sgn (swapHalves T (false, t)) * 1) = (side true a).sgn (false, t)
        rw [swapHalves_false, side_sgn_ne ne_tf, side_sgn_ne ne_ft, one_mul, mul_one]
    · constructor
      · show swapHalves T ((side false a).perm (swapHalves T (true, t))) = (side true a).perm (true, t)
        rw [swapHalves_true, side_perm_self, swapHalves_false, side_perm_self]
      · show (1 : ℤˣ) * ((side false a).sgn (swapHalves T (true, t)) * 1) = (side true a).sgn (true, t)
        rw [swapHalves_true, side_sgn_self, side_sgn_self, one_mul, mul_one]
  exact SPerm.ext (Equiv.ext fun x => (key x).1) (funext fun x => (key x).2)

/-- Formula (1): from room `0`, the swap `p_k` brings the program into room `k`. -/
theorem swp_side (k : ℕ) (a : SPerm T) :
    ofPerm (swp L k) * side true a * ofPerm (swp L k) = side false (L.part {k} a) := by
  refine ext_rooms L (fun t => ⟨?_, ?_⟩) fun i t => ?_
  · show swp L k ((side true a).perm (swp L k (true, t))) = (side false (L.part {k} a)).perm (true, t)
    rw [swp_zero, side_perm_ne ne_ft, swp_same, side_perm_ne ne_tf]
  · show (1 : ℤˣ) * ((side true a).sgn (swp L k (true, t)) * 1) = (side false (L.part {k} a)).sgn (true, t)
    rw [swp_zero, side_sgn_ne ne_ft, side_sgn_ne ne_tf, one_mul, mul_one]
  · by_cases h : i = k
    · subst h
      have hi : i ∈ ({i} : Set ℕ) := Set.mem_singleton i
      constructor
      · show swp L i ((side true a).perm (swp L i (false, L.cons (i, t))))
          = (side false (L.part {i} a)).perm (false, L.cons (i, t))
        rw [swp_same, side_perm_self, side_perm_self, swp_zero, L.part_perm_of_mem hi]
      · show (1 : ℤˣ) * ((side true a).sgn (swp L i (false, L.cons (i, t))) * 1)
          = (side false (L.part {i} a)).sgn (false, L.cons (i, t))
        rw [swp_same, side_sgn_self, side_sgn_self, L.part_sgn_of_mem hi, one_mul, mul_one]
    · have hi : i ∉ ({k} : Set ℕ) := fun h' => h (Set.mem_singleton_iff.1 h')
      constructor
      · show swp L k ((side true a).perm (swp L k (false, L.cons (i, t))))
          = (side false (L.part {k} a)).perm (false, L.cons (i, t))
        rw [swp_other L h, side_perm_ne ne_ft, swp_other L h, side_perm_self, L.part_perm_of_notMem hi]
      · show (1 : ℤˣ) * ((side true a).sgn (swp L k (false, L.cons (i, t))) * 1)
          = (side false (L.part {k} a)).sgn (false, L.cons (i, t))
        rw [swp_other L h, side_sgn_ne ne_ft, side_sgn_self, L.part_sgn_of_notMem hi, one_mul, mul_one]

/-- Formula (2): the swap `p_j` does not touch what runs in another room `k`. -/
theorem swp_comm {j k : ℕ} (h : j ≠ k) (a : SPerm T) :
    ofPerm (swp L j) * side false (L.part {k} a) = side false (L.part {k} a) * ofPerm (swp L j) := by
  have hj : j ∉ ({k} : Set ℕ) := fun h' => h (Set.mem_singleton_iff.1 h')
  refine ext_rooms L (fun t => ⟨?_, ?_⟩) fun i t => ?_
  · show swp L j ((side false (L.part {k} a)).perm (true, t))
      = (side false (L.part {k} a)).perm (swp L j (true, t))
    rw [side_perm_ne ne_tf, swp_zero, side_perm_self, L.part_perm_of_notMem hj]
  · show (side false (L.part {k} a)).sgn (true, t) * 1
      = 1 * (side false (L.part {k} a)).sgn (swp L j (true, t))
    rw [side_sgn_ne ne_tf, swp_zero, side_sgn_self, L.part_sgn_of_notMem hj]
  · by_cases hi : i = j
    · subst hi
      constructor
      · show swp L i ((side false (L.part {k} a)).perm (false, L.cons (i, t)))
          = (side false (L.part {k} a)).perm (swp L i (false, L.cons (i, t)))
        rw [side_perm_self, L.part_perm_of_notMem hj, swp_same, side_perm_ne ne_tf]
      · show (side false (L.part {k} a)).sgn (false, L.cons (i, t)) * 1
          = 1 * (side false (L.part {k} a)).sgn (swp L i (false, L.cons (i, t)))
        rw [side_sgn_self, L.part_sgn_of_notMem hj, swp_same, side_sgn_ne ne_tf]
    · constructor
      · show swp L j ((side false (L.part {k} a)).perm (false, L.cons (i, t)))
          = (side false (L.part {k} a)).perm (swp L j (false, L.cons (i, t)))
        rw [swp_other L hi, side_perm_self, part_apply, fan_perm, swp_other L hi]
      · show (side false (L.part {k} a)).sgn (false, L.cons (i, t)) * 1
          = 1 * (side false (L.part {k} a)).sgn (swp L j (false, L.cons (i, t)))
        rw [swp_other L hi, one_mul, mul_one]

/-- The swap `p_k` is `p₁` between two swaps of rooms. -/
theorem swp_eq (k : ℕ) : side false (ofPerm (L.letter (swap 0 k))) * ofPerm (swp L 0)
    * side false (ofPerm (L.letter (swap 0 k))) = ofPerm (swp L k) := by
  have hf : ∀ i t, (side false (ofPerm (L.letter (swap 0 k)))).perm (false, L.cons (i, t))
      = (false, L.cons (swap 0 k i, t)) := fun i t => by rw [side_perm_self, ofPerm_perm, letter_cons]
  have ht : ∀ t, (side false (ofPerm (L.letter (swap 0 k)))).perm (true, t) = (true, t) := fun t =>
    side_perm_ne ne_tf _ t
  have hs : ∀ x, (side false (ofPerm (L.letter (swap 0 k)))).sgn x = 1 := by
    rintro ⟨b, t⟩
    cases b
    · rw [side_sgn_self, ofPerm_sgn]
    · exact side_sgn_ne ne_tf _ t
  have hsgn : ∀ x, (side false (ofPerm (L.letter (swap 0 k))) * ofPerm (swp L 0)
      * side false (ofPerm (L.letter (swap 0 k)))).sgn x = (ofPerm (swp L k)).sgn x := fun x => by
    rw [mul_sgn, mul_sgn, hs, hs, ofPerm_sgn, ofPerm_sgn, mul_one, mul_one]
  refine ext_rooms L (fun t => ⟨?_, hsgn _⟩) fun i t => ⟨?_, hsgn _⟩
  · show (side false (ofPerm (L.letter (swap 0 k)))).perm (swp L 0
      ((side false (ofPerm (L.letter (swap 0 k)))).perm (true, t))) = swp L k (true, t)
    rw [ht, swp_zero L 0, hf, swap_apply_left, swp_zero L k]
  · show (side false (ofPerm (L.letter (swap 0 k)))).perm (swp L 0
      ((side false (ofPerm (L.letter (swap 0 k)))).perm (false, L.cons (i, t)))) = swp L k (false, L.cons (i, t))
    by_cases h : i = k
    · subst h
      rw [hf, swap_apply_right, swp_same L 0, ht, swp_same L i]
    · have h0 : swap 0 k i ≠ 0 := fun h' => h ((swap 0 k).injective (h'.trans (swap_apply_right 0 k).symm))
      rw [hf, swp_other L h0, hf, swap_apply_self, swp_other L h]

/-- What a program does in every room, it does in room `k`. -/
theorem all_part {s : SPerm T} (hs : s * s = 1) (k : ℕ) (b : SPerm T) :
    L.part Set.univ s * L.part {k} b * L.part Set.univ s = L.part {k} (s * b * s) := by
  rw [part_apply, part_apply, part_apply, ← map_mul L.fan, ← map_mul L.fan]
  refine congrArg L.fan (funext fun i => ?_)
  show only Set.univ s i * only {k} b i * only Set.univ s i = only {k} (s * b * s) i
  rw [only_of_mem (Set.mem_univ i)]
  by_cases hi : i ∈ ({k} : Set ℕ)
  · rw [only_of_mem hi, only_of_mem hi]
  · rw [only_of_notMem hi, only_of_notMem hi, mul_one, hs]

/-! ### The thirteen moves -/

/-- Names for the three moves that are not programs. -/
inductive Extra
  | σ | p | x
  deriving Fintype, DecidableEq

/-- The move of the states made by a program. -/
def run : SPerm T →* Perm (State (Bool × T)) := move.comp (side false)

theorem run_apply (a : SPerm T) : run a = move (side false a) := rfl

theorem run_mirror (a : SPerm T) :
    move (ofPerm (swapHalves T)) * run a * move (ofPerm (swapHalves T)) = move (side true a) := by
  rw [run_apply, ← map_mul, ← map_mul, mirror]

/-- The copy in the room `k`, for the moves of the states. -/
theorem run_copy (k : ℕ) (a : SPerm T) :
    move (ofPerm (swp L k)) * (move (ofPerm (swapHalves T)) * run a * move (ofPerm (swapHalves T)))
      * move (ofPerm (swp L k)) = run (L.part {k} a) := by
  rw [run_mirror, ← map_mul, ← map_mul, swp_side, run_apply]

theorem move_sq {u : SPerm (Bool × T)} (h : u * u = 1) : move u * move u = 1 := by
  rw [← map_mul, h, map_one]

variable [DecidableEq T]

/-- The thirteen moves: ten programs, `σ`, `p₁` and `x`. -/
noncomputable def thirteen : (Bool × Five) ⊕ Extra → Perm (State (Bool × T))
  | .inl q => run (ten L e q)
  | .inr .σ => move (ofPerm (swapHalves T))
  | .inr .p => move (ofPerm (swp L 0))
  | .inr .x => switch (true, L.o)

theorem card_thirteen : Fintype.card ((Bool × Five) ⊕ Extra) = 13 := rfl

/-- Each of the thirteen moves undoes itself. -/
theorem thirteen_sq : ∀ i, thirteen L e i * thirteen L e i = 1
  | .inl q => by
    show run (ten L e q) * run (ten L e q) = 1
    rw [← map_mul, ten_sq, map_one]
  | .inr .σ => move_sq (ofPerm_sq swapHalves_sq)
  | .inr .p => move_sq (ofPerm_sq (swp_sq L 0))
  | .inr .x => switch_mul_self _

/-- The group `G` of the text: all products of the thirteen moves. -/
def hotelGroup : Subgroup (Perm (State (Bool × T))) := Subgroup.closure (Set.range (thirteen L e))

theorem thirteen_mem (i : (Bool × Five) ⊕ Extra) : thirteen L e i ∈ hotelGroup L e :=
  Subgroup.subset_closure ⟨i, rfl⟩

theorem σ_mem : move (ofPerm (swapHalves T)) ∈ hotelGroup L e := thirteen_mem L e (.inr .σ)
theorem x_mem : switch (true, L.o) ∈ hotelGroup L e := thirteen_mem L e (.inr .x)

theorem run_mem {a : SPerm T} (ha : a ∈ progs L e) : run a ∈ hotelGroup L e := by
  have h : progs L e ≤ (hotelGroup L e).comap run := by
    refine (Subgroup.closure_le _).2 ?_
    rintro _ ⟨q, rfl⟩
    exact thirteen_mem L e (.inl q)
  exact h ha

/-- `G` contains all the swaps `p_k`. -/
theorem swp_mem (k : ℕ) : move (ofPerm (swp L k)) ∈ hotelGroup L e := by
  have h1 : move (side false (ofPerm (L.letter (swap 0 k)))) ∈ hotelGroup L e := run_mem L e (swap_mem L e k)
  have h2 : move (ofPerm (swp L 0)) ∈ hotelGroup L e := thirteen_mem L e (.inr .p)
  rw [← swp_eq L k, map_mul, map_mul]
  exact mul_mem (mul_mem h1 h2) h1

/-- The check of room `0` against the switch in it. -/
theorem check_switch :
    move (side true (neg T)) * switch (true, L.o)
      = central (Bool × T) * (switch (true, L.o) * move (side true (neg T))) := side_neg_switch true L.o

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
    | .inl q => exact (central_comm_move (side false (ten L e q))).eq.symm
    | .inr .σ => exact (central_comm_move (ofPerm (swapHalves T))).eq.symm
    | .inr .p => exact (central_comm_move (ofPerm (swp L 0))).eq.symm
    | .inr .x => exact (central_comm_switch (true, L.o)).eq.symm
  exact (Subgroup.mem_centralizer_singleton_iff.1 (h hg)).symm

/-! ### The conditions -/

/-- The ten programs as elements of `G`. -/
noncomputable def prog (q : Bool × Five) : hotelGroup L e := ⟨run (ten L e q), run_mem L e (ten_mem L e q)⟩

/-- The elements of the group generated by the ten programs. -/
theorem mem_closure_prog (g : hotelGroup L e) :
    g ∈ Subgroup.closure (Set.range (prog L e))
      ↔ ∃ a ∈ progs L e, run a = (g : Perm (State (Bool × T))) := by
  have h : (Subgroup.closure (Set.range (prog L e))).map (hotelGroup L e).subtype = (progs L e).map run := by
    have h1 : (hotelGroup L e).subtype '' Set.range (prog L e) = run '' Set.range (ten L e) := by
      refine Set.Subset.antisymm ?_ ?_
      · rintro _ ⟨_, ⟨q, rfl⟩, rfl⟩
        exact ⟨ten L e q, ⟨q, rfl⟩, rfl⟩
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

/-- **The group of the thirteen moves satisfies all conditions that the proof uses.** -/
noncomputable def hotel : Hotel (Bool × Five) (hotelGroup L e) where
  s := prog L e
  s_sq q := Subtype.ext (thirteen_sq L e (.inl q))
  σ := ⟨move (ofPerm (swapHalves T)), σ_mem L e⟩
  σ_sq := Subtype.ext (thirteen_sq L e (.inr .σ))
  p k := ⟨move (ofPerm (swp L k)), swp_mem L e k⟩
  p_sq k := Subtype.ext (move_sq (ofPerm_sq (swp_sq L k)))
  x := ⟨switch (true, L.o), x_mem L e⟩
  x_sq := Subtype.ext (switch_mul_self _)
  c := ⟨central (Bool × T), c_mem L e⟩
  c_sq := Subtype.ext central_mul_self
  c_comm g := commute_of_coe L e (c_central L e g.2)
  z := prog L e (false, .z)
  z_sq := Subtype.ext (thirteen_sq L e (.inl (false, .z)))
  z_mem := Subgroup.subset_closure ⟨(false, .z), rfl⟩
  inf q := ⟨run (L.part Set.univ (ten L e q)), run_mem L e (all_mem L e q)⟩
  inf_mem q := (mem_closure_prog L e _).2 ⟨L.part Set.univ (ten L e q), all_mem L e q, rfl⟩
  inf_sq q := Subtype.ext (by
    show run (L.part Set.univ (ten L e q)) * run (L.part Set.univ (ten L e q)) = 1
    rw [← map_mul run, ← map_mul (L.part Set.univ), ten_sq, map_one, map_one])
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
    refine (mem_closure_prog L e _).2 ⟨L.part {k} b', room_mem L e k hb1, ?_⟩
    show run (L.part {k} b') = move (ofPerm (swp L k))
      * (move (ofPerm (swapHalves T)) * b * move (ofPerm (swapHalves T))) * move (ofPerm (swp L k))
    rw [← hb', run_copy]
  p_comm j k h b hb := by
    obtain ⟨b', _, hb'⟩ := (mem_closure_prog L e b).1 hb
    refine commute_of_coe L e ?_
    show move (ofPerm (swp L j)) * (move (ofPerm (swp L k))
        * (move (ofPerm (swapHalves T)) * b * move (ofPerm (swapHalves T))) * move (ofPerm (swp L k)))
      = move (ofPerm (swp L k)) * (move (ofPerm (swapHalves T)) * b * move (ofPerm (swapHalves T)))
        * move (ofPerm (swp L k)) * move (ofPerm (swp L j))
    rw [← hb', run_copy, run_apply, ← map_mul move, ← map_mul move, swp_comm L h]
  inf_copy t k b hb := Subtype.ext (by
    obtain ⟨b', _, hb'⟩ := (mem_closure_prog L e b).1 hb
    show run (L.part Set.univ (ten L e t)) * (move (ofPerm (swp L k))
        * (move (ofPerm (swapHalves T)) * b * move (ofPerm (swapHalves T))) * move (ofPerm (swp L k)))
        * run (L.part Set.univ (ten L e t))
      = move (ofPerm (swp L k)) * (move (ofPerm (swapHalves T))
        * (run (ten L e t) * b * run (ten L e t)) * move (ofPerm (swapHalves T))) * move (ofPerm (swp L k))
    have h1 : run (ten L e t) * run b' * run (ten L e t) = run (ten L e t * b' * ten L e t) := by
      rw [map_mul, map_mul]
    rw [← hb', h1, run_copy, run_copy, ← map_mul run, ← map_mul run, all_part L (ten_sq L e t)])

/-- `c` flips the sign, so it is not `1`. -/
theorem hotel_c_ne_one : (hotel L e).c ≠ 1 := fun h =>
  central_ne_one (X := Bool × T) (congrArg Subtype.val h)

/-- The thirteen moves generate the group. -/
theorem closure_thirteen : Subgroup.closure (Set.range fun i : (Bool × Five) ⊕ Extra =>
    (⟨thirteen L e i, thirteen_mem L e i⟩ : hotelGroup L e)) = ⊤ := by
  have h : (Set.range fun i : (Bool × Five) ⊕ Extra =>
      (⟨thirteen L e i, thirteen_mem L e i⟩ : hotelGroup L e))
        = ((↑) : hotelGroup L e → Perm (State (Bool × T))) ⁻¹' Set.range (thirteen L e) :=
    Set.ext fun _ =>
      ⟨fun ⟨i, hi⟩ => ⟨i, congrArg Subtype.val hi⟩, fun ⟨i, hi⟩ => ⟨i, Subtype.ext hi⟩⟩
  rw [h]
  exact Subgroup.closure_closure_coe_preimage (k := Set.range (thirteen L e))

/-- The same in the words of `Hotel`: the ten programs, `σ`, the first of the swaps `p k`, and `x` generate the
group. -/
theorem closure_hotel : Subgroup.closure (Set.range (hotel L e).s
    ∪ {(hotel L e).σ, (hotel L e).p 0, (hotel L e).x}) = ⊤ := by
  rw [eq_top_iff, ← closure_thirteen L e]
  refine Subgroup.closure_mono ?_
  rintro _ ⟨i, rfl⟩
  match i with
  | .inl q => exact Or.inl ⟨q, rfl⟩
  | .inr .σ => exact Or.inr (Or.inl rfl)
  | .inr .p => exact Or.inr (Or.inr (Or.inl rfl))
  | .inr .x => exact Or.inr (Or.inr (Or.inr rfl))

/-- The group is countable. -/
instance hotelGroup_countable : Countable (hotelGroup L e) := by
  haveI := (Set.countable_range (thirteen L e)).to_subtype
  have h : ((hotelGroup L e : Subgroup _) : Set (Perm (State (Bool × T)))).Countable := by
    rw [hotelGroup, FreeGroup.closure_eq_range, MonoidHom.coe_range]
    exact Set.countable_range _
  exact h.to_subtype

end Hotel

end GroupApproximation.TwoTapes.Thirteen
