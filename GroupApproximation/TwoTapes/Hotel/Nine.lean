import GroupApproximation.TwoTapes.Hotel.Six
import GroupApproximation.TwoTapes.Hotel.Thirteen

/-!
# The group of the nine moves

**This is a second group, not the group of the paper.**  The paper `notes/short-proof/lamps.tex` (version 14) has ten
programs and thirteen moves; its group is in `PaperGroup.lean`.  Here six programs and nine moves do the same.  In
this file "the text" is a variant of the paper with these six programs, which was not published.

This is Section 1 of the text, in the form with six programs.  There is a lamp for every `t` in `T`, here `(false, t)`,
and a lamp for every `0t`, here `(true, t)`.  Room `0` is the set of the lamps `0t`, and room `k + 1` of the text
consists of the lamps `(false, L.cons (k, t))`.  The six programs see the rooms in corridors, by way of a numbering `e`.

* `nine` are the moves that generate the group: the six programs, which work outside room `0`; the swap `σ` of room `0`
  with all the others together; the swap `p₁` of room `0` with room `1`; and the switch `x` of one lamp in room `0`;
* `swp_room`: `p_k = W_k p₁ W_k⁻¹`, so the group contains all the swaps `p_k`;
* `nineGroup` is the group of all products of the nine moves;
* `hotel`: this group satisfies all conditions of the structure `Hotel`, which is all that the proofs use;
* `hotel_c_ne_one`, `closure_nine`, `card_nine`, `nineGroup_countable`: `c ≠ 1`, the nine moves generate the group, and
  it is countable.

The swaps and the copies of programs are those of `Thirteen.lean`.
-/

namespace GroupApproximation.TwoTapes.Nine

open Equiv Lamps Lamps.SPerm Lamps.Letters
open Thirteen (Extra run run_apply run_mirror run_copy move_sq swp swp_sq swp_zero swp_same swp_other ext_rooms
  swp_comm swapHalves_sq side_comm ne_tf ne_ft check_switch ofPerm_sq)

variable {T : Type*} (L : Letters T) (e : Room ≃ ℕ)

/-! ### The swaps `p_k` -/

/-- A program that moves the rooms carries the swap with a room to the swap with its new place. -/
theorem letter_swp (π : Perm ℕ) (i : ℕ) : side false (ofPerm (L.letter π)) * ofPerm (swp L i)
    = ofPerm (swp L (π i)) * side false (ofPerm (L.letter π)) := by
  have hf : ∀ j t, (side false (ofPerm (L.letter π))).perm (false, L.cons (j, t)) = (false, L.cons (π j, t)) :=
    fun j t => by rw [side_perm_self, ofPerm_perm, letter_cons]
  have ht : ∀ t, (side false (ofPerm (L.letter π))).perm (true, t) = (true, t) := fun t => side_perm_ne ne_tf _ t
  have hs : ∀ x, (side false (ofPerm (L.letter π))).sgn x = 1 := by
    rintro ⟨b, t⟩
    cases b
    · rw [side_sgn_self, ofPerm_sgn]
    · exact side_sgn_ne ne_tf _ t
  have hsgn : ∀ x, (side false (ofPerm (L.letter π)) * ofPerm (swp L i)).sgn x
      = (ofPerm (swp L (π i)) * side false (ofPerm (L.letter π))).sgn x := fun x => by
    rw [mul_sgn, mul_sgn, hs, hs, ofPerm_sgn, ofPerm_sgn]
  refine ext_rooms L (fun t => ⟨?_, hsgn _⟩) fun j t => ⟨?_, hsgn _⟩
  · show (side false (ofPerm (L.letter π))).perm (swp L i (true, t))
      = swp L (π i) ((side false (ofPerm (L.letter π))).perm (true, t))
    rw [swp_zero, hf, ht, swp_zero]
  · show (side false (ofPerm (L.letter π))).perm (swp L i (false, L.cons (j, t)))
      = swp L (π i) ((side false (ofPerm (L.letter π))).perm (false, L.cons (j, t)))
    by_cases h : j = i
    · subst h
      rw [swp_same, ht, hf, swp_same]
    · rw [swp_other L h, hf, swp_other L fun h' => h (π.injective h')]

/-- `p_k = W_k p₁ W_k⁻¹`. -/
theorem swp_room (r : Room) : ofPerm (swp L (e r)) = side false (mv L e (carry r))
    * ofPerm (swp L (e (0, 0))) * (side false (mv L e (carry r)))⁻¹ := by
  have h := letter_swp L (e.permCongr (carry r)) (e (0, 0))
  have h1 : e.permCongr (carry r) (e (0, 0)) = e r := by
    rw [permCongr_apply, symm_apply_apply, carry_first]
  rw [h1] at h
  exact eq_mul_inv_iff_mul_eq.2 h.symm

/-! ### The nine moves -/

variable [DecidableEq T]

/-- The nine moves: six programs, `σ`, `p₁` and `x`. -/
noncomputable def nine : Six ⊕ Extra → Perm (State (Bool × T))
  | .inl s => run (six L e s)
  | .inr .σ => move (ofPerm (swapHalves T))
  | .inr .p => move (ofPerm (swp L (e (0, 0))))
  | .inr .x => switch (true, L.o)

theorem card_nine : Fintype.card (Six ⊕ Extra) = 9 := rfl

/-- Each of the nine moves undoes itself. -/
theorem nine_sq : ∀ i, nine L e i * nine L e i = 1
  | .inl s => by
    show run (six L e s) * run (six L e s) = 1
    rw [← map_mul, six_sq, map_one]
  | .inr .σ => move_sq (ofPerm_sq swapHalves_sq)
  | .inr .p => move_sq (ofPerm_sq (swp_sq L _))
  | .inr .x => switch_mul_self _

/-- The group `G` of the text: all products of the nine moves. -/
def nineGroup : Subgroup (Perm (State (Bool × T))) := Subgroup.closure (Set.range (nine L e))

theorem nine_mem (i : Six ⊕ Extra) : nine L e i ∈ nineGroup L e := Subgroup.subset_closure ⟨i, rfl⟩

theorem σ_mem : move (ofPerm (swapHalves T)) ∈ nineGroup L e := nine_mem L e (.inr .σ)
theorem x_mem : switch (true, L.o) ∈ nineGroup L e := nine_mem L e (.inr .x)

theorem run_mem {a : SPerm T} (ha : a ∈ progs L e) : run a ∈ nineGroup L e := by
  have h : progs L e ≤ (nineGroup L e).comap run := by
    refine (Subgroup.closure_le _).2 ?_
    rintro _ ⟨s, rfl⟩
    exact nine_mem L e (.inl s)
  exact h ha

/-- `G` contains all the swaps `p_k`. -/
theorem swp_mem (k : ℕ) : move (ofPerm (swp L k)) ∈ nineGroup L e := by
  have h1 : move (side false (mv L e (carry (e.symm k)))) ∈ nineGroup L e := run_mem L e (carry_mem L e _)
  have h2 : move (ofPerm (swp L (e (0, 0)))) ∈ nineGroup L e := nine_mem L e (.inr .p)
  have h3 : move (ofPerm (swp L (e (e.symm k)))) ∈ nineGroup L e := by
    rw [swp_room, map_mul, map_mul, map_inv]
    exact mul_mem (mul_mem h1 h2) (inv_mem h1)
  rwa [apply_symm_apply] at h3

theorem c_mem : central (Bool × T) ∈ nineGroup L e := by
  have h1 : move (side true (neg T)) ∈ nineGroup L e := by
    rw [← run_mirror]
    exact mul_mem (mul_mem (σ_mem L e) (run_mem L e (six_mem L e .z))) (σ_mem L e)
  have h2 : central (Bool × T) = move (side true (neg T)) * switch (true, L.o)
      * (switch (true, L.o) * move (side true (neg T)))⁻¹ := by rw [check_switch, mul_inv_cancel_right]
  rw [h2]
  exact mul_mem (mul_mem h1 (x_mem L e)) (inv_mem (mul_mem (x_mem L e) h1))

/-- `c` commutes with everything in `G`. -/
theorem c_central {g : Perm (State (Bool × T))} (hg : g ∈ nineGroup L e) :
    central (Bool × T) * g = g * central (Bool × T) := by
  have h : nineGroup L e ≤ Subgroup.centralizer {central (Bool × T)} := by
    refine (Subgroup.closure_le _).2 ?_
    rintro _ ⟨i, rfl⟩
    refine Subgroup.mem_centralizer_singleton_iff.2 ?_
    match i with
    | .inl s => exact (central_comm_move (side false (six L e s))).eq.symm
    | .inr .σ => exact (central_comm_move (ofPerm (swapHalves T))).eq.symm
    | .inr .p => exact (central_comm_move (ofPerm (swp L (e (0, 0))))).eq.symm
    | .inr .x => exact (central_comm_switch (true, L.o)).eq.symm
  exact (Subgroup.mem_centralizer_singleton_iff.1 (h hg)).symm

/-! ### The conditions -/

/-- The six programs as elements of `G`. -/
noncomputable def prog (s : Six) : nineGroup L e := ⟨run (six L e s), run_mem L e (six_mem L e s)⟩

/-- The elements of the group generated by the six programs. -/
theorem mem_closure_prog (g : nineGroup L e) :
    g ∈ Subgroup.closure (Set.range (prog L e))
      ↔ ∃ a ∈ progs L e, run a = (g : Perm (State (Bool × T))) := by
  have h : (Subgroup.closure (Set.range (prog L e))).map (nineGroup L e).subtype = (progs L e).map run := by
    have h1 : (nineGroup L e).subtype '' Set.range (prog L e) = run '' Set.range (six L e) := by
      refine Set.Subset.antisymm ?_ ?_
      · rintro _ ⟨_, ⟨s, rfl⟩, rfl⟩
        exact ⟨six L e s, ⟨s, rfl⟩, rfl⟩
      · rintro _ ⟨_, ⟨s, rfl⟩, rfl⟩
        exact ⟨prog L e s, ⟨s, rfl⟩, rfl⟩
    rw [MonoidHom.map_closure, h1, progs, MonoidHom.map_closure]
  constructor
  · intro hg
    have h1 : (g : Perm (State (Bool × T))) ∈ (progs L e).map run := by
      rw [← h]
      exact Subgroup.mem_map.2 ⟨g, hg, rfl⟩
    exact Subgroup.mem_map.1 h1
  · intro hg
    have h1 : (g : Perm (State (Bool × T))) ∈
        (Subgroup.closure (Set.range (prog L e))).map (nineGroup L e).subtype := by
      rw [h]
      exact Subgroup.mem_map.2 hg
    obtain ⟨g', hg', hgg⟩ := Subgroup.mem_map.1 h1
    have h2 : g' = g := Subtype.ext hgg
    rwa [h2] at hg'

section Hotel

variable {T : Type} [DecidableEq T] (L : Letters T) (e : Room ≃ ℕ)

/-- Two elements of `G` commute if the moves commute. -/
theorem commute_of_coe {a b : nineGroup L e}
    (h : (a : Perm (State (Bool × T))) * (b : Perm (State (Bool × T)))
      = (b : Perm (State (Bool × T))) * (a : Perm (State (Bool × T)))) : Commute a b := by
  unfold Commute SemiconjBy
  exact Subtype.ext h

/-- **The group of the nine moves satisfies all conditions that the proofs use.** -/
noncomputable def hotel : Hotel Six (nineGroup L e) where
  s := prog L e
  s_sq s := Subtype.ext (nine_sq L e (.inl s))
  σ := ⟨move (ofPerm (swapHalves T)), σ_mem L e⟩
  σ_sq := Subtype.ext (nine_sq L e (.inr .σ))
  p k := ⟨move (ofPerm (swp L k)), swp_mem L e k⟩
  p_sq k := Subtype.ext (move_sq (ofPerm_sq (swp_sq L _)))
  x := ⟨switch (true, L.o), x_mem L e⟩
  x_sq := Subtype.ext (switch_mul_self _)
  c := ⟨central (Bool × T), c_mem L e⟩
  c_sq := Subtype.ext central_mul_self
  c_comm g := commute_of_coe L e (c_central L e g.2)
  z := prog L e .z
  z_sq := Subtype.ext (nine_sq L e (.inl .z))
  z_mem := Subgroup.subset_closure ⟨.z, rfl⟩
  inf s := ⟨run (allRooms L e s), run_mem L e (allRooms_mem L e s)⟩
  inf_mem s := (mem_closure_prog L e _).2 ⟨allRooms L e s, allRooms_mem L e s, rfl⟩
  inf_sq s := Subtype.ext (by
    show run (allRooms L e s) * run (allRooms L e s) = 1
    rw [← map_mul run, allRooms_sq, map_one])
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
        * (move (ofPerm (swapHalves T)) * b * move (ofPerm (swapHalves T)))
        * move (ofPerm (swp L k)))
      = move (ofPerm (swp L k)) * (move (ofPerm (swapHalves T)) * b * move (ofPerm (swapHalves T)))
        * move (ofPerm (swp L k)) * move (ofPerm (swp L j))
    rw [← hb', run_copy, run_apply, ← map_mul move, ← map_mul move, swp_comm L h]
  inf_copy s k b hb := Subtype.ext (by
    obtain ⟨b', _, hb'⟩ := (mem_closure_prog L e b).1 hb
    show run (allRooms L e s) * (move (ofPerm (swp L k))
        * (move (ofPerm (swapHalves T)) * b * move (ofPerm (swapHalves T)))
        * move (ofPerm (swp L k))) * run (allRooms L e s)
      = move (ofPerm (swp L k)) * (move (ofPerm (swapHalves T))
        * (run (six L e s) * b * run (six L e s)) * move (ofPerm (swapHalves T)))
        * move (ofPerm (swp L k))
    have h1 : run (six L e s) * run b' * run (six L e s) = run (six L e s * b' * six L e s) := by
      rw [map_mul, map_mul]
    rw [← hb', h1, run_copy, run_copy, ← map_mul run, ← map_mul run, allRooms_part])

/-- `c` flips the sign, so it is not `1`. -/
theorem hotel_c_ne_one : (hotel L e).c ≠ 1 := fun h =>
  central_ne_one (X := Bool × T) (congrArg Subtype.val h)

/-- The nine moves generate the group. -/
theorem closure_nine : Subgroup.closure (Set.range fun i : Six ⊕ Extra =>
    (⟨nine L e i, nine_mem L e i⟩ : nineGroup L e)) = ⊤ := by
  have h : (Set.range fun i : Six ⊕ Extra => (⟨nine L e i, nine_mem L e i⟩ : nineGroup L e))
      = ((↑) : nineGroup L e → Perm (State (Bool × T))) ⁻¹' Set.range (nine L e) :=
    Set.ext fun _ =>
      ⟨fun ⟨i, hi⟩ => ⟨i, congrArg Subtype.val hi⟩, fun ⟨i, hi⟩ => ⟨i, Subtype.ext hi⟩⟩
  rw [h]
  exact Subgroup.closure_closure_coe_preimage (k := Set.range (nine L e))

/-- The group is countable. -/
instance nineGroup_countable : Countable (nineGroup L e) := by
  haveI := (Set.countable_range (nine L e)).to_subtype
  have h : ((nineGroup L e : Subgroup _) : Set (Perm (State (Bool × T)))).Countable := by
    rw [nineGroup, FreeGroup.closure_eq_range, MonoidHom.coe_range]
    exact Set.countable_range _
  exact h.to_subtype

end Hotel

end GroupApproximation.TwoTapes.Nine
