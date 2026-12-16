import GroupApproximation.TwoTapes.Lamps.Programs

/-!
# The rooms

`exch f g` exchanges two disjoint copies of `T` inside a set `X`.  On `X = Bool × T`, two halves with a
copy of `T` in each, the permutation `door b j` first exchanges the half `!b` with the copy `0` of the
half `b`, and then this copy with the copy `j` of the half `!b`.  For `b = false` it is the permutation
`p_j` of the text, up to the names of the halves.

* `door_program` : a program of the half `!b`, seen through the door `i`, is the program on the copy `i`;
* `door_seen` : the same program, seen through another door `j`, is a program on the copy `0` of the half `b`.

Together they give formula (2) of the text.
-/

set_option linter.unusedSectionVars false

namespace GroupApproximation.TwoTapes.Lamps

open Equiv SPerm

section Exchange

variable {T X : Type*}

open Classical in
/-- Exchange `f t` and `g t`, for all `t`. -/
noncomputable def exchFun (f g : T → X) (x : X) : X :=
  if h : ∃ t, f t = x then g h.choose else if h : ∃ t, g t = x then f h.choose else x

variable {f g : T → X}

theorem exchFun_left (hf : Function.Injective f) (t : T) : exchFun f g (f t) = g t := by
  have h : ∃ t', f t' = f t := ⟨t, rfl⟩
  rw [exchFun, dif_pos h, hf h.choose_spec]

theorem exchFun_right (hg : Function.Injective g) (h : ∀ s t, f s ≠ g t) (t : T) :
    exchFun f g (g t) = f t := by
  have h1 : ¬ ∃ t', f t' = g t := fun ⟨t', h'⟩ => h t' t h'
  have h2 : ∃ t', g t' = g t := ⟨t, rfl⟩
  rw [exchFun, dif_neg h1, dif_pos h2, hg h2.choose_spec]

theorem exchFun_other {x : X} (hf : ∀ t, f t ≠ x) (hg : ∀ t, g t ≠ x) : exchFun f g x = x := by
  have h1 : ¬ ∃ t, f t = x := fun ⟨t, h⟩ => hf t h
  have h2 : ¬ ∃ t, g t = x := fun ⟨t, h⟩ => hg t h
  rw [exchFun, dif_neg h1, dif_neg h2]

theorem exchFun_involutive (hf : Function.Injective f) (hg : Function.Injective g)
    (h : ∀ s t, f s ≠ g t) : Function.Involutive (exchFun f g) := fun x => by
  by_cases h1 : ∃ t, f t = x
  · obtain ⟨t, rfl⟩ := h1
    rw [exchFun_left hf, exchFun_right hg h]
  · by_cases h2 : ∃ t, g t = x
    · obtain ⟨t, rfl⟩ := h2
      rw [exchFun_right hg h, exchFun_left hf]
    · have h3 : exchFun f g x = x := exchFun_other (fun t e => h1 ⟨t, e⟩) fun t e => h2 ⟨t, e⟩
      rw [h3, h3]

/-- The exchange as a permutation. -/
noncomputable def exch (f g : T → X) (hf : Function.Injective f) (hg : Function.Injective g)
    (h : ∀ s t, f s ≠ g t) : Perm X := (exchFun_involutive hf hg h).toPerm (exchFun f g)

end Exchange

variable {T : Type*} (L : Letters T)

theorem bnot_ne (b : Bool) : (!b) ≠ b := by cases b <;> decide

theorem word_injective (b : Bool) (k : ℕ) : Function.Injective fun t : T => (b, L.cons (k, t)) :=
  fun _ _ e => (Prod.mk.inj (L.cons.injective (Prod.mk.inj e).2)).2

/-- Exchange the half `!b` with the copy `0` of the half `b`. -/
noncomputable def fold (b : Bool) : Perm (Bool × T) :=
  exch (fun t => (!b, t)) (fun t => (b, L.cons (0, t))) (fun _ _ e => (Prod.mk.inj e).2)
    (word_injective L b 0) fun _ _ e => bnot_ne b (Prod.mk.inj e).1

/-- Exchange the copy `j` of the half `!b` with the copy `0` of the half `b`. -/
noncomputable def swapRoom (b : Bool) (j : ℕ) : Perm (Bool × T) :=
  exch (fun t => (!b, L.cons (j, t))) (fun t => (b, L.cons (0, t))) (word_injective L (!b) j)
    (word_injective L b 0) fun _ _ e => bnot_ne b (Prod.mk.inj e).1

variable {L}

theorem fold_far (b : Bool) (t : T) : fold L b (!b, t) = (b, L.cons (0, t)) :=
  exchFun_left (f := fun t => (!b, t)) (g := fun t => (b, L.cons (0, t))) (fun _ _ e => (Prod.mk.inj e).2) t

theorem fold_zero (b : Bool) (t : T) : fold L b (b, L.cons (0, t)) = (!b, t) :=
  exchFun_right (f := fun t => (!b, t)) (g := fun t => (b, L.cons (0, t))) (word_injective L b 0)
    (fun _ _ e => bnot_ne b (Prod.mk.inj e).1) t

theorem ne_word {k l : ℕ} (h : k ≠ l) (b : Bool) (s t : T) : (b, L.cons (k, s)) ≠ (b, L.cons (l, t)) :=
  fun e => h (Prod.mk.inj (L.cons.injective (Prod.mk.inj e).2)).1

theorem fold_succ (b : Bool) {k : ℕ} (hk : k ≠ 0) (t : T) :
    fold L b (b, L.cons (k, t)) = (b, L.cons (k, t)) :=
  exchFun_other (f := fun t => (!b, t)) (g := fun t => (b, L.cons (0, t)))
    (fun _ e => bnot_ne b (Prod.mk.inj e).1) fun s => ne_word hk.symm b s t

theorem swapRoom_zero (b : Bool) (j : ℕ) (t : T) :
    swapRoom L b j (b, L.cons (0, t)) = (!b, L.cons (j, t)) :=
  exchFun_right (f := fun t => (!b, L.cons (j, t))) (g := fun t => (b, L.cons (0, t)))
    (word_injective L b 0) (fun _ _ e => bnot_ne b (Prod.mk.inj e).1) t

theorem swapRoom_same (b : Bool) (j : ℕ) (t : T) :
    swapRoom L b j (!b, L.cons (j, t)) = (b, L.cons (0, t)) :=
  exchFun_left (f := fun t => (!b, L.cons (j, t))) (g := fun t => (b, L.cons (0, t)))
    (word_injective L (!b) j) t

theorem swapRoom_far (b : Bool) {i j : ℕ} (h : i ≠ j) (t : T) :
    swapRoom L b j (!b, L.cons (i, t)) = (!b, L.cons (i, t)) :=
  exchFun_other (f := fun t => (!b, L.cons (j, t))) (g := fun t => (b, L.cons (0, t)))
    (fun s => ne_word h.symm (!b) s t) fun _ e => bnot_ne b (Prod.mk.inj e).1.symm

theorem swapRoom_succ (b : Bool) (j : ℕ) {k : ℕ} (hk : k ≠ 0) (t : T) :
    swapRoom L b j (b, L.cons (k, t)) = (b, L.cons (k, t)) :=
  exchFun_other (f := fun t => (!b, L.cons (j, t))) (g := fun t => (b, L.cons (0, t)))
    (fun _ e => bnot_ne b (Prod.mk.inj e).1) fun s => ne_word hk.symm b s t

variable (L)

/-- The door of the room `j`. -/
noncomputable def door (b : Bool) (j : ℕ) : Perm (Bool × T) := swapRoom L b j * fold L b

variable {L}

theorem door_far (b : Bool) (j : ℕ) (t : T) : door L b j (!b, t) = (!b, L.cons (j, t)) := by
  show swapRoom L b j (fold L b (!b, t)) = _
  rw [fold_far, swapRoom_zero]

theorem door_same (b : Bool) (j : ℕ) (t : T) :
    door L b j (b, L.cons (0, L.cons (j, t))) = (b, L.cons (0, t)) := by
  show swapRoom L b j (fold L b (b, L.cons (0, L.cons (j, t)))) = _
  rw [fold_zero, swapRoom_same]

theorem door_other (b : Bool) {i j : ℕ} (h : i ≠ j) (t : T) :
    door L b j (b, L.cons (0, L.cons (i, t))) = (!b, L.cons (i, t)) := by
  show swapRoom L b j (fold L b (b, L.cons (0, L.cons (i, t)))) = _
  rw [fold_zero, swapRoom_far b h]

theorem door_succ (b : Bool) (j : ℕ) {k : ℕ} (hk : k ≠ 0) (t : T) :
    door L b j (b, L.cons (k, t)) = (b, L.cons (k, t)) := by
  show swapRoom L b j (fold L b (b, L.cons (k, t))) = _
  rw [fold_succ b hk, swapRoom_succ b j hk]

/-- The positions: the half `!b`, the copies of the copy `0` of the half `b`, and its other copies. -/
theorem cases_pos (L : Letters T) (b : Bool) {P : Bool × T → Prop} (h1 : ∀ t, P (!b, t))
    (h2 : ∀ i t, P (b, L.cons (0, L.cons (i, t)))) (h3 : ∀ k, k ≠ 0 → ∀ t, P (b, L.cons (k, t))) :
    ∀ x, P x := by
  rintro ⟨b', s⟩
  by_cases hb : b' = b
  · subst hb
    obtain ⟨⟨k, t⟩, rfl⟩ := L.cons.surjective s
    by_cases hk : k = 0
    · subst hk
      obtain ⟨⟨i, t'⟩, rfl⟩ := L.cons.surjective t
      exact h2 i t'
    · exact h3 k hk t
  · have h : b' = !b := by
      cases b <;> cases b' <;> first | rfl | exact absurd rfl hb
    subst h
    exact h1 s

theorem side_far_perm (b : Bool) (u : SPerm T) (t : T) : (side (!b) u).perm (b, t) = (b, t) :=
  side_perm_ne (bnot_ne b).symm u t
theorem side_far_sgn (b : Bool) (u : SPerm T) (t : T) : (side (!b) u).sgn (b, t) = 1 :=
  side_sgn_ne (bnot_ne b).symm u t
theorem side_near_perm (b : Bool) (u : SPerm T) (t : T) : (side b u).perm (!b, t) = (!b, t) :=
  side_perm_ne (bnot_ne b) u t
theorem side_near_sgn (b : Bool) (u : SPerm T) (t : T) : (side b u).sgn (!b, t) = 1 :=
  side_sgn_ne (bnot_ne b) u t

/-- Through the door `i`, a program of the half `!b` becomes the program on its copy `i`. -/
theorem door_program (b : Bool) (i : ℕ) (a : SPerm T) :
    ofPerm (door L b i) * side (!b) a = side (!b) (L.part {i} a) * ofPerm (door L b i) := by
  have hi : i ∈ ({i} : Set ℕ) := Set.mem_singleton i
  refine SPerm.ext (Equiv.ext ?_) (funext ?_)
  · refine cases_pos L b (fun t => ?_) (fun i' t => ?_) fun k hk t => ?_
    · simp only [mul_perm, Perm.mul_apply, ofPerm_perm, side_perm_self, door_far, L.part_perm_of_mem hi]
    · by_cases h : i' = i
      · subst h
        simp only [mul_perm, Perm.mul_apply, ofPerm_perm, side_far_perm, door_same]
      · have h' : i' ∉ ({i} : Set ℕ) := h
        simp only [mul_perm, Perm.mul_apply, ofPerm_perm, side_far_perm, door_other b h, side_perm_self,
          L.part_perm_of_notMem h']
    · simp only [mul_perm, Perm.mul_apply, ofPerm_perm, side_far_perm, door_succ b i hk]
  · refine cases_pos L b (fun t => ?_) (fun i' t => ?_) fun k hk t => ?_
    · simp only [mul_sgn, ofPerm_perm, ofPerm_sgn, side_sgn_self, door_far, L.part_sgn_of_mem hi, mul_one,
        one_mul]
    · by_cases h : i' = i
      · subst h
        simp only [mul_sgn, ofPerm_perm, ofPerm_sgn, side_far_sgn, door_same, mul_one]
      · have h' : i' ∉ ({i} : Set ℕ) := h
        simp only [mul_sgn, ofPerm_perm, ofPerm_sgn, side_far_sgn, door_other b h, side_sgn_self,
          L.part_sgn_of_notMem h', mul_one]
    · simp only [mul_sgn, ofPerm_perm, ofPerm_sgn, side_far_sgn, door_succ b i hk, mul_one]

/-- Through another door the program on the copy `i` is seen as a program on the copy `0` of the half `b`. -/
theorem door_seen (b : Bool) {i j : ℕ} (hij : i ≠ j) (a : SPerm T) :
    ofPerm (door L b j) * side b (L.part {0} (L.part {i} a))
      = side (!b) (L.part {i} a) * ofPerm (door L b j) := by
  have hi : i ∈ ({i} : Set ℕ) := Set.mem_singleton i
  have hj : j ∉ ({i} : Set ℕ) := fun h => hij (Set.mem_singleton_iff.1 h).symm
  have h0 : 0 ∈ ({0} : Set ℕ) := Set.mem_singleton 0
  refine SPerm.ext (Equiv.ext ?_) (funext ?_)
  · refine cases_pos L b (fun t => ?_) (fun i' t => ?_) fun k hk t => ?_
    · simp only [mul_perm, Perm.mul_apply, ofPerm_perm, side_near_perm, door_far, side_perm_self,
        L.part_perm_of_notMem hj]
    · by_cases h : i' = i
      · subst h
        simp only [mul_perm, Perm.mul_apply, ofPerm_perm, side_perm_self, L.part_perm_of_mem h0,
          L.part_perm_of_mem hi, door_other b hij]
      · have h' : i' ∉ ({i} : Set ℕ) := h
        by_cases hj' : i' = j
        · subst hj'
          simp only [mul_perm, Perm.mul_apply, ofPerm_perm, side_perm_self, L.part_perm_of_mem h0,
            L.part_perm_of_notMem h', door_same, side_far_perm]
        · simp only [mul_perm, Perm.mul_apply, ofPerm_perm, side_perm_self, L.part_perm_of_mem h0,
            L.part_perm_of_notMem h', door_other b hj']
    · have hk' : k ∉ ({0} : Set ℕ) := hk
      simp only [mul_perm, Perm.mul_apply, ofPerm_perm, side_perm_self, L.part_perm_of_notMem hk',
        door_succ b j hk, side_far_perm]
  · refine cases_pos L b (fun t => ?_) (fun i' t => ?_) fun k hk t => ?_
    · simp only [mul_sgn, ofPerm_perm, ofPerm_sgn, side_near_sgn, door_far, side_sgn_self,
        L.part_sgn_of_notMem hj, mul_one]
    · by_cases h : i' = i
      · subst h
        simp only [mul_sgn, ofPerm_perm, ofPerm_sgn, side_sgn_self, L.part_sgn_of_mem h0,
          L.part_sgn_of_mem hi, door_other b hij, mul_one, one_mul]
      · have h' : i' ∉ ({i} : Set ℕ) := h
        by_cases hj' : i' = j
        · subst hj'
          simp only [mul_sgn, ofPerm_perm, ofPerm_sgn, side_sgn_self, L.part_sgn_of_mem h0,
            L.part_sgn_of_notMem h', door_same, side_far_sgn, mul_one]
        · simp only [mul_sgn, ofPerm_perm, ofPerm_sgn, side_sgn_self, L.part_sgn_of_mem h0,
            L.part_sgn_of_notMem h', door_other b hj', mul_one]
    · have hk' : k ∉ ({0} : Set ℕ) := hk
      simp only [mul_sgn, ofPerm_perm, ofPerm_sgn, side_sgn_self, L.part_sgn_of_notMem hk',
        door_succ b j hk, side_far_sgn, mul_one]

end GroupApproximation.TwoTapes.Lamps
