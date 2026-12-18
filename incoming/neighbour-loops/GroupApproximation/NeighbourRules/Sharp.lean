import GroupApproximation.NeighbourRules.Loops
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# The condition in the lemma on loops is sharp

The lemma on loops (`sum_along_ringAt_le`) asks that a ring moves a place by at most `l`, where `l`
is the constant of the shift.  For every `l ≥ 0` it fails if a ring may move a place by `l + 1`
(`condition_sharp`).

The example has no later rings.  The profile is 0 up to the place 1 and `l + 1` from the place 2 on.
The rule lifts a place to its right neighbour, but by at most `l + 1`.  The places are 0 and 1.  A
step that raises 1 has the weight 1 if the distance is at least 0 before it and 0 stays, or if the
distance is at least 1 before it and 0 rises, too; otherwise it has no weight.  These are the
weights of the function that is 0 up to 0 and 1 after it.

Only the ring at 1 changes the profile.  With the rings on the path the sum is `2 * l + 1`, with the
rings before the shift it is `2 * l + 2`; what is proved here is the inequality between the two.
-/

set_option autoImplicit false

open Finset (Ico Icc Ioc)

namespace GroupApproximation.NeighbourRules.Sharp

/-! ### The example -/

/-- A place rises to its right neighbour, but by at most `R`. -/
def riseBy (R _a b c : ℤ) : ℤ :=
  min (b + R) (max b c)

/-- The rule of the example. -/
def rise (R : ℤ) : Rule where
  g := riseBy R
  mono := by
    intro a a' b b' c c' _ hb hc
    unfold riseBy
    omega
  add := by
    intro a b c t
    unfold riseBy
    omega

theorem rise_within {R : ℤ} (hR : 0 ≤ R) : (rise R).Within R where
  near a b c := by
    change |riseBy R a b c - b| ≤ R
    unfold riseBy
    exact abs_le.2 ⟨by omega, by omega⟩
  up {a b} c _ := by
    change b ≤ riseBy R a b c
    unfold riseBy
    omega
  down a {b c} h := by
    change riseBy R a b c ≤ b
    unfold riseBy
    omega

/-- The profile of the example: one jump of the height `l + 1`. -/
def jump (l : ℤ) : ℤ → ℤ := fun q ↦ if q ≤ 1 then 0 else l + 1

theorem jump_le {l q : ℤ} (hq : q ≤ 1) : jump l q = 0 :=
  if_pos hq

theorem jump_gt {l q : ℤ} (hq : 1 < q) : jump l q = l + 1 :=
  if_neg (not_le.2 hq)

theorem jump_mono {l : ℤ} (hl : 0 ≤ l) : Monotone (jump l) := by
  intro q q' h
  unfold jump
  split_ifs <;> omega

/-- The weight of a step that raises the place 1 alone. -/
noncomputable def alone : ℤ → ℝ := fun x ↦ if 0 ≤ x then 1 else 0

/-- The weight of a step that raises both places. -/
noncomputable def both : ℤ → ℝ := fun x ↦ if 1 ≤ x then 1 else 0

theorem alone_of_le {x : ℤ} (hx : 0 ≤ x) : alone x = 1 :=
  if_pos hx

theorem alone_of_lt {x : ℤ} (hx : x < 0) : alone x = 0 :=
  if_neg (not_le.2 hx)

theorem both_of_le {x : ℤ} (hx : 1 ≤ x) : both x = 1 :=
  if_pos hx

theorem both_of_lt {x : ℤ} (hx : x < 1) : both x = 0 :=
  if_neg (not_le.2 hx)

theorem alone_nonneg (x : ℤ) : 0 ≤ alone x := by
  rcases lt_or_ge x 0 with hx | hx
  · rw [alone_of_lt hx]
  · rw [alone_of_le hx]
    exact zero_le_one

theorem interlaced : Interlaced alone both where
  both_le d := by
    rcases lt_or_ge d 1 with hd | hd
    · rw [both_of_lt hd]
      exact alone_nonneg d
    · rw [both_of_le hd, alone_of_le (by omega)]
  le_both d := by
    rcases lt_or_ge d 0 with hd | hd
    · rw [alone_of_lt hd, both_of_lt (by omega)]
    · rw [alone_of_le hd, both_of_le (by omega)]

/-! ### The stages -/

variable {l : ℤ}

/-- The weights of the example along one stage. -/
noncomputable abbrev part (l : ℤ) (L : List (Rule × ℤ)) (h : ℤ → ℤ) (r : ℤ) : ℝ :=
  stage l (weightAfter L alone both 0 1) h r

theorem part_eq_zero {L : List (Rule × ℤ)} {h : ℤ → ℤ} {r : ℤ}
    (c : ∀ x, h r ≤ x → x < h (r + 1) + l →
      rings L (shift l h r (x + 1)) 1 = rings L (shift l h r x) 1) : part l L h r = 0 :=
  Finset.sum_eq_zero fun x hx ↦
    weight_of_eq (c x (Finset.mem_Ico.1 hx).1 (Finset.mem_Ico.1 hx).2)

/-- If the place 1 is seen only in its own stage, this stage is the whole integral. -/
theorem along_eq_part {L : List (Rule × ℤ)} {h : ℤ → ℤ} (h₀ : part l L h (-1) = 0)
    (h₁ : part l L h 0 = 0) (h₂ : part l L h 2 = 0) :
    along l L alone both 0 1 (-1) 2 h = part l L h 1 := by
  have e : Icc (-1 : ℤ) 2 = {-1, 0, 1, 2} := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
    omega
  have s : along l L alone both 0 1 (-1) 2 h =
      part l L h (-1) + (part l L h 0 + (part l L h 1 + part l L h 2)) := by
    rw [along, e, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
  rw [s, h₀, h₁, h₂, zero_add, zero_add, add_zero]

theorem shift_zero (h : ℤ → ℤ) (x : ℤ) : shift l h 1 x 0 = h 1 + l :=
  shift_lt (show (0 : ℤ) < 1 by decide)

/-- Without later rings. -/
theorem along_nil (h : ℤ → ℤ) : along l [] alone both 0 1 (-1) 2 h = part l [] h 1 :=
  along_eq_part
    (part_eq_zero fun x _ _ ↦ show shift l h (-1) (x + 1) 1 = shift l h (-1) x 1 from
      shift_ne (by decide) x)
    (part_eq_zero fun x _ _ ↦ show shift l h 0 (x + 1) 1 = shift l h 0 x 1 from
      shift_ne (by decide) x)
    (part_eq_zero fun x _ _ ↦ show shift l h 2 (x + 1) 1 = shift l h 2 x 1 from
      shift_ne (by decide) x)

theorem weight_nil (h : ℤ → ℤ) (x : ℤ) :
    weightAfter [] alone both 0 1 (shift l h 1 x) (shift l h 1 (x + 1)) =
      alone (x - (h 1 + l)) := by
  have e : shift l h 1 (x + 1) 1 = shift l h 1 x 1 + 1 := by rw [shift_self, shift_self]
  have e' : shift l h 1 (x + 1) 0 = shift l h 1 x 0 := by rw [shift_zero, shift_zero]
  change weight alone both 0 1 (shift l h 1 x) (shift l h 1 (x + 1)) = _
  rw [weight_alone e e', shift_self, shift_zero]

/-! ### The three rings before the shift -/

theorem ringAt_zero (hl : 0 ≤ l) : (rise (l + 1)).ringAt 0 (jump l) = jump l := by
  funext q
  by_cases hq : q = 0
  · rw [hq, Rule.ring_self, jump_le (show (0 : ℤ) - 1 ≤ 1 by decide),
      jump_le (show (0 : ℤ) ≤ 1 by decide), jump_le (show (0 : ℤ) + 1 ≤ 1 by decide)]
    change riseBy (l + 1) 0 0 0 = 0
    unfold riseBy
    omega
  · exact Rule.ring_ne _ hq _

theorem ringAt_two (hl : 0 ≤ l) : (rise (l + 1)).ringAt 2 (jump l) = jump l := by
  funext q
  by_cases hq : q = 2
  · rw [hq, Rule.ring_self, jump_gt (show (1 : ℤ) < 2 by decide),
      jump_gt (show (1 : ℤ) < 2 + 1 by decide)]
    change riseBy (l + 1) (jump l (2 - 1)) (l + 1) (l + 1) = l + 1
    unfold riseBy
    omega
  · exact Rule.ring_ne _ hq _

/-- After the ring at 1 the places 0 and 1 are too close on the whole path. -/
theorem part_ringAt_one (hl : 0 ≤ l) : part l [] ((rise (l + 1)).ringAt 1 (jump l)) 1 = 0 := by
  have h₁ : (rise (l + 1)).ringAt 1 (jump l) 1 = l + 1 := by
    rw [Rule.ring_self, jump_le (show (1 : ℤ) ≤ 1 by decide),
      jump_gt (show (1 : ℤ) < 1 + 1 by decide)]
    change riseBy (l + 1) (jump l (1 - 1)) 0 (l + 1) = l + 1
    unfold riseBy
    omega
  have h₂ : (rise (l + 1)).ringAt 1 (jump l) (1 + 1) = l + 1 := by
    rw [Rule.ring_ne _ (show (1 : ℤ) + 1 ≠ 1 by decide),
      jump_gt (show (1 : ℤ) < 1 + 1 by decide)]
  refine Finset.sum_eq_zero fun x hx ↦ ?_
  have hx' := (Finset.mem_Ico.1 hx).2
  rw [h₂] at hx'
  rw [weight_nil, h₁]
  exact alone_of_lt (by omega)

/-! ### The three rings on the path -/

/-- The ring at 0 lifts the place 0 to the place 1, as soon as this is higher.  Then both rise
together, from the distance 0. -/
theorem along_zero (hl : 0 ≤ l) :
    along l [(rise (l + 1), 0)] alone both 0 1 (-1) 2 (jump l) = 0 := by
  have q₁ : ∀ r x, rings [(rise (l + 1), 0)] (shift l (jump l) r x) 1 = shift l (jump l) r x 1 :=
    fun r x ↦ (rise (l + 1)).ring_ne (show (1 : ℤ) ≠ 0 by decide) _
  have q₀ : ∀ x, x ≤ l + 1 + l →
      rings [(rise (l + 1), 0)] (shift l (jump l) 1 x) 0 = max l x := fun x hx ↦ by
    have h₁ : rings [(rise (l + 1), 0)] (shift l (jump l) 1 x) 0 =
        riseBy (l + 1) (shift l (jump l) 1 x (-1)) (shift l (jump l) 1 x 0)
          (shift l (jump l) 1 x 1) := (rise (l + 1)).ring_self 0 _
    rw [h₁, shift_self, shift_zero, jump_le (show (1 : ℤ) ≤ 1 by decide)]
    unfold riseBy
    omega
  rw [along_eq_part]
  · refine Finset.sum_eq_zero fun x hx ↦ ?_
    have hx' := (Finset.mem_Ico.1 hx).2
    rw [jump_gt (show (1 : ℤ) < 1 + 1 by decide)] at hx'
    have e : rings [(rise (l + 1), 0)] (shift l (jump l) 1 (x + 1)) 1 =
        rings [(rise (l + 1), 0)] (shift l (jump l) 1 x) 1 + 1 := by
      rw [q₁, q₁, shift_self, shift_self]
    rcases lt_or_ge x l with h | h
    · have e' : rings [(rise (l + 1), 0)] (shift l (jump l) 1 (x + 1)) 0 =
          rings [(rise (l + 1), 0)] (shift l (jump l) 1 x) 0 := by
        rw [q₀ x (by omega), q₀ (x + 1) (by omega)]
        omega
      rw [weightAfter, weight_alone e e', q₁, q₀ x (by omega), shift_self]
      exact alone_of_lt (by omega)
    · have e' : rings [(rise (l + 1), 0)] (shift l (jump l) 1 (x + 1)) 0 =
          rings [(rise (l + 1), 0)] (shift l (jump l) 1 x) 0 + 1 := by
        rw [q₀ x (by omega), q₀ (x + 1) (by omega)]
        omega
      rw [weightAfter, weight_both e e', q₁, q₀ x (by omega), shift_self]
      exact both_of_lt (by omega)
  · exact part_eq_zero fun x _ _ ↦ by rw [q₁, q₁, shift_ne (x := x + 1) (by decide) x]
  · exact part_eq_zero fun x _ _ ↦ by rw [q₁, q₁, shift_ne (x := x + 1) (by decide) x]
  · exact part_eq_zero fun x _ _ ↦ by rw [q₁, q₁, shift_ne (x := x + 1) (by decide) x]

/-- The ring at 2 is not seen. -/
theorem along_two : along l [(rise (l + 1), 2)] alone both 0 1 (-1) 2 (jump l) =
    part l [] (jump l) 1 := by
  have e : weightAfter [(rise (l + 1), 2)] alone both 0 1 = weightAfter [] alone both 0 1 := by
    funext p p'
    exact weight_congr (Rule.ring_ne _ (show (0 : ℤ) ≠ 2 by decide) p)
      (Rule.ring_ne _ (show (1 : ℤ) ≠ 2 by decide) p)
      (Rule.ring_ne _ (show (0 : ℤ) ≠ 2 by decide) p')
      (Rule.ring_ne _ (show (1 : ℤ) ≠ 2 by decide) p')
  rw [← along_nil, along, along, e]

/-- The ring at 1 lifts the place 1 to `l + 1` at once.  So the step from `l` to `l + 1` is missing,
and it has the weight 1. -/
theorem along_one (hl : 0 ≤ l) : along l [(rise (l + 1), 1)] alone both 0 1 (-1) 2 (jump l) <
    part l [] (jump l) 1 := by
  have q : ∀ r x, rings [(rise (l + 1), 1)] (shift l (jump l) r x) 1 =
      riseBy (l + 1) (shift l (jump l) r x 0) (shift l (jump l) r x 1) (shift l (jump l) r x 2) :=
    fun r x ↦ (rise (l + 1)).ring_self 1 _
  have q₀ : ∀ x, rings [(rise (l + 1), 1)] (shift l (jump l) 1 x) 0 = l := fun x ↦ by
    have h₁ : rings [(rise (l + 1), 1)] (shift l (jump l) 1 x) 0 = shift l (jump l) 1 x 0 :=
      (rise (l + 1)).ring_ne (show (0 : ℤ) ≠ 1 by decide) _
    rw [h₁, shift_zero, jump_le (show (1 : ℤ) ≤ 1 by decide), zero_add]
  have q₁ : ∀ x, 0 ≤ x →
      rings [(rise (l + 1), 1)] (shift l (jump l) 1 x) 1 = max x (l + 1) := fun x hx ↦ by
    rw [q, shift_self, shift_gt (show (1 : ℤ) < 2 by decide),
      jump_gt (show (1 : ℤ) < 2 by decide)]
    unfold riseBy
    omega
  have low : ∀ x, 0 ≤ x → x < l + 1 → weightAfter [(rise (l + 1), 1)] alone both 0 1
      (shift l (jump l) 1 x) (shift l (jump l) 1 (x + 1)) = 0 := fun x hx hx' ↦
    weight_of_eq (by
      rw [q₁ x hx, q₁ (x + 1) (by omega)]
      omega)
  rw [along_eq_part]
  · refine Finset.sum_lt_sum (fun x hx ↦ ?_) ⟨l, ?_, ?_⟩
    · have hx' := (Finset.mem_Ico.1 hx).1
      rw [jump_le (show (1 : ℤ) ≤ 1 by decide)] at hx'
      rw [weight_nil, jump_le (show (1 : ℤ) ≤ 1 by decide), zero_add]
      rcases lt_or_ge x (l + 1) with h | h
      · rw [low x hx' h]
        exact alone_nonneg _
      · have e : rings [(rise (l + 1), 1)] (shift l (jump l) 1 (x + 1)) 1 =
            rings [(rise (l + 1), 1)] (shift l (jump l) 1 x) 1 + 1 := by
          rw [q₁ x hx', q₁ (x + 1) (by omega)]
          omega
        rw [weightAfter, weight_alone e ((q₀ _).trans (q₀ _).symm), q₁ x hx', q₀, max_eq_left h]
    · rw [Finset.mem_Ico, jump_le (show (1 : ℤ) ≤ 1 by decide),
        jump_gt (show (1 : ℤ) < 1 + 1 by decide)]
      omega
    · rw [low l hl (by omega), weight_nil, jump_le (show (1 : ℤ) ≤ 1 by decide),
        alone_of_le (by omega)]
      exact zero_lt_one
  · exact part_eq_zero fun x _ _ ↦ by
      rw [q, q, shift_ne (x := x + 1) (show (0 : ℤ) ≠ -1 by decide) x,
        shift_ne (x := x + 1) (show (1 : ℤ) ≠ -1 by decide) x,
        shift_ne (x := x + 1) (show (2 : ℤ) ≠ -1 by decide) x]
  · refine part_eq_zero fun x _ _ ↦ ?_
    rw [q, q, shift_ne (x := x + 1) (show (1 : ℤ) ≠ 0 by decide) x,
      shift_ne (x := x + 1) (show (2 : ℤ) ≠ 0 by decide) x]
    unfold riseBy
    rfl
  · refine part_eq_zero fun x _ hx ↦ ?_
    rw [jump_gt (show (1 : ℤ) < 2 + 1 by decide)] at hx
    have p₁ : ∀ y, shift l (jump l) 2 y 1 = l + 1 + l := fun y ↦ by
      rw [shift_lt (show (1 : ℤ) < 2 by decide), jump_gt (show (1 : ℤ) < 1 + 1 by decide)]
    rw [q, q, p₁, p₁, shift_self, shift_self]
    unfold riseBy
    omega

/-! ### The result -/

/-- **The condition is sharp.**  For every `l ≥ 0` there are a rule that moves a place by at most
`l + 1`, interlaced weights and a nondecreasing profile for which the inequality of the lemma on
loops is false, without any later ring and for the neighbouring places 0 and 1. -/
theorem condition_sharp (hl : 0 ≤ l) :
    ∃ (G : Rule) (α β : ℤ → ℝ) (h : ℤ → ℤ), G.Within (l + 1) ∧ Interlaced α β ∧ Monotone h ∧
      Sees [] (-1) 2 0 ∧ Sees [] (-1) 2 1 ∧
        ∑ k ∈ Ioc (-1) 2, along l [(G, k)] α β 0 1 (-1) 2 h <
          ∑ k ∈ Ioc (-1) 2, along l [] α β 0 1 (-1) 2 (G.ringAt k h) := by
  refine ⟨rise (l + 1), alone, both, jump l, rise_within (by omega), interlaced, jump_mono hl,
    fun p p' hp ↦ hp 0 (by decide) (by decide), fun p p' hp ↦ hp 1 (by decide) (by decide), ?_⟩
  have e : Ioc (-1 : ℤ) 2 = {0, 1, 2} := by
    ext x
    simp only [Finset.mem_Ioc, Finset.mem_insert, Finset.mem_singleton]
    omega
  have three : ∀ f : ℤ → ℝ, ∑ k ∈ Ioc (-1 : ℤ) 2, f k = f 0 + (f 1 + f 2) := fun f ↦ by
    rw [e, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  rw [three, three, along_zero hl, along_two, ringAt_zero hl, ringAt_two hl, along_nil, along_nil,
    part_ringAt_one hl]
  have key := along_one hl
  linarith

end GroupApproximation.NeighbourRules.Sharp
