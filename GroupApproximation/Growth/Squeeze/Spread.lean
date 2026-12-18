import Mathlib
import GroupApproximation.Growth.Frame.Tidy
import GroupApproximation.Growth.Rings.BoxAdjoint
import GroupApproximation.Growth.Squeeze.Shapes
import GroupApproximation.Growth.Squeeze.SizeBound

/-!
# The variance for every asymmetry, from the one for `c = 0`

A front of the box of size `L + 1` is given by its `2 * L + 2` steps in the box and by half of its
height at the site `0` (`state`, `eq_state`).  In these coordinates the exclusion process in the box
is the rule of the shapes with flips in `Shapes.lean`:

* a flip at an inner site exchanges the two steps next to it (`flip_state`);
* a move at an end turns the step there (`end_state`, `end_stay`);
* so the two generators agree (`gen_state`).

`comparison_box` is the statement `Variance.Comparison`: the mean of `(h_T(0) - k) ^ 2` for the
rates `1 + c` and `c` is at most `1 + 2 * c` times that for the rates `1` and `0`. -/

set_option autoImplicit false

open Finset
open scoped Nat

namespace GroupApproximation.Growth.Squeeze

open Corner

/-- The front with the steps `x.1` in the box and the height `2 * x.2` at the site `0`. -/
def state (L : ℕ) (x : (Fin (2 * L + 1 + 1) → Bool) × ℤ) : Front :=
  (cornerFront L x.1).shift x.2

theorem state_zero (L : ℕ) (x : (Fin (2 * L + 1 + 1) → Bool) × ℤ) : state L x 0 = 2 * x.2 := by
  change cornerFront L x.1 0 + 2 * x.2 = 2 * x.2
  rw [cornerFront_zero, zero_add]

theorem tidy_state (L : ℕ) (x : (Fin (2 * L + 1 + 1) → Bool) × ℤ) : Tidy (L + 1) (state L x) := by
  intro z hz
  have h := tidy_cornerFront L x.1 z hz
  change cornerFront L x.1 (z + 1) + 2 * x.2 =
    cornerFront L x.1 z + 2 * x.2 + if Even z then 1 else -1
  rw [h]
  ring

/-- Step `j` goes from the site `j - (L + 1)` to the next one. -/
theorem state_step (L : ℕ) (x : (Fin (2 * L + 1 + 1) → Bool) × ℤ) (j : Fin (2 * L + 1 + 1)) :
    state L x (((j : ℕ) : ℤ) - ((L : ℤ) + 1) + 1) =
      state L x (((j : ℕ) : ℤ) - ((L : ℤ) + 1)) + sgn (x.1 j) := by
  have hj := j.isLt
  obtain ⟨y, hy⟩ : ∃ y : ℤ, y = ((j : ℕ) : ℤ) - ((L : ℤ) + 1) := ⟨_, rfl⟩
  rw [← hy]
  have a1 : -((L : ℤ) + 1) ≤ y := by omega
  have a2 : y ≤ (L : ℤ) + 1 := by omega
  have a3 : -((L : ℤ) + 1) ≤ y + 1 := by omega
  have a4 : y + 1 ≤ (L : ℤ) + 1 := by omega
  have h1 := site_val L y
  have h2 := site_val L (y + 1)
  rw [clamp_inside a1 a2] at h1
  rw [clamp_inside a3 a4] at h2
  have n1 : ((site L y : Fin (2 * L + 1 + 2)) : ℕ) = (j : ℕ) := by omega
  have n2 : ((site L (y + 1) : Fin (2 * L + 1 + 2)) : ℕ) = (j : ℕ) + 1 := by omega
  have e1 : site L y = j.castSucc := Fin.ext n1
  have e2 : site L (y + 1) = j.succ := Fin.ext n2
  change cornerFront L x.1 (y + 1) + 2 * x.2 = cornerFront L x.1 y + 2 * x.2 + sgn (x.1 j)
  rw [cornerFront_apply L x.1 a3 a4, cornerFront_apply L x.1 a1 a2, e1, e2, walk_succ]
  ring

/-- A front of the box is given by its steps in the box and its height at the site `0`. -/
theorem eq_state {L : ℕ} {h : Front} (ht : Tidy (L + 1) h)
    {x : (Fin (2 * L + 1 + 1) → Bool) × ℤ}
    (hs : ∀ j : Fin (2 * L + 1 + 1), h (((j : ℕ) : ℤ) - ((L : ℤ) + 1) + 1) =
      h (((j : ℕ) : ℤ) - ((L : ℤ) + 1)) + sgn (x.1 j)) (h0 : h 0 = 2 * x.2) : h = state L x := by
  have h1 : ∀ r : ℕ, r ≤ 2 * L + 1 + 1 →
      h ((r : ℤ) - ((L : ℤ) + 1)) - state L x ((r : ℤ) - ((L : ℤ) + 1)) =
        h (0 - ((L : ℤ) + 1)) - state L x (0 - ((L : ℤ) + 1)) := by
    intro r
    induction r with
    | zero =>
      intro _
      rw [Nat.cast_zero]
    | succ r ih =>
      intro hr
      have h2 := ih (by omega)
      have h3 : h ((r : ℤ) - ((L : ℤ) + 1) + 1) =
          h ((r : ℤ) - ((L : ℤ) + 1)) + sgn (x.1 ⟨r, by omega⟩) := hs ⟨r, by omega⟩
      have h4 : state L x ((r : ℤ) - ((L : ℤ) + 1) + 1) =
          state L x ((r : ℤ) - ((L : ℤ) + 1)) + sgn (x.1 ⟨r, by omega⟩) :=
        state_step L x ⟨r, by omega⟩
      have e : ((r + 1 : ℕ) : ℤ) - ((L : ℤ) + 1) = (r : ℤ) - ((L : ℤ) + 1) + 1 := by
        push_cast
        ring
      rw [e, h3, h4]
      linarith
  have h5 := h1 (L + 1) (by omega)
  have e : ((L + 1 : ℕ) : ℤ) - ((L : ℤ) + 1) = 0 := by
    push_cast
    ring
  rw [e, h0, state_zero, sub_self] at h5
  refine ht.ext (tidy_state L x) fun z hz1 hz2 ↦ ?_
  obtain ⟨r, hr⟩ : ∃ r : ℕ, z = (r : ℤ) - ((L : ℤ) + 1) :=
    ⟨(z + ((L : ℤ) + 1)).toNat, by omega⟩
  have h6 := h1 r (by omega)
  rw [← hr, ← h5] at h6
  exact sub_eq_zero.1 h6

/-! ### Flips at the inner sites -/

section Inner

variable (L : ℕ) (σ : Fin (2 * L + 1 + 1) → Bool) (v : ℤ) (i : Fin (2 * L + 1))

/-- The two steps next to the site `i - L`. -/
theorem state_steps : state L (σ, v) (((i : ℕ) : ℤ) - L) =
      state L (σ, v) (((i : ℕ) : ℤ) - L - 1) + sgn (σ i.castSucc) ∧
    state L (σ, v) (((i : ℕ) : ℤ) - L + 1) =
      state L (σ, v) (((i : ℕ) : ℤ) - L) + sgn (σ i.succ) := by
  have h1 : state L (σ, v) (((i : ℕ) : ℤ) - ((L : ℤ) + 1) + 1) =
      state L (σ, v) (((i : ℕ) : ℤ) - ((L : ℤ) + 1)) + sgn (σ i.castSucc) :=
    state_step L (σ, v) i.castSucc
  have h2 : state L (σ, v) ((((i : ℕ) + 1 : ℕ) : ℤ) - ((L : ℤ) + 1) + 1) =
      state L (σ, v) ((((i : ℕ) + 1 : ℕ) : ℤ) - ((L : ℤ) + 1)) + sgn (σ i.succ) :=
    state_step L (σ, v) i.succ
  have e1 : ((i : ℕ) : ℤ) - ((L : ℤ) + 1) + 1 = ((i : ℕ) : ℤ) - L := by ring
  have e2 : ((i : ℕ) : ℤ) - ((L : ℤ) + 1) = ((i : ℕ) : ℤ) - L - 1 := by ring
  have e3 : (((i : ℕ) + 1 : ℕ) : ℤ) - ((L : ℤ) + 1) = ((i : ℕ) : ℤ) - L := by
    push_cast
    ring
  rw [e1, e2] at h1
  rw [e3] at h2
  exact ⟨h1, h2⟩

/-- **A flip exchanges the two steps next to the site.** -/
theorem flip_state : (state L (σ, v)).flip (((i : ℕ) : ℤ) - L) =
    state L (lineFlip (Sum.inl i) σ,
      v + lineSign (Sum.inl i) σ * lineLift ⟨L, by omega⟩ (Sum.inl i)) := by
  have hi := i.isLt
  obtain ⟨s1, s2⟩ := state_steps L σ v i
  have s0 := lineSign_inner i σ
  have z0 : state L (σ, v) 0 = 2 * v := state_zero L (σ, v)
  have ht := tidy_state L (σ, v)
  have step := state_step L (σ, v)
  obtain ⟨h, hh⟩ : ∃ h, h = state L (σ, v) := ⟨_, rfl⟩
  rw [← hh] at s1 s2 z0 ht step ⊢
  refine eq_state (ht.flip (by omega) (by omega)) (fun j ↦ ?_) ?_
  · change h.flip _ _ = h.flip _ _ + sgn (σ (Equiv.swap i.castSucc i.succ j))
    by_cases h1 : j = i.castSucc
    · have e : ((j : ℕ) : ℤ) = ((i : ℕ) : ℤ) := by
        subst h1
        rfl
      have e1 : ((j : ℕ) : ℤ) - ((L : ℤ) + 1) + 1 = ((i : ℕ) : ℤ) - L := by omega
      have e2 : ((j : ℕ) : ℤ) - ((L : ℤ) + 1) = ((i : ℕ) : ℤ) - L - 1 := by omega
      have e3 : ((i : ℕ) : ℤ) - L - 1 ≠ ((i : ℕ) : ℤ) - L := by omega
      rw [e1, e2, Front.flip_self, Front.flip_of_ne e3, h1, Equiv.swap_apply_left]
      omega
    · by_cases h2 : j = i.succ
      · have e : ((j : ℕ) : ℤ) = ((i : ℕ) : ℤ) + 1 := by
          subst h2
          exact Nat.cast_succ _
        have e1 : ((j : ℕ) : ℤ) - ((L : ℤ) + 1) = ((i : ℕ) : ℤ) - L := by omega
        have e2 : ((i : ℕ) : ℤ) - L + 1 ≠ ((i : ℕ) : ℤ) - L := by omega
        rw [e1, Front.flip_of_ne e2, Front.flip_self, h2, Equiv.swap_apply_right]
        omega
      · have h3 : (j : ℕ) ≠ (i : ℕ) := fun e ↦ h1 (Fin.ext e)
        have h4 : (j : ℕ) ≠ (i : ℕ) + 1 := fun e ↦ h2 (Fin.ext e)
        have e1 : ((j : ℕ) : ℤ) - ((L : ℤ) + 1) + 1 ≠ ((i : ℕ) : ℤ) - L := by omega
        have e2 : ((j : ℕ) : ℤ) - ((L : ℤ) + 1) ≠ ((i : ℕ) : ℤ) - L := by omega
        rw [Front.flip_of_ne e1, Front.flip_of_ne e2, Equiv.swap_apply_of_ne_of_ne h1 h2]
        exact step j
  · change h.flip _ 0 = 2 * (v + lineSign (Sum.inl i) σ *
      if i = (⟨L, by omega⟩ : Fin (2 * L + 1)) then 1 else 0)
    by_cases h1 : i = (⟨L, by omega⟩ : Fin (2 * L + 1))
    · have e : ((i : ℕ) : ℤ) - L = 0 := by
        rw [h1]
        exact sub_self _
      rw [e] at s1 s2 ⊢
      rw [if_pos h1, mul_one, Front.flip_self]
      omega
    · have e : (0 : ℤ) ≠ ((i : ℕ) : ℤ) - L := fun e ↦ h1 (Fin.ext (by
        change (i : ℕ) = L
        omega))
      rw [if_neg h1, mul_zero, add_zero, Front.flip_of_ne e]
      exact z0

theorem valley_state :
    (state L (σ, v)).Valley (((i : ℕ) : ℤ) - L) ↔ lineSign (Sum.inl i) σ = 1 := by
  obtain ⟨s1, s2⟩ := state_steps L σ v i
  have s0 := lineSign_inner i σ
  have h1 := sign_or (σ i.succ)
  have h2 := sign_or (σ i.castSucc)
  unfold Front.Valley
  omega

theorem peak_state :
    (state L (σ, v)).Peak (((i : ℕ) : ℤ) - L) ↔ lineSign (Sum.inl i) σ = -1 := by
  obtain ⟨s1, s2⟩ := state_steps L σ v i
  have s0 := lineSign_inner i σ
  have h1 := sign_or (σ i.succ)
  have h2 := sign_or (σ i.castSucc)
  unfold Front.Peak
  omega

/-- What an inner site adds to the generator. -/
theorem inner_term (g : Front → ℝ) (p q : ℝ) :
    p * (g ((state L (σ, v)).up (((i : ℕ) : ℤ) - L)) - g (state L (σ, v))) +
        q * (g ((state L (σ, v)).down (((i : ℕ) : ℤ) - L)) - g (state L (σ, v))) =
      ((p + q) / 2 + (p - q) / 2 * (lineSign (Sum.inl i) σ : ℝ)) *
        (g (state L (lineFlip (Sum.inl i) σ,
          v + lineSign (Sum.inl i) σ * lineLift ⟨L, by omega⟩ (Sum.inl i))) -
            g (state L (σ, v))) := by
  have h1 := valley_state L σ v i
  have h2 := peak_state L σ v i
  rw [← flip_state L σ v i]
  rcases lineSign_cases (Sum.inl i) σ with e | e | e
  · have h3 : ¬ (state L (σ, v)).Valley (((i : ℕ) : ℤ) - L) := fun h ↦ by
      have h4 := h1.1 h
      omega
    have h4 : ¬ (state L (σ, v)).Peak (((i : ℕ) : ℤ) - L) := fun h ↦ by
      have h5 := h2.1 h
      omega
    have u : (state L (σ, v)).up (((i : ℕ) : ℤ) - L) = state L (σ, v) := if_neg h3
    have d : (state L (σ, v)).down (((i : ℕ) : ℤ) - L) = state L (σ, v) := if_neg h4
    have f : (state L (σ, v)).flip (((i : ℕ) : ℤ) - L) = state L (σ, v) := by
      rw [flip_state, lineFlip_of_zero _ _ e, e, zero_mul, add_zero]
    rw [u, d, f]
    ring
  · have h4 : ¬ (state L (σ, v)).Peak (((i : ℕ) : ℤ) - L) := fun h ↦ by
      have h5 := h2.1 h
      omega
    have u : (state L (σ, v)).up (((i : ℕ) : ℤ) - L) =
        (state L (σ, v)).flip (((i : ℕ) : ℤ) - L) := if_pos (h1.2 e)
    have d : (state L (σ, v)).down (((i : ℕ) : ℤ) - L) = state L (σ, v) := if_neg h4
    rw [u, d, e, Int.cast_one]
    ring
  · have h3 : ¬ (state L (σ, v)).Valley (((i : ℕ) : ℤ) - L) := fun h ↦ by
      have h4 := h1.1 h
      omega
    have u : (state L (σ, v)).up (((i : ℕ) : ℤ) - L) = state L (σ, v) := if_neg h3
    have d : (state L (σ, v)).down (((i : ℕ) : ℤ) - L) =
        (state L (σ, v)).flip (((i : ℕ) : ℤ) - L) := if_pos (h2.2 e)
    rw [u, d, e, Int.cast_neg, Int.cast_one]
    ring

end Inner

/-- The inner sites of the box, counted from the left. -/
theorem sum_inner (L : ℕ) (f : ℤ → ℝ) :
    ∑ y : Inner (L + 1), f y = ∑ i : Fin (2 * L + 1), f (((i : ℕ) : ℤ) - L) := by
  have hm : ∀ i : Fin (2 * L + 1),
      ((i : ℕ) : ℤ) - L ∈ Ioo (-((L + 1 : ℕ) : ℤ)) ((L + 1 : ℕ) : ℤ) := by
    intro i
    have hi := i.isLt
    exact mem_Ioo.2 ⟨by omega, by omega⟩
  refine (Fintype.sum_bijective
    (fun i : Fin (2 * L + 1) ↦ (⟨((i : ℕ) : ℤ) - L, hm i⟩ : Inner (L + 1))) ⟨?_, ?_⟩ _ _
    fun i ↦ rfl).symm
  · intro i j h
    have h1 : ((i : ℕ) : ℤ) - L = ((j : ℕ) : ℤ) - L := congrArg Subtype.val h
    exact Fin.ext (by omega)
  · rintro ⟨y, hy⟩
    have h := mem_Ioo.1 hy
    have e : (((y + L).toNat : ℕ) : ℤ) - L = y := by omega
    exact ⟨⟨(y + L).toNat, by omega⟩, Subtype.ext e⟩

/-! ### Moves at the two ends -/

section Ends

variable (L : ℕ) (σ : Fin (2 * L + 1 + 1) → Bool) (v : ℤ)

theorem state_left : state L (σ, v) (-((L + 1 : ℕ) : ℤ) + 1) =
    state L (σ, v) (-((L + 1 : ℕ) : ℤ)) + sgn (σ 0) := by
  have h : state L (σ, v) (((0 : ℕ) : ℤ) - ((L : ℤ) + 1) + 1) =
      state L (σ, v) (((0 : ℕ) : ℤ) - ((L : ℤ) + 1)) + sgn (σ 0) := state_step L (σ, v) 0
  have e : ((0 : ℕ) : ℤ) - ((L : ℤ) + 1) = -((L + 1 : ℕ) : ℤ) := by
    push_cast
    ring
  rwa [e] at h

theorem state_right : state L (σ, v) ((L + 1 : ℕ) : ℤ) =
    state L (σ, v) (((L + 1 : ℕ) : ℤ) - 1) + sgn (σ (Fin.last (2 * L + 1))) := by
  have h : state L (σ, v) (((2 * L + 1 : ℕ) : ℤ) - ((L : ℤ) + 1) + 1) =
      state L (σ, v) (((2 * L + 1 : ℕ) : ℤ) - ((L : ℤ) + 1)) + sgn (σ (Fin.last (2 * L + 1))) :=
    state_step L (σ, v) (Fin.last (2 * L + 1))
  have e1 : ((2 * L + 1 : ℕ) : ℤ) - ((L : ℤ) + 1) + 1 = ((L + 1 : ℕ) : ℤ) := by
    push_cast
    ring
  have e2 : ((2 * L + 1 : ℕ) : ℤ) - ((L : ℤ) + 1) = ((L + 1 : ℕ) : ℤ) - 1 := by
    push_cast
    ring
  rwa [e1, e2] at h

/-- The move at the left end that fits to the first step turns this step. -/
theorem left_state : (state L (σ, v)).liftLeft (-((L + 1 : ℕ) : ℤ)) (sgn (σ 0)) =
    state L (turn 0 σ, v) := by
  have s := state_left L σ v
  have z0 : state L (σ, v) 0 = 2 * v := state_zero L (σ, v)
  have ht := tidy_state L (σ, v)
  have step := state_step L (σ, v)
  obtain ⟨h, hh⟩ : ∃ h, h = state L (σ, v) := ⟨_, rfl⟩
  rw [← hh] at s z0 ht step ⊢
  refine eq_state (ht.liftLeft (by omega) _) (fun j ↦ ?_) ?_
  · change h.liftLeft _ _ _ = h.liftLeft _ _ _ + sgn (turn 0 σ j)
    rw [Front.liftLeft_apply, Front.liftLeft_apply]
    by_cases h1 : j = 0
    · have e : ((j : ℕ) : ℤ) - ((L : ℤ) + 1) = -((L + 1 : ℕ) : ℤ) := by
        rw [h1]
        change ((0 : ℕ) : ℤ) - ((L : ℤ) + 1) = -((L + 1 : ℕ) : ℤ)
        omega
      have e1 : ¬ -((L + 1 : ℕ) : ℤ) + 1 ≤ -((L + 1 : ℕ) : ℤ) := by omega
      have e2 : -((L + 1 : ℕ) : ℤ) ≤ -((L + 1 : ℕ) : ℤ) := le_rfl
      rw [e, if_neg e1, if_pos e2, if_pos s, h1, turn_self, sgn_not, sub_self]
      omega
    · have h2 : (j : ℕ) ≠ 0 := fun e ↦ h1 (Fin.ext e)
      have e1 : ¬ ((j : ℕ) : ℤ) - ((L : ℤ) + 1) + 1 ≤ -((L + 1 : ℕ) : ℤ) := by omega
      have e2 : ¬ ((j : ℕ) : ℤ) - ((L : ℤ) + 1) ≤ -((L + 1 : ℕ) : ℤ) := by omega
      rw [if_neg e1, if_neg e2, turn_of_ne h1]
      exact step j
  · have e1 : ¬ (0 : ℤ) ≤ -((L + 1 : ℕ) : ℤ) := by omega
    rw [Front.liftLeft_apply, if_neg e1]
    exact z0

/-- The other move at the left end does nothing. -/
theorem left_stay : (state L (σ, v)).liftLeft (-((L + 1 : ℕ) : ℤ)) (-sgn (σ 0)) =
    state L (σ, v) := by
  by_contra hne
  have s := state_left L σ v
  have h1 := (Front.liftLeft_of_tidy (N := L + 1) (s := -sgn (σ 0)) (by omega)
    (tidy_state L (σ, v)) rfl fun e ↦ hne e.symm).2.1
  have h2 := sign_or (σ 0)
  omega

/-- The move at the right end that fits to the last step turns this step. -/
theorem right_state : (state L (σ, v)).liftRight ((L + 1 : ℕ) : ℤ)
    (-sgn (σ (Fin.last (2 * L + 1)))) = state L (turn (Fin.last (2 * L + 1)) σ, v) := by
  have s := state_right L σ v
  have z0 : state L (σ, v) 0 = 2 * v := state_zero L (σ, v)
  have ht := tidy_state L (σ, v)
  have step := state_step L (σ, v)
  obtain ⟨h, hh⟩ : ∃ h, h = state L (σ, v) := ⟨_, rfl⟩
  rw [← hh] at s z0 ht step ⊢
  have s' : h (((L + 1 : ℕ) : ℤ) - 1) =
      h ((L + 1 : ℕ) : ℤ) + -sgn (σ (Fin.last (2 * L + 1))) := by omega
  refine eq_state (ht.liftRight (by omega) _) (fun j ↦ ?_) ?_
  · change h.liftRight _ _ _ = h.liftRight _ _ _ + sgn (turn (Fin.last (2 * L + 1)) σ j)
    have hj := j.isLt
    rw [Front.liftRight_apply, Front.liftRight_apply]
    by_cases h1 : j = Fin.last (2 * L + 1)
    · have h2 : (j : ℕ) = 2 * L + 1 := by
        rw [h1]
        rfl
      have e : ((j : ℕ) : ℤ) - ((L : ℤ) + 1) + 1 = ((L + 1 : ℕ) : ℤ) := by omega
      have e' : ((j : ℕ) : ℤ) - ((L : ℤ) + 1) = ((L + 1 : ℕ) : ℤ) - 1 := by omega
      have e1 : ¬ ((L + 1 : ℕ) : ℤ) ≤ ((L + 1 : ℕ) : ℤ) - 1 := by omega
      have e2 : ((L + 1 : ℕ) : ℤ) ≤ ((L + 1 : ℕ) : ℤ) := le_rfl
      rw [e, e', if_neg e1, if_pos e2, if_pos s', h1, turn_self, sgn_not, sub_self]
      omega
    · have h2 : (j : ℕ) ≠ 2 * L + 1 := fun e ↦ h1 (Fin.ext e)
      have e1 : ¬ ((L + 1 : ℕ) : ℤ) ≤ ((j : ℕ) : ℤ) - ((L : ℤ) + 1) + 1 := by omega
      have e2 : ¬ ((L + 1 : ℕ) : ℤ) ≤ ((j : ℕ) : ℤ) - ((L : ℤ) + 1) := by omega
      rw [if_neg e1, if_neg e2, turn_of_ne h1]
      exact step j
  · have e1 : ¬ ((L + 1 : ℕ) : ℤ) ≤ 0 := by omega
    rw [Front.liftRight_apply, if_neg e1]
    exact z0

/-- The other move at the right end does nothing. -/
theorem right_stay : (state L (σ, v)).liftRight ((L + 1 : ℕ) : ℤ)
    (sgn (σ (Fin.last (2 * L + 1)))) = state L (σ, v) := by
  by_contra hne
  have s := state_right L σ v
  have h1 := (Front.liftRight_of_tidy (N := L + 1) (s := sgn (σ (Fin.last (2 * L + 1)))) (by omega)
    (tidy_state L (σ, v)) rfl fun e ↦ hne e.symm).2.1
  have h2 := sign_or (σ (Fin.last (2 * L + 1)))
  omega

theorem stepUp_zero : stepUp 0 = 1 / 2 := by
  rw [stepUp, Real.exp_zero, Real.cosh_zero, mul_one]

/-- What the left end adds to the generator. -/
theorem left_term (g : Front → ℝ) (p q : ℝ) :
    p * stepUp (-0) * (g ((state L (σ, v)).liftLeft (-((L + 1 : ℕ) : ℤ)) 1) - g (state L (σ, v))) +
        q * stepUp 0 *
          (g ((state L (σ, v)).liftLeft (-((L + 1 : ℕ) : ℤ)) (-1)) - g (state L (σ, v))) =
      1 / 2 * ((p + q) / 2 + (p - q) / 2 * (sgn (σ 0) : ℝ)) *
        (g (state L (turn 0 σ, v)) - g (state L (σ, v))) := by
  have h1 := left_state L σ v
  have h2 := left_stay L σ v
  rw [neg_zero, stepUp_zero]
  rcases sign_or (σ 0) with e | e
  · rw [e] at h1 h2
    rw [h1, h2, e, Int.cast_one]
    ring
  · rw [e] at h1 h2
    rw [neg_neg] at h2
    rw [h1, h2, e, Int.cast_neg, Int.cast_one]
    ring

/-- What the right end adds to the generator. -/
theorem right_term (g : Front → ℝ) (p q : ℝ) :
    p * stepUp 0 * (g ((state L (σ, v)).liftRight ((L + 1 : ℕ) : ℤ) 1) - g (state L (σ, v))) +
        q * stepUp (-0) *
          (g ((state L (σ, v)).liftRight ((L + 1 : ℕ) : ℤ) (-1)) - g (state L (σ, v))) =
      1 / 2 * ((p + q) / 2 + (p - q) / 2 * ((-sgn (σ (Fin.last (2 * L + 1))) : ℤ) : ℝ)) *
        (g (state L (turn (Fin.last (2 * L + 1)) σ, v)) - g (state L (σ, v))) := by
  have h1 := right_state L σ v
  have h2 := right_stay L σ v
  rw [neg_zero, stepUp_zero]
  rcases sign_or (σ (Fin.last (2 * L + 1))) with e | e
  · rw [e] at h1 h2
    rw [h1, h2, e, Int.cast_neg, Int.cast_one]
    ring
  · rw [e] at h1 h2
    rw [neg_neg] at h1
    rw [h1, h2, e, neg_neg, Int.cast_one]
    ring

end Ends

/-! ### The two rules agree -/

/-- The shapes of the box of size `L + 1`; the site `0` lies between the steps `L` and `L + 1`. -/
noncomputable abbrev boxFlips (L : ℕ) :
    Variance.Flips (Fin (2 * L + 1 + 1) → Bool) (Fin (2 * L + 1) ⊕ Bool) :=
  lineFlips (2 * L + 1) ⟨L, by omega⟩

/-- **The exclusion process in the box is the rule of the shapes.** -/
theorem gen_state (L m : ℕ) (p q : ℝ) (g : Front → ℝ) (x : (Fin (2 * L + 1 + 1) → Bool) × ℤ) :
    ((boxFlips L).rule p q).gen (fun y ↦ g (state L y)) x =
      (boxRule (L + 1) m 0 0 p q 0).gen g (state L x) := by
  obtain ⟨σ, v⟩ := x
  -- the generator of the shapes
  have h1 : ((boxFlips L).rule p q).gen (fun y ↦ g (state L y)) (σ, v) =
      ∑ i : Fin (2 * L + 1), ((p + q) / 2 + (p - q) / 2 * (lineSign (Sum.inl i) σ : ℝ)) *
          (g (state L (lineFlip (Sum.inl i) σ,
            v + lineSign (Sum.inl i) σ * lineLift ⟨L, by omega⟩ (Sum.inl i))) -
              g (state L (σ, v))) +
        (1 / 2 * ((p + q) / 2 + (p - q) / 2 * ((-sgn (σ (Fin.last (2 * L + 1))) : ℤ) : ℝ)) *
            (g (state L (turn (Fin.last (2 * L + 1)) σ, v)) - g (state L (σ, v))) +
          1 / 2 * ((p + q) / 2 + (p - q) / 2 * (sgn (σ 0) : ℝ)) *
            (g (state L (turn 0 σ, v)) - g (state L (σ, v)))) := by
    rw [Variance.Flips.gen_rule, Fintype.sum_sum_type, Fintype.sum_bool]
    refine congrArg₂ (· + ·) (sum_congr rfl fun i _ ↦ ?_) (congrArg₂ (· + ·) ?_ ?_)
    · change 1 * ((p + q) / 2 + (p - q) / 2 * (lineSign (Sum.inl i) σ : ℝ)) *
        (g (state L (lineFlip (Sum.inl i) σ,
          v + lineSign (Sum.inl i) σ * lineLift ⟨L, by omega⟩ (Sum.inl i))) -
            g (state L (σ, v))) = _
      rw [one_mul]
    · change 1 / 2 * ((p + q) / 2 + (p - q) / 2 * ((-sgn (σ (Fin.last (2 * L + 1))) : ℤ) : ℝ)) *
        (g (state L (turn (Fin.last (2 * L + 1)) σ,
          v + -sgn (σ (Fin.last (2 * L + 1))) * 0)) - g (state L (σ, v))) = _
      rw [mul_zero, add_zero]
    · change 1 / 2 * ((p + q) / 2 + (p - q) / 2 * (sgn (σ 0) : ℝ)) *
        (g (state L (turn 0 σ, v + sgn (σ 0) * 0)) - g (state L (σ, v))) = _
      rw [mul_zero, add_zero]
  -- the generator of the box
  have h2 : (boxRule (L + 1) m 0 0 p q 0).gen g (state L (σ, v)) =
      ∑ y : Inner (L + 1), p * (g ((state L (σ, v)).up y) - g (state L (σ, v))) +
        ∑ y : Inner (L + 1), q * (g ((state L (σ, v)).down y) - g (state L (σ, v))) +
      (p * stepUp (-0) *
          (g ((state L (σ, v)).liftLeft (-((L + 1 : ℕ) : ℤ)) 1) - g (state L (σ, v))) +
        q * stepUp 0 *
          (g ((state L (σ, v)).liftLeft (-((L + 1 : ℕ) : ℤ)) (-1)) - g (state L (σ, v)))) +
      (p * stepUp 0 *
          (g ((state L (σ, v)).liftRight ((L + 1 : ℕ) : ℤ) 1) - g (state L (σ, v))) +
        q * stepUp (-0) *
          (g ((state L (σ, v)).liftRight ((L + 1 : ℕ) : ℤ) (-1)) - g (state L (σ, v)))) + 0 := by
    rw [Rings.gen_apply, sum_boxClock]
    refine congrArg₂ (· + ·) rfl (sum_eq_zero fun w _ ↦ ?_)
    change 0 / ((m + 1)! : ℝ) * _ = 0
    rw [zero_div, zero_mul]
  have h3 : ∑ y : Inner (L + 1), p * (g ((state L (σ, v)).up y) - g (state L (σ, v))) +
      ∑ y : Inner (L + 1), q * (g ((state L (σ, v)).down y) - g (state L (σ, v))) =
        ∑ i : Fin (2 * L + 1), ((p + q) / 2 + (p - q) / 2 * (lineSign (Sum.inl i) σ : ℝ)) *
          (g (state L (lineFlip (Sum.inl i) σ,
            v + lineSign (Sum.inl i) σ * lineLift ⟨L, by omega⟩ (Sum.inl i))) -
              g (state L (σ, v))) := by
    rw [← sum_add_distrib]
    exact (sum_inner L fun y ↦ p * (g ((state L (σ, v)).up y) - g (state L (σ, v))) +
      q * (g ((state L (σ, v)).down y) - g (state L (σ, v)))).trans
        (sum_congr rfl fun i _ ↦ inner_term L σ v i g p q)
  rw [h1, h2, h3, left_term L σ v g p q, right_term L σ v g p q]
  ring

theorem state_flat (L : ℕ) (σ : Fin (2 * L + 1 + 1) → Bool) : state L (σ, 0) = cornerFront L σ := by
  refine Subtype.ext (funext fun z ↦ ?_)
  change cornerFront L σ z + 2 * 0 = cornerFront L σ z
  rw [mul_zero, add_zero]

/-- The second moment in the box from a flat start is one of the shapes. -/
theorem semi_state (L m : ℕ) (p q T k : ℝ) (σ : Fin (2 * L + 1 + 1) → Bool) :
    (boxRule (L + 1) m 0 0 p q 0).semi T (fun h ↦ (((h 0 : ℤ) : ℝ) - k) ^ 2) (cornerFront L σ) =
      4 * (boxFlips L).square p q (k / 2) T σ := by
  have e : (fun y : (Fin (2 * L + 1 + 1) → Bool) × ℤ ↦ (((state L y 0 : ℤ) : ℝ) - k) ^ 2) =
      fun y ↦ 4 * ((y.2 : ℝ) - k / 2) ^ 2 := by
    funext y
    rw [state_zero, Int.cast_mul, Int.cast_ofNat]
    ring
  have h1 : ((boxFlips L).rule p q).Tame fun y ↦ 4 * ((y.2 : ℝ) - k / 2) ^ 2 :=
    Variance.tame_mul_left ((boxFlips L).tame_rule p q (Variance.mild_sq (k / 2))) 4
  have h1' : ((boxFlips L).rule p q).Tame fun y ↦ (((state L y 0 : ℤ) : ℝ) - k) ^ 2 := by
    rw [e]
    exact h1
  have h2 : ((boxFlips L).rule p q).semi T
        (fun y ↦ (((state L y 0 : ℤ) : ℝ) - k) ^ 2) (σ, 0) =
      (boxRule (L + 1) m 0 0 p q 0).semi T (fun h ↦ (((h 0 : ℤ) : ℝ) - k) ^ 2) (state L (σ, 0)) :=
    Variance.semi_comp (R := (boxFlips L).rule p q) (R' := boxRule (L + 1) m 0 0 p q 0)
      (e := state L) (P := fun _ ↦ True) (fun _ _ ↦ trivial) (fun g _ x ↦ gen_state L m p q g x)
      (g := fun h ↦ (((h 0 : ℤ) : ℝ) - k) ^ 2) trivial h1' (tame_deviation_sq k) T
      (σ, 0)
  rw [state_flat, e, Variance.semi_mul_left] at h2
  exact h2.symm

/-- **From `c = 0` to every `c`**, in every box, at every time. -/
theorem comparison_box : Variance.Comparison := by
  intro N m c T k hN hc hT
  obtain ⟨L, rfl⟩ : ∃ L, N = L + 1 := ⟨N - 1, by omega⟩
  have h : ∀ c, Variance.spread (L + 1) m c T k =
      4 * (∑ σ, (boxFlips L).square (1 + c) c (k / 2) T σ) / 2 ^ (2 * L + 1 + 1) := by
    intro c
    rw [Variance.spread, flat_mean_eq, sum_congr rfl fun σ _ ↦ semi_state L m (1 + c) c T k σ,
      ← mul_sum]
  have h1 := (boxFlips L).total_sq_le hc hT (k / 2)
  rw [h, h, add_zero, ← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  linarith

/-- **The size of the fluctuations of every exclusion process of the family**, from the bound for
the process in which heights only rise. -/
theorem sizeBound_of_growthBound (h : Variance.GrowthBound) : Variance.SizeBound :=
  sizeBound_of (Variance.varianceBound_of comparison_box h)

end GroupApproximation.Growth.Squeeze
