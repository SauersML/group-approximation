/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FiniteRangeExclusion.Growth.Window.RingsConverge
public import FiniteRangeExclusion.Growth.Window.WindowNear
public import FiniteRangeExclusion.Growth.General.Rule

/-!
# Window rules on the line

A matrix in all windows, as a rule on fronts with finitely many clocks, agrees near `0` with the
rule on a large ring.
-/

@[expose] public section

set_option autoImplicit false

open Finset Matrix
open scoped Nat

namespace FiniteRangeExclusion.Growth.Window

open Line (Sees IsShort)

variable {N m : ℕ}

open Classical in
/-- The path in the window at `y` is replaced by the one with the steps `s`, if the ends fit. -/
noncomputable def lineInsert (y : ℤ) (s : Steps m) (f : Front) : Front :=
  if e : SameEnds (stepsOf m y f) s then (exists_insert e).choose else f

theorem lineInsert_outside (y : ℤ) (s : Steps m) (f : Front) {z : ℤ}
    (hz : ¬ (y < z ∧ z ≤ y + m)) : lineInsert y s f z = f z := by
  unfold lineInsert
  split_ifs with e
  · exact (exists_insert e).choose_spec.1 z hz
  · rfl

theorem lineInsert_inside {y : ℤ} {s : Steps m} {f : Front} (e : SameEnds (stepsOf m y f) s)
    (r : ℕ) (hr : r ≤ m + 1) : lineInsert y s f (y + (r : ℤ)) = f y + height s r := by
  unfold lineInsert
  rw [dif_pos e]
  exact (exists_insert e).choose_spec.2 r hr

theorem lineInsert_neg {y : ℤ} {s : Steps m} {f : Front} (e : ¬ SameEnds (stepsOf m y f) s) :
    lineInsert y s f = f :=
  dif_neg e

theorem stepsOf_congr {y : ℤ} {f g : Front} (e : ∀ z, y ≤ z → z ≤ y + m + 1 → f z = g z) :
    stepsOf m y f = stepsOf m y g := by
  funext i
  have := i.isLt
  unfold stepsOf
  rw [e _ (by omega) (by omega), e _ (by omega) (by omega)]

theorem lineInsert_congr {y x : ℤ} {s : Steps m} {f g : Front} (h0 : f x = g x)
    (e : ∀ z, y ≤ z → z ≤ y + m + 1 → f z = g z) :
    lineInsert y s f x = lineInsert y s g x := by
  have st := stepsOf_congr (m := m) e
  by_cases hx : y < x ∧ x ≤ y + m
  swap
  · rw [lineInsert_outside y s f hx, lineInsert_outside y s g hx, h0]
  by_cases c : SameEnds (stepsOf m y f) s
  · obtain ⟨r, rfl⟩ : ∃ r : ℕ, x = y + (r : ℤ) := ⟨(x - y).toNat, by omega⟩
    rw [lineInsert_inside c r (by omega), lineInsert_inside (st ▸ c) r (by omega),
      e y le_rfl (by omega)]
  · rw [lineInsert_neg c, lineInsert_neg (st ▸ c), h0]

variable (K : Matrix (Steps m) (Steps m) ℝ)

/-- The rule with the matrix `K` in the windows that begin in `[-B, B]`. -/
noncomputable def lineWindow (B : ℕ) :
    Rings Front (Icc (-(B : ℤ)) B × Steps m × Steps m) where
  rate e := if e.2.1 = e.2.2 then 0 else K e.2.1 e.2.2
  move e f := if stepsOf m e.1.1 f = e.2.1 then lineInsert e.1.1 e.2.2 f else f

/-- The sum of the entries of `K`. -/
def rowMass : ℝ := ∑ s, ∑ t, K s t

/-- The number of clocks that can change one height. -/
def nearCount (m : ℕ) : ℕ := (m + 1) * Fintype.card (Steps m × Steps m)

variable {K}

theorem le_rowMass (hK : ∀ s t, 0 ≤ K s t) (s t : Steps m) : K s t ≤ rowMass K :=
  (single_le_sum (f := fun t => K s t) (fun t _ => hK s t) (mem_univ t)).trans
    (single_le_sum (f := fun s => ∑ t, K s t) (fun s _ => sum_nonneg fun t _ => hK s t)
      (mem_univ s))

theorem rowMass_nonneg (hK : ∀ s t, 0 ≤ K s t) : 0 ≤ rowMass K :=
  sum_nonneg fun s _ => sum_nonneg fun t _ => hK s t

theorem lineWindow_move_congr {B : ℕ} (e : Icc (-(B : ℤ)) B × Steps m × Steps m) {f g : Front}
    {x : ℤ} (h0 : f x = g x) (h : ∀ z, e.1.1 ≤ z → z ≤ e.1.1 + m + 1 → f z = g z) :
    (lineWindow K B).move e f x = (lineWindow K B).move e g x := by
  have st := stepsOf_congr (m := m) h
  change (if stepsOf m e.1.1 f = e.2.1 then lineInsert e.1.1 e.2.2 f else f) x =
    (if stepsOf m e.1.1 g = e.2.1 then lineInsert e.1.1 e.2.2 g else g) x
  rw [st]
  split_ifs
  · exact lineInsert_congr h0 h
  · exact h0

theorem lineWindow_move_unseen {B : ℕ} (e : Icc (-(B : ℤ)) B × Steps m × Steps m) (f : Front)
    {x : ℤ} (hx : ¬ (e.1.1 < x ∧ x ≤ e.1.1 + m)) : (lineWindow K B).move e f x = f x := by
  change (if stepsOf m e.1.1 f = e.2.1 then lineInsert e.1.1 e.2.2 f else f) x = f x
  split_ifs
  · exact lineInsert_outside _ _ _ hx
  · rfl

theorem lineWindow_short (hK : ∀ s t, 0 ≤ K s t) (B : ℕ) :
    IsShort (lineWindow K B) (nearCount m) (m + 2) (rowMass K) where
  nonneg := rowMass_nonneg hK
  rate_nonneg := fun e => by
    change 0 ≤ if e.2.1 = e.2.2 then 0 else K e.2.1 e.2.2
    split_ifs
    · exact le_rfl
    · exact hK _ _
  rate_le := fun e => by
    change (if e.2.1 = e.2.2 then 0 else K e.2.1 e.2.2) ≤ rowMass K
    split_ifs
    · exact rowMass_nonneg hK
    · exact le_rowMass hK _ _
  near := by
    refine ⟨fun x => univ.filter fun e => x - m ≤ e.1.1 ∧ e.1.1 ≤ x, fun x => ?_, ?_⟩
    · have h1 : #(Icc (x - m) x ×ˢ (univ : Finset (Steps m × Steps m))) = nearCount m := by
        have h2 : #(Icc (x - m) x) = m + 1 := by
          rw [Int.card_Icc]
          omega
        rw [card_product, h2, card_univ, nearCount]
      rw [← h1]
      refine card_le_card_of_injOn (fun e => (e.1.1, e.2)) (fun e he => ?_) ?_
      · exact mem_coe.2 (mem_product.2 ⟨mem_Icc.2 (mem_filter.1 (mem_coe.1 he)).2, mem_univ _⟩)
      · intro e _ e' _ h2
        have h3 := Prod.mk.inj h2
        exact Prod.ext (Subtype.ext h3.1) h3.2
    · intro e f x hx
      exact lineWindow_move_unseen e f fun h1 =>
        hx (mem_filter.2 ⟨mem_univ _, by omega, by omega⟩)
  look := by
    refine ⟨fun e => Icc e.1.1 (e.1.1 + m + 1), fun e => ?_, fun e f g x h0 h => ?_⟩
    · rw [Int.card_Icc]
      omega
    · exact lineWindow_move_congr e h0 fun z a b => h z (mem_Icc.2 ⟨a, b⟩)

/-- What the generator sees. -/
theorem sees_window_gen (B : ℕ) {L : ℕ} {F : Front → ℝ} (hF : Sees (Icc (-(L : ℤ)) L) F) :
    Sees (Icc (-((L + (2 * m + 2) : ℕ) : ℤ)) ((L + (2 * m + 2) : ℕ) : ℤ))
      ((lineWindow K B).gen F) := by
  intro f g e
  have e' : ∀ x : ℤ, -((L : ℤ) + (2 * m + 2)) ≤ x → x ≤ (L : ℤ) + (2 * m + 2) → f x = g x := by
    intro x h1 h2
    refine e x (mem_Icc.2 ?_)
    push_cast
    exact ⟨h1, h2⟩
  have h0 : F f = F g := hF f g fun x hx => by
    rw [mem_Icc] at hx
    exact e' x (by omega) (by omega)
  rw [Rings.gen_apply, Rings.gen_apply]
  refine sum_congr rfl fun c _ => ?_
  have h1 : F ((lineWindow K B).move c f) - F f = F ((lineWindow K B).move c g) - F g := by
    by_cases hc : -((L : ℤ) + m) ≤ c.1.1 ∧ c.1.1 ≤ (L : ℤ)
    · rw [h0]
      refine congrArg (fun z => z - F g) (hF _ _ fun x hx => ?_)
      rw [mem_Icc] at hx
      exact lineWindow_move_congr c (e' x (by omega) (by omega)) fun z a b =>
        e' z (by omega) (by omega)
    · have h2 : ∀ f : Front, F ((lineWindow K B).move c f) = F f := fun f =>
        hF _ _ fun x hx => by
          rw [mem_Icc] at hx
          exact lineWindow_move_unseen c f (by omega)
      rw [h2, h2, sub_self, sub_self]
  exact congrArg (fun z => (lineWindow K B).rate c * z) h1

theorem sees_window_gen_pow (B : ℕ) {L : ℕ} {F : Front → ℝ} (hF : Sees (Icc (-(L : ℤ)) L) F)
    (n : ℕ) : Sees (Icc (-((L + n * (2 * m + 2) : ℕ) : ℤ)) ((L + n * (2 * m + 2) : ℕ) : ℤ))
      (((lineWindow K B).gen ^ n) F) := by
  induction n with
  | zero =>
    rw [pow_zero, Module.End.one_apply, zero_mul, add_zero]
    exact hF
  | succ n ih =>
    have h1 : L + (n + 1) * (2 * m + 2) = L + n * (2 * m + 2) + (2 * m + 2) := by ring
    rw [pow_succ', Module.End.mul_apply, h1]
    exact sees_window_gen B ih

/-! ### Large rings -/

variable [NeZero N]

omit [NeZero N] in
theorem window_move_ring (x : ZMod N) (s t : Steps m) (h : RingHeight N) :
    (windowRings N K).move (x, s, t) h =
      if stepsAt m x h = s then insertPath x t h else h := rfl

/-- The move of a clock near `0` on a large ring, seen near `0`, is the move on the line. -/
theorem window_unroll {L B : ℕ} (hN : B + L + m + 1 < N) {y z : ℤ} (hy : -(B : ℤ) ≤ y ∧ y ≤ B)
    (hz : -(L : ℤ) ≤ z ∧ z ≤ L) (s t : Steps m) (h : RingHeight N) :
    (lineWindow K B).move (⟨y, mem_Icc.2 hy⟩, s, t) (unroll h) z =
      unroll ((windowRings N K).move ((y : ZMod N), s, t) h) z := by
  change (if stepsOf m y (unroll h) = s then lineInsert y t (unroll h) else unroll h) z =
    unroll (if stepsAt m (y : ZMod N) h = s then insertPath (y : ZMod N) t h else h) z
  rw [stepsAt_cast]
  split_ifs with c
  swap
  · rfl
  by_cases e : SameEnds (stepsAt m (y : ZMod N) h) t
  · have e' : SameEnds (stepsOf m y (unroll h)) t := by rwa [← stepsAt_cast]
    exact (insertPath_near hN hy hz e (g := lineInsert y t (unroll h))
      (fun z' hz' => lineInsert_outside _ _ _ hz')
      (fun r hr => lineInsert_inside e' r hr)).symm
  · have e' : ¬ SameEnds (stepsOf m y (unroll h)) t := by rwa [← stepsAt_cast]
    have i : insertPath (y : ZMod N) t h = h := dif_neg fun a => e a.1
    rw [lineInsert_neg e', i]

theorem window_gen_agree {L B : ℕ} (hB : L + m ≤ B) (hN : 2 * B + m + 1 < N) {F : Front → ℝ}
    (hF : Sees (Icc (-(L : ℤ)) L) F) (h : RingHeight N) :
    (onFronts (windowRings N K)).gen F (unroll h) = (lineWindow K B).gen F (unroll h) := by
  symm
  rw [Rings.gen_apply, Rings.gen_apply]
  refine sum_of_injOn (fun e => ((e.1.1 : ZMod N), e.2)) ?_ (fun _ _ => mem_coe.2 (mem_univ _))
    ?_ ?_
  · intro e _ e' _ h1
    have h2 : (e.1.1 : ZMod N) = (e'.1.1 : ZMod N) := congrArg Prod.fst h1
    have h3 := mem_Icc.1 e.1.2
    have h4 := mem_Icc.1 e'.1.2
    exact Prod.ext (Subtype.ext ((cast_inj_of_lt (abs_lt.2 ⟨by omega, by omega⟩)).1 h2))
      (Prod.mk.inj h1).2
  · rintro ⟨x, s, t⟩ _ he
    have far : ∀ i : ℤ, -(B : ℤ) ≤ i → i ≤ B → (i : ZMod N) ≠ x := fun i a b c =>
      he ⟨(⟨i, mem_Icc.2 ⟨a, b⟩⟩, s, t), mem_coe.2 (mem_univ _), Prod.ext c rfl⟩
    have h1 : F ((onFronts (windowRings N K)).move (x, s, t) (unroll h)) = F (unroll h) := by
      rw [onFronts_move]
      refine hF _ _ fun z hz => ?_
      rw [window_move_ring]
      split_ifs with c
      swap
      · rfl
      by_cases e : SameEnds (stepsAt m x h) t
      · exact insertPath_far hB (by omega) far (mem_Icc.1 hz) e
      · have i : insertPath x t h = h := dif_neg fun a => e a.1
        rw [i]
    rw [h1, sub_self, mul_zero]
  · rintro ⟨⟨y, hy⟩, s, t⟩ _
    have h1 : F ((lineWindow K B).move (⟨y, hy⟩, s, t) (unroll h)) =
        F (unroll ((windowRings N K).move ((y : ZMod N), s, t) h)) :=
      hF _ _ fun z hz => window_unroll (by omega) (mem_Icc.1 hy) (mem_Icc.1 hz) s t h
    rw [onFronts_move]
    exact congrArg (fun z => (if s = t then 0 else K s t) * (z - F (unroll h))) h1

theorem window_gen_pow_agree {L B : ℕ} (hN : 2 * B + m + 1 < N) {F : Front → ℝ}
    (hF : Sees (Icc (-(L : ℤ)) L) F) (n : ℕ) (hB : L + n * (2 * m + 2) + m ≤ B) :
    ∀ h : RingHeight N, ((onFronts (windowRings N K)).gen ^ n) F (unroll h) =
      ((lineWindow K B).gen ^ n) F (unroll h) := by
  induction n with
  | zero =>
    intro h
    rw [pow_zero, pow_zero, Module.End.one_apply]
  | succ n ih =>
    intro h
    have h1 : (n + 1) * (2 * m + 2) = n * (2 * m + 2) + (2 * m + 2) := by ring
    rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply,
      onFronts_gen_congr _ (ih (by omega)) h]
    exact window_gen_agree (by omega) hN (sees_window_gen_pow B hF n) h

/-- The number that bounds the growth of the powers of the generator. -/
noncomputable def windowGrowth (K : Matrix (Steps m) (Steps m) ℝ) (L : ℕ) : ℝ :=
  (nearCount m : ℝ) * (2 * rowMass K) * ((#(Icc (-(L : ℤ)) L) : ℝ) + ((m + 2 : ℕ) : ℝ))

omit [NeZero N] in
theorem windowGrowth_nonneg (hK : ∀ s t, 0 ≤ K s t) (L : ℕ) : 0 ≤ windowGrowth K L := by
  have := rowMass_nonneg hK
  unfold windowGrowth
  positivity

theorem abs_window_gen_pow_le (hK : ∀ s t, 0 ≤ K s t) {L B : ℕ} (hN : 2 * B + m + 1 < N)
    {F : Front → ℝ} (hF : Sees (Icc (-(L : ℤ)) L) F) {C : ℝ} (hC : ∀ f, |F f| ≤ C) (n : ℕ)
    (hB : L + n * (2 * m + 2) + m ≤ B) (f : Front) :
    |((onFronts (windowRings N K)).gen ^ n) F f| ≤ C * (windowGrowth K L ^ n * (n ! : ℝ)) := by
  by_cases he : ∃ h : RingHeight N, unroll h = f
  · obtain ⟨h, rfl⟩ := he
    rw [window_gen_pow_agree hN hF n hB h]
    exact (lineWindow_short hK B).gen_pow_le hF hC n (unroll h)
  · cases n with
    | zero =>
      rw [pow_zero, pow_zero, Module.End.one_apply, Nat.factorial_zero, Nat.cast_one, mul_one,
        mul_one]
      exact hC f
    | succ n =>
      have h1 : 0 ≤ C := (abs_nonneg _).trans (hC f)
      have h2 := windowGrowth_nonneg hK L
      rw [pow_succ', Module.End.mul_apply, onFronts_gen_of_not _ he, abs_zero]
      positivity

end FiniteRangeExclusion.Growth.Window
