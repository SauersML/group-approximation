/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HigmanSofic.ShortSide
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-!
# The long side

Let `V` be a chain model of length two with a map to the lamplighter for `b_0` and `b_2`, and
`B` a chain model of length `l ≥ 1` for the names `b_2, …, b_(l+2)`. Stack them; as the clock of
`b_2` on `V` take the sum of all lamps, and as places the orbits of `⟨b_0, b_2⟩`. Then
`b_0` commutes with `b_(l+2)`. To make `b_0` and `b_(l+2)` act like the two generators of
the lamplighter, add a function `U` on the second coordinates `u` of the stack, and let
`b_0` raise the value of `U` at the current `u`.
-/

@[expose] public section

set_option autoImplicit false

open Filter Function
open FreeGroup (of)
open Equiv.Perm (SameCycle)

namespace HigmanSofic

section Total

variable {K : ℕ} [NeZero K]

/-- The sum of all lamps. -/
def total (d : Lamps K) : ZMod K := ∑ j, d.1 j

theorem total_walk (d : Lamps K) : total (lampAct K (of false) d) = total d := by
  rw [lampAct_walk]
  rfl

theorem total_turn (d : Lamps K) : total (lampAct K (of true) d) = total d + 1 := by
  rw [lampAct_turn]
  change ∑ j, update d.1 d.2 (d.1 d.2 + 1) j = ∑ j, d.1 j + 1
  have h : ∀ j, update d.1 d.2 (d.1 d.2 + 1) j = d.1 j + if j = d.2 then 1 else 0 := by
    intro j
    by_cases hj : j = d.2
    · subst hj
      rw [update_self, ite_eq_left rfl]
    · rw [update_of_ne hj, ite_eq_right hj, add_zero]
  rw [Finset.sum_congr rfl fun j _ => h j, Finset.sum_add_distrib]
  simp

end Total

section Mark

variable {Y T : Type} [DecidableEq T] {K : ℕ}

/-- Raise the value of `U` at the current second coordinate. -/
def mark : Equiv.Perm ((Y × T) × (T → ZMod K)) where
  toFun x := (x.1, update x.2 x.1.2 (x.2 x.1.2 + 1))
  invFun x := (x.1, update x.2 x.1.2 (x.2 x.1.2 - 1))
  left_inv x := by simp
  right_inv x := by simp

theorem mark_apply (x : (Y × T) × (T → ZMod K)) :
    mark x = (x.1, update x.2 x.1.2 (x.2 x.1.2 + 1)) := rfl

/-- The mark commutes with permutations that keep the second coordinate. -/
theorem mark_comm {c : Equiv.Perm (Y × T)} (hc : ∀ y, (c y).2 = y.2) :
    mark * base (T → ZMod K) c = base (T → ZMod K) c * mark := by
  refine Equiv.ext fun x => ?_
  rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, mark_apply, mark_apply, base_apply, base_apply]
  dsimp only
  rw [hc]

/-- Conjugating by `M * a` is conjugating by `a` if `M` commutes with `b`. -/
theorem conj_of_comm {G : Type} [Group G] {M a b : G} (h : M * b = b * M) :
    (M * a)⁻¹ * b * (M * a) = a⁻¹ * b * a := by
  calc (M * a)⁻¹ * b * (M * a) = a⁻¹ * (M⁻¹ * (b * M)) * a := by group
    _ = a⁻¹ * b * a := by rw [← h, inv_mul_cancel_left]

end Mark

section Long

variable {m l : ℕ} [NeZero m] (V : ChainModel m 2) (B : ChainModel m l)
  (ph : ∀ n, V.X n → Lamps (m ^ n))

/-- The generators `b_(l+2)` and `b_0`. -/
def longPair (l : ℕ) : FreeGroup Bool →* FreeGroup ℕ :=
  FreeGroup.lift fun b => match b with
    | false => of (l + 2)
    | true => of 0

theorem longPair_false : longPair l (of false) = of (l + 2) := FreeGroup.lift_apply_of

theorem longPair_true : longPair l (of true) = of 0 := FreeGroup.lift_apply_of

/-- The sum of the lamps, a clock for `b_2` on `V`. -/
def heat (n : ℕ) (z : V.X n) : ZMod (m ^ n) :=
  haveI : NeZero (m ^ n) := ⟨pow_ne_zero n (NeZero.ne m)⟩
  total (ph n z)

/-- The places of the stack. -/
abbrev Rooms (n : ℕ) : Type := Orbits (V.φ n) shortPair.range

/-- The room of a point of `V`. -/
def room (n : ℕ) (z : V.X n) : Rooms V n := orb (V.φ n) shortPair.range z

/-- The points of the stack. -/
abbrev LongY (n : ℕ) : Type := V.X n × (Rooms V n → B.X n)

/-- The points of the long side before taking the cover. -/
abbrev LongX (n : ℕ) : Type := LongY V B n × ((Rooms V n → B.X n) → ZMod (m ^ n))

noncomputable instance (n : ℕ) : DecidableEq (Rooms V n → B.X n) := Classical.decEq _

/-- The action on the stack. -/
noncomputable def longStack (n : ℕ) : FreeGroup ℕ →* Equiv.Perm (LongY V B n) :=
  stackAct 2 (V.φ n) (B.φ n) (heat V ph n) (room V n)

/-- The visible value in `B`. -/
noncomputable def longView (n : ℕ) : LongY V B n → B.X n :=
  view (B.φ n (of 0)) (heat V ph n) (room V n)

/-- The generators on the long side. -/
noncomputable def longGen (n : ℕ) : ℕ → Equiv.Perm (LongX V B n)
  | 0 => mark * base _ (longStack V B ph n (of 0))
  | i + 1 => base _ (longStack V B ph n (of (i + 1)))

/-- The action on the long side. -/
noncomputable def longAct (n : ℕ) : FreeGroup ℕ →* Equiv.Perm (LongX V B n) :=
  FreeGroup.lift (longGen V B ph n)

theorem longAct_zero (n : ℕ) : longAct V B ph n (of 0) =
    mark * base _ (longStack V B ph n (of 0)) := FreeGroup.lift_apply_of

theorem longAct_succ (n i : ℕ) : longAct V B ph n (of (i + 1)) =
    base _ (longStack V B ph n (of (i + 1))) := FreeGroup.lift_apply_of

theorem longAct_fst (n : ℕ) (w : FreeGroup ℕ) (x : LongX V B n) :
    (longAct V B ph n w x).1 = longStack V B ph n w x.1 := by
  refine equivariant (f := fun x : LongX V B n => x.1) (fun i x => ?_) w x
  cases i with
  | zero => rw [longAct_zero]; rfl
  | succ i => rw [longAct_succ]; rfl

/-- Words without `b_0` do not touch the function `U`. -/
theorem longAct_shift (n : ℕ) {w : FreeGroup ℕ} (hw : w ∈ (shift 1).range) :
    longAct V B ph n w = base _ (longStack V B ph n w) := by
  obtain ⟨v, rfl⟩ := hw
  have h : (longAct V B ph n).comp (shift 1) =
      ((base _).comp (longStack V B ph n)).comp (shift 1) := by
    refine FreeGroup.ext_hom _ _ fun i => ?_
    rw [MonoidHom.comp_apply, MonoidHom.comp_apply, MonoidHom.comp_apply, shift_of,
      longAct_succ]
  exact DFunLike.congr_fun h v

theorem longStack_fst (n : ℕ) (w : FreeGroup ℕ) (x : LongY V B n) :
    (longStack V B ph n w x).1 = V.φ n w x.1 :=
  stackAct_fst 2 _ _ _ _ (fun i hi => V.junk n i hi) w x

theorem longStack_low {n : ℕ} {w : FreeGroup ℕ} (hw : w ∈ Low 2) (x : LongY V B n) :
    longStack V B ph n w x = (V.φ n w x.1, x.2) := by
  rw [longStack, stackAct_of_low 2 _ _ _ _ hw]
  rfl

theorem of_mem_shift_one {i : ℕ} (hi : 0 < i) : of i ∈ (shift 1).range := by
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  exact ⟨of j, shift_of 1 j⟩

theorem lifts_longView (n : ℕ) : Lifts (longView V B ph n) := lifts_view _ _ _

/-- The last generator on the stack. -/
theorem longStack_last (hl : 0 < l) (n : ℕ) : longStack V B ph n (of (l + 2)) =
    lamp (B.φ n (of 0)) (heat V ph n) (room V n) (B.φ n (of l)) :=
  stackAct_high 2 _ _ _ _ hl

theorem longStack_last_pow (hl : 0 < l) (n : ℕ) :
    longStack V B ph n (of (l + 2)) ^ (m ^ n) = 1 := by
  rw [longStack_last V B ph hl, ← map_pow, B.pow_last, map_one]

theorem longStack_junk (n i : ℕ) (hi : l + 2 < i) : longStack V B ph n (of i) = 1 := by
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 2 := ⟨i - 2, by omega⟩
  rw [longStack, stackAct_high 2 _ _ _ _ (by omega), B.junk n j (by omega), map_one]

variable (hph : ∀ n b z, ph n (V.φ n (shortPair (of b)) z) = lampAct (m ^ n) (of b) (ph n z))

include hph

theorem heat_zero (n : ℕ) (z : V.X n) : heat V ph n (V.φ n (of 0) z) = heat V ph n z := by
  have : NeZero (m ^ n) := ⟨pow_ne_zero n (NeZero.ne m)⟩
  have h := hph n false z
  rw [shortPair_false] at h
  unfold heat
  rw [h, total_walk]

theorem heat_two (n : ℕ) (z : V.X n) : heat V ph n (V.φ n (of 2) z) = heat V ph n z + 1 := by
  have : NeZero (m ^ n) := ⟨pow_ne_zero n (NeZero.ne m)⟩
  have h := hph n true z
  rw [shortPair_true] at h
  unfold heat
  rw [h, total_turn]

omit [NeZero m] hph in
theorem room_zero (n : ℕ) (z : V.X n) : room V n (V.φ n (of 0) z) = room V n z :=
  orb_act (C := shortPair.range) (V.φ n) ⟨of false, shortPair_false⟩ z

omit [NeZero m] hph in
theorem room_two (n : ℕ) (z : V.X n) : room V n (V.φ n (of 2) z) = room V n z :=
  orb_act (C := shortPair.range) (V.φ n) ⟨of true, shortPair_true⟩ z

theorem longView_act (n : ℕ) (w : FreeGroup ℕ) (y : LongY V B n) :
    longView V B ph n (longStack V B ph n (shift 2 w) y) = B.φ n w (longView V B ph n y) := by
  have : NeZero (m ^ n) := ⟨pow_ne_zero n (NeZero.ne m)⟩
  exact view_stackAct 2 _ _ _ _ (B.pow_first n) (heat_two V ph hph n) (room_two V n) w y

theorem longView_zero (n : ℕ) (y : LongY V B n) :
    longView V B ph n (longStack V B ph n (of 0) y) = longView V B ph n y := by
  rw [longStack_low V B ph (of_mem_low (Nat.zero_le 2))]
  change (B.φ n (of 0) ^ (heat V ph n (V.φ n (of 0) y.1)).val)
    (y.2 (room V n (V.φ n (of 0) y.1))) = _
  rw [heat_zero V ph hph, room_zero]
  rfl

/-- `b_0` and `b_(l+2)` commute on the stack. -/
theorem longStack_comm (hl : 0 < l) (n : ℕ) (y : LongY V B n) :
    longStack V B ph n (of (l + 2)) (longStack V B ph n (of 0) y) =
      longStack V B ph n (of 0) (longStack V B ph n (of (l + 2)) y) := by
  have h1 := longView_zero V B ph hph n y
  rw [longStack_low V B ph (of_mem_low (Nat.zero_le 2))] at h1 ⊢
  rw [longStack_low V B ph (of_mem_low (Nat.zero_le 2)), longStack_last V B ph hl, lamp_apply,
    lamp_apply]
  refine Prod.ext rfl ?_
  change update y.2 (room V n (V.φ n (of 0) y.1))
      ((B.φ n (of 0) ^ (heat V ph n (V.φ n (of 0) y.1)).val)⁻¹
        (B.φ n (of l) (longView V B ph n (V.φ n (of 0) y.1, y.2)))) =
    update y.2 (room V n y.1) ((B.φ n (of 0) ^ (heat V ph n y.1).val)⁻¹
      (B.φ n (of l) (longView V B ph n y)))
  rw [h1, heat_zero V ph hph, room_zero]

/-- The second coordinate along the cycle of `b_(l+2)` is not changed by `b_0`. -/
theorem last_pow_zero (hl : 0 < l) (n : ℕ) (p : ℤ) (y : LongY V B n) :
    ((longStack V B ph n (of (l + 2)) ^ p) (longStack V B ph n (of 0) y)).2 =
      ((longStack V B ph n (of (l + 2)) ^ p) y).2 := by
  have h : Commute (longStack V B ph n (of (l + 2))) (longStack V B ph n (of 0)) :=
    Equiv.ext fun y => longStack_comm V B ph hph hl n y
  have h1 := DFunLike.congr_fun (h.zpow_left p).eq y
  rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply] at h1
  rw [h1, longStack_low V B ph (of_mem_low (Nat.zero_le 2))]

/-- The relators of the long side fix almost every point. -/
theorem long_resp : Respects (X := LongX V B) (longAct V B ph) (chainRel m (l + 2)) := by
  have : ∀ n, NeZero (m ^ n) := fun n => ⟨pow_ne_zero n (NeZero.ne m)⟩
  have hstack : Respects (X := LongY V B) (longStack V B ph) (chainRel m (l + 2)) := by
    rintro r (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩)
    · rcases Nat.lt_or_ge i 2 with h | h
      · refine ((V.resp _ (Or.inl ⟨i, h, rfl⟩)).comp
          fun n => lifts_fst (V.X n) (Rooms V n → B.X n)).mono' fun n x hx => ?_
        rw [longStack_low V B ph (bsRel_mem (of_mem_low h.le) (of_mem_low h)), hx]
      · obtain ⟨i, rfl⟩ : ∃ j, i = j + 2 := ⟨i - 2, by omega⟩
        refine ((B.resp _ (Or.inl ⟨i, by omega, rfl⟩)).comp
          (lifts_longView V B ph)).mono' fun n x hx => ?_
        exact stackAct_bsRel_eq_self 2 _ _ _ _ (B.pow_first n) (heat_two V ph hph n)
          (room_two V n) hx
    · refine AE.of_eventually (Eventually.of_forall fun n x => ?_)
      rw [longStack_junk V B ph n i hi, Equiv.Perm.one_apply]
  have hbase : ∀ r ∈ chainRel m (l + 2), ∀ n,
      longAct V B ph n r = base _ (longStack V B ph n r) := by
    rintro r (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩) n
    · cases i with
      | zero =>
        have h1 : ∀ y, (longStack V B ph n (of 1) y).2 = y.2 := fun y => by
          rw [longStack_low V B ph (of_mem_low (by omega))]
        have h2 := mark_comm (K := m ^ n) h1
        have h3 : longAct V B ph n (of 1) = base _ (longStack V B ph n (of 1)) :=
          longAct_succ V B ph n 0
        simp only [bsRel, map_mul, map_inv, map_pow, longAct_zero, Nat.zero_add, h3]
        rw [conj_of_comm h2]
      | succ i =>
        exact longAct_shift V B ph n
          (bsRel_mem (of_mem_shift_one (Nat.succ_pos i)) (of_mem_shift_one (Nat.succ_pos _)))
    · exact longAct_shift V B ph n (of_mem_shift_one (by omega))
  intro r hr
  refine ((hstack r hr).comp fun n =>
    lifts_fst (LongY V B n) ((Rooms V n → B.X n) → ZMod (m ^ n))).mono' fun n x hx => ?_
  rw [hbase r hr, base_apply, hx]

omit hph

/-- The second coordinates along the cycle of `b_(l+2)`. -/
def Trail (n : ℕ) (y : LongY V B n) : Set (Rooms V n → B.X n) :=
  {u | ∃ p : ℤ, ((longStack V B ph n (of (l + 2)) ^ p) y).2 = u}

/-- What `b_0` and `b_(l+2)` can change. -/
def LongRel (n : ℕ) (x x' : LongX V B n) : Prop :=
  SameCycle (V.φ n (of 0)) x.1.1 x'.1.1 ∧
    SameCycle (B.φ n (of l)) (longView V B ph n x.1) (longView V B ph n x'.1) ∧
    Trail V B ph n x.1 = Trail V B ph n x'.1 ∧
    ∀ u, u ∉ Trail V B ph n x.1 → x'.2 u = x.2 u

theorem longRel_equivalence (n : ℕ) : Equivalence (LongRel V B ph n) where
  refl x := ⟨SameCycle.refl _ _, SameCycle.refl _ _, rfl, fun _ _ => rfl⟩
  symm := by
    rintro x x' ⟨h1, h2, h3, h4⟩
    exact ⟨h1.symm, h2.symm, h3.symm, fun u hu => (h4 u (by rwa [h3])).symm⟩
  trans := by
    rintro x x' x'' ⟨h1, h2, h3, h4⟩ ⟨k1, k2, k3, k4⟩
    exact ⟨h1.trans k1, h2.trans k2, h3.trans k3,
      fun u hu => (k4 u (by rwa [← h3])).trans (h4 u hu)⟩

theorem longAct_false (n : ℕ) (x : LongX V B n) : longAct V B ph n (longPair l (of false)) x =
    (longStack V B ph n (of (l + 2)) x.1, x.2) := by
  rw [longPair_false, longAct_shift V B ph n (of_mem_shift_one (Nat.succ_pos _))]
  rfl

theorem longAct_true (n : ℕ) (x : LongX V B n) : longAct V B ph n (longPair l (of true)) x =
    (longStack V B ph n (of 0) x.1, update x.2 x.1.2 (x.2 x.1.2 + 1)) := by
  rw [longPair_true, longAct_zero, Equiv.Perm.mul_apply, base_apply, mark_apply]
  dsimp only
  rw [longStack_low V B ph (of_mem_low (Nat.zero_le 2))]

include hph

theorem longRel_act (hl : 0 < l) (n : ℕ) (e : FreeGroup Bool) (x : LongX V B n) :
    LongRel V B ph n x (longAct V B ph n (longPair l e) x) := by
  refine rel_of_gen (φ := (longAct V B ph n).comp (longPair l)) (longRel_equivalence V B ph n)
    (fun b x => ?_) e x
  rw [MonoidHom.comp_apply]
  cases b with
  | false =>
    rw [longAct_false]
    refine ⟨?_, ⟨1, ?_⟩, ?_, fun _ _ => rfl⟩
    · change SameCycle _ x.1.1 (longStack V B ph n (of (l + 2)) x.1).1
      rw [longStack_fst, V.junk n (l + 2) (by omega)]
      exact SameCycle.refl _ _
    · have h := longView_act V B ph hph n (of l) x.1
      rw [shift_of] at h
      rw [zpow_one]
      exact h.symm
    · ext u
      constructor
      · rintro ⟨p, hp⟩
        refine ⟨p - 1, ?_⟩
        rw [← Equiv.Perm.mul_apply, ← zpow_add_one, sub_add_cancel]
        exact hp
      · rintro ⟨p, hp⟩
        refine ⟨p + 1, ?_⟩
        rw [zpow_add_one, Equiv.Perm.mul_apply]
        exact hp
  | true =>
    rw [longAct_true]
    refine ⟨⟨1, ?_⟩, ?_, ?_, fun u hu => ?_⟩
    · change _ = (longStack V B ph n (of 0) x.1).1
      rw [longStack_fst, zpow_one]
    · change SameCycle _ _ (longView V B ph n (longStack V B ph n (of 0) x.1))
      rw [longView_zero V B ph hph]
    · ext u
      change (∃ p : ℤ, _ = u) ↔ ∃ p : ℤ, _ = u
      simp only [last_pow_zero V B ph hph hl]
    · refine update_of_ne (fun h => hu ⟨0, ?_⟩) _ _
      rw [zpow_zero, Equiv.Perm.one_apply, h]

omit hph

/-- The state of the lamplighter on the long side. -/
noncomputable def longLamps (n : ℕ) (x : LongX V B n) : Lamps (m ^ n) :=
  (fun j => x.2 ((longStack V B ph n (of (l + 2)) ^
      (j - B.lastClock n (longView V B ph n x.1)).val) x.1).2,
    B.lastClock n (longView V B ph n x.1))

include hph

theorem longView_last (n : ℕ) (y : LongY V B n) :
    longView V B ph n (longStack V B ph n (of (l + 2)) y) =
      B.φ n (of l) (longView V B ph n y) := by
  have h := longView_act V B ph hph n (of l) y
  rwa [shift_of] at h

/-- The clock of `b_(l+2)` on the stack. -/
theorem longClock_step (n : ℕ) (y : LongY V B n) :
    B.lastClock n (longView V B ph n (longStack V B ph n (of (l + 2)) y)) =
      B.lastClock n (longView V B ph n y) + 1 := by
  rw [longView_last V B ph hph, B.lastClock_step]

omit hph in
theorem longStack_last_fst (hl : 0 < l) (n : ℕ) (p : ℤ) (y : LongY V B n) :
    ((longStack V B ph n (of (l + 2)) ^ p) y).1 = y.1 := by
  rw [← map_zpow, longStack_fst, map_zpow, V.junk n (l + 2) (by omega), one_zpow,
    Equiv.Perm.one_apply]

/-- Different points of a cycle of `b_(l+2)` have different second coordinates. -/
theorem dvd_of_snd_eq (hl : 0 < l) (n : ℕ) (p : ℤ) (y : LongY V B n)
    (h : ((longStack V B ph n (of (l + 2)) ^ p) y).2 = y.2) : ((m ^ n : ℕ) : ℤ) ∣ p :=
  dvd_of_clock (θ := fun y => B.lastClock n (longView V B ph n y))
    (longClock_step V B ph hph n) (Prod.ext (longStack_last_fst V B ph hl n p y) h)

theorem longLamps_act (hl : 0 < l) (n : ℕ) (b : Bool) (x : LongX V B n) :
    longLamps V B ph n (longAct V B ph n (longPair l (of b)) x) =
      lampAct (m ^ n) (of b) (longLamps V B ph n x) := by
  have : NeZero (m ^ n) := ⟨pow_ne_zero n (NeZero.ne m)⟩
  cases b with
  | false =>
    rw [longAct_false, lampAct_walk]
    refine Prod.ext (funext fun j => ?_) (longClock_step V B ph hph n x.1)
    change x.2 ((longStack V B ph n (of (l + 2)) ^
        (j - B.lastClock n (longView V B ph n (longStack V B ph n (of (l + 2)) x.1))).val)
        (longStack V B ph n (of (l + 2)) x.1)).2 =
      x.2 ((longStack V B ph n (of (l + 2)) ^
        (j - B.lastClock n (longView V B ph n x.1)).val) x.1).2
    rw [longClock_step V B ph hph, ← Equiv.Perm.mul_apply, ← sub_sub,
      pow_step (longStack_last_pow V B ph hl n)]
  | true =>
    rw [longAct_true, lampAct_turn]
    have hview := longView_zero V B ph hph n x.1
    refine Prod.ext (funext fun j => ?_) (congrArg (B.lastClock n) hview)
    change update x.2 x.1.2 (x.2 x.1.2 + 1) ((longStack V B ph n (of (l + 2)) ^
        (j - B.lastClock n (longView V B ph n (longStack V B ph n (of 0) x.1))).val)
        (longStack V B ph n (of 0) x.1)).2 =
      update (longLamps V B ph n x).1 (B.lastClock n (longView V B ph n x.1))
        ((longLamps V B ph n x).1 (B.lastClock n (longView V B ph n x.1)) + 1) j
    rw [hview, ← zpow_natCast, last_pow_zero V B ph hph hl, zpow_natCast]
    by_cases hj : j = B.lastClock n (longView V B ph n x.1)
    · subst hj
      rw [update_self]
      change _ = x.2 ((longStack V B ph n (of (l + 2)) ^
        (B.lastClock n (longView V B ph n x.1) -
          B.lastClock n (longView V B ph n x.1)).val) x.1).2 + 1
      rw [sub_self, ZMod.val_zero, pow_zero, Equiv.Perm.one_apply, update_self]
    · rw [update_of_ne hj]
      refine update_of_ne (fun h => hj ?_) _ _
      rw [← zpow_natCast] at h
      have h1 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (m ^ n)).2
        (dvd_of_snd_eq V B ph hph hl n _ _ h)
      rw [Int.cast_natCast, ZMod.natCast_zmod_val] at h1
      exact sub_eq_zero.1 h1

/-- The clock of `b_0` minus the sum of the lamps does not change. -/
theorem long_invariant (hl : 0 < l) (n : ℕ) (e : FreeGroup Bool) (x : LongX V B n) :
    haveI : NeZero (m ^ n) := ⟨pow_ne_zero n (NeZero.ne m)⟩
    V.firstClock n (longAct V B ph n (longPair l e) x).1.1 -
        total (longLamps V B ph n (longAct V B ph n (longPair l e) x)) =
      V.firstClock n x.1.1 - total (longLamps V B ph n x) := by
  have : NeZero (m ^ n) := ⟨pow_ne_zero n (NeZero.ne m)⟩
  let r : LongX V B n → LongX V B n → Prop := fun x x' =>
    V.firstClock n x'.1.1 - total (longLamps V B ph n x') =
      V.firstClock n x.1.1 - total (longLamps V B ph n x)
  have hr : Equivalence r :=
    ⟨fun x => rfl, fun h => h.symm, fun h h' => h'.trans h⟩
  refine rel_of_gen (φ := (longAct V B ph n).comp (longPair l)) (r := r) hr (fun b x => ?_) e x
  change V.firstClock n (longAct V B ph n (longPair l (of b)) x).1.1 -
      total (longLamps V B ph n (longAct V B ph n (longPair l (of b)) x)) =
    V.firstClock n x.1.1 - total (longLamps V B ph n x)
  rw [longLamps_act V B ph hph hl]
  cases b with
  | false =>
    rw [total_walk, longAct_false]
    change V.firstClock n (longStack V B ph n (of (l + 2)) x.1).1 - _ = _
    rw [longStack_fst, V.junk n (l + 2) (by omega), Equiv.Perm.one_apply]
  | true =>
    rw [total_turn, longAct_true]
    change V.firstClock n (longStack V B ph n (of 0) x.1).1 - _ = _
    rw [longStack_fst, V.firstClock_step]
    ring

theorem longLamps_inj (hl : 0 < l) (n : ℕ) (e : FreeGroup Bool) (x : LongX V B n)
    (h : longLamps V B ph n (longAct V B ph n (longPair l e) x) = longLamps V B ph n x) :
    longAct V B ph n (longPair l e) x = x := by
  have : NeZero (m ^ n) := ⟨pow_ne_zero n (NeZero.ne m)⟩
  obtain ⟨h1, -, h3, h4⟩ := longRel_act V B ph hph hl n e x
  have h0 := long_invariant V B ph hph hl n e x
  generalize longAct V B ph n (longPair l e) x = x' at h h0 h1 h3 h4
  rw [h] at h0
  -- the first coordinate
  have hz : x'.1.1 = x.1.1 :=
    eq_of_clock_eq (V.pow_first n) (V.firstClock_step n) h1 (sub_left_inj.1 h0)
  -- the second coordinate
  have hu : x'.1.2 ∈ Trail V B ph n x.1 := by
    rw [h3]
    exact ⟨0, by rw [zpow_zero, Equiv.Perm.one_apply]⟩
  obtain ⟨p, hp⟩ := hu
  have hx1 : (longStack V B ph n (of (l + 2)) ^ p) x.1 = x'.1 :=
    Prod.ext ((longStack_last_fst V B ph hl n p x.1).trans hz.symm) hp
  have hy : x'.1 = x.1 :=
    eq_of_clock_eq (θ := fun y => B.lastClock n (longView V B ph n y))
      (longStack_last_pow V B ph hl n) (longClock_step V B ph hph n) ⟨p, hx1⟩
      (congrArg Prod.snd h)
  -- the function
  refine Prod.ext hy (funext fun u => ?_)
  by_cases hu : u ∈ Trail V B ph n x.1
  · obtain ⟨p, rfl⟩ := hu
    have h5 := congrFun (congrArg Prod.fst h)
      (B.lastClock n (longView V B ph n ((longStack V B ph n (of (l + 2)) ^ p) x.1)))
    change x'.2 ((longStack V B ph n (of (l + 2)) ^
        (B.lastClock n (longView V B ph n ((longStack V B ph n (of (l + 2)) ^ p) x.1)) -
          B.lastClock n (longView V B ph n x'.1)).val) x'.1).2 =
      x.2 ((longStack V B ph n (of (l + 2)) ^
        (B.lastClock n (longView V B ph n ((longStack V B ph n (of (l + 2)) ^ p) x.1)) -
          B.lastClock n (longView V B ph n x.1)).val) x.1).2 at h5
    rwa [hy, pow_clock_diff (θ := fun y => B.lastClock n (longView V B ph n y))
      (longStack_last_pow V B ph hl n) (longClock_step V B ph hph n) ⟨p, rfl⟩] at h5
  · exact h4 u hu

omit hph

/-- On the long side the names `b_0, b_1` have the second colour. -/
def below (i : ℕ) : Bool := decide (i < 2)

theorem side_below_false_le : side below false ≤ (shift 2).range := by
  refine (Subgroup.closure_le _).2 ?_
  rintro _ ⟨i, hi, rfl⟩
  have hi' : 2 ≤ i := Nat.not_lt.1 (of_decide_eq_false (p := i < 2) hi)
  exact ⟨of (i - 2), by rw [shift_of, Nat.sub_add_cancel hi']⟩

theorem of_mem_side_below {i : ℕ} (hi : 2 ≤ i) : of i ∈ side below false :=
  of_mem_side below (decide_eq_false (p := i < 2) (Nat.not_lt.2 hi))

/-- The subgroup generated by `b_2`. -/
abbrev joint : Subgroup (FreeGroup ℕ) := Subgroup.zpowers (of 2)

theorem joint_le : joint ≤ side below false :=
  Subgroup.zpowers_le.2 (of_mem_side_below le_rfl)

theorem upper_below_le : upper below joint ≤ Low 2 := by
  refine sup_le ((Subgroup.closure_le _).2 ?_) (Subgroup.zpowers_le.2 (of_mem_low le_rfl))
  rintro _ ⟨i, hi, rfl⟩
  have hi' : i < 2 := by simpa [below] using hi
  exact of_mem_low hi'.le

theorem of_mem_upper_below {i : ℕ} (hi : i ≤ 2) : of i ∈ upper below joint := by
  rcases hi.eq_or_lt with rfl | hi
  · exact Subgroup.mem_sup_right (Subgroup.mem_zpowers _)
  · exact Subgroup.mem_sup_left (of_mem_side below (by simpa [below] using hi))

theorem longAct_joint (n : ℕ) (i : ℤ) (x : LongX V B n) :
    longAct V B ph n (of 2 ^ i) x = ((V.φ n (of 2 ^ i) x.1.1, x.1.2), x.2) := by
  rw [longAct_shift V B ph n (Subgroup.zpow_mem _ (of_mem_shift_one Nat.two_pos) i), base_apply,
    longStack_low V B ph (Subgroup.zpow_mem _ (of_mem_low le_rfl) i)]

/-- The cover of the long side. -/
noncomputable def longModel (hm : 2 ≤ m) (hl : 0 < l)
    (hph : ∀ n b z, ph n (V.φ n (shortPair (of b)) z) = lampAct (m ^ n) (of b) (ph n z)) :
    PairModel m (chainRel m (l + 2)) (longPair l) := by
  haveI : ∀ n, NeZero (m ^ n) := fun n => ⟨pow_ne_zero n (NeZero.ne m)⟩
  refine pairCover (X := LongX V B) hm (longAct V B ph) below joint (longPair l) joint_le
    ?_ (long_resp V B ph hph) ?_ (longLamps V B ph)
    (longLamps_act V B ph hph hl) (longLamps_inj V B ph hph hl) ?_ ?_ ?_ ?_
  · rintro r (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩)
    · rcases Nat.lt_or_ge i 2 with h | h
      · exact Or.inr (bsRel_mem (of_mem_upper_below h.le) (of_mem_upper_below h))
      · exact Or.inl (bsRel_mem (of_mem_side_below h) (of_mem_side_below (by omega)))
    · exact Or.inl (of_mem_side_below (by omega))
  · intro b
    cases b with
    | false => rw [longPair_false]; exact of_mem_side _ (by simp [below])
    | true => rw [longPair_true]; exact of_mem_side _ (by simp [below])
  · intro n c hc e x hx
    obtain ⟨i, rfl⟩ := Subgroup.mem_zpowers_iff.1 hc
    obtain ⟨-, ⟨q, hq⟩, -, -⟩ := longRel_act V B ph hph hl n e x
    have e1 : (of 2 : FreeGroup ℕ) ^ i = shift 2 (of 0 ^ i) := by rw [map_zpow, shift_of]
    rw [← hx, longAct_fst, e1, longView_act V B ph hph, ← map_zpow] at hq
    have h2 := B.indep n _ i q hq.symm
    rw [longAct_joint, map_zpow, zpow_eq_one_of_dvd (V.pow_last n) h2, Equiv.Perm.one_apply]
  · intro c hc hc1
    obtain ⟨i, rfl⟩ := Subgroup.mem_zpowers_iff.1 hc
    have hi : i ≠ 0 := by
      rintro rfl
      exact hc1 (by rw [zpow_zero, map_one])
    filter_upwards [eventually_not_dvd hm hi] with n hn x hx
    rw [longAct_joint] at hx
    exact hn (V.dvd_last (congrArg (fun x : LongX V B n => x.1.1) hx))
  · intro g hg h
    obtain ⟨v, rfl⟩ := side_below_false_le hg
    have e1 : ∀ i : ℤ, (of 2 : FreeGroup ℕ) ^ i = shift 2 (of 0 ^ i) := fun i => by
      rw [map_zpow, shift_of]
    have e2 : ∀ j : ℤ, (of (l + 2) : FreeGroup ℕ) ^ j = shift 2 (of l ^ j) := fun j => by
      rw [map_zpow, shift_of]
    have h1 : ∀ i j : ℤ, chainMk m l v ≠ chainMk m l (of 0 ^ i * of l ^ j) := by
      intro i j hij
      refine h (of 2 ^ i) (Subgroup.zpow_mem_zpowers _ i) j ?_
      rw [map_zpow, longPair_false, e1, e2, ← map_mul]
      exact chainMk_shift hij
    refine (((B.sep v h1).comp (lifts_longView V B ph)).comp fun n =>
      lifts_fst (LongY V B n) ((Rooms V n → B.X n) → ZMod (m ^ n))).mono' fun n x hx e he => ?_
    obtain ⟨c, hc, hcx⟩ := (orb_eq_iff _).1 he
    obtain ⟨i, rfl⟩ := Subgroup.mem_zpowers_iff.1 hc
    obtain ⟨-, ⟨q, hq⟩, -, -⟩ := longRel_act V B ph hph hl n e x
    rw [← hcx, longAct_fst, longAct_fst, e1, longView_act V B ph hph,
      longView_act V B ph hph] at hq
    apply hx (-i) q
    rw [map_mul, Equiv.Perm.mul_apply, zpow_neg, map_inv, eq_comm, Equiv.Perm.inv_eq_iff_eq,
      map_zpow (B.φ n) (of l)]
    exact hq
  · intro g hg h
    have hg' := upper_below_le hg
    have h1 : ∀ i j : ℤ, chainMk m 2 g ≠ chainMk m 2 (of 2 ^ i * of 0 ^ j) := by
      intro i j hij
      refine h (of 2 ^ i) (Subgroup.zpow_mem_zpowers _ i) j ?_
      rw [map_zpow, longPair_true]
      exact chainMk_low hg' (Subgroup.mul_mem _ (Subgroup.zpow_mem _ (of_mem_low le_rfl) i)
        (Subgroup.zpow_mem _ (of_mem_low (Nat.zero_le 2)) j)) hij
    refine (((V.sep_reverse h1).comp fun n => lifts_fst (V.X n) (Rooms V n → B.X n)).comp
      fun n => lifts_fst (LongY V B n) ((Rooms V n → B.X n) → ZMod (m ^ n))).mono'
        fun n x hx e he => ?_
    obtain ⟨c, hc, hcx⟩ := (orb_eq_iff _).1 he
    obtain ⟨i, rfl⟩ := Subgroup.mem_zpowers_iff.1 hc
    obtain ⟨⟨p, hp⟩, -, -, -⟩ := longRel_act V B ph hph hl n e x
    rw [← hcx, longAct_fst, longAct_fst, longStack_fst, longStack_fst] at hp
    apply hx (-i) p
    rw [map_mul, Equiv.Perm.mul_apply, zpow_neg, map_inv, eq_comm, Equiv.Perm.inv_eq_iff_eq,
      map_zpow (V.φ n) (of 0)]
    exact hp

end Long

end HigmanSofic
