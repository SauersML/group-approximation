/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MixingDiameter.Product

/-!
# Lamps that need trips between opposite places

A ring has `4 q` places, and at each place there is a lamp whose state is a permutation of three
points. The walker carries two switches: `sa` changes the lamp at the walker's place, and `sb`
changes the lamp at the opposite side of the ring. This file follows the walk when the coins of the
switches are averaged out. A state `St q` consists of

* `pos`: the place of the walker, lifted to the integers,
* `mark` and `trips`: whenever the walker has distance `q` from the mark, the mark is moved to the
  walker, and one more trip is counted,
* `law`: the probability distribution of each lamp. The lamps are independent.

There are three facts.

* `Good.le_al`: after `n` trips every lamp still has a correlation of at least `(1/2) ^ (n + 2)`
  with its first state. The reason: to change the switch for a lamp, the walker must go to the
  opposite side, and this needs a trip; and each change of the switch costs at most a factor `1/2`.
* `one_pot_le`: the quantity `2 ^ trips * (q ^ 2 + (pos - mark) ^ 2)` grows by a factor of at most
  `1 + 1 / (4 * q ^ 2)` in each step, on average.
* `le_avg`: so the number of trips is small for a long time.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MixingDiameter

/-! ### Permutations of three points -/

/-- The states of a lamp: the permutations of three points. -/
abbrev P3 := Equiv.Perm (Fin 3)

/-- The first switch. -/
def sa : P3 := Equiv.swap 0 1

/-- The second switch. -/
def sb : P3 := Equiv.swap 1 2

theorem sa_mul_sa : sa * sa = 1 := Equiv.swap_mul_self 0 1

theorem sb_mul_sb : sb * sb = 1 := Equiv.swap_mul_self 1 2

/-- A function with mean zero that the first switch does not change. -/
def fa (g : P3) : ℝ := if g 2 = 2 then 1 else -(1 / 2)

/-- A function with mean zero that the second switch does not change. -/
def fb (g : P3) : ℝ := if g 0 = 2 then -1 else 1 / 2

theorem cases_two : ∀ g : P3, (g 0 = 2 ∧ g 1 ≠ 2 ∧ g 2 ≠ 2) ∨ (g 0 ≠ 2 ∧ g 1 = 2 ∧ g 2 ≠ 2) ∨
    (g 0 ≠ 2 ∧ g 1 ≠ 2 ∧ g 2 = 2) := by decide +kernel

theorem fa_mul_sa (g : P3) : fa (g * sa) = fa g := by
  have h : (g * sa) 2 = g 2 := by
    rw [Equiv.Perm.mul_apply, (by decide : sa 2 = 2)]
  unfold fa
  rw [h]

theorem fb_mul_sb (g : P3) : fb (g * sb) = fb g := by
  have h : (g * sb) 0 = g 0 := by
    rw [Equiv.Perm.mul_apply, (by decide : sb 0 = 0)]
  unfold fb
  rw [h]

theorem fb_mul_sa (g : P3) : fb (g * sa) = fa g - fb g := by
  have h : (g * sa) 0 = g 1 := by
    rw [Equiv.Perm.mul_apply, (by decide : sa 0 = 1)]
  unfold fa fb
  rw [h]
  rcases cases_two g with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩
  · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_left h0]
    norm_num
  · rw [ite_eq_left h1, ite_eq_right h2, ite_eq_right h0]
    norm_num
  · rw [ite_eq_right h1, ite_eq_left h2, ite_eq_right h0]
    norm_num

theorem fa_mul_sb (g : P3) : fa (g * sb) = fb g - fa g := by
  have h : (g * sb) 2 = g 1 := by
    rw [Equiv.Perm.mul_apply, (by decide : sb 2 = 1)]
  unfold fa fb
  rw [h]
  rcases cases_two g with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩
  · rw [ite_eq_right h1, ite_eq_left h0, ite_eq_right h2]
    norm_num
  · rw [ite_eq_left h1, ite_eq_right h0, ite_eq_right h2]
    norm_num
  · rw [ite_eq_right h1, ite_eq_right h0, ite_eq_left h2]
    norm_num

theorem abs_fa_le (g : P3) : |fa g| ≤ 1 := by
  unfold fa
  rw [abs_le]
  split_ifs <;> constructor <;> norm_num

/-- The function `fa` has mean zero. -/
theorem sum_fa : ∑ g : P3, fa g = 0 := by
  have h1 : ∑ g : P3, fa g = ∑ g : P3, fb g - ∑ g : P3, fa g := by
    calc ∑ g : P3, fa g = ∑ g : P3, fa (g * sb) := (Equiv.sum_comp (Equiv.mulRight sb) fa).symm
      _ = ∑ g : P3, (fb g - fa g) := Finset.sum_congr rfl fun g _ => fa_mul_sb g
      _ = ∑ g : P3, fb g - ∑ g : P3, fa g := by rw [Finset.sum_sub_distrib]
  have h2 : ∑ g : P3, fb g = ∑ g : P3, fa g - ∑ g : P3, fb g := by
    calc ∑ g : P3, fb g = ∑ g : P3, fb (g * sa) := (Equiv.sum_comp (Equiv.mulRight sa) fb).symm
      _ = ∑ g : P3, (fa g - fb g) := Finset.sum_congr rfl fun g _ => fb_mul_sa g
      _ = ∑ g : P3, fa g - ∑ g : P3, fb g := by rw [Finset.sum_sub_distrib]
  linarith

/-! ### One lamp -/

/-- The law of a lamp after a switch `c` that is used with probability `1/3`. -/
def upd (c : P3) (ν : P3 → ℝ) (s : P3) : ℝ := 2 / 3 * ν s + 1 / 3 * ν (s * c)

theorem sum_upd_mul {c : P3} (hc : c * c = 1) (ν f : P3 → ℝ) :
    ∑ s, upd c ν s * f s = 2 / 3 * ∑ s, ν s * f s + 1 / 3 * ∑ s, ν s * f (s * c) := by
  have h : ∑ s, ν (s * c) * f s = ∑ s, ν s * f (s * c) := by
    calc ∑ s, ν (s * c) * f s = ∑ s, ν (s * c) * f (s * c * c) :=
          Finset.sum_congr rfl fun s _ => by rw [mul_assoc s c c, hc, mul_one]
      _ = ∑ s, ν s * f (s * c) := Equiv.sum_comp (Equiv.mulRight c) fun s => ν s * f (s * c)
  rw [← h, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun s _ => by
    unfold upd
    ring

theorem IsLaw.upd {ν : P3 → ℝ} (hν : IsLaw ν) {c : P3} (hc : c * c = 1) : IsLaw (upd c ν) := by
  refine ⟨fun s => ?_, ?_⟩
  · have h1 := hν.nonneg s
    have h2 := hν.nonneg (s * c)
    unfold MixingDiameter.upd
    linarith
  · have h := sum_upd_mul hc ν fun _ => 1
    simp only [mul_one, hν.sum_eq] at h
    rw [h]
    norm_num

/-- The mean of `fa`. -/
def al (ν : P3 → ℝ) : ℝ := ∑ s, ν s * fa s

/-- The mean of `fb`. -/
def be (ν : P3 → ℝ) : ℝ := ∑ s, ν s * fb s

theorem al_upd_sa (ν : P3 → ℝ) : al (upd sa ν) = al ν := by
  have h := sum_upd_mul sa_mul_sa ν fa
  simp only [fa_mul_sa] at h
  unfold al
  rw [h]
  ring

theorem be_upd_sb (ν : P3 → ℝ) : be (upd sb ν) = be ν := by
  have h := sum_upd_mul sb_mul_sb ν fb
  simp only [fb_mul_sb] at h
  unfold be
  rw [h]
  ring

theorem be_upd_sa (ν : P3 → ℝ) : be (upd sa ν) = (al ν + be ν) / 3 := by
  have h := sum_upd_mul sa_mul_sa ν fb
  simp only [fb_mul_sa, mul_sub, Finset.sum_sub_distrib] at h
  unfold al be
  rw [h]
  ring

theorem al_upd_sb (ν : P3 → ℝ) : al (upd sb ν) = (al ν + be ν) / 3 := by
  have h := sum_upd_mul sb_mul_sb ν fa
  simp only [fa_mul_sb, mul_sub, Finset.sum_sub_distrib] at h
  unfold al be
  rw [h]
  ring

/-! ### States and steps -/

/-- The state of the walk, when the coins of the switches are averaged out. -/
structure St (q : ℕ) where
  /-- the place of the walker, lifted to the integers -/
  pos : ℤ
  /-- the place where the present trip began -/
  mark : ℤ
  /-- the number of finished trips -/
  trips : ℕ
  /-- the law of each lamp -/
  law : ZMod (4 * q) → P3 → ℝ

variable {q : ℕ}

/-- The place of the walker on the ring. -/
def St.place (s : St q) : ZMod (4 * q) := (s.pos : ZMod (4 * q))

/-- Half of the ring. -/
def opp (q : ℕ) : ZMod (4 * q) := ((2 * q : ℕ) : ZMod (4 * q))

theorem opp_add_opp : opp q + opp q = 0 := by
  unfold opp
  rw [← Nat.cast_add, show 2 * q + 2 * q = 4 * q by ring, ZMod.natCast_self]

/-- The walker moves by `e`; if the distance to the mark is `q` then, a trip is finished. -/
def move (e : ℤ) (s : St q) : St q :=
  if |s.pos + e - s.mark| < q then ⟨s.pos + e, s.mark, s.trips, s.law⟩
  else ⟨s.pos + e, s.pos + e, s.trips + 1, s.law⟩

/-- The first switch, at the place of the walker. -/
def lampA (s : St q) : St q :=
  ⟨s.pos, s.mark, s.trips, Function.update s.law s.place (upd sa (s.law s.place))⟩

/-- The second switch, at the opposite place. -/
def lampB (s : St q) : St q :=
  ⟨s.pos, s.mark, s.trips,
    Function.update s.law (s.place + opp q) (upd sb (s.law (s.place + opp q)))⟩

/-- The mean of `fa` or `fb`, for the switch `true` or `false`. -/
def val (l : Bool) (ν : P3 → ℝ) : ℝ := if l then al ν else be ν

/-- The place of the walker when they use the switch `true` or `false` for the lamp `x`. -/
def site (l : Bool) (x : ZMod (4 * q)) : ZMod (4 * q) := if l then x else x + opp q

/-- What is known about the lamp `x`. Here `l` is the switch that was used last. Either its mean is
at least `(1/2) ^ trips`, or it has lost one more factor `1/2` and the walker was at the place for
this switch during the present trip. -/
structure LampGood (s : St q) (x : ZMod (4 * q)) : Prop where
  law : IsLaw (s.law x)
  al_le : al (s.law x) ≤ 2 * be (s.law x)
  be_le : be (s.law x) ≤ 2 * al (s.law x)
  last : ∃ l : Bool, (1 / 2 : ℝ) ^ s.trips ≤ val l (s.law x) ∨
    ((1 / 2 : ℝ) ^ (s.trips + 1) ≤ val l (s.law x) ∧
      ∃ p : ℤ, |p - s.mark| < q ∧ (p : ZMod (4 * q)) = site l x)

/-- The states that occur. -/
structure Good (s : St q) : Prop where
  near : |s.pos - s.mark| < q
  lamp : ∀ x, LampGood s x

/-- **The correlation of a lamp with its first state** is at least `(1/2) ^ (trips + 2)`. -/
theorem Good.le_al {s : St q} (hs : Good s) (x : ZMod (4 * q)) :
    (1 / 2 : ℝ) ^ (s.trips + 2) ≤ al (s.law x) := by
  obtain ⟨-, h1, h2, l, h⟩ := hs.lamp x
  have h0 : (0 : ℝ) < (1 / 2 : ℝ) ^ s.trips := by positivity
  have e1 : (1 / 2 : ℝ) ^ (s.trips + 1) = (1 / 2 : ℝ) ^ s.trips * (1 / 2) := pow_succ _ _
  have e2 : (1 / 2 : ℝ) ^ (s.trips + 2) = (1 / 2 : ℝ) ^ s.trips * (1 / 2) * (1 / 2) := by
    rw [pow_succ, pow_succ]
  have h3 : (1 / 2 : ℝ) ^ (s.trips + 1) ≤ val l (s.law x) := by
    rcases h with h | ⟨h, -⟩
    · linarith
    · exact h
  rw [e1] at h3
  rw [e2]
  cases l with
  | true =>
    have h4 : (1 / 2 : ℝ) ^ s.trips * (1 / 2) ≤ al (s.law x) := h3
    linarith
  | false =>
    have h4 : (1 / 2 : ℝ) ^ s.trips * (1 / 2) ≤ be (s.law x) := h3
    linarith

/-- During one trip the walker is not at two opposite places. -/
theorem Good.not_opposite {s : St q} (hs : Good s) {p : ℤ} (hp : |p - s.mark| < q)
    (h : (p : ZMod (4 * q)) = s.place + opp q) : False := by
  have h1 := abs_lt.mp hs.near
  have h2 := abs_lt.mp hp
  have h3 : ((p - s.pos - (2 * q : ℕ) : ℤ) : ZMod (4 * q)) = 0 := by
    have e : ((p - s.pos - (2 * q : ℕ) : ℤ) : ZMod (4 * q)) =
        (p : ZMod (4 * q)) - s.place - opp q := by
      rw [Int.cast_sub, Int.cast_sub, Int.cast_natCast]
      rfl
    rw [e, h]
    ring
  have h4 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h3
  have h5 : p - s.pos - (2 * q : ℕ) = 0 := by
    exact Int.eq_zero_of_abs_lt_dvd h4 (abs_lt.mpr ⟨by omega, by omega⟩)
  omega

theorem Good.move {s : St q} (hs : Good s) (hq : 0 < q) (e : ℤ) : Good (move e s) := by
  unfold MixingDiameter.move
  split_ifs with h
  · exact ⟨h, fun x => ⟨(hs.lamp x).law, (hs.lamp x).al_le, (hs.lamp x).be_le,
      (hs.lamp x).last⟩⟩
  · refine ⟨?_, fun x => ⟨(hs.lamp x).law, (hs.lamp x).al_le, (hs.lamp x).be_le, ?_⟩⟩
    · change |s.pos + e - (s.pos + e)| < (q : ℤ)
      rw [sub_self, abs_zero]
      exact_mod_cast hq
    · obtain ⟨l, h1⟩ := (hs.lamp x).last
      refine ⟨l, Or.inl ?_⟩
      change (1 / 2 : ℝ) ^ (s.trips + 1) ≤ val l (s.law x)
      rcases h1 with h1 | ⟨h1, -⟩
      · have h0 : (0 : ℝ) < (1 / 2 : ℝ) ^ s.trips := by positivity
        rw [pow_succ]
        linarith
      · exact h1

/-- After a switch the new state is good at the lamps that did not change. -/
theorem LampGood.update_of_ne {s : St q} {x y : ZMod (4 * q)} (hx : LampGood s x) (hxy : x ≠ y)
    (ν : P3 → ℝ) : LampGood ⟨s.pos, s.mark, s.trips, Function.update s.law y ν⟩ x := by
  have e : Function.update s.law y ν x = s.law x := Function.update_of_ne hxy _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · change IsLaw (Function.update s.law y ν x)
    rw [e]
    exact hx.law
  · change al (Function.update s.law y ν x) ≤ 2 * be (Function.update s.law y ν x)
    rw [e]
    exact hx.al_le
  · change be (Function.update s.law y ν x) ≤ 2 * al (Function.update s.law y ν x)
    rw [e]
    exact hx.be_le
  · change ∃ l : Bool, (1 / 2 : ℝ) ^ s.trips ≤ val l (Function.update s.law y ν x) ∨
      ((1 / 2 : ℝ) ^ (s.trips + 1) ≤ val l (Function.update s.law y ν x) ∧
        ∃ p : ℤ, |p - s.mark| < q ∧ (p : ZMod (4 * q)) = site l x)
    rw [e]
    exact hx.last

/-- After a switch the new state is good at the lamp that changed, if the new law is good. -/
theorem LampGood.update_self {s : St q} {x : ZMod (4 * q)} {ν : P3 → ℝ} (h1 : IsLaw ν)
    (h2 : al ν ≤ 2 * be ν) (h3 : be ν ≤ 2 * al ν)
    (h4 : ∃ l : Bool, (1 / 2 : ℝ) ^ s.trips ≤ val l ν ∨ ((1 / 2 : ℝ) ^ (s.trips + 1) ≤ val l ν ∧
      ∃ p : ℤ, |p - s.mark| < q ∧ (p : ZMod (4 * q)) = site l x)) :
    LampGood ⟨s.pos, s.mark, s.trips, Function.update s.law x ν⟩ x := by
  have e : Function.update s.law x ν x = ν := Function.update_self _ _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · change IsLaw (Function.update s.law x ν x)
    rw [e]
    exact h1
  · change al (Function.update s.law x ν x) ≤ 2 * be (Function.update s.law x ν x)
    rw [e]
    exact h2
  · change be (Function.update s.law x ν x) ≤ 2 * al (Function.update s.law x ν x)
    rw [e]
    exact h3
  · change ∃ l : Bool, (1 / 2 : ℝ) ^ s.trips ≤ val l (Function.update s.law x ν x) ∨
      ((1 / 2 : ℝ) ^ (s.trips + 1) ≤ val l (Function.update s.law x ν x) ∧
        ∃ p : ℤ, |p - s.mark| < q ∧ (p : ZMod (4 * q)) = site l x)
    rw [e]
    exact h4

theorem Good.lampA {s : St q} (hs : Good s) : Good (lampA s) := by
  refine ⟨hs.near, fun x => ?_⟩
  by_cases hx : x = s.place
  · subst hx
    obtain ⟨h1, h2, h3, l, h4⟩ := hs.lamp s.place
    refine LampGood.update_self (s := s) (h1.upd sa_mul_sa) ?_ ?_ ⟨true, ?_⟩
    · rw [al_upd_sa, be_upd_sa]
      linarith
    · rw [al_upd_sa, be_upd_sa]
      linarith
    · change (1 / 2 : ℝ) ^ s.trips ≤ al (upd sa (s.law s.place)) ∨
        ((1 / 2 : ℝ) ^ (s.trips + 1) ≤ al (upd sa (s.law s.place)) ∧
          ∃ p : ℤ, |p - s.mark| < q ∧ (p : ZMod (4 * q)) = s.place)
      rw [al_upd_sa]
      cases l with
      | true => exact h4
      | false =>
        rcases h4 with h4 | ⟨-, p, hp, hp'⟩
        · refine Or.inr ⟨?_, s.pos, hs.near, rfl⟩
          have h5 : (1 / 2 : ℝ) ^ s.trips ≤ be (s.law s.place) := h4
          rw [pow_succ]
          linarith
        · exact (hs.not_opposite hp hp').elim
  · exact (hs.lamp x).update_of_ne hx _

theorem Good.lampB {s : St q} (hs : Good s) : Good (lampB s) := by
  refine ⟨hs.near, fun x => ?_⟩
  by_cases hx : x = s.place + opp q
  · subst hx
    obtain ⟨h1, h2, h3, l, h4⟩ := hs.lamp (s.place + opp q)
    refine LampGood.update_self (s := s) (h1.upd sb_mul_sb) ?_ ?_ ⟨false, ?_⟩
    · rw [al_upd_sb, be_upd_sb]
      linarith
    · rw [al_upd_sb, be_upd_sb]
      linarith
    · change (1 / 2 : ℝ) ^ s.trips ≤ be (upd sb (s.law (s.place + opp q))) ∨
        ((1 / 2 : ℝ) ^ (s.trips + 1) ≤ be (upd sb (s.law (s.place + opp q))) ∧
          ∃ p : ℤ, |p - s.mark| < q ∧ (p : ZMod (4 * q)) = s.place + opp q + opp q)
      rw [be_upd_sb]
      cases l with
      | true =>
        rcases h4 with h4 | ⟨-, p, hp, hp'⟩
        · refine Or.inr ⟨?_, s.pos, hs.near, ?_⟩
          · have h5 : (1 / 2 : ℝ) ^ s.trips ≤ al (s.law (s.place + opp q)) := h4
            rw [pow_succ]
            linarith
          · rw [add_assoc, opp_add_opp, add_zero]
            rfl
        · exact (hs.not_opposite hp hp').elim
      | false => exact h4
  · exact (hs.lamp x).update_of_ne hx _

/-! ### The number of trips -/

/-- The mean of `Φ` after one step: the walker moves in each direction with probability `1/8`, and
the coin of each switch is thrown with probability `3/8`. -/
def one (Φ : St q → ℝ) (s : St q) : ℝ :=
  1 / 8 * Φ (move 1 s) + 1 / 8 * Φ (move (-1) s) + 3 / 8 * Φ (lampA s) + 3 / 8 * Φ (lampB s)

/-- The mean of `Φ` after `t` steps. -/
def avg : ℕ → (St q → ℝ) → St q → ℝ
  | 0, Φ => Φ
  | t + 1, Φ => one (avg t Φ)

/-- The quantity that grows slowly, on average. When a trip ends, the distance to the mark is `q`,
and the value `2 ^ trips * (q ^ 2 + q ^ 2)` is also the first value of the next trip. -/
def pot (s : St q) : ℝ := 2 ^ s.trips * ((q : ℝ) ^ 2 + ((s.pos : ℝ) - s.mark) ^ 2)

theorem pot_nonneg (s : St q) : 0 ≤ pot s := by
  unfold pot
  positivity

theorem le_pot (s : St q) : 2 ^ s.trips * (q : ℝ) ^ 2 ≤ pot s :=
  mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _)) (pow_nonneg zero_le_two _)

theorem pot_move {s : St q} (hs : Good s) {e : ℤ} (he : |e| ≤ 1) :
    pot (move e s) = 2 ^ s.trips * ((q : ℝ) ^ 2 + ((s.pos : ℝ) + e - s.mark) ^ 2) := by
  unfold MixingDiameter.move
  split_ifs with h
  · change 2 ^ s.trips * ((q : ℝ) ^ 2 + (((s.pos + e : ℤ) : ℝ) - s.mark) ^ 2) = _
    rw [Int.cast_add]
  · have h1 : |s.pos + e - s.mark| = q := by
      refine le_antisymm ?_ (not_lt.mp h)
      have h2 : |s.pos + e - s.mark| ≤ |s.pos - s.mark| + |e| := by
        rw [show s.pos + e - s.mark = s.pos - s.mark + e by ring]
        exact abs_add_le _ _
      have h3 := hs.near
      omega
    have h4 : ((s.pos : ℝ) + e - s.mark) ^ 2 = (q : ℝ) ^ 2 := by
      have h5 : (s.pos + e - s.mark) ^ 2 = (q : ℤ) ^ 2 := by
        rw [← sq_abs (s.pos + e - s.mark), h1]
      exact_mod_cast h5
    rw [h4]
    change 2 ^ (s.trips + 1) * ((q : ℝ) ^ 2 + (((s.pos + e : ℤ) : ℝ) - (s.pos + e : ℤ)) ^ 2) = _
    rw [sub_self]
    ring

/-- **The quantity `pot` grows by a factor of at most `1 + 1 / (4 * q ^ 2)` in each step, on
average.** -/
theorem one_pot_le (hq : 0 < q) {s : St q} (hs : Good s) :
    one pot s ≤ (1 + 1 / (4 * (q : ℝ) ^ 2)) * pot s := by
  have hA : pot (MixingDiameter.lampA s) = pot s := rfl
  have hB : pot (MixingDiameter.lampB s) = pot s := rfl
  have hq' : (0 : ℝ) < 4 * (q : ℝ) ^ 2 := mul_pos four_pos (pow_pos (Nat.cast_pos.mpr hq) 2)
  have h1 : one pot s = pot s + 2 ^ s.trips / 4 := by
    unfold one
    rw [pot_move hs (e := 1) (by norm_num), pot_move hs (e := -1) (by norm_num), hA, hB]
    unfold pot
    push_cast
    ring
  have h2 : (2 : ℝ) ^ s.trips / 4 ≤ 1 / (4 * (q : ℝ) ^ 2) * pot s := by
    have h3 := mul_le_mul_of_nonneg_left (le_pot s) (one_div_pos.mpr hq').le
    have h4 : (2 : ℝ) ^ s.trips / 4 = 1 / (4 * (q : ℝ) ^ 2) * (2 ^ s.trips * (q : ℝ) ^ 2) := by
      rw [div_mul_eq_mul_div, one_mul]
      exact (div_eq_div_iff four_ne_zero hq'.ne').mpr (by ring)
    exact h4.trans_le h3
  rw [h1, add_mul, one_mul]
  linarith

/-- **The number of trips is small for a long time.** If `Φ` is at least `a - C * pot` on all good
states, then its mean after `t` steps is at least `a - C * (1 + 1 / (4 * q ^ 2)) ^ t * pot`. -/
theorem le_avg (hq : 0 < q) {Φ : St q → ℝ} {a C : ℝ} (hC : 0 ≤ C)
    (h : ∀ s, Good s → a - C * pot s ≤ Φ s) :
    ∀ (t : ℕ) (s : St q), Good s →
      a - C * (1 + 1 / (4 * (q : ℝ) ^ 2)) ^ t * pot s ≤ avg t Φ s := by
  obtain ⟨γ, hγ⟩ : ∃ γ : ℝ, γ = 1 + 1 / (4 * (q : ℝ) ^ 2) := ⟨_, rfl⟩
  have hγ0 : 0 ≤ γ := by
    rw [hγ]
    positivity
  rw [← hγ]
  intro t
  induction t with
  | zero =>
    intro s hs
    rw [pow_zero, mul_one]
    exact h s hs
  | succ t ih =>
    intro s hs
    have h1 := ih _ (hs.move hq 1)
    have h2 := ih _ (hs.move hq (-1))
    have h3 := ih _ hs.lampA
    have h4 := ih _ hs.lampB
    have h5 := one_pot_le hq hs
    rw [← hγ] at h5
    have h6 := mul_le_mul_of_nonneg_left h5 (mul_nonneg hC (pow_nonneg hγ0 t))
    have h7 : C * γ ^ (t + 1) * pot s = C * γ ^ t * (γ * pot s) := by ring
    change a - C * γ ^ (t + 1) * pot s ≤ one (avg t Φ) s
    rw [h7]
    unfold one at h6 ⊢
    linarith

/-! ### The first state -/

/-- The first state: the walker is at the place `0`, and all lamps are in the state `1`. -/
def start (q : ℕ) : St q := ⟨0, 0, 0, fun _ s => if s = 1 then 1 else 0⟩

theorem start_law (x : ZMod (4 * q)) (s : P3) : (start q).law x s = if s = 1 then 1 else 0 := rfl

theorem isLaw_start : IsLaw fun s : P3 => if s = 1 then (1 : ℝ) else 0 := by
  refine ⟨fun s => ?_, ?_⟩
  · split_ifs
    · exact zero_le_one
    · exact le_rfl
  · rw [Finset.sum_ite_eq' Finset.univ (1 : P3) fun _ => (1 : ℝ), ite_eq_left (Finset.mem_univ _)]

theorem sum_start_mul (f : P3 → ℝ) : ∑ s : P3, (if s = 1 then (1 : ℝ) else 0) * f s = f 1 := by
  simp only [ite_mul, one_mul, zero_mul]
  rw [Finset.sum_ite_eq' Finset.univ (1 : P3) f, ite_eq_left (Finset.mem_univ _)]

theorem good_start (hq : 0 < q) : Good (start q) := by
  have h1 : al (fun s : P3 => if s = 1 then (1 : ℝ) else 0) = 1 :=
    (sum_start_mul fa).trans (ite_eq_left rfl)
  have h2 : be (fun s : P3 => if s = 1 then (1 : ℝ) else 0) = 1 / 2 :=
    (sum_start_mul fb).trans (ite_eq_right (by decide))
  refine ⟨?_, fun x => ⟨isLaw_start, ?_, ?_, true, Or.inl ?_⟩⟩
  · change |(0 : ℤ) - 0| < q
    rw [sub_zero, abs_zero]
    exact_mod_cast hq
  · change al (fun s : P3 => if s = 1 then (1 : ℝ) else 0) ≤
      2 * be fun s : P3 => if s = 1 then (1 : ℝ) else 0
    rw [h1, h2]
    norm_num
  · change be (fun s : P3 => if s = 1 then (1 : ℝ) else 0) ≤
      2 * al fun s : P3 => if s = 1 then (1 : ℝ) else 0
    rw [h1, h2]
    norm_num
  · change (1 / 2 : ℝ) ^ 0 ≤ al fun s : P3 => if s = 1 then (1 : ℝ) else 0
    exact le_of_eq (by rw [h1, pow_zero])

theorem pot_start : pot (start q) = (q : ℝ) ^ 2 := by
  change 2 ^ 0 * ((q : ℝ) ^ 2 + (((0 : ℤ) : ℝ) - ((0 : ℤ) : ℝ)) ^ 2) = (q : ℝ) ^ 2
  rw [sub_self]
  ring

end MixingDiameter
