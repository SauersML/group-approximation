import GroupApproximation.CoRecursive.Machine
import Mathlib.Algebra.CharP.Two
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Finite groups in which exactly one of the commutators is not `1`

Let `L = n + 1`.  A state consists of a lamp, on or off, at every place of a circle with `3 L` places, a bit, and a
place.  Three permutations of the finite set of states:

* `turnBy 1` moves the place by one;
* `flipBit` changes the bit;
* `lamp` adds the lamp at distance `L` from the place to the bit, and changes the lamp at the place.

In the group `lampGroup n` that they generate, with `x = lamp`, `t = turnBy 1`, `c = flipBit`, the commutator of `x`
and `t^k x t^-k` is `1` for `k ≤ n` and `c⁻¹` for `k = n + 1`.  So this group is `Rich` only if `n` is special.

`twoGroup` is the group with two elements, with `x, t ↦ 1` and `c` the other element.  It is `Rich`.  A word `w` that is
not `1` in it is not `1` in `lampGroup n` for all `n ≥ 2 |w|` (`notMem_lampGroup`), because the lamps that a short word
changes are all close together.
-/

namespace GroupApproximation.CoRecursive

open scoped commutatorElement

/-- In a group, `b a = c a b` says that the commutator of `a` and `b` is `c⁻¹`. -/
theorem mul_commutator_eq_one {G : Type*} [Group G] {a b c : G} (h : b * a = c * (a * b)) : c * ⁅a, b⁆ = 1 := by
  have h1 : ⁅a, b⁆ = a * b * (b * a)⁻¹ := by
    rw [commutatorElement_def, _root_.mul_inv_rev, ← mul_assoc]
  rw [h1, h, _root_.mul_inv_rev, mul_inv_cancel_left, mul_inv_cancel]

/-! ### The permutations -/

/-- Lamps on a circle with `M` places, a bit, and a place. -/
abbrev State (M : ℕ) : Type := (ZMod M → ZMod 2) × ZMod 2 × ZMod M

section Circle

variable {M : ℕ}

/-- The lamp at the place `s` alone. -/
def dot (s : ZMod M) : ZMod M → ZMod 2 := fun i => if i = s then 1 else 0

theorem dot_self (s : ZMod M) : dot s s = 1 := if_pos rfl

theorem dot_ne {s i : ZMod M} (h : i ≠ s) : dot s i = 0 := if_neg h

theorem dot_add_dot (s : ZMod M) : dot s + dot s = 0 := funext fun i => CharTwo.add_self_eq_zero (dot s i)

theorem add_one_add_one (d : ZMod 2) : d + 1 + 1 = d := by
  rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]

/-- Add the lamp at distance `L` to the bit, and change the lamp at the place. -/
def lampMap (L : ZMod M) (p : State M) : State M := (p.1 + dot p.2.2, p.2.1 + p.1 (p.2.2 + L), p.2.2)

theorem lampMap_involutive {L : ZMod M} (hL : L ≠ 0) : Function.Involutive (lampMap L) := by
  rintro ⟨v, d, s⟩
  have h1 : s + L ≠ s := fun h => hL (by linear_combination h)
  have h2 : (v + dot s) (s + L) = v (s + L) := by rw [Pi.add_apply, dot_ne h1, add_zero]
  change (v + dot s + dot s, d + v (s + L) + (v + dot s) (s + L), s) = (v, d, s)
  rw [h2, add_assoc, dot_add_dot, add_zero, add_assoc, CharTwo.add_self_eq_zero, add_zero]

/-- Move the place by `a`. -/
def turnBy (a : ZMod M) : Equiv.Perm (State M) where
  toFun p := (p.1, p.2.1, p.2.2 + a)
  invFun p := (p.1, p.2.1, p.2.2 - a)
  left_inv p := Prod.ext rfl (Prod.ext rfl (add_sub_cancel_right p.2.2 a))
  right_inv p := Prod.ext rfl (Prod.ext rfl (sub_add_cancel p.2.2 a))

theorem turnBy_pow (k : ℕ) : (turnBy (1 : ZMod M)) ^ k = turnBy (k : ZMod M) := by
  induction k with
  | zero =>
    refine Equiv.ext fun p => ?_
    rw [pow_zero, Equiv.Perm.one_apply]
    change p = (p.1, p.2.1, p.2.2 + ((0 : ℕ) : ZMod M))
    rw [Nat.cast_zero, add_zero]
  | succ k ih =>
    refine Equiv.ext fun p => ?_
    rw [pow_succ, ih, Equiv.Perm.mul_apply]
    change (p.1, p.2.1, p.2.2 + 1 + (k : ZMod M)) = (p.1, p.2.1, p.2.2 + ((k + 1 : ℕ) : ZMod M))
    rw [Nat.cast_succ, add_assoc, add_comm (1 : ZMod M)]

/-- Change the bit. -/
def flipBit : Equiv.Perm (State M) where
  toFun p := (p.1, p.2.1 + 1, p.2.2)
  invFun p := (p.1, p.2.1 + 1, p.2.2)
  left_inv p := Prod.ext rfl (Prod.ext (add_one_add_one p.2.1) rfl)
  right_inv p := Prod.ext rfl (Prod.ext (add_one_add_one p.2.1) rfl)

/-- `lampMap` as a permutation. -/
def lamp (L : ZMod M) (hL : L ≠ 0) : Equiv.Perm (State M) := (lampMap_involutive hL).toPerm (lampMap L)

/-- The conjugate of `lamp` by a turn acts at another place. -/
theorem conj_apply {L : ZMod M} (hL : L ≠ 0) (a : ZMod M) (p : State M) : (turnBy a * lamp L hL * (turnBy a)⁻¹) p
    = (p.1 + dot (p.2.2 - a), p.2.1 + p.1 (p.2.2 - a + L), p.2.2) := by
  change (p.1 + dot (p.2.2 - a), p.2.1 + p.1 (p.2.2 - a + L), p.2.2 - a + a) = _
  rw [sub_add_cancel]

theorem lamp_mul_conj {L : ZMod M} (hL : L ≠ 0) {a : ZMod M} (h1 : L ≠ a) (h2 : L + a ≠ 0) :
    lamp L hL * (turnBy a * lamp L hL * (turnBy a)⁻¹) = turnBy a * lamp L hL * (turnBy a)⁻¹ * lamp L hL := by
  refine Equiv.ext fun p => ?_
  obtain ⟨v, d, s⟩ := p
  have h3 : s + L ≠ s - a := fun h => h2 (by linear_combination h)
  have h4 : s - a + L ≠ s := fun h => h1 (by linear_combination h)
  rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply (turnBy a * lamp L hL * (turnBy a)⁻¹), conj_apply, conj_apply]
  change (v + dot (s - a) + dot s, d + v (s - a + L) + (v + dot (s - a)) (s + L), s)
    = (v + dot s + dot (s - a), d + v (s + L) + (v + dot s) (s - a + L), s)
  rw [Pi.add_apply, Pi.add_apply, dot_ne h3, dot_ne h4, add_zero, add_zero, add_right_comm v, add_right_comm d]

theorem conj_mul_lamp {L : ZMod M} (hL : L ≠ 0) (h2 : L + L ≠ 0) :
    turnBy L * lamp L hL * (turnBy L)⁻¹ * lamp L hL
      = flipBit * (lamp L hL * (turnBy L * lamp L hL * (turnBy L)⁻¹)) := by
  refine Equiv.ext fun p => ?_
  obtain ⟨v, d, s⟩ := p
  have h3 : s + L ≠ s - L := fun h => h2 (by linear_combination h)
  have h4 : ∀ a b : ZMod 2, d + a + (b + 1) = d + b + a + 1 := fun a b => by ring
  rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply flipBit, Equiv.Perm.mul_apply (lamp L hL), conj_apply, conj_apply]
  change (v + dot s + dot (s - L), d + v (s + L) + (v + dot s) (s - L + L), s)
    = (v + dot (s - L) + dot s, d + v (s - L + L) + (v + dot (s - L)) (s + L) + 1, s)
  rw [sub_add_cancel, Pi.add_apply, Pi.add_apply, dot_ne h3, dot_self, add_zero, add_right_comm v, h4]

end Circle

/-! ### The finite groups -/

/-- The distance `n + 1` on the circle with `3 (n + 1)` places. -/
def gap (n : ℕ) : ZMod (3 * (n + 1)) := ((n + 1 : ℕ) : ZMod (3 * (n + 1)))

theorem gap_add_ne {n k : ℕ} (hk : k ≤ n + 1) : gap n + (k : ZMod (3 * (n + 1))) ≠ 0 := by
  intro h
  rw [gap, ← Nat.cast_add, ZMod.natCast_eq_zero_iff] at h
  have h1 := Nat.le_of_dvd (by omega) h
  omega

theorem gap_ne_zero (n : ℕ) : gap n ≠ 0 := by
  have h := gap_add_ne (Nat.zero_le (n + 1))
  rwa [Nat.cast_zero, add_zero] at h

theorem gap_ne {n k : ℕ} (hk : k ≤ n) : gap n ≠ (k : ZMod (3 * (n + 1))) := by
  intro h
  have h1 := ((ZMod.natCast_eq_natCast_iff _ _ _).1 h).eq_of_lt_of_lt (by omega) (by omega)
  omega

/-- The three permutations. -/
def lampGen (n : ℕ) : Fin 3 → Equiv.Perm (State (3 * (n + 1))) := ![lamp (gap n) (gap_ne_zero n), turnBy 1, flipBit]

/-- The marked group that they generate, as a normal subgroup of the free group. -/
def lampGroup (n : ℕ) : Subgroup (FreeGroup (Fin 3)) := (FreeGroup.lift (lampGen n)).ker

instance (n : ℕ) : (lampGroup n).Normal := MonoidHom.normal_ker _

instance (n : ℕ) : (lampGroup n).FiniteIndex := by
  have : NeZero (3 * (n + 1)) := ⟨by omega⟩
  exact Subgroup.finiteIndex_ker _

theorem relWord_mem {n k : ℕ} (hk : k ≤ n) : FreeGroup.mk (relWord k) ∈ lampGroup n := by
  rw [lampGroup, MonoidHom.mem_ker, lift_relWord, commutatorElement_eq_one_iff_mul_comm]
  change lamp (gap n) (gap_ne_zero n) * (turnBy 1 ^ k * lamp (gap n) (gap_ne_zero n) * (turnBy 1 ^ k)⁻¹)
    = turnBy 1 ^ k * lamp (gap n) (gap_ne_zero n) * (turnBy 1 ^ k)⁻¹ * lamp (gap n) (gap_ne_zero n)
  rw [turnBy_pow]
  exact lamp_mul_conj _ (gap_ne hk) (gap_add_ne (by omega))

theorem testWord_mem (n : ℕ) : FreeGroup.mk (testWord (n + 1)) ∈ lampGroup n := by
  rw [lampGroup, MonoidHom.mem_ker, lift_testWord]
  refine mul_commutator_eq_one ?_
  change turnBy 1 ^ (n + 1) * lamp (gap n) (gap_ne_zero n) * (turnBy 1 ^ (n + 1))⁻¹ * lamp (gap n) (gap_ne_zero n)
    = flipBit * (lamp (gap n) (gap_ne_zero n) * (turnBy 1 ^ (n + 1) * lamp (gap n) (gap_ne_zero n)
      * (turnBy 1 ^ (n + 1))⁻¹))
  rw [turnBy_pow]
  exact conj_mul_lamp _ (gap_add_ne le_rfl)

/-- **The finite group `lampGroup n` is `Rich` only if `n` is special.** -/
theorem special_of_rich {n : ℕ} (h : Rich (lampGroup n)) : Special n := by
  rcases h with h | ⟨m, hm, h⟩
  · exact absurd (testWord_mem n) (h (n + 1))
  · rcases lt_trichotomy m n with h1 | h1 | h1
    · exact absurd (relWord_mem (k := m + 1) h1) (h _ List.mem_cons_self)
    · exact h1 ▸ hm
    · exact absurd (testWord_mem n)
        (h _ (List.mem_cons_of_mem _ (List.mem_map.2 ⟨n + 1, List.mem_range.2 (by omega), rfl⟩)))

/-! ### The group with two elements -/

/-- `x, t ↦ 1`, and `c` is the other element. -/
def twoGen : Fin 3 → Multiplicative (ZMod 2) := ![1, 1, Multiplicative.ofAdd 1]

/-- The group with two elements, marked by `twoGen`. -/
def twoGroup : Subgroup (FreeGroup (Fin 3)) := (FreeGroup.lift twoGen).ker

instance : twoGroup.Normal := MonoidHom.normal_ker _

instance : twoGroup.FiniteIndex := by
  have : Finite (Multiplicative (ZMod 2)) := inferInstanceAs (Finite (ZMod 2))
  exact Subgroup.finiteIndex_ker _

theorem rich_twoGroup : Rich twoGroup := by
  refine Or.inl fun k h => ?_
  rw [twoGroup, MonoidHom.mem_ker, lift_testWord, show twoGen 0 = 1 from rfl, commutatorElement_one_left, mul_one] at h
  have h1 : Multiplicative.ofAdd (1 : ZMod 2) = Multiplicative.ofAdd 0 := h
  exact absurd (Multiplicative.ofAdd.injective h1) (by decide)

/-! ### Short words -/

/-- What a word of length `l ≤ n / 2` can do to the state with all lamps off, bit `0` and place `0`: the place and all
lamps that are on have distance at most `l` from `0`, and the bit is the value of the word in the group with two
elements. -/
theorem short_word (n : ℕ) (w : Word) (hw : 2 * w.length ≤ n) :
    ∃ a : ℤ, -(w.length : ℤ) ≤ a ∧ a ≤ w.length ∧ (FreeGroup.lift (lampGen n) (FreeGroup.mk w) 0).2.2 = a ∧
      (∀ i, (FreeGroup.lift (lampGen n) (FreeGroup.mk w) 0).1 i ≠ 0 →
        ∃ b : ℤ, -(w.length : ℤ) ≤ b ∧ b ≤ w.length ∧ i = b) ∧
      Multiplicative.ofAdd (FreeGroup.lift (lampGen n) (FreeGroup.mk w) 0).2.1
        = FreeGroup.lift twoGen (FreeGroup.mk w) := by
  have three : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide
  induction w with
  | nil =>
    rw [← FreeGroup.one_eq_mk, map_one, map_one, Equiv.Perm.one_apply]
    exact ⟨0, by simp, by simp, by simp, fun i hi => (hi rfl).elim, rfl⟩
  | cons l w ih =>
    obtain ⟨i, b⟩ := l
    rw [List.length_cons] at hw
    obtain ⟨a, ha1, ha2, ha, hl, hb⟩ := ih (by omega)
    rw [lift_cons, lift_cons, Equiv.Perm.mul_apply, List.length_cons, Nat.cast_succ]
    obtain ⟨p, hp⟩ : ∃ p, p = FreeGroup.lift (lampGen n) (FreeGroup.mk w) 0 := ⟨_, rfl⟩
    rw [← hp] at ha hl hb ⊢
    rw [← hb]
    obtain ⟨v, d, s⟩ := p
    have ha' : s = (a : ZMod (3 * (n + 1))) := ha
    rcases three i with rfl | rfl | rfl
    · -- the letter `x`: the lamp at distance `n + 1` is off
      have h1 : v (s + gap n) = 0 := by
        by_contra h2
        obtain ⟨j, hj1, hj2, hj⟩ := hl _ h2
        have h3 : ((a + ((n + 1 : ℕ) : ℤ) - j : ℤ) : ZMod (3 * (n + 1))) = 0 := by
          rw [Int.cast_sub, Int.cast_add, Int.cast_natCast, ← hj, ← ha', gap, sub_self]
        have h4 := Int.le_of_dvd (by omega) ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 h3)
        omega
      have h2 : (cond b (lampGen n 0) (lampGen n 0)⁻¹) (v, d, s) = (v + dot s, d + v (s + gap n), s) := by
        cases b <;> rfl
      have h3 : cond b (twoGen 0) (twoGen 0)⁻¹ = 1 := by cases b <;> rfl
      refine ⟨a, by omega, by omega, ?_⟩
      rw [h2, h3, one_mul, h1, add_zero]
      refine ⟨ha, fun i hi => ?_, rfl⟩
      by_cases h4 : i = s
      · exact ⟨a, by omega, by omega, h4.trans ha⟩
      · obtain ⟨j, hj1, hj2, hj⟩ := hl i fun h5 => hi (by
          change v i + dot s i = 0
          rw [dot_ne h4, add_zero]
          exact h5)
        exact ⟨j, by omega, by omega, hj⟩
    · -- the letter `t`
      have h3 : cond b (twoGen 1) (twoGen 1)⁻¹ = 1 := by cases b <;> rfl
      have hl' : ∀ i, v i ≠ 0 → ∃ j : ℤ, -((w.length : ℤ) + 1) ≤ j ∧ j ≤ w.length + 1 ∧ i = j := fun i hi => by
        obtain ⟨j, hj1, hj2, hj⟩ := hl i hi
        exact ⟨j, by omega, by omega, hj⟩
      rw [h3, one_mul]
      cases b with
      | true =>
        refine ⟨a + 1, by omega, by omega, ?_, hl', rfl⟩
        change s + 1 = _
        rw [Int.cast_add, Int.cast_one, ha']
      | false =>
        refine ⟨a - 1, by omega, by omega, ?_, hl', rfl⟩
        change s - 1 = _
        rw [Int.cast_sub, Int.cast_one, ha']
    · -- the letter `c`
      have h2 : (cond b (lampGen n 2) (lampGen n 2)⁻¹) (v, d, s) = (v, d + 1, s) := by cases b <;> rfl
      have h3 : cond b (twoGen 2) (twoGen 2)⁻¹ = Multiplicative.ofAdd 1 := by cases b <;> rfl
      refine ⟨a, by omega, by omega, ?_⟩
      rw [h2, h3]
      refine ⟨ha, fun i hi => ?_, ?_⟩
      · obtain ⟨j, hj1, hj2, hj⟩ := hl i hi
        exact ⟨j, by omega, by omega, hj⟩
      · change Multiplicative.ofAdd (d + 1) = Multiplicative.ofAdd 1 * Multiplicative.ofAdd d
        rw [ofAdd_add, mul_comm]

/-- **A short word that is not `1` in the group with two elements is not `1` in `lampGroup n`.** -/
theorem notMem_lampGroup {n : ℕ} {w : Word} (hw : 2 * w.length ≤ n) (h : FreeGroup.mk w ∉ twoGroup) :
    FreeGroup.mk w ∉ lampGroup n := by
  intro h1
  obtain ⟨_, _, _, _, _, h2⟩ := short_word n w hw
  rw [lampGroup, MonoidHom.mem_ker] at h1
  rw [h1, Equiv.Perm.one_apply] at h2
  exact h (MonoidHom.mem_ker.2 h2.symm)

end GroupApproximation.CoRecursive
