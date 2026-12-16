/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HigmanSofic.ChainModel

/-!
# The odometer

Take a circle of `K` places with a digit in `ZMod m` at each place. The odometer
`tau s i` adds one to the number written at the places `i, i+1, …, i+s-1`, with
the lowest digit at `i`, and throws the last carry away. Its `m`-th power is the
odometer `tau (s-1) (i+1)`. If the `r`-th power leaves the first `q` digits
unchanged, then `m ^ q` divides `r`.
-/

@[expose] public section

set_option autoImplicit false

open Function

namespace HigmanSofic

section Carry

variable {I : Type} [DecidableEq I] {m : ℕ}

/-- `f` neither reads nor changes the digit at the place `j`. -/
def IsLocal (j : I) (f : (I → ZMod m) → (I → ZMod m)) : Prop :=
  ∀ d a, f (update d j a) = update (f d) j a

theorem IsLocal.apply {j : I} {f : (I → ZMod m) → (I → ZMod m)} (h : IsLocal j f)
    (d : I → ZMod m) : f d j = d j := by
  have h1 := congrFun (h d (d j)) j
  rwa [update_eq_self, update_self] at h1

theorem IsLocal.iterate {j : I} {f : (I → ZMod m) → (I → ZMod m)} (h : IsLocal j f) (k : ℕ) :
    IsLocal j (f^[k]) := by
  induction k with
  | zero => exact fun d a => rfl
  | succ k ih =>
    intro d a
    rw [iterate_succ_apply', iterate_succ_apply', ih d a, h _ _]

/-- Add one to the digit at `i`; if this produces a carry, apply `f` as well. -/
def addCarry (i : I) (f : (I → ZMod m) → (I → ZMod m)) (d : I → ZMod m) : I → ZMod m :=
  update (if d i = -1 then f d else d) i (d i + 1)

theorem addCarry_apply_self (i : I) (f : (I → ZMod m) → (I → ZMod m)) (d : I → ZMod m) :
    addCarry i f d i = d i + 1 := by
  rw [addCarry, update_self]

theorem addCarry_isLocal {i j : I} (hij : j ≠ i) {f : (I → ZMod m) → (I → ZMod m)}
    (hf : IsLocal j f) : IsLocal j (addCarry i f) := by
  intro d a
  unfold addCarry
  rw [update_of_ne hij.symm, hf d a, update_comm hij.symm]
  split_ifs <;> rfl

/-- The carry formula. -/
theorem addCarry_iterate [NeZero m] {i : I} {f : (I → ZMod m) → (I → ZMod m)}
    (hf : IsLocal i f) (j : ℕ) (d : I → ZMod m) :
    (addCarry i f)^[j] d = update (f^[((d i).val + j) / m] d) i (d i + j) := by
  induction j with
  | zero =>
    rw [Nat.add_zero, Nat.div_eq_of_lt (ZMod.val_lt (d i)), Nat.cast_zero, add_zero]
    exact (update_eq_self i d).symm
  | succ j ih =>
    have hcarry : m ∣ (d i).val + j + 1 ↔ d i + (j : ZMod m) = -1 := by
      rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_add, Nat.cast_one,
        ZMod.natCast_zmod_val]
      exact eq_neg_iff_add_eq_zero.symm
    have hdiv : ((d i).val + (j + 1)) / m =
        ((d i).val + j) / m + if d i + (j : ZMod m) = -1 then 1 else 0 := by
      rw [← Nat.add_assoc, Nat.succ_div]
      by_cases h : d i + (j : ZMod m) = -1
      · rw [ite_eq_left (hcarry.2 h), ite_eq_left h]
      · rw [ite_eq_right (mt hcarry.1 h), ite_eq_right h]
    rw [iterate_succ_apply', ih, addCarry, update_self, hdiv, Nat.cast_add, Nat.cast_one,
      ← add_assoc]
    by_cases h : d i + (j : ZMod m) = -1
    · rw [ite_eq_left h, ite_eq_left h, hf _ _, update_idem, iterate_succ_apply']
    · rw [ite_eq_right h, ite_eq_right h, update_idem, Nat.add_zero]

theorem addCarry_iterate_base [NeZero m] {i : I} {f : (I → ZMod m) → (I → ZMod m)}
    (hf : IsLocal i f) : (addCarry i f)^[m] = f := by
  funext d
  have h : ((d i).val + m) / m = 1 := by
    rw [Nat.add_div_right _ (Nat.pos_of_ne_zero (NeZero.ne m)),
      Nat.div_eq_of_lt (ZMod.val_lt (d i))]
  rw [addCarry_iterate hf, h, ZMod.natCast_self, add_zero, iterate_one]
  conv_lhs => rw [← hf.apply d]
  exact update_eq_self i (f d)

end Carry

section Tau

variable (m : ℕ) {K : ℕ}

/-- The odometer on the places `i, …, i+s-1`. -/
def tau : ℕ → ZMod K → (ZMod K → ZMod m) → (ZMod K → ZMod m)
  | 0, _ => id
  | s + 1, i => addCarry i (tau s (i + 1))

theorem tau_isLocal (s : ℕ) (i j : ZMod K) (h : ∀ t : ℕ, t < s → j ≠ i + t) :
    IsLocal j (tau m s i) := by
  induction s generalizing i with
  | zero => exact fun d a => rfl
  | succ s ih =>
    refine addCarry_isLocal (by simpa using h 0 (Nat.succ_pos s)) (ih (i + 1) fun t ht => ?_)
    have h1 := h (t + 1) (by omega)
    rwa [Nat.cast_add, Nat.cast_one, add_comm (t : ZMod K) 1, ← add_assoc] at h1

theorem natCast_ne_zero_of_lt {t : ℕ} (h0 : 0 < t) (ht : t < K) : (t : ZMod K) ≠ 0 := by
  intro h
  exact absurd (Nat.le_of_dvd h0 ((ZMod.natCast_eq_zero_iff t K).1 h)) (by omega)

theorem tau_isLocal_self {s : ℕ} (hs : s < K) (i : ZMod K) : IsLocal i (tau m s (i + 1)) := by
  refine tau_isLocal m s (i + 1) i fun t ht h => ?_
  refine natCast_ne_zero_of_lt (K := K) (t := t + 1) (Nat.succ_pos t) (by omega) ?_
  rw [Nat.cast_add, Nat.cast_one]
  have h1 : i + ((t : ZMod K) + 1) = i + 0 := by
    rw [add_zero]
    calc i + ((t : ZMod K) + 1) = i + 1 + t := by ring
      _ = i := h.symm
  exact add_left_cancel h1

theorem tau_iterate_base [NeZero m] {s : ℕ} (hs : s < K) (i : ZMod K) :
    (tau m (s + 1) i)^[m] = tau m s (i + 1) :=
  addCarry_iterate_base (tau_isLocal_self m hs i)

theorem tau_iterate_order [NeZero m] {s : ℕ} (hs : s ≤ K) (i : ZMod K) :
    (tau m s i)^[m ^ s] = id := by
  induction s generalizing i with
  | zero =>
    rw [pow_zero, iterate_one]
    rfl
  | succ s ih =>
    rw [pow_succ', iterate_mul, tau_iterate_base m (by omega : s < K), ih (by omega)]

/-- The odometer as a permutation. -/
def tauPerm [NeZero m] {s : ℕ} (hs : s ≤ K) (i : ZMod K) : Equiv.Perm (ZMod K → ZMod m) where
  toFun := tau m s i
  invFun := (tau m s i)^[m ^ s - 1]
  left_inv := by
    intro d
    have h : (m ^ s - 1).succ = m ^ s :=
      Nat.succ_pred_eq_of_pos (Nat.pos_of_ne_zero (pow_ne_zero s (NeZero.ne m)))
    rw [← iterate_succ_apply, h, tau_iterate_order m hs, id_eq]
  right_inv := by
    intro d
    have h : (m ^ s - 1).succ = m ^ s :=
      Nat.succ_pred_eq_of_pos (Nat.pos_of_ne_zero (pow_ne_zero s (NeZero.ne m)))
    rw [← iterate_succ_apply' (tau m s i), h, tau_iterate_order m hs, id_eq]

variable [NeZero m]

theorem tauPerm_apply {s : ℕ} (hs : s ≤ K) (i : ZMod K) (d : ZMod K → ZMod m) :
    tauPerm m hs i d = tau m s i d := rfl

theorem tauPerm_pow_base {s : ℕ} (hs : s + 1 ≤ K) (i : ZMod K) :
    tauPerm m hs i ^ m = tauPerm m (Nat.le_of_succ_le hs) (i + 1) := by
  refine Equiv.ext fun d => ?_
  rw [Equiv.Perm.coe_pow]
  exact congrFun (tau_iterate_base m hs i) d

theorem tauPerm_pow_order {s : ℕ} (hs : s ≤ K) (i : ZMod K) :
    tauPerm m hs i ^ (m ^ s) = 1 := by
  refine Equiv.ext fun d => ?_
  rw [Equiv.Perm.coe_pow]
  exact congrFun (tau_iterate_order m hs i) d

/-- The odometer does not change the digits outside its places. -/
theorem tauPerm_zpow_outside {s : ℕ} (hs : s ≤ K) (i j : ZMod K)
    (h : ∀ t : ℕ, t < s → j ≠ i + t) (r : ℤ) (d : ZMod K → ZMod m) :
    (tauPerm m hs i ^ r) d j = d j :=
  invariant_zpow (σ := tauPerm m hs i) (θ := fun d : ZMod K → ZMod m => d j)
    (fun d => (tau_isLocal m s i j h).apply d) r d

/-- If a power of the odometer leaves the first `q` digits unchanged, then the
exponent is divisible by `m ^ q`. -/
theorem dvd_of_tauPerm_zpow {s q : ℕ} (hs : s ≤ K) (hq : q ≤ s) (i : ZMod K) (r : ℤ)
    (d : ZMod K → ZMod m)
    (h : ∀ t : ℕ, t < q → (tauPerm m hs i ^ r) d (i + t) = d (i + t)) :
    ((m ^ q : ℕ) : ℤ) ∣ r := by
  induction q generalizing s i r with
  | zero => simp
  | succ q ih =>
    obtain ⟨s, rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
    have h0 : (tauPerm m hs i ^ r) d i = d i := by simpa using h 0 (Nat.succ_pos q)
    have h1 : (tauPerm m hs i ^ r) d i = d i + r :=
      clock_zpow (σ := tauPerm m hs i) (θ := fun d : ZMod K → ZMod m => d i)
        (fun d => addCarry_apply_self i _ d) r d
    have h2 : (m : ℤ) ∣ r := by
      refine (ZMod.intCast_zmod_eq_zero_iff_dvd r m).1 ?_
      rw [h0] at h1
      simpa using h1.symm
    obtain ⟨r', rfl⟩ := h2
    have h3 : tauPerm m hs i ^ ((m : ℤ) * r') =
        tauPerm m (Nat.le_of_succ_le hs) (i + 1) ^ r' := by
      rw [zpow_mul, zpow_natCast, tauPerm_pow_base]
    have h4 := ih (Nat.le_of_succ_le hs) (by omega) (i + 1) r' fun t ht => by
      have h5 := h (t + 1) (by omega)
      rw [h3] at h5
      have h6 : i + ((t + 1 : ℕ) : ZMod K) = i + 1 + t := by
        rw [Nat.cast_add, Nat.cast_one]
        ring
      rwa [h6] at h5
    rw [pow_succ', Nat.cast_mul]
    exact mul_dvd_mul_left (m : ℤ) h4

omit [NeZero m] in
/-- Two consecutive odometers differ only where all digits are full. -/
theorem tau_succ_eq {s : ℕ} (i : ZMod K) (d : ZMod K → ZMod m)
    (h : ∃ t : ℕ, t < s ∧ d (i + t) ≠ -1) : tau m (s + 1) i d = tau m s i d := by
  induction s generalizing i with
  | zero =>
    obtain ⟨t, ht, _⟩ := h
    exact absurd ht (Nat.not_lt_zero t)
  | succ s ih =>
    change addCarry i (tau m (s + 1) (i + 1)) d = addCarry i (tau m s (i + 1)) d
    unfold addCarry
    by_cases h0 : d i = -1
    · rw [ite_eq_left h0, ite_eq_left h0, ih (i + 1)]
      obtain ⟨t, ht, hd⟩ := h
      cases t with
      | zero => exact absurd (by simpa using h0) hd
      | succ t =>
        refine ⟨t, by omega, ?_⟩
        have h6 : i + ((t + 1 : ℕ) : ZMod K) = i + 1 + t := by
          rw [Nat.cast_add, Nat.cast_one]
          ring
        rwa [h6] at hd
    · rw [ite_eq_right h0, ite_eq_right h0]

end Tau

end HigmanSofic
