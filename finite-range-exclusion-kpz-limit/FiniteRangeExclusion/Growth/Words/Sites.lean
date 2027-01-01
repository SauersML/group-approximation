/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FiniteRangeExclusion.Growth.Words.Chains
public import FiniteRangeExclusion.Growth.Words.Window

/-!
# The line and the ring: parity and windows

Two paths whose heights differ by an even number at one site differ by an even number everywhere, on
the line and on the ring. On the ring a site `z` lies in the window `x + 1, ..., x + m` if and only if
the distance `(z - x).val` from `x` to the right is between `1` and `m`.
-/

@[expose] public section

set_option autoImplicit false

namespace FiniteRangeExclusion.Growth.Words

section General

variable {V : Type*} [AddCommGroupWithOne V]

theorem IsPath.even_sub_add {h g : V → ℤ} (hh : IsPath h) (hg : IsPath g) {y : V}
    (he : Even (g y - h y)) (n : ℕ) : Even (g (y + (n : V)) - h (y + (n : V))) := by
  induction n with
  | zero =>
    rw [Nat.cast_zero, add_zero]
    exact he
  | succ n ih =>
    have h1 := hh.even_sub_succ hg ih
    rwa [site_succ] at h1

theorem IsPath.even_sub_sub {h g : V → ℤ} (hh : IsPath h) (hg : IsPath g) {y : V}
    (he : Even (g y - h y)) (n : ℕ) : Even (g (y - (n : V)) - h (y - (n : V))) := by
  induction n with
  | zero =>
    rw [Nat.cast_zero, sub_zero]
    exact he
  | succ n ih =>
    have h1 := hh.even_sub_pred hg ih
    rwa [sub_sub, ← Nat.cast_one (R := V), ← Nat.cast_add] at h1

end General

/-- On the line the parity of the difference of two paths is the same everywhere. -/
theorem even_sub_int {h g : ℤ → ℤ} (hh : IsPath h) (hg : IsPath g) {y : ℤ}
    (he : Even (g y - h y)) (z : ℤ) : Even (g z - h z) := by
  rcases le_total y z with h1 | h1
  · have h2 := hh.even_sub_add hg he (z - y).toNat
    have h3 : y + (((z - y).toNat : ℕ) : ℤ) = z := by omega
    rwa [h3] at h2
  · have h2 := hh.even_sub_sub hg he (y - z).toNat
    have h3 : y - (((y - z).toNat : ℕ) : ℤ) = z := by omega
    rwa [h3] at h2

/-- On the ring the parity of the difference of two paths is the same everywhere. -/
theorem even_sub_zmod {N : ℕ} [NeZero N] {h g : ZMod N → ℤ} (hh : IsPath h) (hg : IsPath g)
    {y : ZMod N} (he : Even (g y - h y)) (z : ZMod N) : Even (g z - h z) := by
  have h2 := hh.even_sub_add hg he (z - y).val
  rwa [ZMod.natCast_zmod_val, add_sub_cancel] at h2

/-- The window on the line. -/
theorem mem_window_int {m : ℕ} {x z : ℤ} : z ∈ window x m ↔ x < z ∧ z ≤ x + (m : ℤ) := by
  constructor
  · intro h
    obtain ⟨k, hk, e⟩ := mem_window.1 h
    omega
  · rintro ⟨h1, h2⟩
    exact mem_window.2 ⟨(z - x - 1).toNat, by omega, by omega⟩

/-- The window on the ring. -/
theorem mem_window_zmod {N m : ℕ} (hN : m + 2 ≤ N) {x z : ZMod N} :
    z ∈ window x m ↔ (z - x).val ≠ 0 ∧ (z - x).val ≤ m := by
  haveI : NeZero N := ⟨by omega⟩
  constructor
  · intro h
    obtain ⟨k, hk, rfl⟩ := mem_window.1 h
    rw [add_sub_cancel_left, ZMod.val_natCast_of_lt (by omega)]
    omega
  · rintro ⟨h1, h2⟩
    refine mem_window.2 ⟨(z - x).val - 1, by omega, ?_⟩
    have h3 : (z - x).val - 1 + 1 = (z - x).val := by omega
    rw [h3, ZMod.natCast_zmod_val, add_sub_cancel]

/-- Outside the window on the ring. -/
theorem not_mem_window_zmod {N m : ℕ} (hN : m + 2 ≤ N) {x z : ZMod N} :
    z ∉ window x m ↔ (z - x).val = 0 ∨ m < (z - x).val := by
  rw [mem_window_zmod hN]
  omega

end FiniteRangeExclusion.Growth.Words
