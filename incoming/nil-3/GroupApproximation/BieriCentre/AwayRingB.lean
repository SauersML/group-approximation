/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.GroupTheory.Finiteness
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.Tactic.Ring

/-! Fallback: elementary proof, written by short-alien. Only for a build test. -/

set_option autoImplicit false

namespace BieriCentre.Fallback

section Ring

variable {p : ℕ}

/-- What is used of the ring `ℤ[1/p]`. -/
lemma away_props (hp : p.Prime) :
    IsDomain (Localization.Away (p : ℤ)) ∧ CharZero (Localization.Away (p : ℤ)) ∧
      ∃ π : (Localization.Away (p : ℤ))ˣ, (π : Localization.Away (p : ℤ)) = p ∧
        ∀ r : Localization.Away (p : ℤ), ∃ (i : ℕ) (z : ℤ),
          (p : Localization.Away (p : ℤ)) ^ i * r = z := by
  have h0 : (p : ℤ) ≠ 0 := Int.natCast_ne_zero.2 hp.ne_zero
  have hM : Submonoid.powers (p : ℤ) ≤ nonZeroDivisors ℤ :=
    powers_le_nonZeroDivisors_of_noZeroDivisors h0
  have hcast : ∀ z : ℤ, algebraMap ℤ (Localization.Away (p : ℤ)) z = z := fun z =>
    eq_intCast _ z
  have hpp : algebraMap ℤ (Localization.Away (p : ℤ)) (p : ℤ) = p := by
    rw [hcast, Int.cast_natCast]
  refine ⟨IsLocalization.isDomain_localization hM,
    charZero_of_injective_algebraMap (IsLocalization.injective _ hM), ?_⟩
  obtain ⟨π, hπ⟩ := IsLocalization.map_units (Localization.Away (p : ℤ))
    (⟨(p : ℤ), Submonoid.mem_powers _⟩ : Submonoid.powers (p : ℤ))
  refine ⟨π, hπ.trans hpp, fun r => ?_⟩
  obtain ⟨⟨z, ⟨y, i, hy⟩⟩, h1⟩ := IsLocalization.surj (Submonoid.powers (p : ℤ)) r
  replace h1 : r * algebraMap ℤ (Localization.Away (p : ℤ)) y =
    algebraMap ℤ (Localization.Away (p : ℤ)) z := h1
  replace hy : (p : ℤ) ^ i = y := hy
  refine ⟨i, z, ?_⟩
  rw [← hcast z, ← h1, ← hy, map_pow, hpp, mul_comm]

variable {R : Type} [CommRing R] [CharZero R]

lemma pow_unit_inj (hp : p.Prime) {π : Rˣ} (hπ : (π : R) = p) (m : ℤ) (h : π ^ m = 1) :
    m = 0 := by
  have key : ∀ k : ℕ, π ^ k = 1 → k = 0 := by
    intro k hk
    have h1 : ((p ^ k : ℕ) : R) = ((1 : ℕ) : R) := by
      rw [Nat.cast_pow, ← hπ, ← Units.val_pow_eq_pow_val, hk, Units.val_one, Nat.cast_one]
    have h2 : p ^ k = 1 := Nat.cast_injective h1
    by_contra h3
    exact absurd h2 (ne_of_gt (Nat.one_lt_pow h3 hp.one_lt))
  obtain ⟨k, rfl | rfl⟩ := m.eq_nat_or_neg
  · rw [zpow_natCast] at h
    rw [key k h]
    rfl
  · rw [zpow_neg, zpow_natCast, inv_eq_one] at h
    rw [key k h]
    rfl

/-- The additive group of `ℤ[1/p]` is not finitely generated. -/
lemma not_fg (hp : p.Prime) {π : Rˣ} (hπ : (π : R) = p)
    (hR : ∀ r : R, ∃ (i : ℕ) (z : ℤ), (p : R) ^ i * r = z) :
    ¬ Group.FG (Multiplicative R) := by
  classical
  intro h
  obtain ⟨S, hS, hfin⟩ := Group.fg_iff.1 h
  -- one power of `p` turns all generators into integers
  have h1 : ∃ i : ℕ, ∀ x ∈ hfin.toFinset, ∃ z : ℤ, (p : R) ^ i * Multiplicative.toAdd x = z := by
    induction hfin.toFinset using Finset.induction_on with
    | empty => exact ⟨0, fun x hx => absurd hx (Finset.notMem_empty x)⟩
    | insert a E _ ih =>
      obtain ⟨i, hi⟩ := ih
      obtain ⟨j, z, hz⟩ := hR (Multiplicative.toAdd a)
      refine ⟨i + j, fun x hx => ?_⟩
      rcases Finset.mem_insert.1 hx with rfl | hx
      · refine ⟨(p : ℤ) ^ i * z, ?_⟩
        rw [pow_add, mul_assoc, hz]
        push_cast
        ring
      · obtain ⟨z', hz'⟩ := hi x hx
        refine ⟨(p : ℤ) ^ j * z', ?_⟩
        rw [pow_add, mul_comm ((p : R) ^ i), mul_assoc, hz']
        push_cast
        ring
  obtain ⟨i, hi⟩ := h1
  let B : Subgroup (Multiplicative R) :=
    { carrier := {x | ∃ z : ℤ, (p : R) ^ i * Multiplicative.toAdd x = z}
      one_mem' := ⟨0, by rw [toAdd_one, mul_zero, Int.cast_zero]⟩
      mul_mem' := by
        rintro x y ⟨z, hz⟩ ⟨z', hz'⟩
        exact ⟨z + z', by rw [toAdd_mul, mul_add, hz, hz', Int.cast_add]⟩
      inv_mem' := by
        rintro x ⟨z, hz⟩
        exact ⟨-z, by rw [toAdd_inv, mul_neg, hz, Int.cast_neg]⟩ }
  have hB : Subgroup.closure S ≤ B :=
    (Subgroup.closure_le B).2 fun x hx => hi x (hfin.mem_toFinset.2 hx)
  rw [hS] at hB
  obtain ⟨z, hz⟩ := hB (Subgroup.mem_top (Multiplicative.ofAdd (((π⁻¹ ^ (i + 1) : Rˣ)) : R)))
  replace hz : (p : R) ^ i * ((π⁻¹ ^ (i + 1) : Rˣ) : R) = z := hz
  have h2 : ((1 : ℤ) : R) = ((p * z : ℤ) : R) := by
    have h3 : (p : R) * ((p : R) ^ i * ((π⁻¹ ^ (i + 1) : Rˣ) : R)) = 1 := by
      rw [← mul_assoc, ← pow_succ', ← hπ, ← Units.val_pow_eq_pow_val, ← Units.val_mul, inv_pow,
        mul_inv_cancel, Units.val_one]
    rw [hz] at h3
    push_cast
    exact h3.symm
  have h3 : (1 : ℤ) = p * z := Int.cast_injective h2
  have h4 : (p : ℤ) ∣ 1 := ⟨z, h3⟩
  have h5 : p ∣ 1 := by exact_mod_cast h4
  exact hp.one_lt.ne' (Nat.dvd_one.1 h5)

end Ring

end BieriCentre.Fallback
