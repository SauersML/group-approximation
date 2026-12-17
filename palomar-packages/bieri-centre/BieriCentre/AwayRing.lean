/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.CharP.Algebra
public import Mathlib.GroupTheory.Finiteness
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.Finiteness.Nakayama
public import Mathlib.RingTheory.Nakayama
public import Mathlib.Tactic.NormNum.Basic

/-!
# The ring `ℤ[1/n]`

* `away_props`: for `n ≠ 0` it is a domain of characteristic zero in which `n` is a unit, and every
  element becomes an integer after multiplication with a power of `n`;
* `pow_unit_inj`: for `n ≥ 2` the unit `n` has infinite order;
* `not_fg`, `not_fg_of_mulEquiv`: for `n ≥ 2` the additive group is not finitely generated
  (Nakayama's lemma).
-/

@[expose] public section

set_option autoImplicit false

namespace BieriCentre

variable {n : ℕ}

/-- What is used of the ring `ℤ[1/n]`. -/
lemma away_props (hn : n ≠ 0) :
    IsDomain (Localization.Away (n : ℤ)) ∧ CharZero (Localization.Away (n : ℤ)) ∧
      ∃ π : (Localization.Away (n : ℤ))ˣ, (π : Localization.Away (n : ℤ)) = n ∧
        ∀ r : Localization.Away (n : ℤ), ∃ (i : ℕ) (z : ℤ),
          (n : Localization.Away (n : ℤ)) ^ i * r = z := by
  have h0 : (n : ℤ) ≠ 0 := by exact_mod_cast hn
  have hM : Submonoid.powers (n : ℤ) ≤ nonZeroDivisors ℤ :=
    powers_le_nonZeroDivisors_of_noZeroDivisors h0
  have hcast : ∀ z : ℤ, algebraMap ℤ (Localization.Away (n : ℤ)) z = z := fun z =>
    eq_intCast _ z
  have hnn : algebraMap ℤ (Localization.Away (n : ℤ)) (n : ℤ) = n := by
    rw [hcast, Int.cast_natCast]
  refine ⟨IsLocalization.isDomain_localization hM,
    charZero_of_injective_algebraMap
      (IsLocalization.injective (Localization.Away (n : ℤ)) hM), ?_⟩
  obtain ⟨π, hπ⟩ := IsLocalization.map_units (Localization.Away (n : ℤ))
    (⟨(n : ℤ), Submonoid.mem_powers _⟩ : Submonoid.powers (n : ℤ))
  refine ⟨π, hπ.trans hnn, fun r => ?_⟩
  obtain ⟨⟨z, ⟨y, i, hy⟩⟩, h1⟩ := IsLocalization.surj (Submonoid.powers (n : ℤ)) r
  replace h1 : r * algebraMap ℤ (Localization.Away (n : ℤ)) y =
    algebraMap ℤ (Localization.Away (n : ℤ)) z := h1
  replace hy : (n : ℤ) ^ i = y := hy
  refine ⟨i, z, ?_⟩
  rw [← hcast z, ← h1, ← hy, map_pow, hnn, mul_comm]

variable {R : Type} [CommRing R] [CharZero R]

/-- A unit that is equal to an integer `n ≥ 2` has infinite order. -/
lemma pow_unit_inj (hn : 1 < n) {π : Rˣ} (hπ : (π : R) = n) (m : ℤ) (h : π ^ m = 1) :
    m = 0 := by
  have key : ∀ k : ℕ, π ^ k = 1 → k = 0 := by
    intro k hk
    have h1 : ((n ^ k : ℕ) : R) = ((1 : ℕ) : R) := by
      rw [Nat.cast_pow, ← hπ, ← Units.val_pow_eq_pow_val, hk, Units.val_one, Nat.cast_one]
    have h2 : n ^ k = 1 := Nat.cast_injective h1
    by_contra h3
    exact (one_lt_pow₀ hn h3).ne' h2
  obtain ⟨k, rfl | rfl⟩ := m.eq_nat_or_neg
  · rw [zpow_natCast] at h
    exact_mod_cast key k h
  · rw [zpow_neg, zpow_natCast, inv_eq_one] at h
    rw [neg_eq_zero]
    exact_mod_cast key k h

/-- A commutative ring of characteristic zero in which an integer `n ≥ 2` is a unit is not
finitely generated as an additive group. -/
lemma not_fg (hn : 1 < n) {π : Rˣ} (hπ : (π : R) = n) : ¬ Group.FG (Multiplicative R) := by
  intro h
  have hfin : Module.Finite ℤ R :=
    Module.Finite.iff_addGroup_fg.2 (AddGroup.fg_iff_mul_fg.2 h)
  have hle : (⊤ : Submodule ℤ R) ≤ Ideal.span {(n : ℤ)} • (⊤ : Submodule ℤ R) := by
    intro x _
    have hx : (n : ℤ) • (((π⁻¹ : Rˣ) : R) * x) = x := by
      rw [zsmul_eq_mul, Int.cast_natCast, ← hπ, ← mul_assoc, Units.mul_inv, one_mul]
    rw [← hx]
    exact Submodule.smul_mem_smul (Ideal.mem_span_singleton_self _) Submodule.mem_top
  obtain ⟨r, hr, h0⟩ := Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul
    (Ideal.span {(n : ℤ)}) (⊤ : Submodule ℤ R) hfin.fg_top hle
  have h1 : r • (1 : R) = 0 := h0 1 Submodule.mem_top
  rw [zsmul_eq_mul, mul_one, Int.cast_eq_zero] at h1
  rw [h1, zero_sub, Ideal.mem_span_singleton, dvd_neg] at hr
  have h2 : n ∣ 1 := by exact_mod_cast hr
  exact hn.ne' (Nat.dvd_one.1 h2)

/-- A group that is isomorphic to the additive group of such a ring is not finitely generated. -/
lemma not_fg_of_mulEquiv (hn : 1 < n) {π : Rˣ} (hπ : (π : R) = n) {H : Type} [Group H]
    (φ : H ≃* Multiplicative R) : ¬ Group.FG H := by
  intro h
  exact not_fg hn hπ (Group.fg_of_surjective (f := φ.toMonoidHom) φ.surjective)

end BieriCentre
