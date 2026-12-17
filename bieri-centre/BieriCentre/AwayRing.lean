/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.CharP.Algebra
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.GroupTheory.Finiteness
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.Finiteness.Nakayama
public import Mathlib.RingTheory.Nakayama
public import Mathlib.Tactic.NormNum.Basic

/-!
# The ring `ℤ[1/p]`

* `away_props`: it is a domain of characteristic zero in which `p` is a unit, and every element
  becomes an integer after multiplication with a power of `p`;
* `pow_unit_inj`: the unit `p` has infinite order;
* `not_fg`, `not_fg_of_mulEquiv`: the additive group is not finitely generated (Nakayama's lemma).
-/

@[expose] public section

set_option autoImplicit false

namespace BieriCentre

variable {p : ℕ}

/-- What is used of the ring `ℤ[1/p]`. -/
lemma away_props (hp : p.Prime) :
    IsDomain (Localization.Away (p : ℤ)) ∧ CharZero (Localization.Away (p : ℤ)) ∧
      ∃ π : (Localization.Away (p : ℤ))ˣ, (π : Localization.Away (p : ℤ)) = p ∧
        ∀ r : Localization.Away (p : ℤ), ∃ (i : ℕ) (z : ℤ),
          (p : Localization.Away (p : ℤ)) ^ i * r = z := by
  have h0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hM : Submonoid.powers (p : ℤ) ≤ nonZeroDivisors ℤ :=
    powers_le_nonZeroDivisors_of_noZeroDivisors h0
  have hcast : ∀ z : ℤ, algebraMap ℤ (Localization.Away (p : ℤ)) z = z := fun z =>
    eq_intCast _ z
  have hpp : algebraMap ℤ (Localization.Away (p : ℤ)) (p : ℤ) = p := by
    rw [hcast, Int.cast_natCast]
  refine ⟨IsLocalization.isDomain_localization hM,
    charZero_of_injective_algebraMap
      (IsLocalization.injective (Localization.Away (p : ℤ)) hM), ?_⟩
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

/-- A unit that is equal to a prime number has infinite order. -/
lemma pow_unit_inj (hp : p.Prime) {π : Rˣ} (hπ : (π : R) = p) (m : ℤ) (h : π ^ m = 1) :
    m = 0 := by
  have key : ∀ k : ℕ, π ^ k = 1 → k = 0 := by
    intro k hk
    have h1 : ((p ^ k : ℕ) : R) = ((1 : ℕ) : R) := by
      rw [Nat.cast_pow, ← hπ, ← Units.val_pow_eq_pow_val, hk, Units.val_one, Nat.cast_one]
    have h2 : p ^ k = 1 := Nat.cast_injective h1
    by_contra h3
    exact (one_lt_pow₀ hp.one_lt h3).ne' h2
  obtain ⟨k, rfl | rfl⟩ := m.eq_nat_or_neg
  · rw [zpow_natCast] at h
    exact_mod_cast key k h
  · rw [zpow_neg, zpow_natCast, inv_eq_one] at h
    rw [neg_eq_zero]
    exact_mod_cast key k h

/-- A commutative ring of characteristic zero in which a prime number is a unit is not finitely
generated as an additive group. -/
lemma not_fg (hp : p.Prime) {π : Rˣ} (hπ : (π : R) = p) : ¬ Group.FG (Multiplicative R) := by
  intro h
  have hfin : Module.Finite ℤ R :=
    Module.Finite.iff_addGroup_fg.2 (AddGroup.fg_iff_mul_fg.2 h)
  have hle : (⊤ : Submodule ℤ R) ≤ Ideal.span {(p : ℤ)} • (⊤ : Submodule ℤ R) := by
    intro x _
    have hx : (p : ℤ) • (((π⁻¹ : Rˣ) : R) * x) = x := by
      rw [zsmul_eq_mul, Int.cast_natCast, ← hπ, ← mul_assoc, Units.mul_inv, one_mul]
    rw [← hx]
    exact Submodule.smul_mem_smul (Ideal.mem_span_singleton_self _) Submodule.mem_top
  obtain ⟨r, hr, h0⟩ := Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul
    (Ideal.span {(p : ℤ)}) (⊤ : Submodule ℤ R) hfin.fg_top hle
  have h1 : r • (1 : R) = 0 := h0 1 Submodule.mem_top
  rw [zsmul_eq_mul, mul_one, Int.cast_eq_zero] at h1
  rw [h1, zero_sub, Ideal.mem_span_singleton, dvd_neg] at hr
  have h2 : p ∣ 1 := by exact_mod_cast hr
  exact hp.one_lt.ne' (Nat.dvd_one.1 h2)

/-- A group that is isomorphic to the additive group of such a ring is not finitely generated. -/
lemma not_fg_of_mulEquiv (hp : p.Prime) {π : Rˣ} (hπ : (π : R) = p) {H : Type} [Group H]
    (φ : H ≃* Multiplicative R) : ¬ Group.FG H := by
  intro h
  exact not_fg hp hπ (Group.fg_of_surjective (f := φ.toMonoidHom) φ.surjective)

end BieriCentre
