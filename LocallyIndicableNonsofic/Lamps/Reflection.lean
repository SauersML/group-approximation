/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LocallyIndicableNonsofic.Lamps.Round
public import LocallyIndicableNonsofic.Lists
public import LocallyIndicableNonsofic.Maps
public import Mathlib

/-!
# The Frobenius norm and unitary matrices

* `fsq_unit_mul`, `fsq_star_mul`: multiplying by a unitary matrix does not change the Frobenius norm;
* `fsq_mul_iso_le`: multiplying on the right by an isometry does not increase it;
* `mnorm_le_of_fsq`: from the plain norm to the normalised one;
* `err`: the error of an approximate representation at a product.
-/

@[expose] public section

namespace LocallyIndicableNonsofic.Lamps

open Matrix
open scoped ComplexOrder

set_option linter.unusedSectionVars false

noncomputable section

variable {n : Type} [Fintype n] [DecidableEq n]

theorem fsq_unit_mul {h : Type*} [Fintype h] (U : unitaryGroup n ℂ) (M : Matrix n h ℂ) :
    fsq ((U : Matrix n n ℂ) * M) = fsq M := fsq_iso_mul (unit_left U) M

theorem fsq_star_mul {h : Type*} [Fintype h] (U : unitaryGroup n ℂ) (M : Matrix n h ℂ) :
    fsq ((U : Matrix n n ℂ)ᴴ * M) = fsq M :=
  fsq_iso_mul (by rw [conjTranspose_conjTranspose]; exact unit_right U) M

/-- Multiplying on the right by an isometry does not increase the Frobenius norm. -/
theorem fsq_mul_iso_le {k m : Type*} [Fintype k] [Fintype m] [DecidableEq m] {Y : Matrix n m ℂ} (hY : Yᴴ * Y = 1)
    (E : Matrix k n ℂ) : fsq (E * Y) ≤ fsq E := by
  have h1 : ip E (E * Y * Yᴴ) = fsq (E * Y) := by
    have h2 : (Eᴴ * (E * Y * Yᴴ)).trace = ((E * Y)ᴴ * (E * Y)).trace := by
      rw [conjTranspose_mul, ← Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc]
    rw [fsq_eq_ip, ip, ip, h2]
  have h2 : fsq (E * Y * Yᴴ) = fsq (E * Y) := fsq_mul_coiso (by rw [conjTranspose_conjTranspose]; exact hY) _
  have h3 := fsq_nonneg (E - E * Y * Yᴴ)
  rw [fsq_sub, h1, h2] at h3
  linarith

theorem fsq_iso_star_mul_le {k m : Type*} [Fintype k] [Fintype m] [DecidableEq m] {Y : Matrix n m ℂ}
    (hY : Yᴴ * Y = 1) (E : Matrix n k ℂ) : fsq (Yᴴ * E) ≤ fsq E := by
  rw [← fsq_conjTranspose, conjTranspose_mul, conjTranspose_conjTranspose, ← fsq_conjTranspose E]
  exact fsq_mul_iso_le hY Eᴴ

theorem mnorm_le_of_fsq {k : ℕ} (hk : 0 < k) {x : Mat k} {t : ℝ} (ht : 0 ≤ t) (h : fsq x ≤ t ^ 2 * k) :
    mnorm x ≤ t := by
  have hk' : (0 : ℝ) < k := Nat.cast_pos.2 hk
  refine Real.sqrt_le_iff.2 ⟨ht, ?_⟩
  rw [msq_eq_fsq, div_le_iff₀ hk']
  exact h

/-- The error of `φ` at the product of `a` and `b`. -/
def err {G : Type} [Group G] (φ : G → unitaryGroup n ℂ) (a b : G) : Matrix n n ℂ :=
  (φ (a * b) : Matrix n n ℂ) - (φ a : Matrix n n ℂ) * (φ b : Matrix n n ℂ)

end

end LocallyIndicableNonsofic.Lamps
