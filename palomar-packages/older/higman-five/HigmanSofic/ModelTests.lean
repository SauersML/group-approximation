/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import HigmanSofic.Solution

/-!
# Tests of the definitions

The definitions of the shared block are tried on objects where the answer is
known. Nothing here is part of the compared statement.
-/

set_option autoImplicit false

open FreeGroup (of)

namespace HigmanSofic

/-- A permutation has distance zero from itself. -/
example {n : ℕ} (σ : Equiv.Perm (Fin n)) : hammingDistance σ σ = 0 := by
  simp [hammingDistance]

/-- A transposition of two of four points moves half of the points. -/
example : hammingDistance (Equiv.swap (0 : Fin 4) 1) 1 = 1 / 2 := by
  have h : (Finset.univ.filter fun x : Fin 4 =>
      Equiv.swap (0 : Fin 4) 1 x ≠ (1 : Equiv.Perm (Fin 4)) x).card = 2 := by decide
  rw [hammingDistance, h]
  norm_num

/-- The trivial group is sofic. -/
example : IsSofic Unit := by
  intro S δ hδ
  refine ⟨1, fun _ => 1, Nat.one_pos, fun g _ h _ => ?_, fun g _ hg => absurd rfl hg⟩
  simpa [hammingDistance] using hδ

/-- The defining relation of the cyclic amalgam. -/
example (k m : ℕ) (i : ZMod k) :
    (PresentedGroup.of i : CyclicGroup k m)⁻¹ * PresentedGroup.of (i + 1) * PresentedGroup.of i =
      PresentedGroup.of (i + 1) ^ m := by
  have h : PresentedGroup.mk (cyclicRelators k m)
      ((of i)⁻¹ * of (i + 1) * of i * (of (i + 1) ^ m)⁻¹) = 1 :=
    PresentedGroup.one_of_mem ⟨i, rfl⟩
  rw [map_mul, map_mul, map_mul, map_inv, map_inv, map_pow] at h
  exact mul_inv_eq_one.1 h

/-- For `k = 1` the relation says that `a ^ (m - 1) = 1`: here `a⁻¹ a a = a ^ m`. -/
example (m : ℕ) : (PresentedGroup.of (0 : ZMod 1) : CyclicGroup 1 m) =
    PresentedGroup.of (0 : ZMod 1) ^ m := by
  have h : PresentedGroup.mk (cyclicRelators 1 m)
      ((of (0 : ZMod 1))⁻¹ * of ((0 : ZMod 1) + 1) * of 0 * (of ((0 : ZMod 1) + 1) ^ m)⁻¹) = 1 :=
    PresentedGroup.one_of_mem ⟨0, rfl⟩
  have h0 : ((0 : ZMod 1) + 1) = 0 := Subsingleton.elim _ _
  rw [h0, inv_mul_cancel, one_mul, map_mul, map_inv, map_pow] at h
  exact mul_inv_eq_one.1 h

/-- The rotation has order dividing `k`. -/
example (k m : ℕ) : (PresentedGroup.of Gen.t : RotationGroup k m) ^ k = 1 := by
  have h : PresentedGroup.mk (rotationRelators k m) (of Gen.t ^ k) = 1 :=
    PresentedGroup.one_of_mem (Or.inr (Or.inl rfl))
  rwa [map_pow] at h

end HigmanSofic
