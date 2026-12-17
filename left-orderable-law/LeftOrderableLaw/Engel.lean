/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeftOrderableLaw.Solution
public import Mathlib.Algebra.Field.Rat
public import Mathlib.Algebra.GroupWithZero.Units.Equiv
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
# Right-orderable n-Engel groups are locally indicable

Fix a number `n`.  A group is `n`-Engel if `[x, y, ..., y] = 1` for all `x` and `y`, with `n`
letters `y`.  Here `[x, y] = x⁻¹ y⁻¹ x y`, and `[x, y, y] = [[x, y], y]` and so on.  This is a law:
the word is not trivial in the free group, since for the translation `x` by one and the
multiplication `y` by two on the rational numbers `[x, y, ..., y]` is the translation by
`(-1/2) ^ n`.  So the main theorem applies to such groups.  A right order becomes a left order by
inversion.

M. Herzog, P. Longobardi and M. Maj, *Engel conditions on orderable groups and in combinatorial
problems*, slides of a talk in Bath, 13 August 2009, page 70 of the file, verbatim: "Is every RO
k-Engel group locally indicable?"  Here RO means right-orderable.  For `k ≤ 4` the answer
was known: P. Longobardi and M. Maj proved in 1997 that right-orderable 4-Engel groups are
nilpotent.

V. V. Bludov, A. M. W. Glass, V. M. Kopytov and N. Ya. Medvedev, *Unsolved problems in ordered and
orderable groups*, arXiv:0906.2621 (2009), Problem 2.8 on page 10, due to A. H. Rhemtulla, verbatim:
"Does every right-orderable n-Engel group have a Conrad right order?"  By P. Conrad and S. Brodskii
a group has such an order exactly if it is locally indicable.  That equivalence is not formalized
here.
-/

@[expose] public section

set_option autoImplicit false

namespace LeftOrderableLaw

/-- A group with a total order that is invariant under multiplication on the right is
left-orderable. -/ theorem leftOrderable_of_rightOrder {G : Type*} [Group G] [LinearOrder G]
    (h : ∀ a b c : G, b ≤ c → b * a ≤ c * a) : LeftOrderable G := by
  refine ⟨LinearOrder.lift' (fun x : G ↦ x⁻¹) inv_injective, fun a b c hbc ↦ ?_⟩
  change (a * b)⁻¹ ≤ (a * c)⁻¹
  rw [mul_inv_rev, mul_inv_rev]
  exact h a⁻¹ b⁻¹ c⁻¹ hbc

/-- The value of the word `[x, y, ..., y]` when `x` and `y` are replaced by elements of a group. -/
theorem lift_iterate {K : Type*} [Group K] (f : Fin 2 → K) (n : ℕ) :
    FreeGroup.lift f ((fun z : FreeGroup (Fin 2) ↦
      z⁻¹ * (FreeGroup.of 1)⁻¹ * z * FreeGroup.of 1)^[n] (FreeGroup.of 0)) =
      (fun z : K ↦ z⁻¹ * (f 1)⁻¹ * z * f 1)^[n] (f 0) := by
  induction n with
  | zero => exact FreeGroup.lift_apply_of
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
    simp only [map_mul, map_inv, FreeGroup.lift_apply_of]

/-- Commutators of a translation of the rational numbers with the multiplication by two. -/
theorem iterate_addRight (n : ℕ) :
    (fun z : Equiv.Perm ℚ ↦ z⁻¹ * (Equiv.mulRight₀ 2 two_ne_zero)⁻¹ * z *
      Equiv.mulRight₀ 2 two_ne_zero)^[n] (Equiv.addRight 1) = Equiv.addRight ((-1 / 2) ^ n) := by
  induction n with
  | zero => rw [Function.iterate_zero_apply, pow_zero]
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    refine Equiv.ext fun q ↦ ?_
    change (q * 2 + (-1 / 2) ^ n) * 2⁻¹ + -(-1 / 2) ^ n = q + (-1 / 2) ^ (n + 1)
    ring

/-- **The `n`-Engel condition is a law**, for each fixed `n`. -/
theorem satisfiesLaw_of_engel {G : Type*} [Group G] (n : ℕ)
    (h : ∀ x y : G, (fun z ↦ z⁻¹ * y⁻¹ * z * y)^[n] x = 1) : SatisfiesLaw G := by
  refine ⟨2, (fun z : FreeGroup (Fin 2) ↦
    z⁻¹ * (FreeGroup.of 1)⁻¹ * z * FreeGroup.of 1)^[n] (FreeGroup.of 0), fun h1 ↦ ?_,
    fun f ↦ (lift_iterate f n).trans (h _ _)⟩
  have h2 := lift_iterate ![Equiv.addRight (1 : ℚ), Equiv.mulRight₀ 2 two_ne_zero] n
  rw [h1, map_one] at h2
  have h3 : (0 : ℚ) = 0 + (-1 / 2) ^ n := DFunLike.congr_fun (h2.trans (iterate_addRight n)) 0
  rw [zero_add] at h3
  exact pow_ne_zero n (by norm_num) h3.symm

/-- **Every right-orderable `n`-Engel group is locally indicable.** -/
theorem locallyIndicable_of_engel {G : Type*} [Group G] [LinearOrder G]
    (hG : ∀ a b c : G, b ≤ c → b * a ≤ c * a) (n : ℕ)
    (h : ∀ x y : G, (fun z ↦ z⁻¹ * y⁻¹ * z * y)^[n] x = 1) : LocallyIndicable G :=
  main_result (leftOrderable_of_rightOrder hG) (satisfiesLaw_of_engel n h)

end LeftOrderableLaw
