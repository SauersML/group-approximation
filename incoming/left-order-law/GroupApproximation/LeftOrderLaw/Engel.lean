import GroupApproximation.LeftOrderLaw.Main
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.GroupWithZero.Units.Equiv
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The n-Engel condition is a law

Fix a number `n`.  The word `[x, y, ..., y]` with `n` letters `y` is not trivial in the free group:
for the translation `x` by one and the multiplication `y` by two on the rational numbers it is the
translation by `(-1/2) ^ n`.  So `n`-Engel groups satisfy a law (`IsEngel.satisfiesLaw`).

A right order becomes a left order by inversion (`RightOrderable.leftOrderable`).

So every right-orderable `n`-Engel group is locally indicable (`exists_surjective_int_of_engel`).
M. Herzog, P. Longobardi and M. Maj, *Engel conditions on orderable groups and in combinatorial
problems*, slides, Bath, 13 August 2009, page 70 of the file (RO means right-orderable): "Is every
RO k-Engel group locally indicable?" For `k ≤ 4` this was known (Longobardi and Maj, 1997).

Problem 2.8 of V. V. Bludov, A. M. W. Glass, V. M. Kopytov and N. Ya. Medvedev, *Unsolved problems
in ordered and orderable groups*, arXiv:0906.2621 (2009), page 10, due to A. H. Rhemtulla, is close
to the question that `exists_surjective_int_of_engel` answers: "Does every right-orderable n-Engel
group have a Conrad right order?"  By P. Conrad and S. Brodskii a group has such an order exactly if
it is locally indicable.  That equivalence is not formalized here.
-/

namespace GroupApproximation
namespace LeftOrderLaw

open TwoTapes.Orders

/-- A group is right-orderable if it admits a total order that is invariant under multiplication on
the right. -/
def RightOrderable (G : Type*) [Group G] : Prop :=
  ∃ _ : LinearOrder G, ∀ a b c : G, b ≤ c → b * a ≤ c * a

/-- A group is `n`-Engel if `[x, y, ..., y] = 1` for all `x` and `y`, with `n` letters `y`.  Here
`[z, y] = z⁻¹ y⁻¹ z y`, and this operation is applied `n` times, beginning with `z = x`. -/
def IsEngel (n : ℕ) (G : Type*) [Group G] : Prop :=
  ∀ x y : G, (fun z ↦ z⁻¹ * y⁻¹ * z * y)^[n] x = 1

/-- Right-orderable groups are left-orderable. -/
theorem RightOrderable.leftOrderable {G : Type*} [Group G] (h : RightOrderable G) :
    LeftOrderable G := by
  obtain ⟨o, h⟩ := h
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
theorem IsEngel.satisfiesLaw {G : Type*} [Group G] {n : ℕ} (h : IsEngel n G) :
    SatisfiesLaw G := by
  refine ⟨2, (fun z : FreeGroup (Fin 2) ↦
    z⁻¹ * (FreeGroup.of 1)⁻¹ * z * FreeGroup.of 1)^[n] (FreeGroup.of 0), fun h1 ↦ ?_,
    fun f ↦ (lift_iterate f n).trans (h _ _)⟩
  have h2 := lift_iterate ![Equiv.addRight (1 : ℚ), Equiv.mulRight₀ 2 two_ne_zero] n
  rw [h1, map_one] at h2
  have h3 : (0 : ℚ) = 0 + (-1 / 2) ^ n := DFunLike.congr_fun (h2.trans (iterate_addRight n)) 0
  rw [zero_add] at h3
  exact pow_ne_zero n (by norm_num) h3.symm

/-- **Every right-orderable `n`-Engel group is locally indicable:** every finitely generated
subgroup other than the trivial one maps onto the integers. -/
theorem exists_surjective_int_of_engel {G : Type*} [Group G] (hG : RightOrderable G) (n : ℕ)
    (h : IsEngel n G) (H : Subgroup G) (hH : H.FG) (hne : H ≠ ⊥) :
    ∃ φ : H →* Multiplicative ℤ, Function.Surjective φ :=
  exists_surjective_int_of_law hG.leftOrderable h.satisfiesLaw H hH hne

end LeftOrderLaw
end GroupApproximation
