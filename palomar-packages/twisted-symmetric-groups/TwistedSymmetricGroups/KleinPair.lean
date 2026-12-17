/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

/-!
# A four-group in a group and the element that twists the coproduct

Let `x` and `y` be commuting elements of a group `G` with `x² = y² = 1`. In the group algebra of
`G × G` put

`F = (1 ⊗ 1 + x ⊗ 1 + 1 ⊗ y - x ⊗ y) / 2 = ∑ p, c p • (a p ⊗ b p)`,

where `p` runs over four values. On characters `χ, ψ` of the four-group `F` has the value `-1` if
`χ(x) = ψ(y) = -1`, and `1` otherwise. This is a bicharacter whose twisted group algebra is the
algebra of 2 × 2 matrices. We have `F² = 1`. The element `U = (1 + x + y - x y) / 2`, written as
`∑ p, c p • w p`, has `U² = 1` and enters in the twisted antipode and star.

All identities are stated for sums of values of an arbitrary function on `G` or `G × G`.
-/

@[expose] public section

set_option autoImplicit false

namespace TwistedSymmetricGroups

/-- Two commuting elements of order at most two. -/
structure KleinPair (G : Type) [Group G] where
  /-- the first element -/
  x : G
  /-- the second element -/
  y : G
  /-- `x² = 1` -/
  hx : x * x = 1
  /-- `y² = 1` -/
  hy : y * y = 1
  /-- they commute -/
  hxy : x * y = y * x

namespace KleinPair

variable {G : Type} [Group G] (K : KleinPair G)

/-- The first legs of `F`. -/
def a : Fin 4 → G := ![1, K.x, 1, K.x]

/-- The second legs of `F`. -/
def b : Fin 4 → G := ![1, 1, K.y, K.y]

/-- The group elements in `U`. -/
def w : Fin 4 → G := ![1, K.x, K.y, K.x * K.y]

/-- The coefficients of `F` and of `U`. -/
noncomputable def c : Fin 4 → ℂ := ![1 / 2, 1 / 2, 1 / 2, -1 / 2]

lemma a_zero : K.a 0 = 1 := rfl
lemma a_one : K.a 1 = K.x := rfl
lemma a_two : K.a 2 = 1 := rfl
lemma a_three : K.a 3 = K.x := rfl
lemma b_zero : K.b 0 = 1 := rfl
lemma b_one : K.b 1 = 1 := rfl
lemma b_two : K.b 2 = K.y := rfl
lemma b_three : K.b 3 = K.y := rfl
lemma w_zero : K.w 0 = 1 := rfl
lemma w_one : K.w 1 = K.x := rfl
lemma w_two : K.w 2 = K.y := rfl
lemma w_three : K.w 3 = K.x * K.y := rfl
lemma c_zero : c 0 = 1 / 2 := rfl
lemma c_one : c 1 = 1 / 2 := rfl
lemma c_two : c 2 = 1 / 2 := rfl
lemma c_three : c 3 = -1 / 2 := rfl

lemma yx : K.y * K.x = K.x * K.y := K.hxy.symm

lemma yx_assoc (z : G) : K.y * (K.x * z) = K.x * (K.y * z) := by
  rw [← mul_assoc, K.yx, mul_assoc]

lemma xx_assoc (z : G) : K.x * (K.x * z) = z := by rw [← mul_assoc, K.hx, one_mul]

lemma yy_assoc (z : G) : K.y * (K.y * z) = z := by rw [← mul_assoc, K.hy, one_mul]

lemma inv_x : K.x⁻¹ = K.x := inv_eq_of_mul_eq_one_right K.hx

lemma inv_y : K.y⁻¹ = K.y := inv_eq_of_mul_eq_one_right K.hy

/-- Writes a sum over the four values out and brings all words in `x` and `y` to the normal form
"first `x`, then `y`". -/
macro "klein_expand" : tactic =>
  `(tactic| simp only [Fin.sum_univ_four, KleinPair.a_zero, KleinPair.a_one, KleinPair.a_two,
    KleinPair.a_three, KleinPair.b_zero, KleinPair.b_one, KleinPair.b_two, KleinPair.b_three,
    KleinPair.w_zero, KleinPair.w_one, KleinPair.w_two, KleinPair.w_three, KleinPair.c_zero,
    KleinPair.c_one, KleinPair.c_two, KleinPair.c_three, KleinPair.inv_x, KleinPair.inv_y,
    mul_inv_rev, inv_one, one_mul, mul_one, mul_assoc, KleinPair.yx, KleinPair.yx_assoc,
    KleinPair.hx, KleinPair.hy, KleinPair.xx_assoc, KleinPair.yy_assoc])

/-- `F² = 1`. -/
lemma sum_F (φ : G → G → ℂ) :
    ∑ p, ∑ q, c p * c q * φ (K.a p * K.a q) (K.b p * K.b q) = φ 1 1 := by
  klein_expand
  ring

/-- `U² = 1`. -/
lemma sum_U (ψ : G → ℂ) : ∑ p, ∑ q, c p * c q * ψ (K.w p * K.w q) = ψ 1 := by
  klein_expand
  ring

/-- `U² = 1`, with an inverse. -/
lemma sum_U_inv (ψ : G → ℂ) : ∑ p, ∑ q, c p * c q * ψ (K.w p * (K.w q)⁻¹) = ψ 1 := by
  klein_expand
  ring

/-- `∑ a⁻¹ U b = 1`. -/
lemma sum_S₁ (ψ : G → ℂ) : ∑ p, ∑ j, c p * c j * ψ ((K.a p)⁻¹ * (K.w j * K.b p)) = ψ 1 := by
  klein_expand
  ring

/-- `∑ U a⁻¹ b = 1`. -/
lemma sum_S₂ (ψ : G → ℂ) : ∑ p, ∑ j, c p * c j * ψ (K.w j * ((K.a p)⁻¹ * K.b p)) = ψ 1 := by
  klein_expand
  ring

/-- `∑ a U b⁻¹ = 1`. -/
lemma sum_S₃ (ψ : G → ℂ) : ∑ p, ∑ j, c p * c j * ψ (K.a p * (K.w j * (K.b p)⁻¹)) = ψ 1 := by
  klein_expand
  ring

/-- `∑ a b⁻¹ U = 1`. -/
lemma sum_S₄ (ψ : G → ℂ) : ∑ p, ∑ j, c p * c j * ψ (K.a p * ((K.b p)⁻¹ * K.w j)) = ψ 1 := by
  klein_expand
  ring

/-- The cocycle identity `(F ⊗ 1)(Δ ⊗ id)(F) = (1 ⊗ F)(id ⊗ Δ)(F)`. -/
lemma sum_cocycle (f k l : G → ℂ) :
    ∑ p, ∑ q, c p * (c q * l (K.b q)) * f (K.a p * K.a q) * k (K.b p * K.a q) =
      ∑ p, ∑ q, c p * (c q * f (K.a q)) * k (K.a p * K.b q) * l (K.b p * K.b q) := by
  klein_expand
  ring

lemma a_comm {g : G} (h : g * K.x = K.x * g) (p : Fin 4) : K.a p * g = g * K.a p := by
  fin_cases p
  · exact (one_mul g).trans (mul_one g).symm
  · exact h.symm
  · exact (one_mul g).trans (mul_one g).symm
  · exact h.symm

lemma b_comm {g : G} (h : g * K.y = K.y * g) (p : Fin 4) : K.b p * g = g * K.b p := by
  fin_cases p
  · exact (one_mul g).trans (mul_one g).symm
  · exact (one_mul g).trans (mul_one g).symm
  · exact h.symm
  · exact h.symm

end KleinPair

end TwistedSymmetricGroups
