import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum
import GroupApproximation.Taut.Cayley.Statement

set_option autoImplicit false

/-!
# Nine symmetric anticommuting involutions of `ℝ^16`

They are written as signed permutations: `S i` sends the basis vector with number `a` to the one
with number `a xor t i`, with the sign `σ i a`. In blocks of size 8 the first eight are the
multiplication of octonions, with the signs of Degen's identity for sums of eight squares, and the
last one is `diag (1, -1)`. All relations are relations of the table of signs.
-/

namespace GroupApproximation.Taut.Cayley

open Matrix

/-- The permutations: `a ↦ a xor t i`. -/
def shift : Fin 9 → Fin 16 := ![8, 9, 10, 11, 12, 13, 14, 15, 0]

/-- The signs. -/
def sgn : Fin 9 → Fin 16 → ℤ :=
  ![![1, -1, -1, -1, -1, -1, -1, -1, 1, -1, -1, -1, -1, -1, -1, -1],
    ![1, 1, 1, -1, 1, -1, -1, 1, 1, 1, -1, 1, -1, 1, 1, -1],
    ![1, -1, 1, 1, 1, 1, -1, -1, 1, 1, 1, -1, -1, -1, 1, 1],
    ![1, 1, -1, 1, 1, -1, 1, -1, 1, -1, 1, 1, -1, 1, -1, 1],
    ![1, -1, -1, -1, 1, 1, 1, 1, 1, 1, 1, 1, 1, -1, -1, -1],
    ![1, 1, -1, 1, -1, 1, -1, 1, 1, -1, 1, -1, 1, 1, 1, -1],
    ![1, 1, 1, -1, -1, 1, 1, -1, 1, -1, -1, 1, 1, -1, 1, 1],
    ![1, -1, 1, 1, -1, -1, 1, 1, 1, 1, -1, -1, 1, 1, -1, 1],
    ![1, 1, 1, 1, 1, 1, 1, 1, -1, -1, -1, -1, -1, -1, -1, -1]]

/-- The nine involutions. -/
def nine (i : Fin 9) : Matrix (Fin 16) (Fin 16) ℝ :=
  .of fun a b => if b = a ^^^ shift i then (sgn i a : ℝ) else 0

theorem shift_shift : ∀ i a, (a ^^^ shift i) ^^^ shift i = a := by decide +kernel

theorem shift_comm : ∀ i j a, (a ^^^ shift i) ^^^ shift j = (a ^^^ shift j) ^^^ shift i := by
  decide +kernel

theorem sgn_shift : ∀ i a, sgn i (a ^^^ shift i) = sgn i a := by decide +kernel

theorem sgn_sq : ∀ i a, sgn i a * sgn i (a ^^^ shift i) = 1 := by decide +kernel

theorem sgn_anti : ∀ i j, i ≠ j → ∀ a,
    sgn i a * sgn j (a ^^^ shift i) + sgn j a * sgn i (a ^^^ shift j) = 0 := by decide +kernel

theorem nine_mul (i j : Fin 9) (a b : Fin 16) :
    (nine i * nine j) a b =
      if b = (a ^^^ shift i) ^^^ shift j then ((sgn i a * sgn j (a ^^^ shift i) : ℤ) : ℝ)
        else 0 := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (a ^^^ shift i)]
  · simp only [nine, of_apply, if_true, mul_ite, mul_zero, Int.cast_mul]
  · intro c _ hc
    simp only [nine, of_apply, if_neg hc, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem isSymmSystem_nine : IsSymmSystem nine where
  symm i := by
    ext a b
    simp only [transpose_apply, nine, of_apply]
    by_cases h : b = a ^^^ shift i
    · subst h
      rw [if_pos (shift_shift i a).symm, if_pos rfl, sgn_shift]
    · rw [if_neg h, if_neg]
      intro h'
      exact h (by rw [h', shift_shift])
  sq i := by
    ext a b
    rw [nine_mul, shift_shift, sgn_sq, Matrix.one_apply]
    by_cases h : b = a
    · rw [if_pos h, if_pos h.symm, Int.cast_one]
    · rw [if_neg h, if_neg (Ne.symm h)]
  anti i j hij := by
    ext a b
    rw [Matrix.add_apply, nine_mul, nine_mul, shift_comm j i, Matrix.zero_apply]
    split_ifs
    · exact_mod_cast sgn_anti i j hij a
    · exact add_zero 0

theorem nineExist : NineExist := ⟨nine, isSymmSystem_nine⟩

end GroupApproximation.Taut.Cayley
