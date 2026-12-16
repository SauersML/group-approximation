import GroupApproximation.Sofic.WreathHyperlinear.HilbertSchmidt
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter

/-!
# Flattening: a basis in which every matrix has constant diagonal

For a finite nonempty type `Y` there is a unitary `W` on `Y × Y` such that
every diagonal entry of `Wᴴ (m ⊗ 1) W` is the normalized trace of `m`, for
every matrix `m` over `Y` (`exists_flattening`).

Identify `Y` with `ℤ/n`.  The columns of `W` are the vectors
`n^{-1/2} ∑_y χ(b y) δ_y ⊗ δ_{y + a}`, for `a, b` in `ℤ/n`: the shift and clock
basis of the matrices over `Y`.
-/

namespace GroupApproximation.WreathHyp

open Matrix
open scoped Kronecker

section Character

variable {n : ℕ} [NeZero n]

theorem star_char_mul (a b : ZMod n) :
    star (ZMod.stdAddChar a : ℂ) * ZMod.stdAddChar b = ZMod.stdAddChar (b - a) := by
  have h1 : star (ZMod.stdAddChar a : ℂ) = ((ZMod.toCircle (-a) : Circle) : ℂ) := by
    rw [AddChar.map_neg_eq_inv, Circle.coe_inv_eq_conj]
    rfl
  rw [h1, ZMod.stdAddChar_apply, ZMod.stdAddChar_apply, ← Circle.coe_mul,
    ← AddChar.map_add_eq_mul, neg_add_eq_sub]

theorem sum_char_eq_zero {b : ZMod n} (hb : b ≠ 0) :
    ∑ x : ZMod n, (ZMod.stdAddChar (b * x) : ℂ) = 0 := by
  have h := AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar n hb)
  simpa only [AddChar.mulShift_apply] using h

/-- The normalizing constant `n^{-1/2}`. -/
noncomputable def normC (n : ℕ) : ℂ := (((Real.sqrt n)⁻¹ : ℝ) : ℂ)

theorem star_normC_mul (n : ℕ) : star (normC n) * normC n = ((n : ℕ) : ℂ)⁻¹ := by
  have h : star (normC n) = normC n := Complex.conj_ofReal _
  rw [h, normC, ← Complex.ofReal_mul, ← mul_inv,
    Real.mul_self_sqrt (Nat.cast_nonneg n), Complex.ofReal_inv,
    Complex.ofReal_natCast]

theorem star_phase_mul (a b : ZMod n) :
    star (normC n * ZMod.stdAddChar a) * (normC n * ZMod.stdAddChar b)
      = ((n : ℕ) : ℂ)⁻¹ * ZMod.stdAddChar (b - a) := by
  rw [star_mul', ← star_normC_mul n, ← star_char_mul a b]
  ring

end Character

section Shift

variable {Y : Type} {n : ℕ} (e : Y ≃ ZMod n)

/-- Addition of `ℤ/n` carried over to `Y`. -/
def shiftIdx (y a : Y) : Y := e.symm (e y + e a)

theorem shiftIdx_right {y a a' : Y} (h : shiftIdx e y a = shiftIdx e y a') :
    a = a' :=
  e.injective (add_left_cancel (e.symm.injective h))

theorem shiftIdx_left {y y' a : Y} (h : shiftIdx e y a = shiftIdx e y' a) :
    y = y' :=
  e.injective (add_right_cancel (e.symm.injective h))

variable [DecidableEq Y] [NeZero n]

/-- The matrix whose columns are the shift and clock basis. -/
noncomputable def bell : Matrix (Y × Y) (Y × Y) ℂ := fun p i ↦
  normC n * ZMod.stdAddChar (e i.2 * e p.1)
    * (if p.2 = shiftIdx e p.1 i.1 then 1 else 0)

theorem bell_apply (y z a b : Y) :
    bell e (y, z) (a, b) = normC n * ZMod.stdAddChar (e b * e y)
      * (if z = shiftIdx e y a then 1 else 0) := rfl

variable [Fintype Y]

theorem bell_mem : bell e ∈ Matrix.unitaryGroup (Y × Y) ℂ := by
  apply mem_of_conjTranspose_mul
  ext ⟨a, b⟩ ⟨a', b'⟩
  have hz : ∀ y : Y, (∑ z : Y, (bell e)ᴴ (a, b) (y, z) * bell e (y, z) (a', b'))
      = (if a = a' then (1 : ℂ) else 0)
        * (((n : ℕ) : ℂ)⁻¹ * ZMod.stdAddChar ((e b' - e b) * e y)) := by
    intro y
    rw [Finset.sum_eq_single (shiftIdx e y a)]
    · rw [Matrix.conjTranspose_apply, bell_apply, bell_apply, if_pos rfl, mul_one]
      by_cases haa : a = a'
      · subst haa
        rw [if_pos rfl, if_pos rfl, mul_one, one_mul, star_phase_mul, sub_mul]
      · rw [if_neg (fun h ↦ haa (shiftIdx_right e h)), if_neg haa, mul_zero,
          mul_zero, zero_mul]
    · intro z _ hne
      rw [Matrix.conjTranspose_apply, bell_apply, if_neg hne, mul_zero,
        star_zero, zero_mul]
    · intro h
      exact absurd (Finset.mem_univ _) h
  have hs : (∑ y : Y, (ZMod.stdAddChar ((e b' - e b) * e y) : ℂ))
      = ∑ x : ZMod n, (ZMod.stdAddChar ((e b' - e b) * x) : ℂ) :=
    Equiv.sum_comp e (fun x ↦ (ZMod.stdAddChar ((e b' - e b) * x) : ℂ))
  rw [Matrix.mul_apply, Fintype.sum_prod_type,
    Finset.sum_congr rfl fun y _ ↦ hz y, ← Finset.mul_sum, ← Finset.mul_sum, hs]
  by_cases haa : a = a'
  · by_cases hbb : b = b'
    · have h1 : (∑ x : ZMod n, (ZMod.stdAddChar ((e b' - e b) * x) : ℂ))
          = ((n : ℕ) : ℂ) := by
        rw [hbb]
        simp [ZMod.card]
      rw [h1, if_pos haa, one_mul,
        inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne n)), haa, hbb,
        Matrix.one_apply_eq]
    · have h1 : e b' - e b ≠ 0 :=
        sub_ne_zero.mpr fun h ↦ hbb (e.injective h).symm
      rw [sum_char_eq_zero h1, mul_zero, mul_zero,
        Matrix.one_apply_ne (fun h ↦ hbb (Prod.ext_iff.mp h).2)]
  · rw [if_neg haa, zero_mul,
      Matrix.one_apply_ne (fun h ↦ haa (Prod.ext_iff.mp h).1)]

/-- In the shift and clock basis the diagonal of `m ⊗ 1` is constant. -/
theorem bell_diag (m : Matrix Y Y ℂ) (i : Y × Y) :
    ((bell e)ᴴ * (m ⊗ₖ (1 : Matrix Y Y ℂ)) * bell e) i i
      = ((n : ℕ) : ℂ)⁻¹ * Matrix.trace m := by
  obtain ⟨a, b⟩ := i
  have h1 : ∀ y' z' : Y, ((bell e)ᴴ * (m ⊗ₖ (1 : Matrix Y Y ℂ))) (a, b) (y', z')
      = ∑ y : Y, star (bell e (y, z') (a, b)) * m y y' := by
    intro y' z'
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [Finset.sum_eq_single z']
    · rw [Matrix.conjTranspose_apply, Matrix.kronecker_apply, Matrix.one_apply_eq,
        mul_one]
    · intro z _ hne
      rw [Matrix.kronecker_apply, Matrix.one_apply_ne hne, mul_zero, mul_zero]
    · intro h
      exact absurd (Finset.mem_univ _) h
  have h2 : ∀ y' : Y,
      (∑ z' : Y, ((bell e)ᴴ * (m ⊗ₖ (1 : Matrix Y Y ℂ))) (a, b) (y', z')
        * bell e (y', z') (a, b)) = ((n : ℕ) : ℂ)⁻¹ * m y' y' := by
    intro y'
    rw [Finset.sum_eq_single (shiftIdx e y' a)]
    · rw [h1, Finset.sum_eq_single y']
      · have hphase : star (bell e (y', shiftIdx e y' a) (a, b))
            * bell e (y', shiftIdx e y' a) (a, b) = ((n : ℕ) : ℂ)⁻¹ := by
          rw [bell_apply, if_pos rfl, mul_one, star_phase_mul, sub_self,
            AddChar.map_zero_eq_one, mul_one]
        rw [← hphase]
        ring
      · intro y _ hne
        rw [bell_apply, if_neg (fun h ↦ hne (shiftIdx_left e h).symm), mul_zero,
          star_zero, zero_mul]
      · intro h
        exact absurd (Finset.mem_univ _) h
    · intro z' _ hne
      rw [bell_apply, if_neg hne, mul_zero, mul_zero]
    · intro h
      exact absurd (Finset.mem_univ _) h
  rw [Matrix.mul_apply, Fintype.sum_prod_type,
    Finset.sum_congr rfl fun y _ ↦ h2 y, ← Finset.mul_sum]
  rfl

end Shift

/-- **Flattening.**  There is a unitary on `Y × Y` in whose basis every
diagonal entry of `m ⊗ 1` is the normalized trace of `m`. -/
theorem exists_flattening (Y : Type) [Fintype Y] [DecidableEq Y] [Nonempty Y] :
    ∃ W ∈ Matrix.unitaryGroup (Y × Y) ℂ, ∀ (m : Matrix Y Y ℂ) (i : Y × Y),
      (Wᴴ * (m ⊗ₖ (1 : Matrix Y Y ℂ)) * W) i i = normTrace (asModel Y) m := by
  haveI : NeZero (Fintype.card Y) := ⟨Fintype.card_ne_zero⟩
  let e : Y ≃ ZMod (Fintype.card Y) :=
    Fintype.equivOfCardEq (ZMod.card (Fintype.card Y)).symm
  exact ⟨bell e, bell_mem e, fun m i ↦
    (bell_diag e m i).trans (div_eq_inv_mul _ _).symm⟩

end GroupApproximation.WreathHyp
