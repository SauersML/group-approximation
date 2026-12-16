/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import Brin2vKazhdan.Solution
import Brin2vKazhdan.Insertion
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Tests of the definitions

* `prepend` puts a word in front of a sequence;
* the elements of `brinTwoV` are the permutations of the square given by a table on a finite dyadic grid; an exchange
  of two rectangles is one, and flipping every letter of the first tape is not;
* finite groups have property (T), and the infinite cyclic group does not.

Nothing here is part of the compared statement.
-/

set_option autoImplicit false

namespace Brin2vKazhdan

/-! ### Prefixes -/

example (x : Tape) : prepend [true, false] x 0 = true := rfl

example (x : Tape) : prepend [true, false] x 1 = false := rfl

example (x : Tape) : prepend [true, false] x 2 = x 0 := rfl

/-! ### The group `2V` -/

/-- **The local definition agrees with the definition by finite tables**: a permutation of the square belongs to
`brinTwoV` exactly when, for some `N`, it moves each of the `2 ^ N * 2 ^ N` cells of the dyadic grid by one prefix
replacement. -/
theorem mem_brinTwoV_iff_grid (f : Equiv.Perm Square) : f ∈ brinTwoV ↔
    ∃ N : ℕ, ∀ p q : List Bool, p.length = N → q.length = N → ∃ a b, ReplacesPrefixes f p q a b :=
  mem_brinTwoV_iff_exists_hasDepth

/-- The exchange of the two halves of the square is a nontrivial element. -/
example : ∃ f ∈ brinTwoV, f ≠ 1 ∧ ReplacesPrefixes f [false] [] [true] [] := by
  have hd : Disjoint (rect [false] []) (rect [true] []) := disjoint_of_decide [] [] (by decide)
  exact ⟨(exch [false] [] [true] []).1, (exch [false] [] [true] []).2,
    fun h ↦ exch_ne_one hd (Subtype.ext h), exch_left hd⟩

/-- Flip every letter of the first tape. -/
def flipFirst : Equiv.Perm Square where
  toFun x := (fun n ↦ !x.1 n, x.2)
  invFun x := (fun n ↦ !x.1 n, x.2)
  left_inv x := Prod.ext (funext fun n ↦ Bool.not_not (x.1 n)) rfl
  right_inv x := Prod.ext (funext fun n ↦ Bool.not_not (x.1 n)) rfl

/-- Flipping every letter is a homeomorphism of the square, but not an element of `2V`. -/
theorem flipFirst_notMem : flipFirst ∉ brinTwoV := by
  intro h
  have h' : IsLocalReplacement flipFirst := h
  obtain ⟨p, q, a, b, u, v, -, hf⟩ := h' (fun _ ↦ false, fun _ ↦ false)
  have h1 : (!prepend p (fun _ ↦ true) (p.length + a.length)) =
      prepend a (fun _ ↦ true) (p.length + a.length) :=
    congrFun (congrArg Prod.fst (hf (fun _ ↦ true) v)) (p.length + a.length)
  rw [prepend_of_not_lt p _ (by omega), prepend_of_not_lt a _ (by omega)] at h1
  exact Bool.false_ne_true h1

/-! ### Property (T) -/

/-- Finite groups have property (T). -/
theorem hasPropertyT_of_fintype (G : Type) [Group G] [Fintype G] : HasPropertyT G := by
  refine ⟨Finset.univ, 1, one_pos, fun E _ _ _ ρ x hx hQ ↦ ⟨∑ g, ρ g x, fun h0 ↦ ?_, fun h ↦ ?_⟩⟩
  · have h1 : ‖∑ g, (ρ g x - x)‖ < Fintype.card G := by
      refine lt_of_le_of_lt (norm_sum_le _ _) ?_
      refine lt_of_lt_of_eq (Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
        fun g hg ↦ hQ g hg) ?_
      rw [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ]
    rw [Finset.sum_sub_distrib, h0, zero_sub, norm_neg, Finset.sum_const, Finset.card_univ,
      ← Nat.cast_smul_eq_nsmul ℂ, norm_smul, hx, mul_one, Complex.norm_natCast] at h1
    exact lt_irrefl _ h1
  · have h1 : ∀ g, ρ h (ρ g x) = ρ (h * g) x := by
      intro g
      rw [map_mul]
      rfl
    rw [map_sum, Finset.sum_congr rfl fun g _ ↦ h1 g]
    exact Equiv.sum_comp (Equiv.mulLeft h) fun g ↦ ρ g x

/-- The number `exp (i θ n)`. -/
noncomputable def phase (θ : ℝ) (n : ℤ) : ℂ := Complex.exp (Complex.I * ((θ * n : ℝ) : ℂ))

theorem phase_zero (θ : ℝ) : phase θ 0 = 1 := by
  rw [phase, Int.cast_zero, mul_zero, Complex.ofReal_zero, mul_zero, Complex.exp_zero]

theorem phase_add (θ : ℝ) (m n : ℤ) : phase θ (m + n) = phase θ m * phase θ n := by
  rw [phase, phase, phase, ← Complex.exp_add, Int.cast_add, mul_add, Complex.ofReal_add, mul_add]

theorem norm_phase (θ : ℝ) (n : ℤ) : ‖phase θ n‖ = 1 := Complex.norm_exp_I_mul_ofReal _

theorem phase_neg_mul (θ : ℝ) (n : ℤ) : phase θ (-n) * phase θ n = 1 := by
  rw [← phase_add, neg_add_cancel, phase_zero]

/-- The representation of the infinite cyclic group on `ℂ` in which the generator turns by the angle `θ`. -/
noncomputable def turn (θ : ℝ) : Multiplicative ℤ →* (ℂ ≃ₗᵢ[ℂ] ℂ) where
  toFun n :=
    { toFun := fun y ↦ phase θ n.toAdd * y
      map_add' := fun y z ↦ mul_add _ y z
      map_smul' := fun r y ↦ mul_left_comm _ r y
      invFun := fun y ↦ phase θ (-n.toAdd) * y
      left_inv := fun y ↦ by
        show phase θ (-n.toAdd) * (phase θ n.toAdd * y) = y
        rw [← mul_assoc, phase_neg_mul, one_mul]
      right_inv := fun y ↦ by
        show phase θ n.toAdd * (phase θ (-n.toAdd) * y) = y
        rw [← mul_assoc, mul_comm (phase θ n.toAdd), phase_neg_mul, one_mul]
      norm_map' := fun y ↦ by
        show ‖phase θ n.toAdd * y‖ = ‖y‖
        rw [norm_mul, norm_phase, one_mul] }
  map_one' := by
    refine LinearIsometryEquiv.ext fun y ↦ ?_
    show phase θ 0 * y = y
    rw [phase_zero, one_mul]
  map_mul' m n := by
    refine LinearIsometryEquiv.ext fun y ↦ ?_
    show phase θ (m.toAdd + n.toAdd) * y = phase θ m.toAdd * (phase θ n.toAdd * y)
    rw [phase_add, mul_assoc]

/-- The infinite cyclic group does not have property (T): turning by a small angle moves a unit vector a little, and
fixes no nonzero vector. -/
theorem not_hasPropertyT_int : ¬ HasPropertyT (Multiplicative ℤ) := by
  rintro ⟨Q, ε, hε, h⟩
  obtain ⟨N, hN0, hN⟩ : ∃ N : ℝ, 0 ≤ N ∧ ∀ q ∈ Q, |((q.toAdd : ℤ) : ℝ)| ≤ N :=
    ⟨∑ q ∈ Q, |((q.toAdd : ℤ) : ℝ)|, Finset.sum_nonneg fun _ _ ↦ abs_nonneg _, fun q hq ↦
      Finset.single_le_sum (f := fun q : Multiplicative ℤ ↦ |((q.toAdd : ℤ) : ℝ)|)
        (fun _ _ ↦ abs_nonneg _) hq⟩
  have hN1 : 0 < N + 1 := by linarith
  obtain ⟨θ, hθ0, hθ1, hθ⟩ : ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1 ∧ θ * N < ε := by
    refine ⟨min 1 (ε / (N + 1)), lt_min one_pos (div_pos hε hN1), min_le_left _ _, ?_⟩
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right (min_le_right _ _) hN0) ?_
    rw [div_mul_eq_mul_div, div_lt_iff₀ hN1]
    nlinarith
  obtain ⟨y, hy, hfix⟩ := h ℂ (turn θ) 1 norm_one fun q hq ↦ by
    show ‖phase θ q.toAdd * 1 - 1‖ < ε
    rw [mul_one]
    refine lt_of_le_of_lt Real.norm_exp_I_mul_ofReal_sub_one_le ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hθ0]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hN q hq) hθ0.le) hθ
  have h1 : phase θ 1 * y = y := hfix (Multiplicative.ofAdd 1)
  have h2 : phase θ 1 = 1 := mul_right_cancel₀ hy (by rw [h1, one_mul])
  have h3 : Real.sin θ = 0 := by
    rw [phase, Int.cast_one, mul_one, mul_comm] at h2
    rw [← Complex.exp_ofReal_mul_I_im, h2, Complex.one_im]
  have h4 := Real.sin_pos_of_pos_of_lt_pi hθ0 (lt_of_le_of_lt hθ1 (by linarith [Real.pi_gt_three]))
  exact h4.ne' h3

end Brin2vKazhdan
