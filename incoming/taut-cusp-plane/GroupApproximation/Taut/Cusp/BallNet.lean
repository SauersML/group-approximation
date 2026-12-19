import GroupApproximation.Taut.Cusp.BallRep
import GroupApproximation.Taut.Cusp.Packing
import GroupApproximation.Taut.Boundary.Hyp
import Mathlib.Analysis.Quaternion
import Mathlib.Data.Fintype.BigOperators

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# The volume of the cusps of quaternionic hyperbolic spaces

In the group `Sp(n,1)` with `n = m + 1`, the elements that keep the horospheres of the point
`ξ = (1, 0, ..., 0)` contain the Heisenberg group of the pairs of a vector `c` in `ℍ ^ m` and a
purely imaginary quaternion `τ`. Those with integral coordinates have mutual distance at least 1,
and there are at least `N ^ (4 m + 6)` of them with gauge at most a constant times `N`: the
coordinates of `c` go up to `N`, those of `τ` up to `N ^ 2` (`hasNet_ball`). Since
`4 m + 6 = 4 n + 2`, the volume of the cusps decreases like `exp (-(4 n + 2) t)` (`hasDecay_ball`).
-/

open MeasureTheory
open scoped Matrix Quaternion

namespace GroupApproximation.Taut.Cusp.Ball

open Boundary

section General

variable {K : Type*} [NormedDivisionRing K] [StarRing K] [InnerProductSpace ℝ K] [IsHypScalar K]
  {n : ℕ}

/-- An element that fixes the centre and `ξ` fixes `-ξ`, and keeps the horospheres. -/
theorem thin_of_fix {ξ : Bdry K n} {m : hypGroup K n} (h0 : m • (0 : Hyp K n) = 0)
    (h : m • ξ = ξ) : lev ξ m = 0 ∧ gau ξ m = 0 := by
  obtain ⟨c, hc⟩ : ∃ c, c = den m (ξ : V K n) := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d, d = den m (0 : V K n) := ⟨_, rfl⟩
  have e1 := mulVec_of_fix h
  have e2 := mulVec_lift m (x := (0 : V K n)) (by rw [norm_zero]; exact zero_le_one)
  have h1 : frac m (0 : V K n) = 0 := by
    have h2 := congrArg (fun x : Hyp K n => (x : V K n)) h0
    exact h2
  rw [h1, lift_val_zero, ← hd] at e2
  rw [← hc] at e1
  have hd1 : ‖d‖ = 1 := by
    rw [hd, den_zero_eq, norm_entry_zero_zero, h0, dist_self, Real.cosh_zero]
  have h3 : star d * c = 1 := by
    have h4 := form_mulVec m (Pi.single 0 1) (lift (ξ : V K n))
    rwa [e1, e2, form_colMul, form_single_zero_left, lift_zero, mul_one] at h4
  have h5 : star d * d = 1 := by
    rw [IsHypScalar.star_mul_self_eq, hd1, one_pow, one_smul]
  have hd0 : d ≠ 0 := norm_pos_iff.1 (hd1 ▸ zero_lt_one)
  have hcd : c = d := mul_left_cancel₀ (star_ne_zero.2 hd0) (h3.trans h5.symm)
  refine ⟨by rw [lev, ← hc, hcd, hd1, Real.log_one, neg_zero], gau_eq_zero ?_⟩
  have h6 : lift (anti ξ : V K n) = (2 : ℝ) • (Pi.single 0 1 : Fin (n + 1) → K) -
      lift (ξ : V K n) := by
    rw [← lift_add_anti ξ, add_sub_cancel_left]
  refine Rep.smul_eq (rep_lift (anti ξ)) ⟨d, hd0, ?_⟩
  rw [h6, Matrix.mulVec_sub, Matrix.mulVec_smul, e1, e2, hcd]
  funext i
  simp only [Pi.sub_apply, Pi.smul_apply, colMul_apply, sub_mul, smul_mul_assoc]

theorem isThin_rankOne [Infinite (Bdry K n)] (ξ : Bdry K n) {e : Fin (n + 1) → K}
    (he : Perp ξ e) (he1 : ‖tl e‖ = 1) : (rankOne ξ he he1).toCuspFrame.IsThin := by
  intro k hk k' hk' h
  have h1 : k • (0 : Hyp K n) = 0 := hk
  have h2 : k' • (0 : Hyp K n) = 0 := hk'
  exact thin_of_fix (ξ := ξ) (by rw [mul_smul, inv_smul_eq_iff.2 h1.symm, h2]) h

variable {ξ : Bdry K n} {v w : Fin (n + 1) → K} {σ ρ : K}

/-- The quotient of two unipotent elements. -/
theorem inv_mul_shr (hv : Perp ξ v) (hσ : star σ + σ = form v v) (hw : Perp ξ w)
    (hρ : star ρ + ρ = form w w) :
    (shr ξ v σ)⁻¹ * shr ξ w ρ = shr ξ (-v + w) (star σ + ρ - form v w) := by
  have h1 : star (star σ) + star σ = form (-v) (-v) := by
    rw [star_star, form_neg_left, form_neg_right, neg_neg, ← hσ, add_comm]
  have h2 : shr ξ v σ * shr ξ (-v) (star σ) = 1 := by
    rw [shr_mul hv.1 hσ hv.neg.1 h1, add_neg_cancel, form_neg_right, ← hσ, ← sub_eq_add_neg,
      add_comm σ, sub_self, shr_zero_zero]
  rw [inv_eq_of_mul_eq_one_right h2, shr_mul hv.neg.1 h1 hw.1 hρ, form_neg_left, ← sub_eq_add_neg]

theorem sq_gau_inv_mul (hv : Perp ξ v) (hσ : star σ + σ = form v v) (hw : Perp ξ w)
    (hρ : star ρ + ρ = form w w) :
    gau ξ ((shr ξ v σ)⁻¹ * shr ξ w ρ) ^ 2 = 4 * ‖star σ + ρ - form v w‖ ∧
      2 * ‖tl (-v + w)‖ ^ 2 ≤ gau ξ ((shr ξ v σ)⁻¹ * shr ξ w ρ) ^ 2 := by
  have h1 : star (star σ + ρ - form v w) + (star σ + ρ - form v w) = form (-v + w) (-v + w) := by
    simp only [star_sub, star_add, star_star, star_form, form_add_left, form_add_right,
      form_neg_left, form_neg_right, ← hσ, ← hρ]
    abel
  have h2 := sq_gau_shr (hv.neg.add hw) h1
  rw [inv_mul_shr hv hσ hw hρ]
  refine ⟨h2, ?_⟩
  have h3 := norm_add_le (star (star σ + ρ - form v w)) (star σ + ρ - form v w)
  rw [norm_star_eq, h1, (hv.neg.add hw).norm_form_self] at h3
  rw [h2]
  linarith

end General

/-! ### The integral points -/

/-- The point `(1, 0, ..., 0)` at infinity. -/
noncomputable def pole (m : ℕ) : Bdry ℍ[ℝ] (m + 1) :=
  Bdry.mk (WithLp.toLp 2 (Pi.single 0 1)) (by
    have h : ‖(WithLp.toLp 2 (Pi.single 0 1) : V ℍ[ℝ] (m + 1))‖ ^ 2 = 1 := by
      rw [PiLp.norm_sq_eq_of_L2, Finset.sum_eq_single 0]
      · change ‖(Pi.single 0 1 : Fin (m + 1) → ℍ[ℝ]) 0‖ ^ 2 = 1
        rw [Pi.single_eq_same, norm_one, one_pow]
      · intro i _ hi
        change ‖(Pi.single 0 1 : Fin (m + 1) → ℍ[ℝ]) i‖ ^ 2 = 0
        rw [Pi.single_eq_of_ne hi, norm_zero, zero_pow two_ne_zero]
      · exact fun h => absurd (Finset.mem_univ _) h
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h)

/-- The column with the entries `0`, `0` and `c`. -/
noncomputable def col (m : ℕ) (c : Fin m → ℍ[ℝ]) : Fin (m + 1 + 1) → ℍ[ℝ] :=
  Fin.cons 0 (Fin.cons 0 c)

theorem pole_succ (m : ℕ) (i : Fin m) : (pole m : V ℍ[ℝ] (m + 1)) i.succ = 0 :=
  Pi.single_eq_of_ne (Fin.succ_ne_zero i) 1

theorem perp_col (m : ℕ) (c : Fin m → ℍ[ℝ]) : Perp (pole m) (col m c) := by
  have h : ∀ x : V ℍ[ℝ] (m + 1), (∀ i : Fin m, x i.succ = 0) → form (lift x) (col m c) = 0 := by
    intro x hx
    rw [form, Fin.sum_univ_succ]
    have h1 : col m c 0 = 0 := rfl
    have h2 : col m c (Fin.succ 0) = 0 := rfl
    rw [h1, h2, mul_zero, mul_zero, zero_add, zero_sub, neg_eq_zero]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [lift_succ, hx, star_zero, zero_mul]
  refine ⟨h _ (pole_succ m), h _ fun i => ?_⟩
  rw [anti_val, PiLp.neg_apply, pole_succ, neg_zero]

theorem sq_norm_tl_col (m : ℕ) (c : Fin m → ℍ[ℝ]) : ‖tl (col m c)‖ ^ 2 = ∑ i, ‖c i‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_succ]
  have h1 : tl (col m c) 0 = 0 := rfl
  rw [h1, norm_zero, zero_pow two_ne_zero, zero_add]
  rfl

theorem neg_col_add (m : ℕ) (c c' : Fin m → ℍ[ℝ]) : -col m c + col m c' = col m (c' - c) := by
  funext i
  refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun i => ?_) i) i
  · change -(0 : ℍ[ℝ]) + 0 = 0
    rw [neg_zero, add_zero]
  · change -(0 : ℍ[ℝ]) + 0 = 0
    rw [neg_zero, add_zero]
  · change -c i + c' i = c' i - c i
    abel

theorem sq_norm_quaternion (a : ℍ[ℝ]) : ‖a‖ ^ 2 = a.re ^ 2 + a.imI ^ 2 + a.imJ ^ 2 + a.imK ^ 2 := by
  rw [sq, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']

/-- The quaternion with natural coordinates. -/
noncomputable def quat {N : ℕ} (x : Fin 4 → Fin N) : ℍ[ℝ] :=
  ⟨(x 0 : ℕ), (x 1 : ℕ), (x 2 : ℕ), (x 3 : ℕ)⟩

/-- The purely imaginary quaternion with natural coordinates. -/
noncomputable def imag {N : ℕ} (y : Fin 3 → Fin N) : ℍ[ℝ] := ⟨0, (y 0 : ℕ), (y 1 : ℕ), (y 2 : ℕ)⟩

theorem one_le_sq_sub {N : ℕ} {a b : Fin N} (h : a ≠ b) :
    (1 : ℝ) ≤ (((a : ℕ) : ℝ) - ((b : ℕ) : ℝ)) ^ 2 := by
  have h1 : ((a : ℕ) : ℤ) - ((b : ℕ) : ℤ) ≠ 0 := fun h2 =>
    h (Fin.ext (Int.ofNat_inj.1 (sub_eq_zero.1 h2)))
  have h2 : (1 : ℤ) ≤ (((a : ℕ) : ℤ) - ((b : ℕ) : ℤ)) ^ 2 := by
    have h3 : 0 < (((a : ℕ) : ℤ) - ((b : ℕ) : ℤ)) ^ 2 := sq_pos_iff.2 h1
    linarith [Int.add_one_le_iff.2 h3]
  exact_mod_cast h2

theorem one_le_quat_sub {N : ℕ} {x y : Fin 4 → Fin N} (h : x ≠ y) :
    1 ≤ ‖quat y - quat x‖ ^ 2 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 h
  have h1 := one_le_sq_sub (Ne.symm hi)
  have h2 : ‖quat y - quat x‖ ^ 2 = (((y 0 : ℕ) : ℝ) - ((x 0 : ℕ) : ℝ)) ^ 2 +
      (((y 1 : ℕ) : ℝ) - ((x 1 : ℕ) : ℝ)) ^ 2 + (((y 2 : ℕ) : ℝ) - ((x 2 : ℕ) : ℝ)) ^ 2 +
        (((y 3 : ℕ) : ℝ) - ((x 3 : ℕ) : ℝ)) ^ 2 := by
    rw [sq_norm_quaternion]
    rfl
  rw [h2]
  have p0 := sq_nonneg (((y 0 : ℕ) : ℝ) - ((x 0 : ℕ) : ℝ))
  have p1 := sq_nonneg (((y 1 : ℕ) : ℝ) - ((x 1 : ℕ) : ℝ))
  have p2 := sq_nonneg (((y 2 : ℕ) : ℝ) - ((x 2 : ℕ) : ℝ))
  have p3 := sq_nonneg (((y 3 : ℕ) : ℝ) - ((x 3 : ℕ) : ℝ))
  match i, h1 with
  | 0, h1 => linarith
  | 1, h1 => linarith
  | 2, h1 => linarith
  | 3, h1 => linarith

theorem one_le_imag_sub {N : ℕ} {x y : Fin 3 → Fin N} (h : x ≠ y) :
    1 ≤ ‖imag y - imag x‖ ^ 2 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 h
  have h1 := one_le_sq_sub (Ne.symm hi)
  have h2 : ‖imag y - imag x‖ ^ 2 = ((0 : ℝ) - 0) ^ 2 +
      (((y 0 : ℕ) : ℝ) - ((x 0 : ℕ) : ℝ)) ^ 2 + (((y 1 : ℕ) : ℝ) - ((x 1 : ℕ) : ℝ)) ^ 2 +
        (((y 2 : ℕ) : ℝ) - ((x 2 : ℕ) : ℝ)) ^ 2 := by
    rw [sq_norm_quaternion]
    rfl
  rw [h2]
  have p0 := sq_nonneg (((y 0 : ℕ) : ℝ) - ((x 0 : ℕ) : ℝ))
  have p1 := sq_nonneg (((y 1 : ℕ) : ℝ) - ((x 1 : ℕ) : ℝ))
  have p2 := sq_nonneg (((y 2 : ℕ) : ℝ) - ((x 2 : ℕ) : ℝ))
  match i, h1 with
  | 0, h1 => linarith
  | 1, h1 => linarith
  | 2, h1 => linarith

theorem sq_coe_le {N : ℕ} (a : Fin (N + 1)) : ((a : ℕ) : ℝ) ^ 2 ≤ (N : ℝ) ^ 2 :=
  pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.2 (Nat.lt_succ_iff.1 a.2)) 2

theorem sq_norm_quat_le {N : ℕ} (x : Fin 4 → Fin (N + 1)) : ‖quat x‖ ^ 2 ≤ 4 * (N : ℝ) ^ 2 := by
  have h2 : ‖quat x‖ ^ 2 = ((x 0 : ℕ) : ℝ) ^ 2 + ((x 1 : ℕ) : ℝ) ^ 2 + ((x 2 : ℕ) : ℝ) ^ 2 +
      ((x 3 : ℕ) : ℝ) ^ 2 := sq_norm_quaternion _
  linarith [sq_coe_le (x 0), sq_coe_le (x 1), sq_coe_le (x 2), sq_coe_le (x 3)]

theorem norm_imag_le {N : ℕ} (y : Fin 3 → Fin (N + 1)) : ‖imag y‖ ≤ 2 * (N : ℝ) := by
  have h2 : ‖imag y‖ ^ 2 = (0 : ℝ) ^ 2 + ((y 0 : ℕ) : ℝ) ^ 2 + ((y 1 : ℕ) : ℝ) ^ 2 +
      ((y 2 : ℕ) : ℝ) ^ 2 := sq_norm_quaternion _
  refine le_of_sq_le (by positivity) ?_
  have h3 : (2 * (N : ℝ)) ^ 2 = 4 * (N : ℝ) ^ 2 := by ring
  linarith [sq_coe_le (y 0), sq_coe_le (y 1), sq_coe_le (y 2), sq_nonneg (N : ℝ)]

theorem star_imag {N : ℕ} (y : Fin 3 → Fin N) : star (imag y) = -imag y := by
  ext <;> simp [imag]

variable {m N : ℕ}

/-- The vector of an integral point. -/
noncomputable def vec (x : Fin m → Fin 4 → Fin (N + 1)) : Fin (m + 1 + 1) → ℍ[ℝ] :=
  col m fun i => quat (x i)

/-- The scalar of an integral point. -/
noncomputable def sca (x : Fin m → Fin 4 → Fin (N + 1)) (y : Fin 3 → Fin (N ^ 2 + 1)) : ℍ[ℝ] :=
  (2⁻¹ : ℝ) • form (vec x) (vec x) + imag y

theorem star_sca (x : Fin m → Fin 4 → Fin (N + 1)) (y : Fin 3 → Fin (N ^ 2 + 1)) :
    star (sca x y) + sca x y = form (vec x) (vec x) := by
  have h := star_half_form (vec x)
  rw [sca, star_add, star_imag]
  calc _ = star ((2⁻¹ : ℝ) • form (vec x) (vec x)) + (2⁻¹ : ℝ) • form (vec x) (vec x) := by abel
    _ = _ := h

/-- The integral points. -/
noncomputable def point (z : (Fin m → Fin 4 → Fin (N + 1)) × (Fin 3 → Fin (N ^ 2 + 1))) :
    hypGroup ℍ[ℝ] (m + 1) := shr (pole m) (vec z.1) (sca z.1 z.2)

/-- **The integral points have mutual distance at least 1.** -/
theorem one_le_gau_point {z z' : (Fin m → Fin 4 → Fin (N + 1)) × (Fin 3 → Fin (N ^ 2 + 1))}
    (h : z ≠ z') : 1 ≤ gau (pole m) ((point z)⁻¹ * point z') := by
  obtain ⟨x, y⟩ := z
  obtain ⟨x', y'⟩ := z'
  obtain ⟨h1, h2⟩ := sq_gau_inv_mul (perp_col m fun i => quat (x i)) (star_sca x y)
    (perp_col m fun i => quat (x' i)) (star_sca x' y')
  refine le_of_sq_le (gau_nonneg _ _) ?_
  rw [one_pow]
  by_cases hx : x = x'
  · have hy : y ≠ y' := fun hy => h (by rw [hx, hy])
    refine le_trans ?_ h1.ge
    have h3 : star (sca x y) + sca x' y' - form (vec x) (vec x') = imag y' - imag y := by
      rw [← hx, ← star_sca x y, sca, sca]
      abel
    have h4 : star (sca x y) + sca x' y' - form (col m fun i => quat (x i))
        (col m fun i => quat (x' i)) = imag y' - imag y := h3
    rw [h4]
    have h5 : 1 ≤ ‖imag y' - imag y‖ :=
      le_of_sq_le (norm_nonneg _) (by rw [one_pow]; exact one_le_imag_sub hy)
    linarith
  · refine le_trans ?_ h2
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hx
    rw [neg_col_add, sq_norm_tl_col]
    have h3 : ‖quat (x' i) - quat (x i)‖ ^ 2 ≤
        ∑ j, ‖((fun i => quat (x' i)) - fun i => quat (x i)) j‖ ^ 2 :=
      Finset.single_le_sum (f := fun j => ‖((fun i => quat (x' i)) - fun i => quat (x i)) j‖ ^ 2)
        (fun j _ => sq_nonneg _) (Finset.mem_univ i)
    linarith [one_le_quat_sub hi]

/-- The gauge of the integral points. -/
theorem gau_point_le (z : (Fin m → Fin 4 → Fin (N + 1)) × (Fin 3 → Fin (N ^ 2 + 1))) :
    gau (pole m) (point z) ≤ (8 * m + 8) * (N : ℝ) := by
  obtain ⟨x, y⟩ := z
  have h1 := sq_gau_shr (perp_col m fun i => quat (x i)) (star_sca x y)
  refine le_of_sq_le (by positivity) ?_
  refine h1.le.trans ?_
  have h2 : ‖form (vec x) (vec x)‖ ≤ m * (4 * (N : ℝ) ^ 2) := by
    rw [vec, (perp_col m _).norm_form_self, sq_norm_tl_col]
    refine (Finset.sum_le_sum fun i _ => sq_norm_quat_le (x i)).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h3 : ‖sca x y‖ ≤ 2⁻¹ * (m * (4 * (N : ℝ) ^ 2)) + 2 * (N : ℝ) ^ 2 := by
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2⁻¹)]
      exact mul_le_mul_of_nonneg_left h2 (by norm_num)
    · have h4 := norm_imag_le y
      rwa [Nat.cast_pow] at h4
  have h5 : (1 : ℝ) ≤ 8 * m + 8 := by
    have h6 : (0 : ℝ) ≤ m := m.cast_nonneg
    linarith
  calc 4 * ‖sca x y‖ ≤ 4 * (2⁻¹ * (m * (4 * (N : ℝ) ^ 2)) + 2 * (N : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left h3 (by norm_num)
    _ = (8 * m + 8) * (N : ℝ) ^ 2 := by ring
    _ ≤ (8 * m + 8) * (N : ℝ) ^ 2 * (8 * m + 8) := le_mul_of_one_le_right (by positivity) h5
    _ = ((8 * m + 8) * (N : ℝ)) ^ 2 := by ring

theorem card_points : N ^ (4 * m + 6) ≤
    Fintype.card ((Fin m → Fin 4 → Fin (N + 1)) × (Fin 3 → Fin (N ^ 2 + 1))) := by
  rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, Fintype.card_fun]
  simp only [Fintype.card_fin]
  calc N ^ (4 * m + 6) = (N ^ 4) ^ m * (N ^ 2) ^ 3 := by
        ring
    _ ≤ ((N + 1) ^ 4) ^ m * (N ^ 2 + 1) ^ 3 :=
        Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.pow_le_pow_left (Nat.le_succ N) 4) m)
          (Nat.pow_le_pow_left (Nat.le_succ _) 3)

/-! ### The frame for the quaternions -/

/-- The unit vector for the curve in the horosphere. -/
noncomputable def unitCol (k : ℕ) : Fin (k + 1 + 1 + 1) → ℍ[ℝ] := col (k + 1) (Pi.single 0 1)

theorem norm_unitCol (k : ℕ) : ‖tl (unitCol k)‖ = 1 := by
  have h : ‖tl (unitCol k)‖ ^ 2 = 1 := by
    rw [unitCol, sq_norm_tl_col, Finset.sum_eq_single 0]
    · rw [Pi.single_eq_same, norm_one, one_pow]
    · intro i _ hi
      rw [Pi.single_eq_of_ne hi, norm_zero, zero_pow two_ne_zero]
    · exact fun h => absurd (Finset.mem_univ _) h
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h

instance infinite_bdry_quaternion (k : ℕ) : Infinite (Bdry ℍ[ℝ] (k + 1 + 1)) :=
  letI : MeasurableSpace ℍ[ℝ] := borel _
  haveI : BorelSpace ℍ[ℝ] := ⟨rfl⟩
  infinite_bdry (by
    rw [Quaternion.finrank_eq_four]
    omega)

/-- **The data for the cusps in the group `Sp(n,1)`,** `n = k + 2`. -/
noncomputable def frame (k : ℕ) : CuspFrame (hypGroup ℍ[ℝ] (k + 1 + 1)) :=
  (rankOne (pole (k + 1)) (perp_col (k + 1) (Pi.single 0 1)) (norm_unitCol k)).toCuspFrame

/-- **The count of the integral points.** -/
theorem hasNet_ball (k : ℕ) : (frame k).HasNet (4 * (k + 1) + 6) := by
  classical
  refine ⟨8 * (k + 1 : ℕ) + 8, fun N _ => ⟨Finset.univ.image
    (point : (Fin (k + 1) → Fin 4 → Fin (N + 1)) × (Fin 3 → Fin (N ^ 2 + 1)) → _), ?_, ?_, ?_⟩⟩
  · intro g hg
    obtain ⟨z, -, rfl⟩ := Finset.mem_image.1 hg
    have h1 := (perp_col (k + 1) fun i => quat (z.1 i)).1
    exact ⟨⟨shr_smul h1 (star_sca z.1 z.2), lev_shr h1 (star_sca z.1 z.2)⟩, gau_point_le z⟩
  · intro g hg g' hg' h
    obtain ⟨z, -, rfl⟩ := Finset.mem_image.1 hg
    obtain ⟨z', -, rfl⟩ := Finset.mem_image.1 hg'
    exact one_le_gau_point fun h1 => h (by rw [h1])
  · rw [Finset.card_image_of_injective, Finset.card_univ]
    · exact card_points
    · intro z z' h
      by_contra h1
      have h2 := one_le_gau_point h1
      rw [h, inv_mul_cancel, gau_eq_zero (one_smul _ (anti (pole (k + 1))))] at h2
      exact absurd h2 (not_le.2 zero_lt_one)

/-- **The volume of the cusps in the group `Sp(n,1)`** decreases like `exp (-(4 n + 2) t)`. -/
theorem hasDecay_ball (k : ℕ) [MeasurableSpace (hypGroup ℍ[ℝ] (k + 1 + 1))]
    [BorelSpace (hypGroup ℍ[ℝ] (k + 1 + 1))] (μ : Measure (hypGroup ℍ[ℝ] (k + 1 + 1)))
    [μ.IsHaarMeasure] : (frame k).HasDecay μ (4 * (k + 1) + 6 : ℕ) :=
  CuspFrame.hasDecay_of_hasNet (isThin_rankOne _ _ _) (hasNet_ball k) (by omega)

end GroupApproximation.Taut.Cusp.Ball
