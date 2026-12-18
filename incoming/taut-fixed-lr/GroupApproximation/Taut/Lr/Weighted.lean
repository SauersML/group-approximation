import GroupApproximation.Taut.Kazhdan.Gap
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Linarith

set_option autoImplicit false

/-!
# The second derivatives with a weight: the inequality at one point

Let `B` be the first derivatives and `h` the second derivatives of a function on quaternionic
hyperbolic space of dimension `n`, with values in a Hilbert space. If the function is harmonic and
the formulas of the file `Gap` are integrated with the weight `‖B‖ ^ s`, the integrand is, up to the
factor `‖B‖ ^ (s - 2)`,

  `‖B‖² (3 n ‖h‖² + (n + 2) ∑ ⟪h, h_q⟫) + s (3 n ‖x‖² + (n + 2) ∑ ⟪x, x_q⟫)`,

where `q` is `i`, `j`, `k`, where `h_q (a, b) = h (a q, b q)`, and where `x_q a` is the inner
product of `h_q (a, ·)` and `B`. In this file it is proved that this is at least `δ ‖B‖² ‖h‖²`
with a number `δ > 0` if

  `s² (n + 2) < 8 (n - 1) (1 + s)`   (`exists_weighted_le`).

For `n = 2` this is `s < 1 + √3`, and for larger `n` the bound is larger. The formulas for `s = 0`
are due to K. Corlette, N. Mok, Y.-T. Siu, S.-K. Yeung and P. Pansu, see the file `Gap`.
-/

open scoped Quaternion RealInnerProductSpace

noncomputable section

namespace GroupApproximation.Taut.Lr

open Kazhdan

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {n : ℕ}

/-! ### Four orthogonal vectors of the same length -/

theorem sum_inner_sq_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (c : E)
    (b : Fin 4 → E) {β : ℝ} (hb : ∀ p, ⟪b p, b p⟫ = β) (ho : ∀ p p', p ≠ p' → ⟪b p, b p'⟫ = 0) :
    ∑ p, ⟪c, b p⟫ ^ 2 ≤ ‖c‖ ^ 2 * β := by
  obtain ⟨a, ha⟩ : ∃ a : Fin 4 → ℝ, ∀ p, a p = ⟪c, b p⟫ := ⟨_, fun _ => rfl⟩
  simp only [← ha]
  have h1 : ⟪∑ p, a p • b p, ∑ p, a p • b p⟫ = β * ∑ p, a p ^ 2 := by
    rw [sum_inner, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [inner_sum, Finset.sum_eq_single p, real_inner_smul_left, real_inner_smul_right, hb]
    · ring
    · intro p' _ hp
      rw [real_inner_smul_left, real_inner_smul_right, ho p p' (Ne.symm hp), mul_zero, mul_zero]
    · intro h
      exact absurd (Finset.mem_univ p) h
  have h2 : ⟪c, ∑ p, a p • b p⟫ = ∑ p, a p ^ 2 := by
    rw [inner_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [real_inner_smul_right, ← ha, sq]
  have h3 : 0 ≤ β := by
    rw [← hb 0]
    exact real_inner_self_nonneg
  have h4 : 0 ≤ β * (‖c‖ ^ 2 * β - ∑ p, a p ^ 2) := by
    have h := sq_nonneg ‖β • c - ∑ p, a p • b p‖
    rw [norm_sub_sq_real, real_inner_smul_left, h2,
      ← real_inner_self_eq_norm_sq (∑ p, a p • b p), h1, norm_smul, mul_pow, Real.norm_eq_abs,
      sq_abs] at h
    linarith
  rcases h3.eq_or_lt with h5 | h5
  · have h6 : ∀ p, a p = 0 := fun p => by
      have h7 : b p = 0 := by
        rw [← norm_eq_zero, ← pow_eq_zero_iff two_ne_zero, ← real_inner_self_eq_norm_sq, hb]
        exact h5.symm
      rw [ha, h7, inner_zero_right]
    have h8 : ∑ p, a p ^ 2 = 0 := Finset.sum_eq_zero fun p _ => by
      rw [h6 p, zero_pow two_ne_zero]
    rw [h8, ← h5, mul_zero]
  · exact sub_nonneg.1 ((mul_nonneg_iff_of_pos_left h5).1 h4)

/-! ### Sums over the places as inner products -/

theorem inner_toLp (u v : Fin n × Fin 4 → F) :
    ⟪(WithLp.toLp 2 u : PiLp 2 fun _ : Fin n × Fin 4 => F), WithLp.toLp 2 v⟫ =
      ∑ j, ∑ m, ⟪u (j, m), v (j, m)⟫ :=
  (PiLp.inner_apply _ _).trans (Fintype.sum_prod_type _)

theorem sum_inner_self (u : Fin n → Fin 4 → F) :
    ∑ j, ∑ m, ⟪u j m, u j m⟫ = ∑ j, ∑ m, ‖u j m‖ ^ 2 :=
  Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => real_inner_self_eq_norm_sq _

theorem sum_inner_sq_le_mul (u v : Fin n → Fin 4 → F) :
    (∑ j, ∑ m, ⟪u j m, v j m⟫) ^ 2 ≤ (∑ j, ∑ m, ‖u j m‖ ^ 2) * ∑ j, ∑ m, ‖v j m‖ ^ 2 := by
  have h := real_inner_mul_inner_self_le
    (WithLp.toLp 2 (fun k => u k.1 k.2) : PiLp 2 fun _ : Fin n × Fin 4 => F)
    (WithLp.toLp 2 fun k => v k.1 k.2)
  rw [inner_toLp, inner_toLp, inner_toLp] at h
  rw [← sum_inner_self u, ← sum_inner_self v, sq]
  exact h

theorem sum_family_sq_le (c : Fin n → Fin 4 → F) (b : Fin 4 → Fin n → Fin 4 → F) {β : ℝ}
    (hb : ∀ p, ∑ j, ∑ m, ⟪b p j m, b p j m⟫ = β)
    (ho : ∀ p p', p ≠ p' → ∑ j, ∑ m, ⟪b p j m, b p' j m⟫ = 0) :
    ∑ p, (∑ j, ∑ m, ⟪c j m, b p j m⟫) ^ 2 ≤ (∑ j, ∑ m, ‖c j m‖ ^ 2) * β := by
  obtain ⟨v, hv⟩ : ∃ v : (Fin n → Fin 4 → F) → PiLp 2 fun _ : Fin n × Fin 4 => F,
      ∀ x y, ⟪v x, v y⟫ = ∑ j, ∑ m, ⟪x j m, y j m⟫ :=
    ⟨fun x => WithLp.toLp 2 fun k => x k.1 k.2, fun x y => inner_toLp _ _⟩
  have h := sum_inner_sq_le (v c) (fun p => v (b p)) (fun p => (hv _ _).trans (hb p))
    fun p p' hp => (hv _ _).trans (ho p p' hp)
  simp only [hv] at h
  rw [← real_inner_self_eq_norm_sq, hv, sum_inner_self c] at h
  exact h

/-! ### The rotated copies of a linear map of one quaternion -/

theorem fin_four : ∀ p : Fin 4, p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3 := by decide

/-- The values of `B` on the units, rotated in four ways. -/
def turned (B : ℍ[ℝ] →ₗ[ℝ] F) : Fin 4 → Fin 4 → F :=
  ![![B 1, B qi, B qj, B qk], ![B qi, -B 1, -B qk, B qj], ![B qj, B qk, -B 1, -B qi],
    ![B qk, -B qj, B qi, -B 1]]

theorem turned_zero (B : ℍ[ℝ] →ₗ[ℝ] F) : turned B 0 = ![B 1, B qi, B qj, B qk] := rfl
theorem turned_one (B : ℍ[ℝ] →ₗ[ℝ] F) : turned B 1 = ![B qi, -B 1, -B qk, B qj] := rfl
theorem turned_two (B : ℍ[ℝ] →ₗ[ℝ] F) : turned B 2 = ![B qj, B qk, -B 1, -B qi] := rfl
theorem turned_three (B : ℍ[ℝ] →ₗ[ℝ] F) : turned B 3 = ![B qk, -B qj, B qi, -B 1] := rfl

theorem sum_inner_vec (c : Fin 4 → F) (x y z w : F) :
    ∑ m, ⟪c m, ![x, y, z, w] m⟫ = ⟪c 0, x⟫ + ⟪c 1, y⟫ + ⟪c 2, z⟫ + ⟪c 3, w⟫ :=
  Fin.sum_univ_four _

theorem sum_inner_vec_vec (x y z w x' y' z' w' : F) :
    ∑ m, ⟪![x, y, z, w] m, ![x', y', z', w'] m⟫ = ⟪x, x'⟫ + ⟪y, y'⟫ + ⟪z, z'⟫ + ⟪w, w'⟫ :=
  Fin.sum_univ_four _

theorem inner_turned_self (B : ℍ[ℝ] →ₗ[ℝ] F) (p : Fin 4) :
    ∑ m, ⟪turned B p m, turned B p m⟫ = ∑ r, ‖B (qu r)‖ ^ 2 := by
  rw [Fin.sum_univ_four fun r => ‖B (qu r)‖ ^ 2]
  rcases fin_four p with rfl | rfl | rfl | rfl <;>
  simp only [turned_zero, turned_one, turned_two, turned_three, sum_inner_vec_vec, inner_neg_left,
    inner_neg_right, neg_neg, qu_zero, qu_one, qu_two, qu_three] <;>
  simp only [real_inner_self_eq_norm_sq] <;>
  ring

theorem inner_turned (B : ℍ[ℝ] →ₗ[ℝ] F) {p p' : Fin 4} (hp : p ≠ p') :
    ∑ m, ⟪turned B p m, turned B p' m⟫ = 0 := by
  have h1 := real_inner_comm (B 1) (B qi)
  have h2 := real_inner_comm (B 1) (B qj)
  have h3 := real_inner_comm (B 1) (B qk)
  have h4 := real_inner_comm (B qi) (B qj)
  have h5 := real_inner_comm (B qi) (B qk)
  have h6 := real_inner_comm (B qj) (B qk)
  rcases fin_four p with rfl | rfl | rfl | rfl <;>
  rcases fin_four p' with rfl | rfl | rfl | rfl <;>
  first
  | exact absurd rfl hp
  | (simp only [turned_zero, turned_one, turned_two, turned_three, sum_inner_vec_vec,
      inner_neg_left, inner_neg_right, neg_neg]
     linarith)

/-- The four sums of values of a bilinear map that do not change when both variables are multiplied
by the same unit. -/
def comb (h : ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ] →ₗ[ℝ] F) : Fin 4 → F :=
  ![h 1 1 + h qi qi + h qj qj + h qk qk, h 1 qi - h qi 1 + h qj qk - h qk qj,
    h 1 qj - h qi qk - h qj 1 + h qk qi, h 1 qk + h qi qj - h qj qi - h qk 1]

theorem comb_zero (h : ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ] →ₗ[ℝ] F) :
    comb h 0 = h 1 1 + h qi qi + h qj qj + h qk qk := rfl
theorem comb_one (h : ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ] →ₗ[ℝ] F) :
    comb h 1 = h 1 qi - h qi 1 + h qj qk - h qk qj := rfl
theorem comb_two (h : ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ] →ₗ[ℝ] F) :
    comb h 2 = h 1 qj - h qi qk - h qj 1 + h qk qi := rfl
theorem comb_three (h : ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ] →ₗ[ℝ] F) :
    comb h 3 = h 1 qk + h qi qj - h qj qi - h qk 1 := rfl

/-- The products of the values of `h` with those of the copy rotated by `q`. -/
def rotSelf (q : ℍ[ℝ]) (h : ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ] →ₗ[ℝ] F) : ℝ :=
  ∑ p, ∑ r, ⟪h (qu p) (qu r), h (qu p * q) (qu r * q)⟫

/-- The products of the values of the copy of `h` rotated by `q` with those of `B`. -/
def rotPair (q : ℍ[ℝ]) (h : ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ] →ₗ[ℝ] F) (B : ℍ[ℝ] →ₗ[ℝ] F) (p : Fin 4) : ℝ :=
  ∑ r, ⟪h (qu p * q) (qu r * q), B (qu r)⟫

theorem rotPair_eq (q : ℍ[ℝ]) (h : ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ] →ₗ[ℝ] F) (B : ℍ[ℝ] →ₗ[ℝ] F) (p : Fin 4) :
    rotPair q h B p = ⟪h (qu p * q) (1 * q), B 1⟫ + ⟪h (qu p * q) (qi * q), B qi⟫ +
      ⟪h (qu p * q) (qj * q), B qj⟫ + ⟪h (qu p * q) (qk * q), B qk⟫ :=
  Fin.sum_univ_four _

theorem sum_rotSelf (h : ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ] →ₗ[ℝ] F) :
    rotSelf 1 h + rotSelf qi h + rotSelf qj h + rotSelf qk h = ∑ m, ‖comb h m‖ ^ 2 := by
  have e : ∀ q, rotSelf q h = ∑ r, ∑ p, ⟪h (qu p) (qu r), h (qu p * q) (qu r * q)⟫ := fun q =>
    Finset.sum_comm
  rw [e, e, e, e, sum_rotated h, Fin.sum_univ_four, comb_zero, comb_one, comb_two, comb_three]

theorem sum_rotPair (h : ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ] →ₗ[ℝ] F) (B : ℍ[ℝ] →ₗ[ℝ] F) (p : Fin 4) :
    rotPair 1 h B p + rotPair qi h B p + rotPair qj h B p + rotPair qk h B p =
      ∑ m, ⟪comb h m, turned B p m⟫ := by
  rcases fin_four p with rfl | rfl | rfl | rfl <;>
  simp only [rotPair_eq, turned_zero, turned_one, turned_two, turned_three, sum_inner_vec,
    comb_zero, comb_one, comb_two, comb_three, qu_zero, qu_one, qu_two, qu_three, one_mul, mul_one,
    qi_mul_qi, qj_mul_qj, qk_mul_qk, qi_mul_qj, qj_mul_qi, qj_mul_qk, qk_mul_qj,
    qk_mul_qi, qi_mul_qk, map_neg, LinearMap.neg_apply, inner_add_left, inner_sub_left,
    inner_neg_left, inner_neg_right, neg_neg] <;>
  ring

/-! ### All places together -/

/-- The sum of the squares of the first derivatives. -/
def gradSq (B : Fin n → ℍ[ℝ] →ₗ[ℝ] F) : ℝ := ∑ j, ∑ r, ‖B j (qu r)‖ ^ 2

/-- The sum of the products of the second derivatives with their copies rotated by `q`. -/
def hessProd (q : ℍ[ℝ]) (h : Fin n → Fin n → ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ] →ₗ[ℝ] F) : ℝ :=
  ∑ i, ∑ j, rotSelf q (h i j)

/-- The inner product of the first derivatives with the second derivatives, rotated by `q`, in the
direction `qu p` at the place `i`. -/
def slope (q : ℍ[ℝ]) (h : Fin n → Fin n → ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ] →ₗ[ℝ] F) (B : Fin n → ℍ[ℝ] →ₗ[ℝ] F)
    (i : Fin n) (p : Fin 4) : ℝ :=
  ∑ j, rotPair q (h i j) (B j) p

theorem gradSq_nonneg (B : Fin n → ℍ[ℝ] →ₗ[ℝ] F) : 0 ≤ gradSq B :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem hessProd_one (h : Fin n → Fin n → ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ] →ₗ[ℝ] F) :
    hessProd 1 h = ∑ i, ∑ p, ∑ j, ∑ r, ‖h i j (qu p) (qu r)‖ ^ 2 := by
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun p _ =>
    Finset.sum_congr rfl fun r _ => ?_
  rw [mul_one, mul_one, real_inner_self_eq_norm_sq]

theorem sum_slope_sq_le (h : Fin n → Fin n → ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ] →ₗ[ℝ] F)
    (B : Fin n → ℍ[ℝ] →ₗ[ℝ] F) :
    ∑ i, ∑ p, slope 1 h B i p ^ 2 ≤ hessProd 1 h * gradSq B := by
  rw [hessProd_one, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun p _ => ?_
  have h1 := sum_inner_sq_le_mul (fun j r => h i j (qu p) (qu r)) fun j r => B j (qu r)
  have h2 : slope 1 h B i p = ∑ j, ∑ r, ⟪h i j (qu p) (qu r), B j (qu r)⟫ :=
    Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun r _ => by rw [mul_one, mul_one]
  rw [h2]
  exact h1

theorem sum_hessProd (h : Fin n → Fin n → ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ] →ₗ[ℝ] F) :
    hessProd 1 h + hessProd qi h + hessProd qj h + hessProd qk h =
      ∑ i, ∑ j, ∑ m, ‖comb (h i j) m‖ ^ 2 := by
  simp only [hessProd, ← Finset.sum_add_distrib, sum_rotSelf]

theorem sum_slope (h : Fin n → Fin n → ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ] →ₗ[ℝ] F) (B : Fin n → ℍ[ℝ] →ₗ[ℝ] F)
    (i : Fin n) (p : Fin 4) :
    slope 1 h B i p + slope qi h B i p + slope qj h B i p + slope qk h B i p =
      ∑ j, ∑ m, ⟪comb (h i j) m, turned (B j) p m⟫ := by
  simp only [slope, ← Finset.sum_add_distrib, sum_rotPair]

/-- The sum over the four rotations, at one place. -/
theorem sum_rotations_sq_le (h : Fin n → Fin n → ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ] →ₗ[ℝ] F)
    (B : Fin n → ℍ[ℝ] →ₗ[ℝ] F) :
    ∑ i, ∑ p, (slope 1 h B i p + slope qi h B i p + slope qj h B i p + slope qk h B i p) ^ 2 ≤
      (hessProd 1 h + hessProd qi h + hessProd qj h + hessProd qk h) * gradSq B := by
  rw [sum_hessProd, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  simp only [sum_slope]
  exact sum_family_sq_le (fun j m => comb (h i j) m) (fun p j m => turned (B j) p m)
    (fun p => Finset.sum_congr rfl fun j _ => inner_turned_self (B j) p)
    fun p p' hp => Finset.sum_eq_zero fun j _ => inner_turned (B j) hp

/-- **The inequality with the weight, at one point.** -/
theorem exists_weighted_le (hn : 2 ≤ n) {s : ℝ}
    (hs : s ^ 2 * (n + 2) < 8 * (n - 1) * (1 + s)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (h : Fin n → Fin n → ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ] →ₗ[ℝ] F) (B : Fin n → ℍ[ℝ] →ₗ[ℝ] F),
      δ * (hessProd 1 h * gradSq B) ≤
        gradSq B * (3 * n * hessProd 1 h +
          (n + 2) * (hessProd qi h + hessProd qj h + hessProd qk h)) +
        s * (3 * n * ∑ i, ∑ p, slope 1 h B i p ^ 2 + (n + 2) * ∑ i, ∑ p, slope 1 h B i p *
          (slope qi h B i p + slope qj h B i p + slope qk h B i p)) := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn1 : (0 : ℝ) < 8 * (n - 1) := by linarith
  obtain ⟨ε, hε0, hε1, hε⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧
      8 * (n - 1) * ε ≤ 8 * (n - 1) * (1 + s) - s ^ 2 * (n + 2) := by
    refine ⟨min 1 ((8 * (n - 1) * (1 + s) - s ^ 2 * (n + 2)) / (8 * (n - 1))),
      lt_min one_pos (div_pos (sub_pos.2 hs) hn1), min_le_left _ _, ?_⟩
    calc 8 * ((n : ℝ) - 1) * min 1 ((8 * (n - 1) * (1 + s) - s ^ 2 * (n + 2)) / (8 * (n - 1)))
        ≤ 8 * (n - 1) * ((8 * (n - 1) * (1 + s) - s ^ 2 * (n + 2)) / (8 * (n - 1))) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) hn1.le
      _ = 8 * (n - 1) * (1 + s) - s ^ 2 * (n + 2) := by
        rw [← mul_div_assoc, mul_div_cancel_left₀ _ hn1.ne']
  refine ⟨2 * (n - 1) * ε, mul_pos (by linarith) hε0, fun h B => ?_⟩
  have h1 := sum_slope_sq_le h B
  have h2 := sum_rotations_sq_le h B
  obtain ⟨x, hx⟩ : ∃ x : Fin n → Fin 4 → ℝ, ∀ i p, slope 1 h B i p = x i p := ⟨_, fun _ _ => rfl⟩
  obtain ⟨y, hy⟩ : ∃ y : Fin n → Fin 4 → ℝ, ∀ i p,
      slope qi h B i p + slope qj h B i p + slope qk h B i p = y i p := ⟨_, fun _ _ => rfl⟩
  have h3 : ∑ i, ∑ p, (slope 1 h B i p + slope qi h B i p + slope qj h B i p +
      slope qk h B i p) ^ 2 = ∑ i, ∑ p, x i p ^ 2 + 2 * ∑ i, ∑ p, x i p * y i p +
        ∑ i, ∑ p, y i p ^ 2 := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun p _ => ?_
    rw [← hx, ← hy]
    ring
  have h4 : 0 ≤ ∑ i, ∑ p, (y i p + (1 + s / 2) * x i p) ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h5 : ∑ i, ∑ p, (y i p + (1 + s / 2) * x i p) ^ 2 = ∑ i, ∑ p, y i p ^ 2 +
      (2 + s) * ∑ i, ∑ p, x i p * y i p + (1 + s / 2) ^ 2 * ∑ i, ∑ p, x i p ^ 2 := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun p _ => ?_
    ring
  have h6 : 0 ≤ ∑ i, ∑ p, x i p ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [h3] at h2
  rw [h5] at h4
  simp only [hx] at h1
  simp only [hx, hy]
  generalize ∑ i, ∑ p, x i p ^ 2 = X at h1 h2 h4 h6 ⊢
  generalize ∑ i, ∑ p, x i p * y i p = M at h2 h4 ⊢
  generalize ∑ i, ∑ p, y i p ^ 2 = Y at h2 h4
  generalize gradSq B = S at h1 h2 ⊢
  generalize hessProd 1 h = N at h1 h2 ⊢
  generalize hessProd qi h = N₁ at h2 ⊢
  generalize hessProd qj h = N₂ at h2 ⊢
  generalize hessProd qk h = N₃ at h2 ⊢
  have t1 := mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ 2 * (n - 1)) (sub_nonneg.2 hε1))
    (sub_nonneg.2 h1)
  have t2 := mul_nonneg (by linarith : (0 : ℝ) ≤ n + 2) (sub_nonneg.2 h2)
  have t3 := mul_nonneg (by linarith : (0 : ℝ) ≤ n + 2) h4
  have t4 := mul_nonneg (sub_nonneg.2 hε) h6
  linarith

end GroupApproximation.Taut.Lr
