/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HyperbolicLatticeCouplings.Taut.Kazhdan.Gap
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.Positivity

/-!
# The second derivatives with a weight: the inequality at one point

Let `B` be the first derivatives and `h` the second derivatives of a harmonic function on
quaternionic hyperbolic space of dimension `n`, with values in a Hilbert space. If the formulas of
the file `Gap` are integrated with the weight `‖B‖ ^ s`, the integrand is, up to the factor
`‖B‖ ^ (s - 2)`,

  `‖B‖² (3 n ‖h‖² + (n + 2) ∑ ⟪h, h_q⟫) + s (3 n ‖x‖² + (n + 2) ∑ ⟪x, x_q⟫)`,

where `q` is `i`, `j`, `k`, where `h_q (a, b) = h (a q, b q)`, and where `x_q a` is the inner
product of `h_q (a, ·)` and `B`. In this file it is proved that this is at least `δ ‖B‖² ‖h‖²`
with a number `δ > 0` if `0 ≤ s` and

  `((n + 2) s)² < 4 (n + 1) ((4 n - 1) s + 4 n)`   (`exists_weighted_le`).

For `n = 2` this is `s < (21 + 5 √33) / 8`, about `6.2`, and for `n = 3` it is `s < 8`.

The sum `h + h_i + h_j + h_k` is four times the part `h¹` of `h` that does not change under the
rotations by `q`, and `h² = h - h¹` is the rest. On these parts the first form has the factors
`6 (n + 1)` and `2 (n - 1)`. For a linear function `γ` and `T (a, b) = γ (a) B (b)` the inner
products of `h¹` and `h²` with `T` are those with the corresponding parts of `T`. The second part of
`T` has the square `3/4 ‖γ‖² ‖B‖²` (`inner_rest_sq_le`). As `h` is symmetric with trace 0, the first
part of `T` can be made symmetric with trace 0, and then its square is at most
`(n - 1) / (4 n) ‖γ‖² ‖B‖²` (`inner_avg_sq_le`).

The formulas for `s = 0` are due to K. Corlette, N. Mok, Y.-T. Siu, S.-K. Yeung and P. Pansu, see
the file `Gap`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

@[expose] public section

open scoped Quaternion RealInnerProductSpace

noncomputable section

namespace HyperbolicLatticeCouplings.Lib.Taut.Lr

open Kazhdan

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {n : ℕ}

/-! ### Sums over the units -/

/-- The sum of an even function over the units does not change if they are multiplied by a unit. -/
theorem sum_even {G : Type*} [AddCommGroup G] {φ : ℍ[ℝ] → G} (hφ : ∀ y, φ (-y) = φ y) {q : ℍ[ℝ]}
    (hq : IsImUnit q) : ∑ p, φ (qu p * q) = ∑ p, φ (qu p) := by
  rw [Fin.sum_univ_four, Fin.sum_univ_four]
  rcases hq with rfl | rfl | rfl <;>
  simp only [qu_zero, qu_one, qu_two, qu_three, one_mul, qi_mul_qi, qj_mul_qj, qk_mul_qk,
    qi_mul_qj, qj_mul_qi, qj_mul_qk, qk_mul_qj, qk_mul_qi, qi_mul_qk, hφ] <;>
  abel

theorem sum_mul_turned (γ : ℍ[ℝ] →ₗ[ℝ] ℝ) {q : ℍ[ℝ]} (hq : IsImUnit q) :
    ∑ p, γ (qu p) * γ (qu p * q) = 0 := by
  rw [Fin.sum_univ_four]
  rcases hq with rfl | rfl | rfl <;>
  simp only [qu_zero, qu_one, qu_two, qu_three, one_mul, qi_mul_qi, qj_mul_qj, qk_mul_qk,
    qi_mul_qj, qj_mul_qi, qj_mul_qk, qk_mul_qj, qk_mul_qi, qi_mul_qk, map_neg] <;>
  ring

theorem sum_sum_mul (u v : Fin n → Fin 4 → ℝ) :
    ∑ i, ∑ j, ∑ p, ∑ r, u i p * v j r = (∑ i, ∑ p, u i p) * ∑ j, ∑ r, v j r := by
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm, Finset.sum_mul]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]

theorem sum_sum_inner (u v : Fin n → Fin 4 → ℝ) (C D : Fin n → Fin 4 → F) :
    ∑ i, ∑ j, ∑ p, ∑ r, ⟪u i p • C j r, v j r • D i p⟫ =
      ⟪∑ j, ∑ r, v j r • C j r, ∑ i, ∑ p, u i p • D i p⟫ := by
  rw [inner_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [sum_inner]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [inner_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [sum_inner]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right]
  ring

/-! ### Families of bilinear maps as vectors -/

/-- Families of bilinear maps on `ℍ`, such as the second derivatives. -/
abbrev Bil (n : ℕ) (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℝ F] : Type _ :=
  Fin n → Fin n → ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ] →ₗ[ℝ] F

/-- The space of the values of such a family on the units. -/
abbrev Val (n : ℕ) (F : Type*) : Type _ := PiLp 2 fun _ : (Fin n × Fin n) × Fin 4 × Fin 4 => F

/-- The values on the units as one vector. -/
def vec : Bil n F →ₗ[ℝ] Val n F where
  toFun h := WithLp.toLp 2 fun k => h k.1.1 k.1.2 (qu k.2.1) (qu k.2.2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem inner_val (v w : Val n F) : ⟪v, w⟫ =
    ∑ i, ∑ j, ∑ p, ∑ r, ⟪v ((i, j), (p, r)), w ((i, j), (p, r))⟫ := by
  refine (PiLp.inner_apply v w).trans ?_
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => Fintype.sum_prod_type _

theorem inner_vec (h k : Bil n F) : ⟪vec h, vec k⟫ =
    ∑ i, ∑ j, ∑ p, ∑ r, ⟪h i j (qu p) (qu r), k i j (qu p) (qu r)⟫ := inner_val _ _

/-- The family `h (a q, b q)`. -/
def turn (q : ℍ[ℝ]) (h : Bil n F) : Bil n F := fun i j =>
  (h i j).compl₁₂ (LinearMap.mulRight ℝ q) (LinearMap.mulRight ℝ q)

theorem turn_apply (q : ℍ[ℝ]) (h : Bil n F) (i j : Fin n) (y z : ℍ[ℝ]) :
    turn q h i j y z = h i j (y * q) (z * q) := rfl

/-- A linear map on `ℍ` is given by its values on the units. -/
theorem lin_ext {G : Type*} [AddCommGroup G] [Module ℝ G] {f g : ℍ[ℝ] →ₗ[ℝ] G}
    (h : ∀ p, f (qu p) = g (qu p)) : f = g := LinearMap.ext fun y => by
  have e : y = y.re • qu 0 + y.imI • qu 1 + y.imJ • qu 2 + y.imK • qu 3 := by ext <;> simp
  rw [e]
  simp only [map_add, map_smul, h]

/-- The family `h (b, a)`. -/
def swap (h : Bil n F) : Bil n F := fun i j => (h j i).flip

theorem swap_eq {h : Bil n F}
    (e : ∀ i j p r, h j i (qu r) (qu p) = h i j (qu p) (qu r)) : swap h = h :=
  funext fun i => funext fun j => lin_ext fun p => lin_ext fun r => e i j p r

/-- Four times the part that does not change under the rotations. -/
def avg (h : Bil n F) : Bil n F := h + turn qi h + turn qj h + turn qk h

theorem avg_apply (h : Bil n F) (i j : Fin n) (y z : ℍ[ℝ]) : avg h i j y z =
    h i j y z + h i j (y * qi) (z * qi) + h i j (y * qj) (z * qj) + h i j (y * qk) (z * qk) := rfl

theorem bil_ext {h k : Bil n F} (e : ∀ i j y z, h i j y z = k i j y z) : h = k :=
  funext fun i => funext fun j => LinearMap.ext fun y => LinearMap.ext fun z => e i j y z

theorem turn_avg {q : ℍ[ℝ]} (hq : IsImUnit q) (h : Bil n F) : turn q (avg h) = avg h :=
  bil_ext fun i j y z => by
    rw [turn_apply, avg_apply, avg_apply]
    rcases hq with rfl | rfl | rfl <;>
    simp only [mul_assoc, qi_mul_qi, qj_mul_qj, qk_mul_qk, qi_mul_qj, qj_mul_qi, qj_mul_qk,
      qk_mul_qj, qk_mul_qi, qi_mul_qk, mul_neg, mul_one, map_neg, LinearMap.neg_apply, neg_neg] <;>
    abel

theorem swap_avg (h : Bil n F) : swap (avg h) = avg (swap h) := bil_ext fun _ _ _ _ => rfl

theorem inner_turn (h k : Bil n F) {q : ℍ[ℝ]} (hq : IsImUnit q) :
    ⟪vec (turn q h), vec (turn q k)⟫ = ⟪vec h, vec k⟫ := by
  rw [inner_vec, inner_vec]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have h1 : ∀ y, ∑ r, ⟪h i j y (qu r * q), k i j y (qu r * q)⟫ =
      ∑ r, ⟪h i j y (qu r), k i j y (qu r)⟫ := fun y =>
    sum_even (φ := fun z => ⟪h i j y z, k i j y z⟫)
      (fun z => by simp only [map_neg, inner_neg_neg]) hq
  have h2 := sum_even (φ := fun y => ∑ r, ⟪h i j y (qu r), k i j y (qu r)⟫)
    (fun y => by simp only [map_neg, LinearMap.neg_apply, inner_neg_neg]) hq
  refine Eq.trans (Finset.sum_congr rfl fun p _ => ?_) h2
  exact h1 (qu p * q)

theorem inner_swap (h k : Bil n F) : ⟪vec (swap h), vec (swap k)⟫ = ⟪vec h, vec k⟫ := by
  rw [inner_vec, inner_vec, Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => Finset.sum_comm

theorem inner_turn_avg (h k : Bil n F) {q : ℍ[ℝ]} (hq : IsImUnit q) :
    ⟪vec (turn q h), vec (avg k)⟫ = ⟪vec h, vec (avg k)⟫ := by
  have e := inner_turn h (avg k) hq
  rwa [turn_avg hq] at e

theorem vec_avg (h : Bil n F) :
    vec (avg h) = vec h + vec (turn qi h) + vec (turn qj h) + vec (turn qk h) := by
  simp only [avg, map_add]

theorem inner_avg_avg (h k : Bil n F) :
    ⟪vec (avg h), vec (avg k)⟫ = 4 * ⟪vec h, vec (avg k)⟫ := by
  rw [vec_avg h, inner_add_left, inner_add_left, inner_add_left,
    inner_turn_avg h k (q := qi) (Or.inl rfl), inner_turn_avg h k (q := qj) (Or.inr (Or.inl rfl)),
    inner_turn_avg h k (q := qk) (Or.inr (Or.inr rfl))]
  ring

theorem inner_avg_comm (h k : Bil n F) : ⟪vec (avg h), vec k⟫ = ⟪vec h, vec (avg k)⟫ := by
  have h1 := inner_avg_avg h k
  have h2 := inner_avg_avg k h
  have h3 := real_inner_comm (vec (avg h)) (vec (avg k))
  have h4 := real_inner_comm (vec (avg h)) (vec k)
  linarith

/-! ### The family `γ (a) B (b)` -/

/-- The family `γ (a) B (b)`. -/
def tens (γ : Fin n → ℍ[ℝ] →ₗ[ℝ] ℝ) (B : Fin n → ℍ[ℝ] →ₗ[ℝ] F) : Bil n F := fun i j =>
  (LinearMap.lsmul ℝ F).compl₁₂ (γ i) (B j)

variable (γ : Fin n → ℍ[ℝ] →ₗ[ℝ] ℝ) (B : Fin n → ℍ[ℝ] →ₗ[ℝ] F)

theorem tens_apply (i j : Fin n) (y z : ℍ[ℝ]) : tens γ B i j y z = γ i y • B j z := rfl

/-- The sum of the squares of the first derivatives. -/
def gradSq : ℝ := ∑ j, ∑ r, ‖B j (qu r)‖ ^ 2

/-- The square of the norm of a linear function. -/
def lengthSq : ℝ := ∑ i, ∑ p, γ i (qu p) ^ 2

theorem gradSq_nonneg : 0 ≤ gradSq B :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem lengthSq_nonneg : 0 ≤ lengthSq γ :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem inner_tens_self : ⟪vec (tens γ B), vec (tens γ B)⟫ = lengthSq γ * gradSq B := by
  rw [inner_vec, lengthSq, gradSq, ← sum_sum_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun r _ => ?_
  rw [tens_apply, real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
  ring

theorem inner_tens_turn {q : ℍ[ℝ]} (hq : IsImUnit q) :
    ⟪vec (tens γ B), vec (turn q (tens γ B))⟫ = 0 := by
  have h1 : ⟪vec (tens γ B), vec (turn q (tens γ B))⟫ =
      (∑ i, ∑ p, γ i (qu p) * γ i (qu p * q)) *
        ∑ j, ∑ r, ⟪B j (qu r), B j (qu r * q)⟫ := by
    rw [inner_vec, ← sum_sum_mul]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun r _ => ?_
    rw [turn_apply, tens_apply, tens_apply, real_inner_smul_left, real_inner_smul_right]
    ring
  rw [h1, Finset.sum_eq_zero fun i _ => sum_mul_turned (γ i) hq, zero_mul]

/-- The trace of `γ (a) B (b)`. -/
def pairing : F := ∑ i, ∑ p, γ i (qu p) • B i (qu p)

theorem inner_tens_swap : ⟪vec (tens γ B), vec (swap (tens γ B))⟫ = ‖pairing γ B‖ ^ 2 := by
  rw [inner_vec, ← real_inner_self_eq_norm_sq]
  exact sum_sum_inner (fun i p => γ i (qu p)) (fun i p => γ i (qu p)) (fun j r => B j (qu r))
    fun i p => B i (qu p)

theorem inner_tens_swap_turn {q : ℍ[ℝ]} (hq : IsImUnit q) :
    ⟪vec (tens γ B), vec (turn q (swap (tens γ B)))⟫ ≤ 0 := by
  have h1 : ∑ j, ∑ r, γ j (qu r * q) • B j (qu r) = -∑ i, ∑ p, γ i (qu p) • B i (qu p * q) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    exact eq_neg_of_add_eq_zero_right
      (sum_unit_skew ((LinearMap.lsmul ℝ F).compl₁₂ (γ j) (B j)) hq)
  have h2 : ⟪vec (tens γ B), vec (turn q (swap (tens γ B)))⟫ =
      ⟪∑ j, ∑ r, γ j (qu r * q) • B j (qu r), ∑ i, ∑ p, γ i (qu p) • B i (qu p * q)⟫ := by
    rw [inner_vec]
    exact sum_sum_inner (fun i p => γ i (qu p)) (fun j r => γ j (qu r * q))
      (fun j r => B j (qu r)) fun i p => B i (qu p * q)
  rw [h2, h1, inner_neg_left, real_inner_self_eq_norm_sq, neg_nonpos]
  exact sq_nonneg _

theorem norm_pairing_sq_le : ‖pairing γ B‖ ^ 2 ≤ lengthSq γ * gradSq B := by
  have h1 := real_inner_self_nonneg (x := vec (tens γ B) - vec (swap (tens γ B)))
  rw [inner_sub_left, inner_sub_right, inner_sub_right, inner_swap,
    real_inner_comm (vec (tens γ B)) (vec (swap (tens γ B))), inner_tens_swap,
    inner_tens_self] at h1
  linarith

theorem inner_tens_avg : ⟪vec (tens γ B), vec (avg (tens γ B))⟫ = lengthSq γ * gradSq B := by
  rw [vec_avg, inner_add_right, inner_add_right, inner_add_right, inner_tens_self,
    inner_tens_turn γ B (q := qi) (Or.inl rfl), inner_tens_turn γ B (q := qj) (Or.inr (Or.inl rfl)),
    inner_tens_turn γ B (q := qk) (Or.inr (Or.inr rfl)), add_zero, add_zero, add_zero]

theorem inner_tens_avg_swap :
    ⟪vec (tens γ B), vec (avg (swap (tens γ B)))⟫ ≤ ‖pairing γ B‖ ^ 2 := by
  rw [vec_avg, inner_add_right, inner_add_right, inner_add_right, inner_tens_swap]
  have h1 := inner_tens_swap_turn γ B (q := qi) (Or.inl rfl)
  have h2 := inner_tens_swap_turn γ B (q := qj) (Or.inr (Or.inl rfl))
  have h3 := inner_tens_swap_turn γ B (q := qk) (Or.inr (Or.inr rfl))
  linarith

/-! ### The part that changes under the rotations -/

/-- **The inner product with `h - h¹`.** -/
theorem inner_rest_sq_le (h : Bil n F) :
    ⟪(4 : ℝ) • vec h - vec (avg h), vec (tens γ B)⟫ ^ 2 ≤
      3 * ((4 * ⟪vec h, vec h⟫ - ⟪vec h, vec (avg h)⟫) * (lengthSq γ * gradSq B)) := by
  obtain ⟨T, hT⟩ : ∃ T, T = tens γ B := ⟨_, rfl⟩
  have t1 := inner_tens_self γ B
  have t2 := inner_tens_avg γ B
  rw [← hT] at t1 t2 ⊢
  have a1 := inner_avg_avg h T
  have a2 := inner_avg_comm h T
  have a3 := inner_avg_avg h h
  have a4 := inner_avg_avg T T
  have a5 := real_inner_comm (vec h) (vec (avg h))
  have a6 := real_inner_comm (vec T) (vec (avg T))
  have e1 : ⟪(4 : ℝ) • vec h - vec (avg h), (4 : ℝ) • vec T - vec (avg T)⟫ =
      4 * ⟪(4 : ℝ) • vec h - vec (avg h), vec T⟫ := by
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right]
    linarith
  have e2 : ⟪(4 : ℝ) • vec h - vec (avg h), (4 : ℝ) • vec h - vec (avg h)⟫ =
      4 * (4 * ⟪vec h, vec h⟫ - ⟪vec h, vec (avg h)⟫) := by
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right]
    linarith
  have e3 : ⟪(4 : ℝ) • vec T - vec (avg T), (4 : ℝ) • vec T - vec (avg T)⟫ =
      12 * (lengthSq γ * gradSq B) := by
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right]
    linarith
  have key := real_inner_mul_inner_self_le ((4 : ℝ) • vec h - vec (avg h))
    ((4 : ℝ) • vec T - vec (avg T))
  rw [e1, e2, e3] at key
  linarith

/-! ### The part that does not change -/

/-- The trace of a family. -/
def trace (h : Bil n F) : F := ∑ i, ∑ p, h i i (qu p) (qu p)

theorem trace_avg (h : Bil n F) : trace (avg h) = (4 : ℝ) • trace h := by
  have h1 : ∀ q, IsImUnit q → ∑ i, ∑ p, h i i (qu p * q) (qu p * q) = trace h := fun q hq =>
    Finset.sum_congr rfl fun i _ => sum_even (φ := fun y => h i i y y)
      (fun y => by simp only [map_neg, LinearMap.neg_apply, neg_neg]) hq
  have h2 : trace (avg h) = trace h + ∑ i, ∑ p, h i i (qu p * qi) (qu p * qi) +
      ∑ i, ∑ p, h i i (qu p * qj) (qu p * qj) + ∑ i, ∑ p, h i i (qu p * qk) (qu p * qk) := by
    simp only [trace, avg_apply, Finset.sum_add_distrib]
  rw [h2, h1 qi (Or.inl rfl), h1 qj (Or.inr (Or.inl rfl)), h1 qk (Or.inr (Or.inr rfl))]
  module

variable (n) in
/-- The family `⟪a, b⟫ m`, as a vector. -/
def diag (m : F) : Val n F :=
  WithLp.toLp 2 fun k => if k.1.1 = k.1.2 then (if k.2.1 = k.2.2 then m else 0) else 0

theorem inner_diag (v : Val n F) (m : F) :
    ⟪v, diag n m⟫ = ⟪∑ i, ∑ p, v ((i, i), (p, p)), m⟫ := by
  rw [inner_val, sum_inner]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [sum_inner, Finset.sum_eq_single i]
  · refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_eq_single p]
    · change ⟪_, if i = i then (if p = p then m else 0) else 0⟫ = _
      rw [ite_eq_left rfl, ite_eq_left rfl]
    · intro r _ hr
      change ⟪_, if i = i then (if p = r then m else 0) else 0⟫ = _
      rw [ite_eq_left rfl, ite_eq_right (Ne.symm hr), inner_zero_right]
    · intro hp
      exact absurd (Finset.mem_univ p) hp
  · intro j _ hj
    refine Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun r _ => ?_
    change ⟪_, if i = j then (if p = r then m else 0) else 0⟫ = _
    rw [ite_eq_right (Ne.symm hj), inner_zero_right]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

theorem inner_vec_diag (h : Bil n F) (m : F) : ⟪vec h, diag n m⟫ = ⟪trace h, m⟫ :=
  inner_diag _ _

theorem inner_diag_diag (m : F) : ⟪diag n m, diag n m⟫ = 4 * n * ‖m‖ ^ 2 := by
  have h1 : ∑ i : Fin n, ∑ p : Fin 4, diag n m ((i, i), (p, p)) = (4 * n : ℝ) • m := by
    have h2 : ∀ (i : Fin n) (p : Fin 4), diag n m ((i, i), (p, p)) = m := fun i p => by
      change (if i = i then (if p = p then m else 0) else 0) = m
      rw [ite_eq_left rfl, ite_eq_left rfl]
    simp only [h2, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    rw [smul_smul, ← Nat.cast_smul_eq_nsmul ℝ]
    congr 1
    push_cast
    ring
  rw [inner_diag, h1, real_inner_smul_left, real_inner_self_eq_norm_sq]

/-- **The inner product with `h¹`,** for a symmetric family with trace 0. -/
theorem inner_avg_sq_le (hn : 2 ≤ n) {h : Bil n F} (hs : swap h = h) (ht : trace h = 0) :
    n * ⟪vec (avg h), vec (tens γ B)⟫ ^ 2 ≤
      (n - 1) * (⟪vec h, vec (avg h)⟫ * (lengthSq γ * gradSq B)) := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  obtain ⟨T, hT⟩ : ∃ T, T = tens γ B := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m, m = pairing γ B := ⟨_, rfl⟩
  have t2 := inner_tens_avg γ B
  have t3 := inner_tens_avg_swap γ B
  have t4 := norm_pairing_sq_le γ B
  have t5 : trace T = m := by
    rw [hT, hm]
    rfl
  rw [← hT, ← hm] at t3
  rw [← hT] at t2 ⊢
  rw [← hm] at t4
  -- the symmetric part of the average of `T`
  obtain ⟨U, hU⟩ : ∃ U, U = vec (avg T) + vec (swap (avg T)) := ⟨_, rfl⟩
  have hs' : swap (avg h) = avg h := by rw [swap_avg, hs]
  have a1 : ⟪vec (avg h), U⟫ = 8 * ⟪vec (avg h), vec T⟫ := by
    have b1 := inner_swap (avg h) (avg T)
    rw [hs'] at b1
    rw [hU, inner_add_right, b1, inner_avg_avg, inner_avg_comm]
    ring
  have a2 : ⟪U, U⟫ ≤ 8 * (lengthSq γ * gradSq B) + 8 * ‖m‖ ^ 2 := by
    have b1 := inner_swap (avg T) (avg T)
    have b2 := inner_avg_avg T T
    have b3 := inner_avg_avg T (swap T)
    rw [← swap_avg] at b3 t3
    have b4 := real_inner_comm (vec (avg T)) (vec (swap (avg T)))
    rw [hU, inner_add_left, inner_add_right, inner_add_right]
    linarith
  have a3 : ⟪U, diag n m⟫ = 8 * ‖m‖ ^ 2 := by
    have b1 : trace (swap (avg T)) = trace (avg T) := rfl
    rw [hU, inner_add_left, inner_vec_diag, inner_vec_diag, b1, trace_avg, t5,
      real_inner_smul_left, real_inner_self_eq_norm_sq]
    ring
  have a4 : ⟪vec (avg h), diag n m⟫ = 0 := by
    rw [inner_vec_diag, trace_avg, ht, smul_zero, inner_zero_left]
  have a5 : ⟪vec (avg h), vec (avg h)⟫ = 4 * ⟪vec h, vec (avg h)⟫ := inner_avg_avg h h
  have a6 := inner_diag_diag (n := n) m
  -- its part with trace 0
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c * n = 2 := ⟨2 / n, div_mul_cancel₀ 2 hn0.ne'⟩
  have e1 : ⟪vec (avg h), U - c • diag n m⟫ = 8 * ⟪vec (avg h), vec T⟫ := by
    rw [inner_sub_right, real_inner_smul_right, a1, a4, mul_zero, sub_zero]
  have e2 : n * ⟪U - c • diag n m, U - c • diag n m⟫ ≤
      16 * (n - 1) * (lengthSq γ * gradSq B) := by
    have b1 := real_inner_comm U (diag n m)
    have b2 : ⟪U - c • diag n m, U - c • diag n m⟫ =
        ⟪U, U⟫ - 16 * c * ‖m‖ ^ 2 + c * (c * n) * 4 * ‖m‖ ^ 2 := by
      rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_smul_right,
        real_inner_smul_left, real_inner_smul_left, real_inner_smul_right, a6, b1, a3]
      ring
    have b3 : n * ⟪U - c • diag n m, U - c • diag n m⟫ = n * ⟪U, U⟫ - 16 * ‖m‖ ^ 2 := by
      rw [b2, hc]
      linear_combination (-8 * ‖m‖ ^ 2) * hc
    have b4 := mul_le_mul_of_nonneg_left a2 hn0.le
    have b5 := mul_le_mul_of_nonneg_left t4 (by linarith : (0 : ℝ) ≤ 8 * n - 16)
    rw [b3]
    linarith
  have key := real_inner_mul_inner_self_le (vec (avg h)) (U - c • diag n m)
  rw [e1, a5] at key
  have h0 : 0 ≤ ⟪vec h, vec (avg h)⟫ := by
    have b1 := real_inner_self_nonneg (x := vec (avg h))
    linarith
  have b1 := mul_le_mul_of_nonneg_left key hn0.le
  have b2 := mul_le_mul_of_nonneg_left e2 h0
  linarith

/-! ### The sums in the inequality -/

/-- The products of the values of `h` with those of the copy rotated by `q`. -/
def rotSelf (q : ℍ[ℝ]) (h : ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ] →ₗ[ℝ] F) : ℝ :=
  ∑ p, ∑ r, ⟪h (qu p) (qu r), h (qu p * q) (qu r * q)⟫

/-- The products of the values of the copy of `h` rotated by `q` with those of `B`. -/
def rotPair (q : ℍ[ℝ]) (h : ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ] →ₗ[ℝ] F) (B : ℍ[ℝ] →ₗ[ℝ] F) (p : Fin 4) : ℝ :=
  ∑ r, ⟪h (qu p * q) (qu r * q), B (qu r)⟫

/-- The sum of the products of the second derivatives with their copies rotated by `q`. -/
def hessProd (q : ℍ[ℝ]) (h : Bil n F) : ℝ := ∑ i, ∑ j, rotSelf q (h i j)

/-- The inner product of the first derivatives with the second derivatives, rotated by `q`, in the
direction `qu p` at the place `i`. -/
def slope (q : ℍ[ℝ]) (h : Bil n F) (B : Fin n → ℍ[ℝ] →ₗ[ℝ] F) (i : Fin n) (p : Fin 4) : ℝ :=
  ∑ j, rotPair q (h i j) (B j) p

theorem inner_toLp (u v : Fin n × Fin 4 → F) :
    ⟪(WithLp.toLp 2 u : PiLp 2 fun _ : Fin n × Fin 4 => F), WithLp.toLp 2 v⟫ =
      ∑ j, ∑ m, ⟪u (j, m), v (j, m)⟫ :=
  (PiLp.inner_apply _ _).trans (Fintype.sum_prod_type _)

theorem sum_inner_self (u : Fin n → Fin 4 → F) :
    ∑ j, ∑ m, ⟪u j m, u j m⟫ = ∑ j, ∑ m, ‖u j m‖ ^ 2 :=
  Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => real_inner_self_eq_norm_sq _

theorem hessProd_eq (q : ℍ[ℝ]) (h : Bil n F) : hessProd q h = ⟪vec h, vec (turn q h)⟫ := by
  rw [inner_vec]
  simp only [hessProd, rotSelf, turn_apply]

theorem turn_one (h : Bil n F) : turn 1 h = h :=
  bil_ext fun i j y z => by rw [turn_apply, mul_one, mul_one]

theorem sum_hessProd (h : Bil n F) :
    ⟪vec h, vec (avg h)⟫ = hessProd 1 h + (hessProd qi h + hessProd qj h + hessProd qk h) := by
  rw [vec_avg, inner_add_right, inner_add_right, inner_add_right, hessProd_eq, hessProd_eq,
    hessProd_eq, hessProd_eq, turn_one]
  ring

/-- The inner products of a family with `B`, as a linear function. -/
def slopeMap (h : Bil n F) : Fin n → ℍ[ℝ] →ₗ[ℝ] ℝ := fun i =>
  ∑ j, ∑ r, (innerSL ℝ (B j (qu r))).toLinearMap ∘ₗ (h i j).flip (qu r)

theorem slopeMap_apply (h : Bil n F) (i : Fin n) (y : ℍ[ℝ]) :
    slopeMap B h i y = ∑ j, ∑ r, ⟪h i j y (qu r), B j (qu r)⟫ := by
  simp only [slopeMap, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun r _ => ?_
  change ⟪B j (qu r), h i j y (qu r)⟫ = _
  exact real_inner_comm _ _

theorem slopeMap_turn (q : ℍ[ℝ]) (h : Bil n F) (i : Fin n) (p : Fin 4) :
    slopeMap B (turn q h) i (qu p) = slope q h B i p := slopeMap_apply _ _ _ _

theorem slopeMap_avg (h : Bil n F) (i : Fin n) (p : Fin 4) : slopeMap B (avg h) i (qu p) =
    slope 1 h B i p + (slope qi h B i p + slope qj h B i p + slope qk h B i p) := by
  rw [← slopeMap_turn, ← slopeMap_turn, ← slopeMap_turn, ← slopeMap_turn, turn_one]
  simp only [slopeMap_apply, avg_apply, turn_apply, inner_add_left, Finset.sum_add_distrib]
  ring

theorem slopeMap_rest (h : Bil n F) (i : Fin n) (p : Fin 4) :
    slopeMap B ((4 : ℝ) • h - avg h) i (qu p) =
      3 * slope 1 h B i p - (slope qi h B i p + slope qj h B i p + slope qk h B i p) := by
  have h1 : slopeMap B ((4 : ℝ) • h - avg h) i (qu p) =
      4 * slopeMap B h i (qu p) - slopeMap B (avg h) i (qu p) := by
    simp only [slopeMap_apply, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun r _ => ?_
    change ⟪(4 : ℝ) • h i j (qu p) (qu r) - avg h i j (qu p) (qu r), B j (qu r)⟫ = _
    rw [inner_sub_left, real_inner_smul_left]
  have h2 : slopeMap B h i (qu p) = slope 1 h B i p := by rw [← slopeMap_turn, turn_one]
  rw [h1, h2, slopeMap_avg]
  ring

/-- The inner product with `γ (a) B (b)`, if `γ` is given by the family itself. -/
theorem inner_tens_slopeMap (h : Bil n F) :
    ⟪vec h, vec (tens (slopeMap B h) B)⟫ = lengthSq (slopeMap B h) := by
  rw [inner_vec]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [sq]
  conv_rhs => rw [slopeMap_apply B h i (qu p), Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [tens_apply, real_inner_smul_right, slopeMap_apply]
  ring

theorem le_of_sq_le {c x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : c * x ^ 2 ≤ y * x) :
    c * x ≤ y := by
  rcases hx.eq_or_lt with h0 | h0
  · rw [← h0, mul_zero]
    exact hy
  · have h1 : c * x * x ≤ y * x := by linarith [sq x, mul_assoc c x x]
    exact le_of_mul_le_mul_right h1 h0

theorem sum_slope_sq_le (h : Bil n F) :
    ∑ i, ∑ p, slope 1 h B i p ^ 2 ≤ hessProd 1 h * gradSq B := by
  have h1 : ∑ i, ∑ p, slope 1 h B i p ^ 2 = lengthSq (slopeMap B h) := by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun p _ => ?_
    rw [← slopeMap_turn, turn_one]
  have h2 := real_inner_mul_inner_self_le (vec h) (vec (tens (slopeMap B h) B))
  have h3 : hessProd 1 h = ⟪vec h, vec h⟫ := by rw [hessProd_eq, turn_one]
  rw [inner_tens_slopeMap, inner_tens_self, ← h3] at h2
  have h4 : 0 ≤ hessProd 1 h := by
    rw [h3]
    exact real_inner_self_nonneg
  have h5 := le_of_sq_le (c := 1) (lengthSq_nonneg (slopeMap B h))
    (mul_nonneg h4 (gradSq_nonneg B)) (by linarith)
  rwa [one_mul, ← h1] at h5

theorem sum_slope_avg_sq_le (hn : 2 ≤ n) {h : Bil n F} (hs : swap h = h) (ht : trace h = 0) :
    n * ∑ i, ∑ p, (slope 1 h B i p +
      (slope qi h B i p + slope qj h B i p + slope qk h B i p)) ^ 2 ≤
        (n - 1) * (⟪vec h, vec (avg h)⟫ * gradSq B) := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 := inner_avg_sq_le (slopeMap B (avg h)) B hn hs ht
  rw [inner_tens_slopeMap] at h1
  have h2 : ∑ i, ∑ p, (slope 1 h B i p +
      (slope qi h B i p + slope qj h B i p + slope qk h B i p)) ^ 2 =
        lengthSq (slopeMap B (avg h)) := by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun p _ => ?_
    rw [slopeMap_avg]
  have h3 : 0 ≤ ⟪vec h, vec (avg h)⟫ := by
    have b1 := real_inner_self_nonneg (x := vec (avg h))
    have b2 := inner_avg_avg h h
    linarith
  rw [h2]
  exact le_of_sq_le (lengthSq_nonneg _)
    (mul_nonneg (by linarith) (mul_nonneg h3 (gradSq_nonneg B))) (by linarith)

theorem sum_slope_rest_sq_le (h : Bil n F) :
    ∑ i, ∑ p, (3 * slope 1 h B i p -
      (slope qi h B i p + slope qj h B i p + slope qk h B i p)) ^ 2 ≤
        3 * ((4 * hessProd 1 h - ⟪vec h, vec (avg h)⟫) * gradSq B) := by
  obtain ⟨γ, hγ⟩ : ∃ γ, γ = slopeMap B ((4 : ℝ) • h - avg h) := ⟨_, rfl⟩
  have h1 := inner_rest_sq_le γ B h
  have e : (4 : ℝ) • vec h - vec (avg h) = vec ((4 : ℝ) • h - avg h) := by
    rw [map_sub, map_smul]
  have h2 := inner_tens_slopeMap B ((4 : ℝ) • h - avg h)
  rw [← hγ] at h2
  have h3 : ∑ i, ∑ p, (3 * slope 1 h B i p -
      (slope qi h B i p + slope qj h B i p + slope qk h B i p)) ^ 2 = lengthSq γ := by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun p _ => ?_
    rw [hγ, slopeMap_rest]
  have h4 : hessProd 1 h = ⟪vec h, vec h⟫ := by rw [hessProd_eq, turn_one]
  have h5 : 0 ≤ 4 * ⟪vec h, vec h⟫ - ⟪vec h, vec (avg h)⟫ := by
    have b1 := real_inner_self_nonneg (x := (4 : ℝ) • vec h - vec (avg h))
    have b2 := inner_avg_avg h h
    have b3 := real_inner_comm (vec h) (vec (avg h))
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right] at b1
    linarith
  rw [e, h2] at h1
  rw [h3, h4]
  have h6 := le_of_sq_le (c := 1) (lengthSq_nonneg γ)
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) (mul_nonneg h5 (gradSq_nonneg B))) (by linarith)
  rwa [one_mul] at h6

/-! ### The inequality -/

theorem exists_quadratic {P Q t : ℝ} (hP : 0 < P) (hQ : 0 < Q) (h : t ^ 2 < 4 * P * Q) :
    ∃ θ : ℝ, 0 ≤ θ ∧ θ < 1 ∧ ∀ u w : ℝ, 0 ≤ θ * (P * u ^ 2 + Q * w ^ 2) + t * (u * w) := by
  have hPQ : 0 < 4 * P * Q := by positivity
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = t ^ 2 / (4 * P * Q) := ⟨_, rfl⟩
  have h1 : ρ * (4 * P * Q) = t ^ 2 := by rw [hρ, div_mul_cancel₀ _ hPQ.ne']
  have h2 : 0 ≤ ρ := by
    rw [hρ]
    positivity
  have h3 : ρ < 1 := by
    rw [hρ, div_lt_one hPQ]
    exact h
  refine ⟨(1 + ρ) / 2, by linarith, by linarith, fun u w => ?_⟩
  have h4 : 0 < 4 * ((1 + ρ) / 2) * P := by positivity
  have h5 : 0 ≤ (1 - ρ) ^ 2 * (P * Q) * w ^ 2 := by positivity
  have h6 : 4 * ((1 + ρ) / 2) * P * ((1 + ρ) / 2 * (P * u ^ 2 + Q * w ^ 2) + t * (u * w)) =
      ((1 + ρ) * P * u + t * w) ^ 2 + (1 - ρ) ^ 2 * (P * Q) * w ^ 2 := by
    linear_combination w ^ 2 * h1
  have h7 : 0 ≤ 4 * ((1 + ρ) / 2) * P *
      ((1 + ρ) / 2 * (P * u ^ 2 + Q * w ^ 2) + t * (u * w)) := by
    rw [h6]
    exact add_nonneg (sq_nonneg _) h5
  exact nonneg_of_mul_nonneg_right h7 h4

/-- **The inequality with the weight, at one point.** -/
theorem exists_weighted_le (hn : 2 ≤ n) {s : ℝ} (hs0 : 0 ≤ s)
    (hs : ((n + 2) * s) ^ 2 < 4 * (n + 1) * ((4 * n - 1) * s + 4 * n)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (h : Bil n F) (B : Fin n → ℍ[ℝ] →ₗ[ℝ] F), swap h = h → trace h = 0 →
      δ * (hessProd 1 h * gradSq B) ≤
        gradSq B * (3 * n * hessProd 1 h +
          (n + 2) * (hessProd qi h + hessProd qj h + hessProd qk h)) +
        s * (3 * n * ∑ i, ∑ p, slope 1 h B i p ^ 2 + (n + 2) * ∑ i, ∑ p, slope 1 h B i p *
          (slope qi h B i p + slope qj h B i p + slope qk h B i p)) := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn1 : (0 : ℝ) < n - 1 := by linarith
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ * (n - 1) = n := ⟨n / (n - 1), div_mul_cancel₀ _ hn1.ne'⟩
  have hκ0 : 0 < κ := by
    by_contra hc
    have := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hc) hn1.le
    linarith
  obtain ⟨θ, hθ0, hθ1, hθ⟩ := exists_quadratic (P := 6 * (n + 1) * (4 * κ + s))
    (Q := 2 * (n - 1) * (4 / 3 + s)) (t := s * (8 * n + 4)) (by positivity)
    (mul_pos (mul_pos two_pos hn1) (by positivity)) (by
      have e : 4 * (6 * ((n : ℝ) + 1) * (4 * κ + s)) * (2 * (n - 1) * (4 / 3 + s)) =
          48 * (n + 1) * (4 * n + (n - 1) * s) * (4 / 3 + s) := by
        linear_combination (192 * ((n : ℝ) + 1) * (4 / 3 + s)) * hκ
      rw [e]
      linarith)
  refine ⟨2 * (n - 1) * (1 - θ), mul_pos (by linarith) (by linarith), fun h B hsw htr => ?_⟩
  have h1 := sum_slope_avg_sq_le B hn hsw htr
  have h2 := sum_slope_rest_sq_le B h
  have h3 := sum_hessProd h
  obtain ⟨x, hx⟩ : ∃ x : Fin n → Fin 4 → ℝ, ∀ i p, slope 1 h B i p = x i p := ⟨_, fun _ _ => rfl⟩
  obtain ⟨y, hy⟩ : ∃ y : Fin n → Fin 4 → ℝ, ∀ i p,
      slope qi h B i p + slope qj h B i p + slope qk h B i p = y i p := ⟨_, fun _ _ => rfl⟩
  simp only [hx, hy] at h1 h2 ⊢
  have h4 : 0 ≤ ∑ i, ∑ p, (θ * (6 * (n + 1) * (4 * κ + s) * (x i p + y i p) ^ 2 +
      2 * (n - 1) * (4 / 3 + s) * (3 * x i p - y i p) ^ 2) +
        s * (8 * n + 4) * ((x i p + y i p) * (3 * x i p - y i p))) :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun p _ => hθ _ _
  have h5 : ∑ i, ∑ p, (θ * (6 * (n + 1) * (4 * κ + s) * (x i p + y i p) ^ 2 +
      2 * (n - 1) * (4 / 3 + s) * (3 * x i p - y i p) ^ 2) +
        s * (8 * n + 4) * ((x i p + y i p) * (3 * x i p - y i p))) =
      θ * (6 * (n + 1) * (4 * κ + s) * ∑ i, ∑ p, (x i p + y i p) ^ 2 +
        2 * (n - 1) * (4 / 3 + s) * ∑ i, ∑ p, (3 * x i p - y i p) ^ 2) +
      s * (16 * (3 * n * ∑ i, ∑ p, x i p ^ 2 + (n + 2) * ∑ i, ∑ p, x i p * y i p) -
        6 * (n + 1) * ∑ i, ∑ p, (x i p + y i p) ^ 2 -
        2 * (n - 1) * ∑ i, ∑ p, (3 * x i p - y i p) ^ 2) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun p _ => ?_
    ring
  have h6 : 0 ≤ ∑ i, ∑ p, (x i p + y i p) ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h7 : 0 ≤ ∑ i, ∑ p, (3 * x i p - y i p) ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [h5] at h4
  rw [h3] at h1 h2
  generalize ∑ i, ∑ p, (x i p + y i p) ^ 2 = U at h1 h4 h6
  generalize ∑ i, ∑ p, (3 * x i p - y i p) ^ 2 = W at h2 h4 h7
  generalize ∑ i, ∑ p, x i p ^ 2 = X at h4 ⊢
  generalize ∑ i, ∑ p, x i p * y i p = M at h4 ⊢
  generalize gradSq B = S at h1 h2 ⊢
  generalize hessProd 1 h = N at h1 h2 ⊢
  generalize hessProd qi h + hessProd qj h + hessProd qk h = N' at h1 h2 ⊢
  -- `a` and `b` are the squares of the two parts of `h`, up to a factor
  obtain ⟨a, ha⟩ : ∃ a, a = (N + N') * S := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = (4 * N - (N + N')) * S := ⟨_, rfl⟩
  rw [← ha] at h1
  rw [← hb] at h2
  have hU : κ * U ≤ a := by
    have c1 : (n - 1) * (κ * U) ≤ (n - 1) * a := by
      have c2 : (n - 1) * (κ * U) = n * U := by rw [← mul_assoc, mul_comm ((n : ℝ) - 1) κ, hκ]
      rw [c2]
      exact h1
    exact le_of_mul_le_mul_left c1 hn1
  have hb0 : 0 ≤ b := by linarith
  have ha0 : 0 ≤ a := (mul_nonneg hκ0.le h6).trans hU
  have e1 : N * S = (a + b) / 4 := by
    rw [ha, hb]
    ring
  have e2 : S * (3 * n * N + (n + 2) * N') = (6 * (n + 1) * a + 2 * (n - 1) * b) / 4 := by
    rw [ha, hb]
    ring
  rw [e1, e2]
  -- the two bounds in the quadratic form
  have c1 : θ * (6 * (n + 1) * (4 * κ + s) * U + 2 * (n - 1) * (4 / 3 + s) * W) ≤
      θ * (24 * (n + 1) * a + 8 * (n - 1) * b) + θ * (s * (6 * (n + 1) * U + 2 * (n - 1) * W)) := by
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ hθ0
    have d1 := mul_le_mul_of_nonneg_left hU (by positivity : (0 : ℝ) ≤ 24 * (n + 1))
    have d2 := mul_le_mul_of_nonneg_left h2 (by linarith : (0 : ℝ) ≤ 8 / 3 * (n - 1))
    linarith
  have c2 : 0 ≤ (1 - θ) * (s * (6 * (n + 1) * U + 2 * (n - 1) * W)) :=
    mul_nonneg (by linarith) (mul_nonneg hs0 (add_nonneg (mul_nonneg (by positivity) h6)
      (mul_nonneg (by linarith) h7)))
  have c3 : 0 ≤ (1 - θ) * ((16 * n + 32) * a) :=
    mul_nonneg (by linarith) (mul_nonneg (by positivity) ha0)
  linarith

end HyperbolicLatticeCouplings.Lib.Taut.Lr
