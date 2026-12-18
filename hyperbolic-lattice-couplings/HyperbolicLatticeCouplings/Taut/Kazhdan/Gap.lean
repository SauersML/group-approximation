/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.Quaternion
public import Mathlib.Tactic.Module

/-!
# The gap `8 n` of quaternionic hyperbolic space, as an identity

Let `X u`, for `u` in `ℍ ^ n`, be skew operators with the brackets of the part `𝔭` of the Lie
algebra of `Sp(n,1)`, and let `β` be a vector that is killed by all brackets `[X u, X v]`. With
`Δ = ∑ (X a) ^ 2`, the sum over a real orthonormal basis of `ℍ ^ n`,

  `8 n * ∑ ‖X a β‖ ^ 2 ≤ ‖Δ β‖ ^ 2`   if `2 ≤ n`.

The second derivatives `h a b = X a (X b β)` are symmetric in `a` and `b`. For a unit quaternion `q`
the sum of `⟪h a b, h (a q) (b q)⟫` is found by moving one operator to the other side. It is
`‖Δ β‖ ^ 2 + (4 n + 8) D` for `q = 1` and `- 4 n D` for `q = i, j, k`, where
`D = ∑ ‖X a β‖ ^ 2`. The sum of the four is a sum of squares, and by the inequality of Cauchy and
Schwarz it is at least `‖Δ β‖ ^ 2 / n`.

The number `8 n` follows from B. Kostant's list of the spherical unitary representations of
`Sp(n,1)` (see K. Corlette, Invent. Math. 102 (1990), p. 531). Identities of this kind, from a
parallel tensor that is orthogonal to the curvature, are due to K. Corlette (Ann. of Math. 135
(1992)) and, in general, to N. Mok, Y.-T. Siu and S.-K. Yeung (Invent. Math. 113 (1993), Theorem 3).
N. Mok (Harmonic forms with values in locally constant Hilbert bundles, 1995) and P. Pansu (Bull.
Soc. Math. France 126 (1998), Lemma 4 and Corollary 6) deduced property (T) from them.
-/

set_option autoImplicit false

@[expose] public section

open scoped Quaternion

noncomputable section

namespace HyperbolicLatticeCouplings.Lib.Taut.Kazhdan

/-! ### The units `1, i, j, k` -/

/-- The quaternion `i`. -/
def qi : ℍ[ℝ] := ⟨0, 1, 0, 0⟩

/-- The quaternion `j`. -/
def qj : ℍ[ℝ] := ⟨0, 0, 1, 0⟩

/-- The quaternion `k`. -/
def qk : ℍ[ℝ] := ⟨0, 0, 0, 1⟩

@[simp] theorem re_qi : qi.re = 0 := rfl
@[simp] theorem imI_qi : qi.imI = 1 := rfl
@[simp] theorem imJ_qi : qi.imJ = 0 := rfl
@[simp] theorem imK_qi : qi.imK = 0 := rfl
@[simp] theorem re_qj : qj.re = 0 := rfl
@[simp] theorem imI_qj : qj.imI = 0 := rfl
@[simp] theorem imJ_qj : qj.imJ = 1 := rfl
@[simp] theorem imK_qj : qj.imK = 0 := rfl
@[simp] theorem re_qk : qk.re = 0 := rfl
@[simp] theorem imI_qk : qk.imI = 0 := rfl
@[simp] theorem imJ_qk : qk.imJ = 0 := rfl
@[simp] theorem imK_qk : qk.imK = 1 := rfl

theorem qi_mul_qi : qi * qi = -1 := by ext <;> simp
theorem qj_mul_qj : qj * qj = -1 := by ext <;> simp
theorem qk_mul_qk : qk * qk = -1 := by ext <;> simp
theorem qi_mul_qj : qi * qj = qk := by ext <;> simp
theorem qj_mul_qi : qj * qi = -qk := by ext <;> simp
theorem qj_mul_qk : qj * qk = qi := by ext <;> simp
theorem qk_mul_qj : qk * qj = -qi := by ext <;> simp
theorem qk_mul_qi : qk * qi = qj := by ext <;> simp
theorem qi_mul_qk : qi * qk = -qj := by ext <;> simp

/-- The units `1, i, j, k`, a real orthonormal basis of the quaternions. -/
def qu : Fin 4 → ℍ[ℝ] := ![1, qi, qj, qk]

@[simp] theorem qu_zero : qu 0 = 1 := rfl
@[simp] theorem qu_one : qu 1 = qi := rfl
@[simp] theorem qu_two : qu 2 = qj := rfl
@[simp] theorem qu_three : qu 3 = qk := rfl

/-- `q` is one of `i, j, k`. -/
def IsImUnit (q : ℍ[ℝ]) : Prop := q = qi ∨ q = qj ∨ q = qk

theorem IsImUnit.mul_self {q : ℍ[ℝ]} (hq : IsImUnit q) : q * q = -1 := by
  rcases hq with rfl | rfl | rfl
  exacts [qi_mul_qi, qj_mul_qj, qk_mul_qk]

theorem sum_mul_mul (y : ℍ[ℝ]) : ∑ p, qu p * y * qu p = (-2 : ℝ) • star y := by
  rw [Fin.sum_univ_four]
  ext <;> simp <;> ring

theorem sum_mul_star_mul (r : ℍ[ℝ]) : ∑ p, r * star (qu p) * qu p = (4 : ℝ) • r := by
  rw [Fin.sum_univ_four]
  ext <;> simp <;> ring

theorem sum_mul_sub (r : ℍ[ℝ]) :
    ∑ p, qu p * (star (qu p) * r - star r * qu p) = (6 : ℝ) • r := by
  rw [Fin.sum_univ_four]
  ext <;> simp <;> ring

theorem sum_mul_star_unit {q : ℍ[ℝ]} (hq : IsImUnit q) (t : ℍ[ℝ]) :
    ∑ p, qu p * star (qu p * q) * t = 0 := by
  rw [Fin.sum_univ_four]
  rcases hq with rfl | rfl | rfl <;> ext <;> simp

theorem sum_unit_mul_star {q : ℍ[ℝ]} (hq : IsImUnit q) (t : ℍ[ℝ]) :
    ∑ p, qu p * q * star (qu p) * t = 0 := by
  rw [Fin.sum_univ_four]
  rcases hq with rfl | rfl | rfl <;> ext <;> simp

theorem sum_unit_sub {q : ℍ[ℝ]} (hq : IsImUnit q) (t : ℍ[ℝ]) :
    ∑ p, t * (star (qu p) * (qu p * q) - star (qu p * q) * qu p) = (8 : ℝ) • (t * q) := by
  rw [Fin.sum_univ_four]
  rcases hq with rfl | rfl | rfl <;> ext <;> simp <;> ring

section Bilinear

variable {G : Type*} [AddCommGroup G] [Module ℝ G]

/-- Multiplication of the basis by `i`, `j` or `k` from the right is skew. -/
theorem sum_unit_skew (f : ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ] →ₗ[ℝ] G) {q : ℍ[ℝ]} (hq : IsImUnit q) :
    ∑ p, f (qu p) (qu p * q) + ∑ p, f (qu p * q) (qu p) = 0 := by
  rw [Fin.sum_univ_four, Fin.sum_univ_four]
  rcases hq with rfl | rfl | rfl <;>
  simp only [qu_zero, qu_one, qu_two, qu_three, one_mul, qi_mul_qi, qj_mul_qj, qk_mul_qk,
    qi_mul_qj, qj_mul_qi, qj_mul_qk, qk_mul_qj, qk_mul_qi, qi_mul_qk, map_neg,
    LinearMap.neg_apply] <;>
  abel

end Bilinear

section Squares

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The sum over `1, i, j, k` of the products of a bilinear map with its rotated copies is a sum of
four squares. -/
theorem sum_rotated (h : ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ] →ₗ[ℝ] F) :
    ∑ r, ∑ p, inner ℝ (h (qu p) (qu r)) (h (qu p * 1) (qu r * 1)) +
      ∑ r, ∑ p, inner ℝ (h (qu p) (qu r)) (h (qu p * qi) (qu r * qi)) +
      ∑ r, ∑ p, inner ℝ (h (qu p) (qu r)) (h (qu p * qj) (qu r * qj)) +
      ∑ r, ∑ p, inner ℝ (h (qu p) (qu r)) (h (qu p * qk) (qu r * qk)) =
    ‖h 1 1 + h qi qi + h qj qj + h qk qk‖ ^ 2 + ‖h 1 qi - h qi 1 + h qj qk - h qk qj‖ ^ 2 +
      ‖h 1 qj - h qi qk - h qj 1 + h qk qi‖ ^ 2 +
      ‖h 1 qk + h qi qj - h qj qi - h qk 1‖ ^ 2 := by
  simp only [← real_inner_self_eq_norm_sq, Fin.sum_univ_four, qu_zero, qu_one, qu_two, qu_three,
    one_mul, mul_one, qi_mul_qi, qj_mul_qj, qk_mul_qk, qi_mul_qj, qj_mul_qi, qj_mul_qk, qk_mul_qj,
    qk_mul_qi, qi_mul_qk, map_neg, LinearMap.neg_apply, inner_add_left, inner_add_right,
    inner_sub_left, inner_sub_right, inner_neg_right, neg_neg]
  ring

end Squares

/-! ### The operators -/

variable {n : ℕ} {A F : Type*} [AddCommGroup A] [Module ℝ A] [NormedAddCommGroup F]
  [InnerProductSpace ℝ F]

/-- Skew operators `X i y`, for the vector of `ℍ ^ n` with `y` at the place `i`, with the brackets
of the Lie algebra of `Sp(n,1)`, and a vector `β` that is killed by the brackets of two of them. The
inner product is that of the images under `T`. -/
structure IsGapData (X : Fin n → ℍ[ℝ] →ₗ[ℝ] A →ₗ[ℝ] A) (T : A →ₗ[ℝ] F) (β : A) : Prop where
  skew : ∀ i y φ ψ, inner ℝ (T (X i y φ)) (T ψ) = -inner ℝ (T φ) (T (X i y ψ))
  symm : ∀ i j y z, X i y (X j z β) = X j z (X i y β)
  third : ∀ i j k y z t, X i y (X j z (X k t β)) - X j z (X i y (X k t β)) =
    (if j = k then X i (y * star z * t) β else 0) - (if i = k then X j (z * star y * t) β else 0) -
      (if i = j then X k (t * (star y * z - star z * y)) β else 0)

/-- The Laplacian of `β`. -/
def lap (X : Fin n → ℍ[ℝ] →ₗ[ℝ] A →ₗ[ℝ] A) (β : A) : A :=
  ∑ i, ∑ p, X i (qu p) (X i (qu p) β)

variable {X : Fin n → ℍ[ℝ] →ₗ[ℝ] A →ₗ[ℝ] A} {T : A →ₗ[ℝ] F} {β : A}

theorem sum_apply_eq (i : Fin n) (a : Fin 4 → ℍ[ℝ]) :
    ∑ p, X i (a p) β = X i (∑ p, a p) β := by
  rw [map_sum, LinearMap.sum_apply]

namespace IsGapData

variable (hX : IsGapData X T β)
include hX

/-- Two derivatives in the directions `a` and `a q`, summed over `a` in one quaternionic line. -/
theorem sum_unit (i j : Fin n) (r : ℍ[ℝ]) {q : ℍ[ℝ]} (hq : IsImUnit q) :
    ∑ p, X i (qu p) (X i (qu p * q) (X j (r * q) β)) = (4 : ℝ) • X j r β := by
  have h1 := sum_unit_skew (LinearMap.mk₂ ℝ (fun y z => X i y (X i z (X j (r * q) β)))
    (fun y y' z => by simp) (fun c y z => by simp) (fun y z z' => by simp)
    (fun c y z => by simp)) hq
  simp only [LinearMap.mk₂_apply] at h1
  have h2 : ∑ p, (X i (qu p) (X i (qu p * q) (X j (r * q) β)) -
      X i (qu p * q) (X i (qu p) (X j (r * q) β))) = (8 : ℝ) • X j r β := by
    have h3 : ∀ p, X i (qu p) (X i (qu p * q) (X j (r * q) β)) -
        X i (qu p * q) (X i (qu p) (X j (r * q) β)) =
        (if i = j then X i (qu p * star (qu p * q) * (r * q)) β else 0) -
          (if i = j then X i (qu p * q * star (qu p) * (r * q)) β else 0) -
          X j (r * q * (star (qu p) * (qu p * q) - star (qu p * q) * qu p)) β := fun p => by
      rw [hX.third, ite_eq_left (rfl : i = i)]
    rw [Finset.sum_congr rfl fun p _ => h3 p, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
      sum_apply_eq, sum_unit_sub hq, mul_assoc, hq.mul_self]
    have h4 : ∑ p, (if i = j then X i (qu p * star (qu p * q) * (r * q)) β else 0) = 0 := by
      split_ifs
      · rw [sum_apply_eq, sum_mul_star_unit hq, map_zero, LinearMap.zero_apply]
      · exact Finset.sum_const_zero
    have h5 : ∑ p, (if i = j then X i (qu p * q * star (qu p) * (r * q)) β else 0) = 0 := by
      split_ifs
      · rw [sum_apply_eq, sum_unit_mul_star hq, map_zero, LinearMap.zero_apply]
      · exact Finset.sum_const_zero
    rw [h4, h5, mul_neg, mul_one, map_smul, map_neg, LinearMap.smul_apply, LinearMap.neg_apply]
    module
  rw [Finset.sum_sub_distrib, sub_eq_add_neg, ← eq_neg_of_add_eq_zero_left h1] at h2
  have h6 : (2 : ℝ) • ∑ p, X i (qu p) (X i (qu p * q) (X j (r * q) β)) =
      (2 : ℝ) • ((4 : ℝ) • X j r β) := by
    rw [two_smul, h2, smul_smul]
    norm_num
  exact smul_right_injective A (two_ne_zero : (2 : ℝ) ≠ 0) h6

/-- The square of the derivatives in one quaternionic line, moved past one derivative. -/
theorem sum_one (i j : Fin n) (r : ℍ[ℝ]) :
    ∑ p, X i (qu p) (X i (qu p) (X j r β)) =
      ∑ p, X j r (X i (qu p) (X i (qu p) β)) - (if i = j then (8 : ℝ) • X j r β else 0) -
        (4 : ℝ) • X j r β := by
  have h1 : ∀ p, X i (qu p) (X i (qu p) (X j r β)) = X j r (X i (qu p) (X i (qu p) β)) +
      ((if j = i then X i (qu p * star r * qu p) β else 0) - X j (r * star (qu p) * qu p) β -
        (if i = j then X i (qu p * (star (qu p) * r - star r * qu p)) β else 0)) := fun p => by
    rw [hX.symm i j (qu p) r, ← sub_eq_iff_eq_add', hX.third, ite_eq_left (rfl : i = i)]
  rw [Finset.sum_congr rfl fun p _ => h1 p, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_sub_distrib, sum_apply_eq, sum_mul_star_mul, map_smul, LinearMap.smul_apply]
  by_cases hij : i = j
  · subst hij
    simp only [if_true]
    rw [sum_apply_eq, sum_apply_eq, sum_mul_mul, sum_mul_sub, star_star, map_smul, map_smul,
      LinearMap.smul_apply, LinearMap.smul_apply]
    module
  · simp only [ite_eq_right hij, ite_eq_right (Ne.symm hij), Finset.sum_const_zero]
    module

/-- The square of the first derivatives. -/
theorem sum_sum_unit (j : Fin n) (r : ℍ[ℝ]) {q : ℍ[ℝ]} (hq : IsImUnit q) :
    ∑ i, ∑ p, X i (qu p) (X i (qu p * q) (X j (r * q) β)) = (4 * n : ℝ) • X j r β := by
  rw [Finset.sum_congr rfl fun i _ => hX.sum_unit i j r hq, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_comm]

theorem sum_sum_one (j : Fin n) (r : ℍ[ℝ]) :
    ∑ i, ∑ p, X i (qu p) (X i (qu p) (X j r β)) =
      X j r (lap X β) - (4 * n + 8 : ℝ) • X j r β := by
  rw [Finset.sum_congr rfl fun i _ => hX.sum_one i j r, Finset.sum_sub_distrib,
    Finset.sum_sub_distrib, Finset.sum_ite_eq' Finset.univ j, ite_eq_left (Finset.mem_univ j),
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, lap, map_sum]
  simp only [map_sum]
  module

/-- The sum of the products of the second derivatives with their copies rotated by `q`. -/
theorem sum_products (q : ℍ[ℝ]) :
    ∑ j, ∑ r, ∑ i, ∑ p, inner ℝ (T (X i (qu p) (X j (qu r) β)))
      (T (X i (qu p * q) (X j (qu r * q) β))) =
    -∑ j, ∑ r, inner ℝ (T (X j (qu r) β))
      (T (∑ i, ∑ p, X i (qu p) (X i (qu p * q) (X j (qu r * q) β)))) := by
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [map_sum, inner_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_sum, inner_sum, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun p _ => hX.skew i (qu p) _ _

theorem products_unit {q : ℍ[ℝ]} (hq : IsImUnit q) :
    ∑ j, ∑ r, ∑ i, ∑ p, inner ℝ (T (X i (qu p) (X j (qu r) β)))
      (T (X i (qu p * q) (X j (qu r * q) β))) =
    -(4 * n) * ∑ j, ∑ r, ‖T (X j (qu r) β)‖ ^ 2 := by
  rw [hX.sum_products, neg_mul, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [hX.sum_sum_unit j (qu r) hq, map_smul, inner_smul_right, real_inner_self_eq_norm_sq]

theorem products_one :
    ∑ j, ∑ r, ∑ i, ∑ p, inner ℝ (T (X i (qu p) (X j (qu r) β)))
      (T (X i (qu p * 1) (X j (qu r * 1) β))) =
    ‖T (lap X β)‖ ^ 2 + (4 * n + 8) * ∑ j, ∑ r, ‖T (X j (qu r) β)‖ ^ 2 := by
  have h1 : ∀ j r, inner ℝ (T (X j (qu r) β))
      (T (∑ i, ∑ p, X i (qu p) (X i (qu p * 1) (X j (qu r * 1) β)))) =
      -inner ℝ (T (X j (qu r) (X j (qu r) β))) (T (lap X β)) -
        (4 * n + 8) * ‖T (X j (qu r) β)‖ ^ 2 := fun j r => by
    simp only [mul_one]
    rw [hX.sum_sum_one, map_sub, map_smul, inner_sub_right, inner_smul_right,
      real_inner_self_eq_norm_sq, hX.skew j (qu r) (X j (qu r) β) (lap X β), neg_neg]
  have h2 : ∑ j, ∑ r, inner ℝ (T (X j (qu r) (X j (qu r) β))) (T (lap X β)) =
      ‖T (lap X β)‖ ^ 2 := by
    have h3 : ∑ j, ∑ r, T (X j (qu r) (X j (qu r) β)) = T (lap X β) := by
      simp only [lap, map_sum]
    rw [← real_inner_self_eq_norm_sq]
    refine Eq.trans ?_ (congrArg (fun v => inner ℝ v (T (lap X β))) h3)
    simp only [sum_inner]
  rw [hX.sum_products, Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun r _ => h1 j r, ← h2]
  simp only [Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
  ring

omit hX in
/-- For two places `i` and `j` the four products add up to at least the square of the trace. -/
theorem trace_le (i j : Fin n) :
    (if i = j then ‖T (∑ p, X i (qu p) (X i (qu p) β))‖ ^ 2 else 0) ≤
      ∑ r, ∑ p, inner ℝ (T (X i (qu p) (X j (qu r) β)))
          (T (X i (qu p * 1) (X j (qu r * 1) β))) +
        ∑ r, ∑ p, inner ℝ (T (X i (qu p) (X j (qu r) β)))
          (T (X i (qu p * qi) (X j (qu r * qi) β))) +
        ∑ r, ∑ p, inner ℝ (T (X i (qu p) (X j (qu r) β)))
          (T (X i (qu p * qj) (X j (qu r * qj) β))) +
        ∑ r, ∑ p, inner ℝ (T (X i (qu p) (X j (qu r) β)))
          (T (X i (qu p * qk) (X j (qu r * qk) β))) := by
  have h1 := sum_rotated (LinearMap.mk₂ ℝ (fun y z => T (X i y (X j z β)))
    (fun y y' z => by simp) (fun c y z => by simp) (fun y z z' => by simp)
    (fun c y z => by simp))
  simp only [LinearMap.mk₂_apply] at h1
  rw [h1]
  split_ifs with hij
  · subst hij
    rw [Fin.sum_univ_four, map_add, map_add, map_add, qu_zero, qu_one, qu_two, qu_three]
    linarith [sq_nonneg ‖T (X i 1 (X i qi β)) - T (X i qi (X i 1 β)) + T (X i qj (X i qk β)) -
        T (X i qk (X i qj β))‖,
      sq_nonneg ‖T (X i 1 (X i qj β)) - T (X i qi (X i qk β)) - T (X i qj (X i 1 β)) +
        T (X i qk (X i qi β))‖,
      sq_nonneg ‖T (X i 1 (X i qk β)) + T (X i qi (X i qj β)) - T (X i qj (X i qi β)) -
        T (X i qk (X i 1 β))‖]
  · positivity

/-- The four sums of products together are at least the sum of the squares of the traces. -/
theorem sum_trace_le :
    ∑ i, ‖T (∑ p, X i (qu p) (X i (qu p) β))‖ ^ 2 ≤
      ‖T (lap X β)‖ ^ 2 + (4 * n + 8) * ∑ j, ∑ r, ‖T (X j (qu r) β)‖ ^ 2 +
        3 * (-(4 * n) * ∑ j, ∑ r, ‖T (X j (qu r) β)‖ ^ 2) := by
  have h1 : ∑ i, ‖T (∑ p, X i (qu p) (X i (qu p) β))‖ ^ 2 =
      ∑ j, ∑ i, if i = j then ‖T (∑ p, X i (qu p) (X i (qu p) β))‖ ^ 2 else 0 :=
    Finset.sum_congr rfl fun j _ => by
      rw [Finset.sum_ite_eq' Finset.univ j, ite_eq_left (Finset.mem_univ j)]
  have h2 : ∀ q : ℍ[ℝ], ∑ j, ∑ i, ∑ r, ∑ p, inner ℝ (T (X i (qu p) (X j (qu r) β)))
      (T (X i (qu p * q) (X j (qu r * q) β))) =
      ∑ j, ∑ r, ∑ i, ∑ p, inner ℝ (T (X i (qu p) (X j (qu r) β)))
        (T (X i (qu p * q) (X j (qu r * q) β))) := fun q =>
    Finset.sum_congr rfl fun j _ => Finset.sum_comm
  rw [h1]
  refine (Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun i _ => trace_le i j).trans
    (le_of_eq ?_)
  simp only [Finset.sum_add_distrib]
  rw [h2 1, h2 qi, h2 qj, h2 qk, hX.products_one, hX.products_unit (Or.inl rfl),
    hX.products_unit (Or.inr (Or.inl rfl)), hX.products_unit (Or.inr (Or.inr rfl))]
  ring

/-- **The gap.** In dimension at least 2 over the quaternions, the square of the Laplacian is at
least `8 n` times the square of the gradient. -/
theorem gap (hn : 2 ≤ n) :
    8 * n * ∑ j, ∑ r, ‖T (X j (qu r) β)‖ ^ 2 ≤ ‖T (lap X β)‖ ^ 2 := by
  have h1 : ‖T (lap X β)‖ ^ 2 ≤ n * ∑ i, ‖T (∑ p, X i (qu p) (X i (qu p) β))‖ ^ 2 := by
    have h2 : ‖T (lap X β)‖ ≤ ∑ i, ‖T (∑ p, X i (qu p) (X i (qu p) β))‖ := by
      rw [lap, map_sum]
      exact norm_sum_le _ _
    have h3 := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin n)))
      (f := fun i => ‖T (∑ p, X i (qu p) (X i (qu p) β))‖)
    rw [Finset.card_univ, Fintype.card_fin] at h3
    exact (pow_le_pow_left₀ (norm_nonneg _) h2 2).trans h3
  have h4 := hX.sum_trace_le
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have h5 := h1.trans (mul_le_mul_of_nonneg_left h4 (by linarith))
  have h6 : ((n : ℝ) - 1) * (8 * n * ∑ j, ∑ r, ‖T (X j (qu r) β)‖ ^ 2) ≤
      ((n : ℝ) - 1) * ‖T (lap X β)‖ ^ 2 := by
    linarith
  exact le_of_mul_le_mul_left h6 (by linarith)

end IsGapData

end HyperbolicLatticeCouplings.Lib.Taut.Kazhdan
