/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HyperbolicLatticeCouplings.Taut.Lr.Weight
public import HyperbolicLatticeCouplings.Taut.Lr.Weighted

/-!
# The first derivatives are bounded by sums of derivatives, at one point

Let `B`, `h` and `t` be the values at one point of the first, second and third derivatives of a
harmonic function on quaternionic hyperbolic space. The derivatives of the functions
`‖B‖ ^ s ⟪h_q (a, ·), B⟫` in the directions `a`, with fixed coefficients, have a sum that is at
least `(4 n + 8) ‖B‖ ^ (s + 2)` (`exists_rate_le`). Here `q` is one of `1, i, j, k`, and
`h_q (a, b) = h (a q, b q)`. It is used that `h` is symmetric with trace 0. The integral of such
a sum over a compact quotient is 0, so `B = 0`.
-/

set_option autoImplicit false

@[expose] public section

open scoped Quaternion RealInnerProductSpace

noncomputable section

namespace HyperbolicLatticeCouplings.Lib.Taut.Lr

open Kazhdan

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {n : ℕ}

/-- Families of vectors with one index for each real direction of `ℍ ^ n`. -/
abbrev Vec (n : ℕ) (H : Type*) : Type _ := PiLp 2 fun _ : Fin n × Fin 4 => H

/-- The first derivatives as one vector. -/
def gradVec (B : Fin n → ℍ[ℝ] →ₗ[ℝ] H) : Vec n H := WithLp.toLp 2 fun k => B k.1 (qu k.2)

/-- The second derivatives, rotated by `q`, in the direction `qu p` at the place `i`, as one
vector. -/
def hessVec (q : ℍ[ℝ]) (h : Fin n → Fin n → ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ] →ₗ[ℝ] H) (i : Fin n) (p : Fin 4) :
    Vec n H := WithLp.toLp 2 fun k => h i k.1 (qu p * q) (qu k.2 * q)

variable (h : Fin n → Fin n → ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ] →ₗ[ℝ] H) (B : Fin n → ℍ[ℝ] →ₗ[ℝ] H)

theorem norm_gradVec_sq : ‖gradVec B‖ ^ 2 = gradSq B := by
  rw [← real_inner_self_eq_norm_sq]
  exact (inner_toLp _ _).trans (sum_inner_self fun j r => B j (qu r))

theorem inner_hessVec_gradVec (q : ℍ[ℝ]) (i : Fin n) (p : Fin 4) :
    ⟪hessVec q h i p, gradVec B⟫ = slope q h B i p := inner_toLp _ _

theorem inner_gradVec_hessVec (q : ℍ[ℝ]) (i : Fin n) (p : Fin 4) :
    ⟪gradVec B, hessVec q h i p⟫ = slope q h B i p :=
  (real_inner_comm _ _).trans (inner_hessVec_gradVec h B q i p)

theorem sum_inner_hessVec (q : ℍ[ℝ]) :
    ∑ i, ∑ p, ⟪hessVec q h i p, hessVec 1 h i p⟫ = hessProd q h := by
  refine Finset.sum_congr rfl fun i _ => ?_
  have e : ∀ p, ⟪hessVec q h i p, hessVec 1 h i p⟫ =
      ∑ j, ∑ r, ⟪h i j (qu p) (qu r), h i j (qu p * q) (qu r * q)⟫ := fun p => by
    refine (inner_toLp _ _).trans ?_
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun r _ => ?_
    change ⟪h i j (qu p * q) (qu r * q), h i j (qu p * 1) (qu r * 1)⟫ = _
    rw [mul_one, mul_one, real_inner_comm]
  simp only [e]
  exact Finset.sum_comm

/-- The derivative of `‖B‖ ^ s ⟪h_q (a, ·), B⟫` in the direction `a`, for `a = qu p` at the place
`i`, if `t` is the derivative of `h_q (a, ·)`. -/
def rate (s : ℝ) (q : ℍ[ℝ]) (t : Vec n H) (i : Fin n) (p : Fin 4) : ℝ :=
  weightDeriv s (gradVec B, hessVec q h i p) (hessVec 1 h i p, t)

theorem rate_eq (s : ℝ) (q : ℍ[ℝ]) (t : Vec n H) (i : Fin n) (p : Fin 4) :
    rate h B s q t i p = ‖gradVec B‖ ^ s * ⟪gradVec B, t⟫ +
      ‖gradVec B‖ ^ s * ⟪hessVec q h i p, hessVec 1 h i p⟫ +
        s * ‖gradVec B‖ ^ (s - 2) * (slope 1 h B i p * slope q h B i p) := by
  have e : rate h B s q t i p =
      ‖gradVec B‖ ^ s * (⟪gradVec B, t⟫ + ⟪hessVec q h i p, hessVec 1 h i p⟫) +
        s * ‖gradVec B‖ ^ (s - 2) * ⟪hessVec q h i p, gradVec B⟫ * ⟪gradVec B, hessVec 1 h i p⟫ :=
    weightDeriv_apply _ _
  rw [e, inner_hessVec_gradVec, inner_gradVec_hessVec]
  ring

theorem sum_rate (s : ℝ) (q : ℍ[ℝ]) (t : Fin n → Fin 4 → Vec n H) {c : ℝ}
    (ht : ∑ i, ∑ p, t i p = c • gradVec B) :
    ∑ i, ∑ p, rate h B s q (t i p) i p =
      ‖gradVec B‖ ^ s * (c * ‖gradVec B‖ ^ 2) + ‖gradVec B‖ ^ s * hessProd q h +
        s * ‖gradVec B‖ ^ (s - 2) * ∑ i, ∑ p, slope 1 h B i p * slope q h B i p := by
  have e : ∑ i, ∑ p, ⟪gradVec B, t i p⟫ = c * ‖gradVec B‖ ^ 2 := by
    simp only [← inner_sum]
    rw [ht, real_inner_smul_right, real_inner_self_eq_norm_sq]
  simp only [rate_eq, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [e, sum_inner_hessVec]

/-- **The first derivatives are bounded by a combination of derivatives, at one point.** -/
theorem exists_rate_le (hn : 2 ≤ n) {s : ℝ} (hs0 : 0 < s)
    (hs : ((n + 2) * s) ^ 2 < 4 * (n + 1) * ((4 * n - 1) * s + 4 * n)) :
    ∃ κ : ℝ, ∀ (h : Fin n → Fin n → ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ] →ₗ[ℝ] H) (B : Fin n → ℍ[ℝ] →ₗ[ℝ] H)
      (t : ℍ[ℝ] → Fin n → Fin 4 → Vec n H), swap h = h → trace h = 0 →
      ∑ i, ∑ p, t 1 i p = (-(4 * n + 8) : ℝ) • gradVec B →
      (∀ q, IsImUnit q → ∑ i, ∑ p, t q i p = (4 * n : ℝ) • gradVec B) →
      (4 * n + 8) * ‖gradVec B‖ ^ (s + 2) ≤
        κ * (3 * n * ∑ i, ∑ p, rate h B s 1 (t 1 i p) i p +
          (n + 2) * (∑ i, ∑ p, rate h B s qi (t qi i p) i p +
            ∑ i, ∑ p, rate h B s qj (t qj i p) i p + ∑ i, ∑ p, rate h B s qk (t qk i p) i p)) -
          ∑ i, ∑ p, rate h B s 1 (t 1 i p) i p := by
  obtain ⟨δ, hδ, hw⟩ := exists_weighted_le (F := H) hn hs0.le hs
  refine ⟨(1 + s) / δ, fun h B t hsw htr h1 hq => ?_⟩
  have w := hw h B hsw htr
  have hS := sum_slope_sq_le B h
  rw [sum_rate h B s 1 (t 1) h1, sum_rate h B s qi (t qi) (hq qi (Or.inl rfl)),
    sum_rate h B s qj (t qj) (hq qj (Or.inr (Or.inl rfl))),
    sum_rate h B s qk (t qk) (hq qk (Or.inr (Or.inr rfl)))]
  have hb : 0 ≤ ‖gradVec B‖ := norm_nonneg _
  have hP : ‖gradVec B‖ ^ s = ‖gradVec B‖ ^ (s - 2) * ‖gradVec B‖ ^ 2 := by
    have h2 : s - 2 + 2 ≠ 0 := by
      rw [sub_add_cancel]
      exact hs0.ne'
    rw [← Real.rpow_two, ← Real.rpow_add' hb h2, sub_add_cancel]
  have hR : ‖gradVec B‖ ^ (s + 2) = ‖gradVec B‖ ^ s * ‖gradVec B‖ ^ 2 := by
    have h2 : s + 2 ≠ 0 := by linarith
    rw [Real.rpow_add' hb h2, Real.rpow_two]
  have hQ : 0 ≤ ‖gradVec B‖ ^ (s - 2) := Real.rpow_nonneg hb _
  have e1 : ∑ i, ∑ p, slope 1 h B i p * slope 1 h B i p = ∑ i, ∑ p, slope 1 h B i p ^ 2 := by
    simp only [sq]
  have e2 : ∑ i, ∑ p, slope 1 h B i p * (slope qi h B i p + slope qj h B i p + slope qk h B i p) =
      ∑ i, ∑ p, slope 1 h B i p * slope qi h B i p + ∑ i, ∑ p, slope 1 h B i p * slope qj h B i p +
        ∑ i, ∑ p, slope 1 h B i p * slope qk h B i p := by
    simp only [mul_add, Finset.sum_add_distrib]
  rw [e2, ← norm_gradVec_sq] at w
  rw [← norm_gradVec_sq] at hS
  rw [hR, hP, e1]
  generalize ∑ i, ∑ p, slope 1 h B i p ^ 2 = S at w hS ⊢
  generalize ∑ i, ∑ p, slope 1 h B i p * slope qi h B i p = M₁ at w ⊢
  generalize ∑ i, ∑ p, slope 1 h B i p * slope qj h B i p = M₂ at w ⊢
  generalize ∑ i, ∑ p, slope 1 h B i p * slope qk h B i p = M₃ at w ⊢
  generalize hessProd 1 h = N at w hS ⊢
  generalize hessProd qi h = N₁ at w ⊢
  generalize hessProd qj h = N₂ at w ⊢
  generalize hessProd qk h = N₃ at w ⊢
  generalize ‖gradVec B‖ ^ (s - 2) = Q at hQ ⊢
  generalize ‖gradVec B‖ ^ 2 = g at w hS ⊢
  have w1 := mul_le_mul_of_nonneg_left w hQ
  have w2 := mul_le_mul_of_nonneg_left hS (mul_nonneg hs0.le hQ)
  have hκ : 0 ≤ (1 + s) / δ := by positivity
  have w3 := mul_le_mul_of_nonneg_left w1 hκ
  have w4 : (1 + s) / δ * (Q * (δ * (N * g))) = (1 + s) * (Q * g * N) := by
    field_simp
  rw [w4] at w3
  linarith

end HyperbolicLatticeCouplings.Lib.Taut.Lr
