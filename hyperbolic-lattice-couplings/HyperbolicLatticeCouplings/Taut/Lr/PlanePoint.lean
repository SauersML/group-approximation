/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HyperbolicLatticeCouplings.Taut.Lr.PlaneWeighted
public import HyperbolicLatticeCouplings.Taut.Lr.Weight

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# The first derivatives are bounded by a sum of derivatives, at one point of the Cayley plane

Let `B`, `H` and `t` be the values at one point of the first, second and third derivatives of a
harmonic function on the Cayley hyperbolic plane. With the tensor `A` of the file `PlaneWeighted`
put `κ A - H` for a number `κ` (`bent`). The derivatives of the functions
`‖B‖ ^ s ⟪(κ A - H) (a, ·), B⟫` in the directions `a`, with fixed coefficients, have a sum that is
at least `36 ‖B‖ ^ (s + 2)` if `κ` is large (`exists_rate_le`). It is used that `H` is symmetric
with trace 0. The number 36 is the Ricci curvature of the plane with the opposite sign. The integral
of such a sum over a compact quotient is 0, so `B = 0`.
-/

@[expose] public section

open scoped RealInnerProductSpace

noncomputable section

namespace HyperbolicLatticeCouplings.Lib.Taut.Lr.Nine

open Kazhdan (IsNine)

variable {ι E F α : Type*} [Fintype ι] [Fintype α] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] (e : OrthonormalBasis α ℝ E)

/-- Families of vectors with one index for each vector of the basis. -/
abbrev Vec (α F : Type*) : Type _ := PiLp 2 fun _ : α => F

/-- The values of a linear map on the basis, as one vector. -/
def gradVec (B : E →ₗ[ℝ] F) : Vec α F := WithLp.toLp 2 fun k => B (e k)

theorem inner_gradVec (B C : E →ₗ[ℝ] F) :
    ⟪gradVec e B, gradVec e C⟫ = ∑ b, ⟪B (e b), C (e b)⟫ := PiLp.inner_apply _ _

theorem norm_gradVec_sq (B : E →ₗ[ℝ] F) : ‖gradVec e B‖ ^ 2 = gradSq e B := by
  rw [← real_inner_self_eq_norm_sq]
  exact inner_gradVec e B B

theorem inner_gradVec_slope (H : E →ₗ[ℝ] E →ₗ[ℝ] F) (B : E →ₗ[ℝ] F) (a : E) :
    ⟪gradVec e (H a), gradVec e B⟫ = slope e H B a := inner_gradVec e (H a) B

theorem sum_inner_gradVec (H K : E →ₗ[ℝ] E →ₗ[ℝ] F) :
    ∑ a, ⟪gradVec e (H (e a)), gradVec e (K (e a))⟫ = ⟪arr e H, arr e K⟫ :=
  (Finset.sum_congr rfl fun a _ => inner_gradVec e (H (e a)) (K (e a))).trans (inner_arr e H K).symm

theorem sum_slope_sq_le (H : E →ₗ[ℝ] E →ₗ[ℝ] F) (B : E →ₗ[ℝ] F) :
    ∑ a, slope e H B (e a) * slope e H B (e a) ≤ ⟪arr e H, arr e H⟫ * gradSq e B := by
  have h : ∀ a, slope e H B (e a) * slope e H B (e a) ≤
      ⟪gradVec e (H (e a)), gradVec e (H (e a))⟫ * gradSq e B := fun a => by
    have h1 := real_inner_mul_inner_self_le (gradVec e (H (e a))) (gradVec e B)
    rw [inner_gradVec_slope e H B (e a), real_inner_self_eq_norm_sq (gradVec e B),
      norm_gradVec_sq] at h1
    exact h1
  refine (Finset.sum_le_sum fun a _ => h a).trans_eq ?_
  rw [← Finset.sum_mul, sum_inner_gradVec]

variable (S : ι → E →ₗ[ℝ] E) (s κ : ℝ) (H : E →ₗ[ℝ] E →ₗ[ℝ] F) (B : E →ₗ[ℝ] F)

/-- The tensor `κ A - H`, with `A = H + 3/8 ∑ i, ⟪S i a, b⟫ τ i`. -/
def bent : E →ₗ[ℝ] E →ₗ[ℝ] F :=
  κ • (H + (3 / 8 : ℝ) • top S fun i => trip e (S i) H) - H

theorem slope_bent (a : E) : slope e (bent e S κ H) B a =
    κ * (slope e H B a + 3 / 8 * slope e (top S fun i => trip e (S i) H) B a) -
      slope e H B a := by
  simp only [slope_apply, bent, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.add_apply,
    inner_sub_left, inner_add_left, real_inner_smul_left, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, Finset.mul_sum, mul_add]

theorem inner_arr_bent : ⟪arr e (bent e S κ H), arr e H⟫ =
    κ * (⟪arr e H, arr e H⟫ + 3 / 8 * ∑ i, ⟪trip e (S i) H, trip e (S i) H⟫) -
      ⟪arr e H, arr e H⟫ := by
  rw [bent, map_sub, map_smul, map_add, map_smul, inner_sub_left, real_inner_smul_left,
    inner_add_left, real_inner_smul_left,
    real_inner_comm (arr e H) (arr e (top S fun i => trip e (S i) H)), inner_arr_top]

/-- The derivative of `‖B‖ ^ s ⟪(κ A - H) (a, ·), B⟫` in the direction `a`, if `t` is the derivative
of `(κ A - H) (a, ·)`. -/
def rate (t : Vec α F) (a : E) : ℝ :=
  weightDeriv s (gradVec e B, gradVec e (bent e S κ H a)) (gradVec e (H a), t)

theorem rate_eq (t : Vec α F) (a : E) : rate e S s κ H B t a =
    ‖gradVec e B‖ ^ s * ⟪gradVec e B, t⟫ +
      ‖gradVec e B‖ ^ s * ⟪gradVec e (bent e S κ H a), gradVec e (H a)⟫ +
        s * ‖gradVec e B‖ ^ (s - 2) * (slope e (bent e S κ H) B a * slope e H B a) := by
  have h1 : rate e S s κ H B t a =
      ‖gradVec e B‖ ^ s * (⟪gradVec e B, t⟫ + ⟪gradVec e (bent e S κ H a), gradVec e (H a)⟫) +
        s * ‖gradVec e B‖ ^ (s - 2) * ⟪gradVec e (bent e S κ H a), gradVec e B⟫ *
          ⟪gradVec e B, gradVec e (H a)⟫ := weightDeriv_apply _ _
  rw [h1, inner_gradVec_slope e (bent e S κ H) B a,
    real_inner_comm (gradVec e (H a)) (gradVec e B), inner_gradVec_slope e H B a]
  ring

theorem sum_rate (t : α → Vec α F) {c : ℝ} (ht : ∑ a, t a = c • gradVec e B) :
    ∑ a, rate e S s κ H B (t a) (e a) =
      ‖gradVec e B‖ ^ s * (c * ‖gradVec e B‖ ^ 2) +
        ‖gradVec e B‖ ^ s * ⟪arr e (bent e S κ H), arr e H⟫ +
          s * ‖gradVec e B‖ ^ (s - 2) *
            ∑ a, slope e (bent e S κ H) B (e a) * slope e H B (e a) := by
  have e1 : ∑ a, ⟪gradVec e B, t a⟫ = c * ‖gradVec e B‖ ^ 2 := by
    rw [← inner_sum, ht, real_inner_smul_right, real_inner_self_eq_norm_sq]
  have e2 := sum_inner_gradVec e (bent e S κ H) H
  simp only [rate_eq, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [e1, e2]

variable {S s}

/-- **The first derivatives are bounded by a sum of derivatives, at one point.** The condition on
`s` says `s < (20 + 4 √33) / 3`. -/
theorem exists_rate_le [Nontrivial ι] (hS : IsNine S) (hα : Fintype.card α = 16) (hs0 : 0 < s)
    (hs : 9 * s ^ 2 < 120 * s + 128) :
    ∃ κ : ℝ, ∀ (H : E →ₗ[ℝ] E →ₗ[ℝ] F) (B : E →ₗ[ℝ] F) (t : α → Vec α F),
      (∀ u v, H u v = H v u) → trip e LinearMap.id H = 0 → ∑ a, t a = (36 : ℝ) • gradVec e B →
        36 * ‖gradVec e B‖ ^ (s + 2) ≤ ∑ a, rate e S s κ H B (t a) (e a) := by
  obtain ⟨δ, hδ, hw⟩ := exists_weighted_le (F := F) e hS hα hs0.le hs
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = (1 + s) / δ := ⟨_, rfl⟩
  have hκ0 : 0 ≤ κ := by
    rw [hκ]
    exact div_nonneg (by linarith) hδ.le
  have hκδ : κ * δ = 1 + s := by rw [hκ, div_mul_cancel₀ _ hδ.ne']
  refine ⟨κ, fun H B t hH h0 ht => ?_⟩
  have w := hw H B hH h0
  have hS' := sum_slope_sq_le e H B
  have e1 : ∑ a, slope e (bent e S κ H) B (e a) * slope e H B (e a) =
      κ * ∑ a, (slope e H B (e a) +
        3 / 8 * slope e (top S fun i => trip e (S i) H) B (e a)) * slope e H B (e a) -
          ∑ a, slope e H B (e a) * slope e H B (e a) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [slope_bent]
    ring
  rw [sum_rate e S s κ H B t ht, inner_arr_bent, e1]
  have hb : 0 ≤ ‖gradVec e B‖ := norm_nonneg _
  have hP : ‖gradVec e B‖ ^ s = ‖gradVec e B‖ ^ (s - 2) * ‖gradVec e B‖ ^ 2 := by
    have h2 : s - 2 + 2 ≠ 0 := by
      rw [sub_add_cancel]
      exact hs0.ne'
    rw [← Real.rpow_two, ← Real.rpow_add' hb h2, sub_add_cancel]
  have hR : ‖gradVec e B‖ ^ (s + 2) = ‖gradVec e B‖ ^ s * ‖gradVec e B‖ ^ 2 := by
    have h2 : s + 2 ≠ 0 := by linarith
    rw [Real.rpow_add' hb h2, Real.rpow_two]
  have hQ : 0 ≤ ‖gradVec e B‖ ^ (s - 2) := Real.rpow_nonneg hb _
  rw [← norm_gradVec_sq] at w hS'
  rw [hR, hP]
  obtain ⟨M₁, h1⟩ : ∃ M₁, ∑ a, (slope e H B (e a) + 3 / 8 *
    slope e (top S fun i => trip e (S i) H) B (e a)) * slope e H B (e a) = M₁ := ⟨_, rfl⟩
  obtain ⟨M₂, h2⟩ : ∃ M₂, ∑ a, slope e H B (e a) * slope e H B (e a) = M₂ := ⟨_, rfl⟩
  obtain ⟨T, h3⟩ : ∃ T, ∑ i, ⟪trip e (S i) H, trip e (S i) H⟫ = T := ⟨_, rfl⟩
  obtain ⟨N, h4⟩ : ∃ N, ⟪arr e H, arr e H⟫ = N := ⟨_, rfl⟩
  obtain ⟨Q, h5⟩ : ∃ Q, ‖gradVec e B‖ ^ (s - 2) = Q := ⟨_, rfl⟩
  obtain ⟨g, h6⟩ : ∃ g, ‖gradVec e B‖ ^ 2 = g := ⟨_, rfl⟩
  rw [h1, h3, h4, h6] at w
  rw [h2, h4, h6] at hS'
  rw [h5] at hQ
  rw [h1, h2, h3, h4, h5, h6]
  have w1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left w hQ) hκ0
  have w2 := mul_le_mul_of_nonneg_left hS' (mul_nonneg hs0.le hQ)
  have w3 : κ * (Q * (δ * (N * g))) = (1 + s) * (Q * g * N) := by
    rw [← hκδ]
    ring
  rw [w3] at w1
  linarith

end HyperbolicLatticeCouplings.Lib.Taut.Lr.Nine
