/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Adapted from `GroupApproximation/Contracting/Average.lean` in the repository
SauersML/group-approximation (commit 223242b42).
-/
module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Module.NatInt
import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Contracting self-similar groups: averages over finite groups

Let a finite group `C` act on a real inner product space `H` by linear isometries. The average `avg` over `C` is a
symmetric linear map with `avg (avg x) = avg x`, and its values are the vectors that `C` fixes. If every element of `C`
moves `x` by at most `δ`, then `avg` moves `x` by at most `δ` (`norm_avg_sub_le`).

Let `P` and `R` be two such averages, over two finite groups that need not commute, and let `T` be half of their sum.
The vectors `T (T (... y))` need not come close to a vector that both groups fix, but they become short if `P y = 0`:
`fade` says that `p` steps make the fourth power of the length `p / 2` times smaller.
-/

@[expose] public section

set_option autoImplicit false

open scoped InnerProductSpace

namespace MultispinalGroup

theorem mean_const {C V : Type*} [Fintype C] [Nonempty C] [AddCommGroup V] [Module ℝ V] (y : V) :
    (Fintype.card C : ℝ)⁻¹ • ∑ _c : C, y = y := by
  rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero), one_smul]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-! ### The average over a finite group -/

section Avg

variable {C D : Type*} [Group C] [Fintype C] [Group D] [Fintype D]

omit [Fintype C] in
theorem act_mul (ρ : C →* (H ≃ₗᵢ[ℝ] H)) (c d : C) (x : H) : ρ (c * d) x = ρ c (ρ d x) :=
  congrArg (fun e : H ≃ₗᵢ[ℝ] H => e x) (map_mul ρ c d)

omit [Fintype C] in
theorem act_one (ρ : C →* (H ≃ₗᵢ[ℝ] H)) (x : H) : ρ 1 x = x :=
  congrArg (fun e : H ≃ₗᵢ[ℝ] H => e x) (map_one ρ)

/-- The average of the isometries `ρ c`. -/
noncomputable def avg (ρ : C →* (H ≃ₗᵢ[ℝ] H)) : H →ₗ[ℝ] H :=
  (Fintype.card C : ℝ)⁻¹ • ∑ c, ((ρ c).toLinearEquiv : H →ₗ[ℝ] H)

theorem avg_apply (ρ : C →* (H ≃ₗᵢ[ℝ] H)) (x : H) : avg ρ x = (Fintype.card C : ℝ)⁻¹ • ∑ c, ρ c x :=
  congrArg (fun z : H => (Fintype.card C : ℝ)⁻¹ • z)
    (LinearMap.sum_apply Finset.univ (fun c => ((ρ c).toLinearEquiv : H →ₗ[ℝ] H)) x)

/-- The average does not move vectors that the group fixes. -/
theorem avg_of_fixed (ρ : C →* (H ≃ₗᵢ[ℝ] H)) {x : H} (h : ∀ c, ρ c x = x) : avg ρ x = x := by
  rw [avg_apply, Finset.sum_congr rfl fun c _ => h c, mean_const]

/-- The group fixes the values of the average. -/
theorem act_avg (ρ : C →* (H ≃ₗᵢ[ℝ] H)) (c : C) (x : H) : ρ c (avg ρ x) = avg ρ x := by
  rw [avg_apply, map_smul, map_sum]
  exact congrArg (fun z : H => (Fintype.card C : ℝ)⁻¹ • z)
    (Fintype.sum_equiv (Equiv.mulLeft c) _ _ fun d => (act_mul ρ c d x).symm)

theorem avg_act (ρ : C →* (H ≃ₗᵢ[ℝ] H)) (c : C) (x : H) : avg ρ (ρ c x) = avg ρ x := by
  rw [avg_apply, avg_apply]
  exact congrArg (fun z : H => (Fintype.card C : ℝ)⁻¹ • z)
    (Fintype.sum_equiv (Equiv.mulRight c) _ _ fun d => (act_mul ρ d c x).symm)

theorem avg_avg (ρ : C →* (H ≃ₗᵢ[ℝ] H)) (x : H) : avg ρ (avg ρ x) = avg ρ x := avg_of_fixed ρ fun c => act_avg ρ c x

/-- The average over the whole group absorbs the average over a part of it. -/
theorem avg_avg_comp (ρ : C →* (H ≃ₗᵢ[ℝ] H)) (κ : D →* C) (x : H) : avg ρ (avg (ρ.comp κ) x) = avg ρ x := by
  rw [avg_apply (ρ.comp κ), map_smul, map_sum]
  have h : ∑ d, avg ρ ((ρ.comp κ) d x) = ∑ _d : D, avg ρ x := Finset.sum_congr rfl fun d _ => avg_act ρ (κ d) x
  rw [h, mean_const]

theorem avg_inner (ρ : C →* (H ≃ₗᵢ[ℝ] H)) (x y : H) : ⟪avg ρ x, y⟫_ℝ = ⟪x, avg ρ y⟫_ℝ := by
  rw [avg_apply, avg_apply, real_inner_smul_left, real_inner_smul_right, sum_inner, inner_sum]
  refine congrArg (fun z : ℝ => (Fintype.card C : ℝ)⁻¹ * z) (Fintype.sum_equiv (Equiv.inv C) _ _ fun c => ?_)
  have h : ρ c (ρ c⁻¹ y) = y := by rw [← act_mul, mul_inv_cancel, act_one]
  calc ⟪ρ c x, y⟫_ℝ = ⟪ρ c x, ρ c (ρ c⁻¹ y)⟫_ℝ := by rw [h]
    _ = ⟪x, ρ c⁻¹ y⟫_ℝ := (ρ c).inner_map_map x (ρ c⁻¹ y)

theorem norm_avg_sub_le (ρ : C →* (H ≃ₗᵢ[ℝ] H)) {x : H} {δ : ℝ} (h : ∀ c, ‖ρ c x - x‖ ≤ δ) : ‖avg ρ x - x‖ ≤ δ := by
  have hc : (0 : ℝ) < Fintype.card C := Nat.cast_pos.2 Fintype.card_pos
  have h1 : avg ρ x - x = (Fintype.card C : ℝ)⁻¹ • ∑ c, (ρ c x - x) := by
    rw [Finset.sum_sub_distrib, smul_sub, mean_const, avg_apply]
  have h2 : ‖∑ c, (ρ c x - x)‖ ≤ Fintype.card C * δ := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun c _ => h c).trans (le_of_eq ?_))
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [h1, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hc.le)]
  refine (mul_le_mul_of_nonneg_left h2 (inv_nonneg.2 hc.le)).trans (le_of_eq ?_)
  rw [inv_mul_cancel_left₀ hc.ne']

/-- An isometry that commutes with the group commutes with the average. -/
theorem map_avg (ρ : C →* (H ≃ₗᵢ[ℝ] H)) (U : H ≃ₗᵢ[ℝ] H) (h : ∀ c x, U (ρ c x) = ρ c (U x)) (x : H) :
    U (avg ρ x) = avg ρ (U x) := by
  rw [avg_apply, avg_apply, map_smul, map_sum]
  exact congrArg (fun z : H => (Fintype.card C : ℝ)⁻¹ • z) (Finset.sum_congr rfl fun c _ => h c x)

end Avg

/-! ### Symmetric projections -/

/-- A symmetric linear map with `P (P x) = P x`. -/
structure IsProj (P : H →ₗ[ℝ] H) : Prop where
  symm : ∀ x y, ⟪P x, y⟫_ℝ = ⟪x, P y⟫_ℝ
  idem : ∀ x, P (P x) = P x

theorem isProj_avg {C : Type*} [Group C] [Fintype C] (ρ : C →* (H ≃ₗᵢ[ℝ] H)) : IsProj (avg ρ) :=
  ⟨avg_inner ρ, avg_avg ρ⟩

theorem IsProj.inner_self {P : H →ₗ[ℝ] H} (hP : IsProj P) (x : H) : ⟪P x, x⟫_ℝ = ‖P x‖ ^ 2 := by
  have h : ⟪P (P x), x⟫_ℝ = ⟪P x, P x⟫_ℝ := hP.symm (P x) x
  rwa [hP.idem, real_inner_self_eq_norm_sq] at h

theorem IsProj.norm_sub_sq {P : H →ₗ[ℝ] H} (hP : IsProj P) (x : H) : ‖x - P x‖ ^ 2 = ‖x‖ ^ 2 - ‖P x‖ ^ 2 := by
  rw [norm_sub_sq_real, real_inner_comm, hP.inner_self]
  ring

theorem IsProj.norm_le {P : H →ₗ[ℝ] H} (hP : IsProj P) (x : H) : ‖P x‖ ≤ ‖x‖ := by
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
  linarith [hP.norm_sub_sq x, sq_nonneg ‖x - P x‖]

theorem IsProj.norm_sub_le {P : H →ₗ[ℝ] H} (hP : IsProj P) (x : H) : ‖x - P x‖ ≤ ‖x‖ := by
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
  linarith [hP.norm_sub_sq x, sq_nonneg ‖P x‖]

/-! ### Half of the sum of two projections -/

/-- Half of the sum of two linear maps. -/
noncomputable def half (P R : H →ₗ[ℝ] H) : H →ₗ[ℝ] H := (2 : ℝ)⁻¹ • (P + R)

theorem half_apply (P R : H →ₗ[ℝ] H) (x : H) : half P R x = (2 : ℝ)⁻¹ • (P x + R x) := rfl

theorem half_symm (P R : H →ₗ[ℝ] H) : half P R = half R P := by
  rw [half, half, add_comm]

theorem half_inner {P R : H →ₗ[ℝ] H} (hP : IsProj P) (hR : IsProj R) (x y : H) :
    ⟪half P R x, y⟫_ℝ = ⟪x, half P R y⟫_ℝ := by
  rw [half_apply, half_apply, real_inner_smul_left, real_inner_smul_right, inner_add_left, inner_add_right, hP.symm,
    hR.symm]

theorem norm_half_sq_le (P R : H →ₗ[ℝ] H) (x : H) : 2 * ‖half P R x‖ ^ 2 ≤ ‖P x‖ ^ 2 + ‖R x‖ ^ 2 := by
  have h1 : ‖half P R x‖ = 2⁻¹ * ‖P x + R x‖ := by
    rw [half_apply, norm_smul, Real.norm_of_nonneg (show (0 : ℝ) ≤ 2⁻¹ by norm_num)]
  have h2 : ‖P x + R x‖ ^ 2 ≤ (‖P x‖ + ‖R x‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2
  rw [h1]
  nlinarith [sq_nonneg (‖P x‖ - ‖R x‖)]

theorem norm_half_le {P R : H →ₗ[ℝ] H} (hP : IsProj P) (hR : IsProj R) (x : H) : ‖half P R x‖ ≤ ‖x‖ := by
  have h1 := pow_le_pow_left₀ (norm_nonneg _) (hP.norm_le x) 2
  have h2 := pow_le_pow_left₀ (norm_nonneg _) (hR.norm_le x) 2
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
  linarith [norm_half_sq_le P R x]

/-- What `P` takes away is paid for by the length that `half P R` takes away. -/
theorem half_gap {P R : H →ₗ[ℝ] H} (hP : IsProj P) (hR : IsProj R) (x : H) :
    ‖x - P x‖ ^ 2 ≤ 2 * (‖x‖ ^ 2 - ‖half P R x‖ ^ 2) := by
  have h2 := pow_le_pow_left₀ (norm_nonneg _) (hR.norm_le x) 2
  linarith [norm_half_sq_le P R x, hP.norm_sub_sq x]

theorem norm_half_sub_le {P R : H →ₗ[ℝ] H} {x : H} {δ : ℝ} (hP : ‖P x - x‖ ≤ δ) (hR : ‖R x - x‖ ≤ δ) :
    ‖half P R x - x‖ ≤ δ := by
  have h1 : half P R x - x = (2 : ℝ)⁻¹ • ((P x - x) + (R x - x)) := by
    have h2 : (2 : ℝ)⁻¹ • (x + x) = x := by
      rw [← two_smul ℝ x, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]
    calc half P R x - x = (2 : ℝ)⁻¹ • (P x + R x) - (2 : ℝ)⁻¹ • (x + x) := by rw [h2, half_apply]
      _ = (2 : ℝ)⁻¹ • ((P x - x) + (R x - x)) := by
        rw [← smul_sub, add_sub_add_comm]
  rw [h1, norm_smul, Real.norm_of_nonneg (show (0 : ℝ) ≤ 2⁻¹ by norm_num)]
  linarith [norm_add_le (P x - x) (R x - x)]

/-! ### Many steps -/

section Steps

variable {T : H →ₗ[ℝ] H}

theorem iterate_inner (hT : ∀ x y, ⟪T x, y⟫_ℝ = ⟪x, T y⟫_ℝ) (n : ℕ) :
    ∀ x y, ⟪T^[n] x, y⟫_ℝ = ⟪x, T^[n] y⟫_ℝ := by
  induction n with
  | zero => exact fun _ _ => rfl
  | succ n ih =>
    intro x y
    rw [Function.iterate_succ_apply', hT, ih, Function.iterate_succ_apply]

theorem antitone_iterate (hle : ∀ x, ‖T x‖ ≤ ‖x‖) (x : H) : Antitone fun n : ℕ => ‖T^[n] x‖ :=
  antitone_nat_of_succ_le fun n => by
    show ‖T^[n + 1] x‖ ≤ ‖T^[n] x‖
    rw [Function.iterate_succ_apply']
    exact hle _

theorem norm_iterate_le (hle : ∀ x, ‖T x‖ ≤ ‖x‖) (n : ℕ) (x : H) : ‖T^[n] x‖ ≤ ‖x‖ :=
  antitone_iterate hle x (Nat.zero_le n)

theorem norm_iterate_sub_le (hle : ∀ x, ‖T x‖ ≤ ‖x‖) {x : H} {δ : ℝ} (h : ‖T x - x‖ ≤ δ) (n : ℕ) :
    ‖T^[n] x - x‖ ≤ n * δ := by
  induction n with
  | zero =>
    show ‖x - x‖ ≤ _
    simp
  | succ n ih =>
    have h1 : T^[n + 1] x - x = T^[n] (T x - x) + (T^[n] x - x) := by
      rw [Function.iterate_succ_apply, iterate_map_sub]
      abel
    rw [h1]
    refine (norm_add_le _ _).trans ?_
    have h2 := (norm_iterate_le hle n (T x - x)).trans h
    push_cast
    linarith

/-- **Fading.** Let `T` be symmetric and not longer than the identity, and suppose that what `P` takes away from a
vector is paid for by the length that `T` takes away. If `P y = 0`, then `T` applied many times to `y` is short. -/
theorem fade {P : H →ₗ[ℝ] H} (hP : IsProj P) (hT : ∀ x y, ⟪T x, y⟫_ℝ = ⟪x, T y⟫_ℝ) (hle : ∀ x, ‖T x‖ ≤ ‖x‖)
    (hgap : ∀ x, ‖x - P x‖ ^ 2 ≤ 2 * (‖x‖ ^ 2 - ‖T x‖ ^ 2)) {y : H} (hy : P y = 0) (p : ℕ) :
    p * (‖T^[p] y‖ ^ 2) ^ 2 ≤ 2 * (‖y‖ ^ 2) ^ 2 := by
  have hanti := antitone_iterate hle y
  have key : ∀ i ∈ Finset.range p, (‖T^[p] y‖ ^ 2) ^ 2 ≤
      2 * ‖y‖ ^ 2 * (‖T^[i + i] y‖ ^ 2 - ‖T^[i + 1 + (i + 1)] y‖ ^ 2) := by
    intro i hi
    have hip : ‖T^[p] y‖ ^ 2 ≤ ‖T^[i] y‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hanti (Finset.mem_range.1 hi).le) 2
    have h1 : ‖T^[i] y‖ ^ 2 ≤ ‖T^[i + i] y - P (T^[i + i] y)‖ * ‖y‖ := by
      refine le_trans (le_of_eq ?_) (real_inner_le_norm _ _)
      rw [inner_sub_left, hP.symm, hy, inner_zero_right, sub_zero, Function.iterate_add_apply, iterate_inner hT,
        real_inner_self_eq_norm_sq]
    have h2 := hgap (T^[i + i] y)
    have h3 : ‖T^[i + 1 + (i + 1)] y‖ ^ 2 ≤ ‖T (T^[i + i] y)‖ ^ 2 := by
      have h7 : ‖T^[i + 1 + (i + 1)] y‖ ≤ ‖T^[i + i + 1] y‖ := hanti (show i + i + 1 ≤ i + 1 + (i + 1) by omega)
      rw [Function.iterate_succ_apply' (⇑T) (i + i) y] at h7
      exact pow_le_pow_left₀ (norm_nonneg _) h7 2
    have h4 : (‖T^[p] y‖ ^ 2) ^ 2 ≤ (‖T^[i + i] y - P (T^[i + i] y)‖ * ‖y‖) ^ 2 :=
      pow_le_pow_left₀ (sq_nonneg _) (hip.trans h1) 2
    rw [mul_pow] at h4
    have h5 : ‖T^[i + i] y - P (T^[i + i] y)‖ ^ 2 ≤ 2 * (‖T^[i + i] y‖ ^ 2 - ‖T^[i + 1 + (i + 1)] y‖ ^ 2) := by
      linarith
    have h6 := mul_le_mul_of_nonneg_right h5 (sq_nonneg ‖y‖)
    linarith
  have h3 : ∑ i ∈ Finset.range p, (‖T^[i + i] y‖ ^ 2 - ‖T^[i + 1 + (i + 1)] y‖ ^ 2) = ‖y‖ ^ 2 - ‖T^[p + p] y‖ ^ 2 :=
    Finset.sum_range_sub' (fun i => ‖T^[i + i] y‖ ^ 2) p
  have h1 := Finset.sum_le_sum key
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum, h3] at h1
  have h2 : 2 * ‖y‖ ^ 2 * (‖y‖ ^ 2 - ‖T^[p + p] y‖ ^ 2) ≤ 2 * ‖y‖ ^ 2 * ‖y‖ ^ 2 :=
    mul_le_mul_of_nonneg_left (sub_le_self _ (sq_nonneg _)) (by positivity)
  refine (h1.trans h2).trans (le_of_eq ?_)
  ring

end Steps

end MultispinalGroup
