/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FiniteRangeExclusion.Tasep.Schutz
public import FiniteRangeExclusion.Tasep.SasamotoSum
public import FiniteRangeExclusion.Tasep.FiniteKernel
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.SpecificLimits.Normed

/-!
# The determinantal formula for TASEP

The sum of Schütz's determinant over `x_k ≥ b_k` is `det (1 - K)` for the kernel of Borodin,
Ferrari, Prähofer and Sasamoto.
-/

@[expose] public section

set_option autoImplicit false

open Finset Filter Matrix
open scoped Topology Nat

namespace FiniteRangeExclusion.Tasep

theorem rapid_F (m : ℤ) (t : ℝ) (c : ℤ) : Rapid fun z : ℕ => F m t (c + z) := by
  intro r
  have hg : Summable fun k : ℕ => ((k : ℝ) + 1) ^ r * (1 / 2) ^ k := by
    have h := summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) r (r := 1 / 2)
      (by rw [Real.norm_of_nonneg] <;> norm_num)
    refine (((summable_nat_add_iff 1).2 h).mul_left 2).congr fun k => ?_
    push_cast
    rw [pow_succ]
    ring
  set C : ℝ := ∑' k : ℕ, ((k : ℝ) + 1) ^ r * (1 / 2) ^ k with hC
  have hb : Summable fun k : ℕ => (2 : ℝ) ^ k * |B m |t| (c + k)| :=
    (good_F m).decays |t| (abs_nonneg t) c 2 zero_le_two
  refine Summable.of_nonneg_of_le (fun z => by positivity) (fun z => ?_) (hb.mul_left C)
  have h1 : ((z : ℝ) + 1) ^ r ≤ C * 2 ^ z := by
    have h2 : ((z : ℝ) + 1) ^ r * (1 / 2) ^ z ≤ C := hg.le_tsum z fun i _ => by positivity
    have h3 := mul_le_mul_of_nonneg_right h2 (pow_nonneg (zero_le_two (α := ℝ)) z)
    rwa [mul_assoc, ← mul_pow, one_div_mul_cancel (two_ne_zero' ℝ), one_pow, mul_one] at h3
  have hC0 : 0 ≤ C := tsum_nonneg fun k => by positivity
  rw [mul_left_comm C, ← mul_assoc, mul_comm ((2 : ℝ) ^ z)]
  refine mul_le_mul h1 ?_ (abs_nonneg _) (mul_nonneg hC0 (by positivity))
  exact ((good_F m).bound |t| t le_rfl _).trans (le_abs_self _)

/-- `F (m+1) t x = ∑_{y ≥ x} F m t y`. -/
theorem tsum_F (m : ℤ) (t : ℝ) (x : ℤ) : ∑' j : ℕ, F m t (x + j) = F (m + 1) t x := by
  have h1 : ∀ J : ℕ, ∑ j ∈ range J, F m t (x + j) = F (m + 1) t x - F (m + 1) t (x + J) := by
    intro J
    have h : ∀ j : ℕ, F m t (x + j)
        = F (m + 1) t (x + j) - F (m + 1) t (x + (j + 1 : ℕ)) := by
      intro j
      have := F_sub_F (m + 1) t (x + j)
      rw [add_sub_cancel_right] at this
      rw [← this]
      congr 2
      push_cast
      ring
    rw [sum_congr rfl fun j _ => h j, sum_range_sub' fun j : ℕ => F (m + 1) t (x + j),
      Nat.cast_zero, add_zero]
  have h2 : Tendsto (fun J : ℕ => F (m + 1) t (x + J)) atTop (𝓝 0) :=
    (summable_F (m + 1) t x).tendsto_atTop_zero
  have h3 : Tendsto (fun J => ∑ j ∈ range J, F m t (x + j)) atTop (𝓝 (F (m + 1) t x)) := by
    simp only [h1]
    simpa using h2.const_sub (F (m + 1) t x)
  exact tendsto_nhds_unique (summable_F m t x).hasSum.tendsto_sum_nat h3

theorem sumFrom_F (m : ℤ) (t : ℝ) (c : ℤ) :
    (sumFrom fun z : ℕ => F m t (c + z)) = fun z : ℕ => F (m + 1) t (c + z) := by
  funext z
  rw [← tsum_F m t (c + z)]
  exact tsum_congr fun j => by
    push_cast
    rw [add_assoc]

theorem sumFrom_iterate_F (m : ℤ) (t : ℝ) (c : ℤ) (r : ℕ) :
    (sumFrom^[r] fun z : ℕ => F m t (c + z)) = fun z : ℕ => F (m + r) t (c + z) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Function.iterate_succ', Function.comp_apply, ih, sumFrom_F]
    funext z
    push_cast
    rw [add_assoc]

/-- The total mass of the Poisson weights. -/
theorem F_one_of_nonpos (t : ℝ) {x : ℤ} (hx : x ≤ 0) : F 1 t x = 1 := by
  have h0 : F 1 t 0 = 1 := by
    have h := tsum_F 0 t 0
    rw [zero_add] at h
    rw [← h]
    have e : ∀ j : ℕ, F 0 t (0 + (j : ℤ)) = Real.exp (-t) * (t ^ j / j !) := by
      intro j
      change pois t (0 + (j : ℤ)) = _
      rw [zero_add, pois, if_pos (Int.natCast_nonneg j), Int.toNat_natCast, mul_div_assoc]
    rw [tsum_congr e, tsum_mul_left]
    have : ∑' j : ℕ, t ^ j / (j ! : ℝ) = Real.exp t := by
      rw [Real.exp_eq_exp_ℝ]
      exact (NormedSpace.expSeries_div_hasSum_exp t).tsum_eq
    rw [this, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hstep : ∀ d : ℕ, F 1 t (-(d : ℤ)) = 1 := by
    intro d
    induction d with
    | zero => simpa using h0
    | succ d ih =>
      have h := F_sub_F 1 t (-((d + 1 : ℕ) : ℤ))
      have e1 : -((d + 1 : ℕ) : ℤ) + 1 = -(d : ℤ) := by
        push_cast
        ring
      have e2 : F (1 - 1) t (-((d + 1 : ℕ) : ℤ)) = 0 := by
        rw [show (1 : ℤ) - 1 = Int.ofNat 0 from rfl]
        change pois t _ = 0
        rw [pois, if_neg]
        omega
      rw [e1, ih, e2, sub_eq_zero] at h
      exact h
  obtain ⟨d, hd⟩ : ∃ d : ℕ, x = -(d : ℤ) := ⟨(-x).toNat, by omega⟩
  rw [hd]
  exact hstep d

section Data

variable {n : ℕ} (y : Fin (n + 1) → ℤ) (t : ℝ)

/-- The functions `f_l` of TASEP, in the coordinate `z = v - y_n`. -/
noncomputable def ftas (l : Fin (n + 1)) (z : ℕ) : ℝ :=
  F ((l : ℤ) - (n : ℤ)) t (y (Fin.last n) - y l + z)

theorem rapid_ftas (l : Fin (n + 1)) : Rapid (ftas y t l) := rapid_F _ _ _

theorem sumFrom_ftas (l : Fin (n + 1)) (r : ℕ) :
    sumFrom^[r] (ftas y t l)
      = fun z : ℕ => F ((l : ℤ) - (n : ℤ) + r) t (y (Fin.last n) - y l + z) :=
  sumFrom_iterate_F _ _ _ _

theorem M0_ftas (k l : Fin (n + 1)) :
    M0 (n + 1) (ftas y t) k l = F ((l : ℤ) - (k : ℤ) + 1) t (y (Fin.last n) - y l) := by
  have hk : (k : ℕ) ≤ n := Nat.lt_succ_iff.1 k.isLt
  have h := congrFun (sumFrom_iterate_F ((l : ℤ) - (n : ℤ)) t (y (Fin.last n) - y l)
    (n + 1 - 1 - (k : ℕ) + 1)) 0
  rw [Function.iterate_succ', Function.comp_apply] at h
  rw [M0, Matrix.of_apply]
  have e0 : ∀ g : ℕ → ℝ, sumFrom g 0 = ∑' z, g z := fun g =>
    tsum_congr fun j => by rw [zero_add]
  rw [e0] at h
  refine h.trans ?_
  rw [Nat.cast_zero, add_zero]
  congr 1
  omega

theorem det_M0_ftas (hy : StrictAnti y) : (M0 (n + 1) (ftas y t)).det = 1 := by
  rw [Matrix.det_of_isUpperTriangular]
  · refine prod_eq_one fun k _ => ?_
    rw [M0_ftas, sub_self, zero_add]
    refine F_one_of_nonpos t ?_
    have := hy.antitone (Fin.le_last k)
    omega
  · intro k l hlk
    change l < k at hlk
    rw [M0_ftas]
    have h1 := sub_le_sub_of_strictAnti hy (Fin.le_last l)
    have h2 : (l : ℕ) < k := hlk
    have h3 : (k : ℕ) ≤ n := Nat.lt_succ_iff.1 k.isLt
    simp only [Fin.val_last] at h1
    exact F_eq_zero_of_lt (by omega) t (by omega)

/-- Schütz's matrix in the coordinates `x_k = y_n + z_k`. -/
theorem D_eq_tailMatrix (z : Fin (n + 1) → ℕ) :
    D y t (fun k => y (Fin.last n) + z k) = (tailMatrix (n + 1) (ftas y t) z).det := by
  unfold D
  congr 1
  ext k l
  have hk : (k : ℕ) ≤ n := Nat.lt_succ_iff.1 k.isLt
  rw [schutzMatrix, Matrix.of_apply, tailMatrix, Matrix.of_apply, sumFrom_ftas]
  change _ = F _ t _
  congr 1
  · omega
  · ring

open scoped Classical in
/-- **The determinantal formula of TASEP.** The sum of Schütz's determinant over the
configurations with `x_k ≥ y_n + a_k` is `det (1 - K)`. -/
theorem tsum_D_eq_det (hy : StrictAnti y) (a : ℕ → ℕ) :
    ∑' z : Fin (n + 1) → ℕ, (if StrictAnti z ∧ ∀ k : Fin (n + 1), a k ≤ z k then
        D y t (fun k => y (Fin.last n) + z k) else 0)
      = (1 - Kfin a (n + 1) (ftas y t)).det := by
  have h1 : ∀ z : Fin (n + 1) → ℕ, (if StrictAnti z ∧ ∀ k : Fin (n + 1), a k ≤ z k then
      D y t (fun k => y (Fin.last n) + z k) else 0)
      = W a (n + 1) z * (tailMatrix (n + 1) (ftas y t) z).det := by
    intro z
    unfold W
    rw [D_eq_tailMatrix, ite_mul, one_mul, zero_mul]
  rw [tsum_congr h1, tsum_W_det_eq_det _ _ _ (rapid_ftas y t),
    det_pairing_eq_det_one_sub _ _ _ (rapid_ftas y t) (det_M0_ftas y t hy)]

end Data

end FiniteRangeExclusion.Tasep
