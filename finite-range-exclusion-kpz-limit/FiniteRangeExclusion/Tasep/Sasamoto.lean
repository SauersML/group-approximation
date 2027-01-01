/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FiniteRangeExclusion.Tasep.Andreief
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Mathlib.GroupTheory.Perm.Fin

/-!
# Summing Schütz's determinant

The sum of `det (T^(n-1-k) f_l (x_k))`, `T` the sum from `x` on, over all `x_0 > x_1 > …` with
`x_k ≥ a_k` is one `n × n` determinant `det (∑_z g_k(z) f_l(z))`. This is Sasamoto's identity
followed by Andreief's identity, without interlacing point processes.
-/

@[expose] public section

set_option autoImplicit false

open Finset Equiv

namespace FiniteRangeExclusion.Tasep

/-- The functions that are integrated against `f`. -/
noncomputable def g (a : ℕ → ℕ) : (n : ℕ) → Fin n → ℕ → ℝ
  | 0 => fun k => k.elim0
  | n + 1 => Fin.snoc (α := fun _ => ℕ → ℝ)
      (fun k z => if a n ≤ z then ∑ w ∈ range (z + 1), g a n k w else 0)
      (fun z => if a n ≤ z then 1 else 0)

/-- The signed number of interlacing arrays below the level `z`. -/
noncomputable def V (a : ℕ → ℕ) : (n : ℕ) → (Fin n → ℕ) → ℝ
  | 0, _ => 1
  | n + 1, z => if a n ≤ z 0 then
      (-1) ^ n * ∑ w ∈ Fintype.piFinset (fun i : Fin n => Ioc (z i.castSucc) (z i.succ)), V a n w
    else 0

theorem g_castSucc (a : ℕ → ℕ) (n : ℕ) (k : Fin n) (z : ℕ) :
    g a (n + 1) k.castSucc z = if a n ≤ z then ∑ w ∈ range (z + 1), g a n k w else 0 := by
  rw [g, Fin.snoc_castSucc]

theorem g_last (a : ℕ → ℕ) (n : ℕ) (z : ℕ) :
    g a (n + 1) (Fin.last n) z = if a n ≤ z then 1 else 0 := by
  rw [g, Fin.snoc_last]

theorem abs_g_le (a : ℕ → ℕ) : ∀ (n : ℕ) (k : Fin n) (z : ℕ), |g a n k z| ≤ ((z : ℝ) + 1) ^ n := by
  intro n
  induction n with
  | zero => exact fun k => k.elim0
  | succ n ih =>
    intro k z
    have h1 : (1 : ℝ) ≤ (z : ℝ) + 1 := le_add_of_nonneg_left (Nat.cast_nonneg z)
    induction k using Fin.lastCases with
    | last =>
      rw [g_last]
      split_ifs
      · rw [abs_one]
        exact one_le_pow₀ h1
      · rw [abs_zero]
        positivity
    | cast k =>
      rw [g_castSucc]
      split_ifs
      · refine (abs_sum_le_sum_abs _ _).trans ?_
        have : ∀ w ∈ range (z + 1), |g a n k w| ≤ ((z : ℝ) + 1) ^ n := by
          intro w hw
          refine (ih k w).trans (pow_le_pow_left₀ (by positivity) ?_ _)
          have : w ≤ z := Nat.lt_succ_iff.1 (mem_range.1 hw)
          exact add_le_add_left (Nat.cast_le.2 this) 1
        refine (sum_le_card_nsmul _ _ _ this).trans_eq ?_
        rw [card_range, nsmul_eq_mul, pow_succ']
        push_cast
        ring
      · rw [abs_zero]
        positivity

theorem strictMono_of_interlace {n : ℕ} {z : Fin (n + 1) → ℕ} (hz : StrictMono z) {w : Fin n → ℕ}
    (hw : ∀ i : Fin n, z i.castSucc < w i ∧ w i ≤ z i.succ) : StrictMono w := by
  intro i j hij
  have h1 : z i.succ ≤ z j.castSucc := by
    refine hz.monotone ?_
    rw [Fin.le_def, Fin.val_succ, Fin.val_castSucc]
    exact Nat.succ_le_of_lt hij
  exact ((hw i).2.trans h1).trans_lt (hw j).1

theorem V_eq_det (a : ℕ → ℕ) : ∀ (n : ℕ) (z : Fin n → ℕ), StrictMono z →
    V a n z = (Matrix.of fun i k => g a n k (z i)).det := by
  intro n
  induction n with
  | zero => intro z _; simp [V]
  | succ n ih =>
    intro z hz
    unfold V
    split_ifs with ha
    swap
    · symm
      refine Matrix.det_eq_zero_of_row_eq_zero 0 fun k => ?_
      induction k using Fin.lastCases with
      | last => rw [Matrix.of_apply, g_last, if_neg ha]
      | cast k => rw [Matrix.of_apply, g_castSucc, if_neg ha]
    have hall : ∀ i, a n ≤ z i := fun i => ha.trans (hz.monotone (Fin.zero_le _))
    set A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := Matrix.of fun i k => g a (n + 1) k (z i)
      with hA
    set Bm : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
      Matrix.of (Fin.cons (α := fun _ => Fin (n + 1) → ℝ) (A 0)
        (fun i k => A i.succ k - A i.castSucc k)) with hB
    have hB0 : ∀ k, Bm 0 k = A 0 k := fun k => rfl
    have hBs : ∀ (i : Fin n) k, Bm i.succ k = A i.succ k - A i.castSucc k := by
      intro i k
      simp [hB, Matrix.of_apply, Fin.cons_succ]
    have hAB : A.det = Bm.det := by
      refine Matrix.det_eq_of_forall_row_eq_smul_add_pred (fun _ => 1) (fun k => (hB0 k).symm)
        fun i k => ?_
      rw [hBs, one_mul, sub_add_cancel]
    have hlast : ∀ i, A i (Fin.last n) = 1 := by
      intro i
      rw [hA, Matrix.of_apply, g_last, if_pos (hall i)]
    have hsub : Bm.submatrix Fin.succ Fin.castSucc
        = Matrix.of fun i k => ∑ u ∈ Ioc (z i.castSucc) (z i.succ), g a n k u := by
      ext i k
      have hle : z i.castSucc + 1 ≤ z i.succ + 1 :=
        Nat.succ_le_succ (hz.monotone (Fin.castSucc_lt_succ).le)
      rw [Matrix.submatrix_apply, hBs, Matrix.of_apply, hA, Matrix.of_apply, Matrix.of_apply,
        g_castSucc, g_castSucc, if_pos (hall _), if_pos (hall _),
        ← sum_Ico_eq_sub _ hle, Ico_add_one_add_one_eq_Ioc]
    have hdet : Bm.det = (-1) ^ n * (Bm.submatrix Fin.succ Fin.castSucc).det := by
      rw [Matrix.det_succ_column Bm (Fin.last n), sum_eq_single (0 : Fin (n + 1))]
      · rw [hB0, hlast, Fin.val_zero, zero_add, Fin.val_last, mul_one, Fin.succAbove_last]
        rfl
      · intro i _ hi
        obtain ⟨j, rfl⟩ := Fin.eq_succ_of_ne_zero hi
        rw [hBs, hlast, hlast, sub_self, mul_zero, zero_mul]
      · exact fun h => absurd (mem_univ _) h
    rw [hAB, hdet, hsub]
    congr 1
    have hms := (Matrix.detRowAlternating (R := ℝ) (n := Fin n)).toMultilinearMap.map_sum_finset
      (fun (_ : Fin n) (u : ℕ) (k : Fin n) => g a n k u)
      (fun i : Fin n => Ioc (z i.castSucc) (z i.succ))
    have e : (Matrix.of fun i k => ∑ u ∈ Ioc (z i.castSucc) (z i.succ), g a n k u).det
        = (Matrix.detRowAlternating (R := ℝ) (n := Fin n)).toMultilinearMap
          (fun i => ∑ u ∈ Ioc (z i.castSucc) (z i.succ), fun k => g a n k u) := by
      change _ = Matrix.det _
      congr 1
      ext i k
      rw [Matrix.of_apply, Finset.sum_apply]
    rw [e, hms]
    refine sum_congr rfl fun w hw => ?_
    have hw' : ∀ i : Fin n, z i.castSucc < w i ∧ w i ≤ z i.succ := fun i =>
      mem_Ioc.1 (Fintype.mem_piFinset.1 hw i)
    exact ih w (strictMono_of_interlace hz hw')

theorem abs_V_le (a : ℕ → ℕ) (n : ℕ) (w : Fin n → ℕ) (hw : StrictMono w) :
    |V a n w| ≤ n.factorial * ∏ i, ((w i : ℝ) + 1) ^ n := by
  rw [V_eq_det a n w hw, det_rows]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have h1 : ∀ σ : Perm (Fin n),
      |((Perm.sign σ : ℤ) : ℝ) * ∏ i, g a n (σ i) (w i)| ≤ ∏ i, ((w i : ℝ) + 1) ^ n := by
    intro σ
    have h1 : |((Perm.sign σ : ℤ) : ℝ)| = 1 := by
      rcases Int.units_eq_one_or (Perm.sign σ) with h | h <;> simp [h]
    rw [abs_mul, h1, one_mul, abs_prod]
    exact prod_le_prod₀ (fun i _ => abs_nonneg _) fun i _ => abs_g_le _ _ _ _
  refine (sum_le_sum fun σ _ => h1 σ).trans_eq ?_
  rw [sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]

/-- Raising all thresholds above `t` cuts out the arrays whose left end is above `t`. -/
theorem V_max (a : ℕ → ℕ) (t : ℕ) : ∀ (n : ℕ) (z : Fin n → ℕ), StrictMono z →
    (∀ i, t < z i) → V (fun k => max (a k) (t + 1)) n z = V a n z := by
  intro n
  induction n with
  | zero => intro z _ _; rfl
  | succ n ih =>
    intro z hz ht
    have h0 : (max (a n) (t + 1) ≤ z 0) ↔ a n ≤ z 0 := by
      have := ht 0
      omega
    unfold V
    refine if_congr h0 ?_ rfl
    congr 1
    refine sum_congr rfl fun w hw => ?_
    have hw' : ∀ i : Fin n, z i.castSucc < w i ∧ w i ≤ z i.succ := fun i =>
      mem_Ioc.1 (Fintype.mem_piFinset.1 hw i)
    exact ih w (strictMono_of_interlace hz hw') fun i => (ht _).trans (hw' i).1

theorem V_max_eq_zero (a : ℕ → ℕ) (t n : ℕ) (z : Fin (n + 1) → ℕ) (h : z 0 ≤ t) :
    V (fun k => max (a k) (t + 1)) (n + 1) z = 0 := by
  unfold V
  rw [if_neg]
  omega

/-- The matrix of the rows `T^(n-1-k) f`. -/
noncomputable def tailMatrix (n : ℕ) (f : Fin n → ℕ → ℝ) (x : Fin n → ℕ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun k l => sumFrom^[n - 1 - (k : ℕ)] (f l) (x k)

open scoped Classical in
/-- The indicator of the decreasing configurations above the thresholds. -/
noncomputable def W (a : ℕ → ℕ) (n : ℕ) (x : Fin n → ℕ) : ℝ :=
  if StrictAnti x ∧ ∀ k : Fin n, a k ≤ x k then 1 else 0

theorem abs_W_le (a : ℕ → ℕ) (n : ℕ) (x : Fin n → ℕ) : |W a n x| ≤ 1 := by
  unfold W
  split_ifs <;> simp

theorem summable_left (a : ℕ → ℕ) (n : ℕ) (f : Fin n → ℕ → ℝ) (hf : ∀ l, Rapid (f l)) :
    Summable fun x => W a n x * (tailMatrix n f x).det := by
  have key : Summable fun x : Fin n → ℕ =>
      ∑ σ : Perm (Fin n), ∏ k : Fin n, |sumFrom^[n - 1 - (k : ℕ)] (f (σ k)) (x k)| :=
    summable_sum fun σ _ => summable_pi_prod
      (fun (k : Fin n) z => |sumFrom^[n - 1 - (k : ℕ)] (f (σ k)) z|) (fun _ _ => abs_nonneg _)
      fun k => ((hf _).iterate _).summable_abs
  refine Summable.of_norm_bounded key fun x => ?_
  rw [Real.norm_eq_abs, abs_mul, det_rows]
  refine (mul_le_mul (abs_W_le a n x) (abs_sum_le_sum_abs _ _) (abs_nonneg _)
    zero_le_one).trans_eq ?_
  rw [one_mul]
  refine sum_congr rfl fun σ _ => ?_
  have h1 : |((Perm.sign σ : ℤ) : ℝ)| = 1 := by
    rcases Int.units_eq_one_or (Perm.sign σ) with h | h <;> simp [h]
  rw [abs_mul, h1, one_mul, abs_prod]
  rfl

theorem W_snoc (a : ℕ → ℕ) (n t : ℕ) (x : Fin n → ℕ) :
    W a (n + 1) (Fin.snoc x t) =
      (if a n ≤ t then 1 else 0) * W (fun k => max (a k) (t + 1)) n x := by
  have h : (StrictAnti (Fin.snoc x t : Fin (n + 1) → ℕ) ∧
        ∀ k : Fin (n + 1), a k ≤ (Fin.snoc x t : Fin (n + 1) → ℕ) k)
      ↔ a n ≤ t ∧ (StrictAnti x ∧ ∀ k : Fin n, max (a k) (t + 1) ≤ x k) := by
    constructor
    · rintro ⟨hs, ha⟩
      refine ⟨by simpa using ha (Fin.last n), fun i j hij => ?_, fun k => ?_⟩
      · simpa using hs (Fin.castSucc_lt_castSucc_iff.2 hij)
      · have h1 := hs (Fin.castSucc_lt_last k)
        have h2 := ha k.castSucc
        simp only [Fin.snoc_castSucc, Fin.snoc_last, Fin.val_castSucc] at h1 h2
        omega
    · rintro ⟨ht, hs, ha⟩
      constructor
      · intro i j hij
        induction j using Fin.lastCases with
        | last =>
          induction i using Fin.lastCases with
          | last => exact absurd hij (lt_irrefl _)
          | cast i =>
            rw [Fin.snoc_castSucc, Fin.snoc_last]
            have := ha i
            omega
        | cast j =>
          induction i using Fin.lastCases with
          | last => exact absurd hij (not_lt.2 (Fin.le_last _))
          | cast i =>
            rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
            exact hs (Fin.castSucc_lt_castSucc_iff.1 hij)
      · intro k
        induction k using Fin.lastCases with
        | last => simpa using ht
        | cast k =>
          rw [Fin.snoc_castSucc, Fin.val_castSucc]
          exact (le_max_left _ _).trans (ha k)
  unfold W
  rw [if_congr h rfl rfl, ite_and, ite_mul, one_mul, zero_mul]

/-- The matrix with the rows `T f (w_i)` and the last row `f t`. -/
noncomputable def mixMatrix (n : ℕ) (f : Fin (n + 1) → ℕ → ℝ) (w : Fin n → ℕ) (t : ℕ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.of (Fin.snoc (α := fun _ => Fin (n + 1) → ℝ)
    (fun i l => sumFrom (f l) (w i)) (fun l => f l t))

/-- Expansion of the determinant of `n + 1` particles along the last one. -/
theorem det_tailMatrix_snoc (n : ℕ) (f : Fin (n + 1) → ℕ → ℝ) (x : Fin n → ℕ) (t : ℕ) :
    (tailMatrix (n + 1) f (Fin.snoc x t)).det
      = ∑ j : Fin (n + 1), (-1) ^ (n + (j : ℕ)) * f j t
        * (tailMatrix n (fun l => sumFrom (f (j.succAbove l))) x).det := by
  rw [Matrix.det_succ_row _ (Fin.last n)]
  refine sum_congr rfl fun j _ => ?_
  rw [Fin.val_last, Fin.succAbove_last]
  congr 2
  · simp [tailMatrix]
  · congr 1
    ext k l
    have hk : (k : ℕ) < n := k.isLt
    have e : n + 1 - 1 - (k : ℕ) = (n - 1 - (k : ℕ)) + 1 := by omega
    simp only [tailMatrix, Matrix.submatrix_apply, Matrix.of_apply, Fin.snoc_castSucc,
      Fin.val_castSucc]
    rw [e, Function.iterate_succ_apply]

theorem det_mixMatrix (n : ℕ) (f : Fin (n + 1) → ℕ → ℝ) (w : Fin n → ℕ) (t : ℕ) :
    (mixMatrix n f w t).det
      = ∑ j : Fin (n + 1), (-1) ^ (n + (j : ℕ)) * f j t
        * (Matrix.of fun i l => sumFrom (f (j.succAbove l)) (w i)).det := by
  rw [Matrix.det_succ_row _ (Fin.last n)]
  refine sum_congr rfl fun j _ => ?_
  rw [Fin.val_last, Fin.succAbove_last]
  congr 2
  · simp [mixMatrix]
  · congr 1
    ext k l
    simp [mixMatrix]

end FiniteRangeExclusion.Tasep
