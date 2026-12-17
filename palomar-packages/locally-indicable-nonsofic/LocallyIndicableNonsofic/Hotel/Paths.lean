/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LocallyIndicableNonsofic.Hotel.Hidden
public import LocallyIndicableNonsofic.Recover
public import Mathlib

/-!
# Four pieces in a row, and fine lists

`v` is an orthogonal list with squared norms `a`; norms are plain, so probabilities are multiplied by `d`.
A row `l, j, i, h` is good if one of the pieces `v l`, `v j`, `v i` is at most as large as `v h`.

* `five_eighths_le`: a row is good with probability at least `5/8`;
* `sum_low_le`: for each `h`, the products `v l * v j * v i` of the good rows are finely cut, compared with `v h`:
  for each matrix `M` the sum of `|M z| ^ 2` over these products `z` is at most `3 * a h * |M| ^ 2`.
-/

@[expose] public section

namespace LocallyIndicableNonsofic.Hotel

open Matrix
open scoped ComplexOrder

set_option linter.unusedSectionVars false

noncomputable section

variable {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] {v : ι → Mat d} {a : ι → ℝ}

/-! ### Step 1. Four pieces in a row -/

/-- The weight of the row `l, j, i, h`. -/
def path (v : ι → Mat d) (l j i h : ι) : ℝ := fsq (v l * v j * v i * v h)

theorem path_nonneg (v : ι → Mat d) (l j i h : ι) : 0 ≤ path v l j i h := fsq_nonneg _

/-- A row and its reverse are equally likely. -/
theorem path_rev (hv : IsOrth v a) (l j i h : ι) : path v l j i h = path v h i j l := by
  rw [path, path, ← fsq_conjTranspose]
  simp only [conjTranspose_mul, hv.herm, Matrix.mul_assoc]

/-- The sum over all rows. -/
def quad (f : ι → ι → ι → ι → ℝ) : ℝ := ∑ l, ∑ j, ∑ i, ∑ h, f l j i h

theorem quad_add (f g : ι → ι → ι → ι → ℝ) :
    quad (fun l j i h => f l j i h + g l j i h) = quad f + quad g := by
  simp only [quad, Finset.sum_add_distrib]

theorem quad_mono {f g : ι → ι → ι → ι → ℝ} (h : ∀ l j i h, f l j i h ≤ g l j i h) : quad f ≤ quad g :=
  Finset.sum_le_sum fun l _ => Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun i _ =>
    Finset.sum_le_sum fun k _ => h l j i k

theorem quad_swap (f : ι → ι → ι → ι → ℝ) : quad f = ∑ h, ∑ i, ∑ j, ∑ l, f l j i h := by
  calc quad f = ∑ h, ∑ l, ∑ i, ∑ j, f l j i h := sum_four_comm f
    _ = ∑ h, ∑ i, ∑ l, ∑ j, f l j i h := Finset.sum_congr rfl fun h _ => Finset.sum_comm
    _ = ∑ h, ∑ i, ∑ j, ∑ l, f l j i h :=
        Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun i _ => Finset.sum_comm

theorem quad_rev (f : ι → ι → ι → ι → ℝ) : quad f = quad fun l j i h => f h i j l := quad_swap f

theorem quad_path (hv : IsOrth v a) : quad (path v) = d := by
  have h1 : ∀ x : Mat d, ∑ i, fsq (x * v i) = fsq x := sum_fsq_list_mul hv.right
  simp only [quad, path, h1]
  exact hv.full.sum_fsq

/-- The weight of the pair `i, h` if `v i` is at most as large as `v h`. -/
def ordered (v : ι → Mat d) (a : ι → ℝ) (i h : ι) : ℝ := if a i ≤ a h then fsq (v i * v h) else 0

/-- Neighbours are in the right order at least half of the time. -/
theorem half_le_ordered (hv : IsOrth v a) : (d : ℝ) / 2 ≤ ∑ i, ∑ h, ordered v a i h := by
  have h1 : ∑ i, ∑ h, ordered v a i h = ∑ i, ∑ h, ordered v a h i := Finset.sum_comm
  have h2 : ∑ i, ∑ h, fsq (v i * v h) = d := by
    simp only [sum_fsq_list_mul hv.right]
    exact hv.full.sum_fsq
  have h3 : ∑ i, ∑ h, fsq (v i * v h) ≤ ∑ i, ∑ h, (ordered v a i h + ordered v a h i) := by
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun h _ => ?_
    have h4 := fsq_nonneg (v i * v h)
    have h5 : fsq (v h * v i) = fsq (v i * v h) := fsq_mul_comm_herm (hv.herm h) (hv.herm i)
    unfold ordered
    rw [h5]
    rcases le_total (a i) (a h) with h6 | h6
    · rw [ite_eq_left h6]
      split_ifs <;> linarith
    · rw [ite_eq_left h6]
      split_ifs <;> linarith
  simp only [Finset.sum_add_distrib] at h3
  linarith

/-- The pairs in the right order. -/
def small (a : ι → ℝ) : Finset (ι × ι) := Finset.univ.filter fun β => a β.1 ≤ a β.2

theorem sum_small (a : ι → ℝ) (f : ι × ι → ℝ) :
    ∑ β ∈ small a, f β = ∑ i, ∑ h, if a i ≤ a h then f (i, h) else 0 := by
  rw [small, Finset.sum_filter]
  exact Fintype.sum_prod_type _

/-- `v i * v h * v h * v i`. -/
def sandwich (v : ι → Mat d) (β : ι × ι) : Mat d := v β.1 * v β.2 * (v β.1 * v β.2)ᴴ

theorem ip_sandwich (hv : IsOrth v a) (β γ : ι × ι) :
    ip (sandwich v β) (sandwich v γ) = path v γ.2 γ.1 β.1 β.2 := by
  rw [sandwich, sandwich, ip_self_mul, path, conjTranspose_mul, hv.herm, hv.herm, ← Matrix.mul_assoc]

theorem trace_sandwich (v : ι → Mat d) (β : ι × ι) :
    (trace (sandwich v β)).re = fsq (v β.1 * v β.2) := by
  rw [fsq_eq_ip, ip_eq_trace', sandwich]

/-- By Cauchy--Schwarz, both ends of the row are in the right order at least a quarter of the time. -/
theorem quarter_le (hv : IsOrth v a) :
    (d : ℝ) / 4 ≤ ∑ β ∈ small a, ∑ γ ∈ small a, path v γ.2 γ.1 β.1 β.2 := by
  have h3 : (d : ℝ) / 2 ≤ (trace (∑ β : small a, sandwich v β)).re := by
    calc (d : ℝ) / 2 ≤ ∑ i, ∑ h, ordered v a i h := half_le_ordered hv
      _ = ∑ β ∈ small a, fsq (v β.1 * v β.2) := (sum_small a fun β => fsq (v β.1 * v β.2)).symm
      _ = ∑ β : small a, fsq (v (β : ι × ι).1 * v (β : ι × ι).2) :=
          (Finset.sum_coe_sort (small a) fun β => fsq (v β.1 * v β.2)).symm
      _ = (trace (∑ β : small a, sandwich v β)).re := by
          rw [trace_sum, Complex.re_sum]
          exact Finset.sum_congr rfl fun β _ => (trace_sandwich v β).symm
  have h4 := trace_sq_le (∑ β : small a, sandwich v β)
  have h5 : fsq (∑ β : small a, sandwich v β)
      = ∑ β ∈ small a, ∑ γ ∈ small a, path v γ.2 γ.1 β.1 β.2 := by
    calc fsq (∑ β : small a, sandwich v β)
        = ∑ β : small a, ∑ γ : small a,
            path v (γ : ι × ι).2 (γ : ι × ι).1 (β : ι × ι).1 (β : ι × ι).2 := by
          rw [fsq_eq_ip, ip_sum_right]
          refine Finset.sum_congr rfl fun β _ => ?_
          rw [ip_comm, ip_sum_right]
          exact Finset.sum_congr rfl fun γ _ => ip_sandwich hv β γ
      _ = ∑ β : small a, ∑ γ ∈ small a, path v γ.2 γ.1 (β : ι × ι).1 (β : ι × ι).2 :=
          Finset.sum_congr rfl fun β _ => Finset.sum_coe_sort (small a) fun γ =>
            path v γ.2 γ.1 (β : ι × ι).1 (β : ι × ι).2
      _ = _ := Finset.sum_coe_sort (small a) fun β => ∑ γ ∈ small a, path v γ.2 γ.1 β.1 β.2
  rw [Fintype.card_fin, h5] at h4
  have h6 : 0 ≤ ∑ β ∈ small a, ∑ γ ∈ small a, path v γ.2 γ.1 β.1 β.2 :=
    Finset.sum_nonneg fun β _ => Finset.sum_nonneg fun γ _ => path_nonneg v _ _ _ _
  rcases (Nat.cast_nonneg (α := ℝ) d).eq_or_lt with h0 | h0
  · rw [← h0, zero_div]
    exact h6
  · refine le_of_mul_le_mul_left ?_ h0
    have h7 := pow_le_pow_left₀ (div_nonneg h0.le zero_le_two) h3 2
    calc (d : ℝ) * (d / 4) = (d / 2) ^ 2 := by ring
      _ ≤ _ := h7.trans h4

/-- The bad rows: the last piece `v h` is smaller than the other three. -/
def bad (v : ι → Mat d) (a : ι → ℝ) (l j i h : ι) : ℝ :=
  if a h < a i ∧ a h < a j ∧ a h < a l then path v l j i h else 0

/-- The rows in which both ends are in the right order. -/
def inner (v : ι → Mat d) (a : ι → ℝ) (l j i h : ι) : ℝ :=
  if a i ≤ a h then if a j ≤ a l then path v l j i h else 0 else 0

/-- The good rows. -/
def good (v : ι → Mat d) (a : ι → ℝ) (l j i h : ι) : ℝ :=
  if a i ≤ a h ∨ a j ≤ a h ∨ a l ≤ a h then path v l j i h else 0

theorem quad_inner (v : ι → Mat d) (a : ι → ℝ) :
    quad (inner v a) = ∑ β ∈ small a, ∑ γ ∈ small a, path v γ.2 γ.1 β.1 β.2 := by
  calc quad (inner v a) = ∑ h, ∑ i, ∑ j, ∑ l, inner v a l j i h := quad_swap _
    _ = ∑ i, ∑ h, ∑ j, ∑ l, inner v a l j i h := Finset.sum_comm
    _ = ∑ i, ∑ h, if a i ≤ a h then ∑ γ ∈ small a, path v γ.2 γ.1 i h else 0 := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun h _ => ?_
        rw [sum_small a fun γ => path v γ.2 γ.1 i h]
        by_cases hβ : a i ≤ a h
        · simp only [inner, ite_eq_left hβ]
        · simp only [inner, ite_eq_right hβ, Finset.sum_const_zero]
    _ = _ := (sum_small a fun β => ∑ γ ∈ small a, path v γ.2 γ.1 β.1 β.2).symm

theorem good_add_bad (v : ι → Mat d) (a : ι → ℝ) (l j i h : ι) :
    good v a l j i h + bad v a l j i h = path v l j i h := by
  unfold good bad
  by_cases c : a i ≤ a h ∨ a j ≤ a h ∨ a l ≤ a h
  · have c' : ¬(a h < a i ∧ a h < a j ∧ a h < a l) := fun e =>
      c.elim (not_le.2 e.1) fun c => c.elim (not_le.2 e.2.1) (not_le.2 e.2.2)
    rw [ite_eq_left c, ite_eq_right c', add_zero]
  · have c1 := not_or.1 c
    have c2 := not_or.1 c1.2
    rw [ite_eq_right c, ite_eq_left ⟨not_le.1 c1.1, not_le.1 c2.1, not_le.1 c2.2⟩, zero_add]

/-- If both ends are in the right order, then neither the row nor its reverse is bad; and they are never both bad. -/
theorem three_events (hv : IsOrth v a) (l j i h : ι) :
    bad v a l j i h + bad v a h i j l + inner v a l j i h ≤ path v l j i h := by
  have h0 := path_nonneg v l j i h
  unfold bad inner
  rw [← path_rev hv l j i h]
  by_cases c1 : a h < a i ∧ a h < a j ∧ a h < a l
  · have c2 : ¬(a l < a j ∧ a l < a i ∧ a l < a h) := fun c => lt_asymm c1.2.2 c.2.2
    rw [ite_eq_left c1, ite_eq_right c2, ite_eq_right (not_le.2 c1.1)]
    linarith
  · rw [ite_eq_right c1]
    by_cases c2 : a l < a j ∧ a l < a i ∧ a l < a h
    · rw [ite_eq_left c2, ite_eq_right (not_le.2 c2.1), ite_self]
      linarith
    · rw [ite_eq_right c2]
      split_ifs <;> linarith

/-- The products `v l * v j * v i` for which the row `l, j, i, h` is good. -/
def low (a : ι → ℝ) (h : ι) : Finset ((ι × ι) × ι) :=
  Finset.univ.filter fun p => a p.2 ≤ a h ∨ a p.1.2 ≤ a h ∨ a p.1.1 ≤ a h

theorem quad_good (v : ι → Mat d) (a : ι → ℝ) :
    ∑ h, ∑ p ∈ low a h, fsq (cube v p * v h) = quad (good v a) := by
  calc ∑ h, ∑ p ∈ low a h, fsq (cube v p * v h) = ∑ h, ∑ l, ∑ j, ∑ i, good v a l j i h := by
        refine Finset.sum_congr rfl fun h _ => ?_
        rw [low, Finset.sum_filter, Fintype.sum_prod_type, Fintype.sum_prod_type]
        rfl
    _ = ∑ l, ∑ h, ∑ j, ∑ i, good v a l j i h := Finset.sum_comm
    _ = ∑ l, ∑ j, ∑ h, ∑ i, good v a l j i h := Finset.sum_congr rfl fun l _ => Finset.sum_comm
    _ = quad (good v a) :=
        Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j _ => Finset.sum_comm

/-- **Step 1.**  A row is good with probability at least `5/8`. -/
theorem five_eighths_le (hv : IsOrth v a) :
    5 / 8 * (d : ℝ) ≤ ∑ h, ∑ p ∈ low a h, fsq (cube v p * v h) := by
  have h1 : quad (bad v a) = quad fun l j i h => bad v a h i j l := quad_rev _
  have h2 : quad (bad v a) + quad (fun l j i h => bad v a h i j l) + quad (inner v a)
      ≤ quad (path v) := by
    rw [← quad_add, ← quad_add]
    exact quad_mono (three_events hv)
  have h3 : quad (good v a) + quad (bad v a) = quad (path v) :=
    (quad_add _ _).symm.trans (congrArg quad (funext fun l => funext fun j => funext fun i =>
      funext fun h => good_add_bad v a l j i h))
  have h4 := quarter_le hv
  rw [← quad_inner] at h4
  have h5 := quad_path hv
  rw [quad_good]
  linarith

/-! ### Step 2. Fine lists -/

section general

variable {k n κ : Type*} [Fintype k] [Fintype n] [Fintype κ]

/-- Bessel's inequality for the members of an orthogonal list. -/
theorem bessel_vecM [DecidableEq κ] {w : κ → Mat d} {b : κ → ℝ} (hb : ∀ i, 0 < b i)
    (hw : (colMat w)ᴴ * colMat w = diagonal fun i => (b i : ℂ)) (M : Matrix k (Vx d) ℂ) :
    ∑ i, (b i)⁻¹ * fsq (M * vecM (w i)) ≤ fsq M := by
  refine le_trans (le_of_eq ?_) (bessel hb hw M)
  exact Finset.sum_congr rfl fun i _ => by rw [fsq_mul_vecM M w i]

theorem sum_Rm_mul_conj {z : κ → Mat d} (hz : ∑ i, (z i)ᴴ * z i = 1) :
    ∑ i, Rm (z i) * (Rm (z i))ᴴ = 1 := by
  simp only [Rm_conj, ← Rm_mul]
  rw [← Rm_sum, hz, Rm_one]

theorem Rm_mul_vecM (z x : Mat d) : Rm z * vecM x = vecM (x * z) := Rm_mul_col _ _

end general

/-- The products of the good rows are finely cut, compared with `v h`. -/
theorem sum_low_le (hv : IsOrth v a) {k : Type*} [Fintype k] (M : Matrix k (Vx d) ℂ) (h : ι) :
    ∑ p ∈ low a h, fsq (M * vecM (cube v p)) ≤ 3 * a h * fsq M := by
  have hf : ∀ p, 0 ≤ fsq (M * vecM (cube v p)) := fun p => fsq_nonneg _
  -- the last factor is small
  have h1 : ∑ p : (ι × ι) × ι, (a p.2)⁻¹ * fsq (M * vecM (cube v p)) ≤ fsq M := by
    have h2 : ∀ q : ι × ι, ∑ i, (a i)⁻¹ * fsq (M * vecM (cube v (q, i))) ≤ fsq (M * Lm (lmul v v q)) := by
      intro q
      refine le_trans (le_of_eq ?_) (bessel_vecM hv.pos hv.gram (M * Lm (lmul v v q)))
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Matrix.mul_assoc M, Lm_mul_vecM]
      rfl
    rw [Fintype.sum_prod_type]
    refine (Finset.sum_le_sum fun q _ => h2 q).trans_eq ?_
    exact sum_fsq_mul_right (fun q => Lm (lmul v v q))
      (sum_Lm_mul_conj (z := lmul v v) (hv.full.lmul hv.full).2) M
  -- the factor in the middle is small
  have h7 : ∑ p : (ι × ι) × ι, (a p.1.2)⁻¹ * fsq (M * vecM (cube v p)) ≤ fsq M := by
    have h8 : ∀ q : ι × ι, ∑ j, (a j)⁻¹ * fsq (M * vecM (cube v ((q.1, j), q.2)))
        ≤ fsq (M * Lm (v q.1) * Rm (v q.2)) := by
      intro q
      refine le_trans (le_of_eq ?_) (bessel_vecM hv.pos hv.gram (M * Lm (v q.1) * Rm (v q.2)))
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Matrix.mul_assoc (M * Lm (v q.1)), Rm_mul_vecM, Matrix.mul_assoc M, Lm_mul_vecM]
      show (a j)⁻¹ * fsq (M * vecM (v q.1 * v j * v q.2)) = (a j)⁻¹ * fsq (M * vecM (v q.1 * (v j * v q.2)))
      rw [Matrix.mul_assoc (v q.1)]
    have h9 : ∑ p : (ι × ι) × ι, (a p.1.2)⁻¹ * fsq (M * vecM (cube v p))
        = ∑ q : ι × ι, ∑ j, (a j)⁻¹ * fsq (M * vecM (cube v ((q.1, j), q.2))) := by
      simp only [Fintype.sum_prod_type]
      exact Finset.sum_congr rfl fun l _ => Finset.sum_comm
    rw [h9]
    refine (Finset.sum_le_sum fun q _ => h8 q).trans_eq ?_
    rw [Fintype.sum_prod_type]
    calc ∑ l, ∑ i, fsq (M * Lm (v l) * Rm (v i)) = ∑ l, fsq (M * Lm (v l)) :=
          Finset.sum_congr rfl fun l _ =>
            sum_fsq_mul_right (fun i => Rm (v i)) (sum_Rm_mul_conj hv.left) (M * Lm (v l))
      _ = fsq M := sum_fsq_mul_right (fun l => Lm (v l)) (sum_Lm_mul_conj hv.right) M
  -- the first factor is small
  have h3 : ∑ p : (ι × ι) × ι, (a p.1.1)⁻¹ * fsq (M * vecM (cube v p)) ≤ fsq M := by
    have h4 : ∀ q : ι × ι,
        ∑ l, (a l)⁻¹ * fsq (M * vecM (cube v ((l, q.1), q.2))) ≤ fsq (M * Rm (lmul v v q)) := by
      intro q
      refine le_trans (le_of_eq ?_) (bessel_vecM hv.pos hv.gram (M * Rm (lmul v v q)))
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Matrix.mul_assoc M, Rm_mul_vecM]
      show (a l)⁻¹ * fsq (M * vecM (v l * v q.1 * v q.2)) = (a l)⁻¹ * fsq (M * vecM (v l * (v q.1 * v q.2)))
      rw [Matrix.mul_assoc (v l)]
    have h5 : ∑ p : (ι × ι) × ι, (a p.1.1)⁻¹ * fsq (M * vecM (cube v p))
        = ∑ q : ι × ι, ∑ l, (a l)⁻¹ * fsq (M * vecM (cube v ((l, q.1), q.2))) := by
      simp only [Fintype.sum_prod_type]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_comm
    rw [h5]
    refine (Finset.sum_le_sum fun q _ => h4 q).trans_eq ?_
    exact sum_fsq_mul_right (fun q => Rm (lmul v v q))
      (sum_Rm_mul_conj (z := lmul v v) (hv.full.lmul hv.full).1) M
  have h6 : ∀ p : (ι × ι) × ι,
      (if a p.2 ≤ a h ∨ a p.1.2 ≤ a h ∨ a p.1.1 ≤ a h then fsq (M * vecM (cube v p)) else 0)
        ≤ a h * ((a p.2)⁻¹ * fsq (M * vecM (cube v p)))
          + (a h * ((a p.1.2)⁻¹ * fsq (M * vecM (cube v p)))
            + a h * ((a p.1.1)⁻¹ * fsq (M * vecM (cube v p)))) := by
    intro p
    have g : ∀ i, 0 ≤ a h * ((a i)⁻¹ * fsq (M * vecM (cube v p))) := fun i =>
      mul_nonneg (hv.pos h).le (mul_nonneg (inv_nonneg.2 (hv.pos i).le) (hf p))
    have g' : ∀ i, a i ≤ a h →
        fsq (M * vecM (cube v p)) ≤ a h * ((a i)⁻¹ * fsq (M * vecM (cube v p))) := fun i hi => by
      rw [← mul_assoc]
      refine le_mul_of_one_le_left (hf p) ?_
      rw [← div_eq_mul_inv]
      exact (one_le_div (hv.pos i)).2 hi
    split_ifs with c
    · rcases c with c | c | c
      · linarith [g' _ c, g p.1.1, g p.1.2]
      · linarith [g' _ c, g p.2, g p.1.1]
      · linarith [g' _ c, g p.2, g p.1.2]
    · exact add_nonneg (g _) (add_nonneg (g _) (g _))
  rw [low, Finset.sum_filter]
  refine (Finset.sum_le_sum fun p _ => h6 p).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
  linarith [mul_le_mul_of_nonneg_left h1 (hv.pos h).le, mul_le_mul_of_nonneg_left h3 (hv.pos h).le,
    mul_le_mul_of_nonneg_left h7 (hv.pos h).le]

end

end LocallyIndicableNonsofic.Hotel
