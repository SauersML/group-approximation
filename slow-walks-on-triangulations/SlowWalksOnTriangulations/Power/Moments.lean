/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SlowWalksOnTriangulations.Power.Average
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Exponential moments of many functions at once

Let `e 0, …, e (n - 1)` be functions of trees which at a new root become smaller than the sum of the
two old values, `e i (a △ b) = exp (-d) * (e i a + e i b)`, and let `p i` be functions with
`p i (a △ b) = p i a + p i b - d` for the same `d = d i a b ≥ 0`. Then
`part i = exp (e (i + 1) + … + e (n - 1)) * (exp (e i) - 1) * exp (-p i)`
satisfies at each root an inequality without any `d` (`part_node_le`). So the mean value of `part i`
is bounded by induction on the size of the trees (`avTo_part_le`), if the mean value of `exp (-p i)`
is a little below 1 and if the exponential functions themselves are bounded by the functions
`part i`. In this way the exponential moments of all `e i` come out together, `av_up_sub_one_le`.
-/

@[expose] public section

set_option autoImplicit false

namespace SlowWalksOnTriangulations.Power

open Finset Real
open scoped BinaryTree

/-- `exp` is convex: between 0 and `y` it lies below the chord. -/
theorem exp_mul_sub_one_le {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) (y : ℝ) :
    exp (s * y) - 1 ≤ s * (exp y - 1) := by
  have e1 : exp y = exp (s * y) * exp ((1 - s) * y) := by
    rw [← exp_add]
    congr 1
    ring
  have e2 : exp (s * y) * exp (-(s * y)) = 1 := by
    rw [← exp_add, add_neg_cancel, exp_zero]
  have h2 := mul_nonneg h0 (sub_nonneg.2 (add_one_le_exp ((1 - s) * y)))
  have h3 := mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 (add_one_le_exp (-(s * y))))
  have h4 := mul_nonneg (exp_pos (s * y)).le (add_nonneg h2 h3)
  have e3 : exp (s * y) * (s * (exp ((1 - s) * y) - ((1 - s) * y + 1)) +
      (1 - s) * (exp (-(s * y)) - (-(s * y) + 1))) = s * (exp y - 1) - (exp (s * y) - 1) := by
    rw [e1]
    linear_combination (1 - s) * e2
  rw [e3] at h4
  linarith

/-- The exponential function of `e h + … + e (n - 1)`. -/
noncomputable def up (e : ℕ → BinaryTree Unit → ℝ) (n h : ℕ) (t : BinaryTree Unit) : ℝ :=
  exp (∑ i ∈ Ico h n, e i t)

/-- `exp (e (i + 1) + … + e (n - 1)) * (exp (e i) - 1) * exp (-p i)`. -/
noncomputable def part (e p : ℕ → BinaryTree Unit → ℝ) (n i : ℕ) (t : BinaryTree Unit) : ℝ :=
  up e n (i + 1) t * (exp (e i t) - 1) * exp (-(p i t))

section Up

variable {e : ℕ → BinaryTree Unit → ℝ} {n : ℕ}

theorem up_pos (h : ℕ) (t : BinaryTree Unit) : 0 < up e n h t := exp_pos _

theorem up_top (t : BinaryTree Unit) : up e n n t = 1 := by
  rw [up, Ico_self, sum_empty, exp_zero]

theorem one_le_up (he : ∀ i t, 0 ≤ e i t) (h : ℕ) (t : BinaryTree Unit) : 1 ≤ up e n h t :=
  one_le_exp (sum_nonneg fun i _ => he i t)

theorem up_eq {h : ℕ} (hh : h < n) (t : BinaryTree Unit) :
    up e n h t = up e n (h + 1) t * exp (e h t) := by
  rw [up, up, sum_eq_sum_Ico_succ_bot hh, add_comm, exp_add]

theorem up_anti (he : ∀ i t, 0 ≤ e i t) {h h' : ℕ} (hh : h ≤ h') (t : BinaryTree Unit) :
    up e n h' t ≤ up e n h t :=
  exp_le_exp.2 (sum_le_sum_of_subset_of_nonneg (Ico_subset_Ico hh le_rfl) fun i _ _ => he i t)

theorem up_sub_one {h : ℕ} (hh : h ≤ n) (t : BinaryTree Unit) :
    up e n h t - 1 = ∑ j ∈ Ico h n, up e n (j + 1) t * (exp (e j t) - 1) := by
  have h1 : ∀ j ∈ Ico h n, up e n (j + 1) t * (exp (e j t) - 1) =
      up e n j t - up e n (j + 1) t := by
    intro j hj
    rw [up_eq (mem_Ico.1 hj).2 t]
    ring
  rw [sum_congr rfl h1, sum_Ico_eq_sum_range]
  have h2 := sum_range_sub' (fun j => up e n (h + j) t) (n - h)
  have h3 : up e n (h + (n - h)) t = 1 := by
    rw [Nat.add_sub_cancel' hh, up_top]
  simp only [h3, add_zero] at h2
  exact h2.symm

theorem up_node_le {d : ℕ → BinaryTree Unit → BinaryTree Unit → ℝ} (he : ∀ i t, 0 ≤ e i t)
    (hd : ∀ i a b, 0 ≤ d i a b)
    (he2 : ∀ i a b, e i (a △ b) = exp (-(d i a b)) * (e i a + e i b)) (h : ℕ)
    (a b : BinaryTree Unit) : up e n h (a △ b) ≤ up e n h a * up e n h b := by
  rw [up, up, up, ← exp_add, ← sum_add_distrib]
  refine exp_le_exp.2 (sum_le_sum fun i _ => ?_)
  rw [he2]
  exact mul_le_of_le_one_left (add_nonneg (he i a) (he i b))
    (exp_le_one_iff.2 (neg_nonpos.2 (hd i a b)))

end Up

section Part

variable {e p : ℕ → BinaryTree Unit → ℝ} {n : ℕ}
  {d : ℕ → BinaryTree Unit → BinaryTree Unit → ℝ}

theorem part_nonneg (he : ∀ i t, 0 ≤ e i t) (i : ℕ) (t : BinaryTree Unit) : 0 ≤ part e p n i t :=
  mul_nonneg (mul_nonneg (up_pos _ _).le (sub_nonneg.2 (one_le_exp (he i t)))) (exp_pos _).le

/-- **The inequality at a root.** The numbers `d i a b` have gone. -/
theorem part_node_le (he : ∀ i t, 0 ≤ e i t) (hd : ∀ i a b, 0 ≤ d i a b)
    (he2 : ∀ i a b, e i (a △ b) = exp (-(d i a b)) * (e i a + e i b))
    (hp2 : ∀ i a b, p i (a △ b) = p i a + p i b - d i a b) (i : ℕ) (a b : BinaryTree Unit) :
    part e p n i (a △ b) ≤
      part e p n i a * (up e n (i + 1) b * exp (-(p i b))) +
        up e n (i + 1) a * exp (-(p i a)) * part e p n i b +
          part e p n i a * part e p n i b := by
  have h1 := up_node_le (n := n) he hd he2 (i + 1) a b
  have h2 := exp_mul_sub_one_le (exp_pos (-(d i a b))).le
    (exp_le_one_iff.2 (neg_nonpos.2 (hd i a b))) (e i a + e i b)
  have h3 : exp (-(p i (a △ b))) = exp (-(p i a)) * exp (-(p i b)) * exp (d i a b) := by
    rw [hp2, ← exp_add, ← exp_add]
    congr 1
    ring
  have h4 : exp (-(d i a b)) * exp (d i a b) = 1 := by
    rw [← exp_add, neg_add_cancel, exp_zero]
  have h5 : 0 ≤ exp (e i (a △ b)) - 1 := sub_nonneg.2 (one_le_exp (he i _))
  have h6 : exp (e i (a △ b)) - 1 ≤ exp (-(d i a b)) * (exp (e i a) * exp (e i b) - 1) := by
    rw [he2, ← exp_add]
    exact h2
  have h7 := mul_le_mul h1 h6 h5 (mul_nonneg (up_pos (e := e) (n := n) (i + 1) a).le
    (up_pos (e := e) (n := n) (i + 1) b).le)
  have h8 := mul_le_mul_of_nonneg_right h7 (exp_pos (-(p i (a △ b)))).le
  rw [part]
  refine h8.trans (le_of_eq ?_)
  rw [h3, part, part]
  linear_combination up e n (i + 1) a * up e n (i + 1) b * (exp (e i a) * exp (e i b) - 1) *
    exp (-(p i a)) * exp (-(p i b)) * h4

variable {ε Y Z : ℕ → ℝ} {β : ℕ → ℕ → ℝ}

/-- The exponential functions are bounded by the functions `part`. -/
theorem avTo_up_sub_one_le (he : ∀ i t, 0 ≤ e i t) (hβ : ∀ i j, 0 ≤ β i j) (hY : ∀ i, 0 ≤ Y i)
    (hpt : ∀ j < n, ∀ t, up e n (j + 1) t * (exp (e j t) - 1) ≤
      ∑ i ∈ range (j + 1), β i j * part e p n i t)
    (hZ : ∀ h, h ≤ n → ∑ j ∈ Ico h n, ∑ i ∈ range (j + 1), β i j * Y i ≤ Z h) {L : ℕ}
    (hL : ∀ i < n, avTo L (part e p n i) ≤ ENNReal.ofReal (Y i)) {h : ℕ} (hh : h ≤ n) :
    avTo L (fun t => up e n h t - 1) ≤ ENNReal.ofReal (Z h) := by
  have h0 : ∀ j, ∀ i ∈ range (j + 1), ∀ t, 0 ≤ β i j * part e p n i t := fun j i _ t =>
    mul_nonneg (hβ i j) (part_nonneg he i t)
  calc avTo L (fun t => up e n h t - 1)
      ≤ avTo L (fun t => ∑ j ∈ Ico h n, ∑ i ∈ range (j + 1), β i j * part e p n i t) :=
        avTo_mono L fun t => by
          rw [up_sub_one hh t]
          exact sum_le_sum fun j hj => hpt j (mem_Ico.1 hj).2 t
    _ = ∑ j ∈ Ico h n, ∑ i ∈ range (j + 1), ENNReal.ofReal (β i j) * avTo L (part e p n i) := by
        rw [avTo_sum L (Ico h n) (f := fun j t => ∑ i ∈ range (j + 1), β i j * part e p n i t)
          fun j _ t => sum_nonneg fun i hi => h0 j i hi t]
        refine sum_congr rfl fun j _ => ?_
        rw [avTo_sum L (range (j + 1)) (f := fun i t => β i j * part e p n i t) (h0 j)]
        exact sum_congr rfl fun i _ => avTo_const_mul L (hβ i j) _
    _ ≤ ∑ j ∈ Ico h n, ∑ i ∈ range (j + 1), ENNReal.ofReal (β i j * Y i) := by
        refine sum_le_sum fun j hj => sum_le_sum fun i hi => ?_
        rw [ENNReal.ofReal_mul (hβ i j)]
        have h1 := (mem_Ico.1 hj).2
        have h2 := mem_range.1 hi
        exact mul_le_mul' le_rfl (hL i (by omega))
    _ = ENNReal.ofReal (∑ j ∈ Ico h n, ∑ i ∈ range (j + 1), β i j * Y i) := by
        rw [ENNReal.ofReal_sum_of_nonneg (f := fun j => ∑ i ∈ range (j + 1), β i j * Y i)
          fun j _ => sum_nonneg fun i _ => mul_nonneg (hβ i j) (hY i)]
        exact sum_congr rfl fun j _ =>
          (ENNReal.ofReal_sum_of_nonneg fun i _ => mul_nonneg (hβ i j) (hY i)).symm
    _ ≤ ENNReal.ofReal (Z h) := ENNReal.ofReal_le_ofReal (hZ h hh)

/-- **The mean values of all functions `part i`,** by one induction on the size of the trees. -/
theorem avTo_part_le (he : ∀ i t, 0 ≤ e i t) (hd : ∀ i a b, 0 ≤ d i a b)
    (he2 : ∀ i a b, e i (a △ b) = exp (-(d i a b)) * (e i a + e i b))
    (hp2 : ∀ i a b, p i (a △ b) = p i a + p i b - d i a b) (hp : ∀ i t, 0 ≤ p i t)
    (hβ : ∀ i j, 0 ≤ β i j) (hY : ∀ i, 0 ≤ Y i)
    (hpt : ∀ j < n, ∀ t, up e n (j + 1) t * (exp (e j t) - 1) ≤
      ∑ i ∈ range (j + 1), β i j * part e p n i t)
    (hZ : ∀ h, h ≤ n → ∑ j ∈ Ico h n, ∑ i ∈ range (j + 1), β i j * Y i ≤ Z h)
    (hZ0 : ∀ h, 0 ≤ Z h) (hε1 : ∀ i < n, 2 * ε i ≤ 1)
    (hq : ∀ i < n, av (fun t => exp (-(p i t))) ≤ ENNReal.ofReal (1 - 2 * ε i))
    (hZε : ∀ i < n, Z (i + 1) ≤ ε i) (hYε : ∀ i < n, Y i ≤ ε i)
    (hnil : ∀ i < n, part e p n i .nil ≤ ε i * Y i) (L : ℕ) :
    ∀ i < n, avTo L (part e p n i) ≤ ENNReal.ofReal (Y i) := by
  induction L with
  | zero =>
    intro i hi
    refine avTo_zero_le ?_
    have h1 := mul_le_mul_of_nonneg_right (hε1 i hi) (hY i)
    linarith [hnil i hi, hY i]
  | succ L ih =>
    intro i hi
    have h2 : ∀ t, up e n (i + 1) t * exp (-(p i t)) ≤
        (up e n (i + 1) t - 1) + exp (-(p i t)) := by
      intro t
      have h3 := mul_nonneg (sub_nonneg.2 (one_le_up (n := n) he (i + 1) t))
        (sub_nonneg.2 (exp_le_one_iff.2 (neg_nonpos.2 (hp i t))))
      linarith
    have hu : avTo L (fun t => up e n (i + 1) t * exp (-(p i t))) ≤
        ENNReal.ofReal (1 - ε i) := by
      refine (avTo_mono L h2).trans ((avTo_add_le L _ _).trans ?_)
      refine (add_le_add (avTo_up_sub_one_le he hβ hY hpt hZ ih (Nat.succ_le_of_lt hi))
        ((avTo_le_av L _).trans (hq i hi))).trans ?_
      have h6 : 0 ≤ 1 - 2 * ε i := by linarith [hε1 i hi]
      rw [← ENNReal.ofReal_add (hZ0 (i + 1)) h6]
      exact ENNReal.ofReal_le_ofReal (by linarith [hZε i hi])
    have h4 : 0 ≤ 1 - ε i := by linarith [hε1 i hi, (hY i).trans (hYε i hi)]
    refine avTo_succ_le_of_step (part_nonneg he i)
      (fun t => mul_nonneg (up_pos _ _).le (exp_pos _).le) h4 (hY i)
      (part_node_le he hd he2 hp2 i) hu ?_ (ih i hi)
    have h5 := mul_le_mul_of_nonneg_right (hYε i hi) (hY i)
    linarith [hnil i hi]

end Part

end SlowWalksOnTriangulations.Power
