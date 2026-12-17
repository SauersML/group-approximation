import GroupApproximation.FlipWalk.Power.Moments
import GroupApproximation.FlipWalk.Power.Scale
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# All scales together

`psi K θ k` comes from the constant function 1 by `k` steps `next`, with the scales
`K, K ^ 2, …, K ^ k`; in every step the number of leaves is divided by its mean value. The function
`mass K θ i` is the sum of `exp (-height / K ^ (i + 1))` over the leaves, with the heights that
belong to `psi K θ i`.

The numbers `l * mass K θ i / K ^ (2 (i + 1))` have bounded exponential moments, for all `i < n` at
once (`av_up_le`). The reason is `up_mul_le`: if `psi K θ j` is large at a tree, then a mass on an
earlier scale is already very large there.
-/

set_option autoImplicit false

namespace GroupApproximation.FlipWalk.Power

open Finset Real
open scoped BinaryTree

section Numbers

/-- If `P` holds at 0 and not at `j`, then there is a last step before which it still holds. -/
theorem exists_step {P : ℕ → Prop} (h0 : P 0) : ∀ {j : ℕ}, ¬P j → ∃ i < j, P i ∧ ¬P (i + 1)
  | 0, h => absurd h0 h
  | j + 1, h => by
    by_cases hj : P j
    · exact ⟨j, by omega, hj, h⟩
    · obtain ⟨i, hi, h1⟩ := exists_step h0 hj
      exact ⟨i, by omega, h1⟩

theorem sum_geom_le {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1 / 2) (j : ℕ) :
    ∑ i ∈ range (j + 1), q ^ (2 * (j - i)) * q ^ (i + 1) ≤ 2 * q ^ (j + 1) := by
  induction j with
  | zero =>
    rw [zero_add, sum_range_one, Nat.sub_self, mul_zero, pow_zero, one_mul, zero_add, pow_one]
    linarith
  | succ j ih =>
    have e : ∑ i ∈ range (j + 1), q ^ (2 * (j + 1 - i)) * q ^ (i + 1) =
        q ^ 2 * ∑ i ∈ range (j + 1), q ^ (2 * (j - i)) * q ^ (i + 1) := by
      rw [mul_sum]
      refine sum_congr rfl fun i hi => ?_
      rw [mem_range] at hi
      rw [show 2 * (j + 1 - i) = 2 + 2 * (j - i) by omega, pow_add, mul_assoc]
    rw [sum_range_succ, e, Nat.sub_self, mul_zero, pow_zero, one_mul]
    have h2 := mul_le_mul_of_nonneg_left ih (sq_nonneg q)
    have h3 := mul_le_mul_of_nonneg_right h1 (pow_nonneg h0 (j + 1 + 1))
    have h4 : q ^ 2 * (2 * q ^ (j + 1)) = 2 * (q * q ^ (j + 1 + 1)) := by ring
    linarith

theorem sum_Ico_geom_le {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1 / 2) {h n : ℕ} (hh : h ≤ n) :
    ∑ j ∈ Ico h n, q ^ (j + 1) ≤ 2 * q ^ (h + 1) := by
  have key : ∑ j ∈ Ico h n, q ^ (j + 1) ≤ 2 * q ^ (h + 1) - 2 * q ^ (n + 1) := by
    induction n, hh using Nat.le_induction with
    | base => rw [Ico_self, sum_empty, sub_self]
    | succ n hn ih =>
      rw [sum_Ico_succ_top hn]
      have h3 := mul_le_mul_of_nonneg_right h1 (pow_nonneg h0 (n + 1))
      have h4 : q ^ (n + 1 + 1) = q * q ^ (n + 1) := by ring
      rw [h4]
      linarith
  linarith [pow_nonneg h0 (n + 1)]

end Numbers

section Psi

/-- The mean number of the leaves that are counted. -/
noncomputable def avCount (r : ℝ) (ψ : BinaryTree Unit → ℝ) : ℝ := (av (count r ψ)).toReal

/-- **The functions of all scales.** -/
noncomputable def psi (K θ : ℝ) : ℕ → BinaryTree Unit → ℝ
  | 0 => fun _ => 1
  | k + 1 => next θ (avCount (K ^ (k + 1)) (psi K θ k)) (K ^ (k + 1)) (psi K θ k)

/-- The leaves with the weights `exp (-height / K ^ (i + 1))`, for the heights of `psi K θ i`. -/
noncomputable def mass (K θ : ℝ) (i : ℕ) : BinaryTree Unit → ℝ := gain (K ^ (i + 1)) (psi K θ i)

/-- The mean number of the leaves that are counted at the scale `i`. -/
noncomputable def nor (K θ : ℝ) (i : ℕ) : ℝ := avCount (K ^ (i + 1)) (psi K θ i)

/-- The mass in the unit in which it has exponential moments. -/
noncomputable def ex (l K θ : ℝ) (i : ℕ) (t : BinaryTree Unit) : ℝ :=
  l * mass K θ i t / (K ^ (i + 1)) ^ 2

/-- The function `psi K θ i` in units of the scale. -/
noncomputable def pot (K θ : ℝ) (i : ℕ) (t : BinaryTree Unit) : ℝ := psi K θ i t / K ^ (i + 1)

variable {K θ : ℝ}

theorem psi_zero (t : BinaryTree Unit) : psi K θ 0 t = 1 := rfl

theorem psi_succ (k : ℕ) :
    psi K θ (k + 1) = next θ (nor K θ k) (K ^ (k + 1)) (psi K θ k) := rfl

theorem nor_nonneg (i : ℕ) : 0 ≤ nor K θ i := ENNReal.toReal_nonneg

theorem psi_nonneg (h0 : 0 ≤ θ) (h1 : θ ≤ 1) (k : ℕ) (t : BinaryTree Unit) : 0 ≤ psi K θ k t := by
  induction k with
  | zero =>
    rw [psi_zero]
    exact zero_le_one
  | succ k ih =>
    rw [psi_succ]
    exact next_nonneg h0 h1 (nor_nonneg k) ih

theorem drop_psi_nonneg (hK : 0 < K) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) (k : ℕ) :
    ∀ a b, 0 ≤ drop (psi K θ k) a b := by
  induction k with
  | zero =>
    intro a b
    rw [drop, psi_zero, psi_zero, psi_zero]
    norm_num
  | succ k ih =>
    rw [psi_succ]
    exact drop_next_nonneg h0 h1 (nor_nonneg k) (pow_pos hK _) ih

theorem mass_pos (i : ℕ) (t : BinaryTree Unit) : 0 < mass K θ i t := gain_pos _ _ t

theorem mass_nil (i : ℕ) : mass K θ i .nil = 1 := gain_nil _ _

theorem ex_nonneg {l : ℝ} (hl : 0 ≤ l) (i : ℕ) (t : BinaryTree Unit) : 0 ≤ ex l K θ i t :=
  div_nonneg (mul_nonneg hl (mass_pos i t).le) (sq_nonneg _)

theorem ex_node (l : ℝ) (i : ℕ) (a b : BinaryTree Unit) :
    ex l K θ i (a △ b) =
      exp (-(drop (psi K θ i) a b / K ^ (i + 1))) * (ex l K θ i a + ex l K θ i b) := by
  rw [ex, ex, ex, mass, gain_node]
  ring

theorem pot_node (i : ℕ) (a b : BinaryTree Unit) :
    pot K θ i (a △ b) = pot K θ i a + pot K θ i b - drop (psi K θ i) a b / K ^ (i + 1) := by
  rw [pot, pot, pot, drop]
  ring

/-- One step raises `psi` by at most the mass, divided by the mean number of leaves. -/
theorem psi_succ_le (hK : 0 < K) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) {c : ℝ} (hc : 0 < c) {i : ℕ}
    (hlow : c * K ^ (i + 1) ≤ nor K θ i) (t : BinaryTree Unit) :
    psi K θ (i + 1) t ≤ psi K θ i t + mass K θ i t / (c * K ^ (i + 1)) := by
  have hr : 0 < c * K ^ (i + 1) := mul_pos hc (pow_pos hK _)
  have h2 : θ / nor K θ i ≤ 1 / (c * K ^ (i + 1)) :=
    (div_le_div_of_nonneg_right h1 (hr.le.trans hlow)).trans (one_div_le_one_div_of_le hr hlow)
  have h3 : θ / nor K θ i * count (K ^ (i + 1)) (psi K θ i) t ≤
      1 / (c * K ^ (i + 1)) * mass K θ i t :=
    mul_le_mul h2 (count_le_gain _ _ t) (count_nonneg _ _ t) (one_div_pos.2 hr).le
  have h4 := mul_nonneg h0 (psi_nonneg (K := K) h0 h1 i t)
  have h5 : 1 / (c * K ^ (i + 1)) * mass K θ i t = mass K θ i t / (c * K ^ (i + 1)) := by ring
  rw [h5] at h3
  rw [psi_succ, next]
  linarith

end Psi

section Pointwise

variable {K θ c l : ℝ}

/-- The numbers in the main case of `up_mul_le`. -/
theorem numbers_step {k : ℕ} {A Q V : ℝ} (hK : 1 ≤ K) (hA : exp 3 * K ^ 2 ≤ exp A)
    (hQ : exp (((k : ℝ) + 1) * A) ≤ Q) (hV : exp (-((k : ℝ) + 1 + 1)) ≤ V) :
    (K ^ 2) ^ (k + 1) ≤ 3 * ((Q - 1) * V) := by
  have hX : 1 ≤ (K ^ 2) ^ (k + 1) := one_le_pow₀ (one_le_pow₀ hK)
  have h1 : exp (3 * ((k : ℝ) + 1)) * (K ^ 2) ^ (k + 1) ≤ Q := by
    have e1 : exp (3 * ((k : ℝ) + 1)) = exp 3 ^ (k + 1) := by
      rw [← exp_nat_mul, Nat.cast_add, Nat.cast_one, mul_comm]
    have e2 : exp (((k : ℝ) + 1) * A) = exp A ^ (k + 1) := by
      rw [← exp_nat_mul, Nat.cast_add, Nat.cast_one]
    rw [e1, ← mul_pow]
    rw [e2] at hQ
    exact (pow_le_pow_left₀ (by positivity) hA (k + 1)).trans hQ
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have h2 : exp ((k : ℝ) + 1 + 1) ≤ exp (3 * ((k : ℝ) + 1)) := exp_le_exp.2 (by linarith)
  have h3 : 2 ≤ exp (3 * ((k : ℝ) + 1)) := by linarith [add_one_le_exp (3 * ((k : ℝ) + 1))]
  have h4 : exp ((k : ℝ) + 1 + 1) * exp (-((k : ℝ) + 1 + 1)) = 1 := by
    rw [← exp_add, add_neg_cancel, exp_zero]
  have hV0 : 0 < V := (exp_pos _).trans_le hV
  have h5 : 1 ≤ exp ((k : ℝ) + 1 + 1) * V := by
    rw [← h4]
    exact mul_le_mul_of_nonneg_left hV (exp_pos _).le
  have h6 := mul_le_mul h3 hX zero_le_one (exp_pos _).le
  have h7 := mul_le_mul_of_nonneg_right h2 (zero_le_one.trans hX)
  have h8 : exp ((k : ℝ) + 1 + 1) * (K ^ 2) ^ (k + 1) ≤ 3 * (Q - 1) := by linarith
  have h9 := mul_le_mul_of_nonneg_right h8 hV0.le
  have h10 := mul_le_mul_of_nonneg_left h5 (zero_le_one.trans hX)
  linarith

/-- **If `psi` is large at the scale `j`, then a mass at an earlier scale is very large.** So the
exponential functions are bounded by the functions `part`. -/
theorem up_mul_le {n : ℕ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) (hK : 4 ≤ K) (hc : 0 < c) (hl : 0 < l)
    (hA : exp 3 * K ^ 2 ≤ exp (l * c * K / 2))
    (hlow : ∀ i, i + 1 < n → c * K ^ (i + 1) ≤ nor K θ i) {j : ℕ} (hj : j < n)
    (t : BinaryTree Unit) :
    up (ex l K θ) n (j + 1) t * (exp (ex l K θ j t) - 1) ≤
      ∑ i ∈ range (j + 1),
        3 * K⁻¹ ^ (2 * (j - i)) * part (ex l K θ) (pot K θ) n i t := by
  have hK0 : 0 < K := by linarith
  have he : ∀ i t, 0 ≤ ex l K θ i t := ex_nonneg hl.le
  have hterm : ∀ i, i ≤ j → 3 * K⁻¹ ^ (2 * (j - i)) * part (ex l K θ) (pot K θ) n i t ≤
      ∑ i ∈ range (j + 1), 3 * K⁻¹ ^ (2 * (j - i)) * part (ex l K θ) (pot K θ) n i t :=
    fun i hi => single_le_sum
      (f := fun i => 3 * K⁻¹ ^ (2 * (j - i)) * part (ex l K θ) (pot K θ) n i t)
      (fun i _ => mul_nonneg (by positivity) (part_nonneg he i t)) (mem_range.2 (by omega))
  by_cases hp : psi K θ j t ≤ K ^ (j + 1)
  · refine le_trans ?_ (hterm j le_rfl)
    have h2 : pot K θ j t ≤ 1 := (div_le_one (pow_pos hK0 _)).2 hp
    have h3 : exp (-(pot K θ j t)) * exp (pot K θ j t) = 1 := by
      rw [← exp_add, neg_add_cancel, exp_zero]
    have h4 : exp (pot K θ j t) ≤ 3 := (exp_le_exp.2 h2).trans exp_one_lt_three.le
    have h5 := mul_le_mul_of_nonneg_left h4 (exp_pos (-(pot K θ j t))).le
    have h6 := mul_nonneg (up_pos (e := ex l K θ) (n := n) (j + 1) t).le
      (sub_nonneg.2 (one_le_exp (he j t)))
    have h7 := mul_le_mul_of_nonneg_left h5 h6
    rw [Nat.sub_self, mul_zero, pow_zero, mul_one, part]
    rw [h3] at h7
    linarith
  · have hP0 : psi K θ 0 t ≤ ((j : ℝ) - ((0 : ℕ) : ℝ) + 1) * K ^ (0 + 1) := by
      have h4 := mul_nonneg (Nat.cast_nonneg (α := ℝ) j) hK0.le
      rw [psi_zero, Nat.cast_zero, sub_zero, zero_add, pow_one]
      linarith
    have hPj : ¬psi K θ j t ≤ ((j : ℝ) - (j : ℝ) + 1) * K ^ (j + 1) := by
      rwa [sub_self, zero_add, one_mul]
    obtain ⟨i, hi, hi1, hi2⟩ := exists_step
      (P := fun i => psi K θ i t ≤ ((j : ℝ) - (i : ℝ) + 1) * K ^ (i + 1)) hP0 hPj
    obtain ⟨k, rfl⟩ : ∃ k, j = i + (k + 1) := ⟨j - i - 1, by omega⟩
    have h2 : psi K θ i t ≤ ((k : ℝ) + 1 + 1) * K ^ (i + 1) := by
      have e : (((i + (k + 1) : ℕ) : ℝ) - (i : ℝ) + 1) = (k : ℝ) + 1 + 1 := by
        push_cast
        ring
      have h : psi K θ i t ≤ (((i + (k + 1) : ℕ) : ℝ) - (i : ℝ) + 1) * K ^ (i + 1) := hi1
      rwa [e] at h
    have h3 : ((k : ℝ) + 1) * (K ^ (i + 1) * K) < psi K θ (i + 1) t := by
      have e : (((i + (k + 1) : ℕ) : ℝ) - ((i + 1 : ℕ) : ℝ) + 1) = (k : ℝ) + 1 := by
        push_cast
        ring
      have h : (((i + (k + 1) : ℕ) : ℝ) - ((i + 1 : ℕ) : ℝ) + 1) * K ^ (i + 1 + 1) <
          psi K θ (i + 1) t := not_le.1 hi2
      rwa [e, pow_succ K (i + 1)] at h
    refine le_trans ?_ (hterm i (by omega))
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hr : 0 < K ^ (i + 1) := pow_pos hK0 _
    have h4 := psi_succ_le hK0 h0 h1 hc (hlow i (by omega)) t
    obtain ⟨r, hrr⟩ : ∃ r, K ^ (i + 1) = r := ⟨_, rfl⟩
    rw [hrr] at h2 h3 h4 hr
    have h5 : r * (((k : ℝ) + 1) * K / 2) ≤ mass K θ i t / (c * r) := by
      have h6 := mul_le_mul_of_nonneg_left hK (show 0 ≤ (k : ℝ) + 1 by linarith)
      have h7 : 0 ≤ r * (((k : ℝ) + 1) * K / 2 - (k + 1) - 1) :=
        mul_nonneg hr.le (by linarith)
      linarith
    rw [le_div_iff₀ (mul_pos hc hr)] at h5
    have h6 : ((k : ℝ) + 1) * (l * c * K / 2) ≤ ex l K θ i t := by
      rw [ex, hrr, le_div_iff₀ (by positivity)]
      have h7 := mul_le_mul_of_nonneg_left h5 hl.le
      linarith
    have h7 : pot K θ i t ≤ (k : ℝ) + 1 + 1 := by
      rw [pot, hrr, div_le_iff₀ hr]
      linarith
    have h8 := numbers_step (by linarith) hA (exp_le_exp.2 h6) (exp_le_exp.2 (neg_le_neg h7))
    have h9 : up (ex l K θ) n (i + (k + 1) + 1) t * (exp (ex l K θ (i + (k + 1)) t) - 1) ≤
        up (ex l K θ) n (i + 1) t := by
      have h10 := up_eq (e := ex l K θ) hj t
      have h11 := up_anti (n := n) he (show i + 1 ≤ i + (k + 1) by omega) t
      have h12 := up_pos (e := ex l K θ) (n := n) (i + (k + 1) + 1) t
      linarith
    have h10 : K⁻¹ ^ (2 * (i + (k + 1) - i)) * (K ^ 2) ^ (k + 1) = 1 := by
      rw [Nat.add_sub_cancel_left, pow_mul, inv_pow, ← mul_pow, inv_mul_cancel₀ (by positivity),
        one_pow]
    have h11 : (0 : ℝ) ≤ K⁻¹ ^ (2 * (i + (k + 1) - i)) := by positivity
    have h12 := mul_le_mul_of_nonneg_left h8 h11
    rw [h10] at h12
    have h13 := mul_le_mul_of_nonneg_left h12 (up_pos (e := ex l K θ) (n := n) (i + 1) t).le
    rw [part]
    linarith

end Pointwise

section Moments

variable {K θ c l : ℝ} {n : ℕ}

theorem part_nil_le (h0 : 0 ≤ θ) (h1 : θ ≤ 1) (hK : 4 ≤ K) (hl : 0 < l) (hl1 : l ≤ 1 / 4)
    (i : ℕ) (hi : i < n) :
    part (ex l K θ) (pot K θ) n i .nil ≤ 4 * l / (K ^ (i + 1)) ^ 2 := by
  have hK0 : 0 < K := by linarith
  have hq0 : 0 ≤ K⁻¹ := (inv_pos.2 hK0).le
  have hq1 : K⁻¹ ≤ 1 / 2 := by
    rw [← one_div]
    exact one_div_le_one_div_of_le two_pos (by linarith)
  have hq : ∀ j : ℕ, (0 : ℝ) ≤ K⁻¹ ^ j := fun j => pow_nonneg hq0 j
  have hq' : ∀ j : ℕ, K⁻¹ ^ j ≤ 1 := fun j => pow_le_one₀ hq0 (by linarith)
  have he : ∀ j, ex l K θ j .nil = l * (K⁻¹ ^ (j + 1) * K⁻¹ ^ (j + 1)) := by
    intro j
    rw [ex, mass_nil, inv_pow]
    generalize K ^ (j + 1) = r
    ring
  have hU : up (ex l K θ) n (i + 1) .nil ≤ 2 := by
    have h2 : ∑ j ∈ Ico (i + 1) n, ex l K θ j .nil ≤ 1 / 2 := by
      have h3 : ∑ j ∈ Ico (i + 1) n, ex l K θ j .nil ≤ ∑ j ∈ Ico (i + 1) n, l * K⁻¹ ^ (j + 1) := by
        refine sum_le_sum fun j _ => ?_
        rw [he]
        exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (hq _) (hq' _)) hl.le
      rw [← mul_sum] at h3
      have h4 := mul_le_mul hl1 ((sum_Ico_geom_le hq0 hq1 (Nat.succ_le_of_lt hi)).trans
        (mul_le_mul_of_nonneg_left (hq' (i + 1 + 1)) two_pos.le))
        (sum_nonneg fun j _ => hq (j + 1)) (by norm_num)
      linarith
    have h6 : 0 ≤ ∑ j ∈ Ico (i + 1) n, ex l K θ j .nil := sum_nonneg fun j _ => ex_nonneg hl.le j _
    have h5 := (le_abs_self _).trans (abs_exp_sub_one_le
      (x := ∑ j ∈ Ico (i + 1) n, ex l K θ j .nil) (by rw [abs_of_nonneg h6]; linarith))
    rw [abs_of_nonneg h6] at h5
    rw [up]
    linarith
  have h2 : 0 ≤ ex l K θ i .nil := ex_nonneg hl.le i _
  have h3 : ex l K θ i .nil ≤ 1 := by
    have h4 := mul_le_mul hl1 (mul_le_one₀ (hq' (i + 1)) (hq _) (hq' (i + 1)))
      (mul_nonneg (hq _) (hq _)) (by norm_num)
    rw [he]
    linarith
  have h5 := (le_abs_self _).trans (abs_exp_sub_one_le (x := ex l K θ i .nil)
    (by rw [abs_of_nonneg h2]; exact h3))
  rw [abs_of_nonneg h2] at h5
  have h6 : 0 ≤ exp (ex l K θ i .nil) - 1 := sub_nonneg.2 (one_le_exp h2)
  have h7 : exp (-(pot K θ i .nil)) ≤ 1 :=
    exp_le_one_iff.2 (neg_nonpos.2 (div_nonneg (psi_nonneg h0 h1 i _) (pow_pos hK0 _).le))
  have h9 : 4 * l / (K ^ (i + 1)) ^ 2 = 2 * (2 * ex l K θ i .nil) := by
    rw [ex, mass_nil]
    ring
  rw [h9, part]
  exact (mul_le_of_le_one_right (mul_nonneg (up_pos _ _).le h6) h7).trans
    (mul_le_mul hU h5 h6 two_pos.le)

/-- **The exponential moments of all scales.** -/
theorem moments (h0 : 0 ≤ θ) (h1 : θ ≤ 1) (hK : 12 ≤ K) (hc : 0 < c) (hl : 0 < l)
    (hl1 : l ≤ 1 / 64) (hA : exp 3 * K ^ 2 ≤ exp (l * c * K / 2))
    (hlow : ∀ i, i + 1 < n → c * K ^ (i + 1) ≤ nor K θ i)
    (hdec : ∀ i < n, av (fun t => exp (-(pot K θ i t))) ≤
      ENNReal.ofReal (1 - K⁻¹ ^ (i + 1) / 2)) {h : ℕ} (hh : h ≤ n) :
    av (fun t => up (ex l K θ) n h t - 1) ≤ ENNReal.ofReal (192 * l * K⁻¹ ^ (h + 1)) := by
  have hK0 : 0 < K := by linarith
  have hq0 : 0 ≤ K⁻¹ := (inv_pos.2 hK0).le
  have hq1 : K⁻¹ ≤ 1 / 12 := by
    rw [← one_div]
    exact one_div_le_one_div_of_le (by norm_num) hK
  have hq : ∀ j : ℕ, (0 : ℝ) ≤ K⁻¹ ^ j := fun j => pow_nonneg hq0 j
  have hq' : ∀ j : ℕ, K⁻¹ ^ j ≤ 1 := fun j => pow_le_one₀ hq0 (by linarith)
  have he : ∀ i t, 0 ≤ ex l K θ i t := ex_nonneg hl.le
  have hd : ∀ i a b, 0 ≤ drop (psi K θ i) a b / K ^ (i + 1) := fun i a b =>
    div_nonneg (drop_psi_nonneg hK0 h0 h1 i a b) (pow_pos hK0 _).le
  have hβ : ∀ i j : ℕ, (0 : ℝ) ≤ 3 * K⁻¹ ^ (2 * (j - i)) := fun i j =>
    mul_nonneg (by norm_num) (hq _)
  have hY : ∀ i : ℕ, 0 ≤ 16 * l * K⁻¹ ^ (i + 1) := fun i =>
    mul_nonneg (mul_nonneg (by norm_num) hl.le) (hq _)
  have hpt : ∀ j < n, ∀ t, up (ex l K θ) n (j + 1) t * (exp (ex l K θ j t) - 1) ≤
      ∑ i ∈ range (j + 1), 3 * K⁻¹ ^ (2 * (j - i)) * part (ex l K θ) (pot K θ) n i t :=
    fun j hj t => up_mul_le h0 h1 (by linarith) hc hl hA hlow hj t
  have hZ : ∀ h, h ≤ n → ∑ j ∈ Ico h n, ∑ i ∈ range (j + 1),
      3 * K⁻¹ ^ (2 * (j - i)) * (16 * l * K⁻¹ ^ (i + 1)) ≤ 192 * l * K⁻¹ ^ (h + 1) := by
    intro h hh
    have h2 : ∀ j ∈ Ico h n, ∑ i ∈ range (j + 1),
        3 * K⁻¹ ^ (2 * (j - i)) * (16 * l * K⁻¹ ^ (i + 1)) ≤ 96 * l * K⁻¹ ^ (j + 1) := by
      intro j _
      have e : ∑ i ∈ range (j + 1), 3 * K⁻¹ ^ (2 * (j - i)) * (16 * l * K⁻¹ ^ (i + 1)) =
          48 * l * ∑ i ∈ range (j + 1), K⁻¹ ^ (2 * (j - i)) * K⁻¹ ^ (i + 1) := by
        rw [mul_sum]
        exact sum_congr rfl fun i _ => by ring
      rw [e]
      have h3 := mul_le_mul_of_nonneg_left (sum_geom_le hq0 (by linarith) j)
        (show 0 ≤ 48 * l by linarith)
      linarith
    refine (sum_le_sum h2).trans ?_
    rw [← mul_sum]
    have h3 := mul_le_mul_of_nonneg_left (sum_Ico_geom_le hq0 (by linarith) hh)
      (show 0 ≤ 96 * l by linarith)
    linarith
  have hpart : ∀ L, ∀ i < n, avTo L (part (ex l K θ) (pot K θ) n i) ≤
      ENNReal.ofReal (16 * l * K⁻¹ ^ (i + 1)) := by
    refine fun L => avTo_part_le (ε := fun i => K⁻¹ ^ (i + 1) / 4)
      (Y := fun i => 16 * l * K⁻¹ ^ (i + 1)) (Z := fun h => 192 * l * K⁻¹ ^ (h + 1))
      (β := fun i j => 3 * K⁻¹ ^ (2 * (j - i)))
      (d := fun i a b => drop (psi K θ i) a b / K ^ (i + 1)) he hd (ex_node l) pot_node
      (fun i t => div_nonneg (psi_nonneg h0 h1 i t) (pow_pos hK0 _).le) hβ hY hpt hZ
      (fun h => mul_nonneg (mul_nonneg (by norm_num) hl.le) (hq _)) (fun i _ => ?_)
      (fun i hi => ?_) (fun i _ => ?_) (fun i _ => ?_) (fun i hi => ?_) L
    · change 2 * (K⁻¹ ^ (i + 1) / 4) ≤ 1
      linarith [hq' (i + 1)]
    · change av (fun t => exp (-(pot K θ i t))) ≤ ENNReal.ofReal (1 - 2 * (K⁻¹ ^ (i + 1) / 4))
      rw [show 1 - 2 * (K⁻¹ ^ (i + 1) / 4) = 1 - K⁻¹ ^ (i + 1) / 2 by ring]
      exact hdec i hi
    · change 192 * l * K⁻¹ ^ (i + 1 + 1) ≤ K⁻¹ ^ (i + 1) / 4
      have h2 : 192 * l * K⁻¹ ≤ 1 / 4 := by
        have h3 := mul_le_mul hl1 hq1 hq0 (by norm_num)
        linarith
      have h3 := mul_le_mul_of_nonneg_right h2 (hq (i + 1))
      rw [pow_succ K⁻¹ (i + 1)]
      linarith
    · change 16 * l * K⁻¹ ^ (i + 1) ≤ K⁻¹ ^ (i + 1) / 4
      have h3 := mul_le_mul_of_nonneg_right hl1 (hq (i + 1))
      linarith
    · change part (ex l K θ) (pot K θ) n i .nil ≤ K⁻¹ ^ (i + 1) / 4 * (16 * l * K⁻¹ ^ (i + 1))
      refine (part_nil_le h0 h1 (by linarith) hl (by linarith) i hi).trans (le_of_eq ?_)
      rw [inv_pow]
      generalize K ^ (i + 1) = r
      ring
  exact av_le_of_avTo fun L => avTo_up_sub_one_le (β := fun i j => 3 * K⁻¹ ^ (2 * (j - i)))
    (Y := fun i => 16 * l * K⁻¹ ^ (i + 1)) (Z := fun h => 192 * l * K⁻¹ ^ (h + 1))
    he hβ hY hpt hZ (hpart L) hh

end Moments

end GroupApproximation.FlipWalk.Power
