/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SlowWalksOnTriangulations.Power.Energy
public import SlowWalksOnTriangulations.Profile

/-!
# Functions of trees that change little under rotations exist

`profilesExist` proves `ProfilesExist`. The function for the number `R` is `psi K θ n`, for fixed `K`
and `θ` and the largest `n` with `38400 / l * K ^ n ≤ R`. Its mean value is 1 and its mean square is
at most `R` (`level`), and its squared changes are at most of the order `(1 - θ) ^ n`
(`rotations_le`, `losses_le`), which is a negative power of `R`.
-/

@[expose] public section

set_option autoImplicit false

namespace SlowWalksOnTriangulations.Power

open Finset Real Filter Topology
open scoped BinaryTree ENNReal

section Exchange

variable {ψ : BinaryTree Unit → ℝ}

/-- An exchange of the branches at one node only permutes the heights of the leaves. -/
theorem sum_height_swap (hψ : ∀ t t', Swap t t' → ψ t = ψ t') {t t' : BinaryTree Unit}
    (hs : Swap t t') : ∀ G : ℝ → ℝ, ∑ h ∈ range (t.numNodes + 1), G (height ψ t h) =
      ∑ h ∈ range (t'.numNodes + 1), G (height ψ t' h) := by
  have hnode : ∀ (a b : BinaryTree Unit) (G : ℝ → ℝ),
      ∑ h ∈ range ((a △ b).numNodes + 1), G (height ψ (a △ b) h) =
        ∑ h ∈ range (a.numNodes + 1), G (height ψ a h + drop ψ a b) +
          ∑ h ∈ range (b.numNodes + 1), G (height ψ b h + drop ψ a b) := by
    intro a b G
    rw [sum_leaves a b fun h => G (height ψ (a △ b) h)]
    congr 1
    · refine sum_congr rfl fun h hh => ?_
      rw [height_left ψ a b (Nat.lt_succ_iff.1 (mem_range.1 hh))]
    · exact sum_congr rfl fun h _ => by rw [height_right]
  induction hs with
  | root l r =>
    intro G
    have e : drop ψ l r = drop ψ r l := by
      rw [drop, drop, hψ _ _ (Swap.root l r), add_comm (ψ l)]
    rw [hnode l r G, hnode r l G, e, add_comm]
  | @left l l' r hs ih =>
    intro G
    have e : drop ψ l r = drop ψ l' r := by
      rw [drop, drop, hψ _ _ hs, hψ _ _ (Swap.left r hs)]
    rw [hnode l r G, hnode l' r G, e, ih fun y => G (y + drop ψ l' r)]
  | @right l r r' hs ih =>
    intro G
    have e : drop ψ l r = drop ψ l r' := by
      rw [drop, drop, hψ _ _ hs, hψ _ _ (Swap.right l hs)]
    rw [hnode l r G, hnode l r' G, e, ih fun y => G (y + drop ψ l r')]

theorem psi_swap (K θ : ℝ) : ∀ (k : ℕ) (t t' : BinaryTree Unit), Swap t t' →
    psi K θ k t = psi K θ k t'
  | 0, _, _, _ => rfl
  | k + 1, t, t', h => by
    have h1 : count (K ^ (k + 1)) (psi K θ k) t = count (K ^ (k + 1)) (psi K θ k) t' :=
      sum_height_swap (psi_swap K θ k) h fun y => kern (y / K ^ (k + 1))
    rw [psi_succ, next, next, psi_swap K θ k t t' h, h1]

end Exchange

section Sums

variable {F : BinaryTree Unit → ℝ}

theorem nonneg_level (hF : ∀ t, 0 ≤ F t) (i : ℕ) : 0 ≤ SlowWalksOnTriangulations.level F i := by
  rw [SlowWalksOnTriangulations.level]
  exact div_nonneg (sum_nonneg fun t _ => hF t) (by positivity)

theorem ofReal_level (hF : ∀ t, 0 ≤ F t) (i : ℕ) :
    ENNReal.ofReal (SlowWalksOnTriangulations.level F i) =
      2⁻¹ * ∑ t ∈ trees i, wt t * ENNReal.ofReal (F t) := by
  have h1 : ∀ t ∈ trees i, wt t = ENNReal.ofReal (2⁻¹ ^ (2 * i + 1)) := by
    intro t ht
    rw [wt, BinaryTree.mem_treesOfNumNodesEq.1 ht, inv_two_eq,
      ← ENNReal.ofReal_pow (by norm_num)]
  have h2 : ∑ t ∈ trees i, wt t * ENNReal.ofReal (F t) =
      ENNReal.ofReal (2⁻¹ ^ (2 * i + 1) * ∑ t ∈ trees i, F t) := by
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_sum_of_nonneg fun t _ => hF t, mul_sum]
    exact sum_congr rfl fun t ht => by rw [h1 t ht]
  have e : (2 : ℝ)⁻¹ ^ (2 * i + 1) * 2⁻¹ = (4 ^ (i + 1))⁻¹ := by
    rw [← pow_succ, show 2 * i + 1 + 1 = 2 * (i + 1) by ring, pow_mul, ← inv_pow,
      show ((2 : ℝ)⁻¹) ^ 2 = 4⁻¹ by norm_num]
  rw [h2, inv_two_eq, ← ENNReal.ofReal_mul (by norm_num),
    SlowWalksOnTriangulations.level, div_eq_mul_inv, ← e]
  congr 1
  ring

theorem meanTo_eq_sum (L : ℕ) (f : BinaryTree Unit → ℝ≥0∞) :
    meanTo L f = ∑ i ∈ range (L + 1), ∑ t ∈ trees i, wt t * f t := by
  have hd : Set.PairwiseDisjoint (↑(range (L + 1)) : Set ℕ) trees := by
    intro i _ j _ hij
    change Disjoint (trees i) (trees j)
    refine Finset.disjoint_left.2 fun t h1 h2 => hij ?_
    exact (BinaryTree.mem_treesOfNumNodesEq.1 h1).symm.trans
      (BinaryTree.mem_treesOfNumNodesEq.1 h2)
  have h1 : ∀ t ∉ (range (L + 1)).biUnion trees, wt t * upTo L f t = 0 := by
    intro t ht
    have h2 : ¬t.numNodes ≤ L := fun h => ht (mem_biUnion.2
      ⟨t.numNodes, mem_range.2 (Nat.lt_succ_of_le h), BinaryTree.mem_treesOfNumNodesEq.2 rfl⟩)
    rw [upTo, if_neg h2, mul_zero]
  rw [meanTo, mean, tsum_eq_sum h1, sum_biUnion hd]
  refine sum_congr rfl fun i hi => sum_congr rfl fun t ht => ?_
  have h2 : t.numNodes ≤ L := by
    rw [BinaryTree.mem_treesOfNumNodesEq.1 ht]
    exact Nat.lt_succ_iff.1 (mem_range.1 hi)
  rw [upTo, if_pos h2]

theorem ofReal_sum_level (hF : ∀ t, 0 ≤ F t) (L : ℕ) :
    ENNReal.ofReal (∑ i ∈ range (L + 1), SlowWalksOnTriangulations.level F i) =
      2⁻¹ * avTo L F := by
  rw [ENNReal.ofReal_sum_of_nonneg fun i _ => nonneg_level hF i, avTo, meanTo_eq_sum, mul_sum]
  exact sum_congr rfl fun i _ => ofReal_level hF i

theorem sum_level_le (hF : ∀ t, 0 ≤ F t) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ L, avTo L F ≤ ENNReal.ofReal (2 * c)) (M : ℕ) :
    ∑ i ∈ range M, SlowWalksOnTriangulations.level F i ≤ c := by
  cases M with
  | zero =>
    rw [range_zero, sum_empty]
    exact hc
  | succ L =>
    refine (ENNReal.ofReal_le_ofReal_iff hc).1 ?_
    rw [ofReal_sum_level hF]
    refine (mul_le_mul' le_rfl (h L)).trans (le_of_eq ?_)
    rw [inv_two_eq, ← ENNReal.ofReal_mul (by norm_num)]
    congr 1
    ring

theorem tendsto_sum_level (hF : ∀ t, 0 ≤ F t) (h : av F = 1) :
    Tendsto (fun M => ∑ i ∈ range M, SlowWalksOnTriangulations.level F i) atTop (𝓝 (1 / 2)) := by
  have hmono : Monotone fun M => ∑ i ∈ range M, SlowWalksOnTriangulations.level F i :=
    fun M M' hM => sum_le_sum_of_subset_of_nonneg (range_mono hM) fun i _ _ => nonneg_level hF i
  refine tendsto_atTop_isLUB hmono ⟨?_, ?_⟩
  · rintro _ ⟨M, rfl⟩
    have h1 : av F = ENNReal.ofReal (2 * (1 / 2)) := by
      rw [h, show (2 : ℝ) * (1 / 2) = 1 by norm_num, ENNReal.ofReal_one]
    exact sum_level_le hF (by norm_num) (fun L => (avTo_le_av L F).trans h1.le) M
  · intro b hb
    have h1 : ∀ M, ∑ i ∈ range M, SlowWalksOnTriangulations.level F i ≤ b := fun M => hb ⟨M, rfl⟩
    have h2 : av F ≤ ENNReal.ofReal (2 * b) := by
      refine av_le_of_avTo fun L => ?_
      have h3 := ENNReal.ofReal_le_ofReal (h1 (L + 1))
      rw [ofReal_sum_level hF] at h3
      calc avTo L F = 2 * (2⁻¹ * avTo L F) := by
            rw [← mul_assoc, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
        _ ≤ 2 * ENNReal.ofReal b := mul_le_mul' le_rfl h3
        _ = ENNReal.ofReal (2 * b) := by
            rw [ENNReal.ofReal_mul (show (0 : ℝ) ≤ 2 by norm_num), ENNReal.ofReal_ofNat]
    rw [h] at h2
    have h3 := ENNReal.one_le_ofReal.1 h2
    linarith

end Sums

section Changes

variable {K θ l : ℝ}

/-- The squared changes of `psi K θ n` under all rotations and joins. -/
theorem changes_le (hs : Small K θ l) (n L : ℕ) :
    avTo L (fun t => inside (psi K θ n) t + 2 * join (psi K θ n) t) ≤
      ENNReal.ofReal (5 * (1 - θ) ^ n) := by
  have h1 : avTo L (inside (psi K θ n)) ≤ ENNReal.ofReal ((1 - θ) ^ n) := by
    refine le_trans (le_of_eq ?_) (rotations_le hs n L)
    rw [avTo]
    refine congrArg (meanTo L) (funext fun t => ?_)
    have h2 : ENNReal.ofReal (∑ x ∈ nb t, (psi K θ n t - psi K θ n x) ^ 2) =
        ∑ x ∈ nb t, ENNReal.ofReal ((psi K θ n t - psi K θ n x) ^ 2) :=
      ENNReal.ofReal_sum_of_nonneg fun x _ => sq_nonneg _
    rw [inside, h2]
    exact sum_congr rfl fun x _ => congrArg ENNReal.ofReal (by ring)
  have h2 : av (join (psi K θ n)) ≤ ENNReal.ofReal (2 * ((1 - θ) ^ n) ^ 2) := by
    have h0 : join (psi K θ n) .nil = 0 := rfl
    have h3 : (mean fun a => mean fun b => ENNReal.ofReal (join (psi K θ n) (a △ b))) ≤
        ENNReal.ofReal (4 * ((1 - θ) ^ n) ^ 2) := losses_le hs n
    rw [av, mean_eq, h0, ENNReal.ofReal_zero, mul_zero, zero_add]
    refine (mul_le_mul' le_rfl h3).trans (le_of_eq ?_)
    rw [inv_two_eq, ← ENNReal.ofReal_mul (by norm_num)]
    congr 1
    ring
  have hθ1 : 0 ≤ 1 - θ := by linarith [hs.θ_half]
  have hy : 0 ≤ (1 - θ) ^ n := pow_nonneg hθ1 n
  have hy1 : (1 - θ) ^ n ≤ 1 := pow_le_one₀ hθ1 (by linarith [hs.θ_pos])
  generalize (1 - θ) ^ n = y at h1 h2 hy hy1 ⊢
  calc avTo L (fun t => inside (psi K θ n) t + 2 * join (psi K θ n) t)
      ≤ avTo L (inside (psi K θ n)) + avTo L (fun t => 2 * join (psi K θ n) t) :=
        avTo_add_le L _ _
    _ = avTo L (inside (psi K θ n)) + ENNReal.ofReal 2 * avTo L (join (psi K θ n)) := by
        rw [avTo_const_mul L (show (0 : ℝ) ≤ 2 by norm_num)]
    _ ≤ ENNReal.ofReal y + ENNReal.ofReal 2 * ENNReal.ofReal (2 * y ^ 2) :=
        add_le_add h1 (mul_le_mul' le_rfl ((avTo_le_av L _).trans h2))
    _ = ENNReal.ofReal (y + 2 * (2 * y ^ 2)) := by
        rw [← ENNReal.ofReal_mul (show (0 : ℝ) ≤ 2 by norm_num),
          ← ENNReal.ofReal_add hy (by positivity)]
    _ ≤ ENNReal.ofReal (5 * y) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have h3 := mul_le_mul_of_nonneg_left hy1 hy
        linarith

end Changes

section Constants

/-- Constants that satisfy all the conditions. -/
theorem exists_small : ∃ K θ l : ℝ, Small K θ l := by
  have h1 : (2 : ℝ) ≤ exp 1 := by
    have := add_one_le_exp (1 : ℝ)
    linarith
  have h3 : exp 3 ≤ 27 := by
    have e : exp 3 = exp 1 ^ 3 := by
      rw [← exp_nat_mul]
      norm_num
    have h := pow_le_pow_left₀ (exp_pos 1).le exp_one_lt_three.le 3
    rw [e]
    linarith
  have h4 : (2 : ℝ) ^ 200 ≤ exp 200 := by
    have e : exp 200 = exp 1 ^ 200 := by
      rw [← exp_nat_mul]
      norm_num
    rw [e]
    exact pow_le_pow_left₀ (by norm_num) h1 200
  have h5 : exp 200 ≤ exp (1 / 128 * (1 / 10) * 100000000000000000 / 2) :=
    exp_le_exp.2 (by norm_num)
  have h6 : (27 : ℝ) * 100000000000000000 ^ 2 ≤ 2 ^ 200 := by norm_num
  have h7 := mul_le_mul_of_nonneg_right h3 (show (0 : ℝ) ≤ 100000000000000000 ^ 2 by norm_num)
  exact ⟨100000000000000000, 1 / 10000000000000000, 1 / 128,
    { params :=
        { θ_nonneg := by norm_num
          θ_le := by norm_num
          l_pos := by norm_num
          l_le := by norm_num
          K_ge := by norm_num
          exp_le := h7.trans (h6.trans (h4.trans h5)) }
      θ_pos := by norm_num
      l_small := by norm_num
      θ_small := by norm_num
      K_big := by norm_num }⟩

/-- The largest scale that belongs to `R`. -/
theorem exists_scale {A K R : ℝ} (hA : 0 < A) (hK : 1 < K) :
    ∃ n : ℕ, (n = 0 ∨ A * K ^ n ≤ R) ∧ R ≤ A * K ^ (n + 1) := by
  by_cases h : A ≤ R
  · obtain ⟨n, h1, h2⟩ := exists_nat_pow_near ((one_le_div hA).2 h) hK
    refine ⟨n, Or.inr ?_, ?_⟩
    · have h3 := mul_le_mul_of_nonneg_left h1 hA.le
      rwa [mul_div_cancel₀ _ hA.ne'] at h3
    · have h3 := mul_le_mul_of_nonneg_left h2.le hA.le
      rwa [mul_div_cancel₀ _ hA.ne'] at h3
  · refine ⟨0, Or.inl rfl, ?_⟩
    have h3 := mul_le_mul_of_nonneg_left hK.le hA.le
    rw [zero_add, pow_one]
    linarith [not_le.1 h]

/-- A power of `q < 1` in terms of the scale. -/
theorem exists_rate {A K q : ℝ} (hA : 0 < A) (hK : 1 < K) (hq : 0 < q) (hq1 : q < 1) :
    ∃ β C : ℝ, 0 < β ∧ ∀ (n : ℕ) (R : ℝ), 0 < R → R ≤ A * K ^ (n + 1) →
      q ^ n ≤ C * R ^ (-β) := by
  have hK0 : 0 < K := by linarith
  have hlog : 0 < log K := log_pos hK
  have hβ : 0 < -log q / log K := div_pos (neg_pos.2 (log_neg hq hq1)) hlog
  have hKβ : K ^ (-log q / log K) = q⁻¹ := by
    rw [rpow_def_of_pos hK0, mul_div_cancel₀ _ hlog.ne', exp_neg, exp_log hq]
  generalize -log q / log K = β at hβ hKβ
  refine ⟨β, (A * K) ^ β, hβ, fun n R hR h => ?_⟩
  have h1 := rpow_le_rpow hR.le h hβ.le
  have h2 : (K ^ n) ^ β = (q⁻¹) ^ n := by
    rw [← hKβ, ← rpow_natCast K n, ← rpow_natCast (K ^ β) n, ← rpow_mul hK0.le,
      ← rpow_mul hK0.le, mul_comm]
  have h3 : (A * K ^ (n + 1)) ^ β = (A * K) ^ β * (q⁻¹) ^ n := by
    rw [show A * K ^ (n + 1) = A * K * K ^ n by ring,
      mul_rpow (mul_pos hA hK0).le (pow_pos hK0 n).le, h2]
  rw [h3] at h1
  have h4 := mul_le_mul_of_nonneg_left h1 (pow_pos hq n).le
  have h5 : q ^ n * ((A * K) ^ β * (q⁻¹) ^ n) = (A * K) ^ β := by
    have e : q ^ n * (q⁻¹) ^ n = 1 := by rw [← mul_pow, mul_inv_cancel₀ hq.ne', one_pow]
    rw [mul_left_comm, e, mul_one]
  rw [h5] at h4
  rw [rpow_neg hR.le, ← div_eq_mul_inv, le_div_iff₀ (rpow_pos_of_pos hR β)]
  exact h4

end Constants

/-- **For every `R ≥ 2` there is a function with mean 1 and mean square at most `R` whose changes
are at most of the order `R ^ (-β)`.** -/
theorem profilesExist : ProfilesExist := by
  obtain ⟨K, θ, l, hs⟩ := exists_small
  have hp := hs.params
  have hK := hp.K_large
  have hl := hp.l_pos
  have hθ := hs.θ_pos
  have hθ1 := hs.θ_half
  have hA : 0 < 38400 / l := div_pos (by norm_num) hl
  obtain ⟨β, C, hβ, hC⟩ := exists_rate (A := 38400 / l) (K := K) (q := 1 - θ) hA (by linarith)
    (by linarith) (by linarith)
  refine ⟨β, 3 * C, hβ, fun R hR => ?_⟩
  obtain ⟨n, hn, hn2⟩ := exists_scale (R := R) hA (show 1 < K by linarith)
  have hq := hC n R (by linarith) hn2
  have hy : 0 ≤ (1 - θ) ^ n := pow_nonneg (by linarith) n
  have hψ : ∀ t, 0 ≤ psi K θ n t := psi_nonneg hp.θ_nonneg hp.θ_le n
  have hsq : av (fun t => psi K θ n t ^ 2) ≤ ENNReal.ofReal R := by
    rcases hn with rfl | hn
    · have h1 : av (fun t => psi K θ 0 t ^ 2) = ENNReal.ofReal 1 := by
        rw [← av_const]
        exact av_congr fun t => by rw [psi_zero, one_pow]
      rw [h1]
      exact ENNReal.ofReal_le_ofReal (by linarith)
    · exact (level hp n).sq.trans (ENNReal.ofReal_le_ofReal hn)
  refine ⟨psi K θ n, hψ, psi_swap K θ n, tendsto_sum_level hψ (level hp n).one, fun M => ?_,
    fun M => ?_⟩
  · refine sum_level_le (fun t => sq_nonneg _) (by linarith) (fun L => ?_) M
    rw [show 2 * (R / 2) = R by ring]
    exact (avTo_le_av L _).trans hsq
  · have hj : ∀ t, 0 ≤ join (psi K θ n) t := by
      intro t
      cases t with
      | nil => exact le_rfl
      | node _ _ _ => exact sq_nonneg _
    have hi : ∀ t, 0 ≤ inside (psi K θ n) t := fun t => sum_nonneg fun x _ => sq_nonneg _
    refine sum_level_le (fun t => add_nonneg (hi t) (mul_nonneg two_pos.le (hj t))) (by linarith)
      (fun L => (changes_le hs n L).trans (ENNReal.ofReal_le_ofReal ?_)) M
    linarith

end SlowWalksOnTriangulations.Power
