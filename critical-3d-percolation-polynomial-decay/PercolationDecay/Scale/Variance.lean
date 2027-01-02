/-
Copyright (c) 2027 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PercolationDecay.Scale.Estimate

/-!
# The second moment at a regular scale
-/

@[expose] public noncomputable section

open Finset MeasureTheory ProbabilityTheory
open scoped Classical BigOperators
open OAI OAI.CriticalZ3

namespace PercolationDecay

theorem sum_inv_sqrt (n : ℕ) :
    ∑ l ∈ range n, 1 / Real.sqrt ((l : ℝ) + 1) ≤ 2 * Real.sqrt n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, Nat.cast_add_one]
    have h1 : 0 < Real.sqrt ((n : ℝ) + 1) := Real.sqrt_pos.2 (by positivity)
    have a : Real.sqrt ((n : ℝ) + 1) ^ 2 = n + 1 := Real.sq_sqrt (by positivity)
    have b : Real.sqrt (n : ℝ) ^ 2 = n := Real.sq_sqrt (Nat.cast_nonneg _)
    have : 1 / Real.sqrt ((n : ℝ) + 1)
        ≤ 2 * Real.sqrt ((n : ℝ) + 1) - 2 * Real.sqrt n := by
      rw [div_le_iff₀ h1]
      nlinarith [sq_nonneg (Real.sqrt ((n : ℝ) + 1) - Real.sqrt n)]
    linarith

theorem sum_dist_le (g : ℕ → ℝ) (hg : ∀ l, 0 ≤ g l) (R i : ℕ) (hi : i ≤ R) :
    ∑ j ∈ range (R + 1), g (Nat.dist i j) ≤ 2 * ∑ l ∈ range (R + 1), g l := by
  have part : ∀ s : Finset ℕ, s ⊆ range (R + 1) →
      Set.InjOn (Nat.dist i) ↑s → (∀ j ∈ s, Nat.dist i j ≤ R) →
      ∑ j ∈ s, g (Nat.dist i j) ≤ ∑ l ∈ range (R + 1), g l := by
    intro s _ inj le
    rw [← sum_image inj]
    refine sum_le_sum_of_subset_of_nonneg (fun l hl => ?_) fun l _ _ => hg l
    obtain ⟨j, hj, rfl⟩ := mem_image.1 hl
    exact mem_range.2 (Nat.lt_succ_of_le (le j hj))
  have dist : ∀ j, Nat.dist i j = i - j + (j - i) := fun j => rfl
  rw [two_mul, ← sum_filter_add_sum_filter_not (range (R + 1)) (fun j => j ≤ i)]
  refine add_le_add (part _ (filter_subset _ _) ?_ ?_) (part _ (filter_subset _ _) ?_ ?_)
  · intro a ha b hb h
    rw [coe_filter, Set.mem_ofPred_eq] at ha hb
    rw [dist, dist] at h
    omega
  · intro j hj
    rw [mem_filter, mem_range] at hj
    rw [dist]
    omega
  · intro a ha b hb h
    rw [coe_filter, Set.mem_ofPred_eq] at ha hb
    rw [dist, dist] at h
    omega
  · intro j hj
    rw [mem_filter, mem_range] at hj
    rw [dist]
    omega

set_option maxHeartbeats 2000000 in
/-- The sum of the covariances at a regular scale. -/
theorem variance_bound (q : Set.Icc (0 : ℝ) 1) (hq : 0 < (q : ℝ)) {s : ℝ} (hs : 0 < s) :
    ∃ ε > (0 : ℝ), ∃ L, ∀ m, Regular q ε L m →
      300 ≤ 2 ^ m ∧
      ∀ (x : Fin (2 ^ m / 300 + 1) → Vertex) (h : Fin (2 ^ m / 300 + 1) → ℕ),
        (∀ i j : Fin (2 ^ m / 300 + 1), Nat.dist i j ≤ dist (x i) (x j)) →
        (∀ i, 2 * 2 ^ m ≤ h i ∧ h i ≤ 10 * 2 ^ m) →
        ∑ i, ∑ j, (Pr q (arm (x i) (h i) ∩ arm (x j) (h j))
            - arm_prob q (h i) * arm_prob q (h j))
          ≤ (s * ∑ i, arm_prob q (h i)) ^ 2 := by
  set p1 := arm_prob q 1 with hp1
  have p1pos : 0 < p1 := lt_of_lt_of_le (pow_pos hq 1) (pow_le_arm_prob q 1)
  -- the separation `b`, then the regularity `ε`, then the scale
  obtain ⟨b, hb⟩ : ∃ b : ℕ, 60000 / (s ^ 2) < (2 : ℝ) ^ b :=
    pow_unbounded_of_one_lt _ one_lt_two
  have cont : Filter.Tendsto (fun ε : ℝ => (2 : ℝ) ^ (ε * (2 * (2 * (b : ℝ) + 6))) - 1)
      (nhds 0) (nhds 0) := by
    have c : Continuous fun ε : ℝ => (2 : ℝ) ^ (ε * (2 * (2 * (b : ℝ) + 6))) - 1 :=
      ((Real.continuous_const_rpow two_ne_zero).comp
        (continuous_id.mul continuous_const)).sub continuous_const
    simpa using c.tendsto 0
  obtain ⟨δ, δpos, hδ⟩ := Metric.tendsto_nhds_nhds.1 cont (s ^ 2 / 3) (by positivity)
  set ε := min (δ / 2) (1 / 4) with hε
  have εpos : 0 < ε := lt_min (half_pos δpos) (by norm_num)
  have ε4 : ε ≤ 1 / 4 := min_le_right _ _
  set κ := (2 : ℝ) ^ (ε * (2 * (2 * (b : ℝ) + 6))) - 1 with hκ
  have κle : κ ≤ s ^ 2 / 3 := by
    have : Dist.dist (α := ℝ) ε 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos εpos]
      exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self δpos)
    have := hδ this
    rw [Real.dist_eq, sub_zero] at this
    exact (le_abs_self _).trans this.le
  have κ0 : 0 ≤ κ := by
    have : (1 : ℝ) ≤ (2 : ℝ) ^ (ε * (2 * (2 * (b : ℝ) + 6))) :=
      Real.one_le_rpow one_le_two (by positivity)
    rw [hκ]; linarith
  obtain ⟨n0, hn0⟩ : ∃ n : ℕ, 30000 / (p1 * s ^ 2) < (2 : ℝ) ^ n :=
    pow_unbounded_of_one_lt _ one_lt_two
  refine ⟨ε, εpos, max (max (2 * b + 4) (2 * n0)) 10, fun m ⟨hL, reg⟩ => ?_⟩
  have mb : 2 * b + 4 ≤ m := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hL
  have mn : 2 * n0 ≤ m := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hL
  have m10 : 10 ≤ m := le_trans (le_max_right _ _) hL
  have Lb : 2 * b + 4 ≤ max (max (2 * b + 4) (2 * n0)) 10 :=
    le_trans (le_max_left _ _) (le_max_left _ _)
  have L10 : 10 ≤ max (max (2 * b + 4) (2 * n0)) 10 := le_max_right _ _
  set r := 2 ^ m with hr
  have r300 : 300 ≤ r :=
    le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) m10)
  set R := r / 300 with hR
  refine ⟨r300, fun x h sep hh => ?_⟩
  set P := arm_prob q r with hP
  set Q := arm_prob q (2 ^ (m + 4)) with hQ
  set c := 2 ^ (m - 2 * b) with hc
  have Ppos : 0 < P := lt_of_lt_of_le (pow_pos hq _) (pow_le_arm_prob q _)
  have Qpos : 0 < Q := lt_of_lt_of_le (pow_pos hq _) (pow_le_arm_prob q _)
  have PQ : P ≤ Q * (2 : ℝ) ^ (ε * 4) := by
    have := (reg (m + 4) (by omega)).2
    have e : |((m + 4 : ℕ) : ℝ) - m| = 4 := by
      rw [Nat.cast_add, add_sub_cancel_left]
      norm_num
    rwa [e] at this
  have PQ2 : P ≤ 2 * Q := by
    have : (2 : ℝ) ^ (ε * 4) ≤ (2 : ℝ) ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
    rw [Real.rpow_one] at this
    have := mul_le_mul_of_nonneg_left this Qpos.le
    linarith
  -- each arm at radius `h i` is between `Q` and `P`
  have hP' : ∀ i, Q ≤ arm_prob q (h i) ∧ arm_prob q (h i) ≤ P := by
    intro i
    have := (hh i).1
    have := (hh i).2
    refine ⟨arm_prob_antitone q ?_, arm_prob_antitone q (by omega)⟩
    rw [pow_add, ← hr]
    omega
  -- far pairs
  have far : ∀ n, 2 ^ (m - (2 * b + 2)) ≤ n → arm_prob q n ^ 2 ≤ Q ^ 2 * (1 + κ) := by
    intro n hn
    have reg' := (reg (m - (2 * b + 2)) (by omega)).1
    have e : |((m - (2 * b + 2) : ℕ) : ℝ) - m| = 2 * b + 2 := by
      have : ((m - (2 * b + 2) : ℕ) : ℝ) = (m : ℝ) - (2 * b + 2) := by
        rw [Nat.cast_sub (by omega)]
        push_cast
        ring
      rw [this, abs_of_nonpos (by linarith [(Nat.cast_nonneg b : (0 : ℝ) ≤ b)])]
      ring
    rw [e] at reg'
    have le : arm_prob q n ≤ Q * (2 : ℝ) ^ (ε * (2 * (b : ℝ) + 6)) := by
      refine (arm_prob_antitone q hn).trans (reg'.trans ?_)
      refine (mul_le_mul_of_nonneg_right PQ
        (Real.rpow_nonneg zero_le_two _)).trans_eq ?_
      rw [mul_assoc, ← Real.rpow_add two_pos]
      congr 2
      ring
    have := pow_le_pow_left₀ (show 0 ≤ arm_prob q n from measureReal_nonneg) le 2
    refine this.trans_eq ?_
    rw [mul_pow, ← Real.rpow_natCast ((2 : ℝ) ^ (ε * (2 * (b : ℝ) + 6))) 2,
      ← Real.rpow_mul zero_le_two, hκ]
    congr 1
    rw [add_sub_cancel]
    congr 1
    push_cast
    ring
  -- near pairs
  have near : ∀ l, 4 ≤ l → l ≤ r → arm_prob q (l / 4) ^ 2
      ≤ 4 * P ^ 2 * (Real.sqrt r / Real.sqrt l) := by
    intro l l4 lr
    set n := l / 4 with hn
    have n0' : n ≠ 0 := by omega
    set k := Nat.log 2 n with hk
    have k1 : 2 ^ k ≤ n := Nat.pow_log_le_self 2 n0'
    have k2 : n < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self one_lt_two n
    have km : k ≤ m := by
      have : 2 ^ k ≤ 2 ^ m := by omega
      exact (Nat.pow_le_pow_iff_right one_lt_two).1 this
    have reg' := (reg k (by omega)).1
    have e : |((k : ℕ) : ℝ) - m| = ((m - k : ℕ) : ℝ) := by
      rw [abs_of_nonpos (sub_nonpos.2 (by exact_mod_cast km)), Nat.cast_sub km]
      ring
    rw [e] at reg'
    have le : arm_prob q n ≤ P * (2 : ℝ) ^ (((m - k : ℕ) : ℝ) / 4) := by
      refine (arm_prob_antitone q k1).trans (reg'.trans ?_)
      refine mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le one_le_two ?_) Ppos.le
      have := mul_le_mul_of_nonneg_right ε4 (Nat.cast_nonneg (α := ℝ) (m - k))
      linarith
    have sq := pow_le_pow_left₀ (show 0 ≤ arm_prob q n from measureReal_nonneg) le 2
    have e2 : (P * (2 : ℝ) ^ (((m - k : ℕ) : ℝ) / 4)) ^ 2
        = P ^ 2 * Real.sqrt ((2 : ℝ) ^ (m - k)) := by
      rw [mul_pow, Real.sqrt_eq_rpow, ← Real.rpow_natCast (2 : ℝ) (m - k),
        ← Real.rpow_mul zero_le_two,
        ← Real.rpow_natCast ((2 : ℝ) ^ (((m - k : ℕ) : ℝ) / 4)) 2,
        ← Real.rpow_mul zero_le_two]
      congr 2
      push_cast
      ring
    rw [e2] at sq
    have big : (2 : ℝ) ^ (m - k) * l ≤ 16 * r := by
      have l16 : l ≤ 16 * 2 ^ k := by
        rw [pow_succ] at k2
        omega
      have : 2 ^ (m - k) * l ≤ 16 * r := by
        refine (Nat.mul_le_mul_left _ l16).trans_eq ?_
        rw [hr, mul_left_comm, ← pow_add, Nat.sub_add_cancel km]
      exact_mod_cast this
    have lpos : (0 : ℝ) < l := by exact_mod_cast (by omega : 0 < l)
    have root : Real.sqrt ((2 : ℝ) ^ (m - k)) ≤ 4 * (Real.sqrt r / Real.sqrt l) := by
      have : (2 : ℝ) ^ (m - k) ≤ 16 * (r / l) := by
        rw [← mul_div_assoc, le_div_iff₀ lpos]
        exact big
      refine (Real.sqrt_le_sqrt this).trans_eq ?_
      rw [Real.sqrt_mul (by norm_num), Real.sqrt_div (Nat.cast_nonneg _),
        show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    refine sq.trans ?_
    refine (mul_le_mul_of_nonneg_left root (sq_nonneg P)).trans_eq ?_
    ring
  set g : ℕ → ℝ := fun l => (if l ≤ 3 then P else 0)
    + (if 4 ≤ l ∧ l < c then 4 * P ^ 2 * (Real.sqrt r / Real.sqrt l) else 0) with hg
  have g0 : ∀ l, 0 ≤ g l := by
    intro l
    refine add_nonneg ?_ ?_
    · split_ifs
      exacts [Ppos.le, le_rfl]
    · split_ifs
      exacts [mul_nonneg (by positivity) (div_nonneg (Real.sqrt_nonneg _)
        (Real.sqrt_nonneg _)), le_rfl]
  have cr : c ≤ r := Nat.pow_le_pow_right (by norm_num) (Nat.sub_le _ _)
  have Rr : R ≤ r := Nat.div_le_self _ _
  have pair : ∀ i j : Fin (R + 1), Pr q (arm (x i) (h i) ∩ arm (x j) (h j))
      - arm_prob q (h i) * arm_prob q (h j) ≤ g (Nat.dist i j) + Q ^ 2 * κ := by
    intro i j
    set l := Nat.dist i j with hl
    have qk : 0 ≤ Q ^ 2 * κ := mul_nonneg (sq_nonneg _) κ0
    have pp : 0 ≤ arm_prob q (h i) * arm_prob q (h j) :=
      mul_nonneg measureReal_nonneg measureReal_nonneg
    by_cases l3 : l ≤ 3
    · have a : Pr q (arm (x i) (h i) ∩ arm (x j) (h j)) ≤ P := by
        refine (measureReal_mono Set.inter_subset_left).trans ?_
        exact (pr_arm q (x i) (h i)).le.trans (hP' i).2
      have : g l = P := by
        simp only [hg]
        rw [if_pos l3, if_neg (by omega), add_zero]
      rw [this]
      linarith
    have lR : l ≤ R := by
      have := i.isLt
      have := j.isLt
      simp only [hl, Nat.dist]
      omega
    have ind : Pr q (arm (x i) (h i) ∩ arm (x j) (h j)) ≤ arm_prob q (l / 4) ^ 2 := by
      have n1 : l / 4 ≤ h i := by have := (hh i).1; omega
      have n2 : l / 4 ≤ h j := by have := (hh j).1; omega
      refine (measureReal_mono (Set.inter_subset_inter (arm_antitone _ n1)
        (arm_antitone _ n2))).trans_eq (pr_arm_inter q ?_)
      have : l ≤ dist (x i) (x j) := sep i j
      omega
    by_cases lc : l < c
    · have := near l (by omega) (by omega)
      have e : g l = 4 * P ^ 2 * (Real.sqrt r / Real.sqrt l) := by
        simp only [hg]
        rw [if_neg l3, if_pos ⟨by omega, lc⟩, zero_add]
      rw [e]
      linarith
    · have big : 2 ^ (m - (2 * b + 2)) ≤ l / 4 := by
        have : c = 2 ^ (m - (2 * b + 2)) * 4 := by
          rw [hc, show m - 2 * b = m - (2 * b + 2) + 2 by omega, pow_add]
          norm_num
        omega
      have := far _ big
      have e : g l = 0 := by
        simp only [hg]
        rw [if_neg l3, if_neg (by omega), add_zero]
      rw [e, zero_add]
      have : Q ^ 2 ≤ arm_prob q (h i) * arm_prob q (h j) := by
        rw [sq]
        exact mul_le_mul (hP' i).1 (hP' j).1 Qpos.le measureReal_nonneg
      nlinarith
  have gsum : ∑ l ∈ range (R + 1), g l
      ≤ 4 * P + 8 * P ^ 2 * (Real.sqrt r * Real.sqrt c) := by
    simp only [hg, sum_add_distrib]
    refine add_le_add ?_ ?_
    · rw [← sum_filter, sum_const, nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ Ppos.le
      have : (filter (fun l => l ≤ 3) (range (R + 1))).card ≤ (range 4).card :=
        card_le_card fun l hl => by
          rw [mem_filter] at hl
          exact mem_range.2 (by omega)
      rw [card_range] at this
      exact_mod_cast this
    · have le : ∀ l ∈ range (R + 1),
          (if 4 ≤ l ∧ l < c then 4 * P ^ 2 * (Real.sqrt r / Real.sqrt l) else 0)
          ≤ if l < c then 4 * P ^ 2 * (Real.sqrt r / Real.sqrt l) else 0 := by
        intro l _
        by_cases a : 4 ≤ l ∧ l < c
        · rw [if_pos a, if_pos a.2]
        · rw [if_neg a]
          split_ifs
          exacts [mul_nonneg (by positivity) (div_nonneg (Real.sqrt_nonneg _)
            (Real.sqrt_nonneg _)), le_rfl]
      refine (sum_le_sum le).trans ?_
      rw [← sum_filter]
      have sub : filter (fun l => l < c) (range (R + 1)) ⊆ range c :=
        fun l hl => mem_range.2 (mem_filter.1 hl).2
      refine (sum_le_sum_of_subset_of_nonneg sub fun l _ _ => mul_nonneg
        (by positivity) (div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).trans ?_
      have shift : ∑ l ∈ range c, 1 / Real.sqrt (l : ℝ) ≤ 2 * Real.sqrt c := by
        have cpos : c = (c - 1) + 1 := by
          have : 0 < c := pow_pos two_pos _
          omega
        rw [cpos, sum_range_succ', Nat.cast_zero, Real.sqrt_zero, div_zero, add_zero]
        simp only [Nat.cast_add_one]
        refine (sum_inv_sqrt _).trans
          (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) zero_le_two)
        exact_mod_cast Nat.le_succ (c - 1)
      have e : ∑ l ∈ range c, 4 * P ^ 2 * (Real.sqrt r / Real.sqrt (l : ℝ))
          = 4 * P ^ 2 * Real.sqrt r * ∑ l ∈ range c, 1 / Real.sqrt (l : ℝ) := by
        rw [mul_sum]
        exact sum_congr rfl fun l _ => by ring
      rw [e]
      refine (mul_le_mul_of_nonneg_left shift
        (mul_nonneg (by positivity) (Real.sqrt_nonneg _))).trans_eq ?_
      ring
  have root : Real.sqrt r * Real.sqrt c = (r : ℝ) / 2 ^ b := by
    have e : (r : ℝ) * c = ((r : ℝ) / 2 ^ b) ^ 2 := by
      have : (r : ℝ) = c * ((2 : ℝ) ^ b) ^ 2 := by
        have : r = c * (2 ^ b) ^ 2 := by
          rw [hr, hc, ← pow_mul, ← pow_add]
          congr 1
          omega
        exact_mod_cast this
      rw [this]
      field_simp
    rw [← Real.sqrt_mul (Nat.cast_nonneg _), e, Real.sqrt_sq (by positivity)]
  have row : ∀ i : Fin (R + 1), ∑ j : Fin (R + 1),
      (Pr q (arm (x i) (h i) ∩ arm (x j) (h j))
        - arm_prob q (h i) * arm_prob q (h j))
      ≤ 16 * Q + 64 * Q ^ 2 * ((r : ℝ) / 2 ^ b) + ((R : ℝ) + 1) * (Q ^ 2 * κ) := by
    intro i
    refine (sum_le_sum fun j _ => pair i j).trans ?_
    rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_add_one]
    refine add_le_add ?_ le_rfl
    rw [Fin.sum_univ_eq_sum_range (fun j => g (Nat.dist i j))]
    refine (sum_dist_le g g0 R i (Nat.le_of_lt_succ i.isLt)).trans ?_
    refine (mul_le_mul_of_nonneg_left gsum zero_le_two).trans ?_
    rw [root]
    have rb : 0 ≤ (r : ℝ) / 2 ^ b := by positivity
    have P2 : P ^ 2 ≤ 4 * Q ^ 2 := by
      have := pow_le_pow_left₀ Ppos.le PQ2 2
      linarith
    have := mul_le_mul_of_nonneg_right P2 rb
    linarith
  have total := sum_le_sum fun i (_ : i ∈ univ) => row i
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add_one] at total
  refine total.trans ?_
  have EY : ((R : ℝ) + 1) * Q ≤ ∑ i : Fin (R + 1), arm_prob q (h i) := by
    have := sum_le_sum fun i (_ : i ∈ univ) => (hP' i).1
    rwa [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add_one] at this
  refine le_trans ?_ (pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_left EY hs.le) 2)
  set N : ℝ := (R : ℝ) + 1 with hN
  have Npos : 0 < N := by positivity
  have rN : (r : ℝ) ≤ 300 * N := by
    have : r ≤ 300 * (R + 1) := by omega
    rw [hN]
    exact_mod_cast this
  have B : (60000 : ℝ) ≤ s ^ 2 * 2 ^ b := by
    have := (div_lt_iff₀ (pow_pos hs 2)).1 hb
    linarith
  -- `r * Q` is large
  have rQ : (30000 : ℝ) ≤ s ^ 2 * ((r : ℝ) * Q) := by
    have reg0 := (reg 0 (Nat.zero_le _)).1
    rw [pow_zero, ← hp1] at reg0
    have e : |((0 : ℕ) : ℝ) - m| = m := by
      rw [Nat.cast_zero, zero_sub, abs_neg, abs_of_nonneg (Nat.cast_nonneg _)]
    rw [e] at reg0
    have up : (2 : ℝ) ^ (ε * (m : ℝ)) ≤ (2 : ℝ) ^ (m - n0 - 1) := by
      rw [← Real.rpow_natCast 2 (m - n0 - 1)]
      refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
      have a : (m : ℝ) / 4 ≤ ((m - n0 - 1 : ℕ) : ℝ) := by
        have : m ≤ 4 * (m - n0 - 1) := by omega
        have : (m : ℝ) ≤ 4 * ((m - n0 - 1 : ℕ) : ℝ) := by exact_mod_cast this
        linarith
      have := mul_le_mul_of_nonneg_right ε4 (Nat.cast_nonneg (α := ℝ) m)
      linarith
    have low : p1 * (2 : ℝ) ^ (n0 + 1) ≤ (r : ℝ) * P := by
      have e2 : (r : ℝ) = (2 : ℝ) ^ (n0 + 1) * (2 : ℝ) ^ (m - n0 - 1) := by
        have : r = 2 ^ (n0 + 1) * 2 ^ (m - n0 - 1) := by
          rw [hr, ← pow_add]
          congr 1
          omega
        exact_mod_cast this
      rw [e2, mul_assoc, mul_comm p1]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [mul_comm ((2 : ℝ) ^ (m - n0 - 1))]
      exact reg0.trans (mul_le_mul_of_nonneg_left up Ppos.le)
    have n0' := (div_lt_iff₀ (mul_pos p1pos (pow_pos hs 2))).1 hn0
    have rPQ : (r : ℝ) * P ≤ 2 * ((r : ℝ) * Q) := by
      have := mul_le_mul_of_nonneg_left PQ2 (Nat.cast_nonneg (α := ℝ) r)
      linarith
    have := mul_le_mul_of_nonneg_left (low.trans rPQ) (sq_nonneg s)
    rw [pow_succ (2 : ℝ) n0] at this
    linarith only [this, n0']
  have t1 : 16 * Q ≤ s ^ 2 / 3 * (N * Q ^ 2) := by
    have : s ^ 2 * ((r : ℝ) * Q) ≤ s ^ 2 * (300 * N * Q) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right rN Qpos.le) (sq_nonneg s)
    have : 48 ≤ s ^ 2 * (N * Q) := by linarith only [rQ, this]
    have := mul_le_mul_of_nonneg_right this Qpos.le
    linarith only [this]
  have t2 : 64 * Q ^ 2 * ((r : ℝ) / 2 ^ b) ≤ s ^ 2 / 3 * (N * Q ^ 2) := by
    have : 64 * ((r : ℝ) / 2 ^ b) ≤ s ^ 2 / 3 * N := by
      rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
      have := mul_le_mul_of_nonneg_right B Npos.le
      linarith only [this, rN, Npos]
    have := mul_le_mul_of_nonneg_right this (sq_nonneg Q)
    linarith only [this]
  have t3 : N * (Q ^ 2 * κ) ≤ s ^ 2 / 3 * (N * Q ^ 2) := by
    have := mul_le_mul_of_nonneg_left κle (mul_nonneg Npos.le (sq_nonneg Q))
    linarith only [this]
  have := mul_le_mul_of_nonneg_left (add_le_add (add_le_add t1 t2) t3) Npos.le
  refine this.trans_eq ?_
  ring

/-- At a regular scale, some vertex of a long sequence reaches its face. -/
theorem faces_reached (q : Set.Icc (0 : ℝ) 1) (hq : 0 < (q : ℝ)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε > (0 : ℝ), ∃ L, ∀ m, Regular q ε L m →
      300 ≤ 2 ^ m ∧
      ∀ (x : Fin (2 ^ m / 300 + 1) → Vertex) (h : Fin (2 ^ m / 300 + 1) → ℕ)
        (Φ : Fin (2 ^ m / 300 + 1) → Auto), (∀ i, (Φ i).v 0 = x i) →
        (∀ i j : Fin (2 ^ m / 300 + 1), Nat.dist i j ≤ dist (x i) (x j)) →
        (∀ i, 2 * 2 ^ m ≤ h i ∧ h i ≤ 10 * 2 ^ m) →
        Pr q (⋂ i, (reach (x i) (h i)
          ((Φ i).v '' QuarterFace 0 (h i) canonicalFace))ᶜ) ≤ δ := by
  set s := δ ^ 24 / 24 with hs
  have spos : 0 < s := div_pos (pow_pos hδ _) (by norm_num)
  obtain ⟨ε, εpos, L, H⟩ := variance_bound q hq spos
  refine ⟨ε, εpos, L, fun m reg => ⟨(H m reg).1, fun x h Φ hΦ sep hh => ?_⟩⟩
  have EYpos : 0 < ∑ i, arm_prob q (h i) :=
    sum_pos (fun i _ => lt_of_lt_of_le (pow_pos hq _) (pow_le_arm_prob q _))
      univ_nonempty
  have main := symmetric_bound q x h Φ hΦ (mul_pos spos EYpos)
    ((H m reg).2 x h sep hh)
  rw [← mul_assoc] at main
  have := le_of_mul_le_mul_right main EYpos
  have e : 24 * s = δ ^ 24 := by rw [hs]; ring
  rw [e] at this
  exact le_of_pow_le_pow_left₀ (by norm_num) hδ.le this

end PercolationDecay
