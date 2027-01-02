/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FiniteRangeExclusion.Tasep.CutOff
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# The far part of the data does not matter

For data of density `1/2` up to linear growth on the scale `T² = t^(2/3)`, the rows farther than
`L T²` ahead of the characteristic change the probability by at most `C exp (-L)`, uniformly in
`T`.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

namespace FiniteRangeExclusion.Tasep

theorem log_ratio_le {s : ℝ} (h0 : 0 ≤ s) (h : s ≤ 1 / 2) :
    Real.log ((1 + s) / (1 - s)) ≤ 2 * s + 8 / 3 * s ^ 3 := by
  have h1 := Real.log_div_le_sum_range_add h0 (by linarith : s < 1) 1
  rw [sum_range_one] at h1
  simp only [Nat.cast_zero, mul_zero, zero_add, pow_one, div_one, mul_one] at h1
  have h2 : s ^ 3 / (1 - s ^ 2) ≤ 4 / 3 * s ^ 3 := by
    have hs : s ^ 2 ≤ 1 / 4 := by nlinarith
    rw [div_le_iff₀ (by linarith)]
    nlinarith [pow_nonneg h0 3]
  linarith

theorem le_log_div {y T : ℝ} (hy : 0 < y) (hT : 0 < T) :
    1 / y - 1 / (2 * T * y ^ 2) ≤ T * Real.log (1 + 1 / (T * y)) := by
  set u := 1 / (T * y) with hu
  have hu0 : 0 ≤ u := by positivity
  have h1 := Real.le_log_one_add_of_nonneg hu0
  have h2 : u - u ^ 2 / 2 ≤ 2 * u / (u + 2) := by
    rw [le_div_iff₀ (by linarith)]
    nlinarith [pow_nonneg hu0 3]
  have h3 : 1 / y - 1 / (2 * T * y ^ 2) = T * (u - u ^ 2 / 2) := by
    rw [hu]
    field_simp
  rw [h3]
  exact mul_le_mul_of_nonneg_left (h2.trans h1) hT.le

theorem sum_exp_dyadic_le {L : ℝ} (hL : 1 ≤ L) (S : Finset ℕ) :
    ∑ k ∈ S, Real.exp (-(2 ^ k * L)) ≤ 2 * Real.exp (-L) := by
  have h1 : ∀ k : ℕ, Real.exp (-(2 ^ k * L)) ≤ Real.exp (-L) * (1 / 2) ^ k := by
    intro k
    have hk : (k : ℝ) + 1 ≤ 2 ^ k := by
      exact_mod_cast Nat.lt_two_pow_self
    have h2 : L + k ≤ 2 ^ k * L := by
      have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      nlinarith
    have h3 : Real.exp (-(k : ℝ)) ≤ (1 / 2) ^ k := by
      rw [← mul_one (k : ℝ), ← mul_neg, Real.exp_nat_mul]
      refine pow_le_pow_left₀ (Real.exp_pos _).le ?_ k
      rw [Real.exp_neg, one_div]
      have := Real.add_one_le_exp (1 : ℝ)
      exact inv_anti₀ two_pos (by linarith)
    calc Real.exp (-(2 ^ k * L)) ≤ Real.exp (-L + -(k : ℝ)) :=
          Real.exp_le_exp.2 (by linarith)
      _ = Real.exp (-L) * Real.exp (-(k : ℝ)) := Real.exp_add _ _
      _ ≤ Real.exp (-L) * (1 / 2) ^ k := mul_le_mul_of_nonneg_left h3 (Real.exp_pos _).le
  refine (sum_le_sum fun k _ => h1 k).trans ?_
  rw [← mul_sum, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  exact (summable_geometric_two.sum_le_tsum S fun _ _ => by positivity).trans_eq
    tsum_geometric_two

/-- Rows which are done from the start can be dropped. -/
theorem lppTail_drop_done {m n J : ℕ} {e : Fin n → ℕ} (he : Antitone e) (hJ : J ≤ n)
    (hd : ∀ j : Fin n, (j : ℕ) < J → e j = m) (t : ℝ) :
    lppTail m e t = lppTail m (fun j : Fin (n - J) => e ⟨j + J, by omega⟩) t := by
  rw [lppTail_drop he hJ, lppTail_eq_lppB]
  refine congrArg _ (Set.ext fun ω => ?_)
  have hb : ∀ i < m, J ≤ bOf e i := by
    intro i hi
    have hsub : (univ.filter fun j : Fin n => (j : ℕ) < J) ⊆ univ.filter fun j => i < e j := by
      intro j hj
      simp only [mem_filter, mem_univ, true_and] at hj ⊢
      rw [hd j hj]
      exact hi
    have hcard : (univ.filter fun j : Fin n => (j : ℕ) < J).card = J := by
      rw [Fin.card_filter_val_lt]
      exact min_eq_right hJ
    exact hcard.symm.le.trans (card_le_card hsub)
  have h := lppB_drop (bOf e) (wext ω) J m hb m le_rfl (n - J)
  rw [Nat.sub_add_cancel hJ] at h
  simp only [Set.mem_ofPred_eq, h]

set_option maxHeartbeats 1600000 in
/-- The bound for one dyadic block. -/
theorem block_estimate {m n : ℕ} {e : Fin n → ℕ} (he : Antitone e) {jh j₁ i₁ : ℕ}
    {T U N δ ρ t q : ℝ} (hT : 100 ≤ T) (hi₁ : i₁ ≤ m) (hj₁ : j₁ ≤ n)
    (hρ : ρ = 1 / 2 - δ) (hδ0 : 0 ≤ δ) (hδ : δ ≤ 14 / 100) (hU : 0 ≤ U)
    (hq : t + q = (m - i₁ : ℕ) / ρ + (n - j₁ : ℕ) / (1 - ρ) + U / T)
    (hsmall : ((m - i₁ : ℕ) : ℝ) + ((n - j₁ : ℕ) : ℝ) ≤ 3 / 2 * T ^ 3)
    (hsize : ∀ i j, OnPath (bOf e) i j → i ≤ m → j ≤ n → (j₁ = 0 ∨ j₁ < j) → j ≤ jh →
      (i₁ = 0 ∨ i₁ < i) ∧ q + 2 * (U / T)
        ≤ (i - i₁ : ℕ) * (T * Real.log (1 + 1 / (T * (ρ + 1 / T))))
          + (j - j₁ : ℕ) * (T * Real.log (1 + 1 / (T * (1 - (ρ - 1 / T))))))
    (β : LWeights m n → ℕ → ℕ → ℝ) (M : LWeights m n → ℝ)
    (hM : ∀ ω : LWeights m n, (∑ a ∈ range m, ∑ c ∈ range n, wext ω a c) + q ≤ M ω)
    (hβ : ∀ ω i j, β ω i j
      = if i ≤ m ∧ j ≤ n ∧ (j₁ = 0 ∨ j₁ < j) ∧ j ≤ jh then 0 else -M ω)
    (htq : 0 ≤ t + q) :
    (weightLaw m n).real {ω | t < lppB (bOf e) (β ω) (wext ω) m n}
      ≤ Real.exp (100 - 2 * (U / T ^ 2)) + 2 * Real.exp (-(U / T ^ 2)) := by
  have hT0 : 0 < T := by linarith
  have hε : 1 / T ≤ 1 / 100 := one_div_le_one_div_of_le (by norm_num) hT
  have hε0 : 0 < 1 / T := by positivity
  have hρ1 : 36 / 100 ≤ ρ := by linarith
  have hρ2 : ρ ≤ 1 / 2 := by linarith
  have hρ0 : 0 < ρ := by linarith
  set w := ρ + 1 / T with hw
  set z := ρ - 1 / T with hz
  have hz0 : 0 < z := by linarith
  have hzw : z < w := by linarith
  have hw1 : w < 1 := by linarith
  have hw0 : 0 < w := by linarith
  have hz1 : 0 < 1 - z := by linarith
  have h := measure_block_le (antitone_bOf e) (jh := jh) hi₁ hj₁ (x := U / T) (t := t)
    hz0 hzw hw1 hsize β M hM htq hβ (bOf_le e)
  have P1 := isProbabilityMeasure_expMeasure hw0
  have P2 := isProbabilityMeasure_expMeasure hz1
  have hθ : 0 ≤ 1 / T := hε0.le
  have one : ∀ r : ℝ, 0 < r →
      Real.exp (1 / T * (T * Real.log (1 + 1 / (T * r)))) * (r / (r + 1 / T)) = 1 := by
    intro r hr
    have e1 : 1 / T * (T * Real.log (1 + 1 / (T * r))) = Real.log (1 + 1 / (T * r)) := by
      field_simp
    rw [e1, Real.exp_log (by positivity)]
    field_simp
  have m1 := maximal_exp_sum hw0 hθ (one w hw0).ge (m - i₁) (U / T)
  have m2 := maximal_exp_sum hz1 hθ (one (1 - z) hz1).ge (n - j₁) (U / T)
  rw [one w hw0, one_pow, mul_one] at m1
  rw [one (1 - z) hz1, one_pow, mul_one] at m2
  have ev : -(1 / T) * (U / T) = -(U / T ^ 2) := by
    field_simp
  rw [ev] at m1 m2
  set K : ℝ := Real.exp (-((w - z) * (t + q)))
    * ((w / z) ^ (m - i₁) * ((1 - z) / (1 - w)) ^ (n - j₁)) with hK
  have hK0 : 0 ≤ K := by
    have : 0 ≤ (1 - z) / (1 - w) := div_nonneg hz1.le (by linarith)
    have : 0 ≤ w / z := by positivity
    positivity
  have hKle : K ≤ Real.exp (100 - 2 * (U / T ^ 2)) := by
    have key : ∀ r : ℝ, 36 / 100 ≤ r → (r + 1 / T) / (r - 1 / T)
        ≤ Real.exp (2 * (1 / T) / r + 59 * (1 / T) ^ 3) := by
      intro r hr
      have hr0 : 0 < r := by linarith
      set s := 1 / T / r with hs
      have hs0 : 0 ≤ s := by positivity
      have hs1 : s ≤ 1 / 2 := by
        rw [hs, div_le_iff₀ hr0]
        linarith
      have e1 : (r + 1 / T) / (r - 1 / T) = (1 + s) / (1 - s) := by
        have : r - 1 / T ≠ 0 := by
          have : 0 < r - 1 / T := by linarith
          exact this.ne'
        have : 1 - s ≠ 0 := by
          have : 0 < 1 - s := by linarith
          exact this.ne'
        rw [div_eq_div_iff ‹r - 1 / T ≠ 0› this, hs]
        field_simp
      have hpos : 0 < (1 + s) / (1 - s) := div_pos (by linarith) (by linarith)
      rw [e1, ← Real.exp_log hpos]
      refine Real.exp_le_exp.2 ((log_ratio_le hs0 hs1).trans ?_)
      have e2 : 2 * s = 2 * (1 / T) / r := by rw [hs]; ring
      have e3 : s ≤ 278 / 100 * (1 / T) := by
        rw [hs, div_le_iff₀ hr0]
        nlinarith
      have e4 := pow_le_pow_left₀ hs0 e3 3
      rw [mul_pow] at e4
      have e5 : (0 : ℝ) ≤ (1 / T) ^ 3 := by positivity
      rw [e2]
      nlinarith
    have k1 := key ρ hρ1
    have k2 := key (1 - ρ) (by linarith)
    have e1 : (1 - z) / (1 - w) = (1 - ρ + 1 / T) / (1 - ρ - 1 / T) := by
      rw [hz, hw]
      congr 1 <;> ring
    have p1 := pow_le_pow_left₀ (by positivity : 0 ≤ w / z) k1 (m - i₁)
    have p2 := pow_le_pow_left₀ (div_nonneg hz1.le (by linarith) : 0 ≤ (1 - z) / (1 - w))
      (e1 ▸ k2) (n - j₁)
    rw [hK]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul p1 p2
      (pow_nonneg (div_nonneg hz1.le (by linarith)) _) (pow_nonneg (Real.exp_pos _).le _))
      (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have hwz : w - z = 2 * (1 / T) := by rw [hw, hz]; ring
    have h59 : (((m - i₁ : ℕ) : ℝ) + ((n - j₁ : ℕ) : ℝ)) * (59 * (1 / T) ^ 3) ≤ 100 := by
      refine (mul_le_mul_of_nonneg_right hsmall (by positivity)).trans ?_
      have e6 : 3 / 2 * T ^ 3 * (59 * (1 / T) ^ 3) = 177 / 2 := by
        field_simp
        ring
      rw [e6]
      norm_num
    have e7 : 2 * (1 / T) * (U / T) = 2 * (U / T ^ 2) := by field_simp
    rw [hwz, hq]
    have e8 : -(2 * (1 / T)
          * (((m - i₁ : ℕ) : ℝ) / ρ + ((n - j₁ : ℕ) : ℝ) / (1 - ρ) + U / T))
        + (((m - i₁ : ℕ) : ℝ) * (2 * (1 / T) / ρ + 59 * (1 / T) ^ 3)
          + ((n - j₁ : ℕ) : ℝ) * (2 * (1 / T) / (1 - ρ) + 59 * (1 / T) ^ 3))
        = (((m - i₁ : ℕ) : ℝ) + ((n - j₁ : ℕ) : ℝ)) * (59 * (1 / T) ^ 3)
          - 2 * (1 / T) * (U / T) := by ring
    rw [e8, e7]
    linarith
  have fin : weightLaw m n {ω | t < lppB (bOf e) (β ω) (wext ω) m n}
      ≤ ENNReal.ofReal (K + 2 * Real.exp (-(U / T ^ 2))) := by
    refine h.trans ?_
    rw [two_mul, ← add_assoc, ENNReal.ofReal_add (add_nonneg hK0 (Real.exp_pos _).le)
      (Real.exp_pos _).le, ENNReal.ofReal_add hK0 (Real.exp_pos _).le]
    exact add_le_add (add_le_add le_rfl m1) m2
  have h0 : 0 ≤ K + 2 * Real.exp (-(U / T ^ 2)) := by positivity
  refine (ENNReal.toReal_le_of_le_ofReal h0 fin).trans ?_
  exact add_le_add hKle le_rfl

/-- The constant of the cut-off. -/
noncomputable def cutConst : ℝ := 2 * (Real.exp 100 + 2)

set_option maxHeartbeats 2000000 in
/-- **Cut-off**, when no row is done from the start. The rows are counted from the front, so
`n - 1 - j` is the number of rows between `j` and the observed particle. -/
theorem lppTail_cut_core {A B L T N D₀ : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hL : 100 + B + 10 * A ≤ L) (hT : 100 + 10 * A + 10 * B + 10 * L ≤ T)
    {m n : ℕ} {a : Fin n → ℕ} (ha : Antitone a) (hN : |T ^ 3 - 4 * N| ≤ B * T)
    (hm : (m : ℝ) = 2 * N - 1 + D₀) (ham : ∀ j, a j < m)
    (hdev : ∀ j : Fin n, |(a j : ℝ) - ((n - 1 - j : ℕ) : ℝ) - D₀|
      ≤ A * (T + |((n - j : ℕ) : ℝ) - N| / T))
    {J : ℕ} (hJ : J ≤ n - 1 - ⌈N + L * T ^ 2⌉₊) :
    lppTail m a (T ^ 3)
      ≤ lppTail m (fun j : Fin (n - J) => a ⟨j + J, by omega⟩) (T ^ 3)
        + cutConst * Real.exp (-L) := by
  have hL100 : 100 ≤ L := by linarith
  have hT100 : 100 ≤ T := by linarith
  have hT0 : 0 < T := by linarith
  have hC : 0 ≤ cutConst * Real.exp (-L) := by unfold cutConst; positivity
  rcases Nat.eq_zero_or_pos J with hJ0 | hJpos
  · have := lppTail_drop_done (m := m) ha (Nat.zero_le n) (fun j h => absurd h (by omega))
      (T ^ 3)
    subst hJ0
    exact this.le.trans (le_add_of_nonneg_right hC)
  have hJn : J < n := by omega
  set lo : ℕ → ℕ := fun k => ⌈N + 2 ^ k * L * T ^ 2⌉₊ with hlo
  have hJlo : J ≤ n - 1 - lo 0 := by
    refine hJ.trans_eq ?_
    rw [hlo]
    simp only [pow_zero, one_mul]
  have hBT : B * T ≤ T ^ 2 / 10 := by
    have h10 : 10 * B ≤ T := by linarith
    nlinarith only [mul_le_mul_of_nonneg_right h10 hT0.le]
  obtain ⟨hN1, hN2⟩ := abs_le.1 hN
  have hT2 : 10000 ≤ T ^ 2 := by nlinarith only [hT100]
  have hT3 : 100 * T ^ 2 ≤ T ^ 3 := by
    nlinarith only [mul_le_mul_of_nonneg_right hT100 (sq_nonneg T)]
  have hNlo : 24 / 100 * T ^ 3 ≤ N := by linarith
  have hNhi : N ≤ 251 / 1000 * T ^ 3 := by linarith
  have hN0 : 0 < N := by linarith only [hNlo, pow_pos hT0 3]
  have hU : ∀ k : ℕ, L * T ^ 2 ≤ 2 ^ k * L * T ^ 2 := by
    intro k
    have : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
    have h0 : 0 ≤ L * T ^ 2 := by positivity
    nlinarith only [this, h0]
  have hlo1 : ∀ k, N + 2 ^ k * L * T ^ 2 ≤ lo k := fun k => Nat.le_ceil _
  have hlo2 : ∀ k, (lo k : ℝ) < N + 2 ^ k * L * T ^ 2 + 1 := by
    intro k
    refine Nat.ceil_lt_add_one (add_nonneg hN0.le (by positivity))
  have hlok : ∀ k, k ≤ lo k := by
    intro k
    have h1 : (k : ℝ) ≤ lo k := by
      have h2 : (k : ℝ) + 1 ≤ 2 ^ k := by exact_mod_cast Nat.lt_two_pow_self
      have h3 : (2 : ℝ) ^ k ≤ 2 ^ k * L * T ^ 2 := by
        have : 1 ≤ L * T ^ 2 := by nlinarith only [hL100, hT2]
        nlinarith only [this, pow_pos (two_pos : (0 : ℝ) < 2) k]
      have := hlo1 k
      linarith
    exact_mod_cast h1
  set S : Finset ℕ := (range n).filter fun k => lo k + 1 < n with hS
  set jh : ℕ → ℕ := fun k => n - 1 - lo k with hjh
  set j₁ : ℕ → ℕ := fun k => n - 1 - lo (k + 1) with hj₁
  have h0S : 0 ∈ S := by
    refine mem_filter.2 ⟨mem_range.2 (by omega), by omega⟩
  have cover : ∀ i j, OnPath (bOf a) i j → i ≤ m → j ≤ n → j ≤ J →
      ∃ k ∈ S, (j₁ k = 0 ∨ j₁ k < j) ∧ j ≤ jh k := by
    intro i j _ _ _ hjJ
    set S' := S.filter fun k => j ≤ jh k with hS'
    have hne : S'.Nonempty := ⟨0, mem_filter.2 ⟨h0S, by simp only [hjh]; omega⟩⟩
    obtain ⟨k, hk, hmax⟩ := exists_max_image S' id hne
    obtain ⟨hkS, hkj⟩ := mem_filter.1 hk
    refine ⟨k, hkS, ?_, hkj⟩
    by_cases hc : lo (k + 1) + 1 < n
    · have hk1 : k + 1 ∈ S :=
        mem_filter.2 ⟨mem_range.2 (by have := hlok (k + 1); omega), hc⟩
      refine Or.inr ?_
      by_contra hcon
      have : k + 1 ∈ S' := mem_filter.2 ⟨hk1, by simp only [hjh, hj₁] at hcon ⊢; omega⟩
      have := hmax _ this
      simp only [id_eq] at this
      omega
    · exact Or.inl (by simp only [hj₁]; omega)
  set M : LWeights m n → ℝ := fun ω => (∑ a ∈ range m, ∑ c ∈ range n, wext ω a c)
    + (4 * T ^ 3 + 4 * (m : ℝ) + 4 * n + 2 ^ n * L * T) with hM
  -- the parameters of the blocks
  set U : ℕ → ℝ := fun k => 2 ^ k * L * T ^ 2 with hUd
  set ρ : ℕ → ℝ := fun k => 1 / 2 - U k / (8 * N) with hρd
  have hjhn : ∀ k, jh k < n := fun k => by simp only [hjh]; omega
  set i₁ : ℕ → ℕ := fun k => a ⟨jh k, hjhn k⟩ - 1 with hi₁d
  set q : ℕ → ℝ := fun k => (m - i₁ k : ℕ) / ρ k + (n - j₁ k : ℕ) / (1 - ρ k)
    + U k / T - T ^ 3 with hqd
  set β : ℕ → LWeights m n → ℕ → ℕ → ℝ := fun k ω i j =>
    if i ≤ m ∧ j ≤ n ∧ (j₁ k = 0 ∨ j₁ k < j) ∧ j ≤ jh k then 0 else -M ω with hβd
  have hM0 : ∀ ω : LWeights m n, (∑ a ∈ range m, ∑ c ∈ range n, wext ω a c) ≤ M ω := by
    intro ω
    simp only [hM]
    have : 0 ≤ 4 * T ^ 3 + 4 * (m : ℝ) + 4 * n + 2 ^ n * L * T := by positivity
    linarith
  have main := lppTail_le_cut (m := m) ha hJn.le (T ^ 3) S j₁ jh cover M hM0 β
    (fun k ω i j => rfl) (Or.inr hJn)
  refine main.trans (add_le_add le_rfl ?_)
  have hblock : ∀ k ∈ S, (weightLaw m n).real
        {ω | T ^ 3 < lppB (bOf a) (β k ω) (wext ω) m n}
      ≤ (Real.exp 100 + 2) * Real.exp (-(2 ^ k * L)) := by
    intro k hk
    have hkn : lo k + 1 < n := (mem_filter.1 hk).2
    have hkr : k < n := mem_range.1 (mem_filter.1 hk).1
    have hUk := hU k
    have hU0 : 0 ≤ U k := by simp only [hUd]; positivity
    have hUL : L * T ^ 2 ≤ U k := hUk
    have hLT : 100 * T ^ 2 ≤ L * T ^ 2 := by
      exact mul_le_mul_of_nonneg_right hL100 (sq_nonneg T)
    -- the row nearest to the observed particle
    have hjhv : ((n - 1 - jh k : ℕ) : ℝ) = lo k := by
      have : n - 1 - jh k = lo k := by simp only [hjh]; omega
      rw [this]
    have hjhv' : ((n - jh k : ℕ) : ℝ) = lo k + 1 := by
      have : n - jh k = lo k + 1 := by simp only [hjh]; omega
      rw [this]
      push_cast
      ring
    -- the deviation in a row, in terms of the distance `u` to the characteristic
    have hd : ∀ j : Fin n, ∀ u : ℝ, u = ((n - j : ℕ) : ℝ) - N → 0 ≤ u →
        |(a j : ℝ) - ((n - 1 - j : ℕ) : ℝ) - D₀| ≤ A * T + A * u / T := by
      intro j u hu hu0
      refine (hdev j).trans (le_of_eq ?_)
      rw [← hu, abs_of_nonneg hu0]
      ring
    have hrow : ∀ j : Fin n, (a j : ℝ) < m := fun j => by exact_mod_cast ham j
    have hlu : ∀ j : Fin n, ((n - j : ℕ) : ℝ) = ((n - 1 - j : ℕ) : ℝ) + 1 := by
      intro j
      have : n - j = n - 1 - j + 1 := by have := j.isLt; omega
      rw [this]
      push_cast
      ring
    set uh : ℝ := lo k + 1 - N with huh
    have huh1 : U k ≤ uh := by
      have := hlo1 k
      simp only [huh, hUd]
      linarith
    have huh0 : 0 ≤ uh := hU0.trans huh1
    have hdh := hd ⟨jh k, hjhn k⟩ uh (by simp only [huh]; rw [← hjhv']) huh0
    simp only at hdh
    rw [hjhv] at hdh
    have hAT : A * T ≤ T ^ 2 / 10 := by
      have h10 : 10 * A ≤ T := by linarith
      nlinarith only [mul_le_mul_of_nonneg_right h10 hT0.le]
    have hAu : ∀ u : ℝ, 0 ≤ u → A * u / T ≤ u / 10 := by
      intro u hu
      rw [div_le_iff₀ hT0]
      have : 10 * A ≤ T := by linarith
      nlinarith only [mul_le_mul_of_nonneg_right this hu]
    have huhN : uh ≤ 112 / 100 * N := by
      have h1 := hrow ⟨jh k, hjhn k⟩
      have h2 := (abs_le.1 hdh).1
      have h3 := hAu uh huh0
      have h5 : T ^ 2 ≤ N / 24 := by linarith
      simp only [huh] at h2 h3 huh0 ⊢
      rw [hm] at h1
      linarith
    have hUN : U k ≤ 112 / 100 * N := huh1.trans huhN
    set δ := U k / (8 * N) with hδd
    have hδ0 : 0 ≤ δ := by positivity
    have hδ : δ ≤ 14 / 100 := by
      rw [hδd, div_le_iff₀ (by positivity)]
      linarith
    have hρk : ρ k = 1 / 2 - δ := rfl
    have hρ1 : 36 / 100 ≤ ρ k := by linarith
    have hρ2 : ρ k ≤ 1 / 2 := by linarith
    have hρ0 : 0 < ρ k := by linarith
    have hi₁m : i₁ k ≤ m := by
      have := ham ⟨jh k, hjhn k⟩
      simp only [hi₁d]
      omega
    have hj₁n : j₁ k ≤ n := by simp only [hj₁]; omega
    have hlo3 : (lo (k + 1) : ℝ) < N + 2 * U k + 1 := by
      have := hlo2 (k + 1)
      simp only [hUd]
      rw [pow_succ] at this
      linarith
    have hn' : ((n - j₁ k : ℕ) : ℝ) ≤ lo (k + 1) + 1 := by
      have : n - j₁ k ≤ lo (k + 1) + 1 := by simp only [hj₁]; omega
      exact_mod_cast this
    have hi₁a : (a ⟨jh k, hjhn k⟩ : ℝ) ≤ i₁ k + 1 := by
      have : a ⟨jh k, hjhn k⟩ ≤ i₁ k + 1 := by simp only [hi₁d]; omega
      exact_mod_cast this
    have hi₁b : (i₁ k : ℝ) ≤ a ⟨jh k, hjhn k⟩ := by
      have : i₁ k ≤ a ⟨jh k, hjhn k⟩ := by simp only [hi₁d]; omega
      exact_mod_cast this
    have hm' : ((m - i₁ k : ℕ) : ℝ) = m - i₁ k := Nat.cast_sub hi₁m
    have hsmall : ((m - i₁ k : ℕ) : ℝ) + ((n - j₁ k : ℕ) : ℝ) ≤ 3 / 2 * T ^ 3 := by
      have h2 := (abs_le.1 hdh).1
      have h3 := hAu uh huh0
      have h5 : T ^ 2 ≤ N / 24 := by linarith
      rw [hm']
      simp only [huh] at h2 h3 huhN huh0
      linarith
    have htq : T ^ 3 + q k = (m - i₁ k : ℕ) / ρ k + (n - j₁ k : ℕ) / (1 - ρ k) + U k / T := by
      simp only [hqd]
      ring
    have h1ρ : 0 < 1 - ρ k := by linarith
    have htq0 : 0 ≤ T ^ 3 + q k := by
      rw [htq]
      have : 0 ≤ U k / T := div_nonneg hU0 hT0.le
      positivity
    have hMq : ∀ ω : LWeights m n,
        (∑ a ∈ range m, ∑ c ∈ range n, wext ω a c) + q k ≤ M ω := by
      intro ω
      simp only [hM]
      refine add_le_add le_rfl ?_
      have b1 : ((m - i₁ k : ℕ) : ℝ) / ρ k ≤ 4 * m := by
        rw [div_le_iff₀ hρ0]
        have : ((m - i₁ k : ℕ) : ℝ) ≤ m := by exact_mod_cast Nat.sub_le _ _
        nlinarith only [this, (Nat.cast_nonneg m : (0 : ℝ) ≤ m),
          mul_le_mul_of_nonneg_left hρ1 (Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
      have b2 : ((n - j₁ k : ℕ) : ℝ) / (1 - ρ k) ≤ 4 * n := by
        rw [div_le_iff₀ h1ρ]
        have : ((n - j₁ k : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.sub_le _ _
        have h5 : 36 / 100 ≤ 1 - ρ k := by linarith
        nlinarith only [this, (Nat.cast_nonneg n : (0 : ℝ) ≤ n),
          mul_le_mul_of_nonneg_left h5 (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
      have b3 : U k / T ≤ 2 ^ n * L * T := by
        have e1 : U k / T = 2 ^ k * L * T := by
          simp only [hUd]
          field_simp
        rw [e1]
        have : (2 : ℝ) ^ k ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) hkr.le
        have h0 : 0 ≤ L * T := by positivity
        nlinarith only [this, h0]
      simp only [hqd]
      have : 0 ≤ T ^ 3 := by positivity
      linarith
    have hsize : ∀ i j, OnPath (bOf a) i j → i ≤ m → j ≤ n → (j₁ k = 0 ∨ j₁ k < j) →
        j ≤ jh k → (i₁ k = 0 ∨ i₁ k < i) ∧ q k + 2 * (U k / T)
          ≤ (i - i₁ k : ℕ) * (T * Real.log (1 + 1 / (T * (ρ k + 1 / T))))
            + (j - j₁ k : ℕ) * (T * Real.log (1 + 1 / (T * (1 - (ρ k - 1 / T))))) := by
      intro i j hp him hjn hj hjk
      have hjlt : j < n := lt_of_le_of_lt hjk (hjhn k)
      have hei : a ⟨j, hjlt⟩ ≤ i := (bOf_le_iff ha i ⟨j, hjlt⟩).1 hp.1
      have hmono : a ⟨jh k, hjhn k⟩ ≤ a ⟨j, hjlt⟩ := ha (Fin.mk_le_mk.2 hjk)
      have hi₁i : i₁ k ≤ i := by simp only [hi₁d]; omega
      have hj₁j : j₁ k ≤ j := by omega
      refine ⟨?_, ?_⟩
      · rcases Nat.eq_zero_or_pos (a ⟨jh k, hjhn k⟩) with h | h
        · exact Or.inl (by simp only [hi₁d, h])
        · exact Or.inr (by simp only [hi₁d]; omega)
      set aj : ℝ := (a ⟨j, hjlt⟩ : ℝ) with haj
      set lj : ℝ := ((n - 1 - j : ℕ) : ℝ) with hlj
      set u : ℝ := lj + 1 - N with hu
      have hlj1 : (lo k : ℝ) ≤ lj := by
        have : lo k ≤ n - 1 - j := by simp only [hjh] at hjk; omega
        simp only [hlj]
        exact_mod_cast this
      have hu1 : U k ≤ u := by
        simp only [huh] at huh1
        simp only [hu]
        linarith
      have hu0 : 0 ≤ u := hU0.trans hu1
      have hnj : ((n - j : ℕ) : ℝ) = lj + 1 := hlu ⟨j, hjlt⟩
      have hdj := hd ⟨j, hjlt⟩ u (by simp only [hu]; rw [← hnj]) hu0
      simp only at hdj
      rw [← haj, ← hlj] at hdj
      have hj₁v : ((j - j₁ k : ℕ) : ℝ) ≤ lo (k + 1) - lj := by
        have h1 : j - j₁ k + (n - 1 - j) ≤ lo (k + 1) := by
          simp only [hj₁] at hj ⊢
          omega
        have h2 : ((j - j₁ k : ℕ) : ℝ) + lj ≤ lo (k + 1) := by
          simp only [hlj]
          exact_mod_cast h1
        linarith
      have hu2 : u ≤ 2 * U k + 2 := by
        have h1 : (0 : ℝ) ≤ ((j - j₁ k : ℕ) : ℝ) := Nat.cast_nonneg _
        simp only [hu]
        linarith
      have hajm : aj < m := hrow ⟨j, hjlt⟩
      -- the spread of the block
      have hspread : (aj - i₁ k) + ((j - j₁ k : ℕ) : ℝ) ≤ 2 * U k := by
        have h1 := (abs_le.1 hdj).2
        have h2 := (abs_le.1 hdh).1
        have h3 : A * u / T ≤ U k / 20 ∧ A * uh / T ≤ U k / 20 := by
          have key : ∀ v : ℝ, v ≤ 2 * U k + 2 → A * v / T ≤ U k / 20 := by
            intro v hv
            rw [div_le_iff₀ hT0]
            have h4 : 100 * A ≤ T := by linarith only [hT, hL, hB, hA]
            have h5 : A * v ≤ A * (2 * U k + 2) := mul_le_mul_of_nonneg_left hv hA
            have h6 : 4 ≤ U k := by linarith
            have h7 : 100 * A * U k ≤ T * U k := mul_le_mul_of_nonneg_right h4 hU0
            have h8 : 2 * U k + 2 ≤ 5 / 2 * U k := by linarith
              nlinarith only [h5, h7, mul_le_mul_of_nonneg_left h8 hA, hT0, hU0]
          refine ⟨key u hu2, key uh ?_⟩
          have : uh ≤ u := by simp only [huh, hu]; linarith
          linarith
        have h4 : A * T ≤ U k / 20 := by
          have : 20 * A ≤ L * T := by
            have h0 : 0 ≤ L := by linarith
            nlinarith only [mul_le_mul_of_nonneg_left hT100 h0, hL, hB, hA]
          have : 20 * A * T ≤ L * T ^ 2 := by nlinarith only [mul_le_mul_of_nonneg_right this hT0.le]
          linarith
        have h5 : (lo (k + 1) : ℝ) - lo k ≤ U k + 1 := by
          have := hlo1 k
          simp only [hUd] at hlo3 ⊢
          linarith
        have h6 : 100 ≤ U k := by linarith
        linarith
      -- the point to point value
      have hpp : (m - aj) / ρ k + (lj + 1) / (1 - ρ k) ≤ 4 * N - U k ^ 2 / (2 * N) := by
        set d := aj - lj - D₀ with hdd
        have e1 : (m : ℝ) - aj = N - u - d + (0 : ℝ) := by
          simp only [hdd, hu]
          rw [hm]
          ring
        have e2 : lj + 1 = N + u := by simp only [hu]; ring
        rw [e1, e2, add_zero]
        have hdbd : |d| ≤ U k * u / (16 * N) := by
          refine hdj.trans ?_
          have h1 : 24 / 100 * L * u / T ≤ U k * u / (16 * N) := by
            rw [div_le_div_iff₀ hT0 (by positivity)]
            have h2 : 16 * N * (24 / 100) ≤ T ^ 3 * (99 / 100) := by linarith
            have h3 : L * T ^ 2 * T ≤ U k * T := mul_le_mul_of_nonneg_right hUL hT0.le
            have h4 : 0 ≤ L * u := by positivity
            nlinarith only [h4, hT0, hu0, hU0, mul_le_mul_of_nonneg_left h2 h4, mul_le_mul_of_nonneg_right h3 hu0]
          have h5 : A * u / T ≤ 10 / 100 * L * u / T := by
            refine div_le_div_of_nonneg_right ?_ hT0.le
            have : A ≤ 10 / 100 * L := by linarith
            exact mul_le_mul_of_nonneg_right this hu0
          have h6 : A * T ≤ 10 / 100 * L * u / T := by
            rw [le_div_iff₀ hT0]
            have h7 : L * T ^ 2 ≤ u := hUL.trans hu1
            have h8 : A ≤ 10 / 100 * L := by linarith
            have h9 : 1 ≤ L := by linarith
            have h10 : A * T ^ 2 ≤ 10 / 100 * L * T ^ 2 :=
              mul_le_mul_of_nonneg_right h8 (sq_nonneg T)
            have h11 : T ^ 2 ≤ u := le_trans (le_mul_of_one_le_left (sq_nonneg T) h9) h7
            calc A * T * T = A * T ^ 2 := by ring
              _ ≤ 10 / 100 * L * T ^ 2 := h10
              _ ≤ 10 / 100 * L * u := mul_le_mul_of_nonneg_left h11 (by linarith)
          have h12 : 0 ≤ L * u / T := by positivity
          have e3 : ∀ c : ℝ, c / 100 * L * u / T = c / 100 * (L * u / T) := fun c => by ring
          rw [e3] at h1 h5 h6
          linarith
        have hρρ : 0 < ρ k * (1 - ρ k) := mul_pos hρ0 h1ρ
        have hρρ4 : ρ k * (1 - ρ k) ≤ 1 / 4 := by nlinarith only [sq_nonneg (ρ k - 1 / 2)]
        have e4 : (N - u - d) / ρ k + (N + u) / (1 - ρ k) - 4 * N
            = (4 * δ ^ 2 * N - 2 * δ * u - d * (1 / 2 + δ)) / (ρ k * (1 - ρ k)) := by
          rw [hρk] at hρ0 h1ρ ⊢
          have n1 : (1 / 2 - δ) ≠ 0 := hρ0.ne'
          have n2 : (1 - (1 / 2 - δ)) ≠ 0 := h1ρ.ne'
          field_simp
          ring
        have hnum : 4 * δ ^ 2 * N - 2 * δ * u - d * (1 / 2 + δ) ≤ -(U k ^ 2 / (8 * N)) := by
          have f1 : 4 * δ ^ 2 * N = U k ^ 2 / (16 * N) := by
            rw [hδd]
            field_simp
            ring
          have f2 : 2 * δ * u = U k * u / (4 * N) := by
            rw [hδd]
            field_simp
            ring
          have f3 : -(d * (1 / 2 + δ)) ≤ U k * u / (16 * N) := by
            have h1 : -(d * (1 / 2 + δ)) ≤ |d| * (1 / 2 + δ) := by
              rw [← neg_mul]
              exact mul_le_mul_of_nonneg_right (neg_le_abs d) (by linarith)
            have h2 : |d| * (1 / 2 + δ) ≤ |d| * 1 :=
              mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
            linarith
          have f4 : U k ^ 2 / (16 * N) ≤ U k * u / (16 * N) := by
            refine div_le_div_of_nonneg_right ?_ (by positivity)
            rw [sq]
            exact mul_le_mul_of_nonneg_left hu1 hU0
          have f5 : U k * u / (4 * N) = 4 * (U k * u / (16 * N)) := by ring
          have f6 : U k ^ 2 / (8 * N) = 2 * (U k ^ 2 / (16 * N)) := by ring
          rw [f1, f2, f5, f6]
          linarith
        have hq4 : (4 * δ ^ 2 * N - 2 * δ * u - d * (1 / 2 + δ)) / (ρ k * (1 - ρ k))
            ≤ -(U k ^ 2 / (2 * N)) := by
          rw [div_le_iff₀ hρρ]
          refine hnum.trans ?_
          have f7 : U k ^ 2 / (8 * N) = U k ^ 2 / (2 * N) * (1 / 4) := by ring
          rw [f7, neg_mul, neg_le_neg_iff]
          exact mul_le_mul_of_nonneg_left hρρ4 (by positivity)
        linarith
      have hgain : 19 / 10 * (U k * L / T) ≤ U k ^ 2 / (2 * N) := by
        have e1 : 19 / 10 * (U k * L / T) = (19 / 10 * U k * L) / T := by ring
        rw [e1, div_le_div_iff₀ hT0 (by positivity)]
        have h1 : L * T ^ 2 * T ≤ U k * T := mul_le_mul_of_nonneg_right hUL hT0.le
        have h2 : 19 / 10 * (2 * N) ≤ T ^ 3 * (96 / 100) := by linarith
        have h3 : 0 ≤ U k * L := mul_nonneg hU0 (by linarith)
        nlinarith only [h3, hT0, mul_le_mul_of_nonneg_left h2 h3, mul_le_mul_of_nonneg_left h1 hU0,
          pow_pos hT0 3]
      -- the slopes
      have hc1 : 1 / ρ k - 14 / T ≤ T * Real.log (1 + 1 / (T * (ρ k + 1 / T))) := by
        have hr : 0 < ρ k + 1 / T := by positivity
        refine le_trans ?_ (le_log_div hr hT0)
        have h1 : 1 / ρ k - 1 / (T * ρ k ^ 2) ≤ 1 / (ρ k + 1 / T) := by
          rw [div_sub_div _ _ hρ0.ne' (by positivity), div_le_div_iff₀ (by positivity) hr]
          have e1 : (1 * (T * ρ k ^ 2) - ρ k * 1) * (ρ k + 1 / T)
              = T * ρ k ^ 3 - ρ k / T := by
            field_simp
            ring
          rw [e1, one_mul]
          have : 0 ≤ ρ k / T := by positivity
          nlinarith only [this]
        have h2 : 1 / (2 * T * (ρ k + 1 / T) ^ 2) ≤ 1 / (2 * T * ρ k ^ 2) :=
          one_div_le_one_div_of_le (by positivity)
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hρ0.le
              (le_add_of_nonneg_right (by positivity)) 2) (by positivity))
        have h3 : 1 / (T * ρ k ^ 2) + 1 / (2 * T * ρ k ^ 2) ≤ 14 / T := by
          have e1 : 1 / (T * ρ k ^ 2) + 1 / (2 * T * ρ k ^ 2) = (3 / 2 / ρ k ^ 2) / T := by
            field_simp
            ring
          rw [e1]
          refine div_le_div_of_nonneg_right ?_ hT0.le
          rw [div_le_iff₀ (by positivity)]
          nlinarith only [mul_le_mul hρ1 hρ1 (by norm_num) hρ0.le]
        linarith
      have hc2 : 1 / (1 - ρ k) - 14 / T
          ≤ T * Real.log (1 + 1 / (T * (1 - (ρ k - 1 / T)))) := by
        set ρ' := 1 - ρ k with hρ'
        have hρ'0 : 1 / 2 ≤ ρ' := by linarith
        have e0 : 1 - (ρ k - 1 / T) = ρ' + 1 / T := by rw [hρ']; ring
        have hρp : 0 < ρ' := by linarith
        have hr : 0 < ρ' + 1 / T := by positivity
        rw [e0]
        refine le_trans ?_ (le_log_div hr hT0)
        have h1 : 1 / ρ' - 1 / (T * ρ' ^ 2) ≤ 1 / (ρ' + 1 / T) := by
          rw [div_sub_div _ _ hρp.ne' (by positivity), div_le_div_iff₀ (by positivity) hr]
          have e1 : (1 * (T * ρ' ^ 2) - ρ' * 1) * (ρ' + 1 / T) = T * ρ' ^ 3 - ρ' / T := by
            field_simp
            ring
          rw [e1, one_mul]
          have : 0 ≤ ρ' / T := by positivity
          nlinarith only [this]
        have h2 : 1 / (2 * T * (ρ' + 1 / T) ^ 2) ≤ 1 / (2 * T * ρ' ^ 2) :=
          one_div_le_one_div_of_le (by positivity)
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hρp.le
              (le_add_of_nonneg_right (by positivity)) 2) (by positivity))
        have h3 : 1 / (T * ρ' ^ 2) + 1 / (2 * T * ρ' ^ 2) ≤ 14 / T := by
          have e1 : 1 / (T * ρ' ^ 2) + 1 / (2 * T * ρ' ^ 2) = (3 / 2 / ρ' ^ 2) / T := by
            field_simp
            ring
          rw [e1]
          refine div_le_div_of_nonneg_right ?_ hT0.le
          rw [div_le_iff₀ (by positivity)]
          nlinarith only [mul_le_mul hρ'0 hρ'0 (by norm_num) hρp.le]
        linarith
      have hslope : 0 ≤ 1 / ρ k - 14 / T ∧ 0 ≤ 1 / (1 - ρ k) - 14 / T := by
        have h1 : 14 / T ≤ 14 / 100 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hT100
        have h2 : (1 : ℝ) ≤ 1 / ρ k := (le_div_iff₀ hρ0).2 (by linarith)
        have h3 : (1 : ℝ) ≤ 1 / (1 - ρ k) := (le_div_iff₀ h1ρ).2 (by linarith)
        exact ⟨by linarith, by linarith⟩
      have hii : aj - i₁ k ≤ ((i - i₁ k : ℕ) : ℝ) := by
        rw [Nat.cast_sub hi₁i]
        have : aj ≤ i := by simp only [haj]; exact_mod_cast hei
        linarith
      have haj0 : 0 ≤ aj - i₁ k := by
        have h1 : (a ⟨jh k, hjhn k⟩ : ℝ) ≤ aj := by simp only [haj]; exact_mod_cast hmono
        linarith
      have hRHS : (aj - i₁ k) * (1 / ρ k - 14 / T)
          + ((j - j₁ k : ℕ) : ℝ) * (1 / (1 - ρ k) - 14 / T)
          ≤ (i - i₁ k : ℕ) * (T * Real.log (1 + 1 / (T * (ρ k + 1 / T))))
            + (j - j₁ k : ℕ) * (T * Real.log (1 + 1 / (T * (1 - (ρ k - 1 / T))))) :=
        add_le_add (mul_le_mul hii hc1 hslope.1 (Nat.cast_nonneg _))
          (mul_le_mul_of_nonneg_left hc2 (Nat.cast_nonneg _))
      refine le_trans ?_ hRHS
      have hnjv : ((n - j₁ k : ℕ) : ℝ) = ((j - j₁ k : ℕ) : ℝ) + (lj + 1) := by
        have : n - j₁ k = (j - j₁ k) + (n - j) := by omega
        rw [this, Nat.cast_add, hnj]
      have hloss : 14 / T * ((aj - i₁ k) + ((j - j₁ k : ℕ) : ℝ)) ≤ 28 * (U k / T) := by
        refine (mul_le_mul_of_nonneg_left hspread (by positivity)).trans_eq ?_
        ring
      have hbig : 3 * (U k / T) + 28 * (U k / T) + B * T ≤ 19 / 10 * (U k * L / T) := by
        have h1 : B * T ≤ U k * L / T / 10 := by
          rw [le_div_iff₀ (by norm_num), le_div_iff₀ hT0]
          have h2 : L * T ^ 2 * L ≤ U k * L := mul_le_mul_of_nonneg_right hUL (by linarith)
          have h3 : 10 * B ≤ L * L := by
            have h0 : 0 ≤ L := by linarith
            nlinarith only [mul_le_mul_of_nonneg_left hL100 h0, hL, hA, hB]
          nlinarith only [h2, mul_le_mul_of_nonneg_right h3 (sq_nonneg T)]
        have h4 : 31 * (U k / T) ≤ 18 / 10 * (U k * L / T) := by
          have e1 : 18 / 10 * (U k * L / T) = (18 / 10 * L) * (U k / T) := by ring
          rw [e1]
          exact mul_le_mul_of_nonneg_right (by linarith) (div_nonneg hU0 hT0.le)
        linarith
      have split : ((m - i₁ k : ℕ) : ℝ) / ρ k + ((n - j₁ k : ℕ) : ℝ) / (1 - ρ k)
          = (m - aj) / ρ k + (lj + 1) / (1 - ρ k)
            + (aj - i₁ k) / ρ k + ((j - j₁ k : ℕ) : ℝ) / (1 - ρ k) := by
        rw [hm', hnjv]
        ring
      have eR : (aj - i₁ k) * (1 / ρ k - 14 / T)
          + ((j - j₁ k : ℕ) : ℝ) * (1 / (1 - ρ k) - 14 / T)
          = (aj - i₁ k) / ρ k + ((j - j₁ k : ℕ) : ℝ) / (1 - ρ k)
            - 14 / T * ((aj - i₁ k) + ((j - j₁ k : ℕ) : ℝ)) := by ring
      rw [eR]
      simp only [hqd]
      rw [split]
      linarith
    have hb := block_estimate ha (jh := jh k) hT100 hi₁m hj₁n hρk hδ0 hδ hU0 htq hsmall
      hsize (β k) M hMq (fun ω i j => rfl) htq0
    have ev : U k / T ^ 2 = 2 ^ k * L := by
      simp only [hUd]
      field_simp
    rw [ev] at hb
    refine hb.trans ?_
    have h1 : Real.exp (100 - 2 * (2 ^ k * L))
        ≤ Real.exp 100 * Real.exp (-(2 ^ k * L)) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have : 0 ≤ (2 : ℝ) ^ k * L := mul_nonneg (by positivity) (by linarith)
      linarith
    linarith
  refine (sum_le_sum hblock).trans ?_
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left (sum_exp_dyadic_le (by linarith) S)
    (by positivity)).trans_eq ?_
  unfold cutConst
  ring

end FiniteRangeExclusion.Tasep
