/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

/-!
# Chapter 2: records

`R(t) = t^α max (1, max_{u ≤ t} q(u) u^{-α})`, its growth, records, the iteration at the end of
Proposition 3.3, and the counting of Corollary 7.2. Here `q` is any function on the integers.
-/

@[expose] public section

set_option autoImplicit false

open Filter Real
open scoped Topology

namespace ProximityRoutesKPZ
namespace Ch2

variable {q : ℕ → ℝ} {α s t : ℝ}

/-- `max (1, max over integers u ≤ t of q(u) u^(-α))`. -/
noncomputable def Mq (q : ℕ → ℝ) (α t : ℝ) : ℝ :=
  (Finset.Icc 1 ⌊t⌋₊).fold max 1 fun u => q u * (u : ℝ) ^ (-α)

/-- `R(t)`. -/
noncomputable def Rq (q : ℕ → ℝ) (α t : ℝ) : ℝ := t ^ α * Mq q α t

/-- `L` is a record. -/
def IsRecord (q : ℕ → ℝ) (α : ℝ) (L : ℕ) : Prop := 1 ≤ L ∧ q L = Rq q α L

lemma one_le_Mq : 1 ≤ Mq q α t := by
  unfold Mq
  exact Finset.le_fold_max.2 (Or.inl le_rfl)

lemma Mq_pos : 0 < Mq q α t := one_pos.trans_le one_le_Mq

lemma le_Mq {u : ℕ} (hu : 1 ≤ u) (hut : u ≤ ⌊t⌋₊) : q u * (u : ℝ) ^ (-α) ≤ Mq q α t := by
  unfold Mq
  exact Finset.le_fold_max.2 (Or.inr ⟨u, Finset.mem_Icc.2 ⟨hu, hut⟩, le_rfl⟩)

lemma Mq_le {c : ℝ} (h1 : 1 ≤ c) (h : ∀ u : ℕ, 1 ≤ u → u ≤ ⌊t⌋₊ → q u * (u : ℝ) ^ (-α) ≤ c) :
    Mq q α t ≤ c := by
  unfold Mq
  exact Finset.fold_max_le.2 ⟨h1, fun u hu => h u (Finset.mem_Icc.1 hu).1 (Finset.mem_Icc.1 hu).2⟩

lemma Mq_mono (h : s ≤ t) : Mq q α s ≤ Mq q α t :=
  Mq_le one_le_Mq fun _ hu hus => le_Mq hu (hus.trans (Nat.floor_le_floor h))

lemma rpow_le_Rq (ht : 0 ≤ t) : t ^ α ≤ Rq q α t :=
  le_mul_of_one_le_right (rpow_nonneg ht _) one_le_Mq

lemma Rq_pos (ht : 0 < t) : 0 < Rq q α t := mul_pos (rpow_pos_of_pos ht _) Mq_pos

lemma Rq_mono (hα : 0 ≤ α) (hs : 0 ≤ s) (h : s ≤ t) : Rq q α s ≤ Rq q α t :=
  mul_le_mul (rpow_le_rpow hs h hα) (Mq_mono h) Mq_pos.le (rpow_nonneg (hs.trans h) _)

lemma mul_rpow_neg_cancel {x : ℝ} (hx : 0 < x) (y : ℝ) : x ^ α * (y * x ^ (-α)) = y := by
  rw [mul_left_comm, ← rpow_add hx, add_neg_cancel, rpow_zero, mul_one]

lemma q_le_Rq {u : ℕ} (hu : 1 ≤ u) : q u ≤ Rq q α u := by
  have hu0 : (0 : ℝ) < u := by exact_mod_cast hu
  have h := mul_le_mul_of_nonneg_left (le_Mq (q := q) (α := α) (t := u) hu
    (by rw [Nat.floor_natCast])) (rpow_nonneg hu0.le α)
  rwa [mul_rpow_neg_cancel hu0] at h

/-- `q(s) = o(s)` implies `R(t) = o(t)`. -/
lemma tendsto_Rq_div (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hq : Tendsto (fun n : ℕ => q n / n) atTop (𝓝 0)) :
    Tendsto (fun t => Rq q α t / t) atTop (𝓝 0) := by
  refine Metric.tendsto_atTop.2 fun ε hε => ?_
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hq.eventually_le_const (half_pos hε))
  set B : ℝ := Mq q α N with hB
  have h0 : Tendsto (fun t : ℝ => B * t ^ (-(1 - α))) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop (sub_pos.2 hα1)).const_mul B
  obtain ⟨T, hT⟩ := eventually_atTop.1
    ((h0.eventually_lt_const (half_pos hε)).and (eventually_ge_atTop (1 : ℝ)))
  refine ⟨T, fun t ht => ?_⟩
  obtain ⟨h1, ht1⟩ := hT t ht
  have ht0 : (0 : ℝ) < t := one_pos.trans_le ht1
  have hM : Mq q α t ≤ B + ε / 2 * t ^ (1 - α) := by
    have hpos : 0 ≤ ε / 2 * t ^ (1 - α) := mul_nonneg (half_pos hε).le (rpow_nonneg ht0.le _)
    refine Mq_le (le_add_of_le_of_nonneg one_le_Mq hpos) fun u hu hut => ?_
    have hu0 : (0 : ℝ) < u := by exact_mod_cast hu
    rcases le_total u N with h | h
    · exact le_add_of_le_of_nonneg (le_Mq hu (by rwa [Nat.floor_natCast])) hpos
    · have h2 := hN u h
      rw [div_le_iff₀ hu0] at h2
      have h3 : (u : ℝ) ≤ t := (Nat.cast_le.2 hut).trans (Nat.floor_le ht0.le)
      have h4 : q u * (u : ℝ) ^ (-α) ≤ ε / 2 * (u : ℝ) ^ (1 - α) := by
        refine (mul_le_mul_of_nonneg_right h2 (rpow_nonneg hu0.le _)).trans_eq ?_
        rw [sub_eq_add_neg, rpow_add hu0, rpow_one]
        ring
      refine le_add_of_nonneg_of_le (zero_le_one.trans one_le_Mq) (h4.trans ?_)
      exact mul_le_mul_of_nonneg_left (rpow_le_rpow hu0.le h3 (sub_pos.2 hα1).le) (half_pos hε).le
  have h5 : Rq q α t / t ≤ B * t ^ (-(1 - α)) + ε / 2 := by
    rw [div_le_iff₀ ht0]
    refine (mul_le_mul_of_nonneg_left hM (rpow_nonneg ht0.le _)).trans_eq ?_
    have e1 : t ^ α = t ^ (-(1 - α)) * t := by
      nth_rw 3 [← rpow_one t]
      rw [← rpow_add ht0]
      congr 1
      ring
    have e2 : t ^ α * t ^ (1 - α) = t := by
      rw [← rpow_add ht0, add_sub_cancel, rpow_one]
    linear_combination B * e1 + ε / 2 * e2
  rw [dist_zero_right, norm_of_nonneg (div_nonneg (Rq_pos ht0).le ht0.le)]
  linarith

/-- If the maximum grows on `(a, b]`, there is a record in `(a, b]`. -/
lemma exists_record {a b : ℝ} (h : Mq q α a < Mq q α b) :
    ∃ L : ℕ, IsRecord q α L ∧ ⌊a⌋₊ < L ∧ L ≤ ⌊b⌋₊ ∧ Mq q α L = Mq q α b := by
  have h1 : 1 < Mq q α b := one_le_Mq.trans_lt h
  have h2 : Mq q α b ≤ (Finset.Icc 1 ⌊b⌋₊).fold max 1 fun u => q u * (u : ℝ) ^ (-α) := le_rfl
  rcases Finset.le_fold_max.1 h2 with h3 | ⟨L, hL, hle⟩
  · exact absurd h3 (not_le.2 h1)
  obtain ⟨hL1, hLb⟩ := Finset.mem_Icc.1 hL
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL1
  have hLa : ⌊a⌋₊ < L := by
    by_contra hc
    exact absurd (hle.trans (le_Mq hL1 (not_lt.1 hc))) (not_le.2 h)
  have hself : q L * (L : ℝ) ^ (-α) ≤ Mq q α L := le_Mq hL1 (by rw [Nat.floor_natCast])
  have hMb : Mq q α L ≤ Mq q α b :=
    Mq_le one_le_Mq fun u hu huL => le_Mq hu (by rw [Nat.floor_natCast] at huL; omega)
  have he : Mq q α L = Mq q α b := le_antisymm hMb (hle.trans hself)
  have hq : q L * (L : ℝ) ^ (-α) = Mq q α L := le_antisymm hself (he.le.trans hle)
  refine ⟨L, ⟨hL1, ?_⟩, hLa, hLb, he⟩
  rw [Rq, ← hq, mul_rpow_neg_cancel hL0]

/-- If `q(u) u^(-α)` is unbounded, there are arbitrarily large records. -/
lemma exists_record_ge (h : ∀ c : ℝ, ∃ u : ℕ, 1 ≤ u ∧ c < q u * (u : ℝ) ^ (-α)) (N : ℕ) :
    ∃ L : ℕ, N ≤ L ∧ IsRecord q α L := by
  obtain ⟨u, hu, hlt⟩ := h (Mq q α N)
  have : Mq q α N < Mq q α u := hlt.trans_le (le_Mq hu (by rw [Nat.floor_natCast]))
  obtain ⟨L, hL, hNL, -, -⟩ := exists_record this
  rw [Nat.floor_natCast] at hNL
  exact ⟨L, hNL.le, hL⟩

/-- A large ratio `R(Bt) / R(t)` gives a record in `(t, Bt]`. -/
lemma exists_record_of_ratio {B β : ℝ} (hB : 1 ≤ B) (hβ : α ≤ β) (ht : 0 < t)
    (h : B ^ β * Rq q α t < Rq q α (B * t)) :
    ∃ L : ℕ, IsRecord q α L ∧ t < L ∧ (L : ℝ) ≤ B * t ∧
      Rq q α (B * t) = (B * t / L) ^ α * Rq q α L := by
  have hB0 : (0 : ℝ) < B := one_pos.trans_le hB
  have hM : Mq q α t < Mq q α (B * t) := by
    by_contra hc
    have h1 : Rq q α (B * t) ≤ B ^ β * Rq q α t := by
      rw [Rq, Rq, mul_rpow hB0.le ht.le, mul_assoc]
      exact mul_le_mul (rpow_le_rpow_of_exponent_le hB hβ)
        (mul_le_mul_of_nonneg_left (not_lt.1 hc) (rpow_nonneg ht.le _))
        (mul_nonneg (rpow_nonneg ht.le _) Mq_pos.le) (rpow_nonneg hB0.le _)
    exact absurd h (not_lt.2 h1)
  obtain ⟨L, hL, htL, hLb, he⟩ := exists_record hM
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL.1
  refine ⟨L, hL, (Nat.floor_lt ht.le).1 htL,
    (Nat.le_floor_iff (mul_pos hB0 ht).le).1 hLb, ?_⟩
  rw [Rq, Rq, he, ← mul_assoc, ← mul_rpow (div_nonneg (mul_pos hB0 ht).le hL0.le) hL0.le,
    div_mul_cancel₀ _ hL0.ne']

/-- The iteration which ends the proof of Proposition 3.3. -/
lemma exists_ratio_bound {B β t₀ : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hB : 1 < B) (ht₀ : 1 ≤ t₀)
    (h : ∀ t, t₀ ≤ t → Rq q α (B * t) ≤ B ^ β * Rq q α t) :
    ∃ C : ℝ, 0 < C ∧ ∀ s t : ℝ, 1 ≤ s → s ≤ t → Rq q α t ≤ C * (t / s) ^ β * Rq q α s := by
  have hB0 : (0 : ℝ) < B := one_pos.trans hB
  have ht₀0 : (0 : ℝ) < t₀ := one_pos.trans_le ht₀
  have far : ∀ s t : ℝ, t₀ ≤ s → s ≤ t → Rq q α t ≤ B ^ β * (t / s) ^ β * Rq q α s := by
    intro s t hs hst
    have hs0 : 0 < s := ht₀0.trans_le hs
    have iter : ∀ n : ℕ, Rq q α (B ^ n * s) ≤ (B ^ β) ^ n * Rq q α s := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        have h1 : t₀ ≤ B ^ n * s :=
          hs.trans (le_mul_of_one_le_left hs0.le (one_le_pow₀ hB.le))
        have h2 := h _ h1
        rw [← mul_assoc, ← pow_succ'] at h2
        refine h2.trans ?_
        rw [pow_succ', mul_assoc]
        exact mul_le_mul_of_nonneg_left ih (rpow_nonneg hB0.le _)
    have hr : 1 ≤ t / s := (one_le_div hs0).2 hst
    obtain ⟨n, hn1, hn2⟩ := exists_nat_pow_near hr hB
    have h3 : t ≤ B ^ (n + 1) * s := ((div_lt_iff₀ hs0).1 hn2).le
    refine (Rq_mono hα (hs0.le.trans hst) h3).trans ((iter (n + 1)).trans ?_)
    refine mul_le_mul_of_nonneg_right ?_ (Rq_pos hs0).le
    rw [pow_succ']
    refine mul_le_mul_of_nonneg_left ?_ (rpow_nonneg hB0.le _)
    rw [← rpow_natCast, ← rpow_mul hB0.le, mul_comm, rpow_mul hB0.le, rpow_natCast]
    exact rpow_le_rpow (pow_nonneg hB0.le _) hn1 hβ
  set A : ℝ := B ^ β * Rq q α t₀ with hA
  have hA0 : 0 < A := mul_pos (rpow_pos_of_pos hB0 _) (Rq_pos ht₀0)
  have hBβ : 0 < B ^ β := rpow_pos_of_pos hB0 _
  refine ⟨B ^ β + A * B ^ β + A, by positivity, fun s t hs hst => ?_⟩
  have hs0 : 0 < s := one_pos.trans_le hs
  have ht0 : 0 < t := hs0.trans_le hst
  have hr0 : 0 ≤ (t / s) ^ β := rpow_nonneg (div_pos ht0 hs0).le _
  have hRs : 1 ≤ Rq q α s := (one_le_rpow hs hα).trans (rpow_le_Rq hs0.le)
  have finish : ∀ c : ℝ, 0 ≤ c → c ≤ B ^ β + A * B ^ β + A →
      Rq q α t ≤ c * (t / s) ^ β * Rq q α s →
      Rq q α t ≤ (B ^ β + A * B ^ β + A) * (t / s) ^ β * Rq q α s := fun c _ hc h' =>
    h'.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc hr0) (Rq_pos hs0).le)
  have hAB : 0 ≤ A * B ^ β := (mul_pos hA0 hBβ).le
  rcases le_total t₀ s with h1 | h1
  · exact finish _ hBβ.le (by linarith) (far s t h1 hst)
  -- below the threshold
  have hsr : t ≤ t₀ * (t / s) := by
    rw [mul_div_assoc', le_div_iff₀ hs0, mul_comm t₀]
    exact mul_le_mul_of_nonneg_left h1 ht0.le
  have hr1 : 1 ≤ t / s := (one_le_div hs0).2 hst
  have h2 : Rq q α t ≤ A * (t / s) ^ β := by
    have h3 : t ≤ max t t₀ := le_max_left _ _
    have h4 := far t₀ (max t t₀) le_rfl (le_max_right _ _)
    refine (Rq_mono hα ht0.le h3).trans (h4.trans ?_)
    have h5 : max t t₀ / t₀ ≤ t / s := by
      rw [div_le_iff₀ ht₀0, mul_comm]
      exact max_le hsr (le_mul_of_one_le_right ht₀0.le hr1)
    have h6 : (max t t₀ / t₀) ^ β ≤ (t / s) ^ β :=
      rpow_le_rpow (div_nonneg (ht₀0.le.trans (le_max_right _ _)) ht₀0.le) h5 hβ
    calc B ^ β * (max t t₀ / t₀) ^ β * Rq q α t₀ = A * (max t t₀ / t₀) ^ β := by rw [hA]; ring
      _ ≤ A * (t / s) ^ β := mul_le_mul_of_nonneg_left h6 hA0.le
  exact finish A hA0.le (by linarith) (h2.trans (le_mul_of_one_le_right
    (mul_nonneg hA0.le hr0) hRs))

open Classical in
/-- The dyadic intervals `(2^j, 2^(j+1)]`, `j0 ≤ j < j1`, which contain a record. -/
noncomputable def recordScales (q : ℕ → ℝ) (α : ℝ) (j0 j1 : ℕ) : Finset ℕ :=
  (Finset.Ico j0 j1).filter fun j => ∃ L : ℕ, IsRecord q α L ∧ 2 ^ j < L ∧ L ≤ 2 ^ (j + 1)

/-- The maximum grows only across intervals with a record. -/
lemma Mq_le_pow_card {K : ℝ} (hK : 1 ≤ K)
    (h : ∀ j : ℕ, Mq q α (2 ^ (j + 1) : ℕ) ≤ K * Mq q α (2 ^ j : ℕ)) {j0 j1 : ℕ} (hj : j0 ≤ j1) :
    Mq q α (2 ^ j1 : ℕ) ≤ K ^ (recordScales q α j0 j1).card * Mq q α (2 ^ j0 : ℕ) := by
  classical
  induction j1, hj using Nat.le_induction with
  | base => simp [recordScales]
  | succ n hn ih =>
    have hs : recordScales q α j0 (n + 1)
        = if ∃ L : ℕ, IsRecord q α L ∧ 2 ^ n < L ∧ L ≤ 2 ^ (n + 1)
          then insert n (recordScales q α j0 n) else recordScales q α j0 n := by
      rw [recordScales, ← Finset.insert_Ico_right_eq_Ico_add_one hn, Finset.filter_insert]
      rfl
    have hK0 : 0 ≤ K := zero_le_one.trans hK
    rw [hs]
    split_ifs with hr
    · have hn' : n ∉ recordScales q α j0 n := by simp [recordScales]
      rw [Finset.card_insert_of_notMem hn', pow_succ', mul_assoc]
      exact (h n).trans (mul_le_mul_of_nonneg_left ih hK0)
    · refine le_trans ?_ ih
      by_contra hc
      obtain ⟨L, hL, h1, h2, -⟩ := exists_record (not_le.1 hc)
      rw [Nat.floor_natCast] at h1 h2
      exact hr ⟨L, hL, h1, h2⟩

end Ch2
end ProximityRoutesKPZ
