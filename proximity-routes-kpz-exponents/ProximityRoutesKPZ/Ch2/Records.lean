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
  exact (Finset.le_fold_max _).2 (Or.inl le_rfl)

lemma Mq_pos : 0 < Mq q α t := one_pos.trans_le one_le_Mq

lemma le_Mq {u : ℕ} (hu : 1 ≤ u) (hut : u ≤ ⌊t⌋₊) : q u * (u : ℝ) ^ (-α) ≤ Mq q α t := by
  unfold Mq
  exact (Finset.le_fold_max _).2 (Or.inr ⟨u, Finset.mem_Icc.2 ⟨hu, hut⟩, le_rfl⟩)

lemma Mq_le {c : ℝ} (h1 : 1 ≤ c) (h : ∀ u : ℕ, 1 ≤ u → u ≤ ⌊t⌋₊ → q u * (u : ℝ) ^ (-α) ≤ c) :
    Mq q α t ≤ c := by
  unfold Mq
  exact (Finset.fold_max_le _).2 ⟨h1, fun u hu => h u (Finset.mem_Icc.1 hu).1 (Finset.mem_Icc.1 hu).2⟩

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
  rcases (Finset.le_fold_max _).1 h2 with h3 | ⟨L, hL, hle⟩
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
      rw [Finset.card_insert_of_notMem hn', pow_succ' K, mul_assoc]
      exact (h n).trans (mul_le_mul_of_nonneg_left ih hK0)
    · refine le_trans ?_ ih
      by_contra hc
      obtain ⟨L, hL, h1, h2, -⟩ := exists_record (not_le.1 hc)
      rw [Nat.floor_natCast] at h1 h2
      exact hr ⟨L, hL, h1, h2⟩

/-- **Corollary 7.2**, from the lower bound of Proposition 7.1 and the upper growth of
Proposition 3.3: between `h^100` and `h^4000` at least `c log h` dyadic intervals contain a record,
and `R ≥ h^4` at these records. -/
theorem many_records {c C : ℝ} (hc : 0 < c) (hC : 0 < C)
    (hlow : ∀ᶠ n : ℕ in atTop, c * (n : ℝ) ^ (1 / 20 : ℝ) ≤ q n)
    (hup : ∀ s t : ℝ, 1 ≤ s → s ≤ t →
      Rq q (1 / 100) t ≤ C * (t / s) ^ (7 / 10 : ℝ) * Rq q (1 / 100) s) :
    ∃ c' : ℝ, 0 < c' ∧ ∀ᶠ h : ℝ in atTop,
      c' * log h ≤ (recordScales q (1 / 100) ⌈100 * logb 2 h⌉₊ ⌊4000 * logb 2 h⌋₊).card ∧
      ∀ L : ℕ, IsRecord q (1 / 100) L → h ^ 100 ≤ (L : ℝ) → h ^ 4 ≤ Rq q (1 / 100) L := by
  set α : ℝ := 1 / 100 with hα
  set K : ℝ := max 2 (C * 2 ^ (7 / 10 : ℝ)) with hK
  have hK1 : 1 < K := lt_of_lt_of_le one_lt_two (le_max_left _ _)
  have hlK : 0 < log K := log_pos hK1
  have hl2 : (0 : ℝ) < log 2 := log_pos one_lt_two
  have hdouble : ∀ j : ℕ, Mq q α (2 ^ (j + 1) : ℕ) ≤ K * Mq q α (2 ^ j : ℕ) := by
    intro j
    set t : ℝ := ((2 ^ j : ℕ) : ℝ) with ht
    have ht1 : 1 ≤ t := by
      rw [ht]; exact_mod_cast Nat.one_le_two_pow
    have ht0 : 0 < t := one_pos.trans_le ht1
    have e : ((2 ^ (j + 1) : ℕ) : ℝ) = 2 * t := by rw [ht]; push_cast; ring
    rw [e]
    have h := hup t (2 * t) ht1 (by linarith)
    rw [mul_div_assoc, div_self ht0.ne', mul_one] at h
    have h1 : t ^ α * Mq q α (2 * t) ≤ (2 * t) ^ α * Mq q α (2 * t) :=
      mul_le_mul_of_nonneg_right (rpow_le_rpow ht0.le (by linarith) (by rw [hα]; norm_num))
        Mq_pos.le
    have h2 : t ^ α * Mq q α (2 * t) ≤ t ^ α * (K * Mq q α t) := by
      refine h1.trans (h.trans ?_)
      rw [Rq, mul_left_comm]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (le_max_right _ _) Mq_pos.le) (rpow_nonneg ht0.le _)
    exact le_of_mul_le_mul_left h2 (rpow_pos_of_pos ht0 _)
  obtain ⟨N, hN⟩ := eventually_atTop.1 hlow
  set A : ℝ := C * Rq q α 1 with hA
  have hA0 : 0 < A := mul_pos hC (Rq_pos one_pos)
  refine ⟨1 / log K, by positivity, ?_⟩
  have hlog : Tendsto log atTop atTop := tendsto_log_atTop
  filter_upwards [eventually_ge_atTop (2 : ℝ), eventually_ge_atTop (N : ℝ),
    eventually_ge_atTop c⁻¹, hlog.eventually_ge_atTop (log A - log c + log 2)]
    with h h2 hNh hch hlh
  have hh0 : (0 : ℝ) < h := by linarith
  have hh1 : (1 : ℝ) ≤ h := by linarith
  set l : ℝ := logb 2 h with hl
  have hl1 : 1 ≤ l := by
    rw [hl, le_logb_iff_rpow_le one_lt_two hh0, rpow_one]
    exact h2
  have hll : l * log 2 = log h := by
    rw [hl, logb, div_mul_cancel₀ _ hl2.ne']
  set j0 := ⌈100 * l⌉₊ with hj0
  set j1 := ⌊4000 * l⌋₊ with hj1
  have hj0l : (j0 : ℝ) ≤ 100 * l + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hj0g : 100 * l ≤ (j0 : ℝ) := Nat.le_ceil _
  have hj1g : 4000 * l - 1 ≤ (j1 : ℝ) := (Nat.sub_one_lt_floor _).le
  have hj : j0 ≤ j1 := by
    have : (j0 : ℝ) ≤ j1 := by linarith
    exact_mod_cast this
  have big : ∀ L : ℕ, h ^ 100 ≤ (L : ℝ) → c * h ^ 5 ≤ q L := by
    intro L hL
    have h3 : h ≤ h ^ 100 := le_self_pow₀ hh1 (by norm_num)
    have h4 : N ≤ L := by exact_mod_cast hNh.trans (h3.trans hL)
    refine le_trans (mul_le_mul_of_nonneg_left ?_ hc.le) (hN L h4)
    have h5 : ((h ^ 100 : ℝ)) ^ (1 / 20 : ℝ) = h ^ 5 := by
      rw [← rpow_natCast h 100, ← rpow_mul hh0.le, ← rpow_natCast h 5]
      norm_num
    rw [← h5]
    exact rpow_le_rpow (by positivity) hL (by norm_num)
  constructor
  swap
  · intro L hL hLh
    have h3 : h ^ 4 ≤ c * h ^ 5 := by
      have : 1 ≤ c * h := by
        have := mul_le_mul_of_nonneg_left hch hc.le
        rwa [mul_inv_cancel₀ hc.ne'] at this
      calc h ^ 4 = 1 * h ^ 4 := (one_mul _).symm
        _ ≤ c * h * h ^ 4 := mul_le_mul_of_nonneg_right this (by positivity)
        _ = c * h ^ 5 := by ring
    rw [← hL.2]
    exact h3.trans (big L hLh)
  have hcard := Mq_le_pow_card hK1.le hdouble hj
  set n := (recordScales q α j0 j1).card with hn
  have pow2 : ∀ j : ℕ, ((2 ^ j : ℕ) : ℝ) = (2 : ℝ) ^ (j : ℝ) := fun j => by
    rw [rpow_natCast]; push_cast; rfl
  have hlo : c * (2 : ℝ) ^ ((j1 : ℝ) * (1 / 20 - α)) ≤ Mq q α (2 ^ j1 : ℕ) := by
    have h1 : h ^ 100 ≤ ((2 ^ j1 : ℕ) : ℝ) := by
      have e : h ^ 100 = (2 : ℝ) ^ (100 * l) := by
        rw [mul_comm, rpow_mul zero_le_two, hl, rpow_logb two_pos (by norm_num) hh0]
        exact (rpow_natCast h 100).symm
      rw [pow2, e]
      exact rpow_le_rpow_of_exponent_le one_le_two (by linarith)
    have h3 : h ≤ h ^ 100 := le_self_pow₀ hh1 (by norm_num)
    have h4 : N ≤ 2 ^ j1 := by exact_mod_cast hNh.trans (h3.trans h1)
    have h5 := mul_le_mul_of_nonneg_right (hN _ h4)
      (rpow_nonneg (Nat.cast_nonneg (α := ℝ) (2 ^ j1)) (-α))
    refine le_trans (le_of_eq ?_) (h5.trans (le_Mq Nat.one_le_two_pow (by rw [Nat.floor_natCast])))
    rw [mul_assoc, ← rpow_add (by positivity), pow2, ← rpow_mul zero_le_two]
    congr 2
  have hhi : Mq q α (2 ^ j0 : ℕ) ≤ A * (2 : ℝ) ^ ((j0 : ℝ) * (7 / 10 - α)) := by
    set t : ℝ := ((2 ^ j0 : ℕ) : ℝ) with ht
    have ht1 : 1 ≤ t := by
      rw [ht]; exact_mod_cast Nat.one_le_two_pow
    have ht0 : 0 < t := one_pos.trans_le ht1
    have h1 := hup 1 t le_rfl ht1
    rw [div_one, Rq] at h1
    have e : t ^ (7 / 10 : ℝ) = t ^ α * (2 : ℝ) ^ ((j0 : ℝ) * (7 / 10 - α)) := by
      have : (2 : ℝ) ^ ((j0 : ℝ) * (7 / 10 - α)) = t ^ (7 / 10 - α) := by
        rw [ht, pow2, ← rpow_mul zero_le_two]
      rw [this, ← rpow_add ht0]
      congr 1
      ring
    refine le_of_mul_le_mul_left (h1.trans_eq ?_) (rpow_pos_of_pos ht0 α)
    rw [e, hA]
    ring
  have h1 : c * (2 : ℝ) ^ ((j1 : ℝ) * (1 / 20 - α))
      ≤ K ^ n * (A * (2 : ℝ) ^ ((j0 : ℝ) * (7 / 10 - α))) :=
    hlo.trans (hcard.trans (mul_le_mul_of_nonneg_left hhi (pow_nonneg (by linarith) _)))
  have hK0 : 0 < K := by linarith
  have h3 := log_le_log (mul_pos hc (rpow_pos_of_pos two_pos _)) h1
  rw [log_mul hc.ne' (rpow_pos_of_pos two_pos _).ne', log_rpow two_pos,
    log_mul (pow_pos hK0 _).ne' (mul_pos hA0 (rpow_pos_of_pos two_pos _)).ne', log_pow,
    log_mul hA0.ne' (rpow_pos_of_pos two_pos _).ne', log_rpow two_pos] at h3
  have e1 : (1 / 20 : ℝ) - α = 4 / 100 := by rw [hα]; norm_num
  have e2 : (7 / 10 : ℝ) - α = 69 / 100 := by rw [hα]; norm_num
  rw [e1, e2] at h3
  have h4 := mul_le_mul_of_nonneg_right hj1g hl2.le
  have h5 := mul_le_mul_of_nonneg_right hj0l hl2.le
  have hlh0 : 0 ≤ log h := log_nonneg hh1
  rw [one_div_mul_eq_div, div_le_iff₀ hlK]
  nlinarith

end Ch2
end ProximityRoutesKPZ
