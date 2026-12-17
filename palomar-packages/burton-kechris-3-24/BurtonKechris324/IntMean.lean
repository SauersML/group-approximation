/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

/-!
# An invariant mean on the integers

`exists_mean`: there is a finitely additive probability measure on all subsets of the infinite
cyclic group that is invariant under translation. It is the limit, along an ultrafilter, of the
proportion of a set among the integers `0, …, n - 1`. Translation by the generator changes this
proportion by at most `1 / n`.
-/

@[expose] public section

set_option autoImplicit false

namespace BurtonKechris324

open Filter Topology

/-- The proportion of `s` among the integers `0, …, n - 1`. -/
noncomputable def avg (s : Set (Multiplicative ℤ)) (n : ℕ) : ℝ :=
  (∑ k ∈ Finset.range n,
    s.indicator (1 : Multiplicative ℤ → ℝ) (Multiplicative.ofAdd (k : ℤ))) / (n : ℝ)

theorem indicator_eq_one {s : Set (Multiplicative ℤ)} {z : Multiplicative ℤ} (h : z ∈ s) :
    s.indicator (1 : Multiplicative ℤ → ℝ) z = 1 := Set.indicator_of_mem h _

theorem indicator_eq_zero {s : Set (Multiplicative ℤ)} {z : Multiplicative ℤ} (h : z ∉ s) :
    s.indicator (1 : Multiplicative ℤ → ℝ) z = 0 := Set.indicator_of_notMem h _

theorem indicator_bounds (s : Set (Multiplicative ℤ)) (z : Multiplicative ℤ) :
    0 ≤ s.indicator (1 : Multiplicative ℤ → ℝ) z ∧
      s.indicator (1 : Multiplicative ℤ → ℝ) z ≤ 1 := by
  by_cases h : z ∈ s
  · rw [indicator_eq_one h]
    exact ⟨zero_le_one, le_rfl⟩
  · rw [indicator_eq_zero h]
    exact ⟨le_rfl, zero_le_one⟩

theorem avg_nonneg (s : Set (Multiplicative ℤ)) (n : ℕ) : 0 ≤ avg s n :=
  div_nonneg (Finset.sum_nonneg fun _ _ => (indicator_bounds s _).1) (Nat.cast_nonneg n)

theorem avg_le_one (s : Set (Multiplicative ℤ)) (n : ℕ) : avg s n ≤ 1 := by
  refine div_le_one_of_le₀ ?_ (Nat.cast_nonneg n)
  calc ∑ k ∈ Finset.range n,
        s.indicator (1 : Multiplicative ℤ → ℝ) (Multiplicative.ofAdd (k : ℤ))
      ≤ ∑ _k ∈ Finset.range n, (1 : ℝ) := Finset.sum_le_sum fun _ _ => (indicator_bounds s _).2
    _ = (n : ℝ) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]

theorem avg_univ {n : ℕ} (hn : 1 ≤ n) : avg Set.univ n = 1 := by
  have h0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have h1 : ∑ k ∈ Finset.range n, (Set.univ : Set (Multiplicative ℤ)).indicator
      (1 : Multiplicative ℤ → ℝ) (Multiplicative.ofAdd (k : ℤ)) = (n : ℝ) := by
    rw [Finset.sum_congr rfl fun (k : ℕ) _ =>
      indicator_eq_one (Set.mem_univ (Multiplicative.ofAdd (k : ℤ))), Finset.sum_const,
      Finset.card_range, nsmul_eq_mul, mul_one]
  unfold avg
  rw [h1, div_self h0.ne']

theorem avg_union {s t : Set (Multiplicative ℤ)} (h : Disjoint s t) (n : ℕ) :
    avg (s ∪ t) n = avg s n + avg t n := by
  have h1 : ∀ z, (s ∪ t).indicator (1 : Multiplicative ℤ → ℝ) z
      = s.indicator (1 : Multiplicative ℤ → ℝ) z + t.indicator (1 : Multiplicative ℤ → ℝ) z := by
    intro z
    by_cases hs : z ∈ s
    · have ht : z ∉ t := fun ht => Set.disjoint_left.mp h hs ht
      rw [indicator_eq_one hs, indicator_eq_zero ht,
        indicator_eq_one (show z ∈ s ∪ t from Or.inl hs), add_zero]
    · by_cases ht : z ∈ t
      · rw [indicator_eq_zero hs, indicator_eq_one ht,
          indicator_eq_one (show z ∈ s ∪ t from Or.inr ht), zero_add]
      · rw [indicator_eq_zero hs, indicator_eq_zero ht,
          indicator_eq_zero (show z ∉ s ∪ t from fun hst => Or.elim hst hs ht), add_zero]
  unfold avg
  rw [Finset.sum_congr rfl fun (k : ℕ) _ => h1 (Multiplicative.ofAdd (k : ℤ)),
    Finset.sum_add_distrib, add_div]

/-- Translation by the generator changes the proportion by at most `1 / n`. -/
theorem avg_shift (s : Set (Multiplicative ℤ)) (n : ℕ) :
    |avg ((fun x => Multiplicative.ofAdd (1 : ℤ) * x) '' s) n - avg s n| ≤ 1 / (n : ℝ) := by
  obtain ⟨t, ht⟩ : ∃ t, t = (fun x => Multiplicative.ofAdd (1 : ℤ) * x) '' s := ⟨_, rfl⟩
  rw [← ht]
  have h1 : ∀ k : ℕ, s.indicator (1 : Multiplicative ℤ → ℝ) (Multiplicative.ofAdd (k : ℤ))
      = t.indicator (1 : Multiplicative ℤ → ℝ) (Multiplicative.ofAdd ((k + 1 : ℕ) : ℤ)) := by
    intro k
    have e : Multiplicative.ofAdd ((k + 1 : ℕ) : ℤ)
        = Multiplicative.ofAdd (1 : ℤ) * Multiplicative.ofAdd (k : ℤ) := by
      rw [← ofAdd_add, Nat.cast_add, Nat.cast_one, add_comm]
    by_cases h : Multiplicative.ofAdd (k : ℤ) ∈ s
    · have h' : Multiplicative.ofAdd ((k + 1 : ℕ) : ℤ) ∈ t := by
        rw [ht, e]
        exact Set.mem_image_of_mem (fun x => Multiplicative.ofAdd (1 : ℤ) * x) h
      rw [indicator_eq_one h, indicator_eq_one h']
    · have h' : Multiplicative.ofAdd ((k + 1 : ℕ) : ℤ) ∉ t := by
        rw [ht, e]
        rintro ⟨x, hx, hxk⟩
        have hxe : x = Multiplicative.ofAdd (k : ℤ) := mul_left_cancel hxk
        rw [hxe] at hx
        exact h hx
      rw [indicator_eq_zero h, indicator_eq_zero h']
  have h2 : ∑ k ∈ Finset.range n,
        t.indicator (1 : Multiplicative ℤ → ℝ) (Multiplicative.ofAdd (k : ℤ))
      - ∑ k ∈ Finset.range n,
        s.indicator (1 : Multiplicative ℤ → ℝ) (Multiplicative.ofAdd (k : ℤ))
      = t.indicator (1 : Multiplicative ℤ → ℝ) (Multiplicative.ofAdd ((0 : ℕ) : ℤ))
        - t.indicator (1 : Multiplicative ℤ → ℝ) (Multiplicative.ofAdd (n : ℤ)) := by
    rw [Finset.sum_congr rfl fun (k : ℕ) _ => h1 k, ← Finset.sum_sub_distrib]
    exact Finset.sum_range_sub'
      (fun k : ℕ => t.indicator (1 : Multiplicative ℤ → ℝ) (Multiplicative.ofAdd (k : ℤ))) n
  have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have b0 := indicator_bounds t (Multiplicative.ofAdd ((0 : ℕ) : ℤ))
  have bn := indicator_bounds t (Multiplicative.ofAdd (n : ℤ))
  unfold avg
  rw [div_sub_div_same, h2, abs_div, abs_of_nonneg hn]
  refine div_le_div_of_nonneg_right (abs_le.mpr ⟨?_, ?_⟩) hn
  · linarith [b0.1, bn.2]
  · linarith [b0.2, bn.1]

/-- An invariant finitely additive probability measure on all subsets of the infinite cyclic
group. -/
theorem exists_mean : ∃ m : Set (Multiplicative ℤ) → ℝ, (∀ s, 0 ≤ m s) ∧ m Set.univ = 1 ∧
    (∀ s t, Disjoint s t → m (s ∪ t) = m s + m t) ∧
    ∀ (z : Multiplicative ℤ) (s : Set (Multiplicative ℤ)), m ((fun x => z * x) '' s) = m s := by
  obtain ⟨u, hu⟩ : ∃ u : Ultrafilter ℕ, (u : Filter ℕ) ≤ atTop :=
    ⟨Ultrafilter.of atTop, Ultrafilter.of_le atTop⟩
  have hlim : ∀ s : Set (Multiplicative ℤ), ∃ L : ℝ, Tendsto (avg s) (u : Filter ℕ) (𝓝 L) := by
    intro s
    have h : Tendsto (avg s) (u : Filter ℕ) (𝓟 (Set.Icc (0 : ℝ) 1)) :=
      tendsto_principal.mpr (Eventually.of_forall fun n => ⟨avg_nonneg s n, avg_le_one s n⟩)
    have h' : ((u.map (avg s) : Ultrafilter ℝ) : Filter ℝ) ≤ 𝓟 (Set.Icc (0 : ℝ) 1) := by
      rw [Ultrafilter.coe_map]
      exact h
    obtain ⟨L, _, hL⟩ :=
      (isCompact_Icc : IsCompact (Set.Icc (0 : ℝ) 1)).ultrafilter_le_nhds (u.map (avg s)) h'
    rw [Ultrafilter.coe_map] at hL
    exact ⟨L, hL⟩
  choose m hm using hlim
  have h1 : ∀ s, m ((fun x => Multiplicative.ofAdd (1 : ℤ) * x) '' s) = m s := by
    intro s
    have h2 : Tendsto
        (fun n => avg ((fun x => Multiplicative.ofAdd (1 : ℤ) * x) '' s) n - avg s n)
        (atTop : Filter ℕ) (𝓝 0) :=
      squeeze_zero_norm (fun n => (Real.norm_eq_abs _).trans_le (avg_shift s n))
        tendsto_one_div_atTop_nhds_zero_nat
    exact sub_eq_zero.mp (tendsto_nhds_unique
      ((hm ((fun x => Multiplicative.ofAdd (1 : ℤ) * x) '' s)).sub (hm s)) (h2.mono_left hu))
  have hcomp : ∀ (a b : ℤ) (s : Set (Multiplicative ℤ)),
      (fun x => Multiplicative.ofAdd a * x) '' ((fun x => Multiplicative.ofAdd b * x) '' s)
        = (fun x => Multiplicative.ofAdd (a + b) * x) '' s := by
    intro a b s
    rw [Set.image_image]
    exact Set.image_congr fun x _ => by rw [ofAdd_add, mul_assoc]
  have h2 : ∀ (k : ℤ) (s : Set (Multiplicative ℤ)),
      m ((fun x => Multiplicative.ofAdd k * x) '' s) = m s := by
    intro k
    induction k using Int.induction_on with
    | zero =>
      intro s
      have e : (fun x : Multiplicative ℤ => Multiplicative.ofAdd (0 : ℤ) * x) = id := by
        funext x
        rw [ofAdd_zero, one_mul, id_eq]
      rw [e, Set.image_id]
    | succ n ih =>
      intro s
      rw [← hcomp (n : ℤ) 1 s, ih, h1]
    | pred n ih =>
      intro s
      have h3 := h1 ((fun x => Multiplicative.ofAdd (-(n : ℤ) - 1) * x) '' s)
      rw [hcomp, show (1 : ℤ) + (-(n : ℤ) - 1) = -(n : ℤ) by ring, ih] at h3
      exact h3.symm
  refine ⟨m, fun s => ?_, ?_, fun s t hst => ?_, fun z s => h2 (Multiplicative.toAdd z) s⟩
  · exact ge_of_tendsto' (hm s) fun n => avg_nonneg s n
  · refine tendsto_nhds_unique (hm Set.univ) (Tendsto.congr' ?_ tendsto_const_nhds)
    exact ((eventually_ge_atTop (1 : ℕ)).filter_mono hu).mono fun n hn => (avg_univ hn).symm
  · refine tendsto_nhds_unique (hm (s ∪ t)) ?_
    have h3 : avg (s ∪ t) = fun n => avg s n + avg t n := funext fun n => avg_union hst n
    rw [h3]
    exact (hm s).add (hm t)

end BurtonKechris324
