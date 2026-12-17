/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import LightRoadNetworks.Crowded.Length
public import LightRoadNetworks.Report
/-!
# The least length of a connected set that contains given points, and three small facts

* `minLength A` is the infimum of the lengths of the compact connected sets that contain `A`.
* A decreasing bounded sequence, summed over differences: `sum_sub_shift_le`.
* A sum of measures of sets that overlap at most `m` times: `sum_measure_le`.
* A connected set that contains `n ≥ 2` points at distances at least `δ` has length at least `n * δ / 2` near them.
-/

@[expose] public section

open Metric Set MeasureTheory
open scoped ENNReal

namespace LightRoadNetworks

section MinLength

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

/-- The infimum of the lengths of the compact connected sets that contain `A`. -/
noncomputable def minLength (A : Set X) : ℝ≥0∞ :=
  ⨅ (K : Set X) (_ : IsCompact K ∧ IsConnected K ∧ A ⊆ K), μH[1] K

#report in theorem minLength_le {A K : Set X} (h1 : IsCompact K) (h2 : IsConnected K) (h3 : A ⊆ K) : minLength A ≤ μH[1] K :=
  iInf₂_le K ⟨h1, h2, h3⟩

#report in theorem minLength_mono {A B : Set X} (h : A ⊆ B) : minLength A ≤ minLength B :=
  le_iInf₂ fun _ hK ↦ minLength_le hK.1 hK.2.1 (h.trans hK.2.2)

#report in theorem exists_near_minLength {A : Set X} (h : minLength A ≠ ∞) {η : ℝ≥0∞} (hη : η ≠ 0) :
    ∃ K : Set X, IsCompact K ∧ IsConnected K ∧ A ⊆ K ∧ μH[1] K < minLength A + η := by
  have h1 : (⨅ (K : Set X) (_ : IsCompact K ∧ IsConnected K ∧ A ⊆ K), μH[1] K) < minLength A + η :=
    ENNReal.lt_add_right h hη
  simp only [iInf_lt_iff] at h1
  obtain ⟨K, ⟨h2, h3, h4⟩, h5⟩ := h1
  exact ⟨K, h2, h3, h4, h5⟩

#report in /-- **A connected set is long near many separated points.** -/
theorem card_mul_le_length_of_separated {G : Set X} (hG : IsPreconnected G) (hGm : MeasurableSet G) (S : Finset X)
    (hS : (S : Set X) ⊆ G) (h2 : 2 ≤ S.card) {δ R : ℝ} (hδ : 0 < δ) (q : X) (hb : ∀ y ∈ S, dist y q ≤ R)
    (hsep : ∀ y ∈ S, ∀ z ∈ S, y ≠ z → δ ≤ dist y z) :
    ENNReal.ofReal (S.card * (δ / 2)) ≤ μH[1] (G ∩ closedBall q (R + δ / 2)) := by
  have h3 : ∀ y ∈ S, ENNReal.ofReal (δ / 2) ≤ μH[1] (G ∩ ball y (δ / 2)) := by
    intro y hy
    obtain ⟨z, hz, hzy⟩ := Finset.exists_mem_ne (lt_of_lt_of_le one_lt_two h2) y
    refine le_length_inter_ball hG (hS hy) (hS hz) ?_
    have h4 := hsep z hz y hy hzy
    linarith
  calc ENNReal.ofReal (S.card * (δ / 2)) = S.card • ENNReal.ofReal (δ / 2) := by
        rw [nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    _ ≤ ∑ y ∈ S, μH[1] (G ∩ ball y (δ / 2)) := Finset.card_nsmul_le_sum S _ _ h3
    _ = μH[1] (⋃ y ∈ S, G ∩ ball y (δ / 2)) := by
        have h4 : (S : Set X).PairwiseDisjoint fun y ↦ G ∩ ball y (δ / 2) := by
          intro a ha b hb' hab
          refine (ball_disjoint_ball ?_).mono inter_subset_right inter_subset_right
          have h5 := hsep a (Finset.mem_coe.1 ha) b (Finset.mem_coe.1 hb') hab
          linarith
        exact (measure_biUnion_finset h4 fun y _ ↦ hGm.inter measurableSet_ball).symm
    _ ≤ μH[1] (G ∩ closedBall q (R + δ / 2)) := by
        refine measure_mono (iUnion₂_subset fun y hy ↦ inter_subset_inter_right G fun z hz ↦ ?_)
        have h4 := mem_ball.1 hz
        have h5 := hb y hy
        have h6 := dist_triangle z y q
        rw [mem_closedBall]
        linarith

end MinLength

#report in /-- The sum of the measures of sets, no point in more than `m` of them, is at most `m` times the measure of the union. -/
theorem sum_measure_le {X β : Type*} [MeasurableSpace X] (μ : Measure X) (s : Finset β) (A : β → Set X)
    (hA : ∀ b ∈ s, MeasurableSet (A b)) (m : ℕ) (h : ∀ z, ∀ u ⊆ s, (∀ b ∈ u, z ∈ A b) → u.card ≤ m) :
    ∑ b ∈ s, μ (A b) ≤ m * μ (⋃ b ∈ s, A b) := by
  classical
  have hU : MeasurableSet (⋃ b ∈ s, A b) := s.measurableSet_biUnion hA
  calc ∑ b ∈ s, μ (A b) = ∑ b ∈ s, ∫⁻ z, (A b).indicator (fun _ ↦ 1) z ∂μ := by
        refine Finset.sum_congr rfl fun b hb ↦ ?_
        rw [lintegral_indicator_const (hA b hb), one_mul]
    _ = ∫⁻ z, ∑ b ∈ s, (A b).indicator (fun _ ↦ 1) z ∂μ := by
        rw [lintegral_finsetSum]
        exact fun b hb ↦ measurable_const.indicator (hA b hb)
    _ ≤ ∫⁻ z, (⋃ b ∈ s, A b).indicator (fun _ ↦ (m : ℝ≥0∞)) z ∂μ := by
        refine lintegral_mono fun z ↦ ?_
        by_cases hz : z ∈ ⋃ b ∈ s, A b
        · rw [indicator_of_mem hz]
          have h1 : ∑ b ∈ s, (A b).indicator (fun _ ↦ (1 : ℝ≥0∞)) z = ((s.filter fun b ↦ z ∈ A b).card : ℝ≥0∞) := by
            simp only [indicator_apply]
            rw [Finset.sum_boole]
          change ∑ b ∈ s, (A b).indicator (fun _ ↦ (1 : ℝ≥0∞)) z ≤ m
          rw [h1]
          exact_mod_cast h z _ (Finset.filter_subset _ _) fun b hb ↦ (Finset.mem_filter.1 hb).2
        · rw [indicator_of_notMem hz]
          refine le_of_eq (Finset.sum_eq_zero fun b hb ↦ indicator_of_notMem (fun h1 ↦ hz ?_) _)
          exact mem_iUnion₂.2 ⟨b, hb, h1⟩
    _ = m * μ (⋃ b ∈ s, A b) := lintegral_indicator_const hU _

#report in /-- The one-step differences of a decreasing sequence with values in `[0, M]`. -/
theorem sum_sub_succ_le {σ : ℤ → ℝ} (hσ : Antitone σ) {M : ℝ} (h0 : ∀ j, 0 ≤ σ j) (hM : ∀ j, σ j ≤ M) (T : Finset ℤ) :
    ∑ j ∈ T, (σ j - σ (j + 1)) ≤ M := by
  have key : ∀ u : ℤ, (∀ j ∈ T, j < u) → ∑ j ∈ T, (σ j - σ (j + 1)) ≤ M - σ u := by
    induction T using Finset.induction_on_max with
    | empty =>
      intro u _
      rw [Finset.sum_empty]
      have h1 := hM u
      linarith
    | insert a s hs ih =>
      intro u hu
      have ha : a ∉ s := fun h1 ↦ lt_irrefl a (hs a h1)
      rw [Finset.sum_insert ha]
      have h1 := ih a hs
      have h2 : σ u ≤ σ (a + 1) := hσ (Int.add_one_le_iff.2 (hu a (Finset.mem_insert_self a s)))
      linarith
  obtain ⟨u, hu⟩ : ∃ u : ℤ, ∀ j ∈ T, j < u := by
    obtain ⟨b, hb⟩ := T.bddAbove
    exact ⟨b + 1, fun j hj ↦ Int.lt_add_one_iff.2 (hb (Finset.mem_coe.2 hj))⟩
  have h1 := key u hu
  have h2 := h0 u
  linarith

#report in /-- **Telescoping.** The differences over `L` steps of a decreasing sequence with values in `[0, M]`, summed over any finite
set of places, are at most `L * M`. -/
theorem sum_sub_shift_le {σ : ℤ → ℝ} (hσ : Antitone σ) {M : ℝ} (h0 : ∀ j, 0 ≤ σ j) (hM : ∀ j, σ j ≤ M) (L : ℕ)
    (T : Finset ℤ) : ∑ j ∈ T, (σ j - σ (j + L)) ≤ L * M := by
  induction L with
  | zero =>
    refine le_of_eq ?_
    rw [Nat.cast_zero, Nat.cast_zero, zero_mul]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [add_zero, sub_self]
  | succ L ih =>
    have h1 : Antitone fun j : ℤ ↦ σ (j + L) := fun a b hab ↦ hσ (by linarith)
    have h2 : ∑ j ∈ T, (σ (j + L) - σ (j + 1 + L)) ≤ M := sum_sub_succ_le h1 (fun j ↦ h0 _) (fun j ↦ hM _) T
    have h3 : ∑ j ∈ T, (σ j - σ (j + (L + 1 : ℕ))) =
        ∑ j ∈ T, (σ j - σ (j + L)) + ∑ j ∈ T, (σ (j + L) - σ (j + 1 + L)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have h4 : j + ((L + 1 : ℕ) : ℤ) = j + 1 + L := by
        push_cast
        ring
      rw [h4]
      ring
    rw [h3]
    push_cast
    linarith

end LightRoadNetworks
