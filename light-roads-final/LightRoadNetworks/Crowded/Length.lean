/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import LightRoadNetworks.Report
/-!
# Length and level sets

If each level set `{ρ = t}`, `a < t < b`, of a function that does not increase distances meets a set `A` in at least `n`
points, then `A` has length at least `n * (b - a)`. Here length is the Hausdorff measure of dimension one. This is the
inequality of Eilenberg in the simplest case.

A connected set that contains `x` and a point outside the ball of radius `r` around `x` has length at least `r` inside the
ball.
-/

@[expose] public section

open Metric Set MeasureTheory Filter Topology
open scoped ENNReal NNReal

namespace LightRoadNetworks

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

#report in /-- A set of finite length has, for each `δ > 0`, a cover by sets of diameter at most `δ` whose diameters add up to at most
the length plus `δ`. -/
theorem exists_cover (A : Set X) (hA : μH[1] A ≠ ∞) {δ : ℝ≥0∞} (hδ : 0 < δ) :
    ∃ t : ℕ → Set X, A ⊆ ⋃ n, t n ∧ (∀ n, ediam (t n) ≤ δ) ∧ ∑' n, ediam (t n) ≤ μH[1] A + δ := by
  have h1 : (⨅ (t : ℕ → Set X) (_ : A ⊆ ⋃ n, t n) (_ : ∀ n, ediam (t n) ≤ δ),
      ∑' n, ⨆ _ : (t n).Nonempty, ediam (t n) ^ (1 : ℝ)) ≤ μH[1] A := by
    rw [Measure.hausdorffMeasure_apply]
    exact le_iSup₂ (f := fun (r : ℝ≥0∞) (_ : 0 < r) ↦ ⨅ (t : ℕ → Set X) (_ : A ⊆ ⋃ n, t n) (_ : ∀ n, ediam (t n) ≤ r),
      ∑' n, ⨆ _ : (t n).Nonempty, ediam (t n) ^ (1 : ℝ)) δ hδ
  have h2 := h1.trans_lt (ENNReal.lt_add_right hA hδ.ne')
  simp only [iInf_lt_iff] at h2
  obtain ⟨t, h3, h4, h5⟩ := h2
  have h6 : ∀ n, ediam (t n) ≤ ⨆ _ : (t n).Nonempty, ediam (t n) ^ (1 : ℝ) := by
    intro n
    rcases (t n).eq_empty_or_nonempty with h | h
    · rw [h, ediam_empty]
      exact zero_le
    · rw [ENNReal.rpow_one]
      exact le_iSup (fun _ : (t n).Nonempty ↦ ediam (t n)) h
  exact ⟨t, h3, h4, le_trans (_root_.tsum_le_tsum h6) h5.le⟩

#report in /-- **Length is at least the number of points on each level times the length of the range of levels.** -/
theorem card_mul_le_length {A : Set X} {ρ : X → ℝ} (hρ : LipschitzWith 1 ρ) {a b : ℝ} {n : ℕ}
    (h : ∀ t ∈ Ioo a b, (n : ℕ∞) ≤ (A ∩ ρ ⁻¹' {t}).encard) :
    (n : ℝ≥0∞) * ENNReal.ofReal (b - a) ≤ μH[1] A := by
  classical
  by_cases hA : μH[1] A = ∞
  · rw [hA]
    exact le_top
  have hpos : ∀ k : ℕ, (0 : ℝ≥0∞) < ((k : ℝ≥0∞))⁻¹ := fun k ↦ ENNReal.inv_pos.2 (ENNReal.natCast_ne_top k)
  choose t ht1 ht2 ht3 using fun k : ℕ ↦ exists_cover A hA (hpos k)
  let I : ℕ → ℕ → Set ℝ := fun k m ↦ closure (ρ '' t k m)
  have hI : ∀ k m, MeasurableSet (I k m) := fun k m ↦ isClosed_closure.measurableSet
  have hvol : ∀ k m, volume (I k m) ≤ ediam (t k m) := by
    intro k m
    refine (Real.volume_le_diam _).trans ?_
    rw [ediam_closure]
    refine (hρ.ediam_image_le (t k m)).trans (le_of_eq ?_)
    rw [ENNReal.coe_one, one_mul]
  let f : ℕ → ℝ → ℝ≥0∞ := fun k u ↦ ∑' m, (I k m).indicator 1 u
  have hind : ∀ k m, Measurable ((I k m).indicator (1 : ℝ → ℝ≥0∞)) := fun k m ↦ measurable_one.indicator (hI k m)
  have hf : ∀ k, Measurable (f k) := by
    intro k
    have h1 : f k = fun u ↦ ⨆ N : ℕ, ∑ m ∈ Finset.range N, (I k m).indicator 1 u :=
      funext fun u ↦ ENNReal.tsum_eq_iSup_nat
    rw [h1]
    exact Measurable.iSup fun N ↦ Finset.measurable_fun_sum (Finset.range N) fun m _ ↦ hind k m
  have hint : ∀ k, ∫⁻ u, f k u ≤ μH[1] A + (k : ℝ≥0∞)⁻¹ := by
    intro k
    calc ∫⁻ u, f k u = ∑' m, ∫⁻ u, (I k m).indicator 1 u := lintegral_tsum fun m ↦ (hind k m).aemeasurable
      _ = ∑' m, volume (I k m) := by
          refine tsum_congr fun m ↦ ?_
          exact lintegral_indicator_one (hI k m)
      _ ≤ ∑' m, ediam (t k m) := _root_.tsum_le_tsum (hvol k)
      _ ≤ μH[1] A + (k : ℝ≥0∞)⁻¹ := ht3 k
  have hlim : Tendsto (fun k : ℕ ↦ (k : ℝ≥0∞)⁻¹) atTop (𝓝 0) := ENNReal.tendsto_inv_nat_nhds_zero
  -- on each level in the range the functions `f k` are at least `n` from some `k` on
  have hpt : ∀ u ∈ Ioo a b, (n : ℝ≥0∞) ≤ liminf (fun k ↦ f k u) atTop := by
    intro u hu
    obtain ⟨S, hS1, hS2⟩ := exists_subset_encard_eq (h u hu)
    have hSf : S.Finite := finite_of_encard_eq_coe hS2
    have hcard : hSf.toFinset.card = n := by
      have h1 := hS2
      rw [← hSf.coe_toFinset, encard_coe_eq_coe_finsetCard] at h1
      exact_mod_cast h1
    have hev : ∀ᶠ k : ℕ in atTop, ∀ x ∈ hSf.toFinset, ∀ y ∈ hSf.toFinset, x ≠ y → (k : ℝ≥0∞)⁻¹ < edist x y := by
      refine (eventually_all_finset _).2 fun x _ ↦ (eventually_all_finset _).2 fun y _ ↦ ?_
      by_cases hxy : x = y
      · exact Eventually.of_forall fun k h1 ↦ absurd hxy h1
      · have h1 : (0 : ℝ≥0∞) < edist x y := edist_pos.2 hxy
        filter_upwards [hlim.eventually_lt_const h1] with k hk _ using hk
    refine le_liminf_of_le (by isBoundedDefault) ?_
    filter_upwards [hev] with k hk
    have hmem : ∀ x ∈ hSf.toFinset, ∃ m, x ∈ t k m := by
      intro x hx
      exact mem_iUnion.1 (ht1 k (hS1 (hSf.mem_toFinset.1 hx)).1)
    choose! m hm using hmem
    have hinj : Set.InjOn m (hSf.toFinset : Set X) := by
      intro x hx y hy hxy
      by_contra hne
      have h1 := hk x hx y hy hne
      have h2 : edist x y ≤ ediam (t k (m x)) := by
        refine edist_le_ediam_of_mem (hm x hx) ?_
        rw [hxy]
        exact hm y hy
      exact absurd (h2.trans (ht2 k (m x))) (not_le.2 h1)
    calc (n : ℝ≥0∞) = ∑ i ∈ hSf.toFinset.image m, (1 : ℝ≥0∞) := by
          rw [Finset.sum_const, Finset.card_image_of_injOn hinj, hcard, nsmul_eq_mul, mul_one]
      _ ≤ ∑ i ∈ hSf.toFinset.image m, (I k i).indicator 1 u := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hi
          have h1 : u ∈ I k (m x) := by
            have h2 : ρ x = u := (hS1 (hSf.mem_toFinset.1 hx)).2
            rw [← h2]
            exact subset_closure (mem_image_of_mem ρ (hm x hx))
          rw [indicator_of_mem h1]
          exact le_refl _
      _ ≤ f k u := by exact sum_le_tsum _
  have hlim2 : Tendsto (fun k : ℕ ↦ μH[1] A + (k : ℝ≥0∞)⁻¹) atTop (𝓝 (μH[1] A)) := by
    have h1 := (tendsto_const_nhds (x := μH[1] A)).add hlim
    rwa [add_zero] at h1
  calc (n : ℝ≥0∞) * ENNReal.ofReal (b - a) = ∫⁻ _ in Ioo a b, (n : ℝ≥0∞) := by
        rw [setLIntegral_const, Real.volume_Ioo]
    _ ≤ ∫⁻ u in Ioo a b, liminf (fun k ↦ f k u) atTop := setLIntegral_mono' measurableSet_Ioo hpt
    _ ≤ ∫⁻ u, liminf (fun k ↦ f k u) atTop := setLIntegral_le_lintegral _ _
    _ ≤ liminf (fun k ↦ ∫⁻ u, f k u) atTop := lintegral_liminf_le hf
    _ ≤ liminf (fun k : ℕ ↦ μH[1] A + (k : ℝ≥0∞)⁻¹) atTop :=
        liminf_le_liminf (Eventually.of_forall hint) (by isBoundedDefault) (by isBoundedDefault)
    _ = μH[1] A := hlim2.liminf_eq

#report in omit [MeasurableSpace X] [BorelSpace X] in
/-- A connected set that contains `x` and a point at distance at least `r` from `x` meets every sphere around `x` of smaller
radius. -/
theorem exists_mem_sphere {G : Set X} (hG : IsPreconnected G) {x y : X} (hx : x ∈ G) (hy : y ∈ G) {t : ℝ} (ht : 0 ≤ t)
    (hty : t ≤ dist y x) : ∃ z ∈ G, dist z x = t := by
  have h1 : IsPreconnected ((fun z ↦ dist z x) '' G) := hG.image _ (by fun_prop)
  have h2 : t ∈ (fun z ↦ dist z x) '' G := by
    refine h1.ordConnected.out (mem_image_of_mem _ hx) (mem_image_of_mem _ hy) ⟨?_, hty⟩
    change dist x x ≤ t
    rw [dist_self]
    exact ht
  exact h2

#report in /-- **A connected set is long in each ball that it leaves.** -/
theorem le_length_inter_ball {G : Set X} (hG : IsPreconnected G) {x y : X} (hx : x ∈ G) (hy : y ∈ G) {r : ℝ}
    (hr : r ≤ dist y x) : ENNReal.ofReal r ≤ μH[1] (G ∩ ball x r) := by
  have h := card_mul_le_length (A := G ∩ ball x r) (ρ := fun z ↦ dist z x) (a := 0) (b := r) (n := 1)
    (LipschitzWith.dist_left x) fun t ht ↦ ?_
  · rwa [Nat.cast_one, one_mul, sub_zero] at h
  · obtain ⟨z, hz1, hz2⟩ := exists_mem_sphere hG hx hy ht.1.le (ht.2.le.trans hr)
    rw [Nat.cast_one, one_le_encard_iff_nonempty]
    refine ⟨z, ⟨hz1, ?_⟩, hz2⟩
    rw [mem_ball, hz2]
    exact ht.2

end LightRoadNetworks
