/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import KExclusionFlux.KExclusion.Price.SizeDown
public import KExclusionFlux.KExclusion.Price.SizeUp

/-!
# A corner of the flux gives a cone of directions with one price

Suppose that the flux `speed K` of K-exclusion has no derivative at a density `p` strictly between
`0` and `K`.  Then the prices for this density have everything that `Cone` asks for
(`HeightsArePrices.cone_of_corner`).  Two facts about the process are hypotheses here:

* the heights are least prices (`HeightsArePrices K p`); this is the theorem `heightsArePrices` in
  `Price/Starts`;
* the rows are rough (`RoughRows K p`): the height difference over the distance `l`, minus `p * l`,
  has a mean square of at least `l ^ (1 - ε)`, for every large `l`.  This is only needed where the
  flux has no derivative.

So if there is no cone (`NoCone`, proved in `Price/Around`), then the flux has a derivative at `p`
(`HeightsArePrices.differentiableAt_speed`).
-/

@[expose] public section

set_option autoImplicit false

open Filter MeasureTheory Set
open scoped Nat Topology

namespace KExclusionFlux.KExclusion.Price

variable {K : ℕ} {p : ℝ}

/-- The mean excess of a way is at most the sum of the mean excesses of two pieces. -/
theorem meanExcess_add_le {K p : ℝ} (hp : 0 ≤ p) (hpK : p ≤ K) (m n : ℕ) (y y' : ℤ) :
    meanExcess K p (m + n) (y + y') ≤ meanExcess K p m y + meanExcess K p n y' := by
  have hm : Measurable (shift y m) :=
    measurable_pi_iff.2 fun e ↦ measurable_pi_apply (e.1 + y, e.2 + m)
  have h1 := integral_map (μ := blockLaw) hm.aemeasurable
    (measurable_price (K - p) p Set.univ 0 n 0 y').aestronglyMeasurable
  rw [map_shift] at h1
  have h2 : ∀ ω, price (K - p) p Set.univ (shift y m ω) 0 n 0 y' =
      price (K - p) p Set.univ ω (0 + m) n (0 + y) (y' + y) := fun ω ↦
    price_shift (K - p) p Set.univ ω y m 0 n 0 y'
  have hi : Integrable (fun ω ↦ price (K - p) p Set.univ ω (0 + m) n (0 + y) (y' + y))
      blockLaw := by
    have h3 := integrable_price (m := 0 + m) (n := n) (z := 0) (A := Set.univ)
      (sub_nonneg.2 hpK) hp (fun _ _ ↦ Set.mem_univ _) (0 + y) (y' + y)
    exact h3
  have h3 : ∫ ω, price (K - p) p Set.univ ω 0 (m + n) 0 (y + y') ∂blockLaw ≤
      ∫ ω, (price (K - p) p Set.univ ω 0 m 0 y +
        price (K - p) p Set.univ ω (0 + m) n (0 + y) (y' + y)) ∂blockLaw := by
    refine integral_mono (integrable_price_univ hp hpK (m + n) 0 (y + y'))
      ((integrable_price_univ hp hpK m 0 y).add hi) fun ω ↦ ?_
    change price (K - p) p Set.univ ω 0 (m + n) 0 (y + y') ≤ price (K - p) p Set.univ ω 0 m 0 y +
      price (K - p) p Set.univ ω (0 + m) n (0 + y) (y' + y)
    rw [zero_add y, add_comm y' y]
    exact price_add_le (sub_nonneg.2 hpK) hp (fun _ ↦ ⟨0, Set.mem_univ _⟩) ω 0 m n 0 y (y + y')
  rw [integral_add (integrable_price_univ hp hpK m 0 y) hi] at h3
  simp only [h2] at h1
  rw [← h1] at h3
  rw [meanExcess_eq hp hpK, meanExcess_eq hp hpK, meanExcess_eq hp hpK, Nat.cast_add]
  linarith

theorem HeightsArePrices.sharpExcess {K p : ℝ} (H : HeightsArePrices K p) (hp : 0 ≤ p)
    (hpK : p ≤ K) : SharpExcess (speed K) K p K (meanExcess K p) where
  toMeanExcess := H.meanExcess_mem hp hpK
  sharp _ hd := H.exists_meanExcess_le_line hp hpK hd
  add_le := meanExcess_add_le hp hpK
  le_abs n y := by
    have h1 := integral_price_le (sub_nonneg.2 hpK) hp 0 n 0 y
    have h2 : toll (K - p) p 0 y ≤ K * |(y : ℝ)| := by
      refine max_le ?_ ?_
      · rw [Int.cast_zero, sub_zero]
        refine (mul_le_mul_of_nonneg_left (le_abs_self _) (sub_nonneg.2 hpK)).trans ?_
        exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
      · rw [Int.cast_zero, zero_sub]
        refine (mul_le_mul_of_nonneg_left (neg_le_abs _) hp).trans ?_
        exact mul_le_mul_of_nonneg_right hpK (abs_nonneg _)
    have h3 := mul_nonneg (speed_nonneg hp hpK) (Nat.cast_nonneg (α := ℝ) n)
    rw [meanExcess_eq hp hpK]
    linarith

theorem excess_sub_mean {K p : ℝ} (hp : 0 ≤ p) (hpK : p ≤ K) (n : ℕ) (y : ℤ) (ω : Blocks) :
    excess (K - p) p (speed K p) ω 0 n 0 y - meanExcess K p n y =
      price (K - p) p Set.univ ω 0 n 0 y -
        ∫ ω', price (K - p) p Set.univ ω' 0 n 0 y ∂blockLaw := by
  rw [meanExcess_eq hp hpK]
  unfold excess
  ring

/-- **The mean square of the excess inside the cone.** -/
theorem HeightsArePrices.exists_size_le (H : HeightsArePrices K p) (hp : p ∈ Ioo 0 (K : ℝ))
    (hlt : coneLo (speed K) p < coneHi (speed K) K p) : ∃ C : ℝ, ∀ (n : ℕ) (y : ℤ), 1 ≤ n →
      Inner (coneLo (speed K) p) (coneHi (speed K) K p) (y / n) →
        ∫ ω, excess (K - p) p (speed K p) ω 0 n 0 y ^ 2 ∂blockLaw ≤
          C * (n : ℝ) ^ (31 / 30 : ℝ) := by
  have hp0 : 0 ≤ p := hp.1.le
  have hpK : p ≤ K := hp.2.le
  obtain ⟨B, hB, h1⟩ := (H.sharpExcess hp0 hpK).le_rpow (shape_speed K) hp
    (Nat.cast_nonneg K) hlt
  refine ⟨24 + 2 * B ^ 2, fun n y hn hy ↦ ?_⟩
  have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.2 hn
  have hn0 : (0 : ℝ) ≤ n := zero_le_one.trans hn1
  obtain ⟨e, he⟩ : ∃ e, e = meanExcess K p n y := ⟨_, rfl⟩
  have he0 : 0 ≤ e := by
    rw [he]
    exact (H.meanExcess_mem hp0 hpK).nonneg ⟨hp0, hpK⟩ n y
  have he1 : e ≤ B * (n : ℝ) ^ (31 / 60 : ℝ) := by
    rw [he]
    exact h1 n y hn hy
  have he2 : e ^ 2 ≤ B ^ 2 * (n : ℝ) ^ (31 / 30 : ℝ) := by
    have h2 : ((n : ℝ) ^ (31 / 60 : ℝ)) ^ 2 = (n : ℝ) ^ (31 / 30 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hn0]
      congr 1
      norm_num
    have h3 := pow_le_pow_left₀ he0 he1 2
    rwa [mul_pow, h2] at h3
  obtain ⟨m, hm⟩ : ∃ m, m = ∫ ω, price (K - p) p Set.univ ω 0 n 0 y ∂blockLaw := ⟨_, rfl⟩
  have h2 := H.integral_abs_price_sub_pow_le hp0 hpK hn 0 y 2
  rw [← hm, Nat.factorial_two, Real.sq_sqrt hn0] at h2
  have hi := integrable_abs_price_sub_pow hp0 hpK n 0 y m 2
  have h3 : ∫ ω, excess (K - p) p (speed K p) ω 0 n 0 y ^ 2 ∂blockLaw ≤
      ∫ ω, (2 * |price (K - p) p Set.univ ω 0 n 0 y - m| ^ 2 + 2 * e ^ 2) ∂blockLaw := by
    refine integral_mono_of_nonneg (ae_of_all _ fun ω ↦ sq_nonneg _)
      ((hi.const_mul 2).add (integrable_const _)) (ae_of_all _ fun ω ↦ ?_)
    change excess (K - p) p (speed K p) ω 0 n 0 y ^ 2 ≤
      2 * |price (K - p) p Set.univ ω 0 n 0 y - m| ^ 2 + 2 * e ^ 2
    have h4 := excess_sub_mean hp0 hpK n y ω
    rw [← hm, ← he] at h4
    rw [sq_abs, ← h4]
    have h5 := sq_nonneg (excess (K - p) p (speed K p) ω 0 n 0 y - e - e)
    linarith
  rw [integral_add (hi.const_mul 2) (integrable_const _), integral_const_mul, integral_const,
    probReal_univ, one_smul] at h3
  have h4 : (n : ℝ) ≤ (n : ℝ) ^ (31 / 30 : ℝ) := by
    calc (n : ℝ) = (n : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (n : ℝ) ^ (31 / 30 : ℝ) := Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
  have h5 : 2 * Real.exp 1 * ((2 : ℕ) : ℝ) * n ≤ 12 * n := by
    refine mul_le_mul_of_nonneg_right ?_ hn0
    rw [Nat.cast_ofNat]
    have h6 := Real.exp_one_lt_three
    linarith
  rw [add_mul]
  linarith

/-- **At a corner of the flux there is a cone of directions with one price.** -/
theorem HeightsArePrices.cone_of_corner (H : HeightsArePrices K p) (hr : RoughRows K p)
    (hp : p ∈ Ioo 0 (K : ℝ)) (h : ¬ DifferentiableAt ℝ (speed K) p) :
    Cone (K - p) p (speed K p) (coneLo (speed K) p) (coneHi (speed K) K p)
      (gap (speed K) K p) := by
  have hf := shape_speed K
  have hp0 : 0 ≤ p := hp.1.le
  have hpK : p ≤ K := hp.2.le
  have hp' : p ∈ Icc 0 (K : ℝ) := ⟨hp0, hpK⟩
  have hlt : coneLo (speed K) p < coneHi (speed K) K p :=
    (coneLo_le_coneHi hf hp).lt_of_ne fun h1 ↦ h (hasDerivAt_of_eq hf hp h1).differentiableAt
  have he := H.meanExcess_mem hp0 hpK
  exact
    { a_pos := sub_pos.2 hp.2
      b_pos := hp.1
      lo_lt_hi := hlt
      neg_one_lt := neg_one_lt_coneLo hf hp
      lt_one := coneHi_lt_one hf hp
      convex := convexOn_gap hf hp'
      nonneg := gap_nonneg hf hp'
      eq_zero_iff := fun _ ↦ gap_eq_zero_iff_mem hf hp
      far := fun _ hv ↦ add_gap_le hf hp' hv
      mean_ge := fun _ y hn ↦ he.mul_gap_le hp' hn y
      tendsto_lo := he.tendsto_lo hf hp (Nat.cast_nonneg K)
      tendsto_hi := he.tendsto_hi hf hp (Nat.cast_nonneg K)
      tail := ⟨1 / 4, 2, by norm_num, fun n y s hn hs hsn ↦ by
        have h1 := H.price_tail hp0 hpK hn 0 y hs hsn
        have h2 : {ω | s ≤ |excess (K - p) p (speed K p) ω 0 n 0 y -
            ∫ ω', excess (K - p) p (speed K p) ω' 0 n 0 y ∂blockLaw|} =
              {ω | s ≤ |price (K - p) p Set.univ ω 0 n 0 y -
                ∫ ω', price (K - p) p Set.univ ω' 0 n 0 y ∂blockLaw|} := by
          ext ω
          change s ≤ |excess (K - p) p (speed K p) ω 0 n 0 y - meanExcess K p n y| ↔ _
          rw [excess_sub_mean hp0 hpK n y ω]
          rfl
        rw [h2]
        exact h1⟩
      size_le := H.exists_size_le hp hlt
      size_ge := fun _ hε ↦ H.exists_size_ge hr hp0 hpK hlt hε }

/-- **If there is no cone, the flux has no corner.** -/
theorem HeightsArePrices.differentiableAt_speed (H : HeightsArePrices K p)
    (hr : ¬ DifferentiableAt ℝ (speed K) p → RoughRows K p)
    (hp : p ∈ Ioo 0 (K : ℝ)) (hN : NoCone) : DifferentiableAt ℝ (speed K) p := by
  by_contra h
  exact hN _ _ _ _ _ _ (H.cone_of_corner (hr h) hp h)

end KExclusionFlux.KExclusion.Price
