/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import KExclusionFlux.KExclusion.Price.Mean
public import KExclusionFlux.KExclusion.Price.Rate

/-!
# The typical price, and prices far from it

`typical a b n y` is the mean price per multiple of `(n, y)`, for large multiples.  With the prices
`K - p` and `p` of the two kinds of steps it is `n * (speed K p + gap (speed K) K p (y / n))`
(`HeightsArePrices.typical_eq`), so it is known once the flux is known.

* `HeightsArePrices.exists_price_near`: consider all ways that last at most `D * h` and go at most
  as far.  The probability that the best one between two given points misses the typical price by
  `η * h` or more is at most `exp (-c * h)`, for a constant `c > 0` that depends on `D` and `η`.
  Short ways are included.
* `exists_rings_le`: the same for the number of rings of one clock.

The tail bounds rest on Seppäläinen's variational formula for K-exclusion, by which the heights are
least prices: T. Seppäläinen, Ann. Probab. 27 (1999), 361-415.
-/

@[expose] public section

set_option autoImplicit false

open Filter MeasureTheory Set
open scoped Topology

namespace KExclusionFlux.KExclusion.Price

variable {a b : ℝ}

/-- Without any time the typical price is the price of the steps. -/
theorem typical_zero (ha : 0 ≤ a) (hb : 0 ≤ b) (y : ℤ) : typical a b 0 y = toll a b 0 y := by
  have h := typical_le ha hb 0 y
  rw [Nat.cast_zero, add_zero] at h
  exact h.antisymm (toll_le_typical ha hb 0 y)

variable {K : ℕ} {p : ℝ}

/-- **The typical price in terms of the flux.** -/
theorem HeightsArePrices.typical_eq (H : HeightsArePrices K p) (hp : p ∈ Ioo 0 (K : ℝ)) {n : ℕ}
    (hn : 1 ≤ n) (y : ℤ) : typical (K - p) p n y =
      n * (speed K p + gap (speed K) K p (y / n)) := by
  have hp0 : 0 ≤ p := hp.1.le
  have hpK : p ≤ K := hp.2.le
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
  obtain ⟨G, hG⟩ : ∃ G, G = gap (speed K) K p ((y : ℝ) / n) := ⟨_, rfl⟩
  have hs : (0 : ℝ) < n + |(y : ℝ)| := add_pos_of_pos_of_nonneg hn0 (abs_nonneg _)
  have hlim := tendsto_typical (sub_nonneg.2 hpK) hp0 n y
  -- the mean price of a multiple
  have h1 : ∀ k : ℕ, meanPrice (K - p) p (k * n) (k * y) =
      meanExcess K p (k * n) (k * y) + speed K p * (k * n) := fun k ↦ by
    have h2 := meanExcess_eq hp0 hpK (k * n) (k * y)
    rw [Nat.cast_mul] at h2
    have h3 : meanPrice (K - p) p (k * n) (k * y) =
        ∫ ω, price (K - p) p Set.univ ω 0 (k * n) 0 (k * y) ∂blockLaw := rfl
    rw [h3]
    linarith
  have hdir : ∀ k : ℕ, 1 ≤ k → (((k : ℤ) * y : ℤ) : ℝ) / ((k * n : ℕ) : ℝ) = y / n := by
    intro k hk
    have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    rw [Int.cast_mul, Int.cast_natCast, Nat.cast_mul, mul_div_mul_left _ _ hk0]
  rw [← hG]
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) ?_
  · obtain ⟨C, hC⟩ := H.exists_meanExcess_le_gap hp (div_pos hε hs)
    have h2 : Tendsto (fun k : ℕ ↦ n * (speed K p + G) + ε + C / k) atTop
        (𝓝 (n * (speed K p + G) + ε)) := by
      have h3 := (tendsto_const_nhds (x := n * (speed K p + G) + ε) (f := atTop)).add
        ((tendsto_const_nhds (x := C) (f := atTop)).div_atTop tendsto_natCast_atTop_atTop)
      rwa [add_zero] at h3
    refine le_of_tendsto_of_tendsto hlim h2 ((eventually_ge_atTop 1).mono fun k hk ↦ ?_)
    have hk0 : (0 : ℝ) < k := Nat.cast_pos.2 hk
    have h3 := hC (k * n) (k * y) (Nat.mul_pos hk hn)
    rw [hdir k hk, ← hG, Nat.cast_mul, Int.cast_mul, Int.cast_natCast, abs_mul,
      abs_of_pos hk0] at h3
    have h4 : ε / (n + |(y : ℝ)|) * (k * n + k * |(y : ℝ)|) = k * ε := by
      have h5 : ε / (n + |(y : ℝ)|) * (n + |(y : ℝ)|) = ε := div_mul_cancel₀ ε hs.ne'
      linear_combination (k : ℝ) * h5
    rw [h4] at h3
    change meanPrice (K - p) p (k * n) (k * y) / k ≤ n * (speed K p + G) + ε + C / k
    rw [h1, div_le_iff₀ hk0]
    have h5 : C / k * k = C := div_mul_cancel₀ C hk0.ne'
    have h6 : (n * (speed K p + G) + ε + C / k) * k =
        speed K p * (k * n) + k * n * G + k * ε + C / k * k := by ring
    rw [h6, h5]
    linarith
  · refine ge_of_tendsto hlim ((eventually_ge_atTop 1).mono fun k hk ↦ ?_)
    have hk0 : (0 : ℝ) < k := Nat.cast_pos.2 hk
    have h3 := (H.meanExcess_mem hp0 hpK).mul_gap_le ⟨hp0, hpK⟩ (Nat.mul_pos hk hn) (k * y)
    rw [hdir k hk, ← hG, Nat.cast_mul] at h3
    change n * (speed K p + G) ≤ meanPrice (K - p) p (k * n) (k * y) / k
    rw [h1, le_div_iff₀ hk0]
    have h6 : n * (speed K p + G) * k = speed K p * (k * n) + k * n * G := by ring
    rw [h6]
    linarith

/-- **Prices far from the typical one are rare,** for all ways of a limited size together. -/
theorem HeightsArePrices.exists_price_near (H : HeightsArePrices K p) (hp : p ∈ Ioo 0 (K : ℝ))
    {D η : ℝ} (hD : 1 ≤ D) (hη : 0 < η) : ∃ c h₁ : ℝ, 0 < c ∧ 0 < h₁ ∧ ∀ h : ℝ, h₁ ≤ h →
      ∀ (m n : ℕ) (x y : ℤ), (n : ℝ) ≤ D * h → |(y : ℝ) - x| ≤ D * h →
        blockLaw.real {ω | η * h ≤ |price (K - p) p Set.univ ω m n x y -
          typical (K - p) p n (y - x)|} ≤ Real.exp (-(c * h)) := by
  have hp0 : 0 ≤ p := hp.1.le
  have hpK : p ≤ K := hp.2.le
  have ha : 0 ≤ K - p := sub_nonneg.2 hpK
  have hD0 : 0 < D := zero_lt_one.trans_le hD
  obtain ⟨C, hC⟩ := H.exists_meanExcess_le_gap hp (δ := η / (8 * D)) (by positivity)
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = min 1 (η / (4 * D)) := ⟨_, rfl⟩
  have hθ0 : 0 < θ := by
    rw [hθ]
    exact lt_min one_pos (by positivity)
  have hθ1 : θ ≤ 1 := by
    rw [hθ]
    exact min_le_left _ _
  have hθD : D * θ ≤ η / 4 := by
    have h1 : θ ≤ η / (4 * D) := by
      rw [hθ]
      exact min_le_right _ _
    have h2 := (le_div_iff₀ (by positivity)).1 h1
    linarith
  have hc : 0 < θ * η / 8 := by positivity
  refine ⟨θ * η / 8, max (1 / (θ * η / 8)) (max 1 (4 * |C| / η)), hc,
    lt_max_of_lt_left (one_div_pos.2 hc), fun h hh m n x y hn hy ↦ ?_⟩
  obtain ⟨hh1, hh'⟩ := max_le_iff.1 hh
  obtain ⟨hh2, hh3⟩ := max_le_iff.1 hh'
  have hh0 : 0 < h := zero_lt_one.trans_le hh2
  have hηh : 0 < η * h := mul_pos hη hh0
  -- the price from `0`
  have hlaw : blockLaw {ω | η * h ≤ |price (K - p) p Set.univ ω m n x y -
      typical (K - p) p n (y - x)|} = blockLaw {ω | η * h ≤
        |price (K - p) p Set.univ ω 0 n 0 (y - x) - typical (K - p) p n (y - x)|} := by
    have h1 : MeasurableSet {s : ℝ | η * h ≤ |s - typical (K - p) p n (y - x)|} :=
      measurableSet_le measurable_const 
        (continuous_abs.measurable.comp (measurable_id.sub_const _))
    exact (identDistrib_price (K - p) p m n x y).measure_mem_eq h1
  rw [measureReal_def, hlaw, ← measureReal_def]
  obtain ⟨z, hz⟩ : ∃ z, z = y - x := ⟨_, rfl⟩
  have hzh : |(z : ℝ)| ≤ D * h := by
    rw [hz, Int.cast_sub]
    exact hy
  rw [← hz]
  rcases Nat.eq_zero_or_pos n with rfl | hn1
  · have h1 : {ω : Blocks | η * h ≤ |price (K - p) p Set.univ ω 0 0 0 z -
        typical (K - p) p 0 z|} = ∅ := by
      refine eq_empty_of_forall_notMem fun ω hω ↦ ?_
      have h2 : η * h ≤ |price (K - p) p Set.univ ω 0 0 0 z - typical (K - p) p 0 z| := hω
      have h3 : price (K - p) p Set.univ ω 0 0 0 z = toll (K - p) p 0 z := by
        unfold price
        rw [cost_zero, ENNReal.toReal_ofReal (toll_nonneg ha hp0 0 z)]
      rw [h3, typical_zero ha hp0, sub_self, abs_zero] at h2
      linarith
    rw [h1, measureReal_empty]
    exact (Real.exp_pos _).le
  obtain ⟨M, hM⟩ : ∃ M, M = ∫ ω, price (K - p) p Set.univ ω 0 n 0 z ∂blockLaw := ⟨_, rfl⟩
  have h1 := H.price_far_le hp0 hpK n 0 z hθ0.le hθ1 (η * h / 2)
  have h2 := meanExcess_eq hp0 hpK n z
  have h3 := hC n z hn1
  have h4 := (H.meanExcess_mem hp0 hpK).mul_gap_le ⟨hp0, hpK⟩ hn1 z
  have h5 := H.typical_eq hp hn1 z
  rw [← hM] at h1 h2
  -- the mean is close to the typical price
  have h6 : |M - typical (K - p) p n z| ≤ η * h / 2 := by
    have h7 : η / (8 * D) * (n + |(z : ℝ)|) ≤ η * h / 4 := by
      have h8 : η / (8 * D) * (n + |(z : ℝ)|) ≤ η / (8 * D) * (D * h + D * h) :=
        mul_le_mul_of_nonneg_left (add_le_add hn hzh) (by positivity)
      have h9 : η / (8 * D) * (8 * D) = η := div_mul_cancel₀ η (by positivity)
      have h10 : η / (8 * D) * (D * h + D * h) = η / (8 * D) * (8 * D) * h / 4 := by ring
      rw [h10, h9] at h8
      exact h8
    have h8 : |C| ≤ η * h / 4 := by
      have h9 := (div_le_iff₀ hη).1 hh3
      linarith
    have h9 := le_abs_self C
    rw [h5]
    exact abs_le.2 ⟨by linarith, by linarith⟩
  refine (measureReal_mono (fun ω hω ↦ ?_) (measure_ne_top _ _)).trans (h1.trans ?_)
  · have h7 : η * h ≤ |price (K - p) p Set.univ ω 0 n 0 z - typical (K - p) p n z| := hω
    change η * h / 2 ≤ |price (K - p) p Set.univ ω 0 n 0 z - M|
    have h8 := abs_sub_le (price (K - p) p Set.univ ω 0 n 0 z) M (typical (K - p) p n z)
    linarith
  · have h7 : (n : ℝ) * θ ^ 2 - θ * (η * h / 2) ≤ -(2 * (θ * η / 8 * h)) := by
      have h8 : (n : ℝ) * θ ^ 2 ≤ D * h * θ ^ 2 := mul_le_mul_of_nonneg_right hn (sq_nonneg θ)
      have h9 : D * θ * (h * θ) ≤ η / 4 * (h * θ) :=
        mul_le_mul_of_nonneg_right hθD (mul_pos hh0 hθ0).le
      linarith
    have h8 : 1 ≤ θ * η / 8 * h := by
      have h9 := (div_le_iff₀ hc).1 hh1
      linarith
    have h9 : 2 ≤ Real.exp (θ * η / 8 * h) := by
      have h10 := Real.add_one_le_exp (θ * η / 8 * h)
      linarith
    calc 2 * Real.exp (n * θ ^ 2 - θ * (η * h / 2)) ≤
        Real.exp (θ * η / 8 * h) * Real.exp (-(2 * (θ * η / 8 * h))) :=
          mul_le_mul h9 (Real.exp_le_exp.2 h7) (Real.exp_pos _).le (Real.exp_pos _).le
      _ = Real.exp (-(θ * η / 8 * h)) := by
        rw [← Real.exp_add]
        congr 1
        ring

/-- **Many rings of one clock are rare.** -/
theorem exists_rings_le {η : ℝ} (hη : 0 < η) : ∃ c h₁ : ℝ, 0 < c ∧ 0 < h₁ ∧ ∀ h : ℝ, h₁ ≤ h →
    ∀ e : ℤ × ℕ, blockLaw.real {ω | η * h ≤ ((ω e).1 : ℝ)} ≤ Real.exp (-(c * h)) := by
  obtain ⟨C, hC⟩ : ∃ C, C = ∫ r, Real.exp (1 * (r.1 : ℝ)) ∂clock := ⟨_, rfl⟩
  have hm : Measurable fun r : Growth.Line.Reading ↦ Real.exp (1 * (r.1 : ℝ)) :=
    Real.measurable_exp.comp (measurable_number.const_mul 1)
  have h1 : ∀ e : ℤ × ℕ, Integrable (fun ω : Blocks ↦ Real.exp (1 * ((ω e).1 : ℝ))) blockLaw := by
    intro e
    have h2 := integrable_exp_number 1
    rw [← map_clock e] at h2
    exact h2.comp_measurable (measurable_pi_apply e)
  have h2 : ∀ e : ℤ × ℕ, ∫ ω, Real.exp (1 * ((ω e).1 : ℝ)) ∂blockLaw = C := by
    intro e
    have h3 := integral_map (μ := blockLaw) (φ := fun ω : Blocks ↦ ω e)
      (measurable_pi_apply e).aemeasurable hm.aestronglyMeasurable
    rw [map_clock e, ← hC] at h3
    exact h3.symm
  have hC1 : 0 < C := by
    rw [← h2 (0, 0)]
    exact integral_exp_pos (h1 (0, 0))
  refine ⟨η / 2, max 1 (2 * C / η), half_pos hη, lt_max_of_lt_left one_pos, fun h hh e ↦ ?_⟩
  obtain ⟨hh1, hh2⟩ := max_le_iff.1 hh
  have h3 := ProbabilityTheory.measure_ge_le_exp_mul_mgf (μ := blockLaw)
    (X := fun ω : Blocks ↦ ((ω e).1 : ℝ)) (t := 1) (η * h) zero_le_one (h1 e)
  have h4 : ProbabilityTheory.mgf (fun ω : Blocks ↦ ((ω e).1 : ℝ)) blockLaw 1 = C := h2 e
  rw [h4] at h3
  refine h3.trans ?_
  have h5 : C ≤ Real.exp (η / 2 * h) := by
    have h6 := (div_le_iff₀ hη).1 hh2
    have h7 := Real.add_one_le_exp (η / 2 * h)
    linarith
  calc Real.exp (-1 * (η * h)) * C ≤ Real.exp (-1 * (η * h)) * Real.exp (η / 2 * h) :=
        mul_le_mul_of_nonneg_left h5 (Real.exp_pos _).le
    _ = Real.exp (-(η / 2 * h)) := by
      rw [← Real.exp_add]
      congr 1
      ring

end KExclusionFlux.KExclusion.Price
