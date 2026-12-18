/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import KExclusionFlux.KExclusion.Numbers.Moments
public import KExclusionFlux.KExclusion.Price.FlatLaw
public import KExclusionFlux.KExclusion.Price.Onward

/-!
# Two ways to a flat end

After `n` units of time every place costs nothing.  The least prices `flat K p ω m n x` from the
places `x` to this end have jointly the law of the heights of K-exclusion after `n` units of time
from the straight start with the slope `K - p`, minus `(K - p) * x` (`KExclusion/Price/FlatLaw`).
The moments of differences of heights are known, uniformly in the time
(`Numbers.distance_moments`).  So all moments of `flat K p ω m n x - flat K p ω m n y` are bounded
by a constant times the power of `√|x - y|` (`flatMoments`), for every end.

With this the statements in `KExclusion/Price/Onward` have no premises any more
(`cheapStarts_nat`, `shortWays_nat`).
-/

@[expose] public section

set_option autoImplicit false

open Filter MeasureTheory
open scoped ENNReal Topology

namespace KExclusionFlux.KExclusion.Price

section Two

variable {K p : ℝ}

/-! ### A difference of prices is bounded -/

theorem flat_le_toll_add_of_le (hp : 0 ≤ p) (hpK : p ≤ K) (ω : Blocks) (m n : ℕ) (x y : ℤ) :
    flat K p ω m n x ≤ toll (K - p) p x y + flat K p ω m n y := by
  have h : flat K p ω m n x - toll (K - p) p x y ≤ flat K p ω m n y := by
    refine le_ciInf fun z ↦ ?_
    have h1 := flat_le_price (K := K) (p := p) ω m n x z
    have h2 := price_le_toll_add (sub_nonneg.2 hpK) hp (A := Set.univ)
      (fun _ ↦ ⟨0, Set.mem_univ _⟩) ω m n x y z
    linarith
  linarith

theorem integrable_abs_flat_sub_pow (hp : 0 ≤ p) (hpK : p ≤ K) (m n : ℕ) (x y : ℤ) (q : ℕ) :
    Integrable (fun ω ↦ |flat K p ω m n x - flat K p ω m n y| ^ q) blockLaw := by
  have h1 : Measurable fun ω ↦ |flat K p ω m n x - flat K p ω m n y| ^ q :=
    (continuous_abs.measurable.comp
      ((measurable_flat K p m n x).sub (measurable_flat K p m n y))).pow_const q
  refine Integrable.of_bound h1.aestronglyMeasurable
    ((toll (K - p) p x y + toll (K - p) p y x) ^ q) (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (abs_nonneg _) q)]
  refine pow_le_pow_left₀ (abs_nonneg _) (abs_le.2 ⟨?_, ?_⟩) q
  · linarith [flat_le_toll_add_of_le hp hpK ω m n y x, toll_nonneg (sub_nonneg.2 hpK) hp x y]
  · linarith [flat_le_toll_add_of_le hp hpK ω m n x y, toll_nonneg (sub_nonneg.2 hpK) hp y x]

/-- The law of the least prices to a flat end doesn't depend on the time of the start. -/
theorem lintegral_flat_shift (F : ℝ → ℝ → ℝ≥0∞) (hF : Measurable fun r : ℝ × ℝ ↦ F r.1 r.2)
    (m n : ℕ) (x y : ℤ) :
    ∫⁻ ω, F (flat K p ω m n x) (flat K p ω m n y) ∂blockLaw =
      ∫⁻ ω, F (flat K p ω 0 n x) (flat K p ω 0 n y) ∂blockLaw := by
  have hm : Measurable (shift 0 m) :=
    measurable_pi_iff.2 fun e ↦ measurable_pi_apply (e.1 + 0, e.2 + m)
  have h1 : ∀ (ω : Blocks) (x : ℤ), flat K p ω m n x = flat K p (shift 0 m ω) 0 n x := by
    intro ω x
    unfold flat
    refine iInf_congr fun y ↦ ?_
    have h2 : price (K - p) p Set.univ (shift 0 m ω) 0 n x y =
        price (K - p) p Set.univ ω (0 + m) n (x + 0) (y + 0) :=
      price_shift (K - p) p Set.univ ω 0 m 0 n x y
    rw [h2, Nat.zero_add, add_zero, add_zero]
  have h2 : Measurable fun ω : Blocks ↦ F (flat K p ω 0 n x) (flat K p ω 0 n y) :=
    hF.comp ((measurable_flat K p 0 n x).prodMk (measurable_flat K p 0 n y))
  have h3 := lintegral_map (μ := blockLaw) h2 hm
  rw [map_shift] at h3
  exact (lintegral_congr fun ω ↦ by rw [h1 ω x, h1 ω y]).trans h3.symm

end Two

/-! ### The moments -/

variable {p : ℝ}

/-- **All moments of the difference of two least prices to a flat end.** -/
theorem flatMoments (K : ℕ) (hp : 0 ≤ p) (hpK : p ≤ K) : FlatMoments K p := by
  intro q
  obtain ⟨C, hC, h1⟩ := Numbers.distance_moments K q
  have hu : (0 : ℝ) ≤ K - p := sub_nonneg.2 hpK
  have huK : (K : ℝ) - p ≤ K := by linarith
  -- from left to right
  have key : ∀ (m n : ℕ) (z : ℤ) (k : ℕ),
      ∫⁻ ω, ENNReal.ofReal (|flat K p ω m n (z + k) - flat K p ω m n z| ^ q) ∂blockLaw ≤
        ENNReal.ofReal (max C 1 * √(k : ℝ) ^ q) := by
    intro m n z k
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · have h2 : ∀ ω : Blocks, |flat K p ω m n (z + ((0 : ℕ) : ℤ)) - flat K p ω m n z| ^ q =
          (0 : ℝ) ^ q := fun ω ↦ by
        rw [Nat.cast_zero, add_zero, sub_self, abs_zero]
      simp only [h2]
      rw [lintegral_const, measure_univ, mul_one, Nat.cast_zero, Real.sqrt_zero]
      exact ENNReal.ofReal_le_ofReal
        (le_mul_of_one_le_left (pow_nonneg le_rfl q) (le_max_right C 1))
    · have hm : Measurable fun r : ℝ × ℝ ↦ ENNReal.ofReal (|r.1 - r.2| ^ q) :=
        ENNReal.measurable_ofReal.comp
          ((continuous_abs.measurable.comp (measurable_fst.sub measurable_snd)).pow_const q)
      rw [lintegral_flat_shift (fun r s ↦ ENNReal.ofReal (|r - s| ^ q)) hm,
        ← ofReal_integral_eq_lintegral_ofReal (integrable_abs_flat_sub_pow hp hpK 0 n (z + k) z q)
          (ae_of_all _ fun ω ↦ pow_nonneg (abs_nonneg _) q)]
      refine ENNReal.ofReal_le_ofReal (le_of_forall_pos_le_add fun ε hε ↦ ?_)
      obtain ⟨m₀, h2⟩ := h1 hu huK n z hk hε
      have h3 : C * √(k : ℝ) ^ q ≤ max C 1 * √(k : ℝ) ^ q :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg (Real.sqrt_nonneg _) q)
      refine le_of_tendsto (tendsto_semi_flat_pow hp hpK n (z + k) z q) ?_
      filter_upwards [eventually_ge_atTop m₀.toNat] with m hm
      have h4 := h2 m (Int.toNat_le.1 hm) n ⟨Nat.cast_nonneg n, le_rfl⟩
      have h5 : ((z + k : ℤ) : ℝ) - z = k := by
        rw [Int.cast_add, Int.cast_natCast, add_sub_cancel_left]
      rw [h5]
      exact h4.trans (add_le_add h3 le_rfl)
  refine ⟨max C 1, fun m n x y ↦ ?_⟩
  rcases le_total y x with h | h
  · obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 h)
    have hx : x = y + k := by omega
    have h2 : |(x : ℝ) - y| = k := by
      rw [hx, Int.cast_add, Int.cast_natCast, add_sub_cancel_left, Nat.abs_cast]
    rw [h2, hx]
    exact key m n y k
  · obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 h)
    have hy : y = x + k := by omega
    have h2 : |(x : ℝ) - y| = k := by
      rw [abs_sub_comm, hy, Int.cast_add, Int.cast_natCast, add_sub_cancel_left, Nat.abs_cast]
    rw [h2]
    refine (lintegral_congr fun ω ↦ ?_).trans_le (key m n x k)
    rw [abs_sub_comm, hy]

/-- **A best way to a flat end is cheap from the start,** for all slopes between `0` and `K`. -/
theorem cheapStarts_nat (K : ℕ) (hp : 0 < p) (hpK : p < K) : CheapStarts K p :=
  cheapStarts (heightsArePrices hp.le hpK.le) (flatMoments K hp.le hpK.le) hp hpK

/-- **A best way to a flat end doesn't go far,** for all slopes between `0` and `K`. -/
theorem shortWays_nat (K : ℕ) (hp : 0 < p) (hpK : p < K) : ShortWays K p :=
  (cheapStarts_nat K hp hpK).shortWays hp hpK

end KExclusionFlux.KExclusion.Price
