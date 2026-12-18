/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import KExclusionFlux.KExclusion.Price.Contact
public import KExclusionFlux.KExclusion.Whole.LimitShape
public import KExclusionFlux.KExclusion.Whole.Wedge
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-!
# The limit that defines the function `g` in Seppäläinen's paper

Suppose that prices are typical at the density `K / 2` (`TypicalPrices` in
`KExclusion/Price/Contact`).  Then almost surely

`ξ^{[nr]}([nx], nt) / n` tends to `t * limitShape K (x / t)`,

for all real `x` and `r` and all `t > 0` at once (`isShape_limitShape`).  This is formula (5.2) of
the paper by T. Seppäläinen that is quoted in `KExclusion/Whole/Conjugate`; the existence of the
limit is due to that paper.  Here the limit is given by a formula, the conjugate of the speed.

*Proof.*

* After `m` units of time the height at one place has the law of a least price, so it is close to
  `m * limitShape K` up to an exponentially small probability (`height_tail`).
* The sum of these probabilities over all `m` and all `|k|, |i| ≤ m ^ 2` is finite.  So by the first
  lemma of Borel and Cantelli almost surely all these processes `ξ^k` are close to the limit at the
  time `m` and the place `i`, for all large `m` (`ae_eventually_close`).
* Such an estimate for whole times gives the limit along whole times (`tendsto_div_of_close`), and
  heights never go down, so the values between two whole times are squeezed between those at
  these times.
* A limit determines the function: there is only one `g` with formula (5.2) (`IsShape.unique`).
-/

@[expose] public section

set_option autoImplicit false

open Filter MeasureTheory Set
open scoped NNReal Topology

namespace KExclusionFlux.KExclusion.Whole

open Growth.Neighbours (Sparse)
open Price (TypicalPrices blockLaw gap heightAt heightAt_steep price measurable_price steep)

variable {K : ℕ}

/-! ### One height at one time -/

/-- The value of `limitShape` in terms of the price of a direction. -/
theorem mul_limitShape (K : ℕ) {n : ℕ} (hn : 1 ≤ n) (j : ℤ) :
    n * limitShape K (-((j : ℝ) / n)) = (K : ℝ) / 2 * j +
      n * (speed K ((K : ℝ) / 2) + gap (speed K) K ((K : ℝ) / 2) ((j : ℝ) / n)) := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have h1 : (n : ℝ) * ((j : ℝ) / n) = j := mul_div_cancel₀ _ hn'
  unfold limitShape
  rw [neg_neg]
  linear_combination (K : ℝ) / 2 * h1

/-- **The height at one place is close to its limit**, up to an exponentially small probability. -/
theorem height_tail (H : TypicalPrices K ((K : ℝ) / 2)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ c C : ℝ, 0 < c ∧ ∀ (n : ℕ) (j : ℤ), 1 ≤ n →
      law.real {ω | 2 * (δ * (n + |(j : ℝ)|)) ≤
        |(height K n j ω : ℝ) - n * limitShape K (-((j : ℝ) / n))|} ≤
          C * Real.exp (-(c * (n + |(j : ℝ)|))) := by
  obtain ⟨c, C, hc, h⟩ := H δ hδ
  refine ⟨c, C, hc, fun n j hn ↦ ?_⟩
  have hp := half_mem K
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  obtain ⟨D, hD⟩ : ∃ D, D = δ * (n + |(j : ℝ)|) := ⟨_, rfl⟩
  have hD0 : 0 < D := by
    rw [hD]
    have h1 := abs_nonneg (j : ℝ)
    exact mul_pos hδ (by linarith)
  obtain ⟨a, ha⟩ : ∃ a, a = n * limitShape K (-((j : ℝ) / n)) := ⟨_, rfl⟩
  -- a continuous function between two indicators
  obtain ⟨G, hG⟩ : ∃ G : ℝ → ℝ, G = fun r ↦ max 0 (min 1 (|r - a| / D - 1)) := ⟨_, rfl⟩
  have hGc : Continuous G := by
    rw [hG]
    exact continuous_const.max (continuous_const.min
      (((continuous_abs.comp (continuous_id.sub continuous_const)).div_const D).sub
        continuous_const))
  have hG0 : ∀ r, 0 ≤ G r := fun r ↦ by
    rw [hG]
    exact le_max_left _ _
  have hG1 : ∀ r, G r ≤ 1 := fun r ↦ by
    rw [hG]
    exact max_le zero_le_one (min_le_left _ _)
  have hG2 : ∀ r, 2 * D ≤ |r - a| → 1 ≤ G r := fun r hr ↦ by
    have h1 : 1 ≤ |r - a| / D - 1 := by
      rw [le_sub_iff_add_le, le_div_iff₀ hD0]
      linarith
    rw [hG]
    exact le_max_of_le_right (le_min le_rfl h1)
  have hG3 : ∀ r, |r - a| < D → G r ≤ 0 := fun r hr ↦ by
    have h1 : |r - a| / D - 1 ≤ 0 := by
      rw [sub_nonpos, div_le_one hD0]
      exact hr.le
    rw [hG]
    exact max_le le_rfl ((min_le_right _ _).trans h1)
  have hGa : ∀ r, |G r| ≤ 1 := fun r ↦ by
    rw [abs_of_nonneg (hG0 r)]
    exact hG1 r
  -- the height, tested with this function
  have hc1 : Measurable fun z : ℤ ↦ G (z : ℝ) := measurable_of_countable _
  have hi : Integrable (fun ω ↦ G (height K n j ω)) law :=
    Integrable.of_bound (hc1.comp_aemeasurable (aemeasurable_height K n j)).aestronglyMeasurable 1
      (ae_of_all _ fun ω ↦ (Real.norm_eq_abs _).trans_le (hGa _))
  have h1 := mul_meas_ge_le_integral_of_nonneg (μ := law) (f := fun ω ↦ G (height K n j ω))
    (ae_of_all _ fun ω ↦ hG0 _) hi 1
  rw [one_mul] at h1
  have h2 : law.real {ω | 2 * D ≤ |(height K n j ω : ℝ) - a|} ≤
      law.real {ω | 1 ≤ G (height K n j ω)} := measureReal_mono fun ω hω ↦ hG2 _ hω
  -- the price, tested with this function
  obtain ⟨S, hS⟩ : ∃ S, S = {ω | δ * (n + |(j : ℝ)|) ≤
      |price ((K : ℝ) - (K : ℝ) / 2) ((K : ℝ) / 2) Set.univ ω 0 n 0 j -
        n * (speed K ((K : ℝ) / 2) + gap (speed K) K ((K : ℝ) / 2) ((j : ℝ) / n))|} := ⟨_, rfl⟩
  have hSm : MeasurableSet S := by
    rw [hS]
    exact measurableSet_le measurable_const
      (continuous_abs.measurable.comp ((measurable_price _ _ _ _ _ _ _).sub_const _))
  have h3 : ∫ ω, G (heightAt K ((K : ℝ) / 2) (steep K 0) ω n j) ∂blockLaw ≤ blockLaw.real S := by
    rw [← integral_indicator_one hSm]
    refine integral_mono_of_nonneg (ae_of_all _ fun ω ↦ hG0 _)
      ((integrable_const (1 : ℝ)).indicator hSm) (ae_of_all _ fun ω ↦ ?_)
    have goal : G (heightAt K ((K : ℝ) / 2) (steep K 0) ω n j) ≤
        S.indicator (1 : Price.Blocks → ℝ) ω := by
      by_cases hω : ω ∈ S
      · rw [indicator_of_mem hω]
        exact hG1 _
      · rw [indicator_of_notMem hω]
        refine hG3 _ ?_
        have e : heightAt K ((K : ℝ) / 2) (steep K 0) ω n j - a =
            price ((K : ℝ) - (K : ℝ) / 2) ((K : ℝ) / 2) Set.univ ω 0 n 0 j -
              n * (speed K ((K : ℝ) / 2) + gap (speed K) K ((K : ℝ) / 2) ((j : ℝ) / n)) := by
          rw [heightAt_steep hp.1 hp.2, ha, mul_limitShape K hn j, Int.cast_zero]
          ring
        rw [e, hD]
        rw [hS] at hω
        exact not_le.1 hω
    exact goal
  have h4 : blockLaw.real S ≤ C * Real.exp (-(c * (n + |(j : ℝ)|))) := by
    rw [hS]
    exact h n j hn
  rw [← integral_height hGc hGa hp.1 hp.2 n j] at h3
  rw [← hD, ← ha]
  exact h2.trans (h1.trans (h3.trans h4))

/-! ### All processes at all large whole times -/

/-- The bound for all processes and places that are used at the time `m`. -/
noncomputable def total (c C : ℝ) (m : ℕ) : ℝ :=
  ((2 * m ^ 2 + 1) * (2 * m ^ 2 + 1) : ℕ) * (|C| * Real.exp (-c * m))

theorem summable_total {c : ℝ} (hc : 0 < c) (C : ℝ) : Summable (total c C) := by
  have e : total c C = fun m : ℕ ↦ |C| * (4 * ((m : ℝ) ^ 4 * Real.exp (-c * m)) +
      4 * ((m : ℝ) ^ 2 * Real.exp (-c * m)) + (m : ℝ) ^ 0 * Real.exp (-c * m)) := by
    funext m
    unfold total
    push_cast
    ring
  rw [e]
  exact ((((Real.summable_pow_mul_exp_neg_nat_mul 4 hc).mul_left 4).add
    ((Real.summable_pow_mul_exp_neg_nat_mul 2 hc).mul_left 4)).add
      (Real.summable_pow_mul_exp_neg_nat_mul 0 hc)).mul_left |C|

theorem card_Icc_neg (M : ℕ) : (Finset.Icc (-(M : ℤ)) M).card = 2 * M + 1 := by
  rw [Int.card_Icc]
  omega

/-- The processes `ξ^k` and the places `i` with `|k|, |i| ≤ M`. -/
noncomputable def window (M : ℕ) : Finset (ℤ × ℤ) :=
  Finset.Icc (-(M : ℤ)) M ×ˢ Finset.Icc (-(M : ℤ)) M

/-- The readings for which `ξ^k` is not close to its limit at the time `m` and the place `i`, where
`q = (k, i)`. -/
def farAt (K : ℕ) (ε : ℝ) (m : ℕ) (q : ℤ × ℤ) : Set Clocks :=
  {ω | ε * (m + |(q.2 : ℝ)|) ≤
    |(height K m (-q.2) (turn q.1 ω) : ℝ) - m * limitShape K ((q.2 : ℝ) / m)|}

theorem law_farAt_le {c C ε : ℝ} (hc : 0 < c)
    (h : ∀ (n : ℕ) (j : ℤ), 1 ≤ n → law.real {ω | 2 * (ε / 2 * (n + |(j : ℝ)|)) ≤
      |(height K n j ω : ℝ) - n * limitShape K (-((j : ℝ) / n))|} ≤
        C * Real.exp (-(c * (n + |(j : ℝ)|)))) {m : ℕ} (hm : 1 ≤ m) (q : ℤ × ℤ) :
    law (farAt K ε m q) ≤ ENNReal.ofReal (|C| * Real.exp (-c * m)) := by
  obtain ⟨T, hT⟩ : ∃ T, T = {ω : Clocks | 2 * (ε / 2 * (m + |((-q.2 : ℤ) : ℝ)|)) ≤
      |(height K m (-q.2) ω : ℝ) - m * limitShape K (-(((-q.2 : ℤ) : ℝ) / m))|} := ⟨_, rfl⟩
  have e1 : farAt K ε m q = turn q.1 ⁻¹' T := by
    have e2 : -(((-q.2 : ℤ) : ℝ) / m) = (q.2 : ℝ) / m := by
      rw [Int.cast_neg, neg_div, neg_neg]
    have e3 : 2 * (ε / 2 * ((m : ℝ) + |((-q.2 : ℤ) : ℝ)|)) = ε * (m + |(q.2 : ℝ)|) := by
      rw [Int.cast_neg, abs_neg]
      ring
    rw [hT, e2, e3]
    rfl
  have h1 : law (farAt K ε m q) ≤ law T := by
    rw [e1]
    refine (Measure.le_map_apply (measurePreserving_turn q.1).measurable.aemeasurable T).trans ?_
    rw [(measurePreserving_turn q.1).map_eq]
  have h2 : law.real T ≤ C * Real.exp (-(c * (m + |((-q.2 : ℤ) : ℝ)|))) := by
    rw [hT]
    exact h m (-q.2) hm
  have h4 : law T = ENNReal.ofReal (law.real T) := (ofReal_measureReal (measure_ne_top law T)).symm
  refine h1.trans (h4.trans_le (ENNReal.ofReal_le_ofReal (h2.trans ?_)))
  refine mul_le_mul (le_abs_self C) (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (abs_nonneg C)
  have h3 := mul_nonneg hc.le (abs_nonneg ((-q.2 : ℤ) : ℝ))
  linarith

/-- **Almost surely all processes `ξ^k` are close to the limit at all large whole times**, for `k`
and places up to the square of the time. -/
theorem ae_eventually_close (H : TypicalPrices K ((K : ℝ) / 2)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ ω ∂law, ∀ᶠ m : ℕ in atTop, ∀ k i : ℤ, |k| ≤ (m ^ 2 : ℕ) → |i| ≤ (m ^ 2 : ℕ) →
      |(height K m (-i) (turn k ω) : ℝ) - m * limitShape K ((i : ℝ) / m)| <
        ε * (m + |(i : ℝ)|) := by
  obtain ⟨c, C, hc, h⟩ := height_tail H (half_pos hε)
  have h1 : ∀ m : ℕ, 1 ≤ m → law (⋃ q ∈ window (m ^ 2), farAt K ε m q) ≤
      ENNReal.ofReal (total c C m) := by
    intro m hm
    refine (measure_biUnion_finset_le _ _).trans
      ((Finset.sum_le_sum fun q _ ↦ law_farAt_le hc h hm q).trans (le_of_eq ?_))
    have e : (window (m ^ 2)).card = (2 * m ^ 2 + 1) * (2 * m ^ 2 + 1) := by
      unfold window
      rw [Finset.card_product, card_Icc_neg]
    rw [Finset.sum_const, nsmul_eq_mul, e, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    rfl
  have h2 : ∑' m : ℕ, law (⋃ q ∈ window ((m + 1) ^ 2), farAt K ε (m + 1) q) ≠ ⊤ :=
    ne_top_of_le_ne_top ((_root_.summable_nat_add_iff 1).2 (summable_total hc C)).tsum_ofReal_ne_top
      (ENNReal.tsum_le_tsum fun m ↦ h1 (m + 1) (by omega))
  filter_upwards [ae_eventually_notMem h2] with ω hω
  obtain ⟨N, hN⟩ := eventually_atTop.1 hω
  filter_upwards [eventually_ge_atTop (N + 1)] with m hm k i hk hi
  obtain ⟨l, rfl⟩ : ∃ l, m = l + 1 := ⟨m - 1, by omega⟩
  have h3 := hN l (by omega)
  refine not_le.1 fun h4 ↦ h3 (mem_iUnion₂.2 ⟨(k, i), ?_, h4⟩)
  have hk' := abs_le.1 hk
  have hi' := abs_le.1 hi
  exact Finset.mem_product.2 ⟨Finset.mem_Icc.2 hk', Finset.mem_Icc.2 hi'⟩

/-! ### Limits along whole times -/

/-- If `a n` differs from `n * t` by at most a constant, then `a n / n` tends to `t`. -/
theorem tendsto_div_of_near {a : ℕ → ℝ} {t c : ℝ} (h : ∀ n : ℕ, |a n - n * t| ≤ c) :
    Tendsto (fun n : ℕ ↦ a n / n) atTop (𝓝 t) := by
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero' (Eventually.of_forall fun _ ↦ dist_nonneg)
    ?_ (tendsto_const_div_atTop_nhds_zero_nat c))
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have e : a n / n - t = (a n - n * t) / n := by
    rw [sub_div, mul_div_cancel_left₀ _ hn'.ne']
  rw [Real.dist_eq, e, abs_div, abs_of_pos hn']
  exact div_le_div_of_nonneg_right (h n) hn'.le

/-- Up to large times only the processes and places up to the square of the time matter. -/
theorem eventually_abs_le_sq {M : ℕ → ℕ} {j : ℕ → ℤ} {t r : ℝ} (ht : 0 < t)
    (hM : Tendsto (fun n : ℕ ↦ (M n : ℝ) / n) atTop (𝓝 t))
    (hM' : Tendsto (fun n ↦ (M n : ℝ)) atTop atTop)
    (hj : Tendsto (fun n : ℕ ↦ (j n : ℝ) / n) atTop (𝓝 r)) :
    ∀ᶠ n in atTop, |j n| ≤ (M n ^ 2 : ℕ) := by
  filter_upwards [(tendsto_order.1 hj.abs).2 _ (lt_add_one |r|),
    (hM.pos_mul_atTop ht hM').eventually_ge_atTop (|r| + 1), eventually_gt_atTop 0] with n h1 h2 h3
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 h3
  have h4 : |(j n : ℝ) / n| < (M n : ℝ) / n * M n := h1.trans_le h2
  rw [abs_div, abs_of_pos hn, div_mul_eq_mul_div, div_lt_div_iff_of_pos_right hn] at h4
  have h5 : ((|j n| : ℤ) : ℝ) ≤ (((M n ^ 2 : ℕ) : ℤ) : ℝ) := by
    rw [Int.cast_abs, Int.cast_natCast, Nat.cast_pow, sq]
    exact h4.le
  exact Int.cast_le.1 h5

/-- If `X m k i` is close to `m * g (i / m)` for all large `m`, uniformly in `k` and `i` up to
`m ^ 2`, then along sequences `m ~ n * t`, `k ~ n * r`, `i ~ n * x` the limit of `X m k i / n` is
`t * g (x / t)`. -/
theorem tendsto_div_of_close {g : ℝ → ℝ} (hg : Continuous g) {X : ℕ → ℤ → ℤ → ℝ}
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ m : ℕ in atTop, ∀ k i : ℤ, |k| ≤ (m ^ 2 : ℕ) → |i| ≤ (m ^ 2 : ℕ) →
      |X m k i - m * g ((i : ℝ) / m)| < ε * (m + |(i : ℝ)|))
    {M : ℕ → ℕ} {k i : ℕ → ℤ} {t r x : ℝ} (ht : 0 < t)
    (hM : Tendsto (fun n : ℕ ↦ (M n : ℝ) / n) atTop (𝓝 t))
    (hk : Tendsto (fun n : ℕ ↦ (k n : ℝ) / n) atTop (𝓝 r))
    (hi : Tendsto (fun n : ℕ ↦ (i n : ℝ) / n) atTop (𝓝 x)) :
    Tendsto (fun n : ℕ ↦ X (M n) (k n) (i n) / n) atTop (𝓝 (t * g (x / t))) := by
  have hM' : Tendsto (fun n ↦ (M n : ℝ)) atTop atTop := by
    refine (hM.pos_mul_atTop ht tendsto_natCast_atTop_atTop).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact div_mul_cancel₀ _ (Nat.cast_ne_zero.2 hn.ne')
  have hA : Tendsto (fun n : ℕ ↦ (M n : ℝ) / n * g ((i n : ℝ) / n / ((M n : ℝ) / n))) atTop
      (𝓝 (t * g (x / t))) := hM.mul ((hg.tendsto _).comp (hi.div hM ht.ne'))
  refine hA.congr_dist (tendsto_order.2 ⟨fun a ha ↦ Eventually.of_forall fun _ ↦
    ha.trans_le dist_nonneg, fun ε hε ↦ ?_⟩)
  obtain ⟨B, hB⟩ : ∃ B, B = t + |x| + 1 := ⟨_, rfl⟩
  have hB0 : 0 < B := by
    rw [hB]
    have h1 := abs_nonneg x
    linarith
  have hB1 : t + |x| < B := by
    rw [hB]
    exact lt_add_one _
  filter_upwards [(tendsto_natCast_atTop_iff.1 hM').eventually (h (ε / B) (div_pos hε hB0)),
    eventually_abs_le_sq ht hM hM' hk, eventually_abs_le_sq ht hM hM' hi,
    (tendsto_order.1 (hM.add hi.abs)).2 _ hB1, eventually_gt_atTop 0] with n h1 h2 h3 h4 h5
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 h5
  have h6 := h1 (k n) (i n) h2 h3
  have e1 : X (M n) (k n) (i n) / n - (M n : ℝ) / n * g ((i n : ℝ) / n / ((M n : ℝ) / n)) =
      (X (M n) (k n) (i n) - M n * g ((i n : ℝ) / M n)) / n := by
    rw [div_div_div_cancel_right₀ hn.ne']
    ring
  have h7 : (M n : ℝ) + |(i n : ℝ)| < B * n := by
    have h8 : ((M n : ℝ) + |(i n : ℝ)|) / n < B := by
      rw [add_div]
      rwa [abs_div, abs_of_pos hn] at h4
    rwa [div_lt_iff₀ hn] at h8
  have h8 : ε / B * ((M n : ℝ) + |(i n : ℝ)|) ≤ ε / B * (B * n) :=
    mul_le_mul_of_nonneg_left h7.le (div_pos hε hB0).le
  have h9 : ε / B * (B * n) = ε * n := by
    rw [← mul_assoc, div_mul_cancel₀ _ hB0.ne']
  have h10 : |X (M n) (k n) (i n) / n - (M n : ℝ) / n * g ((i n : ℝ) / n / ((M n : ℝ) / n))| <
      ε := by
    rw [e1, abs_div, abs_of_pos hn, div_lt_iff₀ hn]
    exact (h6.trans_le h8).trans_eq h9
  have h11 : dist ((M n : ℝ) / n * g ((i n : ℝ) / n / ((M n : ℝ) / n)))
      (X (M n) (k n) (i n) / n) < ε := by
    rw [dist_comm, Real.dist_eq]
    exact h10
  exact h11

/-! ### The limit -/

/-- **Formula (5.2) of the paper**, with `limitShape K` in the place of `g`. -/
theorem isShape_limitShape (H : TypicalPrices K ((K : ℝ) / 2)) : IsShape K (limitShape K) := by
  unfold IsShape
  have h1 : ∀ᵐ ω ∂law, ∀ l : ℕ, ∀ᶠ m : ℕ in atTop, ∀ k i : ℤ, |k| ≤ (m ^ 2 : ℕ) →
      |i| ≤ (m ^ 2 : ℕ) → |(height K m (-i) (turn k ω) : ℝ) - m * limitShape K ((i : ℝ) / m)| <
        1 / ((l : ℝ) + 1) * (m + |(i : ℝ)|) :=
    ae_all_iff.2 fun l ↦ ae_eventually_close H Nat.one_div_pos_of_nat
  have h2 : ∀ᵐ ω ∂law, ∀ k : ℤ, Sparse (RingsAt (turn k ω)) := by
    refine ae_all_iff.2 fun k ↦ ?_
    have h4 := (measurePreserving_turn k).quasiMeasurePreserving.ae ae_sparse
    exact h4
  have h3 : ∀ᵐ ω ∂law, ∀ k : ℤ, ∀ t, Admissible (K : ℝ) fun j ↦
      (height K t j (turn k ω) : ℝ) := by
    refine ae_all_iff.2 fun k ↦ ?_
    have h4 := (measurePreserving_turn k).quasiMeasurePreserving.ae (ae_admissible K)
    exact h4
  filter_upwards [h1, h2, h3] with ω h1 h2 h3 ξ hξ x r t ht
  have e : ∀ (k : ℤ) (s : ℝ≥0) (i : ℤ), ξ k s i = height K s (-i) (turn k ω) := fun k s i ↦
    (hξ k).eq_height (h2 k) s i
  have mono : ∀ (k i : ℤ) (s s' : ℝ≥0), s ≤ s' → (ξ k s i : ℝ) ≤ ξ k s' i := fun k i s s' hs ↦ by
    rw [e, e]
    exact Int.cast_le.2 (height_mono (h2 k) (h3 k) (-i) hs)
  have close : ∀ ε : ℝ, 0 < ε → ∀ᶠ m : ℕ in atTop, ∀ k i : ℤ, |k| ≤ (m ^ 2 : ℕ) →
      |i| ≤ (m ^ 2 : ℕ) → |(ξ k m i : ℝ) - m * limitShape K ((i : ℝ) / m)| <
        ε * (m + |(i : ℝ)|) := by
    intro ε hε
    obtain ⟨l, hl⟩ := exists_nat_one_div_lt hε
    filter_upwards [h1 l] with m hm k i hk hi
    rw [e]
    exact (hm k i hk hi).trans_le (mul_le_mul_of_nonneg_right hl.le
      (add_nonneg (Nat.cast_nonneg _) (abs_nonneg _)))
  -- the sequences of places, processes and whole times
  have near : ∀ y : ℝ, Tendsto (fun n : ℕ ↦ ((⌊(n : ℝ) * y⌋ : ℤ) : ℝ) / n) atTop (𝓝 y) := fun y ↦
    tendsto_div_of_near (c := 1) fun n ↦ abs_le.2
      ⟨by linarith [Int.sub_one_lt_floor ((n : ℝ) * y)], by linarith [Int.floor_le ((n : ℝ) * y)]⟩
  have low : ∀ n : ℕ, ((⌊(n : ℝ≥0) * t⌋₊ : ℕ) : ℝ≥0) ≤ n * t := fun n ↦ Nat.floor_le (by simp)
  have high : ∀ n : ℕ, (n : ℝ≥0) * t ≤ ((⌊(n : ℝ≥0) * t⌋₊ + 1 : ℕ) : ℝ≥0) := fun n ↦ by
    rw [Nat.cast_add, Nat.cast_one]
    exact (Nat.lt_floor_add_one _).le
  have low' : ∀ n : ℕ, ((⌊(n : ℝ≥0) * t⌋₊ : ℕ) : ℝ) ≤ n * t := fun n ↦ by
    have h4 := NNReal.coe_le_coe.2 (low n)
    rwa [NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_natCast] at h4
  have high' : ∀ n : ℕ, (n : ℝ) * t ≤ ((⌊(n : ℝ≥0) * t⌋₊ : ℕ) : ℝ) + 1 := fun n ↦ by
    have h4 := NNReal.coe_le_coe.2 (high n)
    rwa [NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_natCast, Nat.cast_add, Nat.cast_one] at h4
  have hM1 : Tendsto (fun n : ℕ ↦ ((⌊(n : ℝ≥0) * t⌋₊ : ℕ) : ℝ) / n) atTop (𝓝 (t : ℝ)) :=
    tendsto_div_of_near (c := 1) fun n ↦ abs_le.2
      ⟨by linarith [high' n], by linarith [low' n]⟩
  have hM2 : Tendsto (fun n : ℕ ↦ ((⌊(n : ℝ≥0) * t⌋₊ + 1 : ℕ) : ℝ) / n) atTop (𝓝 (t : ℝ)) :=
    tendsto_div_of_near (c := 1) fun n ↦ by
      rw [Nat.cast_add, Nat.cast_one]
      exact abs_le.2 ⟨by linarith [high' n], by linarith [low' n]⟩
  have ht' : (0 : ℝ) < t := NNReal.coe_pos.2 ht
  have a1 : Tendsto (fun n : ℕ ↦ (ξ ⌊(n : ℝ) * r⌋ ((⌊(n : ℝ≥0) * t⌋₊ : ℕ) : ℝ≥0) ⌊(n : ℝ) * x⌋ :
      ℝ) / n) atTop (𝓝 (t * limitShape K (x / t))) :=
    tendsto_div_of_close (continuous_limitShape K) (X := fun m k i ↦ (ξ k m i : ℝ)) close ht' hM1
      (near r) (near x)
  have a2 : Tendsto (fun n : ℕ ↦ (ξ ⌊(n : ℝ) * r⌋ ((⌊(n : ℝ≥0) * t⌋₊ + 1 : ℕ) : ℝ≥0)
      ⌊(n : ℝ) * x⌋ : ℝ) / n) atTop (𝓝 (t * limitShape K (x / t))) :=
    tendsto_div_of_close (continuous_limitShape K) (X := fun m k i ↦ (ξ k m i : ℝ)) close ht' hM2
      (near r) (near x)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le a1 a2
    (fun n ↦ div_le_div_of_nonneg_right (mono _ _ _ _ (low n)) (Nat.cast_nonneg n))
    (fun n ↦ div_le_div_of_nonneg_right (mono _ _ _ _ (high n)) (Nat.cast_nonneg n))

/-- **Only one function satisfies formula (5.2).** -/
theorem IsShape.unique {g g' : ℝ → ℝ} (hg : IsShape K g) (hg' : IsShape K g') : g = g' := by
  obtain ⟨ω, h1, h2, h3⟩ := ((wedgesExist K).and (hg.and hg')).exists
  choose ξ hξ using fun k ↦ (h1 k).exists
  funext x
  have h4 := tendsto_nhds_unique (h2 ξ hξ x 0 1 one_pos) (h3 ξ hξ x 0 1 one_pos)
  rwa [NNReal.coe_one, div_one, one_mul, one_mul] at h4

end KExclusionFlux.KExclusion.Whole
