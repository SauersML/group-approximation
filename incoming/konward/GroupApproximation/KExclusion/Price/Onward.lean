import GroupApproximation.KExclusion.Price.Contact
import GroupApproximation.KExclusion.Price.Excess
import GroupApproximation.KExclusion.Price.Nearly
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-!
# A best way is cheap from the start

After `R + n` units of time every place costs nothing.  Look at the best way from the place `x`, or
at any way that costs at most `e * R` more.  In its first `R` units of time it pays at most
`(speed K p + 2 * e) * R`, up to a probability smaller than every power of `R` (`CheapStarts`).
So it doesn't go far, either (`ShortWays`).

*Proof.*  There is a place `y₀` at a distance of at most a constant times `R` from `x` that can be
reached in `R` units of time at the price `(speed K p + e / 2) * R`, up to an exponentially small
probability (`HeightsArePrices.exists_cheap_place`, `price_tail_shift`).  If a way through the
place `y` pays more than `(speed K p + 2 * e) * R` before, then from `y₀` on it must be dearer than
from `y` on, by at least a constant times `R + |y - y₀|`.  But the least prices from two places at
the distance `r` to a flat end differ only by about `√r`, in every moment (`FlatMoments`).  Add up
over all places `y`.

This is the paragraph on the tail of a way in Section 4 of the page
`k-exclusion-is-rough-at-every-density-proof` of this repository, for a flat end.
-/

set_option autoImplicit false

open Filter MeasureTheory
open scoped ENNReal

namespace GroupApproximation.KExclusion.Price

variable {K p : ℝ}

/-! ### The least price to a flat end -/

theorem flat_le_price (ω : Blocks) (m n : ℕ) (x y : ℤ) :
    flat K p ω m n x ≤ price (K - p) p Set.univ ω m n x y := by
  refine ciInf_le ⟨0, ?_⟩ y
  rintro _ ⟨z, rfl⟩
  exact price_nonneg _ _ _ _ _ _ _ _

/-- Go to the place `y` first, and from there to the end in the best way. -/
theorem flat_le_add (hp : 0 ≤ p) (hpK : p ≤ K) (ω : Blocks) (m R n : ℕ) (x y : ℤ) :
    flat K p ω m (R + n) x ≤
      price (K - p) p Set.univ ω m R x y + flat K p ω (m + R) n y := by
  have h : flat K p ω m (R + n) x - price (K - p) p Set.univ ω m R x y ≤
      flat K p ω (m + R) n y := by
    refine le_ciInf fun z ↦ ?_
    have h1 := flat_le_price (K := K) (p := p) ω m (R + n) x z
    have h2 := price_add_le (sub_nonneg.2 hpK) hp (A := Set.univ)
      (fun _ ↦ ⟨0, Set.mem_univ _⟩) ω m R n x y z
    linarith
  linarith

theorem measurable_flat (K p : ℝ) (m n : ℕ) (x : ℤ) :
    Measurable fun ω : Blocks ↦ flat K p ω m n x := by
  unfold flat
  exact Measurable.iInf fun y ↦ measurable_price (K - p) p Set.univ m n x y

/-- `flat` depends only on the clocks in the units of time from `m` to `m + n`. -/
theorem flat_congr_time {ω ω' : Blocks} {m n : ℕ}
    (h : ∀ (i : ℤ) (k : ℕ), m ≤ k → k < m + n → ω (i, k) = ω' (i, k)) (x : ℤ) :
    flat K p ω m n x = flat K p ω' m n x := by
  unfold flat
  exact iInf_congr fun y ↦ price_congr_time (fun i k _ h1 h2 ↦ h i k h1 h2) x y

/-! ### The statements -/

/-- **Moments of a flat end.**  The least prices from two places at the distance `r` to a flat end
differ by about `√r` at most, in every moment, wherever the end is. -/
def FlatMoments (K p : ℝ) : Prop :=
  ∀ q : ℕ, ∃ C : ℝ, ∀ (m n : ℕ) (x y : ℤ),
    ∫⁻ ω, ENNReal.ofReal (|flat K p ω m n x - flat K p ω m n y| ^ q) ∂blockLaw ≤
      ENNReal.ofReal (C * √|(x : ℝ) - y| ^ q)

/-- **Cheap starts.**  A way from a fixed place that costs at most `e * R` more than the best one
pays at most `(speed K p + 2 * e) * R` in its first `R` units of time, up to a probability smaller
than every power of `R`. -/
def CheapStarts (K p : ℝ) : Prop :=
  ∀ e : ℝ, 0 < e → ∀ A : ℕ, ∃ C : ℝ, ∀ R : ℕ, 1 ≤ R → ∀ (m n : ℕ) (x : ℤ),
    blockLaw.real {ω | ∃ y : ℤ,
      (speed K p + 2 * e) * R ≤ price (K - p) p Set.univ ω m R x y ∧
        price (K - p) p Set.univ ω m R x y + flat K p ω (m + R) n y ≤
          flat K p ω m (R + n) x + e * R} ≤ C / (R : ℝ) ^ A

/-! ### A cheap place -/

/-- For large times some place can be reached at nearly the least price for each unit of time. -/
theorem HeightsArePrices.exists_cheap_place (H : HeightsArePrices K p) (hp : 0 < p) (hpK : p < K)
    {e : ℝ} (he : 0 < e) : ∃ N : ℕ, ∀ n : ℕ, 1 ≤ n → N ≤ n → ∃ y : ℤ,
      ∫ ω, price (K - p) p Set.univ ω 0 n 0 y ∂blockLaw ≤ (speed K p + e) * n := by
  obtain ⟨d, hd⟩ : ∃ d, d = min p (K - p) := ⟨_, rfl⟩
  have hd0 : 0 < d := by
    rw [hd]
    exact lt_min hp (sub_pos.2 hpK)
  have hd1 : d ≤ p := by
    rw [hd]
    exact min_le_left _ _
  have hd2 : d ≤ K - p := by
    rw [hd]
    exact min_le_right _ _
  obtain ⟨C, hC, h1⟩ := H.exists_meanExcess_le_line hp.le hpK.le hd0
  obtain ⟨N, hN⟩ := exists_nat_ge ((C / e) ^ 60)
  refine ⟨N, fun n hn1 hn ↦ ?_⟩
  obtain ⟨x, hx, hnx⟩ := exists_root hn1
  have hx0 : 0 < x := one_pos.trans_le hx
  obtain ⟨y, hy⟩ := h1 p hd1 (by linarith) n x hx hnx
  refine ⟨y, ?_⟩
  rw [meanExcess_eq hp.le hpK.le] at hy
  -- the rest is small, since `x` is large
  have h2 : (N : ℝ) ≤ n := Nat.cast_le.2 hn
  have h3 : C / e ≤ x := by
    refine le_of_pow_le_pow_left₀ (n := 60) (by norm_num) hx0.le ?_
    rw [← hnx]
    exact hN.trans h2
  have h4 : C ≤ x * e := (div_le_iff₀ he).1 h3
  have h5 : C * x ^ 31 ≤ e * n := by
    have h6 : x ^ 32 ≤ x ^ 60 := pow_le_pow_right₀ hx (by norm_num)
    have h7 := mul_le_mul_of_nonneg_right h4 (pow_nonneg hx0.le 31)
    have h8 : x * e * x ^ 31 = e * x ^ 32 := by ring
    rw [hnx]
    rw [h8] at h7
    exact h7.trans (mul_le_mul_of_nonneg_left h6 he.le)
  linarith

/-- A cheap place isn't far away. -/
theorem min_mul_abs_le_integral (hp : 0 ≤ p) (hpK : p ≤ K) (n : ℕ) (y : ℤ) :
    min (K - p) p * |(y : ℝ)| ≤ ∫ ω, price (K - p) p Set.univ ω 0 n 0 y ∂blockLaw := by
  have h1 := integral_mono (integrable_const (min (K - p) p * |(y : ℝ)|))
    (integrable_price_univ hp hpK n 0 y) fun ω ↦ by
      have h2 := min_mul_le_toll (K - p) p 0 y
      rw [Int.cast_zero, sub_zero] at h2
      exact h2.trans (toll_le_price (sub_nonneg.2 hpK) hp (A := Set.univ)
        (fun _ ↦ ⟨0, Set.mem_univ _⟩) ω 0 n 0 y)
  rwa [integral_const, probReal_univ, one_smul] at h1

/-- A price is close to its mean, wherever the way begins. -/
theorem HeightsArePrices.price_tail_shift (H : HeightsArePrices K p) (hp : 0 ≤ p) (hpK : p ≤ K)
    {n : ℕ} (hn : 1 ≤ n) (m : ℕ) (x y : ℤ) {s : ℝ} (hs : 0 ≤ s) (hsn : s ≤ n) :
    blockLaw.real {ω | s ≤ |price (K - p) p Set.univ ω m n x (x + y) -
        ∫ ω', price (K - p) p Set.univ ω' 0 n 0 y ∂blockLaw|} ≤
      2 * Real.exp (-(1 / 4 * s ^ 2 / n)) := by
  obtain ⟨c, hc⟩ : ∃ c, c = ∫ ω', price (K - p) p Set.univ ω' 0 n 0 y ∂blockLaw := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S : Set Blocks,
    S = {ω | s ≤ |price (K - p) p Set.univ ω 0 n 0 y - c|} := ⟨_, rfl⟩
  have hSm : MeasurableSet S := by
    rw [hS]
    exact measurableSet_le measurable_const (continuous_abs.measurable.comp
      ((measurable_price (K - p) p Set.univ 0 n 0 y).sub_const c))
  have hm : Measurable (shift x m) :=
    measurable_pi_iff.2 fun e ↦ measurable_pi_apply (e.1 + x, e.2 + m)
  have h1 : shift x m ⁻¹' S = {ω | s ≤ |price (K - p) p Set.univ ω m n x (x + y) - c|} := by
    rw [hS]
    refine Set.ext fun ω ↦ ?_
    have h2 : price (K - p) p Set.univ (shift x m ω) 0 n 0 y =
        price (K - p) p Set.univ ω (0 + m) n (0 + x) (y + x) :=
      price_shift (K - p) p Set.univ ω x m 0 n 0 y
    rw [Nat.zero_add, zero_add, add_comm y x] at h2
    change s ≤ |price (K - p) p Set.univ (shift x m ω) 0 n 0 y - c| ↔
      s ≤ |price (K - p) p Set.univ ω m n x (x + y) - c|
    rw [h2]
  have h2 : blockLaw.real (shift x m ⁻¹' S) = blockLaw.real S := by
    rw [measureReal_def, measureReal_def, ← Measure.map_apply hm hSm, map_shift]
  have h3 := H.price_tail hp hpK hn 0 y hs hsn
  rw [← hc] at h3 ⊢
  rw [← h1, h2, hS]
  exact h3

/-! ### Large differences of a flat end are rare -/

/-- Markov's inequality for a power. -/
theorem measure_abs_ge_le {f : Blocks → ℝ} (hf : Measurable f) {q : ℕ} {M t : ℝ} (ht : 0 < t)
    (h : ∫⁻ ω, ENNReal.ofReal (|f ω| ^ q) ∂blockLaw ≤ ENNReal.ofReal M) :
    blockLaw {ω | t ≤ |f ω|} ≤ ENNReal.ofReal (M / t ^ q) := by
  have ht' : 0 < t ^ q := pow_pos ht q
  have h1 : Measurable fun ω ↦ ENNReal.ofReal (|f ω| ^ q) :=
    ENNReal.measurable_ofReal.comp ((continuous_abs.measurable.comp hf).pow_const q)
  have h2 := meas_ge_le_lintegral_div (μ := blockLaw) h1.aemeasurable
    (ENNReal.ofReal_pos.2 ht').ne' ENNReal.ofReal_ne_top
  have h3 : {ω | t ≤ |f ω|} ⊆ {ω | ENNReal.ofReal (t ^ q) ≤ ENNReal.ofReal (|f ω| ^ q)} :=
    fun _ hω ↦ ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ ht.le hω q)
  rw [ENNReal.ofReal_div_of_pos ht']
  exact (measure_mono h3).trans (h2.trans (ENNReal.div_le_div_right h _))

theorem summable_inv_sq : Summable fun j : ℤ ↦ 1 / (1 + |(j : ℝ)|) ^ 2 := by
  have h1 := (Real.summable_one_div_int_add_rpow (1 / 2) 2).2 one_lt_two
  have h2 : ∀ j : ℤ, (j : ℝ) + 1 / 2 ≠ 0 := fun j h ↦ by
    have h3 : ((2 * j + 1 : ℤ) : ℝ) = 0 := by
      push_cast
      linarith
    have h4 : 2 * j + 1 = 0 := by exact_mod_cast h3
    omega
  refine Summable.of_nonneg_of_le (fun j ↦ by positivity) (fun j ↦ ?_) h1
  rw [Real.rpow_two]
  refine div_le_div_of_nonneg_left zero_le_one (pow_pos (abs_pos.2 (h2 j)) 2)
    (pow_le_pow_left₀ (abs_nonneg _) ?_ 2)
  have h3 := abs_add_le (j : ℝ) (1 / 2)
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at h3
  linarith

/-- A place where the way on is much cheaper than from a given place, in proportion to the distance
and to `R`: there is none, up to a probability smaller than every power of `R`. -/
theorem FlatMoments.exists_union_le (hF : FlatMoments K p) {c : ℝ} (hc : 0 < c) (A : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℕ, 1 ≤ R → ∀ (m n : ℕ) (y : ℤ),
      blockLaw.real {ω | ∃ j : ℤ,
        c * (R + |(j : ℝ)|) ≤ |flat K p ω m n y - flat K p ω m n (y + j)|} ≤ C / (R : ℝ) ^ A := by
  obtain ⟨C₀, h0⟩ := hF (2 * (A + 2))
  obtain ⟨C, hC⟩ : ∃ C, C = max C₀ 0 := ⟨_, rfl⟩
  have hC0 : 0 ≤ C := by
    rw [hC]
    exact le_max_right _ _
  have hC1 : C₀ ≤ C := by
    rw [hC]
    exact le_max_left _ _
  obtain ⟨σ, hσ⟩ : ∃ σ : ℝ, σ = ∑' j : ℤ, 1 / (1 + |(j : ℝ)|) ^ 2 := ⟨_, rfl⟩
  have hσ0 : 0 ≤ σ := by
    rw [hσ]
    exact tsum_nonneg fun j ↦ by positivity
  obtain ⟨D, hD⟩ : ∃ D, D = C / c ^ (2 * (A + 2)) := ⟨_, rfl⟩
  have hD0 : 0 ≤ D := by
    rw [hD]
    exact div_nonneg hC0 (pow_nonneg hc.le _)
  refine ⟨D * σ, mul_nonneg hD0 hσ0, fun R hR m n y ↦ ?_⟩
  have hR1 : (1 : ℝ) ≤ R := Nat.one_le_cast.2 hR
  have hR0 : (0 : ℝ) < R := one_pos.trans_le hR1
  have hRA : 0 < (R : ℝ) ^ A := pow_pos hR0 A
  -- one place
  have h1 : ∀ j : ℤ, blockLaw {ω | c * (R + |(j : ℝ)|) ≤
      |flat K p ω m n y - flat K p ω m n (y + j)|} ≤
        ENNReal.ofReal (D / (R : ℝ) ^ A * (1 / (1 + |(j : ℝ)|) ^ 2)) := by
    intro j
    obtain ⟨r, hr⟩ : ∃ r, r = |(j : ℝ)| := ⟨_, rfl⟩
    have hr0 : 0 ≤ r := by
      rw [hr]
      exact abs_nonneg _
    have hRr : 0 < R + r := by linarith
    have h2 := h0 m n y (y + j)
    have h3 : |(y : ℝ) - ((y + j : ℤ) : ℝ)| = r := by
      rw [hr, Int.cast_add, sub_add_cancel_left, abs_neg]
    have h4 : √r ^ (2 * (A + 2)) = r ^ (A + 2) := by
      rw [pow_mul, Real.sq_sqrt hr0]
    rw [h3, h4] at h2
    have h5 : C₀ * r ^ (A + 2) ≤ C * (R + r) ^ (A + 2) :=
      (mul_le_mul_of_nonneg_right hC1 (pow_nonneg hr0 _)).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr0 (by linarith) _) hC0)
    have h6 := measure_abs_ge_le (t := c * (R + r))
      ((measurable_flat K p m n y).sub (measurable_flat K p m n (y + j))) (mul_pos hc hRr)
      (h2.trans (ENNReal.ofReal_le_ofReal h5))
    rw [← hr]
    refine h6.trans (ENNReal.ofReal_le_ofReal ?_)
    have h7 : C * (R + r) ^ (A + 2) / (c * (R + r)) ^ (2 * (A + 2)) = D / (R + r) ^ (A + 2) := by
      have h8 : (R + r) ^ (A + 2) ≠ 0 := (pow_pos hRr _).ne'
      rw [hD, mul_pow, two_mul (A + 2), pow_add (R + r) (A + 2) (A + 2), div_div, ← mul_assoc,
        mul_div_mul_right _ _ h8]
    have h8 : (R : ℝ) ^ A * (1 + r) ^ 2 ≤ (R + r) ^ (A + 2) := by
      rw [pow_add (R + r) A 2]
      exact mul_le_mul (pow_le_pow_left₀ hR0.le (by linarith) A)
        (pow_le_pow_left₀ (by linarith) (by linarith) 2) (by positivity) (pow_nonneg hRr.le A)
    rw [h7, div_mul_div_comm, mul_one]
    exact div_le_div_of_nonneg_left hD0 (mul_pos hRA (by positivity)) h8
  -- all places
  have h2 : {ω | ∃ j : ℤ, c * (R + |(j : ℝ)|) ≤ |flat K p ω m n y - flat K p ω m n (y + j)|} =
      ⋃ j : ℤ, {ω | c * (R + |(j : ℝ)|) ≤ |flat K p ω m n y - flat K p ω m n (y + j)|} :=
    Set.setOf_exists _
  have h3 : 0 ≤ D / (R : ℝ) ^ A := div_nonneg hD0 hRA.le
  have h4 : blockLaw {ω | ∃ j : ℤ,
      c * (R + |(j : ℝ)|) ≤ |flat K p ω m n y - flat K p ω m n (y + j)|} ≤
        ENNReal.ofReal (D * σ / (R : ℝ) ^ A) := by
    rw [h2]
    refine (measure_iUnion_le _).trans ((ENNReal.tsum_le_tsum h1).trans (le_of_eq ?_))
    have h4 : Summable fun j : ℤ ↦ D / (R : ℝ) ^ A * (1 / (1 + |(j : ℝ)|) ^ 2) :=
      summable_inv_sq.mul_left _
    have h5 : ∀ j : ℤ, 0 ≤ D / (R : ℝ) ^ A * (1 / (1 + |(j : ℝ)|) ^ 2) :=
      fun j ↦ mul_nonneg h3 (by positivity)
    rw [← ENNReal.ofReal_tsum_of_nonneg h5 h4, tsum_mul_left, ← hσ, div_mul_eq_mul_div]
  exact ENNReal.toReal_le_of_le_ofReal (div_nonneg (mul_nonneg hD0 hσ0) hRA.le) h4

/-! ### The first units of time -/

/-- An exponentially small number is smaller than every power. -/
theorem exp_neg_le_div_pow {c x : ℝ} (hc : 0 < c) (hx : 0 < x) (A : ℕ) :
    Real.exp (-(c * x)) ≤ A.factorial / c ^ A / x ^ A := by
  have h1 := Real.pow_div_factorial_le_exp _ (mul_pos hc hx).le A
  have h2 : 0 < (A.factorial : ℝ) := Nat.cast_pos.2 A.factorial_pos
  have h3 : 0 < (c * x) ^ A := pow_pos (mul_pos hc hx) A
  rw [Real.exp_neg, div_div, ← mul_pow, ← inv_div]
  exact inv_anti₀ (div_pos h3 h2) h1

/-- If a way through the place at the distance `j` from a cheap place is dear in the beginning, then
it is much cheaper afterwards. -/
theorem way_on_le {w e d R r D D₀ F F₀ G lam c : ℝ} (hR : 0 ≤ R) (hr : 0 ≤ r) (he : 0 ≤ e)
    (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1) (hlam : lam * (2 * w + 3 * e) = e / 4) (hc : c ≤ e / 4)
    (hc' : c ≤ lam * d) (h1 : (w + 2 * e) * R ≤ D) (h2 : d * r - (w + e / 4) * R ≤ D)
    (h3 : D + F ≤ G + e * R) (h4 : G ≤ D₀ + F₀) (h5 : D₀ ≤ (w + e / 2) * R) :
    c * (R + r) ≤ F₀ - F := by
  have k1 := mul_le_mul_of_nonneg_left h1 (sub_nonneg.2 hl1)
  have k2 := mul_le_mul_of_nonneg_left h2 hl0
  have k3 : lam * (2 * w + 3 * e) * R = e / 4 * R := by rw [hlam]
  have k4 := mul_le_mul_of_nonneg_right hc hR
  have k5 := mul_le_mul_of_nonneg_right hc' hr
  have k6 := mul_nonneg (mul_nonneg hl0 he) hR
  linarith

/-- **A best way is cheap from the start,** and so is every way that is hardly dearer. -/
theorem cheapStarts (H : HeightsArePrices K p) (hF : FlatMoments K p) (hp : 0 < p) (hpK : p < K) :
    CheapStarts K p := by
  intro e he A
  obtain ⟨w, hw⟩ : ∃ w, w = speed K p := ⟨_, rfl⟩
  have hw0 : 0 ≤ w := by
    rw [hw]
    exact speed_nonneg hp.le hpK.le
  obtain ⟨d, hd⟩ : ∃ d, d = min (K - p) p := ⟨_, rfl⟩
  have hd0 : 0 < d := by
    rw [hd]
    exact lt_min (sub_pos.2 hpK) hp
  have hwe : 0 < 2 * w + 3 * e := by linarith
  obtain ⟨lam, hlam⟩ : ∃ lam, lam = e / 4 / (2 * w + 3 * e) := ⟨_, rfl⟩
  have hl0 : 0 < lam := by
    rw [hlam]
    positivity
  have hl1 : lam ≤ 1 := by
    rw [hlam]
    exact (div_le_one hwe).2 (by linarith)
  have hl2 : lam * (2 * w + 3 * e) = e / 4 := by
    rw [hlam]
    exact div_mul_cancel₀ _ hwe.ne'
  obtain ⟨c, hc⟩ : ∃ c, c = min (e / 4) (lam * d) := ⟨_, rfl⟩
  have hc0 : 0 < c := by
    rw [hc]
    exact lt_min (by linarith) (mul_pos hl0 hd0)
  have hc1 : c ≤ e / 4 := by
    rw [hc]
    exact min_le_left _ _
  have hc2 : c ≤ lam * d := by
    rw [hc]
    exact min_le_right _ _
  obtain ⟨t, ht⟩ : ∃ t, t = min (e / 4) 1 := ⟨_, rfl⟩
  have ht0 : 0 < t := by
    rw [ht]
    exact lt_min (by linarith) one_pos
  have ht1 : t ≤ e / 4 := by
    rw [ht]
    exact min_le_left _ _
  have ht2 : t ≤ 1 := by
    rw [ht]
    exact min_le_right _ _
  obtain ⟨N, h1⟩ := H.exists_cheap_place hp hpK (e := e / 4) (by linarith)
  obtain ⟨C, hC, h2⟩ := hF.exists_union_le hc0 A
  obtain ⟨C', hC'⟩ : ∃ C' : ℝ, C' = 2 * (A.factorial / (1 / 4 * t ^ 2) ^ A) := ⟨_, rfl⟩
  have hC'0 : 0 ≤ C' := by
    rw [hC']
    positivity
  refine ⟨(N : ℝ) ^ A + C' + C, fun R hR m n x ↦ ?_⟩
  have hR1 : (1 : ℝ) ≤ R := Nat.one_le_cast.2 hR
  have hR0 : (0 : ℝ) < R := one_pos.trans_le hR1
  have hRA : 0 < (R : ℝ) ^ A := pow_pos hR0 A
  have hNA : 0 ≤ (N : ℝ) ^ A := pow_nonneg (Nat.cast_nonneg N) A
  rcases lt_or_ge R N with hRN | hRN
  · -- short times
    refine measureReal_le_one.trans ((one_le_div hRA).2 ?_)
    have h3 : (R : ℝ) ^ A ≤ (N : ℝ) ^ A := pow_le_pow_left₀ hR0.le (Nat.cast_le.2 hRN.le) A
    linarith
  obtain ⟨y, hy⟩ := h1 R hR hRN
  rw [← hw] at hy ⊢
  -- the cheap place is really cheap
  obtain ⟨M, hM⟩ : ∃ M, M = ∫ ω, price (K - p) p Set.univ ω 0 R 0 y ∂blockLaw := ⟨_, rfl⟩
  have h3 := H.price_tail_shift hp.le hpK.le hR m x y (mul_pos ht0 hR0).le
    (mul_le_of_le_one_left hR0.le ht2)
  have h4 : 1 / 4 * (t * R) ^ 2 / (R : ℝ) = 1 / 4 * t ^ 2 * R := by
    rw [div_eq_iff hR0.ne']
    ring
  have h5 := exp_neg_le_div_pow (c := 1 / 4 * t ^ 2) (by positivity) hR0 A
  have h6 := min_mul_abs_le_integral hp.le hpK.le R y
  rw [← hM] at h3 h6 hy
  rw [← hd] at h6
  rw [h4] at h3
  have h7 : blockLaw.real {ω | t * R ≤ |price (K - p) p Set.univ ω m R x (x + y) - M|} ≤
      C' / (R : ℝ) ^ A := by
    refine h3.trans ((mul_le_mul_of_nonneg_left h5 zero_le_two).trans (le_of_eq ?_))
    rw [hC', mul_div_assoc]
  have h8 := h2 R hR (m + R) n (x + y)
  -- one of two rare things happens
  refine (measureReal_mono (s₂ := {ω | t * R ≤ |price (K - p) p Set.univ ω m R x (x + y) - M|} ∪
    {ω | ∃ j : ℤ, c * (R + |(j : ℝ)|) ≤
      |flat K p ω (m + R) n (x + y) - flat K p ω (m + R) n (x + y + j)|}) ?_).trans
        ((measureReal_union_le _ _).trans ((add_le_add h7 h8).trans ?_))
  · rintro ω ⟨z, hz1, hz2⟩
    rcases le_or_gt (t * R) |price (K - p) p Set.univ ω m R x (x + y) - M| with h9 | h9
    · exact Or.inl h9
    refine Or.inr ⟨z - (x + y), ?_⟩
    have h10 := (abs_lt.1 h9).2
    have h11 := mul_le_mul_of_nonneg_right ht1 hR0.le
    have h12 := flat_le_add hp.le hpK.le ω m R n x (x + y)
    have h13 := (min_mul_le_toll (K - p) p x z).trans
      (toll_le_price (sub_nonneg.2 hpK.le) hp.le (A := Set.univ)
        (fun _ ↦ ⟨0, Set.mem_univ _⟩) ω m R x z)
    rw [← hd] at h13
    obtain ⟨r, hr⟩ : ∃ r, r = |((z - (x + y) : ℤ) : ℝ)| := ⟨_, rfl⟩
    have hr0 : 0 ≤ r := by
      rw [hr]
      exact abs_nonneg _
    have h14 : r ≤ |(z : ℝ) - x| + |(y : ℝ)| := by
      have h15 : ((z - (x + y) : ℤ) : ℝ) = (z - x) - y := by
        push_cast
        ring
      rw [hr, h15, sub_eq_add_neg ((z : ℝ) - x) y, ← abs_neg (y : ℝ)]
      exact abs_add_le _ _
    have h15 := mul_le_mul_of_nonneg_left h14 hd0.le
    rw [mul_add] at h15
    rw [add_sub_cancel, ← hr]
    exact (way_on_le hR0.le hr0 he.le hl0.le hl1 hl2 hc1 hc2 hz1 (by linarith) hz2 h12
      (by linarith)).trans (le_abs_self _)
  · rw [← add_div]
    exact div_le_div_of_nonneg_right (by linarith) hRA.le

/-- **A best way doesn't go far.** -/
theorem CheapStarts.shortWays (h : CheapStarts K p) (hp : 0 < p) (hpK : p < K) :
    ShortWays K p := by
  obtain ⟨d, hd⟩ : ∃ d, d = min (K - p) p := ⟨_, rfl⟩
  have hd0 : 0 < d := by
    rw [hd]
    exact lt_min (sub_pos.2 hpK) hp
  have hw0 : 0 ≤ speed K p := speed_nonneg hp.le hpK.le
  refine ⟨(speed K p + 2 * 1) / d, div_pos (by linarith) hd0, fun A ↦ ?_⟩
  obtain ⟨C, hC⟩ := h 1 one_pos A
  refine ⟨C, fun R N hR hRN x ↦ (measureReal_mono ?_).trans (hC R hR 0 (N - R) x)⟩
  rintro ω ⟨y, hy1, hy2⟩
  refine ⟨y, ?_, ?_⟩
  · have h1 := (min_mul_le_toll (K - p) p x y).trans
      (toll_le_price (sub_nonneg.2 hpK.le) hp.le (A := Set.univ)
        (fun _ ↦ ⟨0, Set.mem_univ _⟩) ω 0 R x y)
    rw [← hd] at h1
    have h2 := mul_le_mul_of_nonneg_left hy1 hd0.le
    have h3 : d * ((speed K p + 2 * 1) / d * R) = (speed K p + 2 * 1) * R := by
      rw [← mul_assoc, mul_div_cancel₀ _ hd0.ne']
    rw [h3] at h2
    exact h2.trans h1
  · rw [Nat.zero_add, Nat.add_sub_cancel' hRN, hy2]
    have h1 : (0 : ℝ) ≤ 1 * R := mul_nonneg zero_le_one (Nat.cast_nonneg R)
    linarith

end GroupApproximation.KExclusion.Price
