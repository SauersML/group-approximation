/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import KExclusionFlux.KExclusion.Price.Cone
public import KExclusionFlux.KExclusion.Price.Link
public import KExclusionFlux.KExclusion.Price.Moments
public import KExclusionFlux.KExclusion.Price.Tail
public import KExclusionFlux.KExclusion.Tails

/-!
# What the heights say about the prices

Suppose that the heights of K-exclusion are least prices (`HeightsArePrices K p`).  Then what is
known about heights carries over to prices.

* For the straight start with the slope `u` the mean of the least price is `u * x` plus the mean
  rise (`integral_heightAt_line`).
* For the steepest start from the place `z`, which is flat on the left of `z` and has the slope `K`
  on the right, the height at `x` is `p * (x - z)` plus the price of the best way from `z` to `x`
  (`heightAt_steep`).  So the price has the exponential moments of a height
  (`integral_exp_price_le`), and it is close to its mean (`price_tail`).  The mean of the power `k`
  of its distance from the mean is at most a constant times the power `k / 2` of the time
  (`integral_abs_price_sub_pow_le`).
-/

@[expose] public section

set_option autoImplicit false

open Filter MeasureTheory
open scoped Nat Topology

namespace KExclusionFlux.KExclusion.Price

open Growth Growth.Rings

variable {K p u : ℝ} {g : ℤ → ℝ}

/-! ### The least price of a start -/

/-- No way costs less than what the start has at its end. -/
theorem le_term (hg : Admissible K g) (hp : 0 ≤ p) (hpK : p ≤ K) (ω : Blocks) (n : ℕ) (x y : ℤ) :
    g x ≤ g y + p * ((x : ℝ) - y) + price (K - p) p Set.univ ω 0 n y x := by
  have h1 := toll_le_price (sub_nonneg.2 hpK) hp (A := Set.univ)
    (fun _ ↦ ⟨0, Set.mem_univ _⟩) ω 0 n y x
  rcases le_total y x with h | h
  · have h2 : K * (y : ℝ) - g y ≤ K * (x : ℝ) - g x := hg.room h
    have h3 : (K - p) * ((x : ℝ) - y) ≤ toll (K - p) p y x := le_max_left _ _
    linarith
  · have h2 : g x ≤ g y := hg.up h
    have h3 : p * ((y : ℝ) - x) ≤ toll (K - p) p y x := le_max_right _ _
    linarith

theorem bddBelow_terms (hg : Admissible K g) (hp : 0 ≤ p) (hpK : p ≤ K) (ω : Blocks) (n : ℕ)
    (x : ℤ) : BddBelow (Set.range fun y : ℤ ↦
      g y + p * ((x : ℝ) - y) + price (K - p) p Set.univ ω 0 n y x) := by
  refine ⟨g x, ?_⟩
  rintro _ ⟨y, rfl⟩
  exact le_term hg hp hpK ω n x y

theorem heightAt_le (hg : Admissible K g) (hp : 0 ≤ p) (hpK : p ≤ K) (ω : Blocks) (n : ℕ)
    (x y : ℤ) : heightAt K p g ω n x ≤
      g y + p * ((x : ℝ) - y) + price (K - p) p Set.univ ω 0 n y x :=
  ciInf_le (bddBelow_terms hg hp hpK ω n x) y

theorem le_heightAt (hg : Admissible K g) (hp : 0 ≤ p) (hpK : p ≤ K) (ω : Blocks) (n : ℕ)
    (x : ℤ) : g x ≤ heightAt K p g ω n x :=
  le_ciInf fun y ↦ le_term hg hp hpK ω n x y

theorem measurable_heightAt (K p : ℝ) (g : ℤ → ℝ) (n : ℕ) (x : ℤ) :
    Measurable fun ω : Blocks ↦ heightAt K p g ω n x := by
  unfold heightAt
  exact Measurable.iInf fun y ↦ (measurable_price (K - p) p Set.univ 0 n y x).const_add _

theorem integrable_price_univ (hp : 0 ≤ p) (hpK : p ≤ K) (n : ℕ) (x y : ℤ) :
    Integrable (fun ω ↦ price (K - p) p Set.univ ω 0 n x y) blockLaw :=
  integrable_price (z := 0) (sub_nonneg.2 hpK) hp (fun _ _ ↦ Set.mem_univ _) x y

theorem integrable_heightAt (hg : Admissible K g) (hp : 0 ≤ p) (hpK : p ≤ K) (n : ℕ) (x : ℤ) :
    Integrable (fun ω ↦ heightAt K p g ω n x) blockLaw := by
  refine ((integrable_const |g x|).add (integrable_price_univ hp hpK n x x)).mono'
    (measurable_heightAt K p g n x).aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
  have h1 := le_heightAt hg hp hpK ω n x
  have h2 := heightAt_le hg hp hpK ω n x x
  have h3 := price_nonneg (K - p) p Set.univ ω 0 n x x
  rw [sub_self, mul_zero, add_zero] at h2
  rw [Real.norm_eq_abs]
  refine abs_le.2 ⟨?_, ?_⟩
  · have h4 := neg_abs_le (g x)
    change -(|g x| + price (K - p) p Set.univ ω 0 n x x) ≤ heightAt K p g ω n x
    linarith
  · have h4 := le_abs_self (g x)
    change heightAt K p g ω n x ≤ |g x| + price (K - p) p Set.univ ω 0 n x x
    linarith

/-! ### Means and exponential moments -/

theorem HeightsArePrices.tendsto_meanHeight (H : HeightsArePrices K p) (hg : Admissible K g)
    (n : ℕ) (x : ℤ) : Tendsto (fun m : ℕ ↦ meanHeight K (wide m) n x g) atTop
      (𝓝 (∫ ω, heightAt K p g ω n x ∂blockLaw)) := by
  refine H g hg n x (fun r ↦ r) continuous_id ⟨1, 1, fun r ↦ ?_⟩
  rw [one_mul, one_mul]
  have h1 := Real.add_one_le_exp |r|
  linarith

/-- **The mean of the least price for a straight start.** -/
theorem HeightsArePrices.integral_heightAt_line (H : HeightsArePrices K p) (hu : 0 ≤ u)
    (huK : u ≤ K) (n : ℕ) (x : ℤ) :
    ∫ ω, heightAt K p (line u) ω n x ∂blockLaw = u * (x : ℝ) + lineMean K n u :=
  tendsto_nhds_unique (H.tendsto_meanHeight (admissible_line hu huK) n x)
    (tendsto_line hu huK (Nat.cast_nonneg n) x)

theorem HeightsArePrices.integral_exp_heightAt_le (H : HeightsArePrices K p)
    (hg : Admissible K g) (hK : 0 ≤ K) (n : ℕ) (x : ℤ) (θ : ℝ) :
    ∫ ω, Real.exp (θ * heightAt K p g ω n x) ∂blockLaw ≤
      Real.exp (θ * ∫ ω, heightAt K p g ω n x ∂blockLaw + n * (Real.exp θ - 1 - θ)) := by
  have h1 := H g hg n x (fun r ↦ Real.exp (θ * r))
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)) ⟨|θ|, 1, fun r ↦ by
      rw [Real.abs_exp, one_mul, ← abs_mul]
      exact Real.exp_le_exp.2 (le_abs_self _)⟩
  have h2 : Tendsto (fun m : ℕ ↦ Real.exp (θ * meanHeight K (wide m) n x g +
      n * (Real.exp θ - 1 - θ))) atTop (𝓝 (Real.exp (θ * ∫ ω, heightAt K p g ω n x ∂blockLaw +
        n * (Real.exp θ - 1 - θ)))) :=
    (Real.continuous_exp.tendsto _).comp
      (((H.tendsto_meanHeight hg n x).const_mul θ).add_const _)
  exact le_of_tendsto_of_tendsto' h1 h2 fun m ↦
    semi_exp_height_le hg hK (wide m) x (Nat.cast_nonneg n) θ

/-! ### The steepest start -/

/-- The start that is flat on the left of `z` and has the slope `K` on the right of `z`. -/
def steep (K : ℝ) (z : ℤ) : ℤ → ℝ :=
  fun y ↦ max (K * ((y : ℝ) - z)) 0

theorem admissible_steep (hK : 0 ≤ K) (z : ℤ) : Admissible K (steep K z) := by
  constructor
  · intro x y hxy
    have h1 : (x : ℝ) ≤ y := Int.cast_le.2 hxy
    exact max_le_max (mul_le_mul_of_nonneg_left (sub_le_sub_right h1 _) hK) le_rfl
  · intro x y hxy
    have h1 : (x : ℝ) ≤ y := Int.cast_le.2 hxy
    have h2 := mul_le_mul_of_nonneg_left h1 hK
    have h3 : steep K z y ≤ K * (y : ℝ) - K * (x : ℝ) + steep K z x := by
      refine max_le ?_ ?_
      · have h4 : K * ((x : ℝ) - z) ≤ steep K z x := le_max_left _ _
        linarith
      · have h4 : 0 ≤ steep K z x := le_max_right _ _
        linarith
    change K * (x : ℝ) - steep K z x ≤ K * (y : ℝ) - steep K z y
    linarith

/-- **For the steepest start from `z` the height at `x` is the price of the best way from `z` to
`x`,** up to the tilt. -/
theorem heightAt_steep (hp : 0 ≤ p) (hpK : p ≤ K) (ω : Blocks) (n : ℕ) (z x : ℤ) :
    heightAt K p (steep K z) ω n x =
      p * ((x : ℝ) - z) + price (K - p) p Set.univ ω 0 n z x := by
  have hK : 0 ≤ K := hp.trans hpK
  refine le_antisymm ?_ (le_ciInf fun y ↦ ?_)
  · have h1 := heightAt_le (admissible_steep hK z) hp hpK ω n x z
    have h2 : steep K z z = 0 := by
      unfold steep
      rw [sub_self, mul_zero, max_self]
    rwa [h2, zero_add] at h1
  · have h1 := price_le_toll_add (sub_nonneg.2 hpK) hp (A := Set.univ)
      (fun _ ↦ ⟨0, Set.mem_univ _⟩) ω 0 n z y x
    have h2 : toll (K - p) p z y ≤ steep K z y - p * ((y : ℝ) - z) := by
      have h3 : K * ((y : ℝ) - z) ≤ steep K z y := le_max_left _ _
      have h4 : 0 ≤ steep K z y := le_max_right _ _
      refine max_le ?_ ?_
      · linarith
      · linarith
    linarith

/-! ### Prices are close to their means -/

/-- **Exponential moments of a price.** -/
theorem HeightsArePrices.integral_exp_price_le (H : HeightsArePrices K p) (hp : 0 ≤ p)
    (hpK : p ≤ K) (n : ℕ) (z x : ℤ) (θ : ℝ) :
    ∫ ω, Real.exp (θ * price (K - p) p Set.univ ω 0 n z x) ∂blockLaw ≤
      Real.exp (θ * ∫ ω, price (K - p) p Set.univ ω 0 n z x ∂blockLaw +
        n * (Real.exp θ - 1 - θ)) := by
  have hK : 0 ≤ K := hp.trans hpK
  obtain ⟨c, hc⟩ : ∃ c, c = p * ((x : ℝ) - z) := ⟨_, rfl⟩
  have h1 := H.integral_exp_heightAt_le (admissible_steep hK z) hK n x θ
  have e' : ∀ ω, heightAt K p (steep K z) ω n x =
      c + price (K - p) p Set.univ ω 0 n z x := fun ω ↦ by
    rw [hc]
    exact heightAt_steep hp hpK ω n z x
  have e : (fun ω ↦ heightAt K p (steep K z) ω n x) =
      fun ω ↦ c + price (K - p) p Set.univ ω 0 n z x := funext e'
  have h2 : ∫ ω, heightAt K p (steep K z) ω n x ∂blockLaw =
      c + ∫ ω, price (K - p) p Set.univ ω 0 n z x ∂blockLaw := by
    rw [e, integral_add (integrable_const c) (integrable_price_univ hp hpK n z x), integral_const,
      probReal_univ, one_smul]
  have h3 : ∫ ω, Real.exp (θ * heightAt K p (steep K z) ω n x) ∂blockLaw =
      Real.exp (θ * c) * ∫ ω, Real.exp (θ * price (K - p) p Set.univ ω 0 n z x) ∂blockLaw := by
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    change Real.exp (θ * heightAt K p (steep K z) ω n x) =
      Real.exp (θ * c) * Real.exp (θ * price (K - p) p Set.univ ω 0 n z x)
    rw [← Real.exp_add, e' ω, mul_add]
  rw [h2, h3] at h1
  refine le_of_mul_le_mul_left (h1.trans (le_of_eq ?_)) (Real.exp_pos (θ * c))
  rw [← Real.exp_add]
  congr 1
  ring

theorem integrable_exp_price_univ (hp : 0 ≤ p) (hpK : p ≤ K) (n : ℕ) (z x : ℤ) (θ : ℝ) :
    Integrable (fun ω ↦ Real.exp (θ * price (K - p) p Set.univ ω 0 n z x)) blockLaw :=
  integrable_exp_price (z := 0) (sub_nonneg.2 hpK) hp (fun _ _ ↦ Set.mem_univ _) z x θ

/-- **A price is close to its mean.** -/
theorem HeightsArePrices.price_tail (H : HeightsArePrices K p) (hp : 0 ≤ p) (hpK : p ≤ K) {n : ℕ}
    (hn : 1 ≤ n) (z x : ℤ) {s : ℝ} (hs : 0 ≤ s) (hsn : s ≤ n) :
    blockLaw.real {ω | s ≤ |price (K - p) p Set.univ ω 0 n z x -
        ∫ ω', price (K - p) p Set.univ ω' 0 n z x ∂blockLaw|} ≤
      2 * Real.exp (-(1 / 4 * s ^ 2 / n)) :=
  measureReal_abs_ge_le (Nat.cast_pos.2 hn) (integrable_exp_price_univ hp hpK n z x)
    (fun θ _ ↦ H.integral_exp_price_le hp hpK n z x θ) hs hsn

/-- **All moments of the distance of a price from its mean.** -/
theorem HeightsArePrices.integral_abs_price_sub_pow_le (H : HeightsArePrices K p) (hp : 0 ≤ p)
    (hpK : p ≤ K) {n : ℕ} (hn : 1 ≤ n) (z x : ℤ) (k : ℕ) :
    ∫ ω, |price (K - p) p Set.univ ω 0 n z x -
        ∫ ω', price (K - p) p Set.univ ω' 0 n z x ∂blockLaw| ^ k ∂blockLaw ≤
      2 * Real.exp 1 * (k ! : ℝ) * Real.sqrt n ^ k :=
  integral_abs_sub_pow_le (Nat.one_le_cast.2 hn) (integrable_exp_price_univ hp hpK n z x)
    (fun θ _ ↦ H.integral_exp_price_le hp hpK n z x θ) k

theorem integrable_abs_price_sub_pow (hp : 0 ≤ p) (hpK : p ≤ K) (n : ℕ) (z x : ℤ) (c : ℝ)
    (k : ℕ) : Integrable (fun ω ↦ |price (K - p) p Set.univ ω 0 n z x - c| ^ k) blockLaw := by
  have h1 : MemLp (fun ω ↦ price (K - p) p Set.univ ω 0 n z x) (k : ENNReal) blockLaw :=
    memLp_price (z := 0) (sub_nonneg.2 hpK) hp (fun _ _ ↦ Set.mem_univ _) z x
      (ENNReal.natCast_ne_top k)
  exact (h1.sub (memLp_const c)).integrable_norm_pow'

end KExclusionFlux.KExclusion.Price
