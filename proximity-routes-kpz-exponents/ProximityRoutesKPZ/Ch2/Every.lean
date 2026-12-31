/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ProximityRoutesKPZ.Ch2.Lower
public import ProximityRoutesKPZ.Ch2.Upper

/-!
# Chapter 2, §2: every exponent

`E exp (λ |T_l - l| / Q_l) ≤ C (λ)` for `l` comparable to `L`.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Set Metric Filter Real
open scoped ENNReal Topology

namespace ProximityRoutesKPZ
namespace Ch2

universe u

/-- **Every exponent.** For lengths comparable to `L` (between `κ L` and `M L`), the deviation of the cost of a segment from
its length has exponential moments of all orders on the scale `Q_l`. -/
theorem exists_every (E : Set ℂ → ℂ → ℂ → Prop) (hE : IsNetworkRule E) (α : ℝ) (hα : 0 < α)
    (hα3 : α ≤ 1 / 3) (μ : ℝ) (hμ : 1 ≤ μ) :
    ∀ lam κ M : ℝ, 0 ≤ lam → 0 < κ → 0 ≤ M → ∃ C η L0 : ℝ, 0 < C ∧ 0 < η ∧ 1 ≤ L0 ∧
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (ω : Ω → Set ℂ), IsPoissonProcess P ω → ∀ L A : ℝ, Setting E μ P ω α L A → L0 ≤ L →
          A ≤ η * L → ∀ (x e : ℂ), ‖e‖ = 1 → ∀ l : ℝ, κ * L ≤ l → l ≤ M * L →
            ∫⁻ a, ENNReal.ofReal (exp (lam * |cst E μ (ω a) x (x + e * (l : ℂ)) - l|
              / Qs α L A l)) ∂P ≤ ENNReal.ofReal C := by
  obtain ⟨θ1, C1, B, hθ1, hC1, hB, hlow⟩ := exists_lower.{u} E hE α hα hα3 μ hμ
  obtain ⟨θ2, C2, hθ2, hC2, hup⟩ := exists_upper.{u} E hE α hα hα3
  have hB0 : 0 < B := one_pos.trans_le hB
  intro lam κ M hlam hκ hM
  set θ : ℝ := min θ1 θ2 with hθ
  have hθ0 : 0 < θ := lt_min hθ1 hθ2
  set k : ℕ := ⌈(lam / θ) ^ α⁻¹⌉₊ + ⌈B * M⌉₊ + 1 with hk
  have hk1 : 1 ≤ k := Nat.succ_le_succ (Nat.zero_le _)
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
  have hk1' : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have hkBM : B * M ≤ k := by
    refine (Nat.le_ceil _).trans ?_
    rw [hk]; push_cast
    linarith [Nat.cast_nonneg (α := ℝ) ⌈(lam / θ) ^ α⁻¹⌉₊]
  have hka : lam ≤ θ * (k : ℝ) ^ α := by
    have h1 : (lam / θ) ^ α⁻¹ ≤ k := by
      refine (Nat.le_ceil _).trans ?_
      rw [hk]; push_cast
      linarith [Nat.cast_nonneg (α := ℝ) ⌈B * M⌉₊]
    have h2 := rpow_le_rpow (rpow_nonneg (div_nonneg hlam hθ0.le) _) h1 hα.le
    rw [rpow_inv_rpow (div_nonneg hlam hθ0.le) hα.ne', div_le_iff₀ hθ0] at h2
    linarith
  set σ : ℝ := κ / k with hσ
  have hσ0 : 0 < σ := div_pos hκ hk0
  set η : ℝ := σ ^ (1 - α) / 1000000 with hη
  set S : ℝ := max 1000000 ((k : ℝ) ^ (α / 2)⁻¹) with hS
  refine ⟨C1 ^ k + C2 ^ k, η, max 1 (S / σ), by positivity, by positivity, le_max_left _ _,
    fun Ω _ P _ ω hω L A hSet hL hA x e he l hl1 hl2 => ?_⟩
  have hL1 : 1 ≤ L := (le_max_left _ _).trans hL
  have hL0 : 0 < L := one_pos.trans_le hL1
  have hA0 : 0 < A := (rpow_pos_of_pos hL0 _).trans_le hSet.rpow_le
  set s : ℝ := l / k with hs
  have hks : (k : ℝ) * s = l := by rw [hs]; field_simp
  have hsσ : σ * L ≤ s := by
    rw [hσ, hs, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right hl1 hk0.le
  have hSs : S ≤ s := by
    refine le_trans ?_ hsσ
    have := (le_max_right 1 (S / σ)).trans hL
    rw [div_le_iff₀ hσ0] at this
    linarith
  have hs6 : 1000000 ≤ s := (le_max_left _ _).trans hSs
  have hs0 : 0 < s := by linarith
  have hQs : Qs α L A s ≤ s / 1000000 := by
    set t : ℝ := s / L with ht
    have ht0 : 0 < t := div_pos hs0 hL0
    have hσt : σ ≤ t := by rw [ht, le_div_iff₀ hL0]; exact hsσ
    have h1 : t ^ α * σ ^ (1 - α) ≤ t := by
      have h2 := rpow_le_rpow hσ0.le hσt (show 0 ≤ 1 - α by linarith)
      have h3 := mul_le_mul_of_nonneg_left h2 (rpow_nonneg ht0.le α)
      rwa [← rpow_add ht0, add_sub_cancel, rpow_one] at h3
    unfold Qs
    rw [← ht]
    have h4 := mul_le_mul_of_nonneg_left hA (rpow_nonneg ht0.le α)
    have h5 := mul_le_mul_of_nonneg_right h1 hL0.le
    have e1 : t * L = s := by rw [ht]; field_simp
    have e2 : t ^ α * (η * L) = t ^ α * σ ^ (1 - α) * L / 1000000 := by rw [hη]; ring
    linarith
  have hsL : B * s ≤ L := by
    have h1 : B * l ≤ k * L := by
      have h2 := mul_le_mul_of_nonneg_left hl2 hB0.le
      have h3 := mul_le_mul_of_nonneg_right hkBM hL0.le
      linarith
    rw [hs, ← mul_div_assoc, div_le_iff₀ hk0]
    linarith
  have hsL' : s ≤ L := (le_mul_of_one_le_left hs0.le hB).trans hsL
  have hks' : (k : ℝ) ≤ s ^ (α / 2) := by
    have h1 : (k : ℝ) ^ (α / 2)⁻¹ ≤ s := (le_max_right _ _).trans hSs
    have h2 := rpow_le_rpow (rpow_nonneg hk0.le _) h1 (show 0 ≤ α / 2 by positivity)
    rwa [rpow_inv_rpow hk0.le (by positivity)] at h2
  have h1 := hlow Ω P ω hω L A hSet x e he s k hs6 hQs hsL hk1
  have h2 := hup Ω P ω hω μ hμ L A hSet x e he s k (by linarith) hsL' hk1 hks'
  rw [hks] at h1 h2
  set Q : ℝ := Qs α L A l with hQ
  set q : ℝ := Qs α L A s with hq
  have hq0 : 0 < q := Qs_pos hL0 hA0 hs0
  have hQq : Q = (k : ℝ) ^ α * q := by rw [hQ, ← hks, Qs_mul hL0 hk0.le hs0.le, ← hq]
  have hka0 : (0 : ℝ) < (k : ℝ) ^ α := rpow_pos_of_pos hk0 _
  have hQ0 : 0 < Q := by rw [hQq]; positivity
  have hrate : ∀ th : ℝ, θ ≤ th → lam / Q ≤ th / q := by
    intro th hth
    rw [div_le_div_iff₀ hQ0 hq0, hQq]
    have h3 := hka.trans (mul_le_mul_of_nonneg_right hth hka0.le)
    have h4 := mul_le_mul_of_nonneg_right h3 hq0.le
    linarith
  have key : ∀ a, ENNReal.ofReal (exp (lam * |cst E μ (ω a) x (x + e * (l : ℂ)) - l| / Q))
      ≤ ENNReal.ofReal (exp (θ1 * max (l - cst E μ (ω a) x (x + e * (l : ℂ))) 0 / q))
        + ENNReal.ofReal (exp (θ2 * max (cst E μ (ω a) x (x + e * (l : ℂ)) - l) 0 / q)) := by
    intro a
    set T : ℝ := cst E μ (ω a) x (x + e * (l : ℂ)) with hT
    have step : ∀ th y : ℝ, θ ≤ th → 0 ≤ y → lam * y / Q ≤ th * y / q := by
      intro th y hth hy
      have := mul_le_mul_of_nonneg_right (hrate th hth) hy
      rwa [div_mul_eq_mul_div, div_mul_eq_mul_div] at this
    rcases le_total T l with h | h
    · refine le_trans (ENNReal.ofReal_le_ofReal (exp_le_exp.2 ?_)) le_self_add
      rw [abs_of_nonpos (by linarith), neg_sub, max_eq_left (by linarith : 0 ≤ l - T)]
      exact step θ1 _ (min_le_left _ _) (by linarith)
    · refine le_trans (ENNReal.ofReal_le_ofReal (exp_le_exp.2 ?_)) le_add_self
      rw [abs_of_nonneg (by linarith), max_eq_left (by linarith : 0 ≤ T - l)]
      exact step θ2 _ (min_le_right _ _) (by linarith)
  refine (lintegral_mono key).trans ?_
  have hm : Measurable fun a => ENNReal.ofReal
      (exp (θ1 * max (l - cst E μ (ω a) x (x + e * (l : ℂ))) 0 / q)) :=
    ENNReal.measurable_ofReal.comp (measurable_exp.comp
      ((((measurable_cst hω hE μ x _).const_sub l).max measurable_const).const_mul θ1
        |>.div_const q))
  rw [lintegral_add_left hm, ENNReal.ofReal_add (by positivity) (by positivity)]
  exact add_le_add h1 h2

end Ch2
end ProximityRoutesKPZ
