/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LocallyIndicableNonsofic.Recover
public import LocallyIndicableNonsofic.Reciprocity
public import LocallyIndicableNonsofic.Energy
public import LocallyIndicableNonsofic.Hide
public import LocallyIndicableNonsofic.Lamps.Late
public import LocallyIndicableNonsofic.Lamps.Control
public import LocallyIndicableNonsofic.Lamps.Reflection
public import LocallyIndicableNonsofic.Hotel.Notice
public import LocallyIndicableNonsofic.CovSet
public import LocallyIndicableNonsofic.PickSide
public import LocallyIndicableNonsofic.Hotel.Fill
public import LocallyIndicableNonsofic.Hotel.View
public import LocallyIndicableNonsofic.Hotel.AvgLin
public import LocallyIndicableNonsofic.Hotel.Approx
public import LocallyIndicableNonsofic.Hotel.Fade
public import Mathlib

/-!
# Small tools for the end of the proof

* `exists_power`, `exists_quality`: the choice of the power of an average, and of the quality of a model;
* `half_eq`: `(1 + g) / 2` in the group algebra is an average of group elements;
* `lnorm_act_avg_le`: averages do not lengthen lists;
* `near_close`: two approximations of the same element are close to each other.
-/

@[expose] public section

open Filter Matrix
open scoped Matrix ComplexOrder InnerProductSpace

namespace LocallyIndicableNonsofic.Hotel

noncomputable section

variable {G : Type} [Group G]

/-- The number `q`, once `n` and the constant `c` are known. -/
theorem exists_power (m a : ℝ) (ha : 0 ≤ a) : ∃ q : ℕ, a * √(m / (2 * q + 1)) ≤ 1 := by
  obtain ⟨q, hq⟩ := exists_nat_gt (m * (a + 1) ^ 2)
  refine ⟨q, ?_⟩
  have h1 : 0 < a + 1 := by linarith
  have h2 : √(m / (2 * q + 1)) ≤ (a + 1)⁻¹ := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    rw [inv_pow, div_le_iff₀ (by positivity), ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
    have h3 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
    linarith
  calc a * √(m / (2 * q + 1)) ≤ a * (a + 1)⁻¹ := mul_le_mul_of_nonneg_left h2 ha
    _ ≤ (a + 1) * (a + 1)⁻¹ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = 1 := mul_inv_cancel₀ h1.ne'

/-- The model can be so good that its errors do not matter. -/
theorem exists_quality {C δ : ℝ} (hC : 0 ≤ C) (hδ : 0 < δ) (hδ1 : δ ≤ 1) {n : ℕ} (s : ℕ) (hn : 1 ≤ n * δ) :
    ∃ α ε : ℝ, 0 < α ∧ 0 < ε ∧ ε ≤ δ ∧ C * α + ε ≤ δ ∧
      100 * ε / (n * δ) + 2 * (450 + 5 * s) * ε ^ 2 ≤ α ^ 2 := by
  have hC1 : 0 < 2 * (C + 1) := by linarith
  obtain ⟨α, hα⟩ : ∃ α, α = δ / (2 * (C + 1)) := ⟨_, rfl⟩
  have hα0 : 0 < α := by rw [hα]; exact div_pos hδ hC1
  have hα1 : α * (2 * (C + 1)) = δ := by rw [hα]; exact div_mul_cancel₀ δ hC1.ne'
  have hs : (0 : ℝ) < 100 + 2 * (450 + 5 * s) := by positivity
  obtain ⟨ε, he⟩ : ∃ ε, ε = min (δ / 2) (α ^ 2 / (100 + 2 * (450 + 5 * s))) := ⟨_, rfl⟩
  have h1 : 0 < ε := by rw [he]; exact lt_min (half_pos hδ) (div_pos (pow_pos hα0 2) hs)
  have h2 : ε ≤ δ / 2 := by rw [he]; exact min_le_left _ _
  have h3 : ε * (100 + 2 * (450 + 5 * s)) ≤ α ^ 2 := by
    rw [← le_div_iff₀ hs, he]; exact min_le_right _ _
  refine ⟨α, ε, hα0, h1, by linarith, by nlinarith, ?_⟩
  have h4 : 100 * ε / (n * δ) ≤ 100 * ε := div_le_self (by linarith) hn
  have h5 : ε ^ 2 ≤ ε := by
    rw [sq]
    exact mul_le_of_le_one_left h1.le (by linarith)
  have h6 : 2 * (450 + 5 * (s : ℝ)) * ε ^ 2 ≤ 2 * (450 + 5 * s) * ε := mul_le_mul_of_nonneg_left h5 (by positivity)
  linarith

theorem half_eq (g : G) : (1 / 2 : ℝ) • (1 + gl g) = uavg fun b : Bool => gl (if b = true then (1 : G) else g) := by
  rw [uavg, Fintype.card_bool, Fintype.sum_bool, ite_eq_left rfl, ite_eq_right Bool.false_ne_true, gl_one, Nat.cast_ofNat,
    one_div]

theorem sq_le_sq_add {a b B δ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hδ : 0 ≤ δ) (h : a ≤ b + δ) (hB : a ≤ B) :
    a ^ 2 ≤ b ^ 2 + 2 * B * δ := by
  have h0 : 0 ≤ B := ha.trans hB
  have h1 : 0 ≤ B * δ := mul_nonneg h0 hδ
  rcases le_total a b with h2 | h2
  · nlinarith [mul_self_le_mul_self ha h2]
  · have h3 : (a - b) * (a + b) ≤ δ * (2 * B) :=
      mul_le_mul (by linarith) (by linarith) (by linarith) hδ
    nlinarith

/-- Averages do not lengthen lists. -/
theorem lnorm_act_avg_le {d : ℕ} (φ : G → UMat d) {ι : Type} [Fintype ι] (Z : ι → Mat d) {a : MonoidAlgebra ℝ G}
    (h : IsAvg a) : lnorm (act φ Z a) ≤ lnorm Z := by
  obtain ⟨h1, h2⟩ := h.convex
  rw [MonoidAlgebra.lift_apply] at h2
  have h3 : ∑ g ∈ a.coeff.support, a.coeff g = 1 := by simpa [Finsupp.sum] using h2
  have h4 : wt a = 1 := by
    rw [wt, ← h3]
    exact Finset.sum_congr rfl fun g _ => abs_of_nonneg (h1 g)
  have h5 := lnorm_act_le_wt φ Z a
  rwa [h4, one_mul] at h5

theorem energy_le_of_lnorm {d : ℕ} {σ ι : Type} [Fintype σ] [Fintype ι] (u : σ → UMat d) {Z : ι → Mat d}
    (hZ : lnorm Z ≤ 1) : energy u Z ≤ 2 * Fintype.card σ := by
  have h0 : energy u (0 : ι → Mat d) = 0 := by
    have h1 := esq_rsmul u 0 (0 : ι → Mat d)
    rw [smul_zero, zero_pow two_ne_zero, zero_mul] at h1
    rw [energy, h1, Real.sqrt_zero]
  have h2 := energy_le_add u Z 0
  rw [h0, sub_zero, zero_add] at h2
  have h3 : 2 * (Fintype.card σ : ℝ) * lnorm Z ≤ 2 * Fintype.card σ * 1 :=
    mul_le_mul_of_nonneg_left hZ (by positivity)
  linarith

/-- Two approximations of the same element are close to each other. -/
theorem near_close {u v : ∀ M : Model G, UMat M.1} {g : G} (hu : Near u g) (hv : Near v g) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ M in late G, mnorm ((u M : Mat M.1) - (v M : Mat M.1)) ≤ ε := by
  filter_upwards [hu _ (half_pos hε), hv _ (half_pos hε)] with M h1 h2
  rw [mnorm_sub_rev] at h2
  linarith [mnorm_sub_le (u M : Mat M.1) (M.2 g : Mat M.1) (v M : Mat M.1)]

end

end LocallyIndicableNonsofic.Hotel
