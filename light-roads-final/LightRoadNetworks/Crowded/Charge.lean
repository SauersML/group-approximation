/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import LightRoadNetworks.Report
/-!
# Paying at many scales

Finitely many functions `f x` with values in `[0, 1]` live on a set `E` of finite measure. Each belongs to a class, an
integer. In one class they overlap at most `m` times. Suppose that for each `x` the functions of all classes that are higher
by at least `b` take away at most half of the integral of `f x`. Then the integrals of all `f x` add up to at most
`2 * m * b` times the measure of `E`.

For one residue class modulo `b` let the classes pay one after the other, from the highest to the lowest, each from what the
higher ones have left.
-/

@[expose] public section

open MeasureTheory

namespace LightRoadNetworks

#report in /-- For numbers in `[0, 1]`: each one times what the later ones leave, added up, is at most `1`. -/
theorem sum_mul_one_sub_le_one (s : Finset ℤ) (F : ℤ → ℝ) (h0 : ∀ j ∈ s, 0 ≤ F j) (h1 : ∀ j ∈ s, F j ≤ 1) :
    ∑ j ∈ s, F j * (1 - ∑ i ∈ s with j < i, F i) ≤ 1 := by
  have key : 0 ≤ ∏ j ∈ s, (1 - F j) ∧ ∏ j ∈ s, (1 - F j) ≤ 1 ∧ 1 - ∑ j ∈ s, F j ≤ ∏ j ∈ s, (1 - F j) ∧
      ∑ j ∈ s, F j * (1 - ∑ i ∈ s with j < i, F i) ≤ 1 - ∏ j ∈ s, (1 - F j) := by
    induction s using Finset.induction_on_min with
    | empty => simp
    | insert a s hs ih =>
      have ha : a ∉ s := fun h ↦ lt_irrefl a (hs a h)
      obtain ⟨g1, g2, g3, g4⟩ := ih (fun j hj ↦ h0 j (Finset.mem_insert_of_mem hj))
        (fun j hj ↦ h1 j (Finset.mem_insert_of_mem hj))
      have ha0 := h0 a (Finset.mem_insert_self a s)
      have ha1 := h1 a (Finset.mem_insert_self a s)
      have h2 : (insert a s).filter (fun i ↦ a < i) = s := by
        ext i
        rw [Finset.mem_filter, Finset.mem_insert]
        constructor
        · rintro ⟨h | h, h3⟩
          · rw [h] at h3
            exact absurd h3 (lt_irrefl a)
          · exact h
        · exact fun h ↦ ⟨Or.inr h, hs i h⟩
      have h3 : ∀ j ∈ s, (insert a s).filter (fun i ↦ j < i) = s.filter fun i ↦ j < i := by
        intro j hj
        rw [Finset.filter_insert, ite_eq_right (not_lt.2 (hs j hj).le)]
      have h5 : ∑ j ∈ s, F j * (1 - ∑ i ∈ insert a s with j < i, F i) =
          ∑ j ∈ s, F j * (1 - ∑ i ∈ s with j < i, F i) := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [h3 j hj]
      have h6 : F a * ∏ j ∈ s, (1 - F j) ≤ F a := mul_le_of_le_one_right ha0 g2
      have h7 : 0 ≤ F a * ∏ j ∈ s, (1 - F j) := mul_nonneg ha0 g1
      have h9 : F a * ∏ j ∈ s, (1 - F j) ≤ ∏ j ∈ s, (1 - F j) := mul_le_of_le_one_left g1 ha1
      have h8 : (1 - F a) * ∏ j ∈ s, (1 - F j) = ∏ j ∈ s, (1 - F j) - F a * ∏ j ∈ s, (1 - F j) := by ring
      have h4 := mul_le_mul_of_nonneg_left g3 ha0
      rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.sum_insert ha, h2, h5, h8]
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  linarith [key.1, key.2.2.2]

variable {X β : Type*} [MeasurableSpace X]

#report in open Classical in
/-- **Paying at many scales.** -/
theorem sum_integral_le {μ : Measure X} [IsFiniteMeasure μ] (Q : Finset β) (cl : β → ℤ) (f : β → X → ℝ)
    (hf : ∀ x ∈ Q, Measurable (f x)) (h0 : ∀ x ∈ Q, ∀ z, 0 ≤ f x z) (h1 : ∀ x ∈ Q, ∀ z, f x z ≤ 1) {E : Set X}
    (hE : MeasurableSet E) (hfE : ∀ x ∈ Q, ∀ z, z ∉ E → f x z = 0) {m : ℕ} (hm : 1 ≤ m)
    (hover : ∀ j z, ∑ x ∈ Q with cl x = j, f x z ≤ m) {b : ℕ} (hb : 1 ≤ b)
    (hhigh : ∀ x ∈ Q, ∑ y ∈ Q with cl x + b ≤ cl y, ∫ z, f x z * f y z ∂μ ≤ m * (1 / 2) * ∫ z, f x z ∂μ) :
    ∑ x ∈ Q, ∫ z, f x z ∂μ ≤ 2 * m * b * μ.real E := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hb0 : (0 : ℤ) < b := by exact_mod_cast hb
  -- bounded measurable functions are integrable
  have hint1 : ∀ x ∈ Q, Integrable (f x) μ := fun x hx ↦
    Integrable.of_bound (hf x hx).aestronglyMeasurable 1 (Filter.Eventually.of_forall fun z ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (h0 x hx z)]
      exact h1 x hx z)
  have hint2 : ∀ x ∈ Q, ∀ y ∈ Q, Integrable (fun z ↦ f x z * f y z) μ := fun x hx y hy ↦
    Integrable.of_bound ((hf x hx).mul (hf y hy)).aestronglyMeasurable 1 (Filter.Eventually.of_forall fun z ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (h0 x hx z) (h0 y hy z))]
      exact (mul_le_mul (h1 x hx z) (h1 y hy z) (h0 y hy z) zero_le_one).trans (le_of_eq (one_mul 1)))
  -- one residue class
  have hres : ∀ r : ℤ, ∑ x ∈ Q with cl x % b = r, ∫ z, f x z ∂μ ≤ 2 * m * μ.real E := by
    intro r
    let R := Q.filter fun x ↦ cl x % b = r
    have hRQ : ∀ x ∈ R, x ∈ Q := fun x hx ↦ (Finset.mem_filter.1 hx).1
    -- the inequality at each point
    have hpt : ∀ z, ∑ x ∈ R, f x z * (m - ∑ y ∈ Q with cl x + b ≤ cl y, f y z) ≤ E.indicator (fun _ ↦ (m : ℝ) * m) z := by
      intro z
      by_cases hz : z ∈ E
      · rw [Set.indicator_of_mem hz]
        let F : ℤ → ℝ := fun j ↦ (m : ℝ)⁻¹ * ∑ x ∈ R with cl x = j, f x z
        have hF0 : ∀ j ∈ R.image cl, 0 ≤ F j := fun j _ ↦
          mul_nonneg (inv_nonneg.2 hm0.le) (Finset.sum_nonneg fun x hx ↦ h0 x (hRQ x (Finset.mem_filter.1 hx).1) z)
        have hF1 : ∀ j ∈ R.image cl, F j ≤ 1 := by
          intro j _
          have h2 : ∑ x ∈ R with cl x = j, f x z ≤ m := by
            refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ fun x hx _ ↦ ?_) (hover j z)
            · intro x hx
              obtain ⟨h3, h4⟩ := Finset.mem_filter.1 hx
              exact Finset.mem_filter.2 ⟨hRQ x h3, h4⟩
            · exact h0 x (Finset.mem_filter.1 hx).1 z
          change (m : ℝ)⁻¹ * ∑ x ∈ R with cl x = j, f x z ≤ 1
          rw [inv_mul_le_iff₀ hm0, mul_one]
          exact h2
        have h2 := sum_mul_one_sub_le_one (R.image cl) F hF0 hF1
        -- what the later classes take is at most what all functions of much higher classes take
        have h3 : ∀ x ∈ R, ∑ i ∈ R.image cl with cl x < i, F i ≤ (m : ℝ)⁻¹ * ∑ y ∈ Q with cl x + b ≤ cl y, f y z := by
          intro x hx
          change ∑ i ∈ R.image cl with cl x < i, (m : ℝ)⁻¹ * ∑ y ∈ R with cl y = i, f y z ≤ _
          rw [← Finset.mul_sum]
          refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hm0.le)
          have h4 : ∑ i ∈ R.image cl with cl x < i, ∑ y ∈ R with cl y = i, f y z = ∑ y ∈ R with cl x < cl y, f y z := by
            rw [← Finset.sum_fiberwise_of_maps_to (s := R.filter fun y ↦ cl x < cl y)
              (t := (R.image cl).filter fun i ↦ cl x < i) (g := cl)]
            · refine Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr ?_ fun _ _ ↦ rfl
              ext y
              constructor
              · intro h5
                obtain ⟨h6, h7⟩ := Finset.mem_filter.1 h5
                have h8 : cl x < cl y := lt_of_lt_of_eq (Finset.mem_filter.1 hi).2 h7.symm
                exact Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨h6, h8⟩, h7⟩
              · intro h5
                obtain ⟨h6, h7⟩ := Finset.mem_filter.1 h5
                exact Finset.mem_filter.2 ⟨(Finset.mem_filter.1 h6).1, h7⟩
            · intro y hy
              obtain ⟨h5, h6⟩ := Finset.mem_filter.1 hy
              exact Finset.mem_filter.2 ⟨Finset.mem_image_of_mem cl h5, h6⟩
          rw [h4]
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun y hy _ ↦ h0 y (Finset.mem_filter.1 hy).1 z
          intro y hy
          obtain ⟨h5, h6⟩ := Finset.mem_filter.1 hy
          refine Finset.mem_filter.2 ⟨hRQ y h5, ?_⟩
          have h7 : cl x % b = cl y % b := (Finset.mem_filter.1 hx).2.trans (Finset.mem_filter.1 h5).2.symm
          have h8 : (b : ℤ) ∣ cl y - cl x := Int.ModEq.dvd (show Int.ModEq (b : ℤ) (cl x) (cl y) from h7)
          have h9 : (b : ℤ) ≤ cl y - cl x := Int.le_of_dvd (by linarith) h8
          linarith
        have h4 : ∑ x ∈ R, (m : ℝ)⁻¹ * f x z * (1 - (m : ℝ)⁻¹ * ∑ y ∈ Q with cl x + b ≤ cl y, f y z) ≤ 1 := by
          refine le_trans ?_ h2
          rw [← Finset.sum_fiberwise_of_maps_to (g := cl) (fun x hx ↦ Finset.mem_image_of_mem cl hx)]
          refine Finset.sum_le_sum fun j _ ↦ ?_
          change _ ≤ ((m : ℝ)⁻¹ * ∑ x ∈ R with cl x = j, f x z) * (1 - ∑ i ∈ R.image cl with j < i, F i)
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_le_sum fun x hx ↦ ?_
          obtain ⟨h5, h6⟩ := Finset.mem_filter.1 hx
          refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (inv_nonneg.2 hm0.le) (h0 x (hRQ x h5) z))
          have h7 := h3 x h5
          rw [h6] at h7 ⊢
          linarith
        have h5 : ∑ x ∈ R, f x z * (m - ∑ y ∈ Q with cl x + b ≤ cl y, f y z) =
            (m : ℝ) * m * ∑ x ∈ R, (m : ℝ)⁻¹ * f x z * (1 - (m : ℝ)⁻¹ * ∑ y ∈ Q with cl x + b ≤ cl y, f y z) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          have h6 : ∀ a c : ℝ, (m : ℝ) * m * ((m : ℝ)⁻¹ * a * (1 - (m : ℝ)⁻¹ * c)) =
              m * (m : ℝ)⁻¹ * a * (m - m * (m : ℝ)⁻¹ * c) := fun a c ↦ by ring
          rw [h6, mul_inv_cancel₀ hm0.ne', one_mul, one_mul]
        rw [h5]
        have h6 := mul_le_mul_of_nonneg_left h4 (mul_nonneg hm0.le hm0.le)
        linarith
      · rw [Set.indicator_of_notMem hz]
        refine le_of_eq (Finset.sum_eq_zero fun x hx ↦ ?_)
        rw [hfE x (hRQ x hx) z hz, zero_mul]
    -- integrate
    have hterm : ∀ x ∈ R, ∫ z, f x z * (m - ∑ y ∈ Q with cl x + b ≤ cl y, f y z) ∂μ =
        m * ∫ z, f x z ∂μ - ∑ y ∈ Q with cl x + b ≤ cl y, ∫ z, f x z * f y z ∂μ := by
      intro x hx
      have h2 : ∀ z, f x z * (m - ∑ y ∈ Q with cl x + b ≤ cl y, f y z) =
          m * f x z - ∑ y ∈ Q with cl x + b ≤ cl y, f x z * f y z := by
        intro z
        rw [mul_sub, Finset.mul_sum, mul_comm]
      simp only [h2]
      rw [integral_sub ((hint1 x (hRQ x hx)).const_mul _)
        (integrable_finsetSum _ fun y hy ↦ hint2 x (hRQ x hx) y (Finset.mem_filter.1 hy).1), integral_const_mul,
        integral_finsetSum _ fun y hy ↦ hint2 x (hRQ x hx) y (Finset.mem_filter.1 hy).1]
    have hintg : ∀ x ∈ R, Integrable (fun z ↦ f x z * (m - ∑ y ∈ Q with cl x + b ≤ cl y, f y z)) μ := by
      intro x hx
      have h2 : (fun z ↦ f x z * (m - ∑ y ∈ Q with cl x + b ≤ cl y, f y z)) =
          fun z ↦ m * f x z - ∑ y ∈ Q with cl x + b ≤ cl y, f x z * f y z := by
        funext z
        rw [mul_sub, Finset.mul_sum, mul_comm]
      rw [h2]
      exact ((hint1 x (hRQ x hx)).const_mul _).sub
        (integrable_finsetSum _ fun y hy ↦ hint2 x (hRQ x hx) y (Finset.mem_filter.1 hy).1)
    have h2 : ∑ x ∈ R, (m * ∫ z, f x z ∂μ - ∑ y ∈ Q with cl x + b ≤ cl y, ∫ z, f x z * f y z ∂μ) ≤
        (m : ℝ) * m * μ.real E := by
      rw [← Finset.sum_congr rfl hterm, ← integral_finsetSum _ hintg]
      refine (integral_mono (integrable_finsetSum _ hintg)
        ((integrable_const ((m : ℝ) * m)).indicator hE) hpt).trans (le_of_eq ?_)
      rw [integral_indicator_const _ hE, smul_eq_mul, mul_comm]
    have h3 : ∑ x ∈ R, (m : ℝ) * (1 / 2) * ∫ z, f x z ∂μ ≤ (m : ℝ) * m * μ.real E := by
      refine le_trans (Finset.sum_le_sum fun x hx ↦ ?_) h2
      have h4 := hhigh x (hRQ x hx)
      linarith
    rw [← Finset.mul_sum] at h3
    have h4 : (m : ℝ) * ((1 / 2) * ∑ x ∈ R, ∫ z, f x z ∂μ) ≤ m * (m * μ.real E) := by linarith
    have h5 := le_of_mul_le_mul_left h4 hm0
    change ∑ x ∈ R, ∫ z, f x z ∂μ ≤ _
    linarith
  -- all residue classes
  have h2 : ∑ x ∈ Q, ∫ z, f x z ∂μ = ∑ r ∈ Finset.Ico (0 : ℤ) b, ∑ x ∈ Q with cl x % b = r, ∫ z, f x z ∂μ :=
    (Finset.sum_fiberwise_of_maps_to (fun x _ ↦ Finset.mem_Ico.2
      ⟨Int.emod_nonneg _ hb0.ne', Int.emod_lt_of_pos _ hb0⟩) _).symm
  rw [h2]
  refine (Finset.sum_le_card_nsmul _ _ _ fun r _ ↦ hres r).trans (le_of_eq ?_)
  rw [Int.card_Ico, sub_zero, Int.toNat_natCast, nsmul_eq_mul]
  ring

end LightRoadNetworks
