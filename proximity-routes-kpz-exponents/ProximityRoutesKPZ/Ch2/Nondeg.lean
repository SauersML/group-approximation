/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ProximityRoutesKPZ.Ch2.Every
public import ProximityRoutesKPZ.Ch2.Records
public import ProximityRoutesKPZ.Ch2.QLittle

/-!
# Chapter 2, §3: no concentration at records

At a large record `L`, `|T_L / μ - L| ≥ R(L) / 4` with probability bounded below.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Set Metric Filter Real
open scoped ENNReal Topology

namespace ProximityRoutesKPZ
namespace Ch2

universe u

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} {ω : Ω → Set ℂ}
  {E : Set ℂ → ℂ → ℂ → Prop} {μ α : ℝ}

/-- At every `L ≥ 1` the choice `A = R(L)` satisfies the setting of Chapter 2. -/
lemma setting_Rq {L : ℝ} (hL : 1 ≤ L) :
    Setting E μ P ω α L (Rq (fun n : ℕ => qdev E μ P ω n) α L) := by
  have hL0 : 0 < L := one_pos.trans_le hL
  refine ⟨hL, rpow_le_Rq hL0.le, fun s hs hsL => ?_⟩
  set q : ℕ → ℝ := fun n => qdev E μ P ω n with hq
  have hs0 : (0 : ℝ) < s := by exact_mod_cast hs
  have h1 : q s * (s : ℝ) ^ (-α) ≤ Mq q α L := le_Mq hs (Nat.le_floor hsL)
  have e : Qs α L (Rq q α L) s = (s : ℝ) ^ α * Mq q α L := by
    unfold Qs Rq
    rw [div_rpow hs0.le hL0.le, ← mul_assoc,
      div_mul_cancel₀ _ (rpow_pos_of_pos hL0 α).ne']
  rw [e]
  have h2 := mul_le_mul_of_nonneg_left h1 (rpow_pos_of_pos hs0 α).le
  have e2 : (s : ℝ) ^ α * (q s * (s : ℝ) ^ (-α)) = q s := by
    rw [rpow_neg hs0.le, mul_left_comm, mul_inv_cancel₀ (rpow_pos_of_pos hs0 α).ne', mul_one]
  rw [e2] at h2
  exact h2

/-- **No concentration at records.** -/
theorem exists_nondegenerate (E : Set ℂ → ℂ → ℂ → Prop) (hE : IsNetworkRule E) (α : ℝ)
    (hα : 0 < α) (hα3 : α ≤ 1 / 3) (μ : ℝ) (hμ : 1 ≤ μ) :
    ∃ p η L0 : ℝ, 0 < p ∧ 0 < η ∧ 1 ≤ L0 ∧
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (ω : Ω → Set ℂ), IsPoissonProcess P ω → ∀ L : ℕ,
          IsRecord (fun n : ℕ => qdev E μ P ω n) α L → L0 ≤ (L : ℝ) →
            Rq (fun n : ℕ => qdev E μ P ω n) α L ≤ η * L →
              ENNReal.ofReal p ≤
                P {a | Rq (fun n : ℕ => qdev E μ P ω n) α L / 4 < |tau E μ ω L a - L|} := by
  obtain ⟨C, η, L0, hC, hη, hL0', h⟩ :=
    exists_every.{u} E hE α hα hα3 μ hμ 4 1 1 (by norm_num) one_pos zero_le_one
  refine ⟨1 / (10 * C), η, L0, by positivity, hη, hL0', fun Ω _ P _ ω hω L hrec hL hA => ?_⟩
  set q : ℕ → ℝ := fun n => qdev E μ P ω n with hq
  have hL1 : (1 : ℝ) ≤ L := hL0'.trans hL
  have hL0 : (0 : ℝ) < L := one_pos.trans_le hL1
  set Q : ℝ := Rq q α L with hQ
  have hQ0 : 0 < Q := Rq_pos hL0
  set X : Ω → ℝ := fun a => tau E μ ω L a - L with hX
  have hXm : Measurable X := (measurable_tau hω hE μ L).sub_const _
  set Y : Ω → ℝ := fun a => |X a| / Q with hY
  have hYm : Measurable Y := (measurable_norm.comp hXm).div_const Q
  -- the fourth exponential moment
  have h4 := h Ω P ω hω L Q (setting_Rq hL1) hL hA 0 1 norm_one L (by rw [one_mul])
    (by rw [one_mul])
  have h4' : ∫⁻ a, ENNReal.ofReal (exp (4 * Y a)) ∂P ≤ ENNReal.ofReal C := by
    refine le_of_eq_of_le (lintegral_congr fun a => ?_) h4
    have e1 : Qs α L Q L = Q := by
      unfold Qs
      rw [div_self hL0.ne', one_rpow, one_mul]
    have e2 : cst E μ (ω a) 0 (0 + 1 * ((L : ℝ) : ℂ)) = tau E μ ω L a := by
      rw [zero_add, one_mul]
      rfl
    rw [e1, e2, mul_div_assoc]
  have hi4 : Integrable (fun a => exp (4 * Y a)) P := by
    refine (lintegral_ofReal_ne_top_iff_integrable
      (measurable_exp.comp (hYm.const_mul 4)).aestronglyMeasurable
      (ae_of_all _ fun _ => (exp_pos _).le)).1 ?_
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top h4'
  have hI4 : ∫ a, exp (4 * Y a) ∂P ≤ C := by
    rw [← ofReal_integral_eq_lintegral_ofReal hi4 (ae_of_all _ fun _ => (exp_pos _).le)] at h4'
    exact (ENNReal.ofReal_le_ofReal_iff hC.le).1 h4'
  have hi2 : Integrable (fun a => exp (2 * Y a)) P := by
    refine hi4.mono' (measurable_exp.comp (hYm.const_mul 2)).aestronglyMeasurable
      (ae_of_all _ fun a => ?_)
    have : 0 ≤ Y a := div_nonneg (abs_nonneg _) hQ0.le
    rw [norm_of_nonneg (exp_pos _).le]
    exact exp_le_exp.2 (by linarith)
  -- the second one is above two
  have h2 : 2 < ∫ a, exp (2 * Y a) ∂P := by
    by_contra hcon
    rw [not_lt] at hcon
    have e1 : ∀ a, exp (|X a| / (Q / 2)) = exp (2 * Y a) := by
      intro a
      simp only [hY]
      congr 1
      field_simp
    have hb : ExpBound P X (Q / 2) := by
      refine ⟨by positivity, hXm.aestronglyMeasurable, ?_, ?_⟩
      · simp only [e1]; exact hi2
      · simp only [e1]; exact hcon
    have h3 := hb.expNorm_le
    have h5 : q L = Q := hrec.2
    have h6 : expNorm P X = Q := h5
    linarith
  -- so the event has a probability
  set B : Set Ω := {a | Q / 4 < |tau E μ ω L a - L|} with hB
  have hBm : MeasurableSet B := measurableSet_lt measurable_const (measurable_norm.comp hXm)
  have hhalf : exp (1 / 2) ≤ 165 / 100 := by
    have h1 : exp (1 / 2) * exp (1 / 2) = exp 1 := by rw [← exp_add]; norm_num
    have h3 := exp_one_lt_d9
    by_contra hcon
    rw [not_le] at hcon
    have := mul_lt_mul'' hcon hcon (by norm_num) (by norm_num)
    linarith
  have key : ∀ a, exp (2 * Y a)
      ≤ 165 / 100 + exp (4 * Y a) / (4 * C) + B.indicator (fun _ => C) a := by
    intro a
    have h0 : 0 ≤ exp (4 * Y a) / (4 * C) := by positivity
    by_cases ha : a ∈ B
    · rw [indicator_of_mem ha]
      have e : exp (4 * Y a) = exp (2 * Y a) * exp (2 * Y a) := by
        rw [← exp_add]; congr 1; ring
      have h1 : exp (2 * Y a) ≤ exp (4 * Y a) / (4 * C) + C := by
        rw [div_add' _ _ _ (by positivity), le_div_iff₀ (by positivity), e]
        nlinarith [sq_nonneg (exp (2 * Y a) - 2 * C)]
      linarith
    · rw [indicator_of_notMem ha, add_zero]
      have h1 : |X a| ≤ Q / 4 := not_lt.1 ha
      have h3 : Y a ≤ 1 / 4 := by
        simp only [hY]
        rw [div_le_iff₀ hQ0]
        linarith
      have h5 : exp (2 * Y a) ≤ exp (1 / 2) := exp_le_exp.2 (by linarith)
      linarith
  have hint : Integrable (fun a => 165 / 100 + exp (4 * Y a) / (4 * C)) P :=
    (integrable_const _).add (hi4.div_const _)
  have hind : Integrable (B.indicator fun _ => C) P := (integrable_const C).indicator hBm
  have h7 := integral_mono hi2 (hint.add hind) key
  rw [integral_add' hint hind, integral_add (integrable_const _) (hi4.div_const _),
    integral_const, integral_div, integral_indicator_const C hBm] at h7
  simp only [probReal_univ, one_smul, smul_eq_mul] at h7
  have h8 : (∫ a, exp (4 * Y a) ∂P) / (4 * C) ≤ 1 / 4 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  have h9 : 1 / (10 * C) ≤ P.real B := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  exact (ENNReal.ofReal_le_ofReal h9).trans_eq (ofReal_measureReal (measure_ne_top _ _))

end Ch2
end ProximityRoutesKPZ
