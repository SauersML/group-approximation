/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

/-!
# Chapter 2: the inequality of Efron and Stein

The variance of a function of independent variables is at most the sum, over the variables, of the
mean of the variance in that variable alone. It is used in Proposition 3.3.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Function
open scoped ENNReal

namespace ProximityRoutesKPZ
namespace Ch2

lemma ofReal_integral_le {α : Type*} [MeasurableSpace α] {μ : Measure α} {g : α → ℝ}
    (hg : ∀ x, 0 ≤ g x) : ENNReal.ofReal (∫ x, g x ∂μ) ≤ ∫⁻ x, ENNReal.ofReal (g x) ∂μ := by
  by_cases h : Integrable g μ
  · exact (ofReal_integral_eq_lintegral_ofReal h (ae_of_all _ hg)).le
  · rw [integral_undef h]
    simp

lemma sq_integral_le {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
    {g : α → ℝ} (hg : MemLp g 2 μ) : (∫ x, g x ∂μ) ^ 2 ≤ ∫ x, g x ^ 2 ∂μ := by
  have h := variance_eq_sub hg
  have h0 := variance_nonneg g μ
  simp only [Pi.pow_apply] at h
  linarith

lemma evariance_le_evariance {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {g : α → ℝ} (hg : MemLp g 2 μ) :
    evariance g μ = ENNReal.ofReal (variance g μ) := (hg.ofReal_variance_eq).symm

section Two

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {ν : Measure β}
  [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {F : α × β → ℝ}

/-- The case of two variables. -/
lemma evariance_prod_le (hF : Measurable F) (h2 : MemLp F 2 (μ.prod ν)) :
    evariance F (μ.prod ν)
      ≤ (∫⁻ b, evariance (fun a => F (a, b)) μ ∂ν)
        + ∫⁻ a, evariance (fun b => F (a, b)) ν ∂μ := by
  have hi : Integrable F (μ.prod ν) := h2.integrable one_le_two
  have hsq : Integrable (fun p => F p ^ 2) (μ.prod ν) := h2.integrable_sq
  have hsec1 : ∀ᵐ b ∂ν, MemLp (fun a => F (a, b)) 2 μ := by
    filter_upwards [hsq.prod_left_ae] with b hb
    exact (memLp_two_iff_integrable_sq
      (hF.comp measurable_prodMk_right).aestronglyMeasurable).2 hb
  have hsec2 : ∀ᵐ a ∂μ, MemLp (fun b => F (a, b)) 2 ν := by
    filter_upwards [hsq.prod_right_ae] with a ha
    exact (memLp_two_iff_integrable_sq
      (hF.comp measurable_prodMk_left).aestronglyMeasurable).2 ha
  set g : β → ℝ := fun b => ∫ a, F (a, b) ∂μ with hg
  set k : α → ℝ := fun a => ∫ b, F (a, b) ∂ν with hk
  set m : ℝ := ∫ p, F p ∂(μ.prod ν) with hm
  have hgm : StronglyMeasurable g := hF.stronglyMeasurable.integral_prod_left'
  have hkm : StronglyMeasurable k := hF.stronglyMeasurable.integral_prod_right'
  have hmg : ∫ b, g b ∂ν = m := by
    rw [hm, integral_prod_symm F hi]
  have hmk : ∫ a, k a ∂μ = m := by
    rw [hm, integral_prod F hi]
  -- the conditional mean is square integrable
  have hg2 : MemLp g 2 ν := by
    refine (memLp_two_iff_integrable_sq hgm.aestronglyMeasurable).2 ?_
    refine hsq.integral_prod_right.mono' (hgm.aestronglyMeasurable.pow 2) ?_
    filter_upwards [hsec1] with b hb
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact sq_integral_le hb
  have hk2 : MemLp k 2 μ := by
    refine (memLp_two_iff_integrable_sq hkm.aestronglyMeasurable).2 ?_
    refine hsq.integral_prod_left.mono' (hkm.aestronglyMeasurable.pow 2) ?_
    filter_upwards [hsec2] with a ha
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact sq_integral_le ha
  set V : β → ℝ := fun b => variance (fun a => F (a, b)) μ with hV
  -- the law of total variance
  have hVe : V =ᵐ[ν] fun b => (∫ a, F (a, b) ^ 2 ∂μ) - g b ^ 2 := by
    filter_upwards [hsec1] with b hb
    have h := variance_eq_sub hb
    simpa only [Pi.pow_apply] using h
  have hVi : Integrable V ν :=
    (hsq.integral_prod_right.sub hg2.integrable_sq).congr hVe.symm
  have htot : variance F (μ.prod ν) = (∫ b, V b ∂ν) + variance g ν := by
    have h1 := variance_eq_sub h2
    have h3 := variance_eq_sub hg2
    simp only [Pi.pow_apply] at h1 h3
    have h4 : ∫ b, V b ∂ν = (∫ p, F p ^ 2 ∂(μ.prod ν)) - ∫ b, g b ^ 2 ∂ν := by
      rw [integral_congr_ae hVe, integral_sub hsq.integral_prod_right hg2.integrable_sq,
        integral_prod_symm _ hsq]
    rw [h1, h3, h4, hmg]
    ring
  -- Jensen
  set D : α × β → ℝ := fun p => F p - k p.1 with hD
  have hkp : MemLp (fun p : α × β => k p.1) 2 (μ.prod ν) :=
    hk2.comp_measurePreserving measurePreserving_fst
  have hD2 : MemLp D 2 (μ.prod ν) := h2.sub hkp
  have hDsq : Integrable (fun p => D p ^ 2) (μ.prod ν) := hD2.integrable_sq
  have hj : variance g ν ≤ ∫ p, D p ^ 2 ∂(μ.prod ν) := by
    rw [variance_eq_integral hgm.aestronglyMeasurable.aemeasurable, hmg,
      integral_prod_symm _ hDsq]
    refine integral_mono_ae (hg2.sub (memLp_const m)).integrable_sq hDsq.integral_prod_right ?_
    filter_upwards [hsec1, hDsq.prod_left_ae] with b hb hbD
    have hka : Integrable k μ := hk2.integrable one_le_two
    have hmem : MemLp (fun a => D (a, b)) 2 μ := hb.sub hk2
    have e : g b - m = ∫ a, D (a, b) ∂μ := by
      rw [hD]
      dsimp only
      rw [integral_sub (hb.integrable one_le_two) hka, hmk]
    change (g b - m) ^ 2 ≤ ∫ a, D (a, b) ^ 2 ∂μ
    rw [e]
    exact sq_integral_le hmem
  have hj2 : ENNReal.ofReal (∫ p, D p ^ 2 ∂(μ.prod ν))
      ≤ ∫⁻ a, evariance (fun b => F (a, b)) ν ∂μ := by
    rw [integral_prod _ hDsq]
    refine (ofReal_integral_le fun a => integral_nonneg fun b => sq_nonneg _).trans ?_
    refine lintegral_mono_ae ?_
    filter_upwards [hsec2] with a ha
    rw [evariance_le_evariance ha, variance_eq_integral ha.aestronglyMeasurable.aemeasurable]
  have h1 : ENNReal.ofReal (∫ b, V b ∂ν) ≤ ∫⁻ b, evariance (fun a => F (a, b)) μ ∂ν := by
    refine (ofReal_integral_le fun b => variance_nonneg _ _).trans (lintegral_mono_ae ?_)
    filter_upwards [hsec1] with b hb
    rw [evariance_le_evariance hb]
  rw [evariance_le_evariance h2, htot]
  refine ENNReal.ofReal_add_le.trans (add_le_add h1 ?_)
  exact (ENNReal.ofReal_le_ofReal hj).trans hj2

end Two

/-- The variance in one variable is a measurable function of the others. -/
lemma measurable_evariance_update {ι : Type*} [DecidableEq ι] [Fintype ι] {X : ι → Type*}
    [∀ i, MeasurableSpace (X i)] (μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)]
    {f : (∀ i, X i) → ℝ} (hf : Measurable f) (i : ι) :
    Measurable fun x => evariance (fun y => f (update x i y)) (μ i) := by
  have hu : Measurable fun p : (∀ i, X i) × X i => f (update p.1 i p.2) :=
    hf.comp measurable_update'
  have hm : Measurable fun x => ∫ y, f (update x i y) ∂μ i :=
    hu.stronglyMeasurable.integral_prod_right'.measurable
  unfold evariance
  exact Measurable.lintegral_prod_right'
    (f := fun p : (∀ i, X i) × X i => ‖f (update p.1 i p.2) - ∫ y, f (update p.1 i y) ∂μ i‖ₑ ^ 2)
    ((hu.sub (hm.comp measurable_fst)).enorm.pow_const 2)

/-- **The inequality of Efron and Stein.** -/
theorem efron_stein : ∀ (n : ℕ) (X : Fin n → Type*) [∀ i, MeasurableSpace (X i)]
    (μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)] (f : (∀ i, X i) → ℝ),
    Measurable f → MemLp f 2 (Measure.pi μ) →
      evariance f (Measure.pi μ)
        ≤ ∑ i, ∫⁻ x, evariance (fun y => f (update x i y)) (μ i) ∂(Measure.pi μ) := by
  intro n
  induction n with
  | zero =>
    intro X _ μ _ f _ _
    have e : ∀ x y : ∀ i, X i, x = y := fun x y => funext fun i => i.elim0
    have h : evariance f (Measure.pi μ) = 0 := by
      have hx : ∀ x, f x - ∫ y, f y ∂(Measure.pi μ) = 0 := by
        intro x
        have : (fun y => f y) = fun _ => f x := funext fun y => by rw [e y x]
        rw [this]
        simp
      unfold evariance
      simp [hx]
    simp [h]
  | succ n ih =>
    intro X _ μ _ f hf h2
    set ν := Measure.pi fun j : Fin n => μ (Fin.succ j) with hν
    set ψ : X 0 × (∀ j : Fin n, X (Fin.succ j)) → ∀ i, X i := fun p => Fin.cons p.1 p.2 with hψ
    have hψm : Measurable ψ := by
      refine measurable_pi_iff.2 fun i => ?_
      induction i using Fin.cases with
      | zero => simpa only [hψ, Fin.cons_zero] using measurable_fst
      | succ j =>
        simp only [hψ, Fin.cons_succ]
        exact (measurable_pi_apply j).comp measurable_snd
    have hmap : Measure.pi μ = ((μ 0).prod ν).map ψ := by
      refine Measure.pi_eq fun t ht => ?_
      have e : ψ ⁻¹' Set.univ.pi t = t 0 ×ˢ Set.univ.pi fun j : Fin n => t j.succ := by
        ext p
        simp only [hψ, Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod, Fin.forall_fin_succ,
          Fin.cons_zero, Fin.cons_succ]
      rw [Measure.map_apply hψm (MeasurableSet.univ_pi ht), e, Measure.prod_prod, hν,
        Measure.pi_pi, Fin.prod_univ_succ]
    have hmp' : MeasurePreserving ψ ((μ 0).prod ν) (Measure.pi μ) := ⟨hψm, hmap.symm⟩
    set F : X 0 × (∀ j : Fin n, X (Fin.succ j)) → ℝ := fun p => f (Fin.cons p.1 p.2) with hF
    have hFe : F = f ∘ ψ := rfl
    have hFm : Measurable F := by
      rw [hFe]
      exact hf.comp hψm
    have hF2 : MemLp F 2 ((μ 0).prod ν) := by
      rw [hFe]
      exact h2.comp_measurePreserving hmp'
    have transfer : ∀ G : (∀ i, X i) → ℝ≥0∞, Measurable G →
        ∫⁻ x, G x ∂(Measure.pi μ) = ∫⁻ p, G (Fin.cons p.1 p.2) ∂((μ 0).prod ν) := by
      intro G hG
      exact (hmp'.lintegral_comp hG).symm
    have hev : evariance f (Measure.pi μ) = evariance F ((μ 0).prod ν) := by
      have hmean : ∫ x, f x ∂(Measure.pi μ) = ∫ p, F p ∂((μ 0).prod ν) := by
        rw [hmap, integral_map hψm.aemeasurable hf.aestronglyMeasurable]
      unfold evariance
      rw [← hmean]
      exact transfer (fun x => ‖f x - ∫ y, f y ∂(Measure.pi μ)‖ₑ ^ 2)
        ((hf.sub_const _).enorm.pow_const 2)
    rw [hev, Fin.sum_univ_succ]
    refine (evariance_prod_le hFm hF2).trans (add_le_add (le_of_eq ?_) ?_)
    · have hG := measurable_evariance_update μ hf 0
      rw [transfer _ hG, lintegral_prod_symm (fun p : X 0 × (∀ j : Fin n, X (Fin.succ j)) =>
        evariance (fun y => f (update (Fin.cons p.1 p.2 : ∀ i, X i) 0 y)) (μ 0))
        (hG.comp hψm).aemeasurable]
      refine lintegral_congr fun b => ?_
      simp only [Fin.update_cons_zero, hF, lintegral_const, measure_univ, mul_one]
    · have hsq := hF2.integrable_sq.prod_right_ae
      have hstep : ∀ᵐ a ∂μ 0, evariance (fun b => F (a, b)) ν
          ≤ ∑ j : Fin n, ∫⁻ b, evariance
              (fun y => f (update (Fin.cons a b : ∀ i, X i) j.succ y)) (μ j.succ) ∂ν := by
        filter_upwards [hsq] with a ha
        have hm : Measurable fun b => F (a, b) := hFm.comp measurable_prodMk_left
        have h := ih (fun j => X (Fin.succ j)) (fun j => μ (Fin.succ j)) (fun b => F (a, b)) hm
          ((memLp_two_iff_integrable_sq hm.aestronglyMeasurable).2 ha)
        refine h.trans_eq (Finset.sum_congr rfl fun j _ => lintegral_congr fun b => ?_)
        simp only [hF, Fin.cons_update]
      refine (lintegral_mono_ae hstep).trans_eq ?_
      have hm : ∀ j : Fin n, Measurable fun p : X 0 × (∀ j : Fin n, X (Fin.succ j)) =>
          evariance (fun y => f (update (Fin.cons p.1 p.2 : ∀ i, X i) j.succ y)) (μ j.succ) := by
        intro j
        exact (measurable_evariance_update μ hf j.succ).comp hψm
      rw [lintegral_finsetSum]
      · refine Finset.sum_congr rfl fun j _ => ?_
        rw [transfer _ (measurable_evariance_update μ hf j.succ),
          lintegral_prod _ (hm j).aemeasurable]
      · exact fun j _ => (hm j).lintegral_prod_right'

end Ch2
end ProximityRoutesKPZ
