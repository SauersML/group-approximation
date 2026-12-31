/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ProximityRoutesKPZ.Ch2.Prop33

/-!
# Chapter 2, §4: many steps

**Lemma 4.1**: `P (|T_d - d| > u k R(l / k)) ≤ C exp (-c u k)` for `0 ≤ d ≤ B l` and `u ≥ ν`,
when `l / k` is large and `k` is at most a small power of `l / k`.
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

/-- Markov's inequality for an exponential moment. -/
lemma measure_le_of_exp {P : Measure Ω} {X : Ω → ℝ} {θ M v : ℝ} (hθ : 0 < θ) (hX : Measurable X)
    (h : ∫⁻ a, ENNReal.ofReal (exp (θ * X a)) ∂P ≤ ENNReal.ofReal M) :
    P {a | v ≤ X a} ≤ ENNReal.ofReal (M * exp (-(θ * v))) := by
  have hm : AEMeasurable (fun a => ENNReal.ofReal (exp (θ * X a))) P :=
    (measurable_exp.comp (hX.const_mul θ)).ennreal_ofReal.aemeasurable
  have h1 := mul_meas_ge_le_lintegral₀ hm (ENNReal.ofReal (exp (θ * v)))
  have h2 : P {a | v ≤ X a}
      ≤ P {a | ENNReal.ofReal (exp (θ * v)) ≤ ENNReal.ofReal (exp (θ * X a))} :=
    measure_mono fun a (ha : v ≤ X a) =>
      ENNReal.ofReal_le_ofReal (exp_le_exp.2 (mul_le_mul_of_nonneg_left ha hθ.le))
  have h3 := (mul_le_mul' le_rfl h2).trans (h1.trans h)
  have h4 : P {a | v ≤ X a} ≤ ENNReal.ofReal M / ENNReal.ofReal (exp (θ * v)) := by
    rw [ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.2 (exp_pos _)).ne')
      (Or.inl ENNReal.ofReal_ne_top), mul_comm]
    exact h3
  rwa [← ENNReal.ofReal_div_of_pos (exp_pos _), div_eq_mul_inv, ← exp_neg] at h4

/-- Both sides of the deviation of `k` steps, with an exponential moment. -/
theorem exists_many_steps (E : Set ℂ → ℂ → ℂ → Prop) (hE : IsNetworkRule E) (α : ℝ)
    (hα : 0 < α) (hα3 : α ≤ 1 / 3) :
    ∃ μ : ℝ, 1 < μ ∧ ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (ω : Ω → Set ℂ), IsPoissonProcess P ω →
        Tendsto (fun n : ℕ => qdev E μ P ω n / n) atTop (𝓝 0) ∧
          (∃ Cr : ℝ, 0 < Cr ∧ ∀ s t : ℝ, 1 ≤ s → s ≤ t →
            Rq (fun n : ℕ => qdev E μ P ω n) α t
              ≤ Cr * (t / s) ^ (7 / 10 : ℝ) * Rq (fun n : ℕ => qdev E μ P ω n) α s) ∧
          ∃ θ C a0 : ℝ, 0 < θ ∧ 1 ≤ C ∧ 1 ≤ a0 ∧ ∀ (a : ℝ) (k : ℕ), a0 ≤ a → 1 ≤ k →
            (k : ℝ) ≤ a ^ (α / 2) →
              ∫⁻ w, ENNReal.ofReal (exp (θ * (|tau E μ ω (k * a) w - k * a|
                  / Rq (fun n : ℕ => qdev E μ P ω n) α a))) ∂P ≤ ENNReal.ofReal (C ^ k) := by
  obtain ⟨μ, hμ1, hratio⟩ := exists_ratio.{u} E hE α hα hα3
  have hμ : 1 ≤ μ := hμ1.le
  obtain ⟨θ1, C1, B, hθ1, hC1, hB, hlow⟩ := exists_lower.{u} E hE α hα hα3 μ hμ
  obtain ⟨θ2, C2, hθ2, hC2, hup⟩ := exists_upper.{u} E hE α hα hα3
  refine ⟨μ, hμ1, fun Ω _ P _ ω hω => ?_⟩
  obtain ⟨hqo, Cr, hCr, hr⟩ := hratio Ω P ω hω
  refine ⟨hqo, ⟨Cr, hCr, hr⟩, ?_⟩
  set q : ℕ → ℝ := fun n : ℕ => qdev E μ P ω n with hq
  set M : ℝ := Cr * B ^ (7 / 10 : ℝ) with hM
  have hB0 : 0 < B := one_pos.trans_le hB
  have hM0 : 0 < M := mul_pos hCr (rpow_pos_of_pos hB0 _)
  have hRo := tendsto_Rq_div (q := q) (α := α) hα.le (by linarith) hqo
  have ev : ∀ᶠ a : ℝ in atTop, Rq q α a / a ≤ 1 / (1000000 * (M + 1)) :=
    hRo.eventually_le_const (by positivity)
  obtain ⟨a1, ha1⟩ := eventually_atTop.1 ev
  set θ : ℝ := min θ1 θ2 / (M + 1) with hθ
  have hθ0 : 0 < θ := div_pos (lt_min hθ1 hθ2) (by positivity)
  refine ⟨θ, C1 + C2, max a1 1000000, hθ0, by linarith, (by norm_num : (1 : ℝ) ≤ 1000000).trans
    (le_max_right _ _), fun a k ha hk hka => ?_⟩
  have ha6 : 1000000 ≤ a := (le_max_right _ _).trans ha
  have haa : a1 ≤ a := (le_max_left _ _).trans ha
  have ha0 : 0 < a := by linarith
  set L : ℝ := B * a with hL
  have haL : a ≤ L := le_mul_of_one_le_left ha0.le hB
  have hS : Setting E μ P ω α L (Rq q α L) := setting_Rq (by linarith)
  set Q : ℝ := Qs α L (Rq q α L) a with hQ
  set R : ℝ := Rq q α a with hR
  have hR0 : 0 < R := Rq_pos ha0
  have hL0 : 0 < L := ha0.trans_le haL
  have hQR : Q ≤ M * R := by
    have h1 : Q ≤ Rq q α L := by
      refine mul_le_of_le_one_left (Rq_pos hL0).le ?_
      exact rpow_le_one (div_nonneg ha0.le hL0.le) ((div_le_one hL0).2 haL) hα.le
    refine h1.trans ?_
    have h2 := hr a L (by linarith) haL
    have e : L / a = B := by rw [hL]; field_simp
    rwa [e] at h2
  have hRQ : R ≤ Q := by
    have h1 : Q = a ^ α * Mq q α L := by
      rw [hQ]
      unfold Qs Rq
      rw [div_rpow ha0.le hL0.le, ← mul_assoc,
        div_mul_cancel₀ _ (rpow_pos_of_pos hL0 α).ne']
    rw [h1, hR]
    exact mul_le_mul_of_nonneg_left (Mq_mono haL) (rpow_nonneg ha0.le _)
  have hQ0 : 0 < Q := hR0.trans_le hRQ
  have hQa : Q ≤ a / 1000000 := by
    refine hQR.trans ?_
    have h1 := ha1 a haa
    rw [← hR, div_le_iff₀ ha0] at h1
    refine (mul_le_mul_of_nonneg_left h1 hM0.le).trans ?_
    have e : M * (1 / (1000000 * (M + 1)) * a) = M / (M + 1) * (a / 1000000) := by
      field_simp
    rw [e]
    exact mul_le_of_le_one_left (by positivity) ((div_le_one (by positivity)).2 (by linarith))
  have h1 := hlow Ω P ω hω L (Rq q α L) hS 0 1 norm_one a k ha6 hQa (le_of_eq hL.symm) hk
  have h2 := hup Ω P ω hω μ hμ L (Rq q α L) hS 0 1 norm_one a k (by linarith) haL hk hka
  rw [← hQ] at h1 h2
  have e0 : ∀ w, cst E μ (ω w) 0 (0 + 1 * (((k : ℝ) * a : ℝ) : ℂ)) = tau E μ ω (k * a) w := by
    intro w
    rw [zero_add, one_mul]
    rfl
  simp only [e0] at h1 h2
  set X : Ω → ℝ := fun w => tau E μ ω (k * a) w - k * a with hX
  have Xm : Measurable X := (measurable_tau hω hE μ _).sub_const _
  have pt : ∀ w, ENNReal.ofReal (exp (θ * (|X w| / R)))
      ≤ ENNReal.ofReal (exp (θ2 * max (X w) 0 / Q))
        * 1 + ENNReal.ofReal (exp (θ1 * max (-X w) 0 / Q)) - 0 := by
    intro w
    rw [mul_one, tsub_zero]
    have key : ∀ t : ℝ, 0 ≤ t → ∀ θ' : ℝ, min θ1 θ2 ≤ θ' → θ * (t / R) ≤ θ' * t / Q := by
      intro t ht θ' h'
      have h3 : θ * (t / R) = min θ1 θ2 * t / ((M + 1) * R) := by rw [hθ]; field_simp
      rw [h3]
      have h4 : Q ≤ (M + 1) * R := by
        refine hQR.trans (mul_le_mul_of_nonneg_right (by linarith) hR0.le)
      exact div_le_div₀ (mul_nonneg ((lt_min hθ1 hθ2).le.trans h') ht)
        (mul_le_mul_of_nonneg_right h' ht) hQ0 h4
    rcases le_total 0 (X w) with h | h
    · rw [abs_of_nonneg h, max_eq_left h]
      exact le_trans (ENNReal.ofReal_le_ofReal (exp_le_exp.2 (key _ h θ2 (min_le_right _ _))))
        le_self_add
    · rw [abs_of_nonpos h, max_eq_left (neg_nonneg.2 h)]
      exact le_trans (ENNReal.ofReal_le_ofReal (exp_le_exp.2
        (key _ (neg_nonneg.2 h) θ1 (min_le_left _ _)))) le_add_self
  have m2 : Measurable fun w => ENNReal.ofReal (exp (θ2 * max (X w) 0 / Q)) :=
    (measurable_exp.comp (((Xm.max measurable_const).const_mul _).div_const _)).ennreal_ofReal
  refine (lintegral_mono fun w => (pt w).trans_eq (by rw [mul_one, tsub_zero])).trans ?_
  rw [lintegral_add_left m2]
  have h1' : ∫⁻ w, ENNReal.ofReal (exp (θ1 * max (-X w) 0 / Q)) ∂P ≤ ENNReal.ofReal (C1 ^ k) := by
    refine le_of_eq_of_le (lintegral_congr fun w => ?_) h1
    simp only [hX, neg_sub]
  refine (add_le_add h2 h1').trans ?_
  have hC10 : 0 ≤ C1 := zero_le_one.trans hC1
  have hC20 : 0 ≤ C2 := zero_le_one.trans hC2
  rw [← ENNReal.ofReal_add (pow_nonneg hC20 _) (pow_nonneg hC10 _), add_comm C1]
  exact ENNReal.ofReal_le_ofReal (pow_add_pow_le hC20 hC10 (by omega))

/-- **Lemma 4.1.** -/
theorem exists_deviation (E : Set ℂ → ℂ → ℂ → Prop) (hE : IsNetworkRule E) (α : ℝ)
    (hα : 0 < α) (hα3 : α ≤ 1 / 3) :
    ∃ μ : ℝ, 1 < μ ∧ ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (ω : Ω → Set ℂ), IsPoissonProcess P ω → ∀ B ν : ℝ, 1 ≤ B → 0 < ν →
        ∃ C c x0 : ℝ, 0 < C ∧ 0 < c ∧ ∀ (l d v : ℝ) (k : ℕ), 1 ≤ k → x0 ≤ l / k →
          (k : ℝ) ≤ (l / k) ^ (α ^ 2 / 4) → 0 ≤ d → d ≤ B * l → ν ≤ v →
            P {w | v * k * Rq (fun n : ℕ => qdev E μ P ω n) α (l / k) < |tau E μ ω d w - d|}
              ≤ ENNReal.ofReal (C * exp (-c * v * k)) := by
  obtain ⟨μ, hμ1, hsteps⟩ := exists_many_steps.{u} E hE α hα hα3
  obtain ⟨K, Bk, ck, hK, hBk, hck, hlin⟩ := Linear.exists_linear_bound.{u}
  have hμ : 1 ≤ μ := hμ1.le
  have hμ0 : 0 < μ := by linarith
  set K' : ℝ := max K 1 with hK'
  have hK'1 : 1 ≤ K' := le_max_right _ _
  have hKK : K ≤ K' := le_max_left _ _
  clear_value K'
  refine ⟨μ, hμ1, fun Ω _ P _ ω hω B ν hB hν => ?_⟩
  obtain ⟨hqo, ⟨Cr, hCr, hr⟩, θ, C, a0, hθ, hC, ha0, hmom⟩ := hsteps Ω P ω hω
  set q : ℕ → ℝ := fun n : ℕ => qdev E μ P ω n with hq
  have hB0 : 0 < B := one_pos.trans_le hB
  -- the constants: `γ` small, then `l / k` large
  set β : ℝ := 7 / 10 with hβ
  set c0 : ℝ := 1 / (2 * K') with hc0
  have hc00 : 0 < c0 := by positivity
  set A : ℝ := θ / (Cr * (2 * B) ^ β) with hA
  have hA0 : 0 < A := div_pos hθ (mul_pos hCr (rpow_pos_of_pos (by linarith) _))
  have hlC : 0 ≤ log C := log_nonneg hC
  set D : ℝ := A * ν / (2 * (log C + 1)) with hD
  have hD0 : 0 < D := div_pos (mul_pos hA0 hν) (by linarith)
  set γ : ℝ := min 1 (D ^ (10 / 3 : ℝ)) with hγ
  have hγ0 : 0 < γ := lt_min one_pos (rpow_pos_of_pos hD0 _)
  have hγ1 : γ ≤ 1 := min_le_left _ _
  set c : ℝ := min (ck / (2 * K')) (A * γ ^ β / 2) with hc
  have hc0' : 0 < c := lt_min (div_pos hck (by positivity))
    (half_pos (mul_pos hA0 (rpow_pos_of_pos hγ0 _)))
  have big : ∀ᶠ a : ℝ in atTop, 1 ≤ a ∧ a0 ≤ c0 * ν * a ^ α ∧ 1 ≤ c0 * ν * a ^ α ∧
      ((c0 * ν) ^ (α / 2))⁻¹ ≤ a ^ (α ^ 2 / 4) := by
    have h1 : Tendsto (fun a : ℝ => c0 * ν * a ^ α) atTop atTop :=
      (tendsto_rpow_atTop hα).const_mul_atTop (mul_pos hc00 hν)
    have h2 : Tendsto (fun a : ℝ => a ^ (α ^ 2 / 4)) atTop atTop :=
      tendsto_rpow_atTop (div_pos (pow_pos hα 2) (by norm_num))
    exact (eventually_ge_atTop _).and ((h1.eventually_ge_atTop _).and
      ((h1.eventually_ge_atTop _).and (h2.eventually_ge_atTop _)))
  obtain ⟨x0, hx0⟩ := eventually_atTop.1 big
  refine ⟨Bk + C, c, x0, by linarith, hc0', fun l d v k hk hxl hka hd hdl hv => ?_⟩
  set a : ℝ := l / k with ha
  obtain ⟨ha1, haa0, ha11, hapow⟩ := hx0 a hxl
  have ha0' : 0 < a := one_pos.trans_le ha1
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hl : l = a * k := by rw [ha]; field_simp
  have hv0 : 0 < v := hν.trans_le hv
  set R : ℝ := Rq q α a with hR
  have hR0 : 0 < R := Rq_pos ha0'
  have haR : a ^ α ≤ R := rpow_le_Rq ha0'.le
  have hR1 : 1 ≤ R := (one_le_rpow ha1 hα.le).trans haR
  have hexp : ∀ c' : ℝ, c ≤ c' → exp (-(c' * (v * k))) ≤ exp (-c * v * k) := by
    intro c' h
    refine exp_le_exp.2 ?_
    have := mul_le_mul_of_nonneg_right h (mul_pos hv0 hk0).le
    have e : -c * v * k = -(c * (v * k)) := by ring
    linarith
  rcases le_or_gt d (c0 * (v * k * R)) with small | large
  · -- a short distance: the linear bound
    set t : ℝ := v * k * R / (2 * K') with ht
    have h2 : c0 * ν * a ^ α ≤ t := by
      have e : t = c0 * (v * k * R) := by rw [ht, hc0]; ring
      rw [e, mul_assoc]
      refine mul_le_mul_of_nonneg_left (mul_le_mul ?_ haR (rpow_nonneg ha0'.le _)
        (mul_pos hv0 hk0).le) hc00.le
      exact hv.trans (le_mul_of_one_le_right hv0.le hk1)
    have ht1 : 1 ≤ t := ha11.trans h2
    have sub : {w | v * k * R < |tau E μ ω d w - d|}
        ⊆ {w | K * (dist (0 : ℂ) (d : ℂ) + t) < Rate.T E (ω w) 0 (d : ℂ)} := by
      intro w hw
      change v * k * R < |tau E μ ω d w - d| at hw
      change K * (dist (0 : ℂ) (d : ℂ) + t) < Rate.T E (ω w) 0 (d : ℂ)
      have d0 : dist (0 : ℂ) (d : ℂ) = d := by
        rw [dist_zero_left, Complex.norm_real, norm_of_nonneg hd]
      rw [d0]
      have T0 : 0 ≤ Rate.T E (ω w) 0 (d : ℂ) := Rate.T_nonneg _ _
      have h7 : 0 ≤ v * k * R := by positivity
      have h8 : K' * d ≤ v * k * R / 2 := by
        refine (mul_le_mul_of_nonneg_left small (by linarith)).trans_eq ?_
        rw [hc0]
        field_simp
      have h9 : d ≤ v * k * R / 2 := (le_mul_of_one_le_left hd hK'1).trans h8
      have h4 : tau E μ ω d w ≤ Rate.T E (ω w) 0 (d : ℂ) := div_le_self T0 hμ
      have h5 : 0 ≤ tau E μ ω d w := div_nonneg T0 hμ0.le
      have h3 : v * k * R < Rate.T E (ω w) 0 (d : ℂ) := by
        rcases lt_abs.1 hw with h | h
        · linarith
        · linarith
      have e : K' * (d + t) = K' * d + v * k * R / 2 := by rw [ht]; field_simp
      have h10 := mul_le_mul_of_nonneg_right hKK (show 0 ≤ d + t by linarith)
      linarith
    refine (measure_mono sub).trans ((hlin Ω P ω hω E hE 0 (d : ℂ) t ht1).trans
      (ENNReal.ofReal_le_ofReal ?_))
    refine mul_le_mul (by linarith) ?_ (exp_pos _).le (by linarith)
    refine le_trans (exp_le_exp.2 ?_) (hexp (ck / (2 * K')) (min_le_left _ _))
    have e : -ck * t = -(ck / (2 * K') * (v * k * R)) := by rw [ht]; ring
    rw [e]
    refine neg_le_neg (mul_le_mul_of_nonneg_left ?_ (by positivity))
    exact le_mul_of_one_le_right (mul_pos hv0 hk0).le hR1
  · -- a long distance: a few long steps
    set j : ℕ := max 1 ⌊γ * k⌋₊ with hj
    have hj1 : 1 ≤ j := le_max_left _ _
    have hj0 : (0 : ℝ) < j := by exact_mod_cast hj1
    have hjk : j ≤ k := max_le hk (Nat.floor_le_of_le (mul_le_of_le_one_left hk0.le hγ1))
    have hjγ : (j : ℝ) ≤ 1 + γ * k := by
      rw [hj, Nat.cast_max, Nat.cast_one]
      have h1 := Nat.floor_le (mul_nonneg hγ0.le hk0.le)
      have h2 := mul_nonneg hγ0.le hk0.le
      exact max_le (by linarith) (by linarith)
    have hkj : γ * k ≤ 2 * j := by
      have h1 : (1 : ℝ) ≤ j := by exact_mod_cast hj1
      have h2 : (⌊γ * k⌋₊ : ℝ) ≤ j := by exact_mod_cast le_max_right 1 ⌊γ * k⌋₊
      have h3 := Nat.lt_floor_add_one (γ * k)
      linarith
    set b : ℝ := d / j with hb
    have hbd : (j : ℝ) * b = d := by rw [hb]; field_simp
    have hbl : c0 * ν * a ^ α ≤ b := by
      rw [hb, le_div_iff₀ hj0]
      refine le_trans ?_ large.le
      have h1 : c0 * ν * a ^ α * j ≤ c0 * ν * R * k :=
        mul_le_mul (mul_le_mul_of_nonneg_left haR (mul_pos hc00 hν).le)
          (by exact_mod_cast hjk) hj0.le (by positivity)
      have h2 : c0 * ν * R * k ≤ c0 * (v * k * R) := by
        have := mul_le_mul_of_nonneg_left hv (show 0 ≤ c0 * R * k by positivity)
        linarith
      exact h1.trans h2
    have hb1 : 1 ≤ b := ha11.trans hbl
    have hb0 : 0 < b := one_pos.trans_le hb1
    have hjb : (j : ℝ) ≤ b ^ (α / 2) := by
      have h1 : (j : ℝ) ≤ a ^ (α ^ 2 / 4) := le_trans (by exact_mod_cast hjk) hka
      refine h1.trans ?_
      have h2 := rpow_le_rpow (mul_nonneg (mul_pos hc00 hν).le (rpow_nonneg ha0'.le _)) hbl
        (half_pos hα).le
      refine le_trans ?_ h2
      rw [mul_rpow (mul_pos hc00 hν).le (rpow_nonneg ha0'.le _), ← rpow_mul ha0'.le]
      have e : α * (α / 2) = α ^ 2 / 4 + α ^ 2 / 4 := by ring
      rw [e, rpow_add ha0', ← mul_assoc]
      refine le_mul_of_one_le_left (rpow_nonneg ha0'.le _) ?_
      have h3 := mul_le_mul_of_nonneg_left hapow
        (rpow_nonneg (mul_pos hc00 hν).le (α / 2))
      rwa [mul_inv_cancel₀ (rpow_pos_of_pos (mul_pos hc00 hν) _).ne'] at h3
    have hRb : Rq q α b ≤ Cr * (2 * B) ^ β * (γ ^ β)⁻¹ * R := by
      set t : ℝ := 2 * B / γ * a with ht
      have hat : a ≤ t := by
        refine le_mul_of_one_le_left ha0'.le ((one_le_div hγ0).2 ?_)
        linarith
      have hbt : b ≤ t := by
        rw [hb, div_le_iff₀ hj0, ht, div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hγ0]
        have h1 := mul_le_mul_of_nonneg_right hdl hγ0.le
        have h2 := mul_le_mul_of_nonneg_left hkj (mul_pos hB0 ha0').le
        rw [hl] at h1
        linarith
      have hmono : Rq q α b ≤ Rq q α t := Rq_mono hα.le hb0.le hbt
      refine hmono.trans ((hr a t ha1 hat).trans_eq ?_)
      have e : t / a = 2 * B / γ := by rw [ht]; field_simp
      rw [e, div_rpow (by linarith) hγ0.le]
      ring
    set Rb : ℝ := Rq q α b with hRbd
    have hRb0 : 0 < Rb := Rq_pos hb0
    have hm := hmom b j (haa0.trans hbl) hj1 hjb
    rw [hbd] at hm
    have Xm : Measurable fun w => |tau E μ ω d w - d| / Rb :=
      (continuous_abs.measurable.comp ((measurable_tau hω hE μ d).sub_const _)).div_const _
    have mk := measure_le_of_exp (P := P) (v := v * k * R / Rb) hθ Xm hm
    have sub : {w | v * k * R < |tau E μ ω d w - d|}
        ⊆ {w | v * k * R / Rb ≤ |tau E μ ω d w - d| / Rb} := fun w hw =>
      div_le_div_of_nonneg_right (le_of_lt hw) hRb0.le
    refine (measure_mono sub).trans (mk.trans (ENNReal.ofReal_le_ofReal ?_))
    have h1 : A * γ ^ β * (v * k) ≤ θ * (v * k * R / Rb) := by
      have hγβ : 0 < γ ^ β := rpow_pos_of_pos hγ0 _
      have h2 : γ ^ β / (Cr * (2 * B) ^ β) ≤ R / Rb := by
        rw [div_le_div_iff₀ (mul_pos hCr (rpow_pos_of_pos (by linarith) _)) hRb0]
        refine (mul_le_mul_of_nonneg_left hRb hγβ.le).trans_eq ?_
        field_simp
      have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ θ * (v * k) by positivity)
      have e1 : A * γ ^ β * (v * k) = θ * (v * k) * (γ ^ β / (Cr * (2 * B) ^ β)) := by
        rw [hA]; ring
      have e2 : θ * (v * k * R / Rb) = θ * (v * k) * (R / Rb) := by ring
      rw [e1, e2]
      exact h3
    have hγD : γ ^ (3 / 10 : ℝ) ≤ D := by
      have h2 := rpow_le_rpow hγ0.le (min_le_right 1 (D ^ (10 / 3 : ℝ)))
        (show (0 : ℝ) ≤ 3 / 10 by norm_num)
      rw [← rpow_mul hD0.le] at h2
      norm_num at h2
      exact h2
    have h4 : γ * log C ≤ A * γ ^ β * ν / 2 := by
      have e : γ = γ ^ β * γ ^ (3 / 10 : ℝ) := by
        rw [← rpow_add hγ0, hβ]
        norm_num
      have h5 : D * log C ≤ A * ν / 2 := by
        have h6 : D * (log C + 1) = A * ν / 2 := by
          rw [hD]
          field_simp
        have := mul_le_mul_of_nonneg_left (show log C ≤ log C + 1 by linarith) hD0.le
        linarith
      have h7 := mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_right hγD hlC).trans h5) (rpow_nonneg hγ0.le β)
      calc γ * log C = γ ^ β * (γ ^ (3 / 10 : ℝ) * log C) := by rw [← mul_assoc, ← e]
        _ ≤ γ ^ β * (A * ν / 2) := h7
        _ = A * γ ^ β * ν / 2 := by ring
    have hCj : C ^ j ≤ C * exp (A * γ ^ β / 2 * (v * k)) := by
      have hC0 : 0 < C := one_pos.trans_le hC
      have e : C ^ j = exp (j * log C) := by rw [exp_nat_mul, exp_log hC0]
      have e2 : C * exp (A * γ ^ β / 2 * (v * k)) = exp (log C + A * γ ^ β / 2 * (v * k)) := by
        rw [exp_add, exp_log hC0]
      rw [e, e2]
      refine exp_le_exp.2 ?_
      have h5 := mul_le_mul_of_nonneg_right hjγ hlC
      have h6 := mul_le_mul_of_nonneg_right h4 hk0.le
      have h7 := mul_le_mul_of_nonneg_left hv
        (show 0 ≤ A * γ ^ β / 2 * k by
          have := rpow_nonneg hγ0.le β
          positivity)
      linarith
    have h8 : C ^ j * exp (-(θ * (v * k * R / Rb))) ≤ C * exp (-(A * γ ^ β / 2 * (v * k))) := by
      refine (mul_le_mul hCj (exp_le_exp.2 (neg_le_neg h1)) (exp_pos _).le
        (mul_nonneg (by linarith) (exp_pos _).le)).trans_eq ?_
      rw [mul_assoc, ← exp_add]
      congr 2
      ring
    refine h8.trans (mul_le_mul (by linarith) (hexp _ (min_le_right _ _)) (exp_pos _).le
      (by linarith))

end Ch2
end ProximityRoutesKPZ
