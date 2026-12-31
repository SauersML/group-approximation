/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ProximityRoutesKPZ.Ch2.LittleO
public import ProximityRoutesKPZ.Ch2.Records

/-!
# Chapter 2, §2: `T_s / s → 1` in mean, `q(s) = o(s)` and `R(t) = o(t)`
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Set Metric Filter Real
open scoped ENNReal Topology

namespace ProximityRoutesKPZ
namespace Ch2

universe u

/-- **The excess of the route length tends to zero in mean, the route lengths divided by `n` tend to
their limit `μ` in mean, and `q(n) = o(n)`.** -/
theorem exists_mu_qdev (E : Set ℂ → ℂ → ℂ → Prop) (hE : IsNetworkRule E) :
    ∃ μ : ℝ, 1 < μ ∧ ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (ω : Ω → Set ℂ), IsPoissonProcess P ω →
        Tendsto (fun s => (∫ a, tau E μ ω s a ∂P) / s) atTop (𝓝 1) ∧
        (∀ s : ℝ, 1 ≤ s → s ≤ ∫ a, tau E μ ω s a ∂P) ∧
        Tendsto (fun n : ℕ => ∫ a, |tau E μ ω n a / n - 1| ∂P) atTop (𝓝 0) ∧
        Tendsto (fun n : ℕ => qdev E μ P ω n / n) atTop (𝓝 0) := by
  obtain ⟨μ, hμ, hmu⟩ := exists_mu_dev.{u} E hE
  have hμ0 : 0 < μ := one_pos.trans hμ
  refine ⟨μ, hμ, fun Ω _ P _ ω hω => ?_⟩
  obtain ⟨hlim, hge⟩ := hmu Ω P ω hω
  refine ⟨hlim, fun s hs => (hge s hs).1, ?_⟩
  set T : ℕ → Ω → ℝ := fun n a => Rate.T E (ω a) 0 ((n : ℝ) : ℂ) with hT
  set m : ℕ → ℝ := fun n => ∫ a, T n a ∂P with hm
  have hTm : ∀ n, Measurable (T n) := fun n => Rate.measurable_T hω hE _ _
  have hTi : ∀ n, Integrable (T n) P := fun n => Rate.integrable_T hω hE _ _
  have hT0 : ∀ n a, 0 ≤ T n a := fun n a => Rate.T_nonneg _ _
  -- the mean
  have hmean : Tendsto (fun n : ℕ => m n / n) atTop (𝓝 μ) := by
    have h1 := (hlim.comp tendsto_natCast_atTop_atTop).const_mul μ
    rw [mul_one] at h1
    refine h1.congr fun n => ?_
    have e : ∫ a, tau E μ ω n a ∂P = m n / μ := integral_div _ _
    simp only [Function.comp_apply, e]
    rw [← mul_div_assoc, mul_div_cancel₀ _ hμ0.ne']
  -- the excess
  have iX : ∀ n : ℕ, Integrable (fun a => max (T n a / n - μ) 0) P := fun n =>
    (((hTi n).div_const _).sub (integrable_const _)).pos_part
  have hexc : Tendsto (fun n : ℕ => ∫ a, max (T n a / n - μ) 0 ∂P) atTop (𝓝 0) := by
    refine Metric.tendsto_atTop.2 fun η hη => ?_
    set ε : ℝ := η / 4 with hε
    have hε0 : 0 < ε := by positivity
    obtain ⟨s0, hs0, hb⟩ := exists_excess_bound.{u} E hE ε hε0
    obtain ⟨Cm, hCm, hmom⟩ := Rate.moments_T.{u}
    have hev : ∀ᶠ n : ℕ in atTop, s0 ≤ n ∧ m n / n ≤ μ + ε :=
      (eventually_ge_atTop s0).and (hmean.eventually_le_const (by linarith))
    obtain ⟨s, hss, hms⟩ := hev.exists
    obtain ⟨C, hC, hb⟩ := hb s hss
    have hs1 : 1 ≤ s := hs0.trans hss
    have hsR : (1 : ℝ) ≤ s := by exact_mod_cast hs1
    have hs0' : (0 : ℝ) < s := one_pos.trans_le hsR
    -- the error tends to zero
    have herr : Tendsto (fun n : ℕ => C / √((n / s : ℕ) : ℝ) + Cm * s / n) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ => √((n / s : ℕ) : ℝ)) atTop atTop :=
        tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp
          (Nat.tendsto_div_const_atTop (by omega)))
      have h2 := (tendsto_const_nhds (x := C)).div_atTop h1
      have h3 := tendsto_const_div_atTop_nhds_zero_nat (Cm * s)
      simpa using h2.add h3
    obtain ⟨N, hN⟩ := eventually_atTop.1 (herr.eventually_le_const hε0)
    refine ⟨max N s, fun n hn => ?_⟩
    have hns : s ≤ n := (le_max_right _ _).trans hn
    set k : ℕ := n / s with hk
    have hk1 : 1 ≤ k := (Nat.one_le_div_iff (by omega)).2 hns
    have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk1
    have hks : k * s ≤ n := Nat.div_mul_le_self n s
    have hrs : n ≤ k * s + s := by
      have h1 := Nat.mod_lt n (show 0 < s by omega)
      have h2 := Nat.div_add_mod n s
      rw [mul_comm, ← hk] at h2
      omega
    have hksR : (k : ℝ) * s ≤ n := by exact_mod_cast hks
    have hrsR : (n : ℝ) ≤ k * s + s := by exact_mod_cast hrs
    have hn0 : (0 : ℝ) < n := hs0'.trans_le (by exact_mod_cast hns)
    set R : Ω → ℝ := fun a => Rate.T E (ω a) (pt s k) ((n : ℝ) : ℂ) with hR
    have hRi : Integrable R P := Rate.integrable_T hω hE _ _
    have hRm : ∫ a, R a ∂P ≤ Cm * s := by
      refine (hmom Ω P ω hω E hE (pt s k) ((n : ℝ) : ℂ)).2.trans
        (mul_le_mul_of_nonneg_left (max_le ?_ hsR) hCm.le)
      have e : pt s n = pt s n := rfl
      rw [pt, Complex.dist_of_im_eq (by simp), Complex.ofReal_re, Complex.ofReal_re, Real.dist_eq,
        abs_le]
      constructor <;> linarith
    set D : Ω → ℝ := fun a => max (Rate.T E (ω a) 0 (pt s k)
      - k * ∫ b, Rate.T E (ω b) 0 ((s : ℝ) : ℂ) ∂P) 0 with hD
    have hDi : Integrable D P :=
      ((Rate.integrable_T hω hE _ _).sub (integrable_const _)).pos_part
    have hDb : ∫ a, D a ∂P ≤ ε * (k * s) + C * s * √k := hb Ω P ω hω k hk1
    have hks' : (k : ℝ) * m s ≤ (μ + ε) * n := by
      rw [div_le_iff₀ hs0'] at hms
      have h1 := mul_le_mul_of_nonneg_left hms (Nat.cast_nonneg (α := ℝ) k)
      have h2 := mul_le_mul_of_nonneg_left hksR (show 0 ≤ μ + ε by linarith)
      have e : (k : ℝ) * ((μ + ε) * s) = (μ + ε) * (k * s) := by ring
      linarith
    have key : ∀ᵐ a ∂P, max (T n a / n - μ) 0 ≤ (D a + R a + ε * n) / n := by
      filter_upwards [Rate.ae_triangle hω hE 0 (pt s k) ((n : ℝ) : ℂ)] with a ha
      have hD0 : 0 ≤ D a := le_max_right _ _
      have hR0 : 0 ≤ R a := Rate.T_nonneg _ _
      have h1 : Rate.T E (ω a) 0 (pt s k) - k * m s ≤ D a := le_max_left _ _
      have h2 : T n a ≤ Rate.T E (ω a) 0 (pt s k) + R a := ha
      have h3 : 0 ≤ (D a + R a + ε * n) / n := by positivity
      refine max_le ?_ h3
      rw [le_div_iff₀ hn0, sub_mul, div_mul_cancel₀ _ hn0.ne']
      linarith
    have iS : Integrable (fun a => D a + R a) P := hDi.add hRi
    have i2 : Integrable (fun a => (D a + R a + ε * n) / n) P :=
      (iS.add (integrable_const _)).div_const _
    have h1 := integral_mono_ae (iX n) i2 key
    rw [integral_div, integral_add iS (integrable_const _), integral_add hDi hRi] at h1
    simp only [integral_const, probReal_univ, one_smul] at h1
    have h2 := hN n ((le_max_left _ _).trans hn)
    have hsk : 0 < √(k : ℝ) := sqrt_pos.2 (by linarith)
    have h3 : C * s * √k ≤ n * (C / √k) := by
      have e : (k : ℝ) * s * (C / √k) = C * s * √k := by
        rw [mul_div_assoc', div_eq_iff hsk.ne']
        have := mul_self_sqrt (Nat.cast_nonneg (α := ℝ) k)
        linear_combination (-(C * (s : ℝ))) * this
      rw [← e]
      exact mul_le_mul_of_nonneg_right hksR (by positivity)
    have h4 : (ε * (k * s) + C * s * √k + Cm * s + ε * n) / n ≤ 3 * ε := by
      rw [div_le_iff₀ hn0]
      have h5 := mul_le_mul_of_nonneg_left h2 hn0.le
      rw [← hk, mul_add, mul_div_cancel₀ _ hn0.ne'] at h5
      have h6 := mul_le_mul_of_nonneg_left hksR hε0.le
      linarith
    have h7 : ∫ a, max (T n a / n - μ) 0 ∂P ≤ 3 * ε := by
      refine h1.trans (le_trans ?_ h4)
      gcongr
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun a => le_max_right _ _)]
    linarith
  -- convergence in mean
  have iZ : ∀ n : ℕ, Integrable (fun a => |T n a / n - μ|) P := fun n =>
    (((hTi n).div_const _).sub (integrable_const _)).abs
  have hL1 : Tendsto (fun n : ℕ => ∫ a, |T n a / n - μ| ∂P) atTop (𝓝 0) := by
    have e : ∀ n : ℕ, ∫ a, |T n a / n - μ| ∂P
        = 2 * ∫ a, max (T n a / n - μ) 0 ∂P - (m n / n - μ) := by
      intro n
      have i1 : Integrable (fun a => T n a / n - μ) P :=
        ((hTi n).div_const _).sub (integrable_const _)
      have h1 : ∫ a, (T n a / n - μ) ∂P = m n / n - μ := by
        rw [integral_sub ((hTi n).div_const _) (integrable_const _), integral_div]
        simp [hm]
      rw [← h1, ← integral_const_mul, ← integral_sub ((iX n).const_mul 2) i1]
      refine integral_congr_ae (ae_of_all _ fun a => ?_)
      change |T n a / n - μ| = 2 * max (T n a / n - μ) 0 - (T n a / n - μ)
      rcases le_total 0 (T n a / n - μ) with h | h
      · rw [max_eq_left h, abs_of_nonneg h]; ring
      · rw [max_eq_right h, abs_of_nonpos h]; ring
    have h1 := (hexc.const_mul 2).sub (hmean.sub_const μ)
    rw [sub_self, mul_zero, sub_zero] at h1
    exact h1.congr fun n => (e n).symm
  set Z : ℕ → Ω → ℝ := fun n a => |tau E μ ω n a / n - 1| with hZ
  have hZm : ∀ n : ℕ, Measurable (Z n) := fun n => by
    refine continuous_abs.measurable.comp (Measurable.sub_const ?_ _)
    exact (measurable_tau hω hE μ n).div_const _
  have hZle : ∀ (n : ℕ) a, Z n a ≤ |T n a / n - μ| := by
    intro n a
    have e : tau E μ ω n a / n - 1 = (T n a / n - μ) / μ := by
      change T n a / μ / n - 1 = (T n a / n - μ) / μ
      field_simp
    change |tau E μ ω n a / n - 1| ≤ _
    rw [e, abs_div, abs_of_pos hμ0]
    exact div_le_self (abs_nonneg _) hμ.le
  have iZ' : ∀ n, Integrable (Z n) P := fun n =>
    (iZ n).mono' (hZm n).aestronglyMeasurable (ae_of_all _ fun a => by
      rw [norm_eq_abs, abs_of_nonneg (show 0 ≤ Z n a from abs_nonneg _)]
      exact hZle n a)
  have hZlim : Tendsto (fun n => ∫ a, Z n a ∂P) atTop (𝓝 0) :=
    squeeze_zero (fun n => integral_nonneg fun a => abs_nonneg _)
      (fun n => integral_mono (iZ' n) (iZ n) (hZle n)) hL1
  refine ⟨hZlim, ?_⟩
  -- the norm
  obtain ⟨K, B, c, hK, hB, hc, hb⟩ := Linear.exists_linear_bound
  obtain ⟨C, hC, htail⟩ := exists_expBound_of_tail.{u} hK hB.le hc
  have hX : ∀ n : ℕ, ExpBound P (fun a => max (T n a - K * n) 0) C := by
    intro n
    have h1 := htail Ω P (fun a => max (T n a - K * n) 0) 0 (((hTm n).sub_const _).max
      measurable_const) (fun a => le_max_right _ _) le_rfl fun t ht => by
        refine (measure_mono (show {a | K * (0 + t) < max (T n a - K * n) 0}
          ⊆ {a | K * (dist (0 : ℂ) ((n : ℝ) : ℂ) + t) < T n a} from
            fun a (ha : K * (0 + t) < max (T n a - K * n) 0) => ?_)).trans
          (hb Ω P ω hω E hE 0 ((n : ℝ) : ℂ) t ht)
        have e : dist (0 : ℂ) ((n : ℝ) : ℂ) = n := by
          rw [dist_zero_left, Complex.norm_real, norm_of_nonneg (Nat.cast_nonneg _)]
        change K * (dist (0 : ℂ) ((n : ℝ) : ℂ) + t) < T n a
        rw [e]
        rw [zero_add] at ha
        have h0 : 0 < K * t := mul_pos hK (by linarith)
        rcases lt_max_iff.1 ha with h | h
        · rw [mul_add]; linarith
        · linarith
    rw [zero_add, mul_one] at h1
    exact h1
  refine Metric.tendsto_atTop.2 fun η hη => ?_
  set ε : ℝ := η / 2 with hε
  have hε0 : 0 < ε := by positivity
  set l : ℝ := 1 / ε with hl
  have hl0 : 0 < l := by positivity
  set Ml : ℝ := exp (2 * l) * (2 * exp (2 * l * K)) with hMl
  have hMl0 : 0 < Ml := by positivity
  set δ : ℝ := log (5 / 4) / l with hδ
  have hδ0 : 0 < δ := div_pos (log_pos (by norm_num)) hl0
  set R : ℝ := 2 * Ml with hR
  have hR0 : 0 < R := by positivity
  have hsmall : Tendsto (fun n => R / δ * ∫ a, Z n a ∂P) atTop (𝓝 0) := by
    simpa using hZlim.const_mul (R / δ)
  have hev : ∀ᶠ n : ℕ in atTop, 1 ≤ n ∧ 2 * l * C ≤ n ∧ R / δ * ∫ a, Z n a ∂P ≤ 1 / 8 :=
    (eventually_ge_atTop 1).and ((tendsto_natCast_atTop_atTop.eventually_ge_atTop _).and
      (hsmall.eventually_le_const (by norm_num)))
  obtain ⟨N, hN⟩ := eventually_atTop.1 hev
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨hn1, hnC, hnZ⟩ := hN n hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  -- a larger exponential moment
  have h2 : ∀ a, exp (2 * l * Z n a)
      ≤ exp (2 * l) * (exp (2 * l * K) * exp (|max (T n a - K * n) 0| / C)) := by
    intro a
    have hX0 : 0 ≤ max (T n a - K * n) 0 := le_max_right _ _
    rw [abs_of_nonneg hX0, ← exp_add, ← exp_add]
    refine exp_le_exp.2 ?_
    have hZ1 : Z n a ≤ T n a / n + 1 := by
      have t0 : 0 ≤ tau E μ ω n a / n := div_nonneg (div_nonneg (hT0 n a) hμ0.le) hn0.le
      have t1 : tau E μ ω n a / n ≤ T n a / n :=
        div_le_div_of_nonneg_right (div_le_self (hT0 n a) hμ.le) hn0.le
      change |tau E μ ω n a / n - 1| ≤ _
      rw [abs_le]
      constructor <;> linarith
    have h3 : T n a / n ≤ K + max (T n a - K * n) 0 / n := by
      rw [div_le_iff₀ hn0, add_mul, div_mul_cancel₀ _ hn0.ne']
      linarith [le_max_left (T n a - K * n) 0]
    have h4 : 2 * l * (max (T n a - K * n) 0 / n) ≤ max (T n a - K * n) 0 / C := by
      rw [← mul_div_assoc, div_le_div_iff₀ hn0 hC]
      have := mul_le_mul_of_nonneg_left hnC hX0
      linarith
    have h5 := mul_le_mul_of_nonneg_left (hZ1.trans (add_le_add h3 le_rfl))
      (show 0 ≤ 2 * l by positivity)
    rw [mul_add, mul_add, mul_one] at h5
    linarith
  have i2 : Integrable (fun a => exp (2 * l) * (exp (2 * l * K)
      * exp (|max (T n a - K * n) 0| / C))) P :=
    ((hX n).integrable.const_mul _).const_mul _
  have hZ2 : Integrable (fun a => exp (2 * l * Z n a)) P :=
    i2.mono' (measurable_exp.comp ((hZm n).const_mul _)).aestronglyMeasurable
      (ae_of_all _ fun a => by rw [norm_eq_abs, abs_exp]; exact h2 a)
  have h2I : ∫ a, exp (2 * l * Z n a) ∂P ≤ Ml := by
    refine (integral_mono hZ2 i2 h2).trans ?_
    rw [integral_const_mul, integral_const_mul]
    have := mul_le_mul_of_nonneg_left (hX n).le_two
      (show 0 ≤ exp (2 * l) * exp (2 * l * K) by positivity)
    rw [hMl]
    linarith
  -- the norm is at most `ε n`
  have h1 : ∀ a, exp (l * Z n a)
      ≤ 5 / 4 + exp (2 * l * Z n a) / (4 * R) + R / δ * Z n a := by
    intro a
    have hZ0 : 0 ≤ Z n a := abs_nonneg _
    have p1 : 0 ≤ exp (2 * l * Z n a) / (4 * R) := by positivity
    have p2 : 0 ≤ R / δ * Z n a := by positivity
    rcases le_total (Z n a) δ with h | h
    · have h3 : exp (l * Z n a) ≤ 5 / 4 := by
        have h4 := mul_le_mul_of_nonneg_left h hl0.le
        rw [hδ, mul_div_cancel₀ _ hl0.ne'] at h4
        exact (exp_le_exp.2 h4).trans_eq (exp_log (by norm_num))
      linarith
    · set W := exp (l * Z n a) with hW
      have e : exp (2 * l * Z n a) = W ^ 2 := by
        rw [hW, pow_two, ← exp_add]
        ring_nf
      have h3 : W ≤ W ^ 2 / (4 * R) + R := by
        have e2 : W ^ 2 / (4 * R) + R - W = (W - 2 * R) ^ 2 / (4 * R) := by
          field_simp
          ring
        have : 0 ≤ (W - 2 * R) ^ 2 / (4 * R) := by positivity
        linarith
      have h4 : R ≤ R / δ * Z n a := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hδ0]
        exact mul_le_mul_of_nonneg_left h hR0.le
      rw [e]
      linarith
  have i3 : Integrable (fun a => 5 / 4 + exp (2 * l * Z n a) / (4 * R)) P :=
    (integrable_const _).add (hZ2.div_const _)
  have i4 : Integrable (fun a => 5 / 4 + exp (2 * l * Z n a) / (4 * R) + R / δ * Z n a) P :=
    i3.add ((iZ' n).const_mul _)
  have hZ1 : Integrable (fun a => exp (l * Z n a)) P :=
    i4.mono' (measurable_exp.comp ((hZm n).const_mul _)).aestronglyMeasurable
      (ae_of_all _ fun a => by rw [norm_eq_abs, abs_exp]; exact h1 a)
  have h1I : ∫ a, exp (l * Z n a) ∂P ≤ 2 := by
    refine (integral_mono hZ1 i4 h1).trans ?_
    rw [integral_add i3 ((iZ' n).const_mul _), integral_add (integrable_const _) (hZ2.div_const _)]
    simp only [integral_const, probReal_univ, one_smul]
    have h3 : ∫ a, exp (2 * l * Z n a) / (4 * R) ∂P ≤ 1 / 8 := by
      rw [integral_div, div_le_iff₀ (by positivity)]
      have : (1 : ℝ) / 8 * (4 * R) = Ml := by rw [hR]; ring
      linarith
    have h4 : ∫ a, R / δ * Z n a ∂P ≤ 1 / 8 := by
      rw [integral_const_mul]
      exact hnZ
    linarith
  have e : ∀ a, |tau E μ ω n a - n| / (ε * n) = l * Z n a := by
    intro a
    have e1 : tau E μ ω n a - n = (tau E μ ω n a / n - 1) * n := by field_simp
    change _ = l * |tau E μ ω n a / n - 1|
    rw [e1, abs_mul, abs_of_pos hn0, hl]
    field_simp
  have hbound : ExpBound P (fun a => tau E μ ω n a - n) (ε * n) := by
    refine ⟨mul_pos hε0 hn0,
      ((measurable_tau hω hE μ n).sub_const _).aestronglyMeasurable, ?_, ?_⟩
    · simp only [e]
      exact hZ1
    · simp only [e]
      exact h1I
  have h3 : qdev E μ P ω n ≤ ε * n := hbound.expNorm_le
  have h4 : 0 ≤ qdev E μ P ω n := expNorm_nonneg
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg h4 hn0.le)]
  have h5 : qdev E μ P ω n / n ≤ ε := (div_le_iff₀ hn0).2 h3
  linarith

/-- **`R(t) = o(t)`.** -/
theorem exists_mu_Rq (E : Set ℂ → ℂ → ℂ → Prop) (hE : IsNetworkRule E) :
    ∃ μ : ℝ, 1 < μ ∧ ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (ω : Ω → Set ℂ), IsPoissonProcess P ω →
        Tendsto (fun t => Rq (fun n : ℕ => qdev E μ P ω n) (1 / 100) t / t) atTop (𝓝 0) := by
  obtain ⟨μ, hμ, h⟩ := exists_mu_qdev.{u} E hE
  exact ⟨μ, hμ, fun Ω _ P _ ω hω =>
    tendsto_Rq_div (by norm_num) (by norm_num) (h Ω P ω hω).2.2.2⟩

end Ch2
end ProximityRoutesKPZ
