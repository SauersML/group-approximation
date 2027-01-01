/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ProximityRoutesKPZ.Ch3.Bands
public import ProximityRoutesKPZ.Ch2.Flat
public import ProximityRoutesKPZ.Ch2.Cor52

/-!
# Chapter 3, Theorem 5.1: from the variance of differences to `q(n) ≤ C n^(1/3)`

This is a step of the proof, not a result by itself: the bound on the variance of the difference
of the costs from two sources is Corollary 4.2 of the chapter.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Set Metric Filter Real
open ProximityRoutesKPZ.Cut ProximityRoutesKPZ.Cells ProximityRoutesKPZ.Ch2
open scoped ENNReal Topology

namespace ProximityRoutesKPZ
namespace Ch3

universe u

lemma int_of_lint {X : Type*} [MeasurableSpace X] {m : Measure X} {f : X → ℝ} {B : ℝ}
    (hm : AEStronglyMeasurable f m) (h0 : ∀ x, 0 ≤ f x) (hB : 0 ≤ B)
    (h : ∫⁻ x, ENNReal.ofReal (f x) ∂m ≤ ENNReal.ofReal B) :
    Integrable f m ∧ ∫ x, f x ∂m ≤ B := by
  have i : Integrable f m :=
    ⟨hm, (hasFiniteIntegral_iff_ofReal (ae_of_all _ h0)).2 (h.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨i, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal i (ae_of_all _ h0)] at h
  exact (ENNReal.ofReal_le_ofReal_iff hB).1 h

lemma abs_le_sq_add {x Q : ℝ} (hQ : 0 < Q) : |x| ≤ Q + x ^ 4 / Q ^ 3 := by
  rcases le_total |x| Q with h | h
  · have : 0 ≤ x ^ 4 / Q ^ 3 := by positivity
    linarith
  · have h1 : |x| ≤ x ^ 4 / Q ^ 3 := by
      rw [le_div_iff₀ (by positivity), show x ^ 4 = |x| * |x| ^ 3 by
        rw [← pow_succ', Even.pow_abs (by decide)]]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hQ.le h 3) (abs_nonneg _)
    linarith

lemma sq_le_sq_add {x Q : ℝ} (hQ : 0 < Q) : x ^ 2 ≤ Q ^ 2 + x ^ 4 / Q ^ 2 := by
  have e : x ^ 4 = (x ^ 2) ^ 2 := by ring
  have h : x ^ 2 * Q ^ 2 ≤ Q ^ 2 * Q ^ 2 + (x ^ 2) ^ 2 := by
    nlinarith [sq_nonneg (x ^ 2 - Q ^ 2), sq_nonneg x, sq_nonneg Q]
  rw [e, ← sub_le_iff_le_add', le_div_iff₀ (by positivity)]
  linarith

lemma sq_le_cut {x l : ℝ} (hl : 0 < l) : x ^ 2 ≤ l * |x| + x ^ 4 / l ^ 2 := by
  rcases le_total |x| l with h | h
  · have h1 : x ^ 2 ≤ l * |x| := by
      rw [← sq_abs, pow_two]
      exact mul_le_mul_of_nonneg_right h (abs_nonneg _)
    have : 0 ≤ x ^ 4 / l ^ 2 := by positivity
    linarith
  · have h1 : x ^ 2 ≤ x ^ 4 / l ^ 2 := by
      rw [le_div_iff₀ (by positivity), show x ^ 4 = x ^ 2 * x ^ 2 by ring]
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      rw [← sq_abs x]
      exact pow_le_pow_left₀ hl.le h 2
    have : 0 ≤ l * |x| := mul_nonneg hl.le (abs_nonneg _)
    linarith

lemma abs_mul_le_weighted {x y k : ℝ} (hk : 0 < k) :
    |x * y| ≤ x ^ 2 / (2 * k) + k * y ^ 2 / 2 := by
  have e : x ^ 2 / (2 * k) + k * y ^ 2 / 2 - |x * y| = (|x| - k * |y|) ^ 2 / (2 * k) := by
    rw [abs_mul, ← sq_abs x, ← sq_abs y]
    field_simp
    ring
  have : 0 ≤ (|x| - k * |y|) ^ 2 / (2 * k) := by positivity
  linarith

lemma add_pow_four_le (x y : ℝ) : (x + y) ^ 4 ≤ 8 * (x ^ 4 + y ^ 4) := by
  have h1 : (x + y) ^ 2 ≤ 2 * (x ^ 2 + y ^ 2) := by nlinarith [sq_nonneg (x - y)]
  have h2 := pow_le_pow_left₀ (sq_nonneg _) h1 2
  have h3 : (x ^ 2 + y ^ 2) ^ 2 ≤ 2 * (x ^ 4 + y ^ 4) := by
    nlinarith [sq_nonneg (x ^ 2 - y ^ 2)]
  have e : (x + y) ^ 4 = ((x + y) ^ 2) ^ 2 := by ring
  rw [e]
  linarith [show (2 * (x ^ 2 + y ^ 2)) ^ 2 = 4 * (x ^ 2 + y ^ 2) ^ 2 by ring]

set_option maxHeartbeats 6400000 in
/-- **Theorem 5.1**, given the variance of differences. -/
theorem upper_of_variance (E : Set ℂ → ℂ → ℂ → Prop) (hE : IsNetworkRule E) (μ : ℝ)
    (hμ : 1 ≤ μ) (K : ℝ) (hK : 1 ≤ K) (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (ω : Ω → Set ℂ) (hω : IsPoissonProcess P ω)
    (hqo : Tendsto (fun n : ℕ => qdev E μ P ω n / n) atTop (𝓝 0))
    (hr : ∃ Cr : ℝ, 0 < Cr ∧ ∀ s t : ℝ, 1 ≤ s → s ≤ t →
      Rq (fun n : ℕ => qdev E μ P ω n) (1 / 3) t
        ≤ Cr * (t / s) ^ (7 / 10 : ℝ) * Rq (fun n : ℕ => qdev E μ P ω n) (1 / 3) s)
    (hvar : ∃ Cv : ℝ, 0 < Cv ∧ ∀ n b : ℕ, 1 ≤ n →
      ∫⁻ a, ENNReal.ofReal ((toRight ⟨E, ω a, n, μ, K⟩ 0
          - toRight ⟨E, ω a, n, μ, K⟩ ⟨0, b⟩) ^ 2) ∂P ≤ ENNReal.ofReal (Cv * (b + 1))) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → qdev E μ P ω n ≤ C * (n : ℝ) ^ (1 / 3 : ℝ) := by
  set q : ℕ → ℝ := fun n => qdev E μ P ω n with hq
  by_contra hcon
  have unb : ∀ c : ℝ, ∃ u : ℕ, 1 ≤ u ∧ c < q u * (u : ℝ) ^ (-(1 / 3) : ℝ) := by
    intro c
    by_contra h
    refine hcon ⟨max c 1, lt_max_of_lt_right one_pos, fun n hn => ?_⟩
    have n0 : (0 : ℝ) < n := by exact_mod_cast hn
    have h1 : q n * (n : ℝ) ^ (-(1 / 3) : ℝ) ≤ c := not_lt.1 fun h2 => h ⟨n, hn, h2⟩
    rw [rpow_neg n0.le, ← div_eq_mul_inv, div_le_iff₀ (rpow_pos_of_pos n0 _)] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (rpow_nonneg n0.le _))
  obtain ⟨Cv, hCv, hvar⟩ := hvar
  obtain ⟨C, c, p, c1, hC, hc, hp, hc1, ⟨n0, hmom⟩, hflat⟩ :=
    exists_flat.{u} E hE (1 / 3) (by norm_num) le_rfl μ hμ K hK Ω P ω hω hqo hr
  obtain ⟨Cm, n2, hCm, hmean⟩ := exists_mean_cross.{u} E hE (1 / 3) (by norm_num) le_rfl μ hμ K
    hK Ω P ω hω hr (1 / 6) (by norm_num) (by norm_num)
  -- the constants
  set M4 : ℝ := 8 * (C + (C + 1) ^ 4) with hM4
  have M40 : 0 < M4 := by positivity
  set η : ℝ := (p * c1 ^ 2 / (16 * (2 + M4))) ^ 2 with hη
  have η0 : 0 < η := by positivity
  set T : ℝ := max 1 (32 * C / η) with hT
  have T1 : 1 ≤ T := le_max_left _ _
  have T0 : 0 < T := by linarith
  set S : ℝ := max 1 (24 * T * C / η) with hS
  have S1 : 1 ≤ S := le_max_left _ _
  have S0 : 0 < S := by linarith
  set β0 : ℝ := η / (24 * T * S) with hβ0
  have β00 : 0 < β0 := by positivity
  obtain ⟨H, H80, Hb⟩ : ∃ H : ℝ, 80 ≤ H ∧ C * exp (-c * H ^ 2) ≤ β0 / 3 := by
    have t := (tendsto_exp_atBot.comp ((tendsto_pow_atTop two_ne_zero).const_mul_atTop_of_neg
      (neg_lt_zero.2 hc))).const_mul C
    rw [mul_zero] at t
    obtain ⟨H, h1, h2⟩ := ((eventually_ge_atTop (80 : ℝ)).and
      (t.eventually_le_const (show 0 < β0 / 3 by linarith))).exists
    exact ⟨H, h1, h2⟩
  have H0 : 0 < H := by linarith
  obtain ⟨n1, hbad⟩ := hflat H H80 (β0 / 3) (by linarith)
  set Mb : ℝ := max 1 (96 * Cv * H / (p * c1 ^ 2)) with hMb
  have Mb1 : 1 ≤ Mb := le_max_left _ _
  -- large widths
  have large : ∀ᶠ s : ℝ in atTop, (10 : ℝ) ^ 12 ≤ s ∧ Rq q (1 / 3) s / s ≤ 1 ∧
      (2 * H + 11) ^ 2 * 41 ^ 2 * (s ^ 2 * exp (-1 * s ^ (1 / 6 : ℝ))) ≤ β0 / 3 ∧
      2 * Cm / c1 ≤ s ^ (1 / 6 : ℝ) ∧
      max (12 * T / η) (32 * Cv / (p * c1 ^ 2) + 1) ≤ s ^ (1 / 3 : ℝ) := by
    have t2 : ∀ᶠ s : ℝ in atTop, Rq q (1 / 3) s / s ≤ 1 :=
      (tendsto_Rq_div (q := q) (α := 1 / 3) (by norm_num) (by norm_num) hqo).eventually_le_const
        one_pos
    have t3 : ∀ᶠ s : ℝ in atTop,
        (2 * H + 11) ^ 2 * 41 ^ 2 * (s ^ 2 * exp (-1 * s ^ (1 / 6 : ℝ))) ≤ β0 / 3 := by
      have t := (tendsto_pow_mul_exp_rpow 2 one_pos
        (show (0 : ℝ) < 1 / 6 by norm_num)).const_mul ((2 * H + 11) ^ 2 * 41 ^ 2)
      rw [mul_zero] at t
      exact t.eventually_le_const (by linarith)
    filter_upwards [eventually_ge_atTop ((10 : ℝ) ^ 12), t2, t3,
      (tendsto_rpow_atTop (show (0 : ℝ) < 1 / 6 by norm_num)).eventually_ge_atTop (2 * Cm / c1),
      (tendsto_rpow_atTop (show (0 : ℝ) < 1 / 3 by norm_num)).eventually_ge_atTop
        (max (12 * T / η) (32 * Cv / (p * c1 ^ 2) + 1))] with s a b c d e
    exact ⟨a, b, c, d, e⟩
  obtain ⟨N, hN⟩ := eventually_atTop.1 (tendsto_natCast_atTop_atTop.eventually large)
  obtain ⟨u, hu, huM⟩ := unb Mb
  obtain ⟨n, hnN, hrec⟩ := exists_record_ge (α := 1 / 3) unb (max (max (max N n0) (max n1 n2)) u)
  obtain ⟨⟨⟨nN, nn0⟩, nn1, nn2⟩, nu⟩ : ((N ≤ n ∧ n0 ≤ n) ∧ n1 ≤ n ∧ n2 ≤ n) ∧ u ≤ n := by
    simpa only [max_le_iff] using hnN
  obtain ⟨hs12, hRs, hocc, hδ6, hbig⟩ := hN n nN
  set s : ℝ := (n : ℝ) with hs
  have s0 : 0 < s := lt_of_lt_of_le (by positivity) hs12
  have s1 : 1 ≤ s := le_trans (one_le_pow₀ (by norm_num)) hs12
  have n1' : 1 ≤ n := by exact_mod_cast (show (1 : ℝ) ≤ (n : ℝ) from s1)
  set Q : ℝ := Rq q (1 / 3) s with hQ
  have Qlow : s ^ (1 / 3 : ℝ) ≤ Q := rpow_le_Rq s0.le
  have Q1 : 1 ≤ Q := (one_le_rpow s1 (by norm_num)).trans Qlow
  have Q0 : 0 < Q := by linarith
  have Qs : Q ≤ s := by
    have := (div_le_one s0).1 hRs
    exact this
  have QM : Mb * s ^ (1 / 3 : ℝ) ≤ Q := by
    have h1 : Mb ≤ Mq q (1 / 3) s :=
      huM.le.trans (le_Mq hu (by rw [hs, Nat.floor_natCast]; exact nu))
    rw [hQ, Rq, mul_comm Mb]
    exact mul_le_mul_of_nonneg_left h1 (rpow_nonneg s0.le _)
  set W : ℝ := √(s * Q) with hW
  have W2 : W ^ 2 = s * Q := sq_sqrt (mul_pos s0 Q0).le
  have W0 : 0 < W := sqrt_pos.2 (mul_pos s0 Q0)
  have QW : Q ≤ W := by
    refine (pow_le_pow_iff_left₀ Q0.le W0.le two_ne_zero).1 ?_
    rw [W2, pow_two]
    exact mul_le_mul_of_nonneg_right Qs Q0.le
  have Ws : W ≤ s := by
    refine (pow_le_pow_iff_left₀ W0.le s0.le two_ne_zero).1 ?_
    rw [W2, pow_two]
    exact mul_le_mul_of_nonneg_left Qs s0.le
  have WQ : Mb * W ≤ Q ^ 2 := by
    refine (pow_le_pow_iff_left₀ (by positivity) (sq_nonneg _) two_ne_zero).1 ?_
    rw [mul_pow, W2]
    have h1 := pow_le_pow_left₀ (by positivity) QM 3
    have e : (s ^ (1 / 3 : ℝ)) ^ 3 = s := by
      rw [← rpow_natCast, ← rpow_mul s0.le]
      norm_num
    rw [mul_pow, e] at h1
    have h2 : Mb ^ 2 * s ≤ Q ^ 3 :=
      le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ Mb1 (by norm_num : 2 ≤ 3)) s0.le) h1
    have h3 := mul_le_mul_of_nonneg_right h2 Q0.le
    have e1 : Mb ^ 2 * s * Q = Mb ^ 2 * (s * Q) := by ring
    have e2 : Q ^ 3 * Q = (Q ^ 2) ^ 2 := by ring
    linarith
  -- the band and the second source
  set b : ℕ := ⌈6 * H * W⌉₊ with hb
  have hblo : 6 * H * W ≤ b := Nat.le_ceil _
  have hbhi : (b : ℝ) ≤ 6 * H * W + 1 :=
    (Nat.ceil_lt_add_one (show 0 ≤ 6 * H * W by positivity)).le
  set o : ℂ := ⟨0, b⟩ with ho
  have or0 : o.re = 0 := rfl
  set U0 : Set ℂ := {z | |z.im| ≤ 2 * H * W} with hU0
  set U1 : Set ℂ := {z | |z.im - b| ≤ 2 * H * W} with hU1
  have U0m : MeasurableSet U0 :=
    (isClosed_le (continuous_abs.comp Complex.continuous_im) continuous_const).measurableSet
  have U1m : MeasurableSet U1 :=
    (isClosed_le (continuous_abs.comp (Complex.continuous_im.sub continuous_const))
      continuous_const).measurableSet
  have disj : Disjoint U0 U1 := by
    refine disjoint_left.2 fun z h0 h1 => ?_
    have a0 := (abs_le.1 (show |z.im| ≤ 2 * H * W from h0)).2
    have a1 := (abs_le.1 (show |z.im - b| ≤ 2 * H * W from h1)).1
    have : 0 < H * W := mul_pos H0 W0
    nlinarith
  have hv : Valid ⟨E, ∅, s, μ, K⟩ := ⟨hμ, hK, s0.le⟩
  have hval : ∀ V : Set ℂ, Valid ⟨E, V, s, μ, K⟩ := fun _ => ⟨hμ, hK, s0.le⟩
  have rp : Meas.RandomPoints ω := ⟨hω.locallyFinite, hω.measurable_count⟩
  have xs : ∀ x : ℂ, x.re = 0 → 0 ≤ x.re ∧ x.re ≤ s := fun x hx => ⟨hx.ge, hx.le.trans s0.le⟩
  have mix0 := Law.isPoisson_mix hω U0m
  have mix1 := Law.isPoisson_mix hω U1m
  -- the four costs, centred at the width
  set X : Ω → ℝ := fun a => level ⟨E, ω a, s, μ, K⟩ (rightFace s) 0 0 - s with hX
  set Y : Ω → ℝ := fun a => level ⟨E, ω a, s, μ, K⟩ (rightFace s) o 0 - s with hY
  set Xs : Ω × Ω → ℝ := fun t =>
    level ⟨E, Law.mix U0 (ω t.1) (ω t.2), s, μ, K⟩ (rightFace s) 0 0 - s with hXs
  set Ys : Ω × Ω → ℝ := fun t =>
    level ⟨E, Law.mix U1 (ω t.1) (ω t.2), s, μ, K⟩ (rightFace s) o 0 - s with hYs
  have Xm : Measurable X := (measurable_level (f := id) rp hE hv (isClosed_rightFace s)
    measurable_id measurable_const measurable_const fun _ => xs 0 Complex.zero_re).sub_const s
  have Ym : Measurable Y := (measurable_level (f := id) rp hE hv (isClosed_rightFace s)
    measurable_id measurable_const measurable_const fun _ => xs o or0).sub_const s
  have Xsm : Measurable Xs := (measurable_level_mix U0m hω.locallyFinite
    (fun A hA hAb _ => hω.measurable_count A hA hAb) rp hE hv (xs 0 Complex.zero_re)).sub_const s
  have Ysm : Measurable Ys := (measurable_level_mix U1m hω.locallyFinite
    (fun A hA hAb _ => hω.measurable_count A hA hAb) rp hE hv (xs o or0)).sub_const s
  have Xs0 : @Measurable (Ω × Ω) ℝ (@Prod.instMeasurableSpace Ω Ω (inSigma ω U0) _) _ Xs :=
    (@measurable_level_mix E s μ K Ω Ω (inSigma ω U0) _ ω ω U0 U0m hω.locallyFinite
      (fun A hA hAb hAU => measurable_count_inSigma U0 A hA hAb hAU) rp hE hv 0
      (xs 0 Complex.zero_re)).sub_const s
  have Ys1 : @Measurable (Ω × Ω) ℝ (@Prod.instMeasurableSpace Ω Ω (inSigma ω U1) _) _ Ys :=
    (@measurable_level_mix E s μ K Ω Ω (inSigma ω U1) _ ω ω U1 U1m hω.locallyFinite
      (fun A hA hAb hAU => measurable_count_inSigma U1 A hA hAb hAU) rp hE hv o
      (xs o or0)).sub_const s
  -- they have the same law
  set F : Ω → ℝ := fun a => toRight ⟨E, ω a, s, μ, K⟩ 0 with hF
  have eX : ∀ᵐ a ∂P, X a = F a - s := by
    filter_upwards [ae_level hω hE hv Complex.zero_re] with a ha
    simp only [hX, hF, ha]
  have eY : ∀ᵐ a ∂P, Y a = toRight ⟨E, ω a, s, μ, K⟩ o - s := by
    filter_upwards [ae_level hω hE hv or0] with a ha
    simp only [hY, ha]
  have eXs : ∀ᵐ t ∂(P.prod P), Xs t
      = toRight ⟨E, Law.mix U0 (ω t.1) (ω t.2), s, μ, K⟩ 0 - s := by
    filter_upwards [ae_level mix0 hE hv Complex.zero_re] with a ha
    simp only [hXs, ha]
  have eYs : ∀ᵐ t ∂(P.prod P), Ys t
      = toRight ⟨E, Law.mix U1 (ω t.1) (ω t.2), s, μ, K⟩ o - s := by
    filter_upwards [ae_level mix1 hE hv or0] with a ha
    simp only [hYs, ha]
  have law : ∀ G : ℝ → ℝ≥0∞, Measurable G →
      ∫⁻ a, G (Y a) ∂P = ∫⁻ a, G (X a) ∂P ∧
      ∫⁻ t, G (Xs t) ∂(P.prod P) = ∫⁻ a, G (X a) ∂P ∧
      ∫⁻ t, G (Ys t) ∂(P.prod P) = ∫⁻ a, G (X a) ∂P := by
    intro G hG
    have Gs : Measurable fun x => G (x - s) := hG.comp (measurable_id.sub_const s)
    have base : ∫⁻ a, G (X a) ∂P = ∫⁻ a, G (F a - s) ∂P :=
      lintegral_congr_ae (eX.mono fun a ha => congrArg G ha)
    rw [base]
    refine ⟨?_, ?_, ?_⟩
    · rw [lintegral_congr_ae (eY.mono fun a ha => congrArg G ha)]
      exact lintegral_toRight_law hω hω hE hv or0 _ Gs
    · rw [lintegral_congr_ae (eXs.mono fun a ha => congrArg G ha)]
      exact lintegral_toRight_law hω mix0 hE hv Complex.zero_re _ Gs
    · rw [lintegral_congr_ae (eYs.mono fun a ha => congrArg G ha)]
      exact lintegral_toRight_law hω mix1 hE hv or0 _ Gs
  -- the fourth moment
  have m4 : ∫⁻ a, ENNReal.ofReal (X a ^ 4) ∂P ≤ ENNReal.ofReal (C * Q ^ 4) := by
    refine le_trans (le_of_eq ?_) (hmom n nn0).1
    refine lintegral_congr_ae (eX.mono fun a ha => ?_)
    change ENNReal.ofReal (X a ^ 4) = ENNReal.ofReal (|F a - s| ^ 4)
    rw [ha, Even.pow_abs (by decide)]
  have CQ : 0 ≤ C * Q ^ 4 := by positivity
  have pow4 : Measurable fun x : ℝ => ENNReal.ofReal (x ^ 4) :=
    (measurable_id.pow_const 4).ennreal_ofReal
  obtain ⟨X4i, X4b⟩ := int_of_lint (Xm.pow_const 4).aestronglyMeasurable
    (fun a => by positivity) CQ m4
  obtain ⟨Y4i, Y4b⟩ := int_of_lint (f := fun a => Y a ^ 4) (Ym.pow_const 4).aestronglyMeasurable
    (fun a => by positivity) CQ ((law _ pow4).1.le.trans m4)
  obtain ⟨U4i, U4b⟩ := int_of_lint (f := fun t => Xs t ^ 4) (m := P.prod P)
    (Xsm.pow_const 4).aestronglyMeasurable (fun a => by positivity) CQ
    ((law _ pow4).2.1.le.trans m4)
  obtain ⟨V4i, V4b⟩ := int_of_lint (f := fun t => Ys t ^ 4) (m := P.prod P)
    (Ysm.pow_const 4).aestronglyMeasurable (fun a => by positivity) CQ
    ((law _ pow4).2.2.le.trans m4)
  -- integrability of lower powers
  have integ : ∀ {Z : Type u} [MeasurableSpace Z] (m : Measure Z) [IsFiniteMeasure m]
      (f : Z → ℝ), Measurable f → Integrable (fun z => f z ^ 4) m →
        Integrable f m ∧ Integrable (fun z => f z ^ 2) m := by
    intro Z _ m _ f fm f4
    constructor
    · refine ((integrable_const (1 : ℝ)).add f4).mono' fm.aestronglyMeasurable
        (ae_of_all _ fun z => ?_)
      have := abs_le_sq_add (x := f z) one_pos
      simpa using this
    · refine ((integrable_const (1 : ℝ)).add f4).mono' (fm.pow_const 2).aestronglyMeasurable
        (ae_of_all _ fun z => ?_)
      have := sq_le_sq_add (x := f z) one_pos
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      simpa using this
  obtain ⟨Xi, X2i⟩ := integ P X Xm X4i
  obtain ⟨Yi, Y2i⟩ := integ P Y Ym Y4i
  obtain ⟨Ui, U2i⟩ := integ (P.prod P) Xs Xsm U4i
  obtain ⟨Vi, V2i⟩ := integ (P.prod P) Ys Ysm V4i
  -- the means agree
  have sameint : ∀ {Z : Type u} [MeasurableSpace Z] (m : Measure Z) (f : Z → ℝ),
      Measurable f → Integrable f m →
      (∀ G : ℝ → ℝ≥0∞, Measurable G → ∫⁻ z, G (f z) ∂m = ∫⁻ a, G (X a) ∂P) →
      ∀ g : ℝ → ℝ, Measurable g → ∫ z, g (f z) ∂m = ∫ a, g (X a) ∂P := by
    intro Z _ m f fm _ hl g gm
    have e : m.map f = P.map X := by
      refine Measure.ext fun B hB => ?_
      rw [Measure.map_apply fm hB, Measure.map_apply Xm hB]
      have := hl (B.indicator 1) (measurable_one.indicator hB)
      have c : ∀ {Z' : Type u} (h : Z' → ℝ),
          (fun z => B.indicator (1 : ℝ → ℝ≥0∞) (h z)) = (h ⁻¹' B).indicator 1 := fun h => by
        funext z
        rfl
      rwa [c f, c X, lintegral_indicator_one (fm hB), lintegral_indicator_one (Xm hB)] at this
    rw [← integral_map fm.aemeasurable gm.aestronglyMeasurable, e,
      integral_map Xm.aemeasurable gm.aestronglyMeasurable]
  have lawY := sameint P Y Ym Yi fun G hG => (law G hG).1
  have lawU := sameint (P.prod P) Xs Xsm Ui fun G hG => (law G hG).2.1
  have lawV := sameint (P.prod P) Ys Ysm Vi fun G hG => (law G hG).2.2
  set δ : ℝ := ∫ a, X a ∂P with hδ
  have δY : ∫ a, Y a ∂P = δ := lawY id measurable_id
  have δU : ∫ t, Xs t ∂(P.prod P) = δ := lawU id measurable_id
  have δV : ∫ t, Ys t ∂(P.prod P) = δ := lawV id measurable_id
  have δb : |δ| ≤ (C + 1) * Q := by
    have h1 : |δ| ≤ ∫ a, (Q + X a ^ 4 / Q ^ 3) ∂P := by
      refine (abs_integral_le_integral_abs).trans ?_
      exact integral_mono Xi.abs ((integrable_const Q).add (X4i.div_const _))
        fun a => abs_le_sq_add Q0
    rw [integral_add (integrable_const Q) (X4i.div_const _), integral_const, probReal_univ,
      one_smul, integral_div] at h1
    have h2 : (∫ a, X a ^ 4 ∂P) / Q ^ 3 ≤ C * Q := by
      rw [div_le_iff₀ (by positivity)]
      refine X4b.trans (le_of_eq ?_)
      ring
    linarith [show (C + 1) * Q = Q + C * Q by ring]
  have δ4 : δ ^ 4 ≤ (C + 1) ^ 4 * Q ^ 4 := by
    have := pow_le_pow_left₀ (abs_nonneg _) δb 4
    rwa [Even.pow_abs (by decide), mul_pow] at this
  -- centred at the mean
  have cen : ∀ {Z : Type u} [MeasurableSpace Z] (m : Measure Z) [IsProbabilityMeasure m]
      (f : Z → ℝ), Measurable f → Integrable (fun z => f z ^ 4) m →
      ∫ z, f z ^ 4 ∂m ≤ C * Q ^ 4 →
        ∫ z, (f z - δ) ^ 2 ∂m ≤ (1 + M4) * Q ^ 2 := by
    intro Z _ m _ f fm f4 fb
    obtain ⟨fi, f2⟩ := integ m f fm f4
    have le : ∀ z, (f z - δ) ^ 2 ≤ Q ^ 2 + 8 * (f z ^ 4 + δ ^ 4) / Q ^ 2 := fun z => by
      refine (sq_le_sq_add Q0).trans (add_le_add le_rfl (div_le_div_of_nonneg_right ?_
        (sq_nonneg _)))
      have := add_pow_four_le (f z) (-δ)
      rwa [← sub_eq_add_neg, Even.neg_pow (by decide : Even 4)] at this
    have i1 : Integrable (fun z => 8 * (f z ^ 4 + δ ^ 4) / Q ^ 2) m :=
      ((f4.add (integrable_const _)).const_mul 8).div_const _
    have i2 : Integrable (fun z => (f z - δ) ^ 2) m := by
      refine ((integrable_const (Q ^ 2)).add i1).mono'
        ((fm.sub_const δ).pow_const 2).aestronglyMeasurable (ae_of_all _ fun z => ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact le z
    refine (integral_mono i2 ((integrable_const (Q ^ 2)).add i1) le).trans ?_
    simp only [Pi.add_apply]
    rw [integral_add (integrable_const _) i1, integral_const, probReal_univ, one_smul,
      integral_div, integral_const_mul, integral_add f4 (integrable_const _), integral_const,
      probReal_univ, one_smul]
    have h1 : 8 * ((∫ z, f z ^ 4 ∂m) + δ ^ 4) / Q ^ 2 ≤ M4 * Q ^ 2 := by
      rw [div_le_iff₀ (by positivity)]
      have e : M4 * Q ^ 2 * Q ^ 2 = 8 * (C * Q ^ 4 + (C + 1) ^ 4 * Q ^ 4) := by
        rw [hM4]; ring
      linarith
    linarith [show (1 + M4) * Q ^ 2 = Q ^ 2 + M4 * Q ^ 2 by ring]
  -- the bad event
  set B0 : Set Ω := {a | ∃ y l, Walk ⟨E, ω a, s, μ, K⟩ 0 y l ∧ y.re = s ∧
    cost ⟨E, ω a, s, μ, K⟩ l ≤ toRight ⟨E, ω a, s, μ, K⟩ 0 + 1 ∧
    ∃ z ∈ l, H * W < |z.im|} with hB0
  set σ : ℝ := s ^ (1 / 12 : ℝ) with hσ
  set m : ℕ := ⌈(H + 2) * s⌉₊ + 2 with hm
  set B1 : Set Ω := {a | ¬ AllOcc (ω a) 0 m σ} with hB1
  set Bad : Set Ω := toMeasurable P (B0 ∪ B1) with hBad
  have Badm : MeasurableSet Bad := measurableSet_toMeasurable _ _
  have σ10 : 10 ≤ σ := by
    have h1 := rpow_le_rpow (by positivity) hs12 (show (0 : ℝ) ≤ 1 / 12 by norm_num)
    have e : ((10 : ℝ) ^ 12) ^ (1 / 12 : ℝ) = 10 := by
      rw [← rpow_natCast, ← rpow_mul (by norm_num)]
      norm_num
    rwa [e] at h1
  have PBad : P.real Bad ≤ β0 := by
    have h1 : P B0 ≤ ENNReal.ofReal (β0 / 3 + β0 / 3) :=
      (hbad n nn1).trans (ENNReal.ofReal_le_ofReal (add_le_add Hb le_rfl))
    have h2 : P B1 ≤ ENNReal.ofReal (β0 / 3) := by
      refine (measure_not_allOcc hω 0 m (by linarith)).trans (ENNReal.ofReal_le_ofReal ?_)
      refine le_trans ?_ hocc
      have mle : (2 * m + 1 : ℝ) ≤ (2 * H + 11) * s := by
        have h1 := (Nat.ceil_lt_add_one (show 0 ≤ (H + 2) * s by positivity)).le
        have e : (2 * H + 11) * s = 2 * ((H + 2) * s) + 7 * s := by ring
        rw [hm]
        push_cast
        linarith
      have e : exp (-σ ^ 2) = exp (-1 * s ^ (1 / 6 : ℝ)) := by
        rw [hσ, ← rpow_natCast, ← rpow_mul s0.le, neg_one_mul]
        norm_num
      rw [e]
      have h3 := pow_le_pow_left₀ (by positivity) mle 2
      refine (mul_le_mul_of_nonneg_right h3 (by positivity)).trans_eq ?_
      ring
    have h3 : P Bad ≤ ENNReal.ofReal β0 := by
      rw [hBad, measure_toMeasurable]
      refine (measure_union_le _ _).trans ((add_le_add h1 h2).trans_eq ?_)
      rw [← ENNReal.ofReal_add (by linarith) (by linarith)]
      congr 1
      ring
    exact ENNReal.toReal_le_of_le_ofReal β00.le h3
  -- a cheap walk stays a walk after mixing
  have good : ∀ᵐ t ∂(P.prod P), t.1 ∉ Bad → Xs t ≤ X t.1 + 1 := by
    have q1 : ∀ᵐ t ∂(P.prod P), Connected ⟨E, ω t.1, s, μ, K⟩ :=
      Measure.quasiMeasurePreserving_fst.ae (ae_connected hω hE hv)
    have q2 : ∀ᵐ t ∂(P.prod P), X t.1 = F t.1 - s := Measure.quasiMeasurePreserving_fst.ae eX
    filter_upwards [q1, q2, eXs] with t conn e1 e2 hb'
    have nb : t.1 ∉ B0 ∪ B1 := fun h => hb' (subset_toMeasurable _ _ h)
    rw [mem_union, not_or] at nb
    have hocc' : AllOcc (ω t.1) 0 m σ := not_not.1 nb.2
    set V : Set ℂ := ω t.1 with hV
    set V' : Set ℂ := Law.mix U0 (ω t.1) (ω t.2) with hV'
    -- a walk of nearly the smallest cost
    have s0s : (⟨s, 0⟩ : ℂ) ∈ strip ⟨E, V, s, μ, K⟩ := ⟨s0.le, le_rfl⟩
    have o0 : OnMap ⟨E, V, s, μ, K⟩ 0 := ⟨xs 0 Complex.zero_re, Or.inr (Or.inl rfl)⟩
    obtain ⟨y, ys, yr, hy⟩ : ∃ y, y ∈ strip ⟨E, V, s, μ, K⟩ ∧ y.re = s ∧
        d ⟨E, V, s, μ, K⟩ 0 y < toRight ⟨E, V, s, μ, K⟩ 0 + 1 / 2 := by
      have ne : (d ⟨E, V, s, μ, K⟩ 0 '' {y | y ∈ strip ⟨E, V, s, μ, K⟩ ∧ y.re = s}).Nonempty :=
        ⟨_, ⟨s, 0⟩, ⟨s0s, rfl⟩, rfl⟩
      obtain ⟨_, ⟨y, ⟨ys, yr⟩, rfl⟩, h⟩ := exists_lt_of_csInf_lt ne
        (show sInf (d ⟨E, V, s, μ, K⟩ 0 '' {y | y ∈ strip ⟨E, V, s, μ, K⟩ ∧ y.re = s})
          < toRight ⟨E, V, s, μ, K⟩ 0 + 1 / 2 by
          change toRight ⟨E, V, s, μ, K⟩ 0 < _
          linarith)
      exact ⟨y, ys, yr, h⟩
    have jy : Cut.Joined ⟨E, V, s, μ, K⟩ 0 y := conn 0 y o0 ⟨ys, Or.inr (Or.inr yr)⟩
    obtain ⟨l, wl, hl⟩ := exists_walk_lt (M := ⟨E, V, s, μ, K⟩) jy (ε := 1 / 2) (by norm_num)
    have band : ∀ z ∈ l, |z.im| ≤ H * W := by
      intro z hz
      by_contra h
      refine nb.1 ⟨y, l, wl, yr, by linarith, z, hz, not_le.1 h⟩
    have step : ∀ p r : ℂ, |p.im| ≤ H * W → Step ⟨E, V, s, μ, K⟩ p r →
        Step ⟨E, V', s, μ, K⟩ p r ∧
          stepCost ⟨E, V', s, μ, K⟩ p r ≤ stepCost ⟨E, V, s, μ, K⟩ p r := by
      intro p r pim st
      have tr : OnEdge ⟨E, V, s, μ, K⟩ p r → OnEdge ⟨E, V', s, μ, K⟩ p r := by
        rintro ⟨a, b', ha, hb'', hab, hpa, hra⟩
        have pn : dist p 0 + 2 ≤ m := by
          have h1 : ‖p‖ ≤ |p.re| + |p.im| := Complex.norm_le_abs_re_add_abs_im p
          have h2 : |p.re| ≤ s := by
            rw [abs_of_nonneg st.1.1]
            exact st.1.2
          have h3 : H * W ≤ H * s := mul_le_mul_of_nonneg_left Ws H0.le
          have h4 := Nat.le_ceil ((H + 2) * s)
          have e : (H + 2) * s = H * s + s + s := by ring
          rw [dist_zero_right, hm]
          push_cast
          linarith
        obtain ⟨i, hi, hid⟩ := exists_cell (n := m) (w := p) (x := 0) pn
        have occ := hocc' i hi
        have near := occ.near σ10 hE hab hpa hid
        have far : 22 * σ + 1 ≤ H * W := by
          have h1 : σ ≤ s ^ (1 / 3 : ℝ) := rpow_le_rpow_of_exponent_le s1 (by norm_num)
          have h2 : 80 * W ≤ H * W := mul_le_mul_of_nonneg_right H80 W0.le
          linarith
        have sub : ball (xc (cellAt 0 i)) (22 * σ) ⊆ U0 := by
          intro z hz
          have h1 : dist z p ≤ 22 * σ + 1 := by
            have := dist_triangle z (xc (cellAt 0 i)) p
            rw [dist_comm (xc _) p] at this
            linarith [mem_ball.1 hz]
          have h2 : |z.im - p.im| ≤ dist z p := by
            rw [dist_eq_norm, ← Complex.sub_im]
            exact Complex.abs_im_le_norm _
          have h3 := abs_sub_abs_le_abs_sub z.im p.im
          change |z.im| ≤ 2 * H * W
          linarith [show 2 * H * W = H * W + H * W by ring]
        have agree : V ∩ ball (xc (cellAt 0 i)) (22 * σ)
            = V' ∩ ball (xc (cellAt 0 i)) (22 * σ) := (Law.mix_inter_of_subset sub).symm
        have mem : ∀ v ∈ V, dist v (xc (cellAt 0 i)) ≤ 7 * σ → v ∈ V' := by
          intro v hv' hd'
          have : v ∈ V ∩ ball (xc (cellAt 0 i)) (22 * σ) :=
            ⟨hv', mem_ball.2 (by linarith)⟩
          rw [agree] at this
          exact this.1
        exact ⟨a, b', mem a ha near.1, mem b' hb'' near.2,
          adj_of_agree hE σ10 occ agree hab hpa hid, hpa, hra⟩
      refine ⟨⟨st.1, st.2.1, st.2.2.imp tr id⟩, ?_⟩
      by_cases he : OnEdge ⟨E, V, s, μ, K⟩ p r
      · unfold stepCost
        rw [if_pos he, if_pos (tr he)]
      · refine (stepCost_le (M := ⟨E, V', s, μ, K⟩) (hval V') p r).trans (le_of_eq ?_)
        unfold stepCost
        rw [if_neg he]
    have trans : ∀ l' : List ℂ, (∀ z ∈ l', |z.im| ≤ H * W) →
        l'.IsChain (Step ⟨E, V, s, μ, K⟩) →
        l'.IsChain (Step ⟨E, V', s, μ, K⟩) ∧
          cost ⟨E, V', s, μ, K⟩ l' ≤ cost ⟨E, V, s, μ, K⟩ l' := by
      intro l'
      induction l' with
      | nil => intro _ _; exact ⟨List.isChain_nil, le_rfl⟩
      | cons a l' ih =>
        intro hb'' hc'
        cases l' with
        | nil => exact ⟨List.isChain_singleton _, le_rfl⟩
        | cons b' l' =>
          rw [List.isChain_cons_cons] at hc' ⊢
          obtain ⟨i1, i2⟩ := ih (fun z hz => hb'' z (List.mem_cons_of_mem _ hz)) hc'.2
          obtain ⟨s1', s2⟩ := step a b' (hb'' a (by simp)) hc'.1
          exact ⟨⟨s1', i1⟩, add_le_add s2 i2⟩
    obtain ⟨c1', c2'⟩ := trans l band wl.chain
    have w' : Walk ⟨E, V', s, μ, K⟩ 0 y l := ⟨c1', wl.head, wl.last⟩
    have fin : toRight ⟨E, V', s, μ, K⟩ 0 ≤ F t.1 + 1 := by
      have h1 := toRight_le (M := ⟨E, V', s, μ, K⟩) (hval V') 0 (y := y) ys yr
      have h2 := d_le_cost (hval V') w'
      change _ ≤ toRight ⟨E, V, s, μ, K⟩ 0 + 1
      linarith
    rw [e2, e1]
    linarith
  -- the difference between the cost and the cost after mixing
  have diff : ∀ (D : Ω × Ω → ℝ), D = (fun t => X t.1 - Xs t) →
      ∫ t, D t ^ 2 ∂(P.prod P) ≤ η * Q ^ 2 ∧ Integrable (fun t => D t ^ 2) (P.prod P) := by
    rintro D rfl
    have fstP : MeasurePreserving (Prod.fst : Ω × Ω → Ω) (P.prod P) P := measurePreserving_fst
    have X1i : Integrable (fun t : Ω × Ω => X t.1) (P.prod P) :=
      fstP.integrable_comp_of_integrable Xi
    have X14 : Integrable (fun t : Ω × Ω => X t.1 ^ 4) (P.prod P) :=
      fstP.integrable_comp_of_integrable X4i
    have X14b : ∫ t : Ω × Ω, X t.1 ^ 4 ∂(P.prod P) ≤ C * Q ^ 4 := by
      rw [integral_fun_fst (fun a => X a ^ 4), probReal_univ, one_smul]
      exact X4b
    have Di : Integrable (fun t : Ω × Ω => X t.1 - Xs t) (P.prod P) := X1i.sub Ui
    have D0 : ∫ t, (X t.1 - Xs t) ∂(P.prod P) = 0 := by
      rw [integral_sub X1i Ui, integral_fun_fst X, probReal_univ, one_smul, δU, sub_self]
    set I : Ω × Ω → ℝ := fun t => Bad.indicator (fun _ => (1 : ℝ)) t.1 with hI
    have Ii : Integrable I (P.prod P) :=
      fstP.integrable_comp_of_integrable ((integrable_const (1 : ℝ)).indicator Badm)
    have Ib : ∫ t, I t ∂(P.prod P) ≤ β0 := by
      rw [integral_fun_fst (fun a => Bad.indicator (fun _ => (1 : ℝ)) a), probReal_univ,
        one_smul, integral_indicator_const _ Badm, smul_eq_mul, mul_one]
      exact PBad
    set R : Ω × Ω → ℝ := fun t =>
      1 + 2 * (S * Q) * I t + (X t.1 ^ 4 + Xs t ^ 4) / (S * Q) ^ 3 with hR
    have SQ : 0 < S * Q := mul_pos S0 Q0
    have Ri1 : Integrable (fun t => 1 + 2 * (S * Q) * I t) (P.prod P) :=
      (integrable_const 1).add (Ii.const_mul _)
    have Ri2 : Integrable (fun t : Ω × Ω => (X t.1 ^ 4 + Xs t ^ 4) / (S * Q) ^ 3)
        (P.prod P) := (X14.add U4i).div_const _
    have Ri : Integrable R (P.prod P) := Ri1.add Ri2
    have pos : ∀ᵐ t ∂(P.prod P), max (Xs t - X t.1) 0 ≤ R t := by
      filter_upwards [good] with t ht
      have I0 : 0 ≤ I t := indicator_nonneg (fun _ _ => zero_le_one) _
      have h40 : 0 ≤ (X t.1 ^ 4 + Xs t ^ 4) / (S * Q) ^ 3 := by positivity
      have h2I : 0 ≤ 2 * (S * Q) * I t := mul_nonneg (by linarith) I0
      refine max_le ?_ (by simp only [hR]; linarith)
      by_cases hb' : t.1 ∈ Bad
      · have e : I t = 1 := indicator_of_mem hb' _
        have a1 := (le_abs_self (Xs t)).trans (abs_le_sq_add (x := Xs t) SQ)
        have a2 := (neg_le_abs (X t.1)).trans (abs_le_sq_add (x := X t.1) SQ)
        simp only [hR, e, add_div]
        linarith
      · have := ht hb'
        simp only [hR]
        linarith
    have Rb : ∫ t, R t ∂(P.prod P) ≤ 1 + 2 * (S * Q) * β0 + 2 * C * Q / S ^ 3 := by
      simp only [hR]
      rw [integral_add Ri1 Ri2, integral_add (integrable_const 1) (Ii.const_mul _),
        integral_const, probReal_univ, one_smul, integral_const_mul, integral_div,
        integral_add X14 U4i]
      have h1 := mul_le_mul_of_nonneg_left Ib (show 0 ≤ 2 * (S * Q) by linarith)
      have h2 : ((∫ t : Ω × Ω, X t.1 ^ 4 ∂(P.prod P)) + ∫ t, Xs t ^ 4 ∂(P.prod P))
          / (S * Q) ^ 3 ≤ 2 * C * Q / S ^ 3 := by
        rw [div_le_iff₀ (by positivity)]
        have e : 2 * C * Q / S ^ 3 * (S * Q) ^ 3 = C * Q ^ 4 + C * Q ^ 4 := by
          field_simp
          ring
        linarith
      linarith
    have absD : ∫ t, |X t.1 - Xs t| ∂(P.prod P)
        ≤ 2 * (1 + 2 * (S * Q) * β0 + 2 * C * Q / S ^ 3) := by
      have e : ∀ t : Ω × Ω, |X t.1 - Xs t| = 2 * max (Xs t - X t.1) 0 + (X t.1 - Xs t) := by
        intro t
        rcases le_total (X t.1) (Xs t) with h | h
        · rw [abs_of_nonpos (by linarith), max_eq_left (by linarith)]
          ring
        · rw [abs_of_nonneg (by linarith), max_eq_right (by linarith)]
          ring
      have Mi : Integrable (fun t : Ω × Ω => max (Xs t - X t.1) 0) (P.prod P) :=
        (Ui.sub X1i).pos_part
      rw [integral_congr_ae (ae_of_all _ e), integral_add (Mi.const_mul 2) Di, D0, add_zero,
        integral_const_mul]
      exact mul_le_mul_of_nonneg_left ((integral_mono_ae Mi Ri pos).trans Rb) zero_le_two
    have D4 : ∀ t : Ω × Ω, (X t.1 - Xs t) ^ 4 ≤ 8 * (X t.1 ^ 4 + Xs t ^ 4) := fun t => by
      have := add_pow_four_le (X t.1) (-Xs t)
      rwa [← sub_eq_add_neg, Even.neg_pow (by decide : Even 4)] at this
    have D4i : Integrable (fun t : Ω × Ω => (X t.1 - Xs t) ^ 4) (P.prod P) := by
      refine ((X14.add U4i).const_mul 8).mono'
        (((Xm.comp measurable_fst).sub Xsm).pow_const 4).aestronglyMeasurable
        (ae_of_all _ fun t => ?_)
      rw [Real.norm_of_nonneg (by positivity)]
      exact D4 t
    have D4b : ∫ t : Ω × Ω, (X t.1 - Xs t) ^ 4 ∂(P.prod P) ≤ 16 * C * Q ^ 4 := by
      refine (integral_mono D4i ((X14.add U4i).const_mul 8) D4).trans ?_
      simp only [Pi.add_apply]
      rw [integral_const_mul, integral_add X14 U4i]
      linarith [show 16 * C * Q ^ 4 = 8 * (C * Q ^ 4 + C * Q ^ 4) by ring]
    have D2i : Integrable (fun t : Ω × Ω => (X t.1 - Xs t) ^ 2) (P.prod P) :=
      (integ (P.prod P) _ ((Xm.comp measurable_fst).sub Xsm) D4i).2
    refine ⟨?_, D2i⟩
    have TQ : 0 < T * Q := mul_pos T0 Q0
    have h1 : ∫ t : Ω × Ω, (X t.1 - Xs t) ^ 2 ∂(P.prod P)
        ≤ T * Q * (∫ t : Ω × Ω, |X t.1 - Xs t| ∂(P.prod P))
          + (∫ t : Ω × Ω, (X t.1 - Xs t) ^ 4 ∂(P.prod P)) / (T * Q) ^ 2 := by
      have i1 := Di.abs.const_mul (T * Q)
      have i2 := D4i.div_const ((T * Q) ^ 2)
      refine (integral_mono D2i (i1.add i2) fun t => sq_le_cut TQ).trans (le_of_eq ?_)
      simp only [Pi.add_apply]
      rw [integral_add i1 i2, integral_const_mul, integral_div]
    have h2 : (∫ t : Ω × Ω, (X t.1 - Xs t) ^ 4 ∂(P.prod P)) / (T * Q) ^ 2
        ≤ η / 2 * Q ^ 2 := by
      rw [div_le_iff₀ (by positivity)]
      refine D4b.trans ?_
      have h3 : 32 * C ≤ η * T ^ 2 := by
        have h4 : 32 * C / η ≤ T := le_max_right _ _
        rw [div_le_iff₀ η0] at h4
        have h5 : T ≤ T ^ 2 := by
          rw [pow_two]
          exact le_mul_of_one_le_left T0.le T1
        have := mul_le_mul_of_nonneg_left h5 η0.le
        linarith
      have := mul_le_mul_of_nonneg_right h3 (show 0 ≤ Q ^ 4 by positivity)
      have e : η / 2 * Q ^ 2 * (T * Q) ^ 2 = η * T ^ 2 * Q ^ 4 / 2 := by ring
      linarith
    have h3 : T * Q * (∫ t : Ω × Ω, |X t.1 - Xs t| ∂(P.prod P)) ≤ η / 2 * Q ^ 2 := by
      refine (mul_le_mul_of_nonneg_left absD TQ.le).trans ?_
      have a1 : 2 * T ≤ η / 6 * Q := by
        have h4 : 12 * T / η ≤ Q := (le_max_left _ _).trans (hbig.trans Qlow)
        rw [div_le_iff₀ η0] at h4
        linarith
      have a2 : 4 * T * S * β0 = η / 6 := by
        rw [hβ0]
        field_simp
        ring
      have a3 : 4 * T * C / S ^ 3 ≤ η / 6 := by
        have h4 : 24 * T * C / η ≤ S := le_max_right _ _
        rw [div_le_iff₀ η0] at h4
        have h5 : S ≤ S ^ 3 := le_self_pow₀ S1 (by norm_num)
        have := mul_le_mul_of_nonneg_left h5 η0.le
        rw [div_le_iff₀ (by positivity)]
        linarith
      have e : T * Q * (2 * (1 + 2 * (S * Q) * β0 + 2 * C * Q / S ^ 3))
          = 2 * T * Q + (4 * T * S * β0) * Q ^ 2 + (4 * T * C / S ^ 3) * Q ^ 2 := by ring
      rw [e, a2]
      have b1 := mul_le_mul_of_nonneg_right a1 Q0.le
      have b2 := mul_le_mul_of_nonneg_right a3 (sq_nonneg Q)
      have e2 : η / 6 * Q * Q = η / 6 * Q ^ 2 := by ring
      linarith
    linarith [show η / 2 * Q ^ 2 + η / 2 * Q ^ 2 = η * Q ^ 2 by ring]
  obtain ⟨E0b, E0i⟩ := diff _ rfl
  -- the second source: the same difference, moved up
  have E1 : ∫ t : Ω × Ω, (Y t.1 - Ys t) ^ 2 ∂(P.prod P) ≤ η * Q ^ 2 ∧
      Integrable (fun t : Ω × Ω => (Y t.1 - Ys t) ^ 2) (P.prod P) := by
    have tr := Law.translate hω o
    set Φ : Law.Config × Law.Config → ℝ := fun v =>
      (level ⟨E, v.1.1, s, μ, K⟩ (rightFace s) 0 0 - s)
        - (level ⟨E, Law.mix U0 v.1.1 v.2.1, s, μ, K⟩ (rightFace s) 0 0 - s) with hΦ
    have Φm : Measurable Φ := by
      have m1 : Measurable fun V : Law.Config =>
          level ⟨E, V.1, s, μ, K⟩ (rightFace s) 0 0 :=
        measurable_level (ω := fun V : Law.Config => V.1) Law.randomPoints hE hv
          (isClosed_rightFace s) measurable_id measurable_const measurable_const
          fun _ => xs 0 Complex.zero_re
      have m2 := measurable_level_mix (n := s) (μ := μ) (K := K)
        (ω₁ := fun V : Law.Config => V.1) (ω₂ := fun V : Law.Config => V.1) U0m
        Law.randomPoints.locFin
        (fun A hA hAb _ => Law.randomPoints.count A hA hAb) Law.randomPoints hE hv
        (xs 0 Complex.zero_re)
      exact ((m1.comp measurable_fst).sub_const s).sub (m2.sub_const s)
    have Φ2 : Measurable fun v => ENNReal.ofReal (Φ v ^ 2) := (Φm.pow_const 2).ennreal_ofReal
    have base : ∫⁻ t, ENNReal.ofReal (Φ (Law.conf hω t.1, Law.conf hω t.2) ^ 2) ∂(P.prod P)
        ≤ ENNReal.ofReal (η * Q ^ 2) := by
      have e : ∫⁻ t, ENNReal.ofReal (Φ (Law.conf hω t.1, Law.conf hω t.2) ^ 2) ∂(P.prod P)
          = ∫⁻ t, ENNReal.ofReal ((X t.1 - Xs t) ^ 2) ∂(P.prod P) := rfl
      rw [e, ← ofReal_integral_eq_lintegral_ofReal E0i (ae_of_all _ fun _ => sq_nonneg _)]
      exact ENNReal.ofReal_le_ofReal E0b
    have moved : ∫⁻ t, ENNReal.ofReal (Φ (Law.conf tr t.1, Law.conf tr t.2) ^ 2) ∂(P.prod P)
        = ∫⁻ t, ENNReal.ofReal (Φ (Law.conf hω t.1, Law.conf hω t.2) ^ 2) ∂(P.prod P) := by
      have m1 := Law.measurable_conf hω
      have m2 := Law.measurable_conf tr
      have key : ∀ {f : Ω → Law.Config}, Measurable f →
          ∫⁻ t, ENNReal.ofReal (Φ (f t.1, f t.2) ^ 2) ∂(P.prod P)
            = ∫⁻ v, ENNReal.ofReal (Φ v ^ 2) ∂((P.map f).prod (P.map f)) := by
        intro f fm
        rw [Measure.map_prod_map _ _ fm fm, lintegral_map Φ2 (fm.prodMap fm)]
        rfl
      rw [key m2, key m1, Law.map_conf_eq tr hω]
    have same : ∀ᵐ t ∂(P.prod P), Φ (Law.conf tr t.1, Law.conf tr t.2) = Y t.1 - Ys t := by
      have a1 : ∀ᵐ a ∂P, level ⟨E, (fun z => z - o) '' ω a, s, μ, K⟩ (rightFace s) 0 0
          = toRight ⟨E, (fun z => z - o) '' ω a, s, μ, K⟩ 0 :=
        ae_level tr hE hv Complex.zero_re
      have mixt := Law.isPoisson_mix tr U0m
      have a2 := ae_level (n := s) (μ := μ) (K := K) mixt hE hv (x := 0) Complex.zero_re
      have q1 : ∀ᵐ t ∂(P.prod P), level ⟨E, (fun z => z - o) '' ω t.1, s, μ, K⟩
          (rightFace s) 0 0 = toRight ⟨E, (fun z => z - o) '' ω t.1, s, μ, K⟩ 0 :=
        Measure.quasiMeasurePreserving_fst.ae a1
      have q2 : ∀ᵐ t ∂(P.prod P), Y t.1 = toRight ⟨E, ω t.1, s, μ, K⟩ o - s :=
        Measure.quasiMeasurePreserving_fst.ae eY
      filter_upwards [q1, a2, q2, eYs] with t h1 h2 h3 h4
      have back : ∀ V : Set ℂ, (fun z => z + o) '' ((fun z => z - o) '' V) = V := by
        intro V
        rw [image_image]
        simp
      have img : ∀ U V W : Set ℂ, (fun z => z + o) '' Law.mix U V W
          = Law.mix ((fun z => z + o) '' U) ((fun z => z + o) '' V)
            ((fun z => z + o) '' W) := by
        intro U V W
        have inj : Function.Injective fun z : ℂ => z + o := add_left_injective o
        rw [Law.mix, Law.mix, image_union, image_inter inj, image_sdiff inj]
      have band : (fun z => z + o) '' U0 = U1 := by
        ext z
        constructor
        · rintro ⟨w, hw, rfl⟩
          change |(w + o).im - b| ≤ 2 * H * W
          rw [Complex.add_im]
          change |w.im + b - b| ≤ 2 * H * W
          rwa [add_sub_cancel_right]
        · intro hz
          refine ⟨z - o, ?_, sub_add_cancel z o⟩
          change |(z - o).im| ≤ 2 * H * W
          rw [Complex.sub_im]
          exact hz
      have s1' := toRight_shift (M := ⟨E, (fun z => z - o) '' ω t.1, s, μ, K⟩) hE or0 0
      have s2' := toRight_shift (M := ⟨E, Law.mix U0 ((fun z => z - o) '' ω t.1)
        ((fun z => z - o) '' ω t.2), s, μ, K⟩) hE or0 0
      simp only [shift, zero_add, back, img, band] at s1' s2'
      change (level ⟨E, (fun z => z - o) '' ω t.1, s, μ, K⟩ (rightFace s) 0 0 - s)
        - (level ⟨E, Law.mix U0 ((fun z => z - o) '' ω t.1) ((fun z => z - o) '' ω t.2), s, μ, K⟩
            (rightFace s) 0 0 - s) = Y t.1 - Ys t
      rw [h1, h2, h3, h4, s1', s2']
    have fin : ∫⁻ t, ENNReal.ofReal ((Y t.1 - Ys t) ^ 2) ∂(P.prod P)
        ≤ ENNReal.ofReal (η * Q ^ 2) := by
      refine le_trans (le_of_eq ?_) base
      rw [← moved]
      refine lintegral_congr_ae (same.mono fun t ht => ?_)
      exact congrArg (fun x : ℝ => ENNReal.ofReal (x ^ 2)) ht.symm
    obtain ⟨i, le⟩ := int_of_lint (f := fun t : Ω × Ω => (Y t.1 - Ys t) ^ 2) (m := P.prod P)
      (((Ym.comp measurable_fst).sub Ysm).pow_const 2).aestronglyMeasurable
      (fun _ => sq_nonneg _) (by positivity) fin
    exact ⟨le, i⟩
  obtain ⟨E1b, E1i⟩ := E1
  -- the three copies
  set m3 : Measure (Ω × (Ω × Ω)) := P.prod (P.prod P) with hm3
  have pr0 : MeasurePreserving (Prod.fst : Ω × (Ω × Ω) → Ω) m3 P := measurePreserving_fst
  have pr1 : MeasurePreserving (fun t : Ω × (Ω × Ω) => (t.1, t.2.1)) m3 (P.prod P) :=
    (MeasurePreserving.id P).prod measurePreserving_fst
  have pr2 : MeasurePreserving (fun t : Ω × (Ω × Ω) => (t.1, t.2.2)) m3 (P.prod P) :=
    (MeasurePreserving.id P).prod measurePreserving_snd
  have back : ∀ {Z : Type u} [MeasurableSpace Z] {nu : Measure Z} {pj : Ω × (Ω × Ω) → Z},
      MeasurePreserving pj m3 nu → ∀ f : Z → ℝ, Integrable f nu →
        ∫ t, f (pj t) ∂m3 = ∫ z, f z ∂nu := by
    intro Z _ nu pj mp f fi
    have := integral_map (μ := m3) mp.measurable.aemeasurable
      (f := f) (by rw [mp.map_eq]; exact fi.aestronglyMeasurable)
    rw [mp.map_eq] at this
    exact this.symm
  set G0 : Ω × (Ω × Ω) → ℝ := fun t => X t.1 - δ with hG0
  set Gb : Ω × (Ω × Ω) → ℝ := fun t => Y t.1 - δ with hGb
  set H0' : Ω × (Ω × Ω) → ℝ := fun t => Xs (t.1, t.2.1) - δ with hH0
  set Hb : Ω × (Ω × Ω) → ℝ := fun t => Ys (t.1, t.2.2) - δ with hHb
  set D0 : Ω × (Ω × Ω) → ℝ := fun t => X t.1 - Xs (t.1, t.2.1) with hD0
  set Db : Ω × (Ω × Ω) → ℝ := fun t => Y t.1 - Ys (t.1, t.2.2) with hDb
  have sq : ∀ f : Ω × (Ω × Ω) → ℝ, Measurable f → Integrable (fun t => f t ^ 2) m3 →
      ∀ g : Ω × (Ω × Ω) → ℝ, Measurable g → Integrable (fun t => g t ^ 2) m3 →
        Integrable (fun t => f t * g t) m3 := by
    intro f fm fi g gm gi
    refine (fi.add gi).mono' (fm.mul gm).aestronglyMeasurable (ae_of_all _ fun t => ?_)
    rw [Real.norm_eq_abs]
    refine (abs_mul_le_weighted (x := f t) (y := g t) one_pos).trans ?_
    simp only [Pi.add_apply]
    linarith [sq_nonneg (f t), sq_nonneg (g t)]
  have m1' : Measurable fun t : Ω × (Ω × Ω) => (t.1, t.2.1) := pr1.measurable
  have m2' : Measurable fun t : Ω × (Ω × Ω) => (t.1, t.2.2) := pr2.measurable
  have G0m : Measurable G0 := (Xm.comp measurable_fst).sub_const δ
  have Gbm : Measurable Gb := (Ym.comp measurable_fst).sub_const δ
  have H0m : Measurable H0' := (Xsm.comp m1').sub_const δ
  have Hbm : Measurable Hb := (Ysm.comp m2').sub_const δ
  have D0m : Measurable D0 := (Xm.comp measurable_fst).sub (Xsm.comp m1')
  have Dbm : Measurable Db := (Ym.comp measurable_fst).sub (Ysm.comp m2')
  have csq : ∀ {Z : Type u} [MeasurableSpace Z] (nu : Measure Z) [IsFiniteMeasure nu]
      (f : Z → ℝ), Measurable f → Integrable (fun z => f z ^ 4) nu →
        Integrable (fun z => (f z - δ) ^ 2) nu := by
    intro Z _ nu _ f fm f4
    obtain ⟨fi, f2⟩ := integ nu f fm f4
    have e : (fun z => (f z - δ) ^ 2) = fun z => f z ^ 2 - 2 * δ * f z + δ ^ 2 := by
      funext z
      ring
    rw [e]
    exact (f2.sub (fi.const_mul _)).add (integrable_const _)
  have G02 : Integrable (fun t => G0 t ^ 2) m3 :=
    pr0.integrable_comp_of_integrable (g := fun a => (X a - δ) ^ 2) (csq P X Xm X4i)
  have Gb2 : Integrable (fun t => Gb t ^ 2) m3 :=
    pr0.integrable_comp_of_integrable (g := fun a => (Y a - δ) ^ 2) (csq P Y Ym Y4i)
  have H02 : Integrable (fun t => H0' t ^ 2) m3 :=
    pr1.integrable_comp_of_integrable (g := fun p => (Xs p - δ) ^ 2) (csq _ Xs Xsm U4i)
  have Hb2 : Integrable (fun t => Hb t ^ 2) m3 :=
    pr2.integrable_comp_of_integrable (g := fun p => (Ys p - δ) ^ 2) (csq _ Ys Ysm V4i)
  have D02 : Integrable (fun t => D0 t ^ 2) m3 := pr1.integrable_comp_of_integrable E0i
  have Db2 : Integrable (fun t => Db t ^ 2) m3 := pr2.integrable_comp_of_integrable E1i
  have D0b : ∫ t, D0 t ^ 2 ∂m3 ≤ η * Q ^ 2 := by
    have e : ∫ t, D0 t ^ 2 ∂m3 = ∫ p : Ω × Ω, (X p.1 - Xs p) ^ 2 ∂(P.prod P) :=
      back pr1 (fun p => (X p.1 - Xs p) ^ 2) E0i
    rw [e]
    exact E0b
  have Dbb : ∫ t, Db t ^ 2 ∂m3 ≤ η * Q ^ 2 := by
    have e : ∫ t, Db t ^ 2 ∂m3 = ∫ p : Ω × Ω, (Y p.1 - Ys p) ^ 2 ∂(P.prod P) :=
      back pr2 (fun p => (Y p.1 - Ys p) ^ 2) E1i
    rw [e]
    exact E1b
  have Gbb : ∫ t, Gb t ^ 2 ∂m3 ≤ (1 + M4) * Q ^ 2 := by
    have e : ∫ t, Gb t ^ 2 ∂m3 = ∫ a, (Y a - δ) ^ 2 ∂P :=
      back pr0 (fun a => (Y a - δ) ^ 2) (csq P Y Ym Y4i)
    rw [e]
    exact cen P Y Ym Y4i Y4b
  have H0b : ∫ t, H0' t ^ 2 ∂m3 ≤ (1 + M4) * Q ^ 2 := by
    have e : ∫ t, H0' t ^ 2 ∂m3 = ∫ p, (Xs p - δ) ^ 2 ∂(P.prod P) :=
      back pr1 (fun p => (Xs p - δ) ^ 2) (csq _ Xs Xsm U4i)
    rw [e]
    exact cen (P.prod P) Xs Xsm U4i U4b
  -- the two costs after mixing are uncorrelated
  have indep : ∫ t, H0' t * Hb t ∂m3 = 0 := by
    have e := integral_mul_disjoint hω disj (f := fun p => Xs p - δ) (g := fun p => Ys p - δ)
      (Xs0.sub_const δ) (Ys1.sub_const δ) (Xsm.sub_const δ) (Ysm.sub_const δ)
      (sq H0' H0m H02 Hb Hbm Hb2) (Ui.sub (integrable_const δ)) (Vi.sub (integrable_const δ))
    have z : ∫ p, (Xs p - δ) ∂(P.prod P) = 0 := by
      rw [integral_sub Ui (integrable_const δ), integral_const, probReal_univ, one_smul, δU,
        sub_self]
    rw [z, zero_mul] at e
    exact e
  -- the covariance is small
  set κ : ℝ := √η with hκ
  have κ0 : 0 < κ := sqrt_pos.2 η0
  have κ2 : κ ^ 2 = η := sq_sqrt η0.le
  have κe : κ = p * c1 ^ 2 / (16 * (2 + M4)) := sqrt_sq (by positivity)
  have cross : ∀ f g : Ω × (Ω × Ω) → ℝ, Measurable f → Integrable (fun t => f t ^ 2) m3 →
      Measurable g → Integrable (fun t => g t ^ 2) m3 → ∫ t, f t ^ 2 ∂m3 ≤ η * Q ^ 2 →
      ∫ t, g t ^ 2 ∂m3 ≤ (1 + M4) * Q ^ 2 →
        ∫ t, f t * g t ∂m3 ≤ κ * (2 + M4) / 2 * Q ^ 2 := by
    intro f g fm fi gm gi fb gb
    have i1 := fi.div_const (2 * κ)
    have i2 := (gi.const_mul κ).div_const 2
    have le : ∀ t, f t * g t ≤ f t ^ 2 / (2 * κ) + κ * g t ^ 2 / 2 := fun t =>
      (le_abs_self _).trans (abs_mul_le_weighted κ0)
    refine (integral_mono (sq f fm fi g gm gi) (i1.add i2) le).trans ?_
    simp only [Pi.add_apply]
    rw [integral_add i1 i2, integral_div, integral_div, integral_const_mul]
    have a1 : (∫ t, f t ^ 2 ∂m3) / (2 * κ) ≤ κ * Q ^ 2 / 2 := by
      rw [div_le_iff₀ (by positivity)]
      refine fb.trans (le_of_eq ?_)
      rw [← κ2]
      ring
    have a2 := mul_le_mul_of_nonneg_left gb κ0.le
    have e : κ * (2 + M4) / 2 * Q ^ 2 = κ * Q ^ 2 / 2 + κ * ((1 + M4) * Q ^ 2) / 2 := by ring
    linarith
  have cov : ∫ t, G0 t * Gb t ∂m3 ≤ κ * (2 + M4) * Q ^ 2 := by
    have e : ∀ t, G0 t * Gb t = H0' t * Hb t + D0 t * Gb t + Db t * H0' t := by
      intro t
      simp only [hG0, hGb, hH0, hHb, hD0, hDb]
      ring
    have i1 := sq H0' H0m H02 Hb Hbm Hb2
    have i2 := sq D0 D0m D02 Gb Gbm Gb2
    have i3 := sq Db Dbm Db2 H0' H0m H02
    have split : ∫ t, G0 t * Gb t ∂m3
        = (∫ t, H0' t * Hb t ∂m3) + (∫ t, D0 t * Gb t ∂m3) + ∫ t, Db t * H0' t ∂m3 := by
      have i12 : Integrable (fun t => H0' t * Hb t + D0 t * Gb t) m3 := i1.add i2
      rw [integral_congr_ae (ae_of_all _ e), integral_add i12 i3, integral_add i1 i2]
    rw [split, indep, zero_add]
    have a := cross D0 Gb D0m D02 Gbm Gb2 D0b Gbb
    have b' := cross Db H0' Dbm Db2 H0m H02 Dbb H0b
    linarith [show κ * (2 + M4) * Q ^ 2
      = κ * (2 + M4) / 2 * Q ^ 2 + κ * (2 + M4) / 2 * Q ^ 2 by ring]
  -- the variance of one cost
  set Vr : ℝ := ∫ a, (X a - δ) ^ 2 ∂P with hVr
  have VrY : ∫ a, (Y a - δ) ^ 2 ∂P = Vr :=
    lawY (fun x => (x - δ) ^ 2) ((measurable_id.sub_const δ).pow_const 2)
  have diffb : ∫ a, (X a - Y a) ^ 2 ∂P ≤ Cv * (b + 1) ∧
      Integrable (fun a => (X a - Y a) ^ 2) P := by
    have h1 : ∫⁻ a, ENNReal.ofReal ((X a - Y a) ^ 2) ∂P ≤ ENNReal.ofReal (Cv * (b + 1)) := by
      refine le_trans (le_of_eq ?_) (hvar n b n1')
      refine lintegral_congr_ae ?_
      filter_upwards [eX, eY] with a h1 h2
      change ENNReal.ofReal ((X a - Y a) ^ 2)
        = ENNReal.ofReal ((F a - toRight ⟨E, ω a, s, μ, K⟩ o) ^ 2)
      rw [h1, h2, sub_sub_sub_cancel_right]
    obtain ⟨i, le⟩ := int_of_lint (f := fun a => (X a - Y a) ^ 2) (m := P)
      ((Xm.sub Ym).pow_const 2).aestronglyMeasurable (fun _ => sq_nonneg _) (by positivity) h1
    exact ⟨le, i⟩
  have upper : Vr ≤ Cv * (b + 1) / 2 + κ * (2 + M4) * Q ^ 2 := by
    have gi : Integrable (fun t => G0 t * Gb t) m3 := sq G0 G0m G02 Gb Gbm Gb2
    have e1 : ∫ t, (X t.1 - Y t.1) ^ 2 ∂m3 = ∫ a, (X a - Y a) ^ 2 ∂P :=
      back pr0 (fun a => (X a - Y a) ^ 2) diffb.2
    have e2 : ∫ t, G0 t ^ 2 ∂m3 = Vr := back pr0 (fun a => (X a - δ) ^ 2) (csq P X Xm X4i)
    have e3 : ∫ t, Gb t ^ 2 ∂m3 = Vr := by
      rw [← VrY]
      exact back pr0 (fun a => (Y a - δ) ^ 2) (csq P Y Ym Y4i)
    have e4 : ∫ t, (X t.1 - Y t.1) ^ 2 ∂m3
        = (∫ t, G0 t ^ 2 ∂m3) + (∫ t, Gb t ^ 2 ∂m3) - 2 * ∫ t, G0 t * Gb t ∂m3 := by
      have e : ∀ t : Ω × (Ω × Ω), (X t.1 - Y t.1) ^ 2
          = G0 t ^ 2 + Gb t ^ 2 - 2 * (G0 t * Gb t) := fun t => by
        simp only [hG0, hGb]
        ring
      have i12 : Integrable (fun t => G0 t ^ 2 + Gb t ^ 2) m3 := G02.add Gb2
      rw [integral_congr_ae (ae_of_all _ e), integral_sub i12 (gi.const_mul 2),
        integral_add G02 Gb2, integral_const_mul]
    have := diffb.1
    linarith
  -- below the width by a multiple of `Q` with fixed probability
  have lower : p * c1 ^ 2 * Q ^ 2 / 4 ≤ Vr := by
    have mean : -(c1 * Q / 2) ≤ δ := by
      have h1 := hmean n nn2
      have Fm : AEMeasurable F P := aemeasurable_toRight hω hE hv Complex.zero_re
      have F0 : ∀ a, 0 ≤ F a := fun a => toRight_nonneg (hval (ω a)) 0
      have Fi : Integrable F P := by
        refine (Xi.add (integrable_const s)).congr (eX.mono fun a ha => ?_)
        simp only [Pi.add_apply, ha, sub_add_cancel]
      have h2 : s - Cm * s ^ (1 / 6 : ℝ) ≤ ∫ a, F a ∂P := by
        have h3 : ENNReal.ofReal (s - Cm * s ^ (1 / 6 : ℝ)) ≤ ENNReal.ofReal (∫ a, F a ∂P) := by
          rw [ofReal_integral_eq_lintegral_ofReal Fi (ae_of_all _ F0)]
          exact h1
        exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg F0)).1 h3
      have h4 : δ = (∫ a, F a ∂P) - s := by
        rw [hδ, integral_congr_ae eX, integral_sub Fi (integrable_const s), integral_const,
          probReal_univ, one_smul]
      have h5 : Cm * s ^ (1 / 6 : ℝ) ≤ c1 * Q / 2 := by
        have e : s ^ (1 / 3 : ℝ) = s ^ (1 / 6 : ℝ) * s ^ (1 / 6 : ℝ) := by
          rw [← rpow_add s0]
          norm_num
        rw [div_le_iff₀ hc1] at hδ6
        have h6 := mul_le_mul_of_nonneg_right hδ6 (rpow_nonneg s0.le (1 / 6))
        have h7 := mul_le_mul_of_nonneg_left Qlow hc1.le
        rw [e] at h7
        have e2 : s ^ (1 / 6 : ℝ) * c1 * s ^ (1 / 6 : ℝ)
            = c1 * (s ^ (1 / 6 : ℝ) * s ^ (1 / 6 : ℝ)) := by ring
        linarith
      linarith
    set A : Set Ω := {a | X a ≤ -(c1 * Q)} with hA
    have Am : MeasurableSet A := measurableSet_le Xm measurable_const
    have PA : p ≤ P.real A := by
      have h1 := (hmom n nn0).2 hrec
      have h2 : ENNReal.ofReal p ≤ P A := by
        refine h1.trans (measure_mono_ae (eX.mono fun a ha h => ?_))
        change X a ≤ -(c1 * Q)
        have : F a ≤ s - c1 * Q := h
        rw [ha]
        linarith
      have := ENNReal.toReal_mono (measure_ne_top P A) h2
      rwa [ENNReal.toReal_ofReal hp.le] at this
    have le : ∀ a, A.indicator (fun _ => (c1 * Q / 2) ^ 2) a ≤ (X a - δ) ^ 2 := by
      intro a
      by_cases ha : a ∈ A
      · rw [indicator_of_mem ha]
        have h1 : X a ≤ -(c1 * Q) := ha
        have h2 : 0 ≤ c1 * Q / 2 := by positivity
        have h3 : c1 * Q / 2 ≤ -(X a - δ) := by linarith
        have := pow_le_pow_left₀ h2 h3 2
        rwa [neg_sq] at this
      · rw [indicator_of_notMem ha]
        exact sq_nonneg _
    have := integral_mono ((integrable_const ((c1 * Q / 2) ^ 2)).indicator Am) (csq P X Xm X4i) le
    rw [integral_indicator_const _ Am, smul_eq_mul] at this
    refine le_trans ?_ this
    have := mul_le_mul_of_nonneg_right PA (sq_nonneg (c1 * Q / 2))
    have e : p * c1 ^ 2 * Q ^ 2 / 4 = p * (c1 * Q / 2) ^ 2 := by ring
    linarith
  -- the contradiction
  have pc : 0 < p * c1 ^ 2 := by positivity
  have small : κ * (2 + M4) * Q ^ 2 = p * c1 ^ 2 * Q ^ 2 / 16 := by
    rw [κe]
    field_simp
  have t1 : Cv * (b + 1) / 2 ≤ Cv * (3 * H * W + 1) := by
    have := mul_le_mul_of_nonneg_left hbhi hCv.le
    linarith [show Cv * (6 * H * W + 1) = 6 * (Cv * H * W) + Cv by ring,
      show Cv * (3 * H * W + 1) = 3 * (Cv * H * W) + Cv by ring,
      show Cv * (b + 1) = Cv * b + Cv by ring]
  have t2 : Cv * (3 * H * W) ≤ p * c1 ^ 2 * Q ^ 2 / 32 := by
    have h1 : 96 * Cv * H / (p * c1 ^ 2) ≤ Mb := le_max_right _ _
    rw [div_le_iff₀ pc] at h1
    have h2 := mul_le_mul_of_nonneg_right h1 W0.le
    have h3 := mul_le_mul_of_nonneg_left WQ pc.le
    have e1 : Mb * (p * c1 ^ 2) * W = p * c1 ^ 2 * (Mb * W) := by ring
    have e2 : 96 * Cv * H * W = 32 * (Cv * (3 * H * W)) := by ring
    linarith
  have t3 : Cv < p * c1 ^ 2 * Q ^ 2 / 32 := by
    have h1 : 32 * Cv / (p * c1 ^ 2) + 1 ≤ Q := (le_max_right _ _).trans (hbig.trans Qlow)
    have h2 : Q ≤ Q ^ 2 := by
      rw [pow_two]
      exact le_mul_of_one_le_left Q0.le Q1
    have h3 : 32 * Cv / (p * c1 ^ 2) < Q ^ 2 := by linarith
    rw [div_lt_iff₀ pc] at h3
    linarith
  have t4 : 0 < p * c1 ^ 2 * Q ^ 2 := by positivity
  have e : Cv * (3 * H * W + 1) = Cv * (3 * H * W) + Cv := by ring
  linarith

end Ch3
end ProximityRoutesKPZ
