/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ProximityRoutesKPZ.Ch2.Extend
public import ProximityRoutesKPZ.Ch2.Tube
public import ProximityRoutesKPZ.Ch2.Upper

/-!
# Chapter 2, §3: moving an end

This replaces the compactness of Lemma 3.1. In the frame of a segment of length `σ ~ L`, moving the
near end by `O(A)` along the segment and by `δ W` across it, with `W = √(L A)`, changes the cost
by the change of the coordinate along the segment, up to `ε A`, except with probability `γ`.
The route is cut at the distance `τ L` from the near end; it stays in a tube there (Lemma 2.2);
both ends are joined to the cell which it crosses, and the first bound at the length `τ L` controls
the two connections.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Set Metric Filter Real
open ProximityRoutesKPZ.Grid ProximityRoutesKPZ.Linear ProximityRoutesKPZ.Good
  ProximityRoutesKPZ.Cells
open scoped ENNReal Topology

namespace ProximityRoutesKPZ
namespace Ch2

universe u

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} {ω : Ω → Set ℂ}
  {E : Set ℂ → ℂ → ℂ → Prop} {V : Set ℂ} {μ α L A : ℝ}

/-- A route which starts below a level and ends above it has a step across the level. -/
lemma exists_crossing {E : Set ℂ → ℂ → ℂ → Prop} {V : Set ℂ} (f : ℂ → ℝ) (t : ℝ) :
    ∀ (l : List ℂ), l.IsChain (E V) → ∀ u v : ℂ, l.head? = some u → l.getLast? = some v →
      f u < t → t ≤ f v → ∃ p q : ℂ, p ∈ l ∧ q ∈ l ∧ E V p q ∧ f p < t ∧ t ≤ f q := by
  intro l
  induction l with
  | nil => intro _ u v hu; simp at hu
  | cons a l ih =>
    intro hc u v hu hv h1 h2
    cases l with
    | nil =>
      simp at hu hv
      subst hu hv
      exact absurd h2 (not_le.2 h1)
    | cons b l =>
      have hab : E V a b := (List.isChain_cons_cons.1 hc).1
      have hc' := (List.isChain_cons_cons.1 hc).2
      by_cases h : f b < t
      · obtain ⟨p, q, hp, hq, h3⟩ := ih hc' b v rfl (by rwa [List.getLast?_cons_cons] at hv) h h2
        exact ⟨p, q, List.mem_cons_of_mem _ hp, List.mem_cons_of_mem _ hq, h3⟩
      · have hau : a = u := by simpa using hu
        exact ⟨a, b, List.mem_cons_self, List.mem_cons_of_mem _ List.mem_cons_self, hab,
          hau ▸ h1, not_lt.1 h⟩

/-- Convexity of the norm: the change of the distance is at most the change of the first
coordinate, up to the slope. -/
lemma norm_move {t h a0 a1 b0 b1 K T : ℝ} (hT : 0 < T) (hta : T ≤ t - a0) (hk : |h - b0| ≤ K) :
    ‖(⟨t - a0, h - b0⟩ : ℂ)‖ - ‖(⟨t - a1, h - b1⟩ : ℂ)‖
      ≤ (a1 - a0) + K ^ 2 / T ^ 2 * |a1 - a0| + K * |b1 - b0| / T := by
  set v0 : ℂ := ⟨t - a0, h - b0⟩ with hv0
  set v1 : ℂ := ⟨t - a1, h - b1⟩ with hv1
  set n : ℝ := ‖v0‖ with hn
  have hp : 0 < t - a0 := hT.trans_le hta
  have hpn : t - a0 ≤ n := (le_abs_self _).trans (Complex.abs_re_le_norm v0)
  have hn0 : 0 < n := hp.trans_le hpn
  have hsq : n ^ 2 = (t - a0) ^ 2 + (h - b0) ^ 2 := by
    rw [hn, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [hv0]
    ring
  have hK : 0 ≤ K := (abs_nonneg _).trans hk
  have inner : (t - a0) * (t - a1) + (h - b0) * (h - b1) ≤ n * ‖v1‖ := by
    have h1 := Complex.re_le_norm ((starRingEnd ℂ) v0 * v1)
    rw [norm_mul, Complex.norm_conj, ← hn] at h1
    refine le_trans (le_of_eq ?_) h1
    simp [hv0, hv1, Complex.mul_re]
    try ring
  have main : n * (n - ‖v1‖) ≤ (t - a0) * (a1 - a0) + (h - b0) * (b1 - b0) := by
    have e : n * (n - ‖v1‖) = n ^ 2 - n * ‖v1‖ := by ring
    have e2 : (t - a0) * (a1 - a0) + (h - b0) * (b1 - b0)
        = (t - a0) ^ 2 + (h - b0) ^ 2 - ((t - a0) * (t - a1) + (h - b0) * (h - b1)) := by ring
    linarith
  -- the excess of the norm over the first coordinate
  have exc : n - (t - a0) ≤ K ^ 2 / T := by
    rw [le_div_iff₀ hT]
    have h1 : (h - b0) ^ 2 ≤ K ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hk 2
    have h2 := mul_le_mul_of_nonneg_left (hta.trans hpn) (sub_nonneg.2 hpn)
    have h3 : (n - (t - a0)) * n ≤ (h - b0) ^ 2 := by
      have h4 := mul_le_mul_of_nonneg_left hpn hp.le
      have e : (n - (t - a0)) * n = n ^ 2 - (t - a0) * n := by ring
      have e' : (t - a0) * (t - a0) = (t - a0) ^ 2 := by ring
      linarith
    linarith
  have hTn : T ≤ n := hta.trans hpn
  have t1 : (t - a0) * (a1 - a0) ≤ n * ((a1 - a0) + K ^ 2 / T ^ 2 * |a1 - a0|) := by
    have h1 : (n - (t - a0)) * |a1 - a0| ≤ n * (K ^ 2 / T ^ 2 * |a1 - a0|) := by
      have h2 : n - (t - a0) ≤ n * (K ^ 2 / T ^ 2) := by
        refine exc.trans ?_
        have h3 := mul_le_mul_of_nonneg_right hTn (show 0 ≤ K ^ 2 / T ^ 2 by positivity)
        have e : T * (K ^ 2 / T ^ 2) = K ^ 2 / T := by field_simp
        linarith
      have := mul_le_mul_of_nonneg_right h2 (abs_nonneg (a1 - a0))
      linarith
    have h4 : -((n - (t - a0)) * (a1 - a0)) ≤ (n - (t - a0)) * |a1 - a0| := by
      rw [← mul_neg]
      exact mul_le_mul_of_nonneg_left (neg_le_abs _) (sub_nonneg.2 hpn)
    linarith
  have t2 : (h - b0) * (b1 - b0) ≤ n * (K * |b1 - b0| / T) := by
    have h1 : (h - b0) * (b1 - b0) ≤ K * |b1 - b0| := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right hk (abs_nonneg _)
    refine h1.trans ?_
    have h2 : 0 ≤ K * |b1 - b0| := mul_nonneg hK (abs_nonneg _)
    rw [mul_div_assoc', le_div_iff₀ hT, mul_comm n]
    exact mul_le_mul_of_nonneg_left hTn h2
  refine le_of_mul_le_mul_left ?_ hn0
  refine main.trans ((add_le_add t1 t2).trans (le_of_eq (by ring)))

set_option maxHeartbeats 3200000 in
/-- **Moving the near end.** -/
theorem exists_move (E : Set ℂ → ℂ → ℂ → Prop) (hE : IsNetworkRule E) (α : ℝ) (hα : 0 < α)
    (hα3 : α ≤ 1 / 3) (μ : ℝ) (hμ : 1 ≤ μ) (D ε γ : ℝ) (hD : 1 ≤ D) (hε : 0 < ε)
    (hγ : 0 < γ) :
    ∃ δ η L0 : ℝ, 0 < δ ∧ δ ≤ 1 ∧ 0 < η ∧ 1 ≤ L0 ∧
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (ω : Ω → Set ℂ), IsPoissonProcess P ω → ∀ L A : ℝ, Setting E μ P ω α L A → L0 ≤ L →
          A ≤ η * L → ∀ (x f : ℂ), ‖f‖ = 1 → ∀ σ : ℝ, L ≤ σ → σ ≤ 2 * L →
            P {a | ∃ a0 b0 a1 b1 : ℝ, ∃ z' : ℂ, |a0| ≤ D * A ∧ |a1| ≤ D * A ∧
                |b0| ≤ D * √(L * A) ∧ |b1| ≤ D * √(L * A) ∧ |b1 - b0| ≤ δ * √(L * A) ∧
                dist z' (x + f * (σ : ℂ)) ≤ √(L * A) ∧
                (nearest (ω a) (x + f * ⟨a0, b0⟩)).Subsingleton ∧
                (nearest (ω a) (x + f * ⟨a1, b1⟩)).Subsingleton ∧
                (nearest (ω a) z').Subsingleton ∧
                cst E μ (ω a) (x + f * ⟨a1, b1⟩) z' + (a1 - a0) + ε * A
                  < cst E μ (ω a) (x + f * ⟨a0, b0⟩) z'} ≤ ENNReal.ofReal γ := by
  have hμ0 : 0 < μ := one_pos.trans_le hμ
  have hD0 : 0 < D := one_pos.trans_le hD
  obtain ⟨ct, Ct, Bt, hct, hCt, hBt, htube⟩ := exists_tube.{u} E hE α hα hα3 μ hμ
  obtain ⟨K, η1, L1, hK, hη1, hL1, hext⟩ :=
    exists_setting_extend.{u} E hE α hα hα3 μ hμ (4 * Bt) (by linarith)
  obtain ⟨Cb, hCb, hball⟩ := exists_ball_bound.{u} E hE α hα hα3
  obtain ⟨Ke, Be, ce, hKe, hBe, hce, hroad⟩ := exists_roadErr.{u}
  obtain ⟨Ch, hCh, hhole⟩ := exists_hole.{u}
  -- the height of the tube
  set H : ℝ := max 0 (√(log (4 * Ct / γ + 1) / ct)) with hH
  have hH0 : 0 ≤ H := le_max_left _ _
  have hHtail : Ct * exp (-ct * H ^ 2) ≤ γ / 4 := by
    have h1 : 0 < 4 * Ct / γ + 1 := by positivity
    have h2 : 0 ≤ log (4 * Ct / γ + 1) := log_nonneg (by
      have : 0 ≤ 4 * Ct / γ := by positivity
      linarith)
    have h3 : log (4 * Ct / γ + 1) / ct ≤ H ^ 2 := by
      have h4 : √(log (4 * Ct / γ + 1) / ct) ≤ H := le_max_right _ _
      have h5 := pow_le_pow_left₀ (sqrt_nonneg _) h4 2
      rwa [sq_sqrt (div_nonneg h2 hct.le)] at h5
    rw [div_le_iff₀ hct] at h3
    have h6 : exp (-ct * H ^ 2) ≤ (4 * Ct / γ + 1)⁻¹ := by
      rw [← exp_log h1, ← exp_neg]
      exact exp_le_exp.2 (by linarith)
    refine (mul_le_mul_of_nonneg_left h6 hCt.le).trans ?_
    rw [← div_eq_mul_inv, div_le_iff₀ h1]
    have e : γ / 4 * (4 * Ct / γ + 1) = Ct + γ / 4 := by field_simp
    linarith
  set K' : ℝ := (2 * D) ^ 2 * K with hK'
  have h2D : 1 ≤ 2 * D := by linarith
  have hK'1 : 1 ≤ K' := one_le_mul_of_one_le_of_one_le (one_le_pow₀ h2D) hK
  have hK'0 : 0 < K' := one_pos.trans_le hK'1
  set h0 : ℝ := H * (2 * √(K' * 2)) + 1 with hh0
  have hh01 : 1 ≤ h0 := by
    have : 0 ≤ H * (2 * √(K' * 2)) := by positivity
    linarith
  set hh : ℝ := h0 + D + 3 with hhh
  have hhh0 : 0 < hh := by linarith
  -- the length of the last pieces
  set N0 : ℝ := (2 * D + 5) * (2 * h0 + 5) with hN0
  have hN00 : 0 < N0 := by positivity
  have htau : ∀ᶠ τ : ℝ in 𝓝[>] 0, τ ≤ 1 / 8 ∧
      N0 / τ ^ 2 * (2 * exp (-(ε / (16 * Cb) * τ ^ (-α)))) ≤ γ / 4 := by
    have h1 : ∀ᶠ τ : ℝ in 𝓝[>] 0, τ ≤ 1 / 8 :=
      eventually_nhdsWithin_of_eventually_nhds (eventually_le_nhds (by norm_num))
    have h2 := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (2 / α) (ε / (16 * Cb))
      (by positivity)).comp (tendsto_rpow_neg_nhdsGT_zero (neg_lt_zero.2 hα))
    have h3 := h2.eventually_le_const (u := γ / (8 * N0)) (by positivity)
    filter_upwards [h1, h3, self_mem_nhdsWithin] with τ k1 k3 k4
    have hτ0 : (0 : ℝ) < τ := k4
    refine ⟨k1, ?_⟩
    simp only [Function.comp_apply] at k3
    have e : (τ ^ (-α)) ^ (2 / α) = (τ ^ 2)⁻¹ := by
      rw [← rpow_mul hτ0.le, show -α * (2 / α) = -((2 : ℕ) : ℝ) by push_cast; field_simp,
        rpow_neg hτ0.le, rpow_natCast]
    rw [e, neg_mul] at k3
    have := mul_le_mul_of_nonneg_left k3 (show 0 ≤ 2 * N0 by positivity)
    have e2 : 2 * N0 * (γ / (8 * N0)) = γ / 4 := by field_simp; ring
    rw [e2] at this
    exact le_trans (le_of_eq (by ring)) this
  obtain ⟨τ, ⟨hτ8, hτN⟩, hτ0'⟩ := (htau.and self_mem_nhdsWithin).exists
  have hτ0 : (0 : ℝ) < τ := hτ0'
  set δ : ℝ := τ * min 1 (ε / (16 * hh)) with hδ
  have hδ0 : 0 < δ := mul_pos hτ0 (lt_min one_pos (by positivity))
  have hδτ : δ ≤ τ := mul_le_of_le_one_right hτ0.le (min_le_left _ _)
  have hδε : δ ≤ τ * (ε / (16 * hh)) := mul_le_mul_of_nonneg_left (min_le_right _ _) hτ0.le
  -- the size of `A` against `L`
  set η : ℝ := min η1 (min (1 / (2000000 * K')) (min (1 / (2 * K' * (H ^ 2 + 1)))
    (min (τ / 2000000) (min ((τ / (2 * D)) ^ 2) (min ((τ / (16 * D * hh)) ^ 2)
      (ε * τ ^ 2 / (32 * D * hh ^ 2))))))) with hη
  have hη0 : 0 < η := by
    refine lt_min hη1 (lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity)
      (lt_min (by positivity) (lt_min (by positivity) (by positivity))))))
  -- large `L`
  have hlarge : ∀ᶠ L : ℝ in atTop, L1 ≤ L ∧ 1000000 ≤ L ∧ 1000 ≤ τ * L ∧ 4 / τ ^ 2 ≤ L ∧
      16 * Ke / ε ≤ L ^ α ∧
      2 * exp (-(τ * L / (4 * Ch))) ≤ γ / 8 ∧
      (2 * (h0 * L + 3) + 1) * 49 * (Be * exp (2 * ce) * exp (-(ce * ε / (8 * Ke)) * L ^ α))
        ≤ γ / 4 := by
    have h1 : ∀ᶠ L : ℝ in atTop, 2 * exp (-(τ * L / (4 * Ch))) ≤ γ / 8 := by
      have := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 0 (τ / (4 * Ch)) (by positivity))
      have h2 := this.eventually_le_const (u := γ / 16) (by positivity)
      filter_upwards [h2] with L hL
      rw [rpow_zero, one_mul] at hL
      have e : -(τ / (4 * Ch)) * L = -(τ * L / (4 * Ch)) := by ring
      rw [e] at hL
      linarith
    have h3 : ∀ᶠ L : ℝ in atTop,
        (2 * (h0 * L + 3) + 1) * 49 * (Be * exp (2 * ce) * exp (-(ce * ε / (8 * Ke)) * L ^ α))
          ≤ γ / 4 := by
      set C3 : ℝ := (2 * h0 + 7) * 49 * (Be * exp (2 * ce)) with hC3
      have hC30 : 0 < C3 := by positivity
      have h4 := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero α⁻¹ (ce * ε / (8 * Ke))
        (by positivity)).comp (tendsto_rpow_atTop hα)
      have h5 := h4.eventually_le_const (u := γ / (4 * C3)) (by positivity)
      filter_upwards [h5, eventually_ge_atTop (1 : ℝ)] with L hL hL1
      have hL0 : 0 < L := one_pos.trans_le hL1
      simp only [Function.comp_apply] at hL
      rw [rpow_rpow_inv hL0.le hα.ne'] at hL
      have h6 : 2 * (h0 * L + 3) + 1 ≤ (2 * h0 + 7) * L := by
        have e : (2 * h0 + 7) * L = 2 * (h0 * L) + 7 * L := by ring
        linarith
      have h7 := mul_le_mul_of_nonneg_left hL hC30.le
      have e2 : C3 * (γ / (4 * C3)) = γ / 4 := by field_simp
      rw [e2] at h7
      refine le_trans ?_ h7
      have h8 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h6
        (show (0 : ℝ) ≤ 49 by norm_num))
        (show 0 ≤ Be * exp (2 * ce) * exp (-(ce * ε / (8 * Ke)) * L ^ α) by positivity)
      exact h8.trans (le_of_eq (by rw [hC3]; ring))
    filter_upwards [eventually_ge_atTop L1, eventually_ge_atTop (1000000 : ℝ),
      eventually_ge_atTop (1000 / τ), eventually_ge_atTop (4 / τ ^ 2),
      (tendsto_rpow_atTop hα).eventually_ge_atTop (16 * Ke / ε), h1, h3] with L k1 k2 k3 k4 k5 k6 k7
    refine ⟨k1, k2, ?_, k4, k5, k6, k7⟩
    rw [div_le_iff₀ hτ0] at k3
    linarith
  obtain ⟨L2, hL2⟩ := eventually_atTop.1 hlarge
  refine ⟨δ, η, max 1 L2, hδ0, hδτ.trans (by linarith), hη0, le_max_left _ _,
    fun Ω _ P _ ω hω L A hS hL hA x f hf σ hσ1 hσ2 => ?_⟩
  obtain ⟨k1, k2, k3, k4, k5, k6, k7⟩ := hL2 L ((le_max_right _ _).trans hL)
  have hL0 : 0 < L := by linarith
  have hL1' : 1 ≤ L := by linarith
  have hA0 : 0 < A := (rpow_pos_of_pos hL0 _).trans_le hS.rpow_le
  have hA1 : 1 ≤ A := (one_le_rpow hL1' hα.le).trans hS.rpow_le
  have e1 : η ≤ η1 := min_le_left _ _
  have e2 : η ≤ 1 / (2000000 * K') := (min_le_right _ _).trans (min_le_left _ _)
  have e3 : η ≤ 1 / (2 * K' * (H ^ 2 + 1)) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have e4 : η ≤ τ / 2000000 := (min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _)))
  have e5 : η ≤ (τ / (2 * D)) ^ 2 := (min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have e6 : η ≤ (τ / (16 * D * hh)) ^ 2 := (min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      (min_le_left _ _)))))
  have e7 : η ≤ ε * τ ^ 2 / (32 * D * hh ^ 2) := (min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      (min_le_right _ _)))))
  have hAL : ∀ c : ℝ, η ≤ c → A ≤ c * L := fun c hc =>
    hA.trans (mul_le_mul_of_nonneg_right hc hL0.le)
  set W : ℝ := √(L * A) with hW
  have hW2 : W ^ 2 = L * A := sq_sqrt (by positivity)
  have hW0 : 0 < W := sqrt_pos.2 (mul_pos hL0 hA0)
  have hAW : ∀ c : ℝ, 0 ≤ c → A ≤ c ^ 2 * L → A ≤ c * W := by
    intro c hc h
    refine (sq_le_sq₀ hA0.le (mul_nonneg hc hW0.le)).1 ?_
    rw [mul_pow, hW2, pow_two A]
    exact (mul_le_mul_of_nonneg_right h hA0.le).trans (le_of_eq (by ring))
  have hA8 : A ≤ L := by
    have h1 : η ≤ 1 := e4.trans (by
      rw [div_le_one (by norm_num)]
      linarith)
    have := hAL 1 h1
    linarith
  have hWL : W ≤ L := by
    refine (sq_le_sq₀ hW0.le hL0.le).1 ?_
    rw [hW2, pow_two]
    exact mul_le_mul_of_nonneg_left hA8 hL0.le
  have hAsmall : A ≤ τ / (2 * D) * W := hAW _ (by positivity) (hAL _ e5)
  have hWsmall : W ≤ τ / (16 * D * hh) * L := by
    refine (sq_le_sq₀ hW0.le (by positivity)).1 ?_
    rw [hW2, mul_pow, pow_two L, ← mul_assoc]
    have := mul_le_mul_of_nonneg_left (hAL _ e6) hL0.le
    exact this.trans (le_of_eq (by ring))
  have hhh1 : 1 ≤ hh := by rw [hhh]; linarith
  have hDhW : D * hh * W ≤ τ * L / 16 := by
    have := mul_le_mul_of_nonneg_left hWsmall (mul_pos hD0 hhh0).le
    exact this.trans (le_of_eq (by field_simp))
  have hDW : D * W ≤ τ * L / 16 := by
    have h1 := mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hD0.le hhh1) hW0.le
    linarith
  have hhW : hh * W ≤ τ * L / 16 := by
    have h1 := mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hhh0.le hD) hW0.le
    linarith
  have hDA : D * A ≤ τ * W / 2 := by
    have := mul_le_mul_of_nonneg_left hAsmall hD0.le
    exact this.trans (le_of_eq (by field_simp))
  have hτL : τ * L ≤ L / 8 := by
    have := mul_le_mul_of_nonneg_right hτ8 hL0.le
    linarith
  have hτW : τ * W ≤ W / 8 := by
    have := mul_le_mul_of_nonneg_right hτ8 hW0.le
    linarith
  -- the tube
  have hS' := hext Ω P ω hω L A hS k1 (hAL _ e1)
  set A' : ℝ := (2 * D) ^ 2 * (K * (4 * Bt) ^ α * A) with hA'
  have h4B : 1 ≤ 4 * Bt := by linarith
  have h4Ba : 1 ≤ (4 * Bt) ^ α := one_le_rpow h4B hα.le
  have hS'' : Setting E μ P ω α (4 * Bt * L) A' := by
    have hle : K * (4 * Bt) ^ α * A ≤ A' :=
      le_mul_of_one_le_left (by positivity) (one_le_pow₀ h2D)
    refine ⟨hS'.one_le, hS'.rpow_le.trans hle, fun s hs hsL => (hS'.q_le s hs hsL).trans ?_⟩
    unfold Qs
    exact mul_le_mul_of_nonneg_left hle (rpow_nonneg (div_nonneg (Nat.cast_nonneg _)
      (by positivity)) _)
  have hσ0 : 0 < σ := hL0.trans_le hσ1
  set Qσ : ℝ := Qs α (4 * Bt * L) A' σ with hQσ
  have eQσ : Qσ = K' * (σ / L) ^ α * A := by
    rw [hQσ]
    unfold Qs
    have e : σ / (4 * Bt * L) = (σ / L) / (4 * Bt) := by rw [div_div, mul_comm L]
    rw [e, div_rpow (div_nonneg hσ0.le hL0.le) (by positivity), hA', hK']
    have := (rpow_pos_of_pos (show 0 < 4 * Bt by positivity) α).ne'
    field_simp
  have hσL1 : 1 ≤ (σ / L) ^ α := one_le_rpow ((one_le_div hL0).2 hσ1) hα.le
  have hσL2 : (σ / L) ^ α ≤ 2 := by
    have h1 : σ / L ≤ 2 := (div_le_iff₀ hL0).2 hσ2
    refine (rpow_le_rpow (div_nonneg hσ0.le hL0.le) h1 hα.le).trans ?_
    have := rpow_le_rpow_of_exponent_le one_le_two (show α ≤ 1 by linarith)
    rwa [rpow_one] at this
  have hQlo : (2 * D) ^ 2 * A ≤ Qσ := by
    rw [eQσ, hK']
    refine mul_le_mul_of_nonneg_right ?_ hA0.le
    exact (le_mul_of_one_le_right (sq_nonneg (2 * D)) hK).trans
      (le_mul_of_one_le_right (by positivity) hσL1)
  have hQhi : Qσ ≤ K' * 2 * A := by
    rw [eQσ]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hσL2 hK'0.le) hA0.le
  have hQσ0 : 0 < Qσ := (mul_pos (pow_pos (by linarith : (0 : ℝ) < 2 * D) 2) hA0).trans_le hQlo
  set Wt : ℝ := √(σ * Qσ) with hWt
  have hWtlo : 2 * D * W ≤ Wt := by
    rw [hWt]
    refine le_sqrt_of_sq_le ?_
    rw [mul_pow, hW2]
    have := mul_le_mul hσ1 hQlo (by positivity) hσ0.le
    exact le_trans (le_of_eq (by ring)) this
  have hWthi : Wt ≤ 2 * √(K' * 2) * W := by
    rw [hWt]
    refine (sqrt_le_left (by positivity)).2 ?_
    rw [mul_pow, mul_pow, sq_sqrt (by positivity), hW2]
    have h1 := mul_le_mul hσ2 hQhi hQσ0.le (by positivity)
    have : 0 ≤ K' * L * A := by positivity
    linarith
  have hHW : H * Wt ≤ (h0 - 1) * W := by
    have := mul_le_mul_of_nonneg_left hWthi hH0
    refine this.trans (le_of_eq ?_)
    rw [hh0]; ring
  have htub := htube Ω P ω hω (4 * Bt * L) A' hS'' x f hf σ (by linarith) (by
      have h1 := mul_le_mul_of_nonneg_left (hAL _ e2) (show 0 ≤ K' * 2 by positivity)
      have e : K' * 2 * (1 / (2000000 * K') * L) = L / 1000000 := by field_simp; ring
      rw [e] at h1
      rw [← hQσ]
      linarith) (by
      have := mul_le_mul_of_nonneg_left hσ2 (zero_le_one.trans hBt)
      have : 0 ≤ Bt * L := mul_nonneg (zero_le_one.trans hBt) hL0.le
      linarith) H hH0 (by
      rw [← hQσ, ← hWt, le_div_iff₀ (sqrt_pos.2 (mul_pos hσ0 hQσ0))]
      refine (sq_le_sq₀ (by positivity) hσ0.le).1 ?_
      rw [← hWt, mul_pow, hWt, sq_sqrt (by positivity)]
      have h1 : H ^ 2 * Qσ ≤ σ := by
        have h2 := mul_le_mul_of_nonneg_left hQhi (sq_nonneg H)
        have h3 := mul_le_mul_of_nonneg_left (hAL _ e3)
          (show 0 ≤ (H ^ 2 + 1) * (K' * 2) by positivity)
        have e : (H ^ 2 + 1) * (K' * 2) * (1 / (2 * K' * (H ^ 2 + 1)) * L) = L := by
          have : H ^ 2 + 1 ≠ 0 := by positivity
          field_simp
        rw [e] at h3
        have h4 : H ^ 2 * (K' * 2 * A) ≤ (H ^ 2 + 1) * (K' * 2) * A := by
          have : 0 ≤ K' * 2 * A := by positivity
          linarith
        linarith
      have := mul_le_mul_of_nonneg_left h1 hσ0.le
      exact le_trans (le_of_eq (by ring)) (this.trans_eq (by ring)))
  rw [← hQσ, ← hWt] at htub
  -- the balls at the length `τ L`
  set r : ℝ := √(τ * L * Qs α L A (τ * L)) with hr
  have hτL0 : 0 < τ * L := mul_pos hτ0 hL0
  have hQτ : Qs α L A (τ * L) = τ ^ α * A := by
    unfold Qs
    rw [mul_div_assoc, div_self hL0.ne', mul_one]
  have hτa0 : 0 < τ ^ α := rpow_pos_of_pos hτ0 _
  have hτa1 : τ ^ α ≤ 1 := rpow_le_one hτ0.le (by linarith) hα.le
  have hττa : τ ≤ τ ^ α := by
    have := rpow_le_rpow_of_exponent_ge hτ0 (show τ ≤ 1 by linarith) (show α ≤ 1 by linarith)
    rwa [rpow_one] at this
  have hr2 : r ^ 2 = τ * L * (τ ^ α * A) := by
    rw [hr, sq_sqrt (by rw [hQτ]; positivity), hQτ]
  have hr0 : 0 ≤ r := sqrt_nonneg _
  have hrlo : τ * W ≤ r := by
    refine (sq_le_sq₀ (by positivity) hr0).1 ?_
    rw [mul_pow, hW2, hr2]
    have := mul_le_mul_of_nonneg_left hττa (show 0 ≤ τ * L * A by positivity)
    exact le_trans (le_of_eq (by ring)) (this.trans_eq (by ring))
  have hrhi : r ≤ W := by
    refine (sq_le_sq₀ hr0 hW0.le).1 ?_
    rw [hr2, hW2]
    have h1 := mul_le_mul (show τ * L ≤ L by linarith) (mul_le_of_le_one_left hA0.le hτa1)
      (by positivity) hL0.le
    exact h1
  have hr1 : 2 ≤ r := by
    refine le_trans ?_ hrlo
    have h1 : 2 ≤ τ * W := by
      refine (sq_le_sq₀ (by norm_num) (by positivity)).1 ?_
      rw [mul_pow, hW2]
      rw [div_le_iff₀ (by positivity)] at k4
      have := mul_le_mul_of_nonneg_left hA1 (show 0 ≤ τ ^ 2 * L by positivity)
      linarith
    exact h1
  have hrpos : 0 < r := by linarith
  set M1 : ℤ := ⌈D / τ⌉ + 1 with hM1
  set N1 : ℤ := ⌈h0 / τ⌉ + 1 with hN1
  set xm : ℤ → ℂ := fun m => x + f * ⟨0, m * r⟩ with hxm
  set cn : ℤ → ℂ := fun n => x + f * ⟨τ * L, n * r⟩ with hcn
  set I : Finset (ℤ × ℤ) := (Finset.Icc (-M1) M1 ×ˢ Finset.Icc (-N1) N1).filter fun p =>
    |(p.1 : ℝ) * r| ≤ (D + 1) * W ∧ |(p.2 : ℝ) * r| ≤ (h0 + 1) * W with hI
  -- the first bound on the pairs of balls
  have hpair : ∀ p ∈ I, ∃ Z : Ω → ℝ, ExpBound P Z (Cb * (2 * τ ^ α * A)) ∧
      ∀ᵐ a ∂P, ∀ u v : ℂ, dist u (xm p.1) ≤ 2 * r → dist v (cn p.2) ≤ 2 * r →
        (nearest (ω a) u).Subsingleton → (nearest (ω a) v).Subsingleton →
        |cst E μ (ω a) u v - dist u v| ≤ Z a := by
    intro p hp
    obtain ⟨-, hp1, hp2⟩ := Finset.mem_filter.1 hp
    have ed : dist (xm p.1) (cn p.2) = ‖(⟨τ * L, p.2 * r - p.1 * r⟩ : ℂ)‖ := by
      have e : cn p.2 - xm p.1 = f * ⟨τ * L, p.2 * r - p.1 * r⟩ := by
        have e' : (⟨τ * L, p.2 * r - p.1 * r⟩ : ℂ)
            = ⟨τ * L, p.2 * r⟩ - ⟨0, p.1 * r⟩ := by
          apply Complex.ext <;> simp
        rw [e']
        simp only [hxm, hcn]
        ring
      rw [dist_comm, dist_eq_norm, e, norm_mul, hf, one_mul]
    set s : ℝ := dist (xm p.1) (cn p.2) with hsd
    have hslo : τ * L ≤ s := by
      rw [ed]
      exact (le_abs_self _).trans (Complex.abs_re_le_norm (⟨τ * L, p.2 * r - p.1 * r⟩ : ℂ))
    have hshi : s ≤ 2 * (τ * L) := by
      rw [ed]
      refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
      change |τ * L| + |(p.2 : ℝ) * r - p.1 * r| ≤ 2 * (τ * L)
      rw [abs_of_pos hτL0]
      have h1 := abs_sub ((p.2 : ℝ) * r) (p.1 * r)
      have h2 : (h0 + 1) * W + (D + 1) * W ≤ hh * W := by
        have e : (h0 + 1) * W + (D + 1) * W = (h0 + D + 2) * W := by ring
        rw [e]
        exact mul_le_mul_of_nonneg_right (by rw [hhh]; linarith) hW0.le
      linarith
    have hs0 : 0 < s := hτL0.trans_le hslo
    have hsL : s ≤ L := by linarith
    have hQs1 : Qs α L A s ≤ A := by
      unfold Qs
      exact mul_le_of_le_one_left hA0.le
        (rpow_le_one (div_nonneg hs0.le hL0.le) ((div_le_one hL0).2 hsL) hα.le)
    have hQs2 : Qs α L A s ≤ 2 * τ ^ α * A := by
      refine (Qs_mono hα.le hL0 hA0.le hs0.le hshi).trans ?_
      have e : Qs α L A (2 * (τ * L)) = (2 : ℝ) ^ α * (τ ^ α * A) := by
        rw [Qs_mul hL0 (by norm_num) hτL0.le, hQτ]
      have h2 : (2 : ℝ) ^ α ≤ 2 := by
        have := rpow_le_rpow_of_exponent_le one_le_two (show α ≤ 1 by linarith)
        rwa [rpow_one] at this
      rw [e, mul_assoc]
      exact mul_le_mul_of_nonneg_right h2 (by positivity)
    obtain ⟨Z, hZ, hZb⟩ := hball Ω P ω hω μ hμ L A hS (xm p.1) (cn p.2) (by rw [← hsd]; linarith)
      (by rw [← hsd]; linarith) (by
        rw [← hsd]
        have := hAL _ e4
        linarith)
    rw [← hsd] at hZ hZb
    refine ⟨Z, hZ.mono (mul_le_mul_of_nonneg_left hQs2 hCb.le), hZb.mono fun a ha u v hu hv => ?_⟩
    have hrs : r ≤ √(s * Qs α L A s) := by
      rw [hr]
      exact sqrt_le_sqrt (mul_le_mul hslo (Qs_mono hα.le hL0 hA0.le hτL0.le hslo)
        (by rw [hQτ]; positivity) hs0.le)
    exact ha u v (hu.trans (mul_le_mul_of_nonneg_left hrs two_pos.le))
      (hv.trans (mul_le_mul_of_nonneg_left hrs two_pos.le))
  choose! Z hZ hZb using hpair
  -- the local errors and the holes
  have hroad' := fun q => hroad Ω P ω hω E hE q
  choose e he_meas he0 heR heT using hroad'
  obtain ⟨Na, hNa, -, hNan⟩ := hhole Ω P ω hω x
  obtain ⟨Nb, hNb, -, hNbn⟩ := hhole Ω P ω hω (x + f * (σ : ℂ))
  set J : ℤ := ⌈h0 * W⌉ + 1 with hJ
  set Cl : Finset (ℤ × ℤ) := (Finset.Icc (-J) J ×ˢ sqr 3).image
    fun p => cellAt (x + f * ⟨τ * L, p.1⟩) p.2 with hCl
  set Bt1 : Set Ω := {a | ∃ z z' : ℂ, dist z x ≤ Wt ∧ dist z' (x + f * (σ : ℂ)) ≤ Wt ∧
      (nearest (ω a) z).Subsingleton ∧ (nearest (ω a) z').Subsingleton ∧
      ∃ l, Connects E (ω a) (nearest (ω a) z) (nearest (ω a) z') l ∧
        pathLength l ≤ Rate.T E (ω a) z z' + 1 ∧
        ∃ y ∈ l, H * Wt < |((starRingEnd ℂ) f * (y - x)).im|} with hBt1
  set Bt2 : Set Ω := ⋃ p ∈ I, {a | ε * A / 8 ≤ |Z p a|} with hBt2
  set Bt3 : Set Ω := ⋃ q ∈ Cl, {a | ε * A / 8 < e q a} with hBt3
  set Bt4 : Set Ω := {a | τ * L / 4 ≤ |Na a|} ∪ {a | τ * L / 4 ≤ |Nb a|} with hBt4
  -- outside the bad events the move is as claimed
  have incl : ∀ᵐ a ∂P, a ∈ {a | ∃ a0 b0 a1 b1 : ℝ, ∃ z' : ℂ, |a0| ≤ D * A ∧ |a1| ≤ D * A ∧
        |b0| ≤ D * W ∧ |b1| ≤ D * W ∧ |b1 - b0| ≤ δ * W ∧ dist z' (x + f * (σ : ℂ)) ≤ W ∧
        (nearest (ω a) (x + f * ⟨a0, b0⟩)).Subsingleton ∧
        (nearest (ω a) (x + f * ⟨a1, b1⟩)).Subsingleton ∧ (nearest (ω a) z').Subsingleton ∧
        cst E μ (ω a) (x + f * ⟨a1, b1⟩) z' + (a1 - a0) + ε * A
          < cst E μ (ω a) (x + f * ⟨a0, b0⟩) z'} → a ∈ Bt1 ∪ Bt2 ∪ Bt3 ∪ Bt4 := by
    have hZall : ∀ᵐ a ∂P, ∀ p ∈ I, ∀ u v : ℂ, dist u (xm p.1) ≤ 2 * r → dist v (cn p.2) ≤ 2 * r →
        (nearest (ω a) u).Subsingleton → (nearest (ω a) v).Subsingleton →
        |cst E μ (ω a) u v - dist u v| ≤ Z p a :=
      (ae_ball_iff I.countable_toSet).2 hZb
    have heRall : ∀ᵐ a ∂P, ∀ q, RoadErr E (ω a) q (e q a) := ae_all_iff.2 heR
    have hcen : ∀ᵐ a ∂P, ∀ q : ℤ × ℤ, (nearest (ω a) (xc q)).Subsingleton :=
      ae_all_iff.2 fun q => Rate.ae_nearest_unique hω (xc q)
    filter_upwards [hZall, heRall, hcen, hNan, hNbn, hω.ae_nearest, hω.ae_exists_shortest hE,
      Rate.ae_triangle_sub hω hE] with a hZa hea hce' hna hnb hne hsh tri
    rintro ⟨a0, b0, a1, b1, z', ha0, ha1, hb0, hb1, hbb, hz', nz0, nz, nz', hbad⟩
    by_contra hcon
    simp only [mem_union, not_or] at hcon
    obtain ⟨⟨⟨c1, c2⟩, c3⟩, c4⟩ := hcon
    set z0 : ℂ := x + f * ⟨a0, b0⟩ with hz0
    set z : ℂ := x + f * ⟨a1, b1⟩ with hz
    set co : ℂ → ℂ := fun w => (starRingEnd ℂ) f * (w - x) with hco
    have hff : f * (starRingEnd ℂ) f = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hf]
      simp
    have hff' : (starRingEnd ℂ) f * f = 1 := by rw [mul_comm, hff]
    have back : ∀ w : ℂ, x + f * co w = w := by
      intro w
      simp only [hco]
      rw [← mul_assoc, hff, one_mul, add_sub_cancel]
    have co_mk : ∀ c : ℂ, co (x + f * c) = c := by
      intro c
      simp only [hco]
      rw [add_sub_cancel_left, ← mul_assoc, hff', one_mul]
    have co_dist : ∀ v w : ℂ, ‖co v - co w‖ = dist v w := by
      intro v w
      simp only [hco]
      rw [← mul_sub, norm_mul, Complex.norm_conj, hf, one_mul, sub_sub_sub_cancel_right,
        dist_eq_norm]
    have cox : co x = 0 := by simp [hco]
    have co_x : ∀ w : ℂ, ‖co w‖ = dist w x := fun w => by rw [← co_dist, cox, sub_zero]
    have n2 : ∀ p q : ℝ, ‖(⟨p, q⟩ : ℂ)‖ ≤ |p| + |q| := fun p q =>
      Complex.norm_le_abs_re_add_abs_im _
    have dz0 : dist z0 x ≤ D * A + D * W := by
      rw [← co_x, hz0, co_mk]
      exact (n2 _ _).trans (add_le_add ha0 hb0)
    have dz : dist z x ≤ D * A + D * W := by
      rw [← co_x, hz, co_mk]
      exact (n2 _ _).trans (add_le_add ha1 hb1)
    have hτWr : τ * W ≤ r := hrlo
    have hDAW : D * A ≤ D * W := by
      have h1 : A ≤ W := by
        have := hAW 1 zero_le_one (by rw [one_pow, one_mul]; exact hA8)
        rwa [one_mul] at this
      exact mul_le_mul_of_nonneg_left h1 hD0.le
    -- the shortest route
    obtain ⟨l, hl, hlen⟩ : ∃ l, Connects E (ω a) (nearest (ω a) z) (nearest (ω a) z') l ∧
        pathLength l = Rate.T E (ω a) z z' := by
      have := hsh ∅ finite_empty (nearest (ω a) z) (nearest (ω a) z') (hne z).2
        (fun w hw => Or.inl hw.1) (fun w hw => Or.inl hw.1) (hne z).1 (hne z').1
      rwa [union_empty] at this
    have htubel : ∀ y ∈ l, |(co y).im| ≤ (h0 - 1) * W := by
      intro y hy
      refine le_trans ?_ hHW
      by_contra h
      refine c1 ⟨z, z', ?_, ?_, nz, nz', l, hl, by rw [hlen]; linarith, y, hy, not_le.1 h⟩
      · linarith
      · have h1 : W ≤ 2 * D * W := le_mul_of_one_le_left hW0.le h2D
        linarith
    -- the holes
    have hNa' : Na a < τ * L / 4 :=
      (le_abs_self _).trans_lt (not_le.1 fun h => c4 (Or.inl h))
    have hNb' : Nb a < τ * L / 4 :=
      (le_abs_self _).trans_lt (not_le.1 fun h => c4 (Or.inr h))
    obtain ⟨u, hu, hhead⟩ := hl.head
    obtain ⟨v, hv, hlast⟩ := hl.last
    have hure : (co u).re < τ * L := by
      obtain ⟨u0, hu0⟩ := (hne x).1
      have h1 := hu.2 u0 hu0.1
      have h2 := hna u0 hu0
      have h3 := dist_triangle z x u0
      have h4 := dist_triangle u z x
      rw [dist_comm u z] at h4
      have h5 : (co u).re ≤ dist u x := by
        rw [← co_x]; exact (le_abs_self _).trans (Complex.abs_re_le_norm _)
      linarith
    have hvre : τ * L ≤ (co v).re := by
      obtain ⟨v0, hv0⟩ := (hne (x + f * (σ : ℂ))).1
      have h1 := hv.2 v0 hv0.1
      have h2 := hnb v0 hv0
      have h3 := dist_triangle z' (x + f * (σ : ℂ)) v0
      have h4 := dist_triangle v z' (x + f * (σ : ℂ))
      rw [dist_comm v z'] at h4
      have h5 : (co (x + f * (σ : ℂ))).re - (co v).re ≤ dist v (x + f * (σ : ℂ)) := by
        rw [dist_comm, ← co_dist, ← Complex.sub_re]
        exact (le_abs_self _).trans (Complex.abs_re_le_norm _)
      rw [co_mk, Complex.ofReal_re] at h5
      have h6 : W ≤ D * W := le_mul_of_one_le_left hW0.le hD
      linarith
    obtain ⟨p, q, hpl, hql, hpq, hpre, hqre⟩ :=
      exists_crossing (fun w => (co w).re) (τ * L) l hl.chain u v hhead hlast hure hvre
    -- the crossing point
    set t : ℝ := (τ * L - (co p).re) / ((co q).re - (co p).re) with ht
    have hden : 0 < (co q).re - (co p).re := by linarith
    have ht0 : 0 ≤ t := div_nonneg (by linarith) hden.le
    have ht1 : t ≤ 1 := (div_le_one hden).2 (by linarith)
    set Pt : ℂ := p + (t : ℂ) * (q - p) with hPt
    have hPseg : Pt ∈ segment ℝ p q := by
      rw [segment_eq_image']
      exact ⟨t, ⟨ht0, ht1⟩, by simp [hPt, Complex.real_smul]⟩
    have coP : co Pt = co p + (t : ℂ) * (co q - co p) := by
      simp only [hco, hPt]; ring
    have coPre : (co Pt).re = τ * L := by
      rw [coP, Complex.add_re, Complex.re_ofReal_mul, Complex.sub_re, ht,
        div_mul_cancel₀ _ hden.ne']
      ring
    set hP : ℝ := (co Pt).im with hhP
    have hPabs : |hP| ≤ (h0 - 1) * W := by
      have e1 : hP = (1 - t) * (co p).im + t * (co q).im := by
        rw [hhP, coP, Complex.add_im, Complex.im_ofReal_mul, Complex.sub_im]; ring
      rw [e1]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.2 ht1), abs_of_nonneg ht0]
      have k1 := mul_le_mul_of_nonneg_left (htubel p hpl) (sub_nonneg.2 ht1)
      have k2 := mul_le_mul_of_nonneg_left (htubel q hql) ht0
      linarith
    -- the cell
    set j : ℤ := round hP with hj
    have hjP : |hP - j| ≤ 1 / 2 := abs_sub_round hP
    have eh0 : (h0 - 1) * W = h0 * W - W := by ring
    have hW2' : 2 ≤ W := hr1.trans hrhi
    have hjJ : j ∈ Finset.Icc (-J) J := by
      have h1 : |(j : ℝ)| ≤ h0 * W + 1 := by
        have := abs_sub_abs_le_abs_sub (j : ℝ) hP
        rw [abs_sub_comm (j : ℝ)] at this
        linarith
      have h2 : |(j : ℝ)| ≤ (J : ℝ) := by
        have := Int.le_ceil (h0 * W)
        simp only [hJ]; push_cast; linarith
      have h3 := abs_le.1 h2
      rw [Finset.mem_Icc]
      exact ⟨by exact_mod_cast h3.1, by exact_mod_cast h3.2⟩
    have distP : ∀ y : ℝ, dist Pt (x + f * ⟨τ * L, y⟩) = |hP - y| := by
      intro y
      rw [← co_dist, co_mk]
      have e1 : co Pt - ⟨τ * L, y⟩ = ((hP - y : ℝ) : ℂ) * Complex.I := by
        apply Complex.ext
        · simp [coPre]
        · simp [hhP]
      rw [e1, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, norm_eq_abs]
    obtain ⟨i, hi, hPi⟩ := exists_cell (n := 3) (w := Pt) (x := x + f * ⟨τ * L, (j : ℝ)⟩) (by
      rw [distP]; push_cast; linarith)
    set qc : ℤ × ℤ := cellAt (x + f * ⟨τ * L, (j : ℝ)⟩) i with hqc
    have hqcl : qc ∈ Cl :=
      Finset.mem_image.2 ⟨(j, i), Finset.mem_product.2 ⟨hjJ, hi⟩, rfl⟩
    have hee : e qc a ≤ ε * A / 8 := not_lt.1 fun h => c3 (mem_iUnion₂.2 ⟨qc, hqcl, h⟩)
    set pc : ℂ := xc qc with hpc
    obtain ⟨lr, hlr, hlrl⟩ := hea qc p (hl.mem p hpl) q Pt hpq hPseg hPi
    have np : nearest (ω a) p = {p} := nearest_self (hl.mem p hpl)
    have nps : (nearest (ω a) p).Subsingleton := by rw [np]; exact subsingleton_singleton
    have Tpc : Rate.T E (ω a) p pc ≤ ε * A / 8 := by
      rw [← np] at hlr
      exact (routeDist_le hlr).trans (hlrl.trans hee)
    -- the triangle inequalities
    obtain ⟨m1, m2, hm1, hm2, hm12⟩ := split_route hl hpl
    rw [← np] at hm1 hm2
    have t1 : Rate.T E (ω a) z p ≤ pathLength m1 := routeDist_le hm1
    have t2 : Rate.T E (ω a) p z' ≤ pathLength m2 := routeDist_le hm2
    have t3 := tri z0 p z' nps
    have t4 := tri z0 pc p (hce' qc)
    have t5 := tri z p pc nps
    rw [Rate.T_comm hE pc p] at t4
    have hT : Rate.T E (ω a) z0 z' + Rate.T E (ω a) z pc
        ≤ Rate.T E (ω a) z z' + Rate.T E (ω a) z0 pc + ε * A / 4 := by linarith
    have hcst : cst E μ (ω a) z0 z' + cst E μ (ω a) z pc
        ≤ cst E μ (ω a) z z' + cst E μ (ω a) z0 pc + ε * A / 4 := by
      have h1 := div_le_div_of_nonneg_right hT hμ0.le
      simp only [add_div] at h1
      have h2 : ε * A / 4 / μ ≤ ε * A / 4 := div_le_self (by positivity) hμ
      unfold cst
      linarith
    -- the balls
    set m : ℤ := round (b0 / r) with hm
    set n : ℤ := round (hP / r) with hn
    have rnd : ∀ y : ℝ, |y - (round (y / r) : ℝ) * r| ≤ r / 2 := by
      intro y
      have h1 := abs_sub_round (y / r)
      have e1 : y - (round (y / r) : ℝ) * r = (y / r - round (y / r)) * r := by
        rw [sub_mul, div_mul_cancel₀ _ hrpos.ne']
      rw [e1, abs_mul, abs_of_pos hrpos]
      have := mul_le_mul_of_nonneg_right h1 hrpos.le
      linarith
    have hm1' := rnd b0
    have hn1' := rnd hP
    rw [← hm] at hm1'
    rw [← hn] at hn1'
    have hmr : |(m : ℝ) * r| ≤ (D + 1) * W := by
      have := abs_sub_abs_le_abs_sub ((m : ℝ) * r) b0
      rw [abs_sub_comm ((m : ℝ) * r)] at this
      rw [add_mul, one_mul]
      linarith
    have hnr : |(n : ℝ) * r| ≤ (h0 + 1) * W := by
      have := abs_sub_abs_le_abs_sub ((n : ℝ) * r) hP
      rw [abs_sub_comm ((n : ℝ) * r)] at this
      rw [add_mul, one_mul]
      linarith
    have idx : ∀ (k : ℤ) (c : ℝ), 0 ≤ c → |(k : ℝ) * r| ≤ c * W + r / 2 →
        k ∈ Finset.Icc (-(⌈c / τ⌉ + 1)) (⌈c / τ⌉ + 1) := by
      intro k c hc h
      have h1 : |(k : ℝ)| ≤ c / τ + 1 := by
        rw [abs_mul, abs_of_pos hrpos] at h
        have h2 : c * W ≤ c / τ * r := by
          have := mul_le_mul_of_nonneg_left hτWr (div_nonneg hc hτ0.le)
          refine le_trans (le_of_eq ?_) this
          field_simp
        have h3 : |(k : ℝ)| * r ≤ (c / τ + 1) * r := by
          rw [add_mul, one_mul]; linarith
        exact le_of_mul_le_mul_right h3 hrpos
      have h4 : |(k : ℝ)| ≤ ((⌈c / τ⌉ + 1 : ℤ) : ℝ) := by
        have := Int.le_ceil (c / τ)
        push_cast; linarith
      have h5 := abs_le.1 h4
      rw [Finset.mem_Icc]
      exact ⟨by exact_mod_cast h5.1, by exact_mod_cast h5.2⟩
    have hmI : m ∈ Finset.Icc (-M1) M1 := by
      refine idx m D hD0.le ?_
      have := abs_sub_abs_le_abs_sub ((m : ℝ) * r) b0
      rw [abs_sub_comm ((m : ℝ) * r)] at this
      linarith
    have hnI : n ∈ Finset.Icc (-N1) N1 := by
      refine idx n h0 (by linarith) ?_
      have := abs_sub_abs_le_abs_sub ((n : ℝ) * r) hP
      rw [abs_sub_comm ((n : ℝ) * r)] at this
      linarith
    have hmnI : (m, n) ∈ I :=
      Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hmI, hnI⟩, hmr, hnr⟩
    have dxm : ∀ a' b' : ℝ, dist (x + f * ⟨a', b'⟩) (xm m) ≤ |a'| + |b' - m * r| := by
      intro a' b'
      rw [← co_dist, co_mk]
      simp only [hxm]
      rw [co_mk]
      have e1 : (⟨a', b'⟩ : ℂ) - ⟨0, m * r⟩ = ⟨a', b' - m * r⟩ := by
        apply Complex.ext <;> simp
      rw [e1]
      exact n2 _ _
    have hδW : δ * W ≤ r := (mul_le_mul_of_nonneg_right hδτ hW0.le).trans hτWr
    have dz0m : dist z0 (xm m) ≤ 2 * r := by
      refine (dxm a0 b0).trans ?_
      linarith
    have dzm : dist z (xm m) ≤ 2 * r := by
      refine (dxm a1 b1).trans ?_
      have := abs_sub_le b1 b0 (m * r)
      linarith
    have dpc : dist pc (cn n) ≤ 2 * r := by
      have h1 := dist_triangle pc Pt (cn n)
      rw [dist_comm pc Pt] at h1
      have h2 : dist Pt (cn n) = |hP - n * r| := distP _
      linarith
    have Z0 := hZa (m, n) hmnI z0 pc dz0m dpc nz0 (hce' qc)
    have Z1 := hZa (m, n) hmnI z pc dzm dpc nz (hce' qc)
    have hZsmall : Z (m, n) a < ε * A / 8 :=
      (le_abs_self _).trans_lt (not_le.1 fun h => c2 (mem_iUnion₂.2 ⟨(m, n), hmnI, h⟩))
    -- the change of the distance
    have hco1 : |(co pc).re - τ * L| ≤ 1 := by
      rw [← coPre, ← Complex.sub_re]
      refine (Complex.abs_re_le_norm _).trans ?_
      rw [co_dist, dist_comm]
      exact hPi
    have hco2 : |(co pc).im - hP| ≤ 1 := by
      rw [hhP, ← Complex.sub_im]
      refine (Complex.abs_im_le_norm _).trans ?_
      rw [co_dist, dist_comm]
      exact hPi
    have dpcf : ∀ a' b' : ℝ, dist (x + f * ⟨a', b'⟩) pc
        = ‖(⟨(co pc).re - a', (co pc).im - b'⟩ : ℂ)‖ := by
      intro a' b'
      rw [dist_comm, ← co_dist, co_mk]
      congr 1
    have hk : |(co pc).im - b0| ≤ hh * W := by
      have h1 := abs_sub_le (co pc).im hP b0
      have h2 := abs_sub hP b0
      have h3 : (h0 - 1) * W + 1 + D * W ≤ hh * W := by
        have e1 : hh * W = (h0 - 1) * W + 4 * W + D * W := by rw [hhh]; ring
        linarith
      linarith
    have mv := norm_move (t := (co pc).re) (h := (co pc).im) (a0 := a0) (a1 := a1) (b0 := b0)
      (b1 := b1) (K := hh * W) (T := τ * L / 2) (by positivity) (by
        have h1 := (abs_le.1 hco1).1
        have h2 := (le_abs_self a0).trans (ha0.trans (hDAW.trans hDW))
        linarith) hk
    rw [← dpcf, ← dpcf] at mv
    have term2 : (hh * W) ^ 2 / (τ * L / 2) ^ 2 * |a1 - a0| ≤ ε * A / 4 := by
      have h1 : |a1 - a0| ≤ 2 * (D * A) := (abs_sub _ _).trans (by linarith)
      have e1 : (hh * W) ^ 2 / (τ * L / 2) ^ 2 = 4 * hh ^ 2 * A / (τ ^ 2 * L) := by
        rw [mul_pow, hW2]
        field_simp
        ring
      rw [e1]
      refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans ?_
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      have h2 := hAL _ e7
      have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 8 * D * hh ^ 2 * A by positivity)
      have e2 : 8 * D * hh ^ 2 * A * (ε * τ ^ 2 / (32 * D * hh ^ 2) * L)
          = ε * A / 4 * (τ ^ 2 * L) := by
        field_simp
        ring
      rw [e2] at h3
      exact le_trans (le_of_eq (by ring)) h3
    have term3 : hh * W * |b1 - b0| / (τ * L / 2) ≤ ε * A / 8 := by
      rw [div_le_iff₀ (by positivity)]
      have h1 := mul_le_mul_of_nonneg_left (hbb.trans (mul_le_mul_of_nonneg_right hδε hW0.le))
        (show 0 ≤ hh * W by positivity)
      have e1 : hh * W * (τ * (ε / (16 * hh)) * W) = ε * A / 8 * (τ * L / 2) := by
        have : hh * W * (τ * (ε / (16 * hh)) * W) = τ * ε * W ^ 2 / 16 := by
          field_simp
        rw [this, hW2]; ring
      rwa [e1] at h1
    have k0 := (abs_le.1 Z0).2
    have k1 := (abs_le.1 Z1).1
    have : 0 < ε * A := mul_pos hε hA0
    linarith
  -- the probabilities
  have q1 : P Bt1 ≤ ENNReal.ofReal (γ / 4) := htub.trans (ENNReal.ofReal_le_ofReal hHtail)
  have tailZ : ∀ p ∈ I, P {a | ε * A / 8 ≤ |Z p a|}
      ≤ ENNReal.ofReal (2 * exp (-(ε / (16 * Cb) * τ ^ (-α)))) := by
    intro p hp
    rw [← ofReal_measureReal (measure_ne_top _ _)]
    refine ENNReal.ofReal_le_ofReal (((hZ p hp).tail _).trans (le_of_eq ?_))
    congr 3
    rw [rpow_neg hτ0.le]
    have := hτa0.ne'
    have := hA0.ne'
    field_simp
    ring
  have q2 : P Bt2 ≤ ENNReal.ofReal (γ / 4) := by
    refine (measure_biUnion_finset_le _ _).trans ((Finset.sum_le_card_nsmul _ _ _ tailZ).trans ?_)
    rw [nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    refine ENNReal.ofReal_le_ofReal (le_trans ?_ hτN)
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have hcard : ∀ c : ℝ, 0 ≤ c → ((Finset.Icc (-(⌈c / τ⌉ + 1)) (⌈c / τ⌉ + 1)).card : ℝ)
        ≤ (2 * c + 5) / τ := by
      intro c hc
      have h0' : (0 : ℤ) ≤ ⌈c / τ⌉ := Int.ceil_nonneg (div_nonneg hc hτ0.le)
      have e1 : (Finset.Icc (-(⌈c / τ⌉ + 1)) (⌈c / τ⌉ + 1)).card
          = (2 * ⌈c / τ⌉ + 3).toNat := by
        rw [Int.card_Icc]; congr 1; ring
      have e2 : (((2 * ⌈c / τ⌉ + 3).toNat : ℕ) : ℝ) = 2 * (⌈c / τ⌉ : ℝ) + 3 := by
        have := Int.toNat_of_nonneg (show 0 ≤ 2 * ⌈c / τ⌉ + 3 by omega)
        exact_mod_cast this
      rw [e1, e2]
      have h1 := Int.ceil_lt_add_one (c / τ)
      have h2 : 5 ≤ 5 / τ := by
        rw [le_div_iff₀ hτ0]; linarith
      have e3 : (2 * c + 5) / τ = 2 * (c / τ) + 5 / τ := by ring
      linarith
    have h1 : I.card ≤ (Finset.Icc (-M1) M1).card * (Finset.Icc (-N1) N1).card :=
      (Finset.card_filter_le _ _).trans_eq (Finset.card_product _ _)
    have h2 := mul_le_mul (hcard D hD0.le) (hcard h0 (by linarith)) (Nat.cast_nonneg _)
      (by positivity)
    have e3 : (2 * D + 5) / τ * ((2 * h0 + 5) / τ) = N0 / τ ^ 2 := by
      rw [hN0]; field_simp
    refine le_trans ?_ (h2.trans_eq e3)
    exact_mod_cast h1
  have q3 : P Bt3 ≤ ENNReal.ofReal (γ / 4) := by
    have hεA : 16 * Ke ≤ ε * A := by
      have := k5.trans hS.rpow_le
      rw [div_le_iff₀ hε] at this
      linarith
    set y : ℝ := ε * A / (8 * Ke) with hy
    have hy2 : 2 ≤ y := by
      rw [hy, le_div_iff₀ (by positivity)]; linarith
    set nn : ℕ := ⌊y⌋₊ - 1 with hnn
    have hfl : 1 ≤ ⌊y⌋₊ := Nat.le_floor (by push_cast; linarith)
    have hnn1 : (nn : ℝ) + 1 = ⌊y⌋₊ := by
      rw [hnn, Nat.cast_sub hfl]; push_cast; ring
    have each : ∀ q ∈ Cl, P {a | ε * A / 8 < e q a}
        ≤ ENNReal.ofReal (Be * exp (2 * ce) * exp (-(ce * ε / (8 * Ke)) * L ^ α)) := by
      intro q _
      have sub : {a | ε * A / 8 < e q a} ⊆ {a | Ke * ((nn : ℝ) + 1) < e q a} := by
        intro a (ha : ε * A / 8 < e q a)
        change Ke * ((nn : ℝ) + 1) < e q a
        refine lt_of_le_of_lt ?_ ha
        rw [hnn1]
        have h1 := Nat.floor_le (show 0 ≤ y by linarith)
        have h2 := mul_le_mul_of_nonneg_left h1 hKe.le
        have e1 : Ke * y = ε * A / 8 := by rw [hy]; field_simp
        linarith
      refine (measure_mono sub).trans ((heT q nn).trans (ENNReal.ofReal_le_ofReal ?_))
      · rw [mul_assoc, ← exp_add]
        refine mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) hBe.le
        have h1 := Nat.lt_floor_add_one y
        have h2 : y - 2 ≤ (nn : ℝ) := by linarith
        have h3 := mul_le_mul_of_nonneg_left h2 hce.le
        have h4 := mul_le_mul_of_nonneg_left hS.rpow_le
          (show 0 ≤ ce * ε / (8 * Ke) by positivity)
        have e1 : ce * y = ce * ε / (8 * Ke) * A := by rw [hy]; ring
        linarith
    refine (measure_biUnion_finset_le _ _).trans ((Finset.sum_le_card_nsmul _ _ _ each).trans ?_)
    rw [nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    refine ENNReal.ofReal_le_ofReal (le_trans ?_ k7)
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have h1 : Cl.card ≤ (Finset.Icc (-J) J).card * 49 := by
      refine Finset.card_image_le.trans_eq ?_
      rw [Finset.card_product, card_sqr]
      try norm_num
    have hJ0 : 0 ≤ J := by
      have : (0 : ℤ) ≤ ⌈h0 * W⌉ := Int.ceil_nonneg (mul_nonneg (by linarith) hW0.le)
      omega
    have h2 : ((Finset.Icc (-J) J).card : ℝ) ≤ 2 * (h0 * L + 3) + 1 := by
      have e1 : (Finset.Icc (-J) J).card = (2 * J + 1).toNat := by
        rw [Int.card_Icc]; congr 1; ring
      have e2 : (((2 * J + 1).toNat : ℕ) : ℝ) = 2 * (J : ℝ) + 1 := by
        have := Int.toNat_of_nonneg (show 0 ≤ 2 * J + 1 by omega)
        exact_mod_cast this
      rw [e1, e2]
      have h3 := Int.ceil_lt_add_one (h0 * W)
      have h4 := mul_le_mul_of_nonneg_left hWL (show 0 ≤ h0 by linarith)
      have e3 : (J : ℝ) = ⌈h0 * W⌉ + 1 := by simp only [hJ]; push_cast; ring
      linarith
    have h5 : (Cl.card : ℝ) ≤ ((Finset.Icc (-J) J).card : ℝ) * 49 := by exact_mod_cast h1
    exact h5.trans (mul_le_mul_of_nonneg_right h2 (by norm_num))
  have q4 : P Bt4 ≤ ENNReal.ofReal (γ / 4) := by
    have one : ∀ N : Ω → ℝ, ExpBound P N Ch →
        P {a | τ * L / 4 ≤ |N a|} ≤ ENNReal.ofReal (γ / 8) := by
      intro N hN
      rw [← ofReal_measureReal (measure_ne_top _ _)]
      refine ENNReal.ofReal_le_ofReal ((hN.tail _).trans (le_trans (le_of_eq ?_) k6))
      rw [div_div]
    refine (measure_union_le _ _).trans ((add_le_add (one Na hNa) (one Nb hNb)).trans ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))
  refine (measure_mono_ae incl).trans ((measure_union_le _ _).trans
    ((add_le_add (measure_union_le _ _) le_rfl).trans
      ((add_le_add (add_le_add (measure_union_le _ _) le_rfl) le_rfl).trans ?_)))
  refine (add_le_add (add_le_add (add_le_add q1 q2) q3) q4).trans ?_
  have g4 : 0 ≤ γ / 4 := by positivity
  rw [← ENNReal.ofReal_add g4 g4, ← ENNReal.ofReal_add (add_nonneg g4 g4) g4,
    ← ENNReal.ofReal_add (add_nonneg (add_nonneg g4 g4) g4) g4]
  exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))

end Ch2
end ProximityRoutesKPZ
