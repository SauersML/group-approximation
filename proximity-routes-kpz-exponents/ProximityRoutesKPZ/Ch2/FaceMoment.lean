/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ProximityRoutesKPZ.Ch2.Cor52

/-!
# The fourth moment of the crossing cost on a rare event

Whatever the event `S`, the integral of `F(0)⁴` over it is at most `C n⁴ P(S)` plus a term which
is stretched exponentially small.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Set Metric Filter Real
open ProximityRoutesKPZ.Cells
open scoped ENNReal Topology

namespace ProximityRoutesKPZ
namespace Ch2

universe u

/-- A polynomial times a stretched exponential tends to zero. -/
lemma tendsto_pow_mul_exp_rpow (k : ℕ) {c e : ℝ} (hc : 0 < c) (he : 0 < e) :
    Tendsto (fun s : ℝ => s ^ k * exp (-c * s ^ e)) atTop (𝓝 0) := by
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((k : ℝ) / e) c hc).comp
    (tendsto_rpow_atTop he)
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with s hs
  rw [Function.comp_apply, ← rpow_mul hs, mul_div_cancel₀ _ he.ne', rpow_natCast]

/-- A stretched exponential bounds its product with a power. -/
lemma exists_pow_mul_exp_le (k : ℕ) {c e : ℝ} (hc : 0 < c) (he : 0 < e) :
    ∃ M : ℝ, 0 < M ∧ ∀ s : ℝ, 1 ≤ s → s ^ k * exp (-c * s ^ e) ≤ M := by
  obtain ⟨x0, h0⟩ := eventually_atTop.1
    ((tendsto_pow_mul_exp_rpow k hc he).eventually_le_const one_pos)
  refine ⟨max 1 (max x0 1 ^ k), lt_of_lt_of_le one_pos (le_max_left _ _), fun s hs => ?_⟩
  rcases le_total x0 s with h | h
  · exact (h0 s h).trans (le_max_left _ _)
  have s0 : 0 ≤ s := zero_le_one.trans hs
  have h1 : exp (-c * s ^ e) ≤ 1 := by
    rw [exp_le_one_iff, neg_mul, neg_nonpos]
    exact mul_nonneg hc.le (rpow_nonneg s0 _)
  refine le_trans ?_ (le_max_right _ _)
  refine (mul_le_of_le_one_right (pow_nonneg s0 _) h1).trans ?_
  exact pow_le_pow_left₀ s0 (h.trans (le_max_left _ _)) k

/-- **The fourth moment on an event.** -/
theorem exists_face_moment (E : Set ℂ → ℂ → ℂ → Prop) (hE : IsNetworkRule E) (μ : ℝ)
    (hμ : 1 ≤ μ) (K : ℝ) (hK : 1 ≤ K) (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (ω : Ω → Set ℂ) (hω : IsPoissonProcess P ω) :
    ∃ K2 C c : ℝ, ∃ n2 : ℕ, 0 < K2 ∧ 0 < C ∧ 0 < c ∧ ∀ n : ℕ, n2 ≤ n → ∀ S : Set Ω,
      ∫⁻ a in S, ENNReal.ofReal (toRight ⟨E, ω a, n, μ, K⟩ 0 ^ 4) ∂P
        ≤ ENNReal.ofReal ((K2 * (2 * n + 2)) ^ 4) * P S
          + ENNReal.ofReal (C * exp (-c * (n : ℝ) ^ (1 / 25 : ℝ))) := by
  obtain ⟨K2, Cc, cc, h0, hK2, hCc, hcc, hconn⟩ := exists_conn.{u} K hK
  obtain ⟨M, hM, hMb⟩ := exists_pow_mul_exp_le 8 (half_pos hcc) (show (0 : ℝ) < 1 / 25 by
    norm_num)
  set r : ℝ := 2 ^ (1 / 25 : ℝ) with hr
  have r1 : 1 < r := one_lt_rpow one_lt_two (by norm_num)
  set q : ℝ := exp (-(cc / 4) * (r - 1)) with hq
  have q0 : 0 ≤ q := (exp_pos _).le
  have q1 : q < 1 := by
    rw [hq, exp_lt_one_iff, neg_mul, neg_lt_zero]
    exact mul_pos (by linarith) (by linarith)
  set D : ℝ := (8 * K2) ^ 4 * 13 ^ 4 * Cc * M with hD
  have D0 : 0 < D := by positivity
  set C : ℝ := D * (1 - q)⁻¹ with hC
  have C0 : 0 < C := mul_pos D0 (inv_pos.2 (by linarith))
  set n2 : ℕ := max 4 ⌈h0⌉₊ with hn2
  refine ⟨K2, C, cc / 4, n2, hK2, C0, by positivity, fun n hn S => ?_⟩
  have n4 : 4 ≤ n := (le_max_left _ _).trans hn
  have n4R : (4 : ℝ) ≤ n := by exact_mod_cast n4
  have n1 : (1 : ℝ) ≤ n := by linarith
  have nh : h0 ≤ (n : ℝ) :=
    (Nat.le_ceil h0).trans (by exact_mod_cast (le_max_right _ _).trans hn)
  have nn : 1 ≤ n := by omega
  set m : ℕ := n + 4 with hm
  have mR : (m : ℝ) = n + 4 := by rw [hm]; push_cast; ring
  set F : Ω → ℝ := fun a => toRight ⟨E, ω a, n, μ, K⟩ 0 with hF
  set Nc : ℕ → Set Ω := fun k => {a | ¬ Conn ⟨E, ω a, n, μ, K⟩ K2 m (2 ^ k * n)} with hNc
  set G : ℕ → Set Ω := fun k => toMeasurable P (Nc k) with hG
  set b : ℕ → ℝ := fun k => K2 * (2 ^ (k + 1) * n + n + 2) with hb
  set e : ℕ → ℝ := fun k => Cc * (13 * n) ^ 4 * exp (-cc * (2 ^ k * n) ^ (1 / 25 : ℝ)) with he
  have pow1 : ∀ k : ℕ, (1 : ℝ) ≤ 2 ^ k := fun k => one_le_pow₀ one_le_two
  have hk : ∀ k : ℕ, (n : ℝ) ≤ 2 ^ k * n := fun k =>
    le_mul_of_one_le_left (Nat.cast_nonneg _) (pow1 k)
  have PG : ∀ k, P (G k) ≤ ENNReal.ofReal (e k) := by
    intro k
    rw [hG, measure_toMeasurable]
    refine (hconn Ω P ω hω E hE n μ hμ m _ (nh.trans (hk k))).trans
      (ENNReal.ofReal_le_ofReal ?_)
    have h3 : (2 * (m : ℝ) + 1) ≤ 13 * n := by rw [mR]; linarith
    have h4 := pow_le_pow_left₀ (by positivity) h3 4
    refine (mul_le_mul_of_nonneg_right h4 (show 0 ≤ Cc * exp (-cc * (2 ^ k * (n : ℝ))
      ^ (1 / 25 : ℝ)) from mul_nonneg hCc.le (exp_pos _).le)).trans_eq ?_
    rw [he]
    ring
  -- one step of the scale
  have bound : ∀ a, (∀ h, (n : ℝ) ≤ h → Conn ⟨E, ω a, n, μ, K⟩ K2 m h →
      F a ≤ K2 * (n + 2 + h)) := by
    intro a h hh hc
    have v : Valid ⟨E, ω a, n, μ, K⟩ := ⟨hμ, hK, Nat.cast_nonneg _⟩
    have o : OnMap ⟨E, ω a, n, μ, K⟩ 0 := ⟨⟨le_rfl, Nat.cast_nonneg _⟩, Or.inr (Or.inl rfl)⟩
    have en : OnMap ⟨E, ω a, n, μ, K⟩ (n : ℂ) := by
      have h0' : (0 : ℝ) ≤ (n : ℂ).re := by rw [Complex.natCast_re]; exact Nat.cast_nonneg _
      have h1' : (n : ℂ).re = n := Complex.natCast_re n
      exact ⟨⟨h0', h1'.le⟩, Or.inr (Or.inr h1')⟩
    have dn : dist (n : ℂ) 0 = n := by rw [dist_zero_right, Complex.norm_natCast]
    have C' := hc.cheap nn hK2.le o en (by rw [dist_self, mR]; linarith) (by rw [dn, mR])
    rw [dist_comm, dn] at C'
    have es : (n : ℂ) ∈ strip ⟨E, ω a, n, μ, K⟩ := en.1
    exact (toRight_le v 0 es (Complex.natCast_re n)).trans C'.2
  have F0 : ∀ a, 0 ≤ F a := fun a =>
    toRight_nonneg (M := ⟨E, ω a, n, μ, K⟩) ⟨hμ, hK, Nat.cast_nonneg _⟩ 0
  -- almost surely some scale is connected
  have sume : ∀ k : ℕ, (b k) ^ 4 * e k
      ≤ D * exp (-(cc / 4) * (n : ℝ) ^ (1 / 25 : ℝ)) * q ^ k := by
    intro k
    set s : ℝ := 2 ^ k * n with hs
    have s1 : 1 ≤ s := n1.trans (hk k)
    have s0 : 0 ≤ s := zero_le_one.trans s1
    have hbs : b k ≤ 8 * K2 * s := by
      have h1 : b k = K2 * (2 * s + n + 2) := by
        rw [hb, hs]
        ring
      have h2 : (n : ℝ) ≤ s := hk k
      have h3 : 2 * s + n + 2 ≤ 8 * s := by linarith
      rw [h1]
      exact (mul_le_mul_of_nonneg_left h3 hK2.le).trans_eq (by ring)
    have hns : (13 * (n : ℝ)) ^ 4 ≤ 13 ^ 4 * s ^ 4 := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) (hk k) 4)
        (by positivity)
    have hb4 := pow_le_pow_left₀ (show 0 ≤ b k by rw [hb]; positivity) hbs 4
    have step : (b k) ^ 4 * e k ≤ (8 * K2) ^ 4 * 13 ^ 4 * Cc
        * (s ^ 8 * exp (-cc * s ^ (1 / 25 : ℝ))) := by
      have h1 := mul_le_mul hb4 (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hns
        hCc.le) (exp_pos (-cc * s ^ (1 / 25 : ℝ))).le) (by rw [he]; positivity) (by positivity)
      refine le_trans (le_of_eq (by rw [he])) (h1.trans_eq ?_)
      ring
    have half : exp (-cc * s ^ (1 / 25 : ℝ))
        = exp (-(cc / 2) * s ^ (1 / 25 : ℝ)) * exp (-(cc / 2) * s ^ (1 / 25 : ℝ)) := by
      rw [← exp_add]
      congr 1
      ring
    have split : exp (-(cc / 2) * s ^ (1 / 25 : ℝ))
        ≤ exp (-(cc / 4) * (n : ℝ) ^ (1 / 25 : ℝ)) * q ^ k := by
      have es : s ^ (1 / 25 : ℝ) = r ^ k * (n : ℝ) ^ (1 / 25 : ℝ) := by
        rw [hs, mul_rpow (by positivity) (Nat.cast_nonneg _), hr, ← rpow_natCast, ← rpow_mul
          zero_le_two, ← rpow_natCast (2 ^ (1 / 25 : ℝ) : ℝ), ← rpow_mul zero_le_two, mul_comm
          (k : ℝ)]
      have rk : 1 + k * (r - 1) ≤ r ^ k := by
        have := one_add_mul_le_pow (show (-2 : ℝ) ≤ r - 1 by linarith) k
        rwa [add_sub_cancel] at this
      have rk1 : 1 ≤ r ^ k := one_le_pow₀ r1.le
      have nr : 1 ≤ (n : ℝ) ^ (1 / 25 : ℝ) := one_le_rpow n1 (by norm_num)
      have key : (n : ℝ) ^ (1 / 25 : ℝ) + k * (r - 1) ≤ 2 * s ^ (1 / 25 : ℝ) := by
        rw [es]
        have h1 := le_mul_of_one_le_left (zero_le_one.trans nr) rk1
        have h2 := le_mul_of_one_le_right (zero_le_one.trans rk1) nr
        linarith
      rw [hq, ← exp_nat_mul, ← exp_add]
      refine exp_le_exp.2 ?_
      have := mul_le_mul_of_nonneg_left key (show 0 ≤ cc / 4 by positivity)
      have e1 : (k : ℝ) * (-(cc / 4) * (r - 1)) = -(cc / 4) * (k * (r - 1)) := by ring
      rw [e1]
      linarith
    have h8 := hMb s s1
    refine step.trans ?_
    rw [half, ← mul_assoc (s ^ 8)]
    have h9 := mul_le_mul h8 split (exp_pos _).le hM.le
    refine (mul_le_mul_of_nonneg_left h9 (by positivity)).trans_eq ?_
    rw [hD]
    ring
  have geo : Summable fun k : ℕ => D * exp (-(cc / 4) * (n : ℝ) ^ (1 / 25 : ℝ)) * q ^ k :=
    (summable_geometric_of_lt_one q0 q1).mul_left _
  have b1 : ∀ k, 1 ≤ b k ^ 4 ∨ True := fun _ => Or.inr trivial
  have null : P (⋂ k, G k) = 0 := by
    have h1 : ∀ k, P (⋂ k, G k) ≤ ENNReal.ofReal (e k) := fun k =>
      (measure_mono (iInter_subset _ k)).trans (PG k)
    have h2 : Tendsto e atTop (𝓝 0) := by
      have t : Tendsto (fun k : ℕ => (2 : ℝ) ^ k * n) atTop atTop :=
        (tendsto_pow_atTop_atTop_of_one_lt one_lt_two).atTop_mul_const (by linarith)
      have h3 := (tendsto_pow_mul_exp_rpow 0 hcc (show (0 : ℝ) < 1 / 25 by norm_num)).comp t
      have h4 := h3.const_mul (Cc * (13 * n) ^ 4)
      rw [mul_zero] at h4
      refine h4.congr fun k => ?_
      rw [he, Function.comp_apply, pow_zero, one_mul]
    have h5 := ENNReal.tendsto_ofReal h2
    rw [ENNReal.ofReal_zero] at h5
    exact le_antisymm (ge_of_tendsto' h5 h1) bot_le
  -- the pointwise bound
  have point : ∀ᵐ a ∂P, ENNReal.ofReal (F a ^ 4)
      ≤ ENNReal.ofReal ((K2 * (2 * n + 2)) ^ 4)
        + ∑' k, (G k).indicator (fun _ => ENNReal.ofReal (b k ^ 4)) a := by
    have : ∀ᵐ a ∂P, a ∉ ⋂ k, G k := by
      rw [ae_iff]
      simpa using null
    filter_upwards [this] with a ha
    classical
    have ex : ∃ k, a ∉ G k := by
      by_contra h
      exact ha (mem_iInter.2 fun k => not_not.1 fun hk => h ⟨k, hk⟩)
    set j : ℕ := Nat.find ex with hj
    have jg : a ∉ G j := Nat.find_spec ex
    have conn : Conn ⟨E, ω a, n, μ, K⟩ K2 m (2 ^ j * n) := by
      by_contra h
      exact jg (subset_toMeasurable P (Nc j) h)
    have Fj := bound a _ (hk j) conn
    rcases j.eq_zero_or_pos with j0 | j0
    · refine le_add_right (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (F0 a) ?_ 4))
      refine Fj.trans (le_of_eq ?_)
      rw [j0, pow_zero, one_mul]
      ring
    · refine le_add_left (le_trans ?_ (ENNReal.le_tsum (j - 1)))
      have mem : a ∈ G (j - 1) := not_not.1 (Nat.find_min ex (show j - 1 < Nat.find ex by omega))
      rw [indicator_of_mem mem]
      refine ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (F0 a) ?_ 4)
      refine Fj.trans (le_of_eq ?_)
      rw [hb]
      dsimp only
      rw [show j - 1 + 1 = j by omega]
      ring
  -- integrate
  have Gm : ∀ k, MeasurableSet (G k) := fun k => measurableSet_toMeasurable _ _
  refine (lintegral_mono_ae (ae_restrict_of_ae point)).trans ?_
  rw [lintegral_add_left measurable_const, setLIntegral_const]
  refine add_le_add le_rfl ((setLIntegral_le_lintegral _ _).trans ?_)
  rw [lintegral_tsum fun k => ((measurable_const.indicator (Gm k)).aemeasurable)]
  have term : ∀ k, ∫⁻ a, (G k).indicator (fun _ => ENNReal.ofReal (b k ^ 4)) a ∂P
      ≤ ENNReal.ofReal (D * exp (-(cc / 4) * (n : ℝ) ^ (1 / 25 : ℝ)) * q ^ k) := by
    intro k
    rw [lintegral_indicator_const (Gm k)]
    refine (mul_le_mul le_rfl (PG k) bot_le bot_le).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (sume k)
  refine (ENNReal.tsum_le_tsum term).trans ?_
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) geo, tsum_mul_left,
    tsum_geometric_of_lt_one q0 q1]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  rw [hC]
  ring

end Ch2
end ProximityRoutesKPZ
