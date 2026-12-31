/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ProximityRoutesKPZ.Ch2.Uniform
public import ProximityRoutesKPZ.Ch2.Lower
public import ProximityRoutesKPZ.Ch2.Boxes
public import ProximityRoutesKPZ.Ch2.Extend

/-!
# Chapter 2, §3: the pieces of length `k L`

Under the same hypothesis, a route over the distance `k L` between two cells gains `k A / 32` over
the distance of its ends, outside an event of small probability.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Set Metric Filter Real
open ProximityRoutesKPZ.Grid ProximityRoutesKPZ.Good ProximityRoutesKPZ.Cells
open scoped ENNReal Topology

namespace ProximityRoutesKPZ
namespace Ch2

universe u

/-- **Moments of the downward deviation** for two balls at distance of order `k L`, in units of
`A`. -/
theorem exists_moment (E : Set ℂ → ℂ → ℂ → Prop) (hE : IsNetworkRule E) (α : ℝ) (hα : 0 < α)
    (hα3 : α ≤ 1 / 3) (μ : ℝ) (hμ : 1 ≤ μ) (k : ℕ) (hk : 1 ≤ k) (m0 : ℕ) (D lam : ℝ)
    (hD : 1 ≤ D) (hlam : 0 ≤ lam) :
    ∃ C η L0 : ℝ, 0 < C ∧ 0 < η ∧ 1 ≤ L0 ∧
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (ω : Ω → Set ℂ), IsPoissonProcess P ω → ∀ L A : ℝ, Setting E μ P ω α L A → L0 ≤ L →
          A ≤ η * L → ∀ x y : ℂ, k * L ≤ dist x y → dist x y ≤ 2 ^ m0 * (k * L) →
            ∃ Z : Ω → ℝ, AEMeasurable Z P ∧ (∀ a, 0 ≤ Z a) ∧
              (∫⁻ a, ENNReal.ofReal (exp (lam * Z a / A)) ∂P ≤ ENNReal.ofReal C) ∧
              ∀ᵐ a ∂P, ∀ u v : ℂ, dist u x ≤ D * √(k * L * A) → dist v y ≤ D * √(k * L * A) →
                (nearest (ω a) u).Subsingleton → (nearest (ω a) v).Subsingleton →
                  dist u v - cst E μ (ω a) u v ≤ Z a := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hM : ∀ m : ℕ, (1 : ℝ) ≤ 2 ^ m * k := fun m =>
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ one_le_two) hk1
  have hext := fun m : ℕ => exists_setting_extend.{u} E hE α hα hα3 μ hμ (2 ^ m * k) (hM m)
  choose K ηe Le hK hηe hLe hext using hext
  have hMa : ∀ m : ℕ, (1 : ℝ) ≤ (2 ^ m * k) ^ α := fun m => one_le_rpow (hM m) hα.le
  have hbox := fun m : ℕ => exists_box_lower.{u} E hE α hα hα3 μ hμ D
    (lam * (K m * (2 ^ m * k) ^ α)) hD
    (mul_nonneg hlam (mul_nonneg (zero_le_one.trans (hK m)) (zero_le_one.trans (hMa m))))
  choose Cb ηb Lb hCb hηb hLb hbox using hbox
  set S : Finset ℕ := Finset.range (m0 + 1) with hS
  have hSn : S.Nonempty := ⟨0, by simp [hS]⟩
  set η : ℝ := S.inf' hSn fun m => min (ηe m) (ηb m * 2 ^ m * k / (K m * (2 ^ m * k) ^ α))
    with hη
  have hηpos : ∀ m, 0 < min (ηe m) (ηb m * 2 ^ m * k / (K m * (2 ^ m * k) ^ α)) := by
    intro m
    refine lt_min (hηe m) (div_pos ?_ (mul_pos (one_pos.trans_le (hK m))
      (one_pos.trans_le (hMa m))))
    have := hηb m
    have : (0 : ℝ) < k := one_pos.trans_le hk1
    positivity
  have hη0 : 0 < η := (Finset.lt_inf'_iff hSn).2 fun m _ => hηpos m
  have hLe0 : ∀ m, 0 ≤ Le m + Lb m := fun m =>
    add_nonneg (zero_le_one.trans (hLe m)) (zero_le_one.trans (hLb m))
  refine ⟨∑ m ∈ S, Cb m, η, 1 + ∑ m ∈ S, (Le m + Lb m), Finset.sum_pos (fun m _ => hCb m) hSn, hη0,
    le_add_of_nonneg_right (Finset.sum_nonneg fun m _ => hLe0 m),
    fun Ω _ P _ ω hω L A hSet hL hA x y h1 h2 => ?_⟩
  have hL1 : 1 ≤ L := hSet.one_le
  have hL0 : 0 < L := one_pos.trans_le hL1
  have hk0 : (0 : ℝ) < k := one_pos.trans_le hk1
  have hA0 : 0 < A := (rpow_pos_of_pos hL0 _).trans_le hSet.rpow_le
  have hkL : 0 < k * L := mul_pos hk0 hL0
  -- the dyadic scale
  set r : ℝ := dist x y / (k * L) with hr
  have hr1 : 1 ≤ r := by rw [hr, le_div_iff₀ hkL, one_mul]; exact h1
  have hr2 : r ≤ 2 ^ m0 := by rw [hr, div_le_iff₀ hkL]; exact h2
  set m : ℕ := Nat.log 2 ⌊r⌋₊ with hm
  have hfl : ⌊r⌋₊ ≠ 0 := by
    have : 1 ≤ ⌊r⌋₊ := (Nat.le_floor_iff (by linarith)).2 (by exact_mod_cast hr1)
    omega
  have hmlo : (2 : ℝ) ^ m ≤ r := by
    have h3 : ((2 ^ m : ℕ) : ℝ) ≤ (⌊r⌋₊ : ℝ) := by exact_mod_cast Nat.pow_log_le_self 2 hfl
    push_cast at h3
    exact h3.trans (Nat.floor_le (by linarith))
  have hmhi : r ≤ 2 * 2 ^ m := by
    have h3 : ⌊r⌋₊ + 1 ≤ 2 ^ (m + 1) := Nat.lt_pow_succ_log_self one_lt_two _
    have h4 : ((⌊r⌋₊ : ℝ) + 1) ≤ 2 ^ (m + 1) := by exact_mod_cast h3
    have := Nat.lt_floor_add_one r
    rw [pow_succ'] at h4
    linarith
  have hmS : m ∈ S := by
    rw [hS, Finset.mem_range]
    have h3 : (2 : ℝ) ^ m ≤ 2 ^ m0 := hmlo.trans hr2
    exact Nat.lt_succ_of_le ((pow_le_pow_iff_right₀ one_lt_two).1 h3)
  have hLm : Le m + Lb m ≤ L := by
    refine le_trans ?_ hL
    have := Finset.single_le_sum (f := fun m => Le m + Lb m) (fun m _ => hLe0 m) hmS
    linarith
  have hηm := hA.trans (mul_le_mul_of_nonneg_right
    (Finset.inf'_le (fun m => min (ηe m) (ηb m * 2 ^ m * k / (K m * (2 ^ m * k) ^ α))) hmS) hL0.le)
  have hA1 : A ≤ ηe m * L := hηm.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hL0.le)
  have hSm := hext m Ω P ω hω L A hSet (by linarith [hLb m]) hA1
  set M : ℝ := 2 ^ m * k with hMm
  have hM1 : 1 ≤ M := hM m
  have hM0 : 0 < M := one_pos.trans_le hM1
  set At : ℝ := K m * M ^ α * A with hAt
  have hKM : 0 < K m * M ^ α := mul_pos (one_pos.trans_le (hK m)) (one_pos.trans_le (hMa m))
  have hML : L ≤ M * L := le_mul_of_one_le_left hL0.le hM1
  have hA2 : At ≤ ηb m * (M * L) := by
    have h3 := hηm.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hL0.le)
    have h4 := mul_le_mul_of_nonneg_left h3 hKM.le
    refine h4.trans_eq ?_
    have := (one_pos.trans_le (hK m)).ne'
    have := (one_pos.trans_le (hMa m)).ne'
    rw [hMm]
    field_simp
  have e1 : M * L = 2 ^ m * (k * L) := by rw [hMm]; ring
  have d1 : M * L ≤ dist x y := by
    have := mul_le_mul_of_nonneg_right hmlo hkL.le
    rw [hr, div_mul_cancel₀ _ hkL.ne'] at this
    linarith
  have d2 : dist x y ≤ 2 * (M * L) := by
    have := mul_le_mul_of_nonneg_right hmhi hkL.le
    rw [hr, div_mul_cancel₀ _ hkL.ne'] at this
    rw [e1]; linarith
  obtain ⟨Z, hZm, hZ0, hZI, hZ⟩ := hbox m Ω P ω hω (M * L) At hSm
    (le_trans (by linarith [hLe m]) (hLm.trans hML)) hA2 x y d1 d2
  refine ⟨Z, hZm, hZ0, ?_, ?_⟩
  · have e2 : ∀ a, lam * Z a / A = lam * (K m * M ^ α) * Z a / At := by
      intro a
      rw [hAt, div_eq_div_iff hA0.ne' (mul_ne_zero hKM.ne' hA0.ne')]
      ring
    simp only [e2]
    exact hZI.trans (ENNReal.ofReal_le_ofReal
      (Finset.single_le_sum (fun m _ => (hCb m).le) hmS))
  · have hW : √(k * L * A) ≤ √(M * L * At) := by
      refine sqrt_le_sqrt (mul_le_mul ?_ ?_ hA0.le (mul_nonneg hM0.le hL0.le))
      · refine mul_le_mul_of_nonneg_right ?_ hL0.le
        rw [hMm]
        exact le_mul_of_one_le_left hk0.le (one_le_pow₀ one_le_two)
      · exact le_mul_of_one_le_left hA0.le (one_le_mul_of_one_le_of_one_le (hK m) (hMa m))
    have hWD := mul_le_mul_of_nonneg_left hW (zero_le_one.trans hD)
    filter_upwards [hZ] with a ha u v hu hv su sv
    exact ha u v (hu.trans hWD) (hv.trans hWD) su sv

/-- The ends of a piece are in the box of their cell. -/
lemma ends_box {E : Set ℂ → ℂ → ℂ → Prop} {V : Set ℂ} (hE : IsNetworkRule E) {x e : ℂ}
    (he : ‖e‖ = 1) {a W σ : ℝ} {k n i : ℕ} {j : ℤ} (hσ : 10 ≤ σ) (hW : 0 ≤ W)
    (hocc : AllOcc V (cen x e a W i j) n σ) (hn : W + 10 ≤ n) {u : ℂ}
    (hu : u ∈ Ends E V x e a W k i j) :
    u ∈ V ∧ ∃ α β : ℝ, |α| ≤ 7 * σ + 1 ∧ |β| ≤ W / 2 + 7 * σ + 1 ∧
      u = cen x e a W i j + e * ⟨α, β⟩ := by
  have hσ0 : 0 < σ := by linarith
  obtain ⟨huV, h⟩ := hu
  refine ⟨huV, ?_⟩
  set c : ℂ := cen x e a W i j with hc
  have hee : e * (starRingEnd ℂ) e = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, he]; norm_num
  set w : ℂ := (starRingEnd ℂ) e * (u - c) with hw
  have eu : u = c + e * ⟨w.re, w.im⟩ := by
    rw [Complex.eta, hw, ← mul_assoc, hee, one_mul, add_sub_cancel]
  refine ⟨w.re, w.im, ?_⟩
  suffices H : ∃ h0 : ℝ, |h0| ≤ W / 2 ∧ dist u (c + e * ⟨0, h0⟩) ≤ 7 * σ + 1 by
    obtain ⟨h0, hh, hd⟩ := H
    have e1 : u - (c + e * ⟨0, h0⟩) = e * ⟨w.re, w.im - h0⟩ := by
      have e2 : (⟨w.re, w.im - h0⟩ : ℂ) = ⟨w.re, w.im⟩ - ⟨0, h0⟩ := by
        apply Complex.ext <;> simp
      rw [e2, mul_sub]
      linear_combination eu
    rw [dist_eq_norm, e1, norm_mul, he, one_mul] at hd
    have h1 : |w.re| ≤ 7 * σ + 1 := (Complex.abs_re_le_norm (⟨w.re, w.im - h0⟩ : ℂ)).trans hd
    have h2 : |w.im - h0| ≤ 7 * σ + 1 := (Complex.abs_im_le_norm (⟨w.re, w.im - h0⟩ : ℂ)).trans hd
    refine ⟨h1, ?_, eu⟩
    have h3 := abs_sub_abs_le_abs_sub w.im h0
    linarith
  rcases h with ⟨q, hq, v, hv, huv, hN⟩ | ⟨hfl, hnear⟩
  · obtain ⟨y, hy, hd⟩ := hq
    have ey : x + e * ⟨i * a, y⟩ = c + e * ⟨0, y - j * W⟩ := by
      have e2 : (⟨i * a, y⟩ : ℂ) = ⟨i * a, j * W⟩ + ⟨0, y - j * W⟩ := by
        apply Complex.ext <;> simp
      rw [hc, e2, mul_add, ← add_assoc]
      rfl
    have h1 : dist (xc q) c ≤ 1 + W / 2 := by
      refine (dist_triangle _ (c + e * ⟨0, y - j * W⟩) _).trans (add_le_add (ey ▸ hd) ?_)
      rw [dist_eq_norm, add_sub_cancel_left, norm_mul, he, one_mul]
      have e3 : (⟨0, y - j * W⟩ : ℂ) = ((y - j * W : ℝ) : ℂ) * Complex.I := by
        apply Complex.ext <;> simp
      rw [e3, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, norm_eq_abs]
      exact hy
    obtain ⟨t, ht, htq⟩ := cell_mem (n := n) (c := c) (q := q) (by linarith)
    obtain ⟨p, hp, hpq⟩ := near_point hN
    have hO : Occ V q σ := htq ▸ hocc t ht
    have near := hO.near hσ hE huv hp hpq
    refine ⟨y - j * W, hy, ?_⟩
    rw [← ey]
    have := dist_triangle u (xc q) (x + e * ⟨i * a, y⟩)
    linarith [near.1]
  · have hj : j = 0 := hfl.2
    subst hj
    have ec : cen x e a W i 0 = c := hc.symm
    rw [ec] at hnear
    obtain ⟨t, ht, hzt⟩ := exists_cell (n := n) (w := c) (x := c) (by
      rw [dist_self]
      have : (10 : ℝ) ≤ n := by linarith
      linarith)
    obtain ⟨v, hv, hvw⟩ := (hocc t ht).fill hσ0 (w := c) (by linarith)
    refine ⟨0, by rw [abs_zero]; linarith, ?_⟩
    have e1 : (⟨0, 0⟩ : ℂ) = 0 := rfl
    rw [e1, mul_zero, add_zero, dist_comm]
    have := hnear.2 v hv
    rw [dist_comm c v] at this
    linarith

set_option maxHeartbeats 3200000 in
/-- **A piece of length `k L` gains `k A / 32`.** -/
theorem exists_coarse (E : Set ℂ → ℂ → ℂ → Prop) (hE : IsNetworkRule E) (α : ℝ)
    (hα : 0 < α) (hα3 : α ≤ 1 / 3) (μ : ℝ) (hμ : 1 ≤ μ) (k D1 : ℕ) (hk : 2 ≤ k) (ε0 : ℝ)
    (hε0 : 0 < ε0) :
    ∃ p η L0 : ℝ, 0 < p ∧ 0 < η ∧ 1 ≤ L0 ∧
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (ω : Ω → Set ℂ), IsPoissonProcess P ω → ∀ L A : ℝ, Setting E μ P ω α L A → L0 ≤ L →
          A ≤ η * L → P {a | cst E μ (ω a) 0 (L : ℂ) ≤ L + A / 8} ≤ ENNReal.ofReal p →
          ∀ x e : ℂ, ‖e‖ = 1 → ∀ d : ℤ, |(d : ℝ)| ≤ D1 →
            ∃ Bad : Set Ω, P Bad ≤ ENNReal.ofReal ε0 ∧ ∀ᵐ a ∂P, a ∉ Bad →
              (∃ n : ℕ, √(k * L * A) + 10 ≤ n ∧ AllOcc (ω a) x n (A / 16) ∧
                AllOcc (ω a) (x + e * ⟨k * L, d * √(k * L * A)⟩) n (A / 16)) ∧
              ∀ α1 β1 α2 β2 : ℝ, |α1| ≤ A / 2 → |α2| ≤ A / 2 →
                |β1| ≤ √(k * L * A) / 2 + A → |β2| ≤ √(k * L * A) / 2 + A →
                x + e * ⟨α1, β1⟩ ∈ ω a →
                x + e * ⟨k * L + α2, d * √(k * L * A) + β2⟩ ∈ ω a →
                  dist (x + e * ⟨α1, β1⟩) (x + e * ⟨k * L + α2, d * √(k * L * A) + β2⟩)
                      + k * A / 32
                    ≤ cst E μ (ω a) (x + e * ⟨α1, β1⟩)
                        (x + e * ⟨k * L + α2, d * √(k * L * A) + β2⟩) := by
  have hμ0 : 0 < μ := one_pos.trans_le hμ
  have hk1 : (1 : ℝ) ≤ k := by
    have : (2 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  obtain ⟨ct, Ct, Bt, hct, hCt, hBt, htube⟩ := exists_tube.{u} E hE α hα hα3 μ hμ
  set M : ℝ := 2 * Bt * k with hM
  have hM1 : 1 ≤ M := by
    have h1 := mul_le_mul hBt hk1 zero_le_one (by linarith)
    rw [hM]
    linarith
  have hM0 : 0 < M := one_pos.trans_le hM1
  obtain ⟨K, η1, L1, hK, hη1, hL1, hext⟩ :=
    exists_setting_extend.{u} E hE α hα hα3 μ hμ M hM1
  have hK0 : 0 < K := one_pos.trans_le hK
  -- the height of the tube
  set H : ℝ := max 0 (√(log (3 * Ct / ε0 + 1) / ct)) with hH
  have hH0 : 0 ≤ H := le_max_left _ _
  have hHtail : Ct * exp (-ct * H ^ 2) ≤ ε0 / 3 := by
    have h1 : 0 < 3 * Ct / ε0 + 1 := by positivity
    have h2 : 0 ≤ log (3 * Ct / ε0 + 1) := log_nonneg (by
      have : 0 ≤ 3 * Ct / ε0 := by positivity
      linarith)
    have h3 : log (3 * Ct / ε0 + 1) / ct ≤ H ^ 2 := by
      have h4 : √(log (3 * Ct / ε0 + 1) / ct) ≤ H := le_max_right _ _
      have h5 := pow_le_pow_left₀ (sqrt_nonneg _) h4 2
      rwa [sq_sqrt (div_nonneg h2 hct.le)] at h5
    rw [div_le_iff₀ hct] at h3
    have h6 : exp (-ct * H ^ 2) ≤ (3 * Ct / ε0 + 1)⁻¹ := by
      rw [← exp_log h1, ← exp_neg]
      exact exp_le_exp.2 (by linarith)
    refine (mul_le_mul_of_nonneg_left h6 hCt.le).trans ?_
    rw [← div_eq_mul_inv, div_le_iff₀ h1]
    have e : ε0 / 3 * (3 * Ct / ε0 + 1) = Ct + ε0 / 3 := by field_simp
    linarith
  set R2 : ℝ := 2 * (√(K * (2 * k)) * √2) with hR2
  have hR20 : 0 ≤ R2 := by positivity
  set h1c : ℝ := 2 * (H * R2 + 4 * μ * D1) with hh1c
  have hh1c0 : 0 ≤ h1c := by positivity
  set N : ℕ := ⌈h1c * √k⌉₊ with hN
  obtain ⟨p, η2, L2, hp, hη2, hL2, huni⟩ :=
    exists_uniform.{u} E hE α hα hα3 μ hμ k N (ε0 / 3) (by positivity)
  -- occupancy fails rarely
  set Cn : ℝ := 2 * (5 * μ * k + 7) + 1 with hCn
  have hCn0 : 0 < Cn := by
    have : 0 ≤ 5 * μ * k := by positivity
    rw [hCn]; linarith
  set Cocc : ℝ := Cn ^ 2 * 41 ^ 2 with hCocc
  have hCocc0 : 0 < Cocc := by positivity
  have htail : ∀ᶠ L : ℝ in atTop, Cocc * (L ^ 2 * exp (-(1 / 256) * L ^ (2 * α)))
      ≤ ε0 / 6 := by
    have h1 := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (1 / α) (1 / 256)
      (by norm_num)).comp (tendsto_rpow_atTop (show 0 < 2 * α by linarith))
    have h2 := h1.eventually_le_const (u := ε0 / 6 / Cocc) (by positivity)
    filter_upwards [h2, eventually_ge_atTop (0 : ℝ)] with L hL hL0
    simp only [Function.comp_apply] at hL
    have e : (L ^ (2 * α)) ^ (1 / α) = L ^ 2 := by
      rw [← rpow_mul hL0, show 2 * α * (1 / α) = ((2 : ℕ) : ℝ) by
        push_cast; field_simp, rpow_natCast]
    rw [e] at hL
    rw [le_div_iff₀ hCocc0] at hL
    linarith
  have hbig : ∀ᶠ L : ℝ in atTop, (160 : ℝ) ≤ L ^ α :=
    (tendsto_rpow_atTop hα).eventually_ge_atTop 160
  obtain ⟨L3, hL3⟩ := eventually_atTop.1 (htail.and hbig)
  set ηc : ℝ := 1 / (10 ^ 7 * (K * (2 * k)) + 2 * K * k * H ^ 2 + 4 * (D1 : ℝ) ^ 2
    + 16 * k + 100) with hηc
  have hden : 0 < 10 ^ 7 * (K * (2 * k)) + 2 * K * k * H ^ 2 + 4 * (D1 : ℝ) ^ 2
      + 16 * k + 100 := by positivity
  set η : ℝ := min (min η1 η2) ηc with hη
  have hη0 : 0 < η := lt_min (lt_min hη1 hη2) (one_div_pos.2 hden)
  refine ⟨p, η, max (max L1 L2) (max L3 1000000), hp, hη0,
    le_trans hL1 (le_trans (le_max_left _ _) (le_max_left _ _)),
    fun Ω _ P _ ω hω L A hS hL hA hlow x e he d hd => ?_⟩
  have hLL1 : L1 ≤ L := (le_max_left _ _).trans ((le_max_left _ _).trans hL)
  have hLL2 : L2 ≤ L := (le_max_right _ _).trans ((le_max_left _ _).trans hL)
  have hLL3 : L3 ≤ L := (le_max_left _ _).trans ((le_max_right _ _).trans hL)
  have hL6 : 1000000 ≤ L := (le_max_right _ _).trans ((le_max_right _ _).trans hL)
  have hL0 : (0 : ℝ) < L := by linarith
  have hL1' : (1 : ℝ) ≤ L := by linarith
  have hA0 : 0 < A := (rpow_pos_of_pos hL0 _).trans_le hS.rpow_le
  obtain ⟨htl, h160⟩ := hL3 L hLL3
  have hA160 : 160 ≤ A := h160.trans hS.rpow_le
  have hA1 : A ≤ η1 * L :=
    hA.trans (mul_le_mul_of_nonneg_right ((min_le_left _ _).trans (min_le_left _ _)) hL0.le)
  have hA2 : A ≤ η2 * L :=
    hA.trans (mul_le_mul_of_nonneg_right ((min_le_left _ _).trans (min_le_right _ _)) hL0.le)
  have hAc : (10 ^ 7 * (K * (2 * k)) + 2 * K * k * H ^ 2 + 4 * (D1 : ℝ) ^ 2 + 16 * k + 100) * A
      ≤ L := by
    have h := hA.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hL0.le)
    rw [hηc, one_div_mul_eq_div, le_div_iff₀ hden] at h
    linarith
  have t1 : 0 ≤ 10 ^ 7 * (K * (2 * k)) * A := by positivity
  have t2 : 0 ≤ 2 * K * k * H ^ 2 * A := by positivity
  have t3 : 0 ≤ 4 * (D1 : ℝ) ^ 2 * A := by positivity
  have t4 : 0 ≤ 16 * (k : ℝ) * A := by positivity
  rw [add_mul, add_mul, add_mul, add_mul] at hAc
  have c1 : 10 ^ 7 * (K * (2 * k)) * A ≤ L := by linarith
  have c2 : 2 * K * k * H ^ 2 * A ≤ L := by linarith
  have c3 : 4 * (D1 : ℝ) ^ 2 * A ≤ L := by linarith
  have c4 : 16 * (k : ℝ) * A ≤ L := by linarith
  have c5 : 100 * A ≤ L := by linarith
  set s : ℝ := k * L with hs
  have hsL : L ≤ s := le_mul_of_one_le_left hL0.le hk1
  have hs0 : 0 < s := mul_pos hk0 hL0
  set W : ℝ := √(k * L * A) with hW
  have hW2 : W ^ 2 = s * A := by rw [hW, sq_sqrt (by positivity)]
  have hW0 : 0 < W := sqrt_pos.2 (by positivity)
  have hW3 : 3 * A ≤ W := by
    refine (pow_le_pow_iff_left₀ (by positivity) hW0.le two_ne_zero).1 ?_
    rw [hW2]
    have h1 : 9 * A ≤ s := by linarith
    have := mul_le_mul_of_nonneg_right h1 hA0.le
    nlinarith
  have hDW : (D1 : ℝ) * W ≤ s / 2 := by
    refine (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 ?_
    rw [mul_pow, hW2]
    have h1 : 4 * (D1 : ℝ) ^ 2 * A ≤ s := by
      linarith
    have := mul_le_mul_of_nonneg_left h1 hs0.le
    nlinarith
  have hdW : |(d : ℝ) * W| ≤ D1 * W := by
    rw [abs_mul, abs_of_pos hW0]
    exact mul_le_mul_of_nonneg_right hd hW0.le
  -- the tube
  set w0 : ℂ := ⟨s, d * W⟩ with hw0
  set σ : ℝ := ‖w0‖ with hσ
  have hσs : s ≤ σ := (le_abs_self _).trans (Complex.abs_re_le_norm w0)
  have hσ2 : σ ≤ 2 * s := by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    change |s| + |(d : ℝ) * W| ≤ 2 * s
    rw [abs_of_pos hs0]
    linarith
  have hσ0 : 0 < σ := hs0.trans_le hσs
  set c1' : ℝ := s / σ with hc1
  set c2' : ℝ := d * W / σ with hc2
  set f : ℂ := e * ⟨c1', c2'⟩ with hf
  have ew0 : (⟨c1', c2'⟩ : ℂ) = w0 / (σ : ℂ) := by
    apply Complex.ext <;> simp [hc1, hc2, hw0, Complex.div_ofReal_re, Complex.div_ofReal_im]
  have hfn : ‖f‖ = 1 := by
    rw [hf, norm_mul, he, one_mul, ew0, norm_div, Complex.norm_real, norm_of_nonneg hσ0.le, ← hσ,
      div_self hσ0.ne']
  have hfσ : f * (σ : ℂ) = e * w0 := by
    rw [hf, ew0, mul_assoc, div_mul_cancel₀]
    exact_mod_cast hσ0.ne'
  have hSt := hext Ω P ω hω L A hS hLL1 hA1
  set At : ℝ := K * M ^ α * A with hAt
  have eQ : Qs α (M * L) At σ = K * ((σ / L) ^ α * A) := by
    unfold Qs
    rw [hAt, div_rpow hσ0.le (mul_nonneg hM0.le hL0.le), mul_rpow hM0.le hL0.le,
      div_rpow hσ0.le hL0.le]
    have := (rpow_pos_of_pos hM0 α).ne'
    have := (rpow_pos_of_pos hL0 α).ne'
    field_simp
  set Q : ℝ := Qs α (M * L) At σ with hQ
  have hσL1 : 1 ≤ σ / L := by rw [le_div_iff₀ hL0, one_mul]; exact hsL.trans hσs
  have hQlo : A ≤ Q := by
    rw [eQ]
    have h1 := one_le_rpow hσL1 hα.le
    exact le_trans (le_mul_of_one_le_left hA0.le h1)
      (le_mul_of_one_le_left (mul_nonneg (zero_le_one.trans h1) hA0.le) hK)
  have hQhi : Q ≤ K * (2 * k) * A := by
    have h1 : (σ / L) ^ α ≤ 2 * k := by
      refine le_trans ?_ (show σ / L ≤ 2 * k by
        rw [div_le_iff₀ hL0]; rw [hs] at hσ2; linarith)
      have := rpow_le_rpow_of_exponent_le hσL1 (show α ≤ 1 by linarith)
      rwa [rpow_one] at this
    rw [eQ, mul_assoc K (2 * (k : ℝ)) A]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 hA0.le) hK0.le
  have hQ0 : 0 < Q := hA0.trans_le hQlo
  have hσ6 : 1000000 ≤ σ := hL6.trans (hsL.trans hσs)
  have hQσ : Q ≤ σ / 1000000 := by
    rw [le_div_iff₀ (by norm_num)]
    have h1 := mul_le_mul_of_nonneg_right hQhi (show (0 : ℝ) ≤ 1000000 by norm_num)
    have : 0 ≤ K * (2 * k) * A := by positivity
    linarith
  have hBσ : Bt * σ ≤ M * L := by
    refine (mul_le_mul_of_nonneg_left hσ2 (by linarith)).trans_eq ?_
    rw [hM, hs]; ring
  have hHσ : H ≤ σ / √(σ * Q) := by
    have h0 : 0 < √(σ * Q) := sqrt_pos.2 (mul_pos hσ0 hQ0)
    rw [le_div_iff₀ h0]
    refine (pow_le_pow_iff_left₀ (by positivity) hσ0.le two_ne_zero).1 ?_
    rw [mul_pow, sq_sqrt (by positivity)]
    have h1 : H ^ 2 * Q ≤ σ := by
      refine (mul_le_mul_of_nonneg_left hQhi (sq_nonneg H)).trans ?_
      have e1 : H ^ 2 * (K * (2 * k) * A) = 2 * K * k * H ^ 2 * A := by ring
      rw [e1]
      exact c2.trans (hsL.trans hσs)
    have := mul_le_mul_of_nonneg_left h1 hσ0.le
    nlinarith
  have htb := htube Ω P ω hω (M * L) At hSt x f hfn σ hσ6 hQσ hBσ H hH0 hHσ
  rw [← hQ] at htb
  set Wt : ℝ := √(σ * Q) with hWt
  have hWtlo : W ≤ Wt := by
    refine sqrt_le_sqrt ?_
    rw [← hs]
    exact mul_le_mul hσs hQlo hA0.le hσ0.le
  have hWthi : Wt ≤ R2 * W := by
    refine (sqrt_le_left (mul_nonneg hR20 hW0.le)).2 ?_
    have e1 : (R2 * W) ^ 2 = 2 * s * (K * (2 * k) * A) * 4 := by
      rw [hR2, mul_pow, mul_pow, mul_pow, sq_sqrt (by positivity), sq_sqrt (by norm_num), hW2]
      ring
    rw [e1]
    have h1 := mul_le_mul hσ2 hQhi hQ0.le (by positivity)
    have : 0 ≤ 2 * s * (K * (2 * k) * A) := by positivity
    linarith
  set Bt' : Set Ω := {a | ∃ z z' : ℂ, dist z x ≤ Wt ∧ dist z' (x + f * (σ : ℂ)) ≤ Wt ∧
    (nearest (ω a) z).Subsingleton ∧ (nearest (ω a) z').Subsingleton ∧
    ∃ l, Connects E (ω a) (nearest (ω a) z) (nearest (ω a) z') l ∧
      pathLength l ≤ Rate.T E (ω a) z z' + 1 ∧
      ∃ y ∈ l, H * Wt < |((starRingEnd ℂ) f * (y - x)).im|} with hBt'
  have htb' : P Bt' ≤ ENNReal.ofReal (ε0 / 3) := htb.trans (ENNReal.ofReal_le_ofReal hHtail)
  -- the uniform excess
  have hun := huni Ω P ω hω L A hS hLL2 hA2 hlow x e he
  set Bu : Set Ω := {a | ∃ m < k, ∃ α1 β1 α2 β2 : ℝ, |α1| ≤ A ∧ |α2| ≤ A ∧
    |β1| ≤ N * √(L * A) ∧ |β2| ≤ N * √(L * A) ∧ x + e * ⟨m * L + α1, β1⟩ ∈ ω a ∧
    x + e * ⟨(m + 1) * L + α2, β2⟩ ∈ ω a ∧
    cst E μ (ω a) (x + e * ⟨m * L + α1, β1⟩) (x + e * ⟨(m + 1) * L + α2, β2⟩)
      < dist (x + e * ⟨m * L + α1, β1⟩) (x + e * ⟨(m + 1) * L + α2, β2⟩) + A / 16} with hBu
  -- the occupancy
  set n : ℕ := ⌈5 * μ * s⌉₊ + 5 with hn
  have hnlo : 5 * μ * s + 5 ≤ n := by
    have := Nat.le_ceil (5 * μ * s)
    rw [hn]; push_cast; linarith
  have hnhi : (n : ℝ) ≤ 5 * μ * s + 6 := by
    have := (Nat.ceil_lt_add_one (show 0 ≤ 5 * μ * s by positivity)).le
    rw [hn]; push_cast; linarith
  set σo : ℝ := A / 16 with hσo
  have hσo10 : 10 ≤ σo := by rw [hσo]; linarith
  set x' : ℂ := x + e * ⟨s, d * W⟩ with hx'
  set Bo : Set Ω := {a | ¬ AllOcc (ω a) x n σo} ∪ {a | ¬ AllOcc (ω a) x' n σo} with hBo
  have hocc1 : ∀ z : ℂ, P {a | ¬ AllOcc (ω a) z n σo} ≤ ENNReal.ofReal (ε0 / 6) := by
    intro z
    refine (measure_not_allOcc hω z n (by linarith)).trans (ENNReal.ofReal_le_ofReal ?_)
    refine le_trans ?_ htl
    have h1 : (2 * n + 1 : ℝ) ≤ Cn * L := by
      have h2 : Cn * L = 2 * (5 * μ * s) + 14 * L + L := by rw [hCn, hs]; ring
      rw [h2]
      linarith
    have h2 : exp (-σo ^ 2) ≤ exp (-(1 / 256) * L ^ (2 * α)) := by
      refine exp_le_exp.2 ?_
      have h3 : L ^ (2 * α) ≤ A ^ 2 := by
        have h4 := pow_le_pow_left₀ (rpow_nonneg hL0.le α) hS.rpow_le 2
        rwa [← rpow_natCast (L ^ α), ← rpow_mul hL0.le, mul_comm α] at h4
      rw [hσo]
      nlinarith
    have h3 := pow_le_pow_left₀ (by positivity) h1 2
    have h4 := mul_le_mul h3 (mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ 41 ^ 2 by positivity))
      (by positivity) (by positivity)
    refine h4.trans_eq ?_
    rw [hCocc]; ring
  have hocc : P Bo ≤ ENNReal.ofReal (ε0 / 3) := by
    refine (measure_union_le _ _).trans ((add_le_add (hocc1 x) (hocc1 x')).trans_eq ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1; ring
  refine ⟨Bo ∪ Bt' ∪ Bu, ?_, ?_⟩
  · have e1 : ENNReal.ofReal ε0 = ENNReal.ofReal (ε0 / 3) + ENNReal.ofReal (ε0 / 3)
        + ENNReal.ofReal (ε0 / 3) := by
      have g : (0 : ℝ) ≤ ε0 / 3 := by positivity
      rw [← ENNReal.ofReal_add g g, ← ENNReal.ofReal_add (add_nonneg g g) g]
      congr 1; ring
    rw [e1]
    refine (measure_union_le _ _).trans (add_le_add ((measure_union_le _ _).trans
      (add_le_add hocc htb')) hun)
  filter_upwards [hω.ae_exists_shortest hE] with a ha
  intro hnb
  rw [mem_union, mem_union, not_or, not_or] at hnb
  obtain ⟨⟨hBo', hBt''⟩, hBu'⟩ := hnb
  rw [hBo, mem_union, not_or] at hBo'
  have hAll : AllOcc (ω a) x n σo := not_not.1 hBo'.1
  have hsW0 : W ≤ s := by
    refine (pow_le_pow_iff_left₀ hW0.le hs0.le two_ne_zero).1 ?_
    rw [hW2, pow_two]
    exact mul_le_mul_of_nonneg_left (by linarith) hs0.le
  refine ⟨⟨n, ?_, hAll, not_not.1 hBo'.2⟩, ?_⟩
  · have h1 := mul_le_mul_of_nonneg_right hμ hs0.le
    linarith
  intro α1 β1 α2 β2 hα1 hα2 hβ1 hβ2 hu hv
  set u : ℂ := x + e * ⟨α1, β1⟩ with huu
  set v : ℂ := x + e * ⟨s + α2, d * W + β2⟩ with hvv
  have nu : nearest (ω a) u = {u} := nearest_self hu
  have nv : nearest (ω a) v = {v} := nearest_self hv
  have hdist_lo : s - A ≤ dist u v := by
    have e1 : v - u = e * ⟨s + α2 - α1, d * W + β2 - β1⟩ := by
      have e2 : (⟨s + α2 - α1, d * W + β2 - β1⟩ : ℂ) = ⟨s + α2, d * W + β2⟩ - ⟨α1, β1⟩ := by
        apply Complex.ext <;> simp
      rw [e2, hvv, huu]; ring
    rw [dist_comm, dist_eq_norm, e1, norm_mul, he, one_mul]
    refine le_trans ?_ (Complex.abs_re_le_norm _)
    refine le_trans ?_ (le_abs_self _)
    change s - A ≤ s + α2 - α1
    linarith [(abs_le.1 hα1).2, (abs_le.1 hα2).1]
  have hdist_hi : dist u v ≤ 2 * s := by
    have e1 : v - u = e * ⟨s + α2 - α1, d * W + β2 - β1⟩ := by
      have e2 : (⟨s + α2 - α1, d * W + β2 - β1⟩ : ℂ) = ⟨s + α2, d * W + β2⟩ - ⟨α1, β1⟩ := by
        apply Complex.ext <;> simp
      rw [e2, hvv, huu]; ring
    rw [dist_comm, dist_eq_norm, e1, norm_mul, he, one_mul]
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    change |s + α2 - α1| + |d * W + β2 - β1| ≤ 2 * s
    have h1 : |s + α2 - α1| ≤ s + A := by
      rw [abs_le]
      constructor <;> linarith [(abs_le.1 hα1).1, (abs_le.1 hα1).2, (abs_le.1 hα2).1,
        (abs_le.1 hα2).2]
    have h2 : |d * W + β2 - β1| ≤ D1 * W + W + 2 * A := by
      refine (abs_sub _ _).trans ?_
      have := abs_add_le ((d : ℝ) * W) β2
      linarith
    have h3 : W ≤ s / 8 := by
      refine (pow_le_pow_iff_left₀ hW0.le (by positivity) two_ne_zero).1 ?_
      rw [div_pow, hW2]
      have h4 : 64 * A ≤ s := by linarith
      have := mul_le_mul_of_nonneg_left h4 hs0.le
      nlinarith
    linarith
  change dist u v + k * A / 32 ≤ cst E μ (ω a) u v
  by_contra hcon
  rw [not_le] at hcon
  -- the shortest route
  have hsh := ha ∅ finite_empty {u} {v} (finite_singleton u) (by simpa using hu)
    (by simpa using hv) (singleton_nonempty u) (singleton_nonempty v)
  rw [union_empty] at hsh
  obtain ⟨l, hl, hlen⟩ := hsh
  have hT : Rate.T E (ω a) u v = pathLength l := by
    rw [hlen]; unfold Rate.T; rw [nu, nv]
  have hcst : cst E μ (ω a) u v = pathLength l / μ := by unfold cst; rw [hT]
  have hkA : k * A / 32 ≤ s / 2 := by
    have h1 : k * A ≤ k * L := mul_le_mul_of_nonneg_left (by linarith) hk0.le
    have : 0 ≤ k * A := by positivity
    linarith
  have hlen3 : pathLength l ≤ μ * (3 * s) := by
    rw [hcst, div_lt_iff₀ hμ0] at hcon
    refine hcon.le.trans ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (by linarith) hμ0.le
  obtain ⟨u', hu', hhead⟩ := hl.head
  obtain ⟨v', hv', hlast⟩ := hl.last
  rw [mem_singleton_iff] at hu' hv'
  rw [hu'] at hhead
  rw [hv'] at hlast
  have hlne : 0 < l.length := by
    rcases l with _ | ⟨b, l⟩
    · simp at hhead
    · simp
  set last : ℕ := l.length - 1 with hlast'
  have hll : last < l.length := by omega
  set vp : ℕ → ℂ := fun p => l.getD p 0 with hvp
  have hv0 : vp 0 = u := by
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hlne] at hhead
    change l.getD 0 0 = u
    rw [List.getD_eq_getElem _ _ hlne]
    exact Option.some.inj hhead
  have hvl : vp last = v := by
    rw [List.getLast?_eq_getElem?, ← hlast', List.getElem?_eq_getElem hll] at hlast
    change l.getD last 0 = v
    rw [List.getD_eq_getElem _ _ hll]
    exact Option.some.inj hlast
  have hmem : ∀ p < l.length, vp p ∈ l := fun p hp => by
    change l.getD p 0 ∈ l
    rw [List.getD_eq_getElem _ _ hp]
    exact List.getElem_mem hp
  -- the vertices stay near the start
  have hux : dist u x ≤ W := by
    rw [huu, dist_eq_norm, add_sub_cancel_left, norm_mul, he, one_mul]
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    change |α1| + |β1| ≤ W
    linarith
  have hsW : W ≤ s := by
    refine (pow_le_pow_iff_left₀ hW0.le hs0.le two_ne_zero).1 ?_
    rw [hW2, pow_two]
    exact mul_le_mul_of_nonneg_left (by linarith) hs0.le
  have hdx : ∀ y ∈ l, dist y x ≤ 4 * μ * s := by
    intro y hy
    have h1 := dist_le_pathLength_of_mem l u y hhead hy
    have h2 := dist_triangle y u x
    rw [dist_comm u y] at h1
    have h3 := mul_le_mul_of_nonneg_right hμ hs0.le
    linarith
  -- the edges are short
  have hedge : ∀ p < last, dist (vp p) (vp (p + 1)) ≤ A := by
    intro p hp
    have hp1 : p + 1 < l.length := by omega
    have hadj : E (ω a) (vp p) (vp (p + 1)) := by
      have h := hl.chain.getElem p hp1
      change E (ω a) (l.getD p 0) (l.getD (p + 1) 0)
      rwa [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ hp1]
    have h1 : dist (vp p) x + 2 ≤ n := by
      have := hdx _ (hmem p (by omega))
      have h2 : 0 ≤ μ * s := by positivity
      linarith
    obtain ⟨t, ht, htd⟩ := exists_cell (n := n) (w := vp p) (x := x) h1
    have near := (hAll t ht).near hσo10 hE hadj (left_mem_segment ℝ _ _) htd
    have := dist_triangle_right (vp p) (vp (p + 1)) (xc (cellAt x t))
    have e1 : σo = A / 16 := hσo
    linarith [near.1, near.2]
  -- the tube
  have htube_v : ∀ y ∈ l, |((starRingEnd ℂ) e * (y - x)).im| ≤ h1c * W := by
    intro y hy
    have hvx : dist v (x + f * (σ : ℂ)) ≤ Wt := by
      have e1 : v - (x + f * (σ : ℂ)) = e * ⟨α2, β2⟩ := by
        have e2 : (⟨s + α2, d * W + β2⟩ : ℂ) = w0 + ⟨α2, β2⟩ := by
          apply Complex.ext <;> simp [hw0]
        rw [hfσ, hvv, e2]; ring
      rw [dist_eq_norm, e1, norm_mul, he, one_mul]
      refine (Complex.norm_le_abs_re_add_abs_im _).trans (le_trans ?_ hWtlo)
      change |α2| + |β2| ≤ W
      linarith
    have htub : |((starRingEnd ℂ) f * (y - x)).im| ≤ H * Wt := by
      by_contra h
      refine hBt'' ⟨u, v, hux.trans hWtlo, hvx, by rw [nu]; exact subsingleton_singleton,
        by rw [nv]; exact subsingleton_singleton, l, by rwa [nu, nv], by
          rw [hT]; linarith, y, hy, not_le.1 h⟩
    set w : ℂ := (starRingEnd ℂ) e * (y - x) with hw
    have ecj : (starRingEnd ℂ) f * (y - x) = (starRingEnd ℂ) (⟨c1', c2'⟩ : ℂ) * w := by
      rw [hf, map_mul, hw]; ring
    have eim : ((starRingEnd ℂ) f * (y - x)).im = c1' * w.im - c2' * w.re := by
      rw [ecj, Complex.mul_im, Complex.conj_re, Complex.conj_im]
      change c1' * w.im + -c2' * w.re = c1' * w.im - c2' * w.re
      ring
    rw [eim] at htub
    have hc1lo : 1 / 2 ≤ c1' := by
      rw [hc1, le_div_iff₀ hσ0]; linarith
    have hwre : |w.re| ≤ 4 * μ * s := by
      refine (Complex.abs_re_le_norm w).trans ?_
      rw [hw, norm_mul, Complex.norm_conj, he, one_mul, ← dist_eq_norm]
      exact hdx y hy
    have hc2b : |c2'| * |w.re| ≤ 4 * μ * (D1 * W) := by
      have h1 : |c2'| ≤ D1 * W / s := by
        rw [hc2, abs_div, abs_of_pos hσ0]
        exact (div_le_div_of_nonneg_right hdW hσ0.le).trans
          (div_le_div_of_nonneg_left (by positivity) hs0 hσs)
      refine (mul_le_mul h1 hwre (abs_nonneg _) (by positivity)).trans_eq ?_
      field_simp
    have h2 : c1' * |w.im| ≤ H * Wt + 4 * μ * (D1 * W) := by
      have h3 : |c1' * w.im| ≤ |c1' * w.im - c2' * w.re| + |c2' * w.re| := by
        have := abs_add_le (c1' * w.im - c2' * w.re) (c2' * w.re)
        rwa [sub_add_cancel] at this
      rw [abs_mul, abs_mul c2', abs_of_nonneg (by linarith : 0 ≤ c1')] at h3
      linarith
    have h4 := mul_le_mul_of_nonneg_right hc1lo (abs_nonneg w.im)
    have h5 := mul_le_mul_of_nonneg_left hWthi hH0
    have e3 : h1c * W = 2 * (H * (R2 * W) + 4 * μ * (D1 * W)) := by rw [hh1c]; ring
    linarith
  have hNW : h1c * W ≤ N * √(L * A) := by
    have e1 : W = √k * √(L * A) := by
      rw [hW, mul_assoc, sqrt_mul hk0.le]
    rw [e1, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (Nat.le_ceil _) (sqrt_nonneg _)
  -- the cuts
  set al : ℕ → ℝ := fun p => ((starRingEnd ℂ) e * (vp p - x)).re with hal
  set be : ℕ → ℝ := fun p => ((starRingEnd ℂ) e * (vp p - x)).im with hbe
  have hee : e * (starRingEnd ℂ) e = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, he]; norm_num
  have hee' : (starRingEnd ℂ) e * e = 1 := by rw [mul_comm]; exact hee
  have evp : ∀ p, vp p = x + e * ⟨al p, be p⟩ := by
    intro p
    simp only [hal, hbe, Complex.eta]
    rw [← mul_assoc, hee, one_mul, add_sub_cancel]
  have hal0 : al 0 = α1 := by
    simp only [hal, hv0, huu, add_sub_cancel_left, ← mul_assoc, hee', one_mul]
  have hall : al last = s + α2 := by
    simp only [hal, hvl, hvv, add_sub_cancel_left, ← mul_assoc, hee', one_mul]
  have hstep : ∀ p < last, al (p + 1) ≤ al p + A := by
    intro p hp
    have h1 : al (p + 1) - al p = ((starRingEnd ℂ) e * (vp (p + 1) - vp p)).re := by
      simp only [hal, ← Complex.sub_re]
      congr 1; ring
    have h2 := Complex.re_le_norm ((starRingEnd ℂ) e * (vp (p + 1) - vp p))
    rw [norm_mul, Complex.norm_conj, he, one_mul, ← dist_eq_norm, dist_comm] at h2
    linarith [hedge p hp]
  have hex : ∀ m < k, ∃ p, p ≤ last ∧ (m : ℝ) * L - A ≤ al p ∧ (m = 0 → p = 0) ∧
      (m ≠ 0 → (m : ℝ) * L ≤ al p) ∧ al p ≤ m * L + A ∧
      ∀ q ≤ last, (m : ℝ) * L ≤ al q → m ≠ 0 → p ≤ q := by
    intro m hm
    rcases eq_or_ne m 0 with h0 | h0
    · refine ⟨0, Nat.zero_le _, ?_, fun _ => rfl, fun h => absurd h0 h, ?_,
        fun _ _ _ h => absurd h0 h⟩
      · rw [h0, hal0, Nat.cast_zero, zero_mul]; linarith [(abs_le.1 hα1).1]
      · rw [h0, hal0, Nat.cast_zero, zero_mul]; linarith [(abs_le.1 hα1).2]
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast Nat.one_le_iff_ne_zero.2 h0
    have hmk : (m : ℝ) + 1 ≤ k := by exact_mod_cast hm
    have hend : (m : ℝ) * L ≤ al last := by
      rw [hall, hs]
      have := mul_le_mul_of_nonneg_right hmk hL0.le
      linarith [(abs_le.1 hα2).1]
    have hex' : ∃ p, (m : ℝ) * L ≤ al p := ⟨last, hend⟩
    classical
    refine ⟨Nat.find hex', Nat.find_min' hex' hend, ?_, fun h => absurd h h0,
      fun _ => Nat.find_spec hex', ?_, fun q _ hq _ => Nat.find_min' hex' hq⟩
    · linarith [Nat.find_spec hex']
    have hpos : Nat.find hex' ≠ 0 := by
      intro h
      have h1 := Nat.find_spec hex'
      rw [h, hal0] at h1
      have := mul_le_mul_of_nonneg_right hm1 hL0.le
      linarith [(abs_le.1 hα1).2]
    obtain ⟨q, hq⟩ := Nat.exists_eq_succ_of_ne_zero hpos
    have h1 := Nat.find_min hex' (show q < Nat.find hex' by omega)
    have h2 := Nat.find_min' hex' hend
    rw [hq]
    have := hstep q (by omega)
    rw [Nat.succ_eq_add_one]
    linarith [not_le.1 h1]
  choose! idx hidx hlo h00 hge hhi hmin using hex
  set ix : ℕ → ℕ := fun m => if m < k then idx m else last with hix
  have ixle : ∀ m, ix m ≤ last := fun m => by
    simp only [hix]
    split
    · exact hidx _ ‹_›
    · exact le_rfl
  have ix0 : ix 0 = 0 := by
    have : 0 < k := by omega
    simp only [hix, if_pos this]
    exact h00 0 this rfl
  have ixk : ix k = last := by simp only [hix, if_neg (lt_irrefl k)]
  have ixmono : ∀ m < k, ix m ≤ ix (m + 1) := by
    intro m hm
    rcases eq_or_ne m 0 with h0 | h0
    · rw [h0, ix0]; exact Nat.zero_le _
    by_cases hm1 : m + 1 < k
    · simp only [hix, if_pos hm, if_pos hm1]
      refine hmin m hm _ (hidx _ hm1) ?_ h0
      have h1 := hge (m + 1) hm1 (Nat.succ_ne_zero _)
      push_cast at h1
      linarith
    · have e1 : m + 1 = k := by omega
      rw [e1, ixk]
      exact ixle m
  have ixal : ∀ m ≤ k, (m : ℝ) * L - A ≤ al (ix m) ∧ al (ix m) ≤ m * L + A := by
    intro m hm
    rcases lt_or_eq_of_le hm with h | h
    · simp only [hix, if_pos h]
      exact ⟨hlo m h, hhi m h⟩
    · rw [h, ixk, hall, hs]
      constructor <;> linarith [(abs_le.1 hα2).1, (abs_le.1 hα2).2]
  -- each piece gains
  have piece : ∀ m < k, dist (vp (ix m)) (vp (ix (m + 1))) + A / 16
      ≤ (∑ n ∈ Finset.Ico (ix m) (ix (m + 1)), dist (vp n) (vp (n + 1))) / μ := by
    intro m hm
    have h1 := ixle m
    have h2 := ixle (m + 1)
    have hp1 : ix m < l.length := by omega
    have hp2 : ix (m + 1) < l.length := by omega
    have inV : ∀ p < l.length, vp p ∈ ω a := fun p hp => hl.mem _ (hmem p hp)
    have coords : ∀ p < l.length, ∀ t : ℝ, t - A ≤ al p → al p ≤ t + A →
        |al p - t| ≤ A ∧ |be p| ≤ N * √(L * A) ∧ x + e * ⟨t + (al p - t), be p⟩ = vp p := by
      intro p hp t q1 q2
      refine ⟨by rw [abs_le]; constructor <;> linarith,
        (htube_v _ (hmem p hp)).trans hNW, ?_⟩
      rw [add_sub_cancel, ← evp]
    obtain ⟨a1, a2⟩ := ixal m hm.le
    obtain ⟨b1, b2⟩ := ixal (m + 1) hm
    push_cast at b1 b2
    obtain ⟨p1, p2, p3⟩ := coords _ hp1 _ a1 a2
    obtain ⟨q1, q2, q3⟩ := coords _ hp2 _ b1 b2
    have hcu : dist (vp (ix m)) (vp (ix (m + 1))) + A / 16
        ≤ cst E μ (ω a) (vp (ix m)) (vp (ix (m + 1))) := by
      by_contra h
      refine hBu' ⟨m, hm, _, _, _, _, p1, q1, p2, q2, by rw [p3]; exact inV _ hp1,
        by rw [q3]; exact inV _ hp2, ?_⟩
      rw [p3, q3]
      exact not_le.1 h
    have n1 : nearest (ω a) (vp (ix m)) = {vp (ix m)} := nearest_self (inV _ hp1)
    have n2 : nearest (ω a) (vp (ix (m + 1))) = {vp (ix (m + 1))} := nearest_self (inV _ hp2)
    obtain ⟨sub, hsub, hsublen⟩ := sub_route (S := {vp (ix m)}) (T := {vp (ix (m + 1))}) 0 hl
      (ixmono m hm) hp2 (mem_singleton _) (mem_singleton _)
    refine hcu.trans ?_
    unfold cst Rate.T
    rw [n1, n2]
    exact div_le_div_of_nonneg_right ((routeDist_le hsub).trans_eq hsublen) hμ0.le
  -- the sum
  have hsum : ∀ M' ≤ k, ∑ m ∈ Finset.range M', ∑ n ∈ Finset.Ico (ix m) (ix (m + 1)),
      dist (vp n) (vp (n + 1)) = ∑ n ∈ Finset.Ico 0 (ix M'), dist (vp n) (vp (n + 1)) ∧
      dist (vp 0) (vp (ix M')) ≤ ∑ m ∈ Finset.range M', dist (vp (ix m)) (vp (ix (m + 1))) := by
    intro M'
    induction M' with
    | zero => intro _; simp [ix0]
    | succ M' ih =>
      intro hM'
      obtain ⟨i1, i2⟩ := ih (by omega)
      rw [Finset.sum_range_succ, Finset.sum_range_succ, i1]
      refine ⟨Finset.sum_Ico_consecutive _ (Nat.zero_le _) (ixmono M' (by omega)), ?_⟩
      exact (dist_triangle _ (vp (ix M')) _).trans (add_le_add i2 le_rfl)
  obtain ⟨s1, s2⟩ := hsum k le_rfl
  rw [ixk] at s1 s2
  rw [hv0, hvl] at s2
  have total := Finset.sum_le_sum (s := Finset.range k) fun m hm => piece m (Finset.mem_range.1 hm)
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    ← Finset.sum_div, s1] at total
  have epl : ∑ n ∈ Finset.Ico 0 last, dist (vp n) (vp (n + 1)) = pathLength l := by
    rw [pathLength_eq_sum 0, ← hlast', Finset.range_eq_Ico]
  rw [epl, ← hcst] at total
  have : 0 ≤ k * A := by positivity
  linarith

end Ch2
end ProximityRoutesKPZ
