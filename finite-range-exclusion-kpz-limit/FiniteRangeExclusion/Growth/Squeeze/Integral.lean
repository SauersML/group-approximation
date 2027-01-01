/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

/-!
# One integral and two energies

A function `f` on `[0, t]` is bounded by the integrand `v` of one energy at the time `s` and by the
integrand `u` of another at the time `t - s`, where one of the two is taken a short time earlier.
Which of the two is shifted depends on whether `s` is small.  Then each energy is used at most
twice (`integral_le_energies`). -/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Set

namespace FiniteRangeExclusion.Growth.Squeeze

theorem ae_nonneg {u : ℝ → ℝ} {t : ℝ} (h : ∀ s ∈ Icc 0 t, 0 ≤ u s) :
    0 ≤ᵐ[volume.restrict (Ioc 0 t)] u := by
  have h1 : ∀ᵐ s ∂volume.restrict (Ioc 0 t), (0 : ℝ → ℝ) s ≤ u s :=
    ae_restrict_of_forall_mem measurableSet_Ioc fun s hs ↦ h s ⟨hs.1.le, hs.2⟩
  exact h1

theorem uIcc_subset {p q t : ℝ} (hp : 0 ≤ p) (hpq : p ≤ q) (hq : q ≤ t) :
    uIcc p q ⊆ uIcc 0 t := by
  rw [uIcc_of_le hpq, uIcc_of_le (hp.trans (hpq.trans hq))]
  exact Icc_subset_Icc hp hq

/-- The integral with the time turned round is part of the whole integral. -/
theorem integral_turned {u : ℝ → ℝ} {t c p q : ℝ} (hu : IntervalIntegrable u volume 0 t)
    (h0 : ∀ s ∈ Icc 0 t, 0 ≤ u s) (hpq : p ≤ q) (h1 : 0 ≤ c - q) (h2 : c - p ≤ t) :
    IntervalIntegrable (fun s ↦ u (c - s)) volume p q ∧
      ∫ s in p..q, u (c - s) ≤ ∫ s in (0 : ℝ)..t, u s := by
  have h3 : c - q ≤ c - p := sub_le_sub_left hpq c
  constructor
  · have h4 := ((hu.mono_set (uIcc_subset h1 h3 h2)).symm).comp_sub_left c
    rwa [sub_sub_cancel, sub_sub_cancel] at h4
  · rw [intervalIntegral.integral_comp_sub_left u c]
    exact intervalIntegral.integral_mono_interval h1 h3 h2 (ae_nonneg h0) hu

/-- The integral at a shifted time is part of the whole integral. -/
theorem integral_shifted {v : ℝ → ℝ} {t c p q : ℝ} (hv : IntervalIntegrable v volume 0 t)
    (h0 : ∀ s ∈ Icc 0 t, 0 ≤ v s) (hpq : p ≤ q) (h1 : 0 ≤ p - c) (h2 : q - c ≤ t) :
    IntervalIntegrable (fun s ↦ v (s - c)) volume p q ∧
      ∫ s in p..q, v (s - c) ≤ ∫ s in (0 : ℝ)..t, v s := by
  have h3 : p - c ≤ q - c := sub_le_sub_right hpq c
  constructor
  · have h4 := (hv.mono_set (uIcc_subset h1 h3 h2)).comp_sub_right c
    rwa [sub_add_cancel, sub_add_cancel] at h4
  · rw [intervalIntegral.integral_comp_sub_right v c]
    exact intervalIntegral.integral_mono_interval h1 h3 h2 (ae_nonneg h0) hv

/-- The integral of a combination of two functions and a constant. -/
theorem integral_combination {g h : ℝ → ℝ} {p q : ℝ} (hg : IntervalIntegrable g volume p q)
    (hh : IntervalIntegrable h volume p q) (θ κ M : ℝ) :
    IntervalIntegrable (fun s ↦ θ * (g s + κ * h s) + M) volume p q ∧
      ∫ s in p..q, (θ * (g s + κ * h s) + M) =
        θ * ((∫ s in p..q, g s) + κ * ∫ s in p..q, h s) + M * (q - p) := by
  have h1 : IntervalIntegrable (fun s ↦ κ * h s) volume p q := hh.const_mul κ
  have h2 : IntervalIntegrable (fun s ↦ g s + κ * h s) volume p q := hg.add h1
  have h3 : IntervalIntegrable (fun s ↦ θ * (g s + κ * h s)) volume p q := h2.const_mul θ
  have h4 : IntervalIntegrable (fun _ : ℝ ↦ M) volume p q := intervalIntegrable_const
  refine ⟨h3.add h4, ?_⟩
  rw [intervalIntegral.integral_add h3 h4, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add hg h1, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const, smul_eq_mul, mul_comm (q - p) M]

/-- **Each energy is used at most twice.** -/
theorem integral_le_energies {f u v : ℝ → ℝ} {t δ₀ δ₁ θ κ M : ℝ}
    (hf : IntervalIntegrable f volume 0 t) (hu : IntervalIntegrable u volume 0 t)
    (hv : IntervalIntegrable v volume 0 t) (hu0 : ∀ s ∈ Icc 0 t, 0 ≤ u s)
    (hv0 : ∀ s ∈ Icc 0 t, 0 ≤ v s) (hθ : 0 ≤ θ) (hκ : 0 ≤ κ) (h0 : 0 ≤ δ₀) (h1 : 0 ≤ δ₁)
    (h01 : δ₀ + δ₁ ≤ t) (hA : ∀ s ∈ Icc 0 δ₀, f s ≤ θ * (v s + κ * u (t - δ₁ - s)) + M)
    (hB : ∀ s ∈ Icc δ₀ t, f s ≤ θ * (u (t - s) + κ * v (s - δ₀)) + M) :
    ∫ s in (0 : ℝ)..t, f s ≤
      θ * (1 + κ) * ((∫ s in (0 : ℝ)..t, u s) + ∫ s in (0 : ℝ)..t, v s) + M * t := by
  have ht : δ₀ ≤ t := by linarith
  have f1 := hf.mono_set (uIcc_subset le_rfl h0 ht)
  have f2 := hf.mono_set (uIcc_subset h0 ht le_rfl)
  have v1 := hv.mono_set (uIcc_subset le_rfl h0 ht)
  have j1 : ∫ s in (0 : ℝ)..δ₀, v s ≤ ∫ s in (0 : ℝ)..t, v s :=
    intervalIntegral.integral_mono_interval le_rfl h0 ht (ae_nonneg hv0) hv
  obtain ⟨i2, j2⟩ := integral_turned (c := t - δ₁) hu hu0 h0 (by linarith) (by linarith)
  obtain ⟨i3, j3⟩ := integral_turned (c := t) hu hu0 ht (by linarith) (by linarith)
  obtain ⟨i4, j4⟩ := integral_shifted (c := δ₀) hv hv0 ht (by linarith) (by linarith)
  obtain ⟨g1, e1⟩ := integral_combination v1 i2 θ κ M
  obtain ⟨g2, e2⟩ := integral_combination i3 i4 θ κ M
  have a1 := intervalIntegral.integral_mono_on h0 f1 g1 hA
  have a2 := intervalIntegral.integral_mono_on ht f2 g2 hB
  rw [e1] at a1
  rw [e2] at a2
  have b1 := mul_le_mul_of_nonneg_left (add_le_add j1 (mul_le_mul_of_nonneg_left j2 hκ)) hθ
  have b2 := mul_le_mul_of_nonneg_left (add_le_add j3 (mul_le_mul_of_nonneg_left j4 hκ)) hθ
  rw [← intervalIntegral.integral_add_adjacent_intervals f1 f2]
  linarith

end FiniteRangeExclusion.Growth.Squeeze
