/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ProximityRoutesKPZ.Ch2.FreeDirs
public import ProximityRoutesKPZ.Ch2.Below
public import ProximityRoutesKPZ.CutFence

/-!
# Chapter 2, Lemma 6.1: fast crossings of a rectangle

At large records `s`, with probability bounded below, there is a route which stays in a rectangle
of length `s` and width of order `w(s) = √(s R(s))`, starts and ends near the middles of the short
sides, costs at most `s - c R(s)`, and remains a route whatever the points outside the rectangle.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Set Metric Filter Real
open ProximityRoutesKPZ.Cells
open scoped ENNReal Topology

namespace ProximityRoutesKPZ
namespace Ch2

universe u

/-- The rectangle of length `s` and half width `H` which starts at `x` in the direction `e`. -/
def rect (x e : ℂ) (s H : ℝ) : Set ℂ :=
  {z | ((starRingEnd ℂ) e * (z - x)).re ∈ Icc 0 s ∧ |((starRingEnd ℂ) e * (z - x)).im| ≤ H}

/-- A route of cost at most `T` across the rectangle, which is decided by the points inside. -/
def Fast (E : Set ℂ → ℂ → ℂ → Prop) (V : Set ℂ) (μ α : ℝ) (x e : ℂ) (s H T : ℝ) : Prop :=
  ∃ u v : ℂ, ∃ l : List ℂ, Connects E V {u} {v} l ∧ dist u x ≤ s ^ (α / 2) ∧
    dist v (x + e * (s : ℂ)) ≤ s ^ (α / 2) ∧ (∀ z ∈ l, z ∈ rect x e s H) ∧
    (∀ V' : Set ℂ, V' ∩ rect x e s H = V ∩ rect x e s H → Connects E V' {u} {v} l) ∧
    pathLength l / μ ≤ T

/-- The property depends on the points in the rectangle only. -/
lemma fast_congr {E : Set ℂ → ℂ → ℂ → Prop} {V V' : Set ℂ} {μ α : ℝ} {x e : ℂ} {s H T : ℝ}
    (h : V' ∩ rect x e s H = V ∩ rect x e s H) (f : Fast E V μ α x e s H T) :
    Fast E V' μ α x e s H T := by
  obtain ⟨u, v, l, -, du, dv, inside, cert, cost⟩ := f
  exact ⟨u, v, l, cert V' h, du, dv, inside, fun W hW => cert W (hW.trans h), cost⟩

lemma udir_neg (a : ℂ) : udir (-a) = -udir a := by
  unfold udir
  rw [norm_neg, smul_neg]

/-- A direction close to `e`. -/
lemma norm_udir_sub_le {a e : ℂ} {s : ℝ} (he : ‖e‖ = 1) (hs : 0 < s) :
    ‖udir a - e‖ ≤ 2 * ‖a - e * (s : ℂ)‖ / s := by
  rcases eq_or_ne a 0 with rfl | ha
  · have : udir 0 = 0 := by simp [udir]
    rw [this, zero_sub, norm_neg, zero_sub, norm_neg, norm_mul, he, one_mul, Complex.norm_real,
      norm_of_nonneg hs.le, mul_div_assoc, div_self hs.ne']
    norm_num
  have n0 : 0 < ‖a‖ := norm_pos_iff.2 ha
  have es : ‖e * (s : ℂ)‖ = s := by
    rw [norm_mul, he, one_mul, Complex.norm_real, norm_of_nonneg hs.le]
  have u1 := norm_udir ha
  have key : ‖a - (s : ℝ) • udir a‖ = |‖a‖ - s| := by
    have e1 : a - (s : ℝ) • udir a = (‖a‖ - s) • udir a := by
      rw [sub_smul, norm_smul_udir]
    rw [e1, norm_smul, u1, mul_one, Real.norm_eq_abs]
  have h1 : |‖a‖ - s| ≤ ‖a - e * (s : ℂ)‖ := by
    have := abs_norm_sub_norm_le a (e * (s : ℂ))
    rwa [es] at this
  have h2 : ‖(s : ℝ) • udir a - e * (s : ℂ)‖ = s * ‖udir a - e‖ := by
    have e1 : (s : ℝ) • udir a - e * (s : ℂ) = (s : ℝ) • (udir a - e) := by
      rw [smul_sub, Complex.real_smul, Complex.real_smul, mul_comm e]
    rw [e1, norm_smul, norm_of_nonneg hs.le]
  have h3 := norm_sub_le_norm_sub_add_norm_sub ((s : ℝ) • udir a) a (e * (s : ℂ))
  rw [h2, norm_sub_rev ((s : ℝ) • udir a), key] at h3
  rw [le_div_iff₀ hs]
  linarith

/-- If `a` is seen nearly in the direction `e`, it advances in this direction. -/
lemma le_re_of_udir {a e : ℂ} (he : ‖e‖ = 1) (h : ‖udir a - e‖ ≤ 1 / 2) :
    ‖a‖ / 2 ≤ ((starRingEnd ℂ) e * a).re := by
  have h1 : 1 / 2 ≤ ((starRingEnd ℂ) e * udir a).re := by
    have e1 : (starRingEnd ℂ) e * udir a = 1 + (starRingEnd ℂ) e * (udir a - e) := by
      have : (starRingEnd ℂ) e * e = 1 := by
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, he]
        norm_num
      rw [mul_sub, this]
      ring
    have h2 := Complex.abs_re_le_norm ((starRingEnd ℂ) e * (udir a - e))
    rw [norm_mul, Complex.norm_conj, he, one_mul] at h2
    rw [e1, Complex.add_re, Complex.one_re]
    linarith [(abs_le.1 (h2.trans h)).1]
  have e2 : (starRingEnd ℂ) e * a = (‖a‖ : ℝ) • ((starRingEnd ℂ) e * udir a) := by
    rw [← mul_smul_comm, norm_smul_udir]
  rw [e2, Complex.smul_re, smul_eq_mul]
  have := mul_le_mul_of_nonneg_left h1 (norm_nonneg a)
  linarith

set_option maxHeartbeats 3200000 in
/-- **Lemma 6.1**: fast crossings, in every place and direction. -/
theorem exists_fast (E : Set ℂ → ℂ → ℂ → Prop) (hE : IsNetworkRule E) (α : ℝ) (hα : 0 < α)
    (hα3 : α ≤ 1 / 3) (μ : ℝ) (hμ : 1 ≤ μ) (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (ω : Ω → Set ℂ) (hω : IsPoissonProcess P ω)
    (hqo : Tendsto (fun n : ℕ => qdev E μ P ω n / n) atTop (𝓝 0))
    (hr : ∃ Cr : ℝ, 0 < Cr ∧ ∀ s t : ℝ, 1 ≤ s → s ≤ t →
      Rq (fun n : ℕ => qdev E μ P ω n) α t
        ≤ Cr * (t / s) ^ (7 / 10 : ℝ) * Rq (fun n : ℕ => qdev E μ P ω n) α s) :
    ∃ B c p s0 : ℝ, 0 < B ∧ 0 < c ∧ 0 < p ∧ 1 ≤ s0 ∧ ∀ L : ℕ,
      IsRecord (fun n : ℕ => qdev E μ P ω n) α L → s0 ≤ (L : ℝ) → ∀ x e : ℂ, ‖e‖ = 1 →
        ENNReal.ofReal p ≤ P {a | Fast E (ω a) μ α x e L
          (B * √(L * Rq (fun n : ℕ => qdev E μ P ω n) α L))
          (L - c * Rq (fun n : ℕ => qdev E μ P ω n) α L)} := by
  have hμ0 : 0 < μ := one_pos.trans_le hμ
  obtain ⟨c, p, L0, hc, hp, hL0, hbelow⟩ :=
    exists_below.{u} E hE α hα hα3 μ hμ Ω P ω hω hqo hr
  obtain ⟨Cr, hCr, hrat⟩ := hr
  set q : ℕ → ℝ := fun n => qdev E μ P ω n with hq
  -- the tube
  obtain ⟨ct, Ct, Bt, hct, hCt, hBt, htube⟩ := exists_tube.{u} E hE α hα hα3 μ hμ
  set H : ℝ := max 0 (√(log (4 * Ct / p + 1) / ct)) with hH
  have hH0 : 0 ≤ H := le_max_left _ _
  have hHtail : Ct * exp (-ct * H ^ 2) ≤ p / 4 := by
    have h1 : 0 < 4 * Ct / p + 1 := by positivity
    have h2 : 0 ≤ log (4 * Ct / p + 1) := log_nonneg (by
      have : 0 ≤ 4 * Ct / p := by positivity
      linarith)
    have h3 : log (4 * Ct / p + 1) / ct ≤ H ^ 2 := by
      have h4 : √(log (4 * Ct / p + 1) / ct) ≤ H := le_max_right _ _
      have h5 := pow_le_pow_left₀ (sqrt_nonneg _) h4 2
      rwa [sq_sqrt (div_nonneg h2 hct.le)] at h5
    rw [div_le_iff₀ hct] at h3
    have h6 : exp (-ct * H ^ 2) ≤ (4 * Ct / p + 1)⁻¹ := by
      rw [← exp_log h1, ← exp_neg]
      exact exp_le_exp.2 (by linarith)
    refine (mul_le_mul_of_nonneg_left h6 hCt.le).trans ?_
    rw [← div_eq_mul_inv, div_le_iff₀ h1]
    have e : p / 4 * (4 * Ct / p + 1) = Ct + p / 4 := by field_simp
    linarith
  set Bi : ℕ := ⌈Bt⌉₊ with hBi
  have hBiB : Bt ≤ Bi := Nat.le_ceil _
  have hBi1 : 1 ≤ Bi := Nat.one_le_iff_ne_zero.2 fun h => by
    rw [h, Nat.cast_zero] at hBiB
    linarith
  have hBiR : (1 : ℝ) ≤ Bi := by exact_mod_cast hBi1
  set cw : ℝ := √(Cr * Bi) with hcw
  have hcw0 : 0 ≤ cw := sqrt_nonneg _
  -- the shape at all scales
  obtain ⟨Cl, cl, rl, hCl, hcl, hlowp⟩ :=
    exists_low.{u} E hE α hα hα3 μ hμ Ω P ω hω ⟨Cr, hCr, hrat⟩ 10 (by norm_num)
  obtain ⟨Cu, ρu, hCu, hρu, hunion⟩ := exists_union_scales.{u} (r0 := rl) hCl hcl
  obtain ⟨R1, hR1, hfree⟩ := exists_free_dirs (E := E) hE (μ := μ) hμ (C1 := 10) le_rfl
    (show (0 : ℝ) < 1 / 8 by norm_num)
  -- large lengths
  have hα2 : 0 < α / 2 := half_pos hα
  have big : ∀ᶠ s : ℝ in atTop, L0 ≤ s ∧ 1000000 ≤ s ∧
      4 * (R1 + ρu + 4000) ≤ s ^ (α / 2) ∧ μ * 10 ≤ s ^ α ∧
      Cu * exp (-(cl / 2) * (s ^ (α / 2) / 4) ^ (1 / 30 : ℝ)) ≤ p / 8 ∧
      ((16 * μ) ^ 2 * 41 ^ 2) * (s ^ 2 * exp (-(1 / 2560000) * s ^ α)) ≤ p / 8 ∧
      Rq q α s / s ≤ 1 / (1000000 * Cr * Bi + H ^ 2 * Cr * Bi + 1) := by
    have p2 : ∀ e : ℝ, 0 < e → ∀ b : ℝ, ∀ᶠ r : ℝ in atTop, b ≤ r ^ e := fun e he b =>
      (tendsto_rpow_atTop he).eventually_ge_atTop b
    have t1 : ∀ᶠ s : ℝ in atTop,
        Cu * exp (-(cl / 2) * (s ^ (α / 2) / 4) ^ (1 / 30 : ℝ)) ≤ p / 8 := by
      have h1 : Tendsto (fun s : ℝ => (s ^ (α / 2) / 4) ^ (1 / 30 : ℝ)) atTop atTop :=
        (tendsto_rpow_atTop (show (0 : ℝ) < 1 / 30 by norm_num)).comp
          ((tendsto_rpow_atTop hα2).atTop_div_const (by norm_num))
      have h2 := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 0 (cl / 2) (half_pos hcl)).comp h1
      have h3 := h2.const_mul Cu
      rw [mul_zero] at h3
      filter_upwards [h3.eventually_le_const (show (0 : ℝ) < p / 8 by positivity)] with s hs
      simpa only [Function.comp_apply, rpow_zero, one_mul] using hs
    have t2 : ∀ᶠ s : ℝ in atTop,
        ((16 * μ) ^ 2 * 41 ^ 2) * (s ^ 2 * exp (-(1 / 2560000) * s ^ α)) ≤ p / 8 := by
      have h1 := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (2 / α) (1 / 2560000)
        (by norm_num)).comp (tendsto_rpow_atTop hα)
      have h3 := h1.const_mul ((16 * μ) ^ 2 * 41 ^ 2)
      rw [mul_zero] at h3
      filter_upwards [h3.eventually_le_const (show (0 : ℝ) < p / 8 by positivity),
        eventually_ge_atTop (0 : ℝ)] with s hs s0
      have e : (s ^ α) ^ (2 / α) = s ^ 2 := by
        rw [← rpow_mul s0, show α * (2 / α) = ((2 : ℕ) : ℝ) by push_cast; field_simp,
          rpow_natCast]
      simpa only [Function.comp_apply, e] using hs
    have t3 : ∀ᶠ s : ℝ in atTop,
        Rq q α s / s ≤ 1 / (1000000 * Cr * Bi + H ^ 2 * Cr * Bi + 1) := by
      refine (tendsto_Rq_div (q := q) (α := α) hα.le (by linarith) hqo).eventually_le_const ?_
      refine one_div_pos.2 ?_
      positivity
    filter_upwards [eventually_ge_atTop L0, eventually_ge_atTop (1000000 : ℝ),
      p2 (α / 2) hα2 (4 * (R1 + ρu + 4000)), p2 α hα (μ * 10), t1, t2, t3]
      with s a1 a2 a3 a4 a5 a6 a7
    exact ⟨a1, a2, a3, a4, a5, a6, a7⟩
  obtain ⟨s1, hs1⟩ := eventually_atTop.1 big
  refine ⟨H * cw + 1, c, p / 4, max s1 1, by positivity, hc, by positivity, le_max_right _ _,
    fun L hrec hL x e he => ?_⟩
  set s : ℝ := (L : ℝ) with hs
  obtain ⟨hsL0, hs6, hsR, hsμ, hsU, hsO, hsA⟩ := hs1 s ((le_max_left _ _).trans hL)
  have s0 : 0 < s := by linarith
  have s11 : 1 ≤ s := by linarith
  have hLn1 : 1 ≤ L := by
    exact_mod_cast (show (1 : ℝ) ≤ (L : ℝ) from s11)
  set A : ℝ := Rq q α s with hA
  have hS : Setting E μ P ω α s A := setting_Rq s11
  have hA0 : 0 < A := (rpow_pos_of_pos s0 _).trans_le hS.rpow_le
  have hAd : (1000000 * Cr * Bi + H ^ 2 * Cr * Bi + 1) * A ≤ s := by
    have hden : 0 < 1000000 * Cr * Bi + H ^ 2 * Cr * Bi + 1 := by positivity
    have := (div_le_iff₀ s0).1 hsA
    rw [one_div_mul_eq_div, le_div_iff₀ hden] at this
    linarith
  have t1 : 0 ≤ 1000000 * Cr * Bi * A := by positivity
  have t2 : 0 ≤ H ^ 2 * Cr * Bi * A := by positivity
  rw [add_mul, add_mul, one_mul] at hAd
  have c1 : 1000000 * Cr * Bi * A ≤ s := by linarith
  have c2 : H ^ 2 * Cr * Bi * A ≤ s := by linarith
  have hAs' : A ≤ s := by linarith
  set R0 : ℝ := s ^ (α / 2) / 4 with hR0
  have hsR0 : s ^ (α / 2) = 4 * R0 := by rw [hR0]; ring
  have R0R1 : R1 ≤ R0 := by linarith
  have R0ρ : ρu ≤ R0 := by linarith
  have R04 : 4000 ≤ R0 := by linarith
  set σ : ℝ := R0 / 100 with hσ
  have σ10 : 10 ≤ σ := by rw [hσ]; linarith
  set W : ℝ := √(s * A) with hW
  have hW0 : 0 < W := sqrt_pos.2 (mul_pos s0 hA0)
  -- `R0` is much smaller than `√s`
  have hR0sq : R0 ^ 2 * 16 = s ^ α := by
    have e1 : (s ^ (α / 2)) ^ 2 = s ^ α := by
      rw [← rpow_natCast, ← rpow_mul s0.le]
      congr 1
      push_cast
      ring
    rw [← e1, hsR0]
    ring
  have hsαs : s ^ α ≤ s := by
    have := rpow_le_rpow_of_exponent_le s11 (show α ≤ 1 by linarith)
    rwa [rpow_one] at this
  have hR0W : R0 ≤ W := by
    refine (pow_le_pow_iff_left₀ (by linarith) hW0.le two_ne_zero).1 ?_
    rw [hW, sq_sqrt (mul_pos s0 hA0).le]
    have h1 : s ^ α ≤ A := hS.rpow_le
    have h2 := le_mul_of_one_le_left hA0.le s11
    have := sq_nonneg R0
    linarith
  have hR0s : 100 * R0 ≤ s := by
    have h1 : 100 * R0 ≤ R0 ^ 2 := by
      have := mul_le_mul_of_nonneg_right (show 100 ≤ R0 by linarith) (show 0 ≤ R0 by linarith)
      linarith [sq R0]
    have := sq_nonneg R0
    linarith
  -- the events
  set y : ℂ := x + e * (s : ℂ) with hy
  have dxy : dist x y = s := by
    rw [dist_eq_norm, hy, sub_add_cancel_left, norm_neg, norm_mul, he, one_mul, Complex.norm_real,
      norm_of_nonneg s0.le]
  set Bg : Set Ω := {a | cst E μ (ω a) x y ≤ s - c * A} with hBg
  have PBg : ENNReal.ofReal p ≤ P Bg := by
    have m1 := map_T_eq hω hE x y
    rw [dxy] at m1
    have hBm : MeasurableSet {t : ℝ | t / μ ≤ s - c * A} :=
      measurableSet_le (measurable_id.div_const μ) measurable_const
    have e0 : P Bg = P {a | cst E μ (ω a) 0 (s : ℂ) ≤ s - c * A} := by
      have := congrArg (fun ν : Measure ℝ => ν {t : ℝ | t / μ ≤ s - c * A}) m1
      rw [Measure.map_apply (Rate.measurable_T hω hE _ _) hBm,
        Measure.map_apply (Rate.measurable_T hω hE _ _) hBm] at this
      exact this
    rw [e0]
    exact hbelow L hrec hsL0
  -- the tube
  set Ls : ℝ := ((Bi * L : ℕ) : ℝ) with hLsd
  have hLs : Ls = Bi * s := by rw [hLsd, Nat.cast_mul]
  have hLs1 : 1 ≤ Ls := by
    rw [hLs]
    exact one_le_mul_of_one_le_of_one_le hBiR s11
  set As : ℝ := Rq q α Ls with hAs
  have hSs : Setting E μ P ω α Ls As := setting_Rq hLs1
  have hAs0 : 0 < As := (rpow_pos_of_pos (one_pos.trans_le hLs1) _).trans_le hSs.rpow_le
  set Q : ℝ := Qs α Ls As s with hQ
  have hQ0 : 0 < Q := Qs_pos (one_pos.trans_le hLs1) hAs0 s0
  have hsLs : s ≤ Ls := by
    rw [hLs]
    exact le_mul_of_one_le_left s0.le hBiR
  have hQhi : Q ≤ Cr * Bi * A := by
    have h1 : Q ≤ As := by
      rw [hQ]
      unfold Qs
      refine mul_le_of_le_one_left hAs0.le (rpow_le_one (div_nonneg s0.le
        (zero_le_one.trans hLs1)) ?_ hα.le)
      rw [div_le_one (one_pos.trans_le hLs1)]
      exact hsLs
    have h2 := hrat s Ls s11 hsLs
    rw [← hAs, ← hA] at h2
    have e1 : Ls / s = Bi := by
      rw [hLs]
      field_simp
    rw [e1] at h2
    have h3 : (Bi : ℝ) ^ (7 / 10 : ℝ) ≤ Bi := by
      have := rpow_le_rpow_of_exponent_le hBiR (show (7 / 10 : ℝ) ≤ 1 by norm_num)
      rwa [rpow_one] at this
    refine h1.trans (h2.trans ?_)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3 hCr.le) hA0.le
  set Wt : ℝ := √(s * Q) with hWt
  have hWt0 : 0 < Wt := sqrt_pos.2 (mul_pos s0 hQ0)
  have hWthi : Wt ≤ cw * W := by
    refine (sqrt_le_left (by positivity)).2 ?_
    have e1 : (cw * W) ^ 2 = s * (Cr * Bi * A) := by
      rw [mul_pow, hcw, sq_sqrt (by positivity), hW, sq_sqrt (mul_pos s0 hA0).le]
      ring
    rw [e1]
    exact mul_le_mul_of_nonneg_left hQhi s0.le
  have hQs : Q ≤ s / 1000000 := by
    rw [le_div_iff₀ (by norm_num)]
    refine (mul_le_mul_of_nonneg_right hQhi (by norm_num)).trans ?_
    linarith
  have hHs : H ≤ s / √(s * Q) := by
    rw [← hWt, le_div_iff₀ hWt0]
    refine (pow_le_pow_iff_left₀ (by positivity) s0.le two_ne_zero).1 ?_
    rw [mul_pow, hWt, sq_sqrt (mul_pos s0 hQ0).le]
    have h1 : H ^ 2 * Q ≤ s := by
      refine (mul_le_mul_of_nonneg_left hQhi (sq_nonneg H)).trans ?_
      linarith
    have := mul_le_mul_of_nonneg_left h1 s0.le
    nlinarith
  have hBs : Bt * s ≤ Ls := by
    rw [hLs]
    exact mul_le_mul_of_nonneg_right hBiB s0.le
  have htb := htube Ω P ω hω Ls As hSs x e he s hs6 hQs hBs H hH0 hHs
  rw [← hQ, ← hWt] at htb
  set Bt' : Set Ω := {a | ∃ z z' : ℂ, dist z x ≤ Wt ∧ dist z' (x + e * (s : ℂ)) ≤ Wt ∧
    (nearest (ω a) z).Subsingleton ∧ (nearest (ω a) z').Subsingleton ∧
    ∃ lp, Connects E (ω a) (nearest (ω a) z) (nearest (ω a) z') lp ∧
      pathLength lp ≤ Rate.T E (ω a) z z' + 1 ∧
      ∃ w ∈ lp, H * Wt < |((starRingEnd ℂ) e * (w - x)).im|} with hBt'
  have htb' : P Bt' ≤ ENNReal.ofReal (p / 4) := htb.trans (ENNReal.ofReal_le_ofReal hHtail)
  -- the shape
  set Bs : ℂ → Set Ω := fun o => ⋃ (k : ℕ) (_ : R0 ≤ (2 : ℝ) ^ k), ⋃ i ∈ sqr (4 ^ k + 4),
    {a | ¬ Low E (ω a) μ 10 (netpt o i) ((2 : ℝ) ^ k)} with hBs'
  have PBs : ∀ o, P (Bs o) ≤ ENNReal.ofReal (p / 8) := by
    intro o
    refine (hunion Ω P (fun k z => {a | ¬ Low E (ω a) μ 10 z ((2 : ℝ) ^ k)})
      (fun k hk z => hlowp _ hk z) R0 R0ρ o).trans (ENNReal.ofReal_le_ofReal ?_)
    exact hsU
  -- occupancy
  set m : ℕ := ⌈5 * μ * s⌉₊ + 5 with hm
  have hmlo : 5 * μ * s + 5 ≤ m := by
    have := Nat.le_ceil (5 * μ * s)
    rw [hm]; push_cast; linarith
  have hmhi : (m : ℝ) ≤ 5 * μ * s + 6 := by
    have := (Nat.ceil_lt_add_one (show 0 ≤ 5 * μ * s by positivity)).le
    rw [hm]; push_cast; linarith
  set Bo : Set Ω := {a | ¬ AllOcc (ω a) x m σ} with hBo
  have PBo : P Bo ≤ ENNReal.ofReal (p / 8) := by
    refine (measure_not_allOcc hω x m (by linarith)).trans (ENNReal.ofReal_le_ofReal ?_)
    refine le_trans ?_ hsO
    have h1 : (2 * m + 1 : ℝ) ≤ 16 * μ * s := by
      have h2 : s ≤ μ * s := le_mul_of_one_le_left s0.le hμ
      have e1 : 5 * μ * s = 5 * (μ * s) := by ring
      have e2 : 16 * μ * s = 16 * (μ * s) := by ring
      linarith
    have h2 : exp (-σ ^ 2) ≤ exp (-(1 / 2560000) * s ^ α) := by
      refine exp_le_exp.2 ?_
      have e : σ ^ 2 = R0 ^ 2 / 10000 := by rw [hσ]; ring
      rw [← hR0sq, e]
      have := sq_nonneg R0
      linarith
    have h3 := pow_le_pow_left₀ (by positivity) h1 2
    have h4 := mul_le_mul h3 (mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ 41 ^ 2 by positivity))
      (by positivity) (by positivity)
    refine h4.trans_eq ?_
    ring
  -- the good event
  set G : Set Ω := {a | Fast E (ω a) μ α x e s ((H * cw + 1) * W) (s - c * A)} with hG
  set Bad : Set Ω := Bt' ∪ Bs x ∪ Bs y ∪ Bo with hBad
  have PBad : P Bad ≤ ENNReal.ofReal (5 * p / 8) := by
    have g4 : (0 : ℝ) ≤ p / 4 := by positivity
    have g8 : (0 : ℝ) ≤ p / 8 := by positivity
    refine (measure_union_le _ _).trans ((add_le_add ((measure_union_le _ _).trans (add_le_add
      ((measure_union_le _ _).trans (add_le_add htb' (PBs x))) (PBs y))) PBo).trans_eq ?_)
    rw [← ENNReal.ofReal_add g4 g8, ← ENNReal.ofReal_add (add_nonneg g4 g8) g8,
      ← ENNReal.ofReal_add (add_nonneg (add_nonneg g4 g8) g8) g8]
    congr 1
    ring
  have main : ∀ᵐ a ∂P, a ∈ Bg → a ∈ G ∪ Bad := by
    filter_upwards [hω.ae_exists_shortest hE, hω.ae_nearest,
      Rate.ae_nearest_unique hω x, Rate.ae_nearest_unique hω y] with a ha hnear ux uy
    intro hg
    by_cases hbad : a ∈ Bad
    · exact Or.inr hbad
    refine Or.inl ?_
    rw [hBad, mem_union, mem_union, mem_union, not_or, not_or, not_or] at hbad
    obtain ⟨⟨⟨gT, gX⟩, gY⟩, gO⟩ := hbad
    have hAll : AllOcc (ω a) x m σ := not_not.1 gO
    have hlow : ∀ o, a ∉ Bs o → ∀ k : ℕ, R0 ≤ (2 : ℝ) ^ k → ∀ i ∈ sqr (4 ^ k + 4),
        Low E (ω a) μ 10 (netpt o i) ((2 : ℝ) ^ k) := by
      intro o ho k hk i hi
      by_contra h
      exact ho (mem_iUnion₂.2 ⟨k, hk, mem_iUnion₂.2 ⟨i, hi, h⟩⟩)
    have hsh := ha ∅ finite_empty (nearest (ω a) x) (nearest (ω a) y) (hnear x).2
      (fun w hw => Or.inl hw.1) (fun w hw => Or.inl hw.1) (hnear x).1 (hnear y).1
    rw [union_empty] at hsh
    obtain ⟨l, hl, hlen⟩ := hsh
    have hT : Rate.T E (ω a) x y = pathLength l := hlen.symm
    have hcst : cst E μ (ω a) x y = pathLength l / μ := by unfold cst; rw [hT]
    have hcost : pathLength l / μ ≤ s - c * A := by
      rw [← hcst]
      exact hg
    have hlen3 : pathLength l ≤ μ * s := by
      rw [div_le_iff₀ hμ0] at hcost
      have : 0 ≤ c * A * μ := mul_nonneg (mul_nonneg hc.le hA0.le) hμ0.le
      have e1 : (s - c * A) * μ = μ * s - c * A * μ := by ring
      linarith
    obtain ⟨u, hu, hhead⟩ := hl.head
    obtain ⟨v, hv, hlast⟩ := hl.last
    have uV : u ∈ ω a := hu.1
    have vV : v ∈ ω a := hv.1
    have hlne : 0 < l.length := by
      rcases l with _ | ⟨z, t⟩
      · simp at hhead
      · simp
    set last : ℕ := l.length - 1 with hlast'
    have hll : last < l.length := by omega
    set vp : ℕ → ℂ := fun k => l.getD k 0 with hvp
    have hv0 : vp 0 = u := by
      rw [List.head?_eq_getElem?] at hhead
      change l.getD 0 0 = u
      rw [List.getD_eq_getElem?_getD, hhead, Option.getD_some]
    have hvl : vp last = v := by
      rw [List.getLast?_eq_getElem?, ← hlast'] at hlast
      change l.getD last 0 = v
      rw [List.getD_eq_getElem?_getD, hlast, Option.getD_some]
    have hmem : ∀ k < l.length, vp k ∈ l := fun k hk => by
      change l.getD k 0 ∈ l
      rw [List.getD_eq_getElem _ _ hk]
      exact List.getElem_mem hk
    -- the ends
    have nearV : ∀ z w : ℂ, w ∈ nearest (ω a) z → dist z x + 4 ≤ m → dist w z ≤ 2 * σ := by
      intro z w hw hz
      obtain ⟨i, hi, hid⟩ := exists_cell (n := m) (w := z) (x := x) (by linarith)
      have occ := hAll i hi
      have mem : z ∈ ball (xc (cellAt x i)) (20 * σ) :=
        mem_ball.2 (lt_of_le_of_lt hid (by linarith))
      obtain ⟨v', hv', e1⟩ := occ z mem
      have d1 := dist_of_idx_eq (by linarith : 0 < σ) e1
      have := hw.2 v' hv'
      rw [dist_comm w z]
      rw [dist_comm v' z] at d1
      linarith
    have hm4 : s + 4 ≤ m := by
      have h1 := mul_le_mul_of_nonneg_right hμ s0.le
      have h2 : 0 ≤ μ * s := by positivity
      linarith
    have du : dist u x ≤ 2 * σ := nearV x u hu (by rw [dist_self]; linarith)
    have dv : dist v y ≤ 2 * σ := nearV y v hv (by rw [dist_comm, dxy]; exact hm4)
    have hσR : σ * 100 = R0 := by rw [hσ]; ring
    have hdx : ∀ z ∈ l, dist z x ≤ 4 * μ * s := by
      intro z hz
      have h1 := dist_le_pathLength_of_mem l u z hhead hz
      have h2 := dist_triangle z u x
      rw [dist_comm u z] at h1
      have h3 := mul_le_mul_of_nonneg_right hμ s0.le
      linarith
    have near_m : ∀ z ∈ l, dist z x + 2 ≤ m := by
      intro z hz
      have := hdx z hz
      have h2 : 0 ≤ μ * s := by positivity
      linarith
    have hedge : ∀ k < last, dist (vp k) (vp (k + 1)) ≤ 8 * σ := by
      intro k hk
      have hk1 : k + 1 < l.length := by omega
      have hadj : E (ω a) (vp k) (vp (k + 1)) := by
        have h := hl.chain.getElem k hk1
        change E (ω a) (l.getD k 0) (l.getD (k + 1) 0)
        rwa [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ hk1]
      have on : On E (ω a) (vp k) (vp (k + 1)) :=
        ⟨_, _, hl.mem _ (hmem k (by omega)), hl.mem _ (hmem (k + 1) hk1), hadj,
          left_mem_segment ℝ _ _, right_mem_segment ℝ _ _⟩
      exact on_step hE σ10 hAll on (near_m _ (hmem k (by omega)))
    -- the route is shortest between its ends
    have nu : nearest (ω a) x = {u} := Set.Subsingleton.eq_singleton_of_mem ux hu
    have nv : nearest (ω a) y = {v} := Set.Subsingleton.eq_singleton_of_mem uy hv
    have hsho : Shortest E (ω a) u v l := by
      refine ⟨by rwa [nu, nv] at hl, fun m' hm' => ?_⟩
      have h1 : routeDist E (ω a) (nearest (ω a) x) (nearest (ω a) y) ≤ pathLength m' := by
        rw [nu, nv]
        exact routeDist_le hm'
      exact hlen.le.trans h1
    -- the two directions
    have duv : s - 4 * σ ≤ dist v u := by
      have := dist_triangle4 x u v y
      rw [dxy, dist_comm x u, dist_comm u v] at this
      linarith
    have R0vu : R0 ≤ dist v u := by linarith
    have dirv : ‖udir (v - u) - e‖ ≤ 1 / 8 := by
      refine (norm_udir_sub_le he s0).trans ?_
      have h1 : ‖v - u - e * (s : ℂ)‖ ≤ 4 * σ := by
        have e1 : v - u - e * (s : ℂ) = (v - y) - (u - x) := by rw [hy]; ring
        rw [e1]
        refine (norm_sub_le _ _).trans ?_
        rw [← dist_eq_norm, ← dist_eq_norm]
        linarith
      rw [div_le_iff₀ s0]
      linarith
    have fwd : ∀ z ∈ l, R0 ≤ dist z u → dist z u / 2 ≤ ((starRingEnd ℂ) e * (z - u)).re := by
      intro z hz hzu
      have h1 := hfree R0 R0R1 (ω a) x u v l uV (by linarith) hsho (hlow x gX) R0vu z hz hzu
      have h2 := norm_sub_le_norm_sub_add_norm_sub (udir (z - u)) (udir (v - u)) e
      rw [dist_eq_norm]
      exact le_re_of_udir he (by linarith)
    have bwd : ∀ z ∈ l, R0 ≤ dist z v → dist z v / 2 ≤ ((starRingEnd ℂ) e * (v - z)).re := by
      intro z hz hzv
      have h1 := hfree R0 R0R1 (ω a) y v u l.reverse vV (by linarith) (hsho.reverse hE)
        (hlow y gY) (by rw [dist_comm]; exact R0vu) z (List.mem_reverse.2 hz) hzv
      have e1 : udir (u - v) = -udir (v - u) := by rw [← udir_neg, neg_sub]
      have e2 : ‖udir (v - z) - e‖ ≤ ‖udir (z - v) - udir (u - v)‖ + ‖udir (v - u) - e‖ := by
        have e3 : udir (v - z) = -udir (z - v) := by rw [← udir_neg, neg_sub]
        have e4 : udir (v - z) - e = (udir (u - v) - udir (z - v)) + (udir (v - u) - e) := by
          rw [e1, e3]; ring
        rw [e4]
        refine (norm_add_le _ _).trans (add_le_add (le_of_eq (norm_sub_rev _ _)) le_rfl)
      have := le_re_of_udir (a := v - z) he (by linarith)
      rwa [← dist_eq_norm, dist_comm] at this
    -- the cut
    classical
    have exv : ∃ k, dist (vp k) v ≤ 2 * R0 := ⟨last, by rw [hvl, dist_self]; linarith⟩
    set β : ℕ := Nat.find exv with hβ
    have hβv : dist (vp β) v ≤ 2 * R0 := Nat.find_spec exv
    have hβl : β ≤ last := Nat.find_min' exv (by rw [hvl, dist_self]; linarith)
    have beforeβ : ∀ k < β, 2 * R0 < dist (vp k) v := fun k hk =>
      not_le.1 (Nat.find_min exv hk)
    set α' : ℕ := Nat.findGreatest (fun k => dist (vp k) u ≤ 2 * R0) β with hα'
    have hαu : dist (vp α') u ≤ 2 * R0 :=
      Nat.findGreatest_spec (P := fun k => dist (vp k) u ≤ 2 * R0) (Nat.zero_le β)
        (by rw [hv0, dist_self]; linarith)
    have hαβ : α' ≤ β := Nat.findGreatest_le β
    have afterα : ∀ k, α' < k → k ≤ β → 2 * R0 < dist (vp k) u := fun k hk hkβ =>
      not_le.1 (Nat.findGreatest_is_greatest hk hkβ)
    have far_uv : ∀ z : ℂ, dist z u ≤ 2 * R0 + 8 * σ → 2 * R0 + 8 * σ < dist z v := by
      intro z hz
      have := dist_triangle v z u
      rw [dist_comm v z] at this
      linarith
    have αβ : α' < β := by
      rcases lt_or_eq_of_le hαβ with h | h
      · exact h
      have := far_uv (vp α') (by linarith)
      rw [h] at this
      linarith
    have hα1 : dist (vp (α' + 1)) u ≤ 2 * R0 + 8 * σ := by
      have h1 := hedge α' (by omega)
      have := dist_triangle (vp (α' + 1)) (vp α') u
      rw [dist_comm (vp (α' + 1)) (vp α')] at this
      linarith
    have hα1β : α' + 1 < β := by
      rcases lt_or_eq_of_le (Nat.succ_le_of_lt αβ) with h | h
      · exact h
      have := far_uv _ hα1
      rw [show α' + 1 = β from h] at this
      linarith
    have hβ1 : dist (vp (β - 1)) v ≤ 2 * R0 + 8 * σ := by
      have h1 := hedge (β - 1) (by omega)
      rw [show β - 1 + 1 = β by omega] at h1
      have := dist_triangle (vp (β - 1)) (vp β) v
      linarith
    set i : ℕ := α' + 1 with hi
    set j : ℕ := β - 1 with hj
    have hij : i ≤ j := by omega
    have hjl : j < l.length := by omega
    set l' : List ℂ := (l.take (j + 1)).drop i with hl'
    have conn' : Connects E (ω a) {vp i} {vp j} l' := sub_connects hl hij hjl
    have short : pathLength l' ≤ pathLength l := by
      have h1 := pathLength_suffix_le ((l.take (j + 1)).take i) l'
      rw [List.take_append_drop] at h1
      exact h1.trans (Cut.pathLength_take_le l (j + 1))
    have inside : ∀ z ∈ l', z ∈ l ∧ 2 * R0 < dist z u ∧ 2 * R0 < dist z v := by
      intro z hz
      obtain ⟨k, hk, e1⟩ := List.mem_iff_getElem.1 hz
      have hk' : i + k ≤ j := by
        rw [hl', List.length_drop, List.length_take] at hk
        omega
      have e2 : z = vp (i + k) := by
        change z = l.getD (i + k) 0
        rw [List.getD_eq_getElem _ _ (by omega), ← e1]
        simp only [hl', List.getElem_drop, List.getElem_take]
      refine ⟨e2 ▸ hmem _ (by omega), ?_, ?_⟩
      · rw [e2]; exact afterα _ (by omega) (by omega)
      · rw [e2]; exact beforeβ _ (by omega)
    -- the sub-route lies deep in the rectangle
    have reim : ∀ w : ℂ, |((starRingEnd ℂ) e * w).re| ≤ ‖w‖ ∧
        |((starRingEnd ℂ) e * w).im| ≤ ‖w‖ := by
      intro w
      have h1 := Complex.abs_re_le_norm ((starRingEnd ℂ) e * w)
      have h2 := Complex.abs_im_le_norm ((starRingEnd ℂ) e * w)
      rw [norm_mul, Complex.norm_conj, he, one_mul] at h1 h2
      exact ⟨h1, h2⟩
    have hee : (starRingEnd ℂ) e * e = 1 := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, he]
      norm_num
    have deep : ∀ z ∈ l', 30 * σ ≤ ((starRingEnd ℂ) e * (z - x)).re ∧
        ((starRingEnd ℂ) e * (z - x)).re ≤ s - 30 * σ ∧
        |((starRingEnd ℂ) e * (z - x)).im| ≤ H * Wt := by
      intro z hz
      obtain ⟨zl, zu, zv⟩ := inside z hz
      have f1 := fwd z zl (by linarith)
      have f2 := bwd z zl (by linarith)
      have r1 := (reim (u - x)).1
      have r2 := (reim (v - y)).1
      rw [← dist_eq_norm] at r1 r2
      have a1 := abs_le.1 (r1.trans du)
      have a2 := abs_le.1 (r2.trans dv)
      have e1 : ((starRingEnd ℂ) e * (z - x)).re = ((starRingEnd ℂ) e * (z - u)).re
          + ((starRingEnd ℂ) e * (u - x)).re := by
        rw [← Complex.add_re, ← mul_add]
        congr 2
        ring
      have e2 : ((starRingEnd ℂ) e * (z - x)).re = s - ((starRingEnd ℂ) e * (v - z)).re
          + ((starRingEnd ℂ) e * (v - y)).re := by
        have e3 : z - x = e * (s : ℂ) - (v - z) + (v - y) := by rw [hy]; ring
        rw [e3, mul_add, mul_sub, ← mul_assoc, hee, one_mul, Complex.add_re, Complex.sub_re,
          Complex.ofReal_re]
      refine ⟨by linarith [a1.1], by linarith [a2.2], ?_⟩
      by_contra h
      refine gT ⟨x, y, by rw [dist_self]; exact hWt0.le, by rw [← hy, dist_self]; exact hWt0.le,
        ux, uy, l, hl, by rw [hT]; linarith, z, zl, not_le.1 h⟩
    have σW : 30 * σ ≤ W := by linarith
    have imB : H * Wt + 30 * σ ≤ (H * cw + 1) * W := by
      have h1 := mul_le_mul_of_nonneg_left hWthi hH0
      have e1 : (H * cw + 1) * W = H * (cw * W) + W := by ring
      linarith
    have mem_rect : ∀ z ∈ l', ∀ w : ℂ, dist w z ≤ 23 * σ →
        w ∈ rect x e s ((H * cw + 1) * W) := by
      intro z hz w hw
      obtain ⟨d1, d2, d3⟩ := deep z hz
      have r := reim (w - z)
      rw [← dist_eq_norm] at r
      have r1 := abs_le.1 (r.1.trans hw)
      have r2 := r.2.trans hw
      have e1 : (starRingEnd ℂ) e * (w - x) = (starRingEnd ℂ) e * (z - x)
          + (starRingEnd ℂ) e * (w - z) := by ring
      refine ⟨?_, ?_⟩
      · rw [e1, Complex.add_re]
        constructor <;> linarith [r1.1, r1.2]
      · rw [e1, Complex.add_im]
        refine (abs_add_le _ _).trans ?_
        linarith
    have zrect : ∀ z ∈ l', z ∈ rect x e s ((H * cw + 1) * W) := fun z hz =>
      mem_rect z hz z (by rw [dist_self]; linarith)
    change Fast E (ω a) μ α x e s ((H * cw + 1) * W) (s - c * A)
    refine ⟨vp i, vp j, l', conn', ?_, ?_, zrect, fun V' hV' => ?_, ?_⟩
    · have := dist_triangle (vp i) u x
      rw [hsR0]
      linarith
    · have := dist_triangle (vp j) v y
      rw [hsR0]
      linarith
    · have inV' : ∀ z ∈ l', z ∈ V' := fun z hz => by
        have : z ∈ ω a ∩ rect x e s ((H * cw + 1) * W) := ⟨conn'.mem z hz, zrect z hz⟩
        rw [← hV'] at this
        exact this.1
      refine ⟨inV', ?_, conn'.head, conn'.last⟩
      refine conn'.chain.imp_of_mem_imp fun z w hz hw hzw => ?_
      have zl := (inside z hz).1
      obtain ⟨t, ht, htd⟩ := exists_cell (n := m) (w := z) (x := x) (near_m z zl)
      refine adj_of_agree hE σ10 (hAll t ht) ?_ hzw (left_mem_segment ℝ z w) htd
      have ballsub : ball (xc (cellAt x t)) (22 * σ) ⊆ rect x e s ((H * cw + 1) * W) := by
        intro w' hw'
        refine mem_rect z hz w' ?_
        have := dist_triangle w' (xc (cellAt x t)) z
        rw [dist_comm (xc (cellAt x t)) z] at this
        linarith [mem_ball.1 hw']
      rw [← inter_eq_right.2 ballsub, ← inter_assoc, ← inter_assoc, hV']
    · exact (div_le_div_of_nonneg_right short hμ0.le).trans hcost
  have total : P Bg ≤ P G + P Bad := by
    refine le_trans (measure_mono_ae ?_) (measure_union_le _ _)
    filter_upwards [main] with a ha
    exact ha
  have h1 := PBg.trans (total.trans (add_le_add le_rfl PBad))
  have fin : P G ≠ ∞ := measure_ne_top _ _
  have h2 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨fin, ENNReal.ofReal_ne_top⟩) h1
  rw [ENNReal.toReal_ofReal hp.le, ENNReal.toReal_add fin ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (by positivity)] at h2
  rw [← ENNReal.ofReal_toReal fin]
  exact ENNReal.ofReal_le_ofReal (by linarith)

end Ch2
end ProximityRoutesKPZ
