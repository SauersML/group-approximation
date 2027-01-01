/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ProximityRoutesKPZ.Ch2.FaceWalk
public import ProximityRoutesKPZ.Ch2.FaceMoment
public import ProximityRoutesKPZ.Ch2.TubeSlack
public import ProximityRoutesKPZ.Ch2.Crossing
public import ProximityRoutesKPZ.Ch2.Every
public import ProximityRoutesKPZ.Ch2.Boxes

/-!
# Chapter 2, Lemma 6.2: flat ends

Let `F` be the smallest cost from `0` across the strip of width `n`, `Q = R(n)` and
`W = √(n Q)`. Then `E |F - n|⁴ ≤ C Q⁴`; along records `P (F ≤ n - c Q) ≥ p`; and for a large
fixed `H` a walk of cost within one of `F` leaves the band `|x₂| ≤ H W` only with probability
`≤ C exp (-c H²) + o(1)`.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Set Metric Filter Real
open ProximityRoutesKPZ.Cells ProximityRoutesKPZ.Cut
open scoped ENNReal Topology

namespace ProximityRoutesKPZ
namespace Ch2

universe u

/-- A slanted line is longer than its shadow. -/
lemma add_sq_div_le_norm {s t : ℝ} (hs : 0 < s) (ht : 0 ≤ t) (ht2 : t ≤ 2 * s) {w : ℂ}
    (hre : w.re = s) (him : t ≤ |w.im|) : s + t ^ 2 / (4 * s) ≤ ‖w‖ := by
  refine (pow_le_pow_iff_left₀ (by positivity) (norm_nonneg w) two_ne_zero).1 ?_
  rw [Complex.sq_norm, Complex.normSq_apply, hre]
  have h1 : t ^ 2 ≤ w.im * w.im := by
    have := pow_le_pow_left₀ ht him 2
    rwa [sq_abs, pow_two w.im] at this
  have h2 : t ^ 2 ≤ 4 * s ^ 2 := by
    have := pow_le_pow_left₀ ht ht2 2
    linarith [show (2 * s) ^ 2 = 4 * s ^ 2 by ring]
  have e : (s + t ^ 2 / (4 * s)) ^ 2 = s ^ 2 + t ^ 2 / 2 + t ^ 2 * t ^ 2 / (16 * s ^ 2) := by
    field_simp
    ring
  have h3 : t ^ 2 * t ^ 2 / (16 * s ^ 2) ≤ t ^ 2 / 2 := by
    rw [div_le_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_left h2 (sq_nonneg t)
    have h4 : 0 ≤ t ^ 2 * s ^ 2 := by positivity
    nlinarith
  rw [e, ← pow_two s]
  linarith

set_option maxHeartbeats 6400000 in
/-- **Lemma 6.2**: flat ends. -/
theorem exists_flat (E : Set ℂ → ℂ → ℂ → Prop) (hE : IsNetworkRule E) (α : ℝ) (hα : 0 < α)
    (hα3 : α ≤ 1 / 3) (μ : ℝ) (hμ : 1 ≤ μ) (K : ℝ) (hK : 1 ≤ K)
    (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (ω : Ω → Set ℂ)
    (hω : IsPoissonProcess P ω)
    (hqo : Tendsto (fun n : ℕ => qdev E μ P ω n / n) atTop (𝓝 0))
    (hr : ∃ Cr : ℝ, 0 < Cr ∧ ∀ s t : ℝ, 1 ≤ s → s ≤ t →
      Rq (fun n : ℕ => qdev E μ P ω n) α t
        ≤ Cr * (t / s) ^ (7 / 10 : ℝ) * Rq (fun n : ℕ => qdev E μ P ω n) α s) :
    ∃ C c p c1 : ℝ, 0 < C ∧ 0 < c ∧ 0 < p ∧ 0 < c1 ∧
      (∃ n0 : ℕ, ∀ n : ℕ, n0 ≤ n →
        ∫⁻ a, ENNReal.ofReal (|toRight ⟨E, ω a, n, μ, K⟩ 0 - n| ^ 4) ∂P
            ≤ ENNReal.ofReal (C * Rq (fun n : ℕ => qdev E μ P ω n) α n ^ 4) ∧
          (IsRecord (fun n : ℕ => qdev E μ P ω n) α n →
            ENNReal.ofReal p ≤ P {a | toRight ⟨E, ω a, n, μ, K⟩ 0
              ≤ n - c1 * Rq (fun n : ℕ => qdev E μ P ω n) α n})) ∧
      ∀ H : ℝ, 80 ≤ H → ∀ ε : ℝ, 0 < ε → ∃ n0 : ℕ, ∀ n : ℕ, n0 ≤ n →
        P {a | ∃ y l, Walk ⟨E, ω a, n, μ, K⟩ 0 y l ∧ y.re = n ∧
              cost ⟨E, ω a, n, μ, K⟩ l ≤ toRight ⟨E, ω a, n, μ, K⟩ 0 + 1 ∧
              ∃ z ∈ l, H * √(n * Rq (fun n : ℕ => qdev E μ P ω n) α n) < |z.im|}
          ≤ ENNReal.ofReal (C * exp (-c * H ^ 2) + ε) := by
  have hμ0 : 0 < μ := one_pos.trans_le hμ
  have K0 : (0 : ℝ) < K := one_pos.trans_le hK
  set q : ℕ → ℝ := fun n => qdev E μ P ω n with hq
  obtain ⟨Cr, hCr, hrat⟩ := hr
  set C1 : ℝ := 10 * μ with hC1
  have hC110 : 10 ≤ C1 := by linarith
  have hC11 : 1 ≤ C1 := by linarith
  -- the estimates of chapter 2
  obtain ⟨Cl, cl, rl, hCl, hcl, hlowp⟩ :=
    exists_low.{u} E hE α hα hα3 μ hμ Ω P ω hω ⟨Cr, hCr, hrat⟩ C1 hC11
  obtain ⟨Cu, ρu, hCu, hρu, hunion⟩ := exists_union_scales.{u} (r0 := rl) hCl hcl
  obtain ⟨R1, hR1, hfree⟩ := exists_free_dirs (E := E) hE (μ := μ) hμ (C1 := C1) hC110
    (show (0 : ℝ) < 1 / 8 by norm_num)
  obtain ⟨cb, pb, Lb, hcb, hpb, hLb, hbelow⟩ :=
    exists_below.{u} E hE α hα hα3 μ hμ Ω P ω hω hqo ⟨Cr, hCr, hrat⟩
  obtain ⟨Ce, ηe, Le, hCe, hηe, hLe, hevery⟩ :=
    exists_every.{u} E hE α hα hα3 μ hμ 1 1 2 zero_le_one one_pos zero_le_two
  obtain ⟨Cb, ηb, Lx, hCb, hηb, hLx, hbox⟩ :=
    exists_box_lower.{u} E hE α hα hα3 μ hμ 1 1 le_rfl zero_le_one
  obtain ⟨ct, Ct, Bt, hct, hCt, hBt, htube⟩ := exists_tube_slack.{u} E hE α hα hα3 μ hμ
  obtain ⟨K2, Cf, cf, n2, hK2, hCf, hcf, hface⟩ :=
    exists_face_moment.{u} E hE μ hμ K hK Ω P ω hω
  set Bi : ℕ := ⌈Bt⌉₊ with hBi
  have hBiB : Bt ≤ Bi := Nat.le_ceil _
  have hBiR : (1 : ℝ) ≤ Bi := hBt.trans hBiB
  set cw : ℝ := √(4 * Cr * Bi) with hcw
  have hcw0 : 0 < cw := sqrt_pos.2 (by positivity)
  -- the weights of the pairs of windows
  set pen : ℤ × ℤ → ℝ := fun p => max (|(p.1 : ℝ)| - 1) 0 / (2 * μ)
    + max (|(p.2 : ℝ)| - 1) 0 ^ 2 / 8 with hpen
  have pens : Summable fun p : ℤ × ℤ => exp (-pen p) := by
    set f : ℤ → ℝ := fun j => exp (-(max (|(j : ℝ)| - 1) 0 / (2 * μ))) with hf
    set g : ℤ → ℝ := fun k => exp (-(max (|(k : ℝ)| - 1) 0 ^ 2 / 8)) with hg
    have sf : Summable f := by
      have κ0 : (0 : ℝ) < 1 / (2 * μ) := by positivity
      refine Summable.of_nonneg_of_le (fun _ => (exp_pos _).le) (fun j => ?_)
        ((summable_exp_abs κ0).mul_left (exp (1 / (2 * μ))))
      rw [← exp_add]
      refine exp_le_exp.2 ?_
      have h1 : |(j : ℝ)| - 1 ≤ max (|(j : ℝ)| - 1) 0 := le_max_left _ _
      have h2 := div_le_div_of_nonneg_right h1 (show 0 ≤ 2 * μ by positivity)
      have e : (|(j : ℝ)| - 1) / (2 * μ) = 1 / (2 * μ) * |(j : ℝ)| - 1 / (2 * μ) := by ring
      linarith
    have sg : Summable g := by
      refine Summable.of_nonneg_of_le (fun _ => (exp_pos _).le) (fun k => ?_)
        ((summable_exp_abs (show (0 : ℝ) < 1 / 8 by norm_num)).mul_left (exp (1 / 4)))
      rw [← exp_add]
      refine exp_le_exp.2 ?_
      have h1 : |(k : ℝ)| - 2 ≤ max (|(k : ℝ)| - 1) 0 ^ 2 := by
        rcases le_total 1 |(k : ℝ)| with h | h
        · rw [max_eq_left (by linarith)]
          nlinarith [sq_nonneg (|(k : ℝ)| - 3 / 2)]
        · have := sq_nonneg (max (|(k : ℝ)| - 1) 0)
          linarith
      linarith
    refine (Summable.mul_of_nonneg sf sg (fun _ => (exp_pos _).le)
      fun _ => (exp_pos _).le).congr fun p => ?_
    simp only [hf, hg, hpen]
    rw [← exp_add, neg_add]
  set S : ℝ := ∑' p : ℤ × ℤ, exp (-pen p) with hS
  have S0 : 0 ≤ S := tsum_nonneg fun _ => (exp_pos _).le
  have pen0 : ∀ p, 0 ≤ pen p := fun p => by
    simp only [hpen]
    positivity
  -- the bad probability
  set δ : ℝ → ℝ := fun s => 41 ^ 2 * (16 * μ * s) ^ 2 * exp (-(1 / 160000) * s ^ α)
    + (2 + (11 * μ * s) ^ 2) * (Cu * exp (-(cl / 2) * (s ^ (α / 2) / 4) ^ (1 / 30 : ℝ)))
    + Cl * exp (-cl * s ^ (1 / 30 : ℝ)) with hδ
  have δ0 : ∀ s : ℝ, 0 ≤ δ s := fun s => by
    simp only [hδ]
    positivity
  have δlim : Tendsto (fun s => s ^ 4 * δ s) atTop (𝓝 0) := by
    have t1 := (tendsto_pow_mul_exp_rpow 6 (show (0 : ℝ) < 1 / 160000 by norm_num) hα).const_mul
      (41 ^ 2 * (16 * μ) ^ 2)
    set c' : ℝ := cl / 2 / 4 ^ (1 / 30 : ℝ) with hc'
    have c'0 : 0 < c' := div_pos (half_pos hcl) (rpow_pos_of_pos (by norm_num) _)
    have hα60 : 0 < α / 60 := by positivity
    have t2 := (tendsto_pow_mul_exp_rpow 4 c'0 hα60).const_mul (2 * Cu)
    have t3 := (tendsto_pow_mul_exp_rpow 6 c'0 hα60).const_mul ((11 * μ) ^ 2 * Cu)
    have t4 := (tendsto_pow_mul_exp_rpow 4 hcl (show (0 : ℝ) < 1 / 30 by norm_num)).const_mul Cl
    have t := ((t1.add t2).add t3).add t4
    simp only [mul_zero, add_zero] at t
    refine t.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with s s0
    have e : -(cl / 2) * (s ^ (α / 2) / 4) ^ (1 / 30 : ℝ) = -c' * s ^ (α / 60) := by
      rw [div_rpow (rpow_nonneg s0 _) (by norm_num), ← rpow_mul s0, hc',
        show α / 2 * (1 / 30) = α / 60 by ring]
      ring
    simp only [hδ]
    rw [e]
    ring
  set c : ℝ := min (1 / 512) (ct / (400 * cw ^ 2)) with hc
  have c0 : 0 < c := lt_min (by norm_num) (div_pos hct (by positivity))
  set Ca : ℝ := 8 * (384 * Ce + (5 * K + 2) ^ 4) + 24 * exp 2 * (1 + Cb * S) + 3 with hCa
  set Cc : ℝ := Cb * S + Ce + Ct * (1 / (2 * c) + 3) + 1 with hCc
  have Ca0 : 0 < Ca := by positivity
  have Cc0 : 0 < Cc := by positivity
  set C : ℝ := max Ca Cc with hC
  -- large widths
  set η1 : ℝ := min (min ηe ηb) (1 / (100000000 * Cr * Bi + 1000000)) with hη1
  have η10 : 0 < η1 := lt_min (lt_min hηe hηb) (by positivity)
  set A0 : ℝ := 4 * (R1 + ρu + 4000) + 16 * K + 40 + 2 * (8 + 5 * K) / cb + μ with hA0
  have main : ∀ᶠ s : ℝ in atTop,
      (1000000 ≤ s ∧ Lb ≤ s ∧ Le ≤ s ∧ Lx ≤ s ∧ rl ≤ s) ∧ A0 ≤ s ^ (α / 2) ∧
      Rq q α s / s ≤ η1 ∧ (2 * s) ^ (9 / 10 : ℝ) ≤ s / 8 ∧
      (256 * K2 ^ 4 + 1) * (s ^ 4 * δ s) ≤ 1 ∧ δ s ≤ pb / 2 ∧
      Cf * exp (-cf * s ^ (1 / 25 : ℝ)) ≤ 1 := by
    have t3 : ∀ᶠ s : ℝ in atTop, Rq q α s / s ≤ η1 :=
      (tendsto_Rq_div (q := q) (α := α) hα.le (by linarith) hqo).eventually_le_const η10
    have t4 : ∀ᶠ s : ℝ in atTop, (2 * s) ^ (9 / 10 : ℝ) ≤ s / 8 := by
      filter_upwards [(tendsto_rpow_atTop (show (0 : ℝ) < 1 / 10 by norm_num)).eventually_ge_atTop
        16, eventually_gt_atTop (0 : ℝ)] with s h1 s0
      have e : s ^ (1 / 10 : ℝ) * s ^ (9 / 10 : ℝ) = s := by
        rw [← rpow_add s0]; norm_num
      have h2 : (2 : ℝ) ^ (9 / 10 : ℝ) ≤ 2 := by
        have := rpow_le_rpow_of_exponent_le one_le_two (show (9 / 10 : ℝ) ≤ 1 by norm_num)
        rwa [rpow_one] at this
      have h3 := mul_le_mul_of_nonneg_right h1 (rpow_nonneg s0.le (9 / 10))
      rw [e] at h3
      rw [mul_rpow zero_le_two s0.le]
      have := mul_le_mul_of_nonneg_right h2 (rpow_nonneg s0.le (9 / 10))
      linarith
    have t5 : ∀ᶠ s : ℝ in atTop, (256 * K2 ^ 4 + 1) * (s ^ 4 * δ s) ≤ 1 := by
      have := δlim.const_mul (256 * K2 ^ 4 + 1)
      rw [mul_zero] at this
      exact this.eventually_le_const one_pos
    have t6 : ∀ᶠ s : ℝ in atTop, δ s ≤ pb / 2 := by
      filter_upwards [δlim.eventually_le_const (half_pos hpb), eventually_ge_atTop (1 : ℝ)]
        with s h1 h2
      exact (le_mul_of_one_le_left (δ0 s) (one_le_pow₀ h2)).trans h1
    have t7 : ∀ᶠ s : ℝ in atTop, Cf * exp (-cf * s ^ (1 / 25 : ℝ)) ≤ 1 := by
      have := (tendsto_pow_mul_exp_rpow 0 hcf (show (0 : ℝ) < 1 / 25 by norm_num)).const_mul Cf
      simp only [pow_zero, one_mul, mul_zero] at this
      exact this.eventually_le_const one_pos
    filter_upwards [eventually_ge_atTop (1000000 : ℝ), eventually_ge_atTop Lb,
      eventually_ge_atTop Le, eventually_ge_atTop Lx, eventually_ge_atTop rl,
      (tendsto_rpow_atTop (half_pos hα)).eventually_ge_atTop A0, t3, t4, t5, t6, t7]
      with s a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11
    exact ⟨⟨a1, a2, a3, a4, a5⟩, a6, a7, a8, a9, a10, a11⟩
  -- everything for one width
  have one : ∀ n : ℕ, n2 ≤ n →
      ((1000000 ≤ (n : ℝ) ∧ Lb ≤ n ∧ Le ≤ n ∧ Lx ≤ n ∧ rl ≤ n) ∧ A0 ≤ (n : ℝ) ^ (α / 2) ∧
        Rq q α n / n ≤ η1 ∧ (2 * (n : ℝ)) ^ (9 / 10 : ℝ) ≤ n / 8 ∧
        (256 * K2 ^ 4 + 1) * ((n : ℝ) ^ 4 * δ n) ≤ 1 ∧ δ n ≤ pb / 2 ∧
        Cf * exp (-cf * (n : ℝ) ^ (1 / 25 : ℝ)) ≤ 1) →
      (∫⁻ a, ENNReal.ofReal (|toRight ⟨E, ω a, n, μ, K⟩ 0 - n| ^ 4) ∂P
            ≤ ENNReal.ofReal (C * Rq q α n ^ 4) ∧
          (IsRecord q α n → ENNReal.ofReal (pb / 2) ≤ P {a | toRight ⟨E, ω a, n, μ, K⟩ 0
              ≤ n - cb / 2 * Rq q α n})) ∧
        ∀ H : ℝ, 80 ≤ H → Rq q α n / n ≤ (1 / (1000 * (1 + μ) * (H ^ 2 + 100))) ^ 2 →
          P {a | ∃ y l, Walk ⟨E, ω a, n, μ, K⟩ 0 y l ∧ y.re = n ∧
              cost ⟨E, ω a, n, μ, K⟩ l ≤ toRight ⟨E, ω a, n, μ, K⟩ 0 + 1 ∧
              ∃ z ∈ l, H * √(n * Rq q α n) < |z.im|}
            ≤ ENNReal.ofReal (C * exp (-c * H ^ 2) + δ n) := by
    intro n hn2 ⟨⟨hs6, hsb, hse, hsx, hsl⟩, haA, hθ, h910, hbad1, hbadp, hbadf⟩
    set s : ℝ := (n : ℝ) with hs
    have s0 : 0 < s := by linarith
    have s11 : 1 ≤ s := by linarith
    have nn : 1 ≤ n := by
      exact_mod_cast (show (1 : ℝ) ≤ (n : ℝ) from s11)
    have hval : ∀ V : Set ℂ, Valid ⟨E, V, n, μ, K⟩ := fun _ => ⟨hμ, hK, Nat.cast_nonneg _⟩
    set Q : ℝ := Rq q α s with hQ
    have hSs : Setting E μ P ω α s Q := setting_Rq s11
    set a : ℝ := s ^ (α / 2) with ha
    have cb0 : 0 ≤ 2 * (8 + 5 * K) / cb := by positivity
    have a16 : 16000 ≤ a := by
      rw [hA0] at haA
      linarith
    have aρ : 4 * ρu ≤ a := by
      rw [hA0] at haA
      linarith
    have aR : 4 * R1 ≤ a := by
      rw [hA0] at haA
      linarith
    have aK : 16 * K + 40 ≤ a := by
      rw [hA0] at haA
      linarith
    have aμ : μ ≤ a := by
      rw [hA0] at haA
      linarith
    have acb : 2 * (8 + 5 * K) / cb ≤ a := by
      rw [hA0] at haA
      linarith
    have a0 : 0 < a := by linarith
    have a2 : a ^ 2 = s ^ α := by
      rw [ha, ← rpow_natCast, ← rpow_mul s0.le]
      congr 1
      push_cast
      ring
    have aQ : a ^ 2 ≤ Q := a2 ▸ hSs.rpow_le
    have aa : a ≤ a ^ 2 := by
      rw [pow_two]
      exact le_mul_of_one_le_left a0.le (by linarith)
    have aQ' : a ≤ Q := aa.trans aQ
    have Q1 : 1 ≤ Q := by linarith
    have Q0 : 0 < Q := by linarith
    have Qs1 : Q ≤ η1 * s := by rwa [div_le_iff₀ s0] at hθ
    have Qηe : Q ≤ ηe * s :=
      Qs1.trans (mul_le_mul_of_nonneg_right ((min_le_left _ _).trans (min_le_left _ _)) s0.le)
    have Qηb : Q ≤ ηb * s :=
      Qs1.trans (mul_le_mul_of_nonneg_right ((min_le_left _ _).trans (min_le_right _ _)) s0.le)
    have QB : (100000000 * Cr * Bi + 1000000) * Q ≤ s := by
      have h1 := Qs1.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) s0.le)
      rw [one_div_mul_eq_div, le_div_iff₀ (by positivity)] at h1
      linarith
    have CB0 : 0 ≤ 100000000 * Cr * Bi * Q := by positivity
    have Qsmall : 1000000 * Q ≤ s := by
      rw [add_mul] at QB
      linarith
    set W : ℝ := √(s * Q) with hW
    have W2 : W ^ 2 = s * Q := sq_sqrt (mul_pos s0 Q0).le
    have W0 : 0 < W := sqrt_pos.2 (mul_pos s0 Q0)
    have QW : Q ≤ W := by
      refine (pow_le_pow_iff_left₀ Q0.le W0.le two_ne_zero).1 ?_
      rw [W2, pow_two]
      exact mul_le_mul_of_nonneg_right (by linarith) Q0.le
    have aW : a ≤ W := aQ'.trans QW
    have Ws : 1000 * W ≤ s := by
      refine (pow_le_pow_iff_left₀ (by positivity) s0.le two_ne_zero).1 ?_
      rw [mul_pow, W2]
      have := mul_le_mul_of_nonneg_left Qsmall s0.le
      nlinarith
    set σ : ℝ := a / 400 with hσ
    have σ10 : 10 ≤ σ := by rw [hσ]; linarith
    set R0 : ℝ := a / 4 with hR0
    have R0R1 : R1 ≤ R0 := by rw [hR0]; linarith
    have R0ρ : ρu ≤ R0 := by rw [hR0]; linarith
    set m : ℕ := ⌈5 * μ * s⌉₊ + 5 with hm
    have μs : s ≤ μ * s := le_mul_of_one_le_left s0.le hμ
    have hmlo : 5 * μ * s + 5 ≤ m := by
      have := Nat.le_ceil (5 * μ * s)
      rw [hm]; push_cast; linarith
    have hmhi : (m : ℝ) ≤ 5 * μ * s + 6 := by
      have := (Nat.ceil_lt_add_one (show 0 ≤ 5 * μ * s by positivity)).le
      rw [hm]; push_cast; linarith
    set N : ℕ := ⌈4 * μ * s⌉₊ with hN
    have hNlo : 4 * μ * s ≤ N := Nat.le_ceil _
    have hNhi : (N : ℝ) ≤ 4 * μ * s + 1 :=
      (Nat.ceil_lt_add_one (show 0 ≤ 4 * μ * s by positivity)).le
    set x : ℂ := ((-a : ℝ) : ℂ) with hx
    set y : ℂ := ((s + a : ℝ) : ℂ) with hy
    set l0 : ℝ := s + 2 * a with hl0
    have xy : x + 1 * (l0 : ℂ) = y := by
      rw [hx, hy, hl0]; push_cast; ring
    have as : 1000 * a ≤ s := by linarith
    obtain ⟨kz, kz1, kz2⟩ := exists_dyadic s11
    -- the bad events
    set Bs : ℂ → Set Ω := fun o => ⋃ (k : ℕ) (_ : R0 ≤ (2 : ℝ) ^ k), ⋃ i ∈ sqr (4 ^ k + 4),
      {w | ¬ Low E (ω w) μ C1 (netpt o i) ((2 : ℝ) ^ k)} with hBs
    set Bo : Set Ω := {w | ¬ AllOcc (ω w) 0 m σ} with hBo
    set BL : Set Ω := {w | ¬ Low E (ω w) μ C1 0 ((2 : ℝ) ^ kz)} with hBL
    set Bg : Set Ω := ⋃ g ∈ sqr N, Bs (netpt 0 g) with hBg
    set Bad : Set Ω := Bo ∪ Bs x ∪ Bs y ∪ Bg ∪ BL with hBad
    have PBad : P Bad ≤ ENNReal.ofReal (δ s) := by
      set e2 : ℝ := Cu * exp (-(cl / 2) * (s ^ (α / 2) / 4) ^ (1 / 30 : ℝ)) with he2
      have e20 : 0 ≤ e2 := mul_nonneg hCu.le (exp_pos _).le
      have PBs : ∀ o, P (Bs o) ≤ ENNReal.ofReal e2 := fun o =>
        hunion Ω P (fun k z => {w | ¬ Low E (ω w) μ C1 z ((2 : ℝ) ^ k)})
          (fun k hk z => hlowp _ hk z) R0 R0ρ o
      set e1 : ℝ := 41 ^ 2 * (16 * μ * s) ^ 2 * exp (-(1 / 160000) * s ^ α) with he1
      have e10 : 0 ≤ e1 := by positivity
      have PBo : P Bo ≤ ENNReal.ofReal e1 := by
        refine (measure_not_allOcc hω 0 m (by linarith)).trans (ENNReal.ofReal_le_ofReal ?_)
        have h1 : (2 * m + 1 : ℝ) ≤ 16 * μ * s := by
          have e1 : 5 * μ * s = 5 * (μ * s) := by ring
          have e2 : 16 * μ * s = 16 * (μ * s) := by ring
          linarith
        have h2 : exp (-σ ^ 2) = exp (-(1 / 160000) * s ^ α) := by
          rw [← a2, hσ]
          congr 1
          ring
        have h3 := pow_le_pow_left₀ (by positivity) h1 2
        rw [h2, he1]
        refine (mul_le_mul_of_nonneg_right h3 (by positivity)).trans_eq ?_
        ring
      set e3 : ℝ := Cl * exp (-cl * s ^ (1 / 30 : ℝ)) with he3
      have e30 : 0 ≤ e3 := mul_nonneg hCl.le (exp_pos _).le
      have PBL : P BL ≤ ENNReal.ofReal e3 := by
        refine (hlowp _ (hsl.trans kz1) 0).trans (ENNReal.ofReal_le_ofReal ?_)
        refine mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) hCl.le
        rw [neg_mul, neg_mul]
        exact neg_le_neg (mul_le_mul_of_nonneg_left (rpow_le_rpow s0.le kz1 (by norm_num)) hcl.le)
      have PBg : P Bg ≤ ENNReal.ofReal ((11 * μ * s) ^ 2 * e2) := by
        refine (measure_biUnion_finset_le _ _).trans ((Finset.sum_le_card_nsmul _ _ _
          fun g _ => PBs (netpt 0 g)).trans ?_)
        rw [nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ e20)
        rw [card_sqr]
        push_cast
        refine pow_le_pow_left₀ (by positivity) ?_ 2
        have e1 : 4 * μ * s = 4 * (μ * s) := by ring
        have e2 : 11 * μ * s = 11 * (μ * s) := by ring
        linarith
      have g1 : 0 ≤ (11 * μ * s) ^ 2 * e2 := mul_nonneg (sq_nonneg _) e20
      refine (measure_union_le _ _).trans ((add_le_add ((measure_union_le _ _).trans (add_le_add
        ((measure_union_le _ _).trans (add_le_add ((measure_union_le _ _).trans
          (add_le_add PBo (PBs x))) (PBs y))) PBg)) PBL).trans_eq ?_)
      rw [← ENNReal.ofReal_add e10 e20, ← ENNReal.ofReal_add (add_nonneg e10 e20) e20,
        ← ENNReal.ofReal_add (add_nonneg (add_nonneg e10 e20) e20) g1,
        ← ENNReal.ofReal_add (add_nonneg (add_nonneg (add_nonneg e10 e20) e20) g1) e30]
      congr 1
      simp only [hδ, he1, he2, he3]
      ring
    -- the windows
    have boxes : ∀ p : ℤ × ℤ, ∃ Z : Ω → ℝ, AEMeasurable Z P ∧
        (∫⁻ w, ENNReal.ofReal (exp (Z w / Q)) ∂P ≤ ENNReal.ofReal Cb) ∧
        ∀ᵐ w ∂P, |(p.2 : ℝ)| * W ≤ 17 / 10 * s → ∀ u v : ℂ,
          dist u (⟨0, p.1 * W⟩ : ℂ) ≤ W → dist v (⟨s, (p.1 + p.2) * W⟩ : ℂ) ≤ W →
            (nearest (ω w) u).Subsingleton → (nearest (ω w) v).Subsingleton →
              dist u v - cst E μ (ω w) u v ≤ Z w := by
      intro p
      by_cases hp : |(p.2 : ℝ)| * W ≤ 17 / 10 * s
      swap
      · refine ⟨fun _ => 0, aemeasurable_const, ?_, ae_of_all _ fun w h => (hp h).elim⟩
        simp only [zero_div, exp_zero, lintegral_const, measure_univ, mul_one]
        refine ENNReal.ofReal_le_ofReal ?_
        have h1 := hbox Ω P ω hω s Q hSs hsx Qηb 0 (s : ℂ)
          (by rw [dist_zero_left, Complex.norm_real, norm_of_nonneg s0.le])
          (by rw [dist_zero_left, Complex.norm_real, norm_of_nonneg s0.le]; linarith)
        obtain ⟨Z, -, Z0, hZ, -⟩ := h1
        have h2 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal Cb := by
          refine le_trans ?_ hZ
          have : ∀ w, (1 : ℝ≥0∞) ≤ ENNReal.ofReal (exp (1 * Z w / Q)) := fun w => by
            refine ENNReal.one_le_ofReal.2 (one_le_exp ?_)
            exact div_nonneg (mul_nonneg zero_le_one (Z0 w)) Q0.le
          refine le_trans ?_ (lintegral_mono this)
          rw [lintegral_const, measure_univ, mul_one]
        exact ENNReal.one_le_ofReal.1 h2
      set x0 : ℂ := ⟨0, p.1 * W⟩ with hx0
      set y0 : ℂ := ⟨s, (p.1 + p.2) * W⟩ with hy0
      have d0 : dist x0 y0 = ‖(⟨s, p.2 * W⟩ : ℂ)‖ := by
        rw [dist_comm, dist_eq_norm]
        congr 1
        apply Complex.ext
        · simp [hx0, hy0]
        · simp only [hx0, hy0, Complex.sub_im]; ring
      have dlo : s ≤ dist x0 y0 := by
        rw [d0]
        exact (le_abs_self s).trans (Complex.abs_re_le_norm (⟨s, p.2 * W⟩ : ℂ))
      have dhi : dist x0 y0 ≤ 2 * s := by
        rw [d0]
        refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
        rw [Complex.sq_norm, Complex.normSq_apply]
        change s * s + p.2 * W * (p.2 * W) ≤ (2 * s) ^ 2
        have h1 : |(p.2 : ℝ) * W| ≤ 17 / 10 * s := by rwa [abs_mul, abs_of_pos W0]
        have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
        rw [sq_abs] at h2
        nlinarith
      obtain ⟨Z, Zm, -, hZ, hae⟩ := hbox Ω P ω hω s Q hSs hsx Qηb x0 y0 dlo dhi
      refine ⟨Z, Zm, ?_, ?_⟩
      · simpa only [one_mul] using hZ
      · filter_upwards [hae] with w hw _ u v du dv
        rw [one_mul] at hw
        exact hw u v du dv
    choose Z Zm Zint Zae using boxes
    set M : Ω → ℝ≥0∞ := fun w => ∑' p : ℤ × ℤ, ENNReal.ofReal (exp (Z p w / Q - pen p)) with hM
    have termm : ∀ p : ℤ × ℤ,
        AEMeasurable (fun w => ENNReal.ofReal (exp (Z p w / Q - pen p))) P := fun p =>
      (((Zm p).div_const Q).sub_const (pen p)).exp.ennreal_ofReal
    have Mm : AEMeasurable M P := by
      refine ⟨fun w => ∑' p : ℤ × ℤ, (termm p).mk _ w,
        Measurable.ennreal_tsum fun p => (termm p).measurable_mk, ?_⟩
      filter_upwards [ae_all_iff.2 fun p => (termm p).ae_eq_mk] with w hw
      exact tsum_congr hw
    have Mint : ∫⁻ w, M w ∂P ≤ ENNReal.ofReal (Cb * S) := by
      rw [hM, lintegral_tsum termm]
      have term : ∀ p : ℤ × ℤ, ∫⁻ w, ENNReal.ofReal (exp (Z p w / Q - pen p)) ∂P
          ≤ ENNReal.ofReal (Cb * exp (-pen p)) := by
        intro p
        have e : ∀ w, ENNReal.ofReal (exp (Z p w / Q - pen p))
            = ENNReal.ofReal (exp (-pen p)) * ENNReal.ofReal (exp (Z p w / Q)) := fun w => by
          rw [← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add, neg_add_eq_sub]
        rw [lintegral_congr e, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine (mul_le_mul le_rfl (Zint p) bot_le bot_le).trans (le_of_eq ?_)
        rw [← ENNReal.ofReal_mul (exp_pos _).le, mul_comm]
      refine (ENNReal.tsum_le_tsum term).trans (le_of_eq ?_)
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun p => mul_nonneg hCb.le (exp_pos _).le)
        (pens.mul_left Cb), tsum_mul_left]
    have Gt : ∀ (w : Ω) (t : ℝ), M w ≤ ENNReal.ofReal (exp t) →
        ∀ p, Z p w / Q - pen p ≤ t := by
      intro w t h p
      have h1 : ENNReal.ofReal (exp (Z p w / Q - pen p)) ≤ M w :=
        ENNReal.le_tsum (f := fun r => ENNReal.ofReal (exp (Z r w / Q - pen r))) p
      have h2 := h1.trans h
      rw [ENNReal.ofReal_le_ofReal_iff (exp_pos _).le, exp_le_exp] at h2
      exact h2
    -- the typical facts
    have typ : ∀ᵐ w ∂P, GeneralPosition (ω w) ∧
        (∀ z : ℂ, (nearest (ω w) z).Nonempty ∧ (nearest (ω w) z).Finite) ∧
        (∀ z z' : ℂ, ∃ l, Connects E (ω w) (nearest (ω w) z) (nearest (ω w) z') l ∧
          pathLength l = routeDist E (ω w) (nearest (ω w) z) (nearest (ω w) z')) ∧
        (nearest (ω w) x).Subsingleton ∧ (nearest (ω w) y).Subsingleton ∧
        (nearest (ω w) (0 : ℂ)).Subsingleton ∧ (nearest (ω w) (s : ℂ)).Subsingleton ∧
        (∀ z1 z2 z3 : ℂ, (nearest (ω w) z2).Subsingleton →
          Rate.T E (ω w) z1 z3 ≤ Rate.T E (ω w) z1 z2 + Rate.T E (ω w) z2 z3) ∧
        Connected ⟨E, ω w, n, μ, K⟩ ∧
        (∀ p : ℤ × ℤ, |(p.2 : ℝ)| * W ≤ 17 / 10 * s → ∀ u v : ℂ,
          dist u (⟨0, p.1 * W⟩ : ℂ) ≤ W → dist v (⟨s, (p.1 + p.2) * W⟩ : ℂ) ≤ W →
            (nearest (ω w) u).Subsingleton → (nearest (ω w) v).Subsingleton →
              dist u v - cst E μ (ω w) u v ≤ Z p w) := by
      filter_upwards [hω.ae_generalPosition, hω.ae_nearest, hω.ae_exists_shortest hE,
        Rate.ae_nearest_unique hω x, Rate.ae_nearest_unique hω y,
        Rate.ae_nearest_unique hω (0 : ℂ), Rate.ae_nearest_unique hω (s : ℂ),
        Rate.ae_triangle_sub hω hE, ae_connected hω hE (hval ∅), ae_all_iff.2 Zae]
        with w gp near sh ux uy u0 us tri con zz
      refine ⟨gp, near, fun z z' => ?_, ux, uy, u0, us, tri, con, zz⟩
      have := sh ∅ finite_empty (nearest (ω w) z) (nearest (ω w) z') (near z).2
        (fun v hv => Or.inl hv.1) (fun v hv => Or.inl hv.1) (near z).1 (near z').1
      rwa [union_empty] at this
    -- a vertex near a point
    have nearV : ∀ w : Ω, AllOcc (ω w) 0 m σ → ∀ z v : ℂ, v ∈ nearest (ω w) z →
        dist z 0 + 4 ≤ m → dist v z ≤ 2 * σ := by
      intro w hAll z v hv hz
      obtain ⟨i, hi, hid⟩ := exists_cell (n := m) (w := z) (x := 0) (by linarith)
      have mem : z ∈ ball (xc (cellAt 0 i)) (20 * σ) :=
        mem_ball.2 (lt_of_le_of_lt hid (by linarith))
      obtain ⟨v', hv', e1⟩ := hAll i hi z mem
      have d1 := dist_of_idx_eq (by linarith : 0 < σ) e1
      have := hv.2 v' hv'
      rw [dist_comm v z]
      rw [dist_comm v' z] at d1
      linarith
    have cst_eq : ∀ (w : Ω), ∀ u ∈ ω w, ∀ v ∈ ω w,
        cst E μ (ω w) u v = routeDist E (ω w) {u} {v} / μ := by
      intro w u hu v hv
      change routeDist E (ω w) (nearest (ω w) u) (nearest (ω w) v) / μ = _
      rw [nearest_self hu, nearest_self hv]
    -- short routes near a centre
    have small : ∀ (w : Ω) (o : ℂ), w ∉ Bs o → ∀ u ∈ ω w, ∀ v ∈ ω w, dist u o ≤ 2 * a →
        dist v o ≤ 2 * a → cst E μ (ω w) u v ≤ dist u v + 2 * a := by
      intro w o ho u hu v hv du dv
      obtain ⟨k, k1, k2⟩ := exists_dyadic (show 1 ≤ a by linarith)
      have kR : R0 ≤ (2 : ℝ) ^ k := by
        refine le_trans ?_ k1
        rw [hR0]; linarith
      have low : Low E (ω w) μ C1 o ((2 : ℝ) ^ k) := by
        by_contra h
        refine ho (mem_iUnion₂.2 ⟨k, kR, mem_iUnion₂.2 ⟨(0, 0), zero_mem_sqr _, ?_⟩⟩)
        change ¬ Low E (ω w) μ C1 (netpt o (0, 0)) ((2 : ℝ) ^ k)
        rwa [netpt_zero]
      have far : 2 * a ≤ 2 * C1 * (2 : ℝ) ^ k := by
        have h1 := mul_le_mul hC11 k1 a0.le (by linarith)
        have e : 2 * C1 * (2 : ℝ) ^ k = 2 * (C1 * 2 ^ k) := by ring
        linarith
      have h1 := (abs_le.1 (low.shape u hu v hv (du.trans far) (dv.trans far))).2
      have h2 : ((2 : ℝ) ^ k) ^ (9 / 10 : ℝ) ≤ 2 * a := by
        have := rpow_le_rpow_of_exponent_le (one_le_pow₀ one_le_two : (1 : ℝ) ≤ 2 ^ k)
          (show (9 / 10 : ℝ) ≤ 1 by norm_num)
        rw [rpow_one] at this
        exact this.trans k2
      linarith
    -- shape at the scale of the width
    have big : ∀ w : Ω, w ∉ BL → ∀ u ∈ ω w, ∀ v ∈ ω w, dist u 0 ≤ 4 * μ * s →
        dist v 0 ≤ 4 * μ * s → |cst E μ (ω w) u v - dist u v| ≤ s / 8 := by
      intro w hw u hu v hv du dv
      have low : Low E (ω w) μ C1 0 ((2 : ℝ) ^ kz) := not_not.1 hw
      have far : 4 * μ * s ≤ 2 * C1 * (2 : ℝ) ^ kz := by
        have h1 := mul_le_mul_of_nonneg_left kz1 (show 0 ≤ 2 * C1 by positivity)
        refine le_trans ?_ h1
        have e : 2 * C1 * s = 20 * (μ * s) := by rw [hC1]; ring
        have e2 : 4 * μ * s = 4 * (μ * s) := by ring
        have : 0 ≤ μ * s := by positivity
        linarith
      refine (low.shape u hu v hv (du.trans far) (dv.trans far)).trans (le_trans ?_ h910)
      exact rpow_le_rpow (by positivity) kz2 (by norm_num)
    have hlow : ∀ (w : Ω) (o : ℂ), w ∉ Bs o → ∀ k : ℕ, R0 ≤ (2 : ℝ) ^ k →
        ∀ i ∈ sqr (4 ^ k + 4), Low E (ω w) μ C1 (netpt o i) ((2 : ℝ) ^ k) := by
      intro w o ho k hk i hi
      by_contra h
      exact ho (mem_iUnion₂.2 ⟨k, hk, mem_iUnion₂.2 ⟨i, hi, h⟩⟩)
    have adjOn : ∀ (w : Ω) (l : List ℂ), (∀ v ∈ l, v ∈ ω w) → l.IsChain (E (ω w)) →
        l.IsChain (On E (ω w)) := by
      intro w l mem ch
      refine ch.imp_of_mem_imp fun p p' hp hp' h => ?_
      exact ⟨p, p', mem p hp, mem p' hp', h, left_mem_segment ℝ _ _, right_mem_segment ℝ _ _⟩
    -- the upper side
    have upper : ∀ᵐ w ∂P, w ∉ Bad →
        toRight ⟨E, ω w, n, μ, K⟩ 0 ≤ cst E μ (ω w) x y + 5 * K * a := by
      filter_upwards [typ] with w ⟨gp, near, sh, ux, uy, u0, us, tri, con, zz⟩ hw
      rw [hBad, mem_union, mem_union, mem_union, mem_union, not_or, not_or, not_or, not_or] at hw
      obtain ⟨⟨⟨⟨gO, gX⟩, gY⟩, gG⟩, gL⟩ := hw
      have hAll : AllOcc (ω w) 0 m σ := not_not.1 gO
      obtain ⟨l, hl, hlen⟩ := sh x y
      obtain ⟨u, hu, hhead⟩ := hl.head
      obtain ⟨v, hv, hlast⟩ := hl.last
      have uV : u ∈ ω w := hu.1
      have vV : v ∈ ω w := hv.1
      have nx : dist x 0 = a := by
        rw [hx, dist_zero_right, Complex.norm_real, norm_neg, norm_of_nonneg a0.le]
      have ny : dist y 0 = s + a := by
        rw [hy, dist_zero_right, Complex.norm_real, norm_of_nonneg (by positivity)]
      have du : dist u x ≤ 2 * σ := nearV w hAll x u hu (by rw [nx]; linarith)
      have dv : dist v y ≤ 2 * σ := nearV w hAll y v hv (by rw [ny]; linarith)
      have nu : nearest (ω w) x = {u} := Set.Subsingleton.eq_singleton_of_mem ux hu
      have nv : nearest (ω w) y = {v} := Set.Subsingleton.eq_singleton_of_mem uy hv
      have hT : cst E μ (ω w) x y = pathLength l / μ := by
        unfold cst Rate.T
        rw [hlen]
      have hsho : Shortest E (ω w) u v l := by
        refine ⟨by rwa [nu, nv] at hl, fun m' hm' => ?_⟩
        rw [hlen, nu, nv]
        exact routeDist_le hm'
      have du0 : dist u 0 ≤ a + 2 * σ := by
        have := dist_triangle u x 0
        linarith
      have dv0 : dist v 0 ≤ s + a + 2 * σ := by
        have := dist_triangle v y 0
        linarith
      have far4 : s + a + 2 * σ ≤ 4 * μ * s := by
        have e : 4 * μ * s = 4 * (μ * s) := by ring
        rw [hσ]; linarith
      have duv : dist v u ≤ s + 2 * a + 4 * σ := by
        have h1 := dist_triangle4 v y x u
        rw [dist_comm x u] at h1
        have h2 : dist y x = s + 2 * a := by
          rw [hy, hx, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real,
            norm_of_nonneg (by linarith)]
          ring
        linarith
      have duv' : s - 4 * σ ≤ dist v u := by
        have h1 := dist_triangle4 y v u x
        have h2 : dist y x = s + 2 * a := by
          rw [hy, hx, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real,
            norm_of_nonneg (by linarith)]
          ring
        rw [dist_comm y v] at h1
        linarith
      have len2 : pathLength l ≤ 5 / 4 * (μ * s) := by
        have h1 := (abs_le.1 (big w gL u uV v vV (by linarith) (by linarith))).2
        have nu' : nearest (ω w) u = {u} := nearest_self uV
        have h2 : cst E μ (ω w) u v = pathLength l / μ := by
          rw [cst_eq w u uV v vV, hlen, nu, nv]
        rw [h2, dist_comm u v] at h1
        have h3 : pathLength l / μ ≤ 5 / 4 * s := by rw [hσ] at duv; linarith
        rw [div_le_iff₀ hμ0] at h3
        linarith
      have nearl : ∀ z ∈ l, dist z 0 + 2 ≤ m := by
        intro z hz
        have h1 := dist_le_pathLength_of_mem l u z hhead hz
        have h2 := dist_triangle z u 0
        rw [dist_comm u z] at h1
        have e : 5 * μ * s = 5 * (μ * s) := by ring
        rw [hσ] at du0
        linarith
      have R0vu : R0 ≤ dist v u := by
        rw [hR0]; rw [hσ] at duv'; linarith
      have dirv : ‖udir (v - u) - 1‖ ≤ 1 / 8 := by
        refine (norm_udir_sub_le (e := 1) norm_one s0).trans ?_
        have h1 : ‖v - u - 1 * (s : ℂ)‖ ≤ 2 * a + 4 * σ := by
          have e1 : v - u - 1 * (s : ℂ) = (v - y) - (u - x) + ((2 * a : ℝ) : ℂ) := by
            rw [hx, hy]; push_cast; ring
          rw [e1]
          refine (norm_add_le _ _).trans ?_
          have h2 := norm_sub_le (v - y) (u - x)
          rw [← dist_eq_norm v y, ← dist_eq_norm u x] at h2
          rw [Complex.norm_real, norm_of_nonneg (by positivity)]
          linarith
        rw [div_le_iff₀ s0]
        rw [hσ] at h1
        linarith
      have fwd : ∀ z ∈ l, R0 ≤ dist z u → dist z u / 2 ≤ (z - u).re := by
        intro z hz hzu
        have h1 := hfree R0 R0R1 (ω w) x u v l uV (by rw [hR0]; rw [hσ] at du; linarith) hsho
          (hlow w x gX) R0vu z hz hzu
        have h2 := norm_sub_le_norm_sub_add_norm_sub (udir (z - u)) (udir (v - u)) 1
        have := le_re_of_udir (a := z - u) (e := 1) norm_one (by linarith)
        rwa [map_one, one_mul, ← dist_eq_norm] at this
      have bwd : ∀ z ∈ l, R0 ≤ dist z v → dist z v / 2 ≤ (v - z).re := by
        intro z hz hzv
        have h1 := hfree R0 R0R1 (ω w) y v u l.reverse vV (by rw [hR0]; rw [hσ] at dv; linarith)
          (hsho.reverse hE) (hlow w y gY) (by rw [dist_comm]; exact R0vu) z
          (List.mem_reverse.2 hz) hzv
        have e1 : udir (u - v) = -udir (v - u) := by rw [← udir_neg, neg_sub]
        have e3 : udir (v - z) = -udir (z - v) := by rw [← udir_neg, neg_sub]
        have e2 : ‖udir (v - z) - 1‖ ≤ ‖udir (z - v) - udir (u - v)‖ + ‖udir (v - u) - 1‖ := by
          have e4 : udir (v - z) - 1 = (udir (u - v) - udir (z - v)) + (udir (v - u) - 1) := by
            rw [e1, e3]; ring
          rw [e4]
          exact (norm_add_le _ _).trans (add_le_add (le_of_eq (norm_sub_rev _ _)) le_rfl)
        have := le_re_of_udir (a := v - z) (e := 1) norm_one (by linarith)
        rwa [map_one, one_mul, ← dist_eq_norm, dist_comm] at this
      have ure : u.re ≤ -a + 2 * σ := by
        have h1 := (le_abs_self _).trans (Complex.abs_re_le_norm (u - x))
        rw [← dist_eq_norm, Complex.sub_re, hx, Complex.ofReal_re, ← hx] at h1
        linarith
      have ulo : -a - 2 * σ ≤ u.re := by
        have h1 := (neg_le_abs _).trans (Complex.abs_re_le_norm (u - x))
        rw [← dist_eq_norm, Complex.sub_re, hx, Complex.ofReal_re, ← hx] at h1
        linarith
      have vre : s + a - 2 * σ ≤ v.re := by
        have h1 := (neg_le_abs _).trans (Complex.abs_re_le_norm (v - y))
        rw [← dist_eq_norm, Complex.sub_re, hy, Complex.ofReal_re, ← hy] at h1
        linarith
      have hB : ∀ z ∈ l, z.re ≤ 0 → dist z u ≤ 3 * a := by
        intro z hz zre
        rcases le_total R0 (dist z u) with h | h
        · have := fwd z hz h
          rw [Complex.sub_re] at this
          rw [hσ] at ulo
          linarith
        · rw [hR0] at h
          linarith
      obtain ⟨f, fs, fre, ch⟩ := face_walk (K := K) (s := 0) hE (hval (ω w)) nn σ10 hAll
        (adjOn w l hl.mem hl.chain) hhead hlast (by rw [hσ] at ure; linarith)
        (by rw [hσ] at vre; linarith) Complex.zero_re nearl hB
      refine (toRight_le (hval (ω w)) 0 fs fre).trans (ch.2.trans ?_)
      rw [hT]
      have h1 : dist 0 u + 3 * a + 8 * σ ≤ 5 * a := by
        rw [dist_comm]; rw [hσ] at du0 ⊢; linarith
      have h2 := mul_le_mul_of_nonneg_left h1 K0.le
      linarith [show K * (5 * a) = 5 * K * a by ring]
    -- the lower side: a cheap walk and the windows of its two ends
    have lower : ∀ᵐ w ∂P, w ∉ Bad → ∀ t : ℝ, (∀ p, Z p w / Q - pen p ≤ t) → ∀ (y' : ℂ)
        (l : List ℂ), Walk ⟨E, ω w, n, μ, K⟩ 0 y' l → y'.re = s →
        cost ⟨E, ω w, n, μ, K⟩ l ≤ 5 / 4 * s →
        ∃ z f : ℂ, ∃ pre core rest : List ℂ, ∃ j k : ℤ,
          Walk ⟨E, ω w, n, μ, K⟩ 0 z pre ∧ Walk ⟨E, ω w, n, μ, K⟩ f y' rest ∧
          core.IsChain (On E (ω w)) ∧ core.head? = some z ∧ core.getLast? = some f ∧
          (∀ p ∈ core, p ∈ strip ⟨E, ω w, n, μ, K⟩) ∧ z.re = 0 ∧ f.re = s ∧
          On E (ω w) z z ∧ On E (ω w) f f ∧
          cost ⟨E, ω w, n, μ, K⟩ pre + pathLength core / μ + cost ⟨E, ω w, n, μ, K⟩ rest
            = cost ⟨E, ω w, n, μ, K⟩ l ∧
          (∀ p ∈ l, p ∈ pre ∨ p ∈ core ∨ p ∈ rest) ∧
          |z.im - j * W| ≤ W / 2 ∧ |f.im - (j + k) * W| ≤ W / 2 ∧
          cost ⟨E, ω w, n, μ, K⟩ pre / 2 + s + max (|(k : ℝ)| - 1) 0 ^ 2 * Q / 8 - 16 * σ
              - Q * t
            ≤ cost ⟨E, ω w, n, μ, K⟩ pre + pathLength core / μ := by
      filter_upwards [typ] with w ⟨gp, near, sh, ux, uy, u0, us, tri, con, zz⟩ hw t ht y' l wl
        yre hcost
      rw [hBad, mem_union, mem_union, mem_union, mem_union, not_or, not_or, not_or, not_or] at hw
      obtain ⟨⟨⟨⟨gO, gX⟩, gY⟩, gG⟩, gL⟩ := hw
      have hAll : AllOcc (ω w) 0 m σ := not_not.1 gO
      have v := hval (ω w)
      have n0 : (s : ℝ) ≠ 0 := s0.ne'
      obtain ⟨z, f, pre, core, rest, w1, w2, ch, hh, hla, strips, zre, fre, zon, fon, sum,
        parts⟩ := walk_core (M := ⟨E, ω w, n, μ, K⟩) v n0 wl Complex.zero_re yre
      have cpre : 0 ≤ cost ⟨E, ω w, n, μ, K⟩ pre := cost_nonneg v pre
      have crest : 0 ≤ cost ⟨E, ω w, n, μ, K⟩ rest := cost_nonneg v rest
      have len0 : 0 ≤ pathLength core / μ := div_nonneg (pathLength_nonneg core) hμ0.le
      have dz : dist z 0 ≤ μ * cost ⟨E, ω w, n, μ, K⟩ pre := by
        have := dist_le_cost v pre 0 z w1.head w1.last
        change dist 0 z / μ ≤ _ at this
        rwa [div_le_iff₀ hμ0, mul_comm, dist_comm] at this
      have dcore : ∀ p ∈ core, dist p 0 ≤ 5 / 4 * (μ * s) := by
        intro p hp
        have h1 := dist_le_pathLength_of_mem core z p hh hp
        have h2 := dist_triangle p z 0
        rw [dist_comm z p] at h1
        have h3 : cost ⟨E, ω w, n, μ, K⟩ pre + pathLength core / μ ≤ 5 / 4 * s := by linarith
        have h4 := mul_le_mul_of_nonneg_left h3 hμ0.le
        rw [mul_add, mul_div_cancel₀ _ hμ0.ne'] at h4
        have e : μ * (5 / 4 * s) = 5 / 4 * (μ * s) := by ring
        linarith
      have zc : z ∈ core := List.mem_of_head? hh
      have fc : f ∈ core := List.mem_of_getLast? hla
      have e5 : 5 * μ * s = 5 * (μ * s) := by ring
      obtain ⟨u, v', uV, vV, -, -, du, dv, rd⟩ := walk_vertices gp hE σ10 hAll ch hh hla fon
        (by have := dcore z zc; linarith) (by have := dcore f fc; linarith)
      set j : ℤ := round (z.im / W) with hj
      set k : ℤ := round (f.im / W) - j with hk
      have rnd : ∀ h : ℝ, |h - (round (h / W) : ℝ) * W| ≤ W / 2 := by
        intro h
        have h1 := abs_sub_round (h / W)
        have e : h - (round (h / W) : ℝ) * W = (h / W - round (h / W)) * W := by
          rw [sub_mul, div_mul_cancel₀ _ W0.ne']
        rw [e, abs_mul, abs_of_pos W0]
        exact (mul_le_mul_of_nonneg_right h1 W0.le).trans_eq (by ring)
      have rz : |z.im - j * W| ≤ W / 2 := rnd z.im
      have rf : |f.im - (j + k) * W| ≤ W / 2 := by
        have e : (j : ℝ) + (k : ℝ) = (round (f.im / W) : ℝ) := by
          rw [hk]; push_cast; ring
        rw [e]
        exact rnd f.im
      have uv : cst E μ (ω w) u v' ≤ pathLength core / μ := by
        rw [cst_eq w u uV v' vV]
        exact div_le_div_of_nonneg_right rd hμ0.le
      have duv : dist z f - 16 * σ ≤ dist u v' := by
        have := dist_triangle4 z u v' f
        rw [dist_comm z u] at this
        linarith
      have fz : (f - z).re = s := by rw [Complex.sub_re, fre, zre, sub_zero]
      have imfz : |(k : ℝ)| * W - W ≤ |(f - z).im| := by
        have h1 : |(k : ℝ) * W| = |(k : ℝ)| * W := by rw [abs_mul, abs_of_pos W0]
        have e : (k : ℝ) * W = (f - z).im - (f.im - (j + k) * W) + (z.im - j * W) := by
          rw [Complex.sub_im]; ring
        have h2 : |(k : ℝ) * W| ≤ |(f - z).im| + |f.im - (j + k) * W| + |z.im - j * W| := by
          rw [e]
          exact (abs_add_le _ _).trans (add_le_add (abs_sub _ _) le_rfl)
        linarith
      have kW : |(k : ℝ)| * W ≤ 17 / 10 * s := by
        by_contra hfar
        rw [not_le] at hfar
        have h1 : 16 / 10 * s ≤ |(f - z).im| := by linarith
        have h2 : 18 / 10 * s ≤ dist z f := by
          rw [dist_comm, dist_eq_norm]
          refine (pow_le_pow_iff_left₀ (by positivity) (norm_nonneg _) two_ne_zero).1 ?_
          rw [Complex.sq_norm, Complex.normSq_apply, fz]
          have := pow_le_pow_left₀ (by positivity) h1 2
          rw [sq_abs] at this
          nlinarith
        have e : 4 * μ * s = 4 * (μ * s) := by ring
        have h3 : ∀ p p' : ℂ, p' ∈ core → dist p p' ≤ 8 * σ → dist p 0 ≤ 4 * μ * s := by
          intro p p' hp' h
          have := dist_triangle p p' 0
          have := dcore p' hp'
          rw [hσ] at h
          linarith
        have h4 := (abs_le.1 (big w gL u uV v' vV (h3 u z zc du) (h3 v' f fc dv))).1
        have h5 : pathLength core / μ ≤ 5 / 4 * s := by linarith
        rw [hσ] at duv
        linarith
      have du' : dist u (⟨0, j * W⟩ : ℂ) ≤ W := by
        have h1 : dist z (⟨0, j * W⟩ : ℂ) ≤ W / 2 := by
          have e : z - (⟨0, j * W⟩ : ℂ) = ((z.im - j * W : ℝ) : ℂ) * Complex.I := by
            apply Complex.ext
            · simp [zre]
            · simp
          rw [dist_eq_norm, e, norm_mul, Complex.norm_I, mul_one, Complex.norm_real]
          exact rz
        have := dist_triangle u z (⟨0, j * W⟩ : ℂ)
        rw [hσ] at du
        linarith
      have dv' : dist v' (⟨s, (j + k) * W⟩ : ℂ) ≤ W := by
        have h1 : dist f (⟨s, (j + k) * W⟩ : ℂ) ≤ W / 2 := by
          have e : f - (⟨s, (j + k) * W⟩ : ℂ) = ((f.im - (j + k) * W : ℝ) : ℂ) * Complex.I := by
            apply Complex.ext
            · simp [fre, hs]
            · simp
          rw [dist_eq_norm, e, norm_mul, Complex.norm_I, mul_one, Complex.norm_real]
          exact rf
        have := dist_triangle v' f (⟨s, (j + k) * W⟩ : ℂ)
        rw [hσ] at dv
        linarith
      have hZ := zz (j, k) kW u v' du' dv'
        (by rw [nearest_self uV]; exact subsingleton_singleton)
        (by rw [nearest_self vV]; exact subsingleton_singleton)
      set g : ℝ := max (|(k : ℝ)| - 1) 0 with hg
      set pj : ℝ := max (|(j : ℝ)| - 1) 0 with hpj
      have g0 : 0 ≤ g := le_max_right _ _
      have gW : g * W ≤ |(f - z).im| := by
        rw [hg]
        rcases le_total 1 |(k : ℝ)| with h | h
        · rw [max_eq_left (by linarith), sub_mul, one_mul]
          exact imfz
        · rw [max_eq_right (by linarith), zero_mul]
          exact abs_nonneg _
      have gs : g * W ≤ 2 * s := by
        have h1 : g ≤ |(k : ℝ)| := max_le (by linarith) (abs_nonneg _)
        have := mul_le_mul_of_nonneg_right h1 W0.le
        linarith
      have zf : s + g ^ 2 * Q / 4 ≤ dist z f := by
        have h1 := add_sq_div_le_norm s0 (mul_nonneg g0 W0.le) gs fz gW
        have e : (g * W) ^ 2 / (4 * s) = g ^ 2 * Q / 4 := by
          rw [mul_pow, W2]
          field_simp
        rw [e] at h1
        rwa [dist_comm, dist_eq_norm]
      have Zb : Z (j, k) w ≤ Q * (t + (pj / (2 * μ) + g ^ 2 / 8)) := by
        have h1 := ht (j, k)
        have e : pen (j, k) = pj / (2 * μ) + g ^ 2 / 8 := rfl
        rw [e, sub_le_iff_le_add, div_le_iff₀ Q0, mul_comm] at h1
        exact h1
      have pre_lo : pj * Q / μ ≤ cost ⟨E, ω w, n, μ, K⟩ pre := by
        have h1 : pj * W ≤ |z.im| := by
          rw [hpj]
          rcases le_total 1 |(j : ℝ)| with h | h
          · rw [max_eq_left (by linarith), sub_mul, one_mul]
            have h2 := abs_sub_abs_le_abs_sub ((j : ℝ) * W) z.im
            rw [abs_sub_comm, abs_mul, abs_of_pos W0] at h2
            linarith
          · rw [max_eq_right (by linarith), zero_mul]
            exact abs_nonneg _
        have h3 : |z.im| ≤ dist z 0 := by
          rw [dist_zero_right]
          exact Complex.abs_im_le_norm z
        have h4 := mul_le_mul_of_nonneg_left QW (le_max_right (|(j : ℝ)| - 1) 0)
        rw [div_le_iff₀ hμ0, mul_comm (cost _ _)]
        rw [← hpj] at h4
        linarith
      refine ⟨z, f, pre, core, rest, j, k, w1, w2, ch, hh, hla, strips, zre, fre, zon, fon, sum,
        parts, rz, rf, ?_⟩
      have e1 : Q * (t + (pj / (2 * μ) + g ^ 2 / 8))
          = Q * t + (pj * Q / μ) / 2 + g ^ 2 * Q / 8 := by ring
      linarith
    -- the moment of `cst`
    set Y : Ω → ℝ := fun w => 1 * |cst E μ (ω w) x y - l0| / Qs α s Q l0 with hY
    have Yint : ∫⁻ w, ENNReal.ofReal (exp (Y w)) ∂P ≤ ENNReal.ofReal Ce := by
      have := hevery Ω P ω hω s Q hSs hse Qηe x 1 norm_one l0 (by rw [hl0]; linarith)
        (by rw [hl0]; linarith)
      rwa [xy] at this
    have Ym : Measurable Y :=
      (((measurable_cst hω hE μ x y).sub_const l0).abs.const_mul 1).div_const _
    have Qs0 : 0 < Qs α s Q l0 := Qs_pos s0 Q0 (by rw [hl0]; linarith)
    have Qs2 : Qs α s Q l0 ≤ 2 * Q := by
      unfold Qs
      refine mul_le_mul_of_nonneg_right ?_ Q0.le
      have h1 : 1 ≤ l0 / s := by
        rw [le_div_iff₀ s0, hl0]; linarith
      have h2 : l0 / s ≤ 2 := by
        rw [div_le_iff₀ s0, hl0]; linarith
      have h3 := rpow_le_rpow_of_exponent_le h1 (show α ≤ 1 by linarith)
      rw [rpow_one] at h3
      exact h3.trans h2
    have Yb : ∀ w, |cst E μ (ω w) x y - l0| ≤ 2 * Q * Y w := by
      intro w
      have e : |cst E μ (ω w) x y - l0| = Qs α s Q l0 * Y w := by
        rw [hY]
        dsimp only
        rw [one_mul, mul_div_cancel₀ _ Qs0.ne']
      rw [e]
      refine mul_le_mul_of_nonneg_right Qs2 ?_
      rw [hY]
      exact div_nonneg (mul_nonneg zero_le_one (abs_nonneg _)) Qs0.le
    have Y0 : ∀ w, 0 ≤ Y w := fun w => by
      rw [hY]
      exact div_nonneg (mul_nonneg zero_le_one (abs_nonneg _)) Qs0.le
    have F0 : ∀ w : Ω, 0 ≤ toRight ⟨E, ω w, n, μ, K⟩ 0 := fun w =>
      toRight_nonneg (hval (ω w)) 0
    have pow4 : ∀ t : ℝ, 0 ≤ t → t ^ 4 ≤ 24 * exp t := by
      intro t ht
      have := Real.pow_div_factorial_le_exp t ht 4
      have e : ((Nat.factorial 4 : ℕ) : ℝ) = 24 := by norm_num [Nat.factorial]
      rw [e, div_le_iff₀ (by norm_num)] at this
      linarith
    refine ⟨⟨?_, fun hrec => ?_⟩, fun H hH hHθ => ?_⟩
    -- the fourth moment
    · set A1 : ℝ := Q ^ 4 * 8 with hA1
      set A2 : ℝ := 24 * exp 2 * Q ^ 4 with hA2
      have A10 : 0 ≤ A1 := by positivity
      have A20 : 0 < A2 := by positivity
      set Bad' : Set Ω := toMeasurable P Bad with hBad'
      have Bm : MeasurableSet Bad' := measurableSet_toMeasurable _ _
      have PB' : P Bad' ≤ ENNReal.ofReal (δ s) := by rw [hBad', measure_toMeasurable]; exact PBad
      set g1 : Ω → ℝ≥0∞ := fun w =>
        ENNReal.ofReal (A1 * (384 * exp (Y w) + (5 * K + 2) ^ 4)) with hg1
      set g2 : Ω → ℝ≥0∞ := fun w => ENNReal.ofReal A2 * (1 + M w) with hg2
      set g4 : Ω → ℝ≥0∞ := Bad'.indicator fun _ => ENNReal.ofReal (s ^ 4) with hg4
      set g3 : Ω → ℝ≥0∞ := Bad'.indicator fun w =>
        ENNReal.ofReal (toRight ⟨E, ω w, n, μ, K⟩ 0 ^ 4) with hg3
      have point : ∀ᵐ w ∂P, ENNReal.ofReal (|toRight ⟨E, ω w, n, μ, K⟩ 0 - s| ^ 4)
          ≤ g1 w + (g2 w + (g4 w + g3 w)) := by
        filter_upwards [upper, lower, typ] with w up lo ⟨gp, near, sh, ux, uy, u0, us, tri,
          con, zz⟩
        set F : ℝ := toRight ⟨E, ω w, n, μ, K⟩ 0 with hF
        have F00 : 0 ≤ F := F0 w
        by_cases hw : w ∈ Bad'
        · refine le_add_left (le_add_left ?_)
          rw [hg4, hg3, indicator_of_mem hw, indicator_of_mem hw,
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          rcases le_total s F with h | h
          · rw [abs_of_nonneg (by linarith)]
            have := pow_le_pow_left₀ (sub_nonneg.2 h) (show F - s ≤ F by linarith) 4
            have : 0 ≤ s ^ 4 := by positivity
            linarith
          · rw [abs_of_nonpos (by linarith), neg_sub]
            have := pow_le_pow_left₀ (sub_nonneg.2 h) (show s - F ≤ s by linarith) 4
            have : 0 ≤ F ^ 4 := by positivity
            linarith
        have hwB : w ∉ Bad := fun h => hw (subset_toMeasurable P Bad h)
        rcases le_total s F with h | h
        · refine le_add_right (ENNReal.ofReal_le_ofReal ?_)
          rw [abs_of_nonneg (by linarith)]
          have h1 := up hwB
          have h2 := (le_abs_self _).trans (Yb w)
          have Y00 := Y0 w
          have h3 : F - s ≤ Q * (2 * Y w + (5 * K + 2)) := by
            have h4 := mul_le_mul_of_nonneg_left aQ' (show 0 ≤ 5 * K + 2 by positivity)
            have e1 : (5 * K + 2) * a = 5 * K * a + 2 * a := by ring
            have e2 : Q * (2 * Y w + (5 * K + 2)) = 2 * Q * Y w + (5 * K + 2) * Q := by ring
            rw [hl0] at h2
            linarith
          have h5 := pow_le_pow_left₀ (sub_nonneg.2 h) h3 4
          refine h5.trans ?_
          rw [mul_pow, hA1, mul_assoc]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have h6 := add_pow_le (show 0 ≤ 2 * Y w by positivity)
            (show 0 ≤ 5 * K + 2 by positivity) 4
          have h7 := pow4 (Y w) Y00
          rw [show 4 - 1 = 3 from rfl, mul_pow] at h6
          norm_num at h6
          linarith
        · refine le_add_left (le_add_right ?_)
          rw [abs_of_nonpos (by linarith), neg_sub, hg2]
          dsimp only
          rcases eq_or_ne (M w) ∞ with hM' | hM'
          · rw [hM', add_top, ENNReal.mul_top (ENNReal.ofReal_pos.2 A20).ne']
            exact le_top
          set t : ℝ := log (1 + (M w).toReal) with ht
          have M00 : 0 ≤ (M w).toReal := ENNReal.toReal_nonneg
          have et : exp t = 1 + (M w).toReal := exp_log (by linarith)
          have t00 : 0 ≤ t := log_nonneg (by linarith)
          have hMt : M w ≤ ENNReal.ofReal (exp t) := by
            rw [et]
            conv_lhs => rw [← ENNReal.ofReal_toReal hM']
            exact ENNReal.ofReal_le_ofReal (by linarith)
          have e : ENNReal.ofReal A2 * (1 + M w) = ENNReal.ofReal (A2 * exp t) := by
            rw [et, ENNReal.ofReal_mul A20.le, ENNReal.ofReal_add zero_le_one M00,
              ENNReal.ofReal_one, ENNReal.ofReal_toReal hM']
          rw [e]
          refine ENNReal.ofReal_le_ofReal ?_
          have o : OnMap ⟨E, ω w, n, μ, K⟩ 0 :=
            ⟨⟨le_rfl, Nat.cast_nonneg _⟩, Or.inr (Or.inl rfl)⟩
          obtain ⟨y', l, wl, yre, cl'⟩ := exists_near_opt (hval (ω w)) con o one_pos
          rw [← hF] at cl'
          obtain ⟨z, f, pre, core, rest, j, k, -, -, -, -, -, -, -, -, -, -, sum, -, -, -, key⟩ :=
            lo hwB t (Gt w t hMt) y' l wl yre (by linarith)
          have crest := cost_nonneg (hval (ω w)) rest
          have cpre := cost_nonneg (hval (ω w)) pre
          have gg : 0 ≤ max (|(k : ℝ)| - 1) 0 ^ 2 * Q / 8 := by positivity
          have h3 : s - F ≤ Q * (t + 2) := by
            have e2 : Q * (t + 2) = Q * t + 2 * Q := by ring
            rw [hσ] at key
            linarith
          have h5 := pow_le_pow_left₀ (sub_nonneg.2 h) h3 4
          refine h5.trans ?_
          rw [mul_pow, hA2]
          have h6 := pow4 (t + 2) (by linarith)
          rw [exp_add] at h6
          have := mul_le_mul_of_nonneg_left h6 (show 0 ≤ Q ^ 4 by positivity)
          refine this.trans_eq ?_
          ring
      have g1m : Measurable g1 :=
        ((Ym.exp.const_mul 384).add_const _ |>.const_mul A1).ennreal_ofReal
      have g2m : AEMeasurable g2 P := (aemeasurable_const.add Mm).const_mul _
      have g4m : Measurable g4 := measurable_const.indicator Bm
      have I1 : ∫⁻ w, g1 w ∂P ≤ ENNReal.ofReal (A1 * (384 * Ce + (5 * K + 2) ^ 4)) := by
        have e : ∀ w, g1 w = ENNReal.ofReal (A1 * 384) * ENNReal.ofReal (exp (Y w))
            + ENNReal.ofReal (A1 * (5 * K + 2) ^ 4) := fun w => by
          rw [hg1]
          dsimp only
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity)
            (by positivity), mul_add, mul_assoc]
          congr 1
          rw [hA1]
          ring
        rw [lintegral_congr e, lintegral_add_right _ measurable_const,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_const, measure_univ, mul_one]
        refine (add_le_add (mul_le_mul le_rfl Yint bot_le bot_le) le_rfl).trans (le_of_eq ?_)
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity)
          (by positivity)]
        congr 1
        ring
      have I2 : ∫⁻ w, g2 w ∂P ≤ ENNReal.ofReal (A2 * (1 + Cb * S)) := by
        rw [hg2, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
          ENNReal.ofReal_mul A20.le, ENNReal.ofReal_add zero_le_one (mul_nonneg hCb.le S0),
          ENNReal.ofReal_one]
        exact mul_le_mul le_rfl (add_le_add le_rfl Mint) bot_le bot_le
      have s4δ : 0 ≤ s ^ 4 * δ s := mul_nonneg (by positivity) (δ0 s)
      have K20 : 0 ≤ 256 * K2 ^ 4 := by positivity
      rw [add_mul, one_mul] at hbad1
      have K2δ : 0 ≤ 256 * K2 ^ 4 * (s ^ 4 * δ s) := mul_nonneg K20 s4δ
      have I4 : ∫⁻ w, g4 w ∂P ≤ ENNReal.ofReal 1 := by
        rw [hg4, lintegral_indicator_const Bm]
        refine (mul_le_mul le_rfl PB' bot_le bot_le).trans ?_
        rw [← ENNReal.ofReal_mul (by positivity)]
        exact ENNReal.ofReal_le_ofReal (by linarith)
      have I3 : ∫⁻ w, g3 w ∂P ≤ ENNReal.ofReal 2 := by
        rw [hg3, lintegral_indicator Bm]
        refine (hface n hn2 Bad').trans ?_
        rw [← hs]
        refine (add_le_add (mul_le_mul le_rfl PB' bot_le bot_le) le_rfl).trans ?_
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add
          (mul_nonneg (by positivity) (δ0 s)) (mul_nonneg hCf.le (exp_pos _).le)]
        refine ENNReal.ofReal_le_ofReal ?_
        have h1 : (K2 * (2 * s + 2)) ^ 4 ≤ 256 * K2 ^ 4 * s ^ 4 := by
          have h2 : K2 * (2 * s + 2) ≤ K2 * (4 * s) :=
            mul_le_mul_of_nonneg_left (by linarith) hK2.le
          refine (pow_le_pow_left₀ (by positivity) h2 4).trans_eq ?_
          ring
        have h3 := mul_le_mul_of_nonneg_right h1 (δ0 s)
        rw [mul_assoc (256 * K2 ^ 4)] at h3
        linarith
      refine (lintegral_mono_ae point).trans ?_
      rw [lintegral_add_left g1m, lintegral_add_left' g2m, lintegral_add_left g4m]
      refine (add_le_add I1 (add_le_add I2 (add_le_add I4 I3))).trans ?_
      have n1 : 0 ≤ A1 * (384 * Ce + (5 * K + 2) ^ 4) := by positivity
      have n2' : 0 ≤ A2 * (1 + Cb * S) :=
        mul_nonneg A20.le (add_nonneg zero_le_one (mul_nonneg hCb.le S0))
      rw [← ENNReal.ofReal_add zero_le_one zero_le_two,
        ← ENNReal.ofReal_add n2' (by norm_num), ← ENNReal.ofReal_add n1 (by linarith)]
      refine ENNReal.ofReal_le_ofReal ?_
      have Q4 : 1 ≤ Q ^ 4 := one_le_pow₀ Q1
      have e : Ca * Q ^ 4 = A1 * (384 * Ce + (5 * K + 2) ^ 4) + A2 * (1 + Cb * S)
          + 3 * Q ^ 4 := by
        rw [hCa, hA1, hA2]; ring
      have := mul_le_mul_of_nonneg_right (show Ca ≤ C from le_max_left _ _)
        (show 0 ≤ Q ^ 4 by positivity)
      linarith
    -- often below
    · set Bl : Set Ω := {w | cst E μ (ω w) 0 ((n : ℝ) : ℂ) ≤ n - cb * Q} with hBl
      have PBl : ENNReal.ofReal pb ≤ P Bl := hbelow n hrec hsb
      set G : Set Ω := {w | toRight ⟨E, ω w, n, μ, K⟩ 0 ≤ s - cb / 2 * Q} with hG
      have main' : ∀ᵐ w ∂P, w ∈ Bl → w ∈ G ∪ Bad := by
        filter_upwards [upper, typ] with w up ⟨gp, near, sh, ux, uy, u0, us, tri, con, zz⟩ hw
        by_cases hb : w ∈ Bad
        · exact Or.inr hb
        refine Or.inl ?_
        have h1 := up hb
        rw [hBad, mem_union, mem_union, mem_union, mem_union, not_or, not_or, not_or, not_or] at hb
        obtain ⟨⟨⟨⟨gO, gX⟩, gY⟩, gG⟩, gL⟩ := hb
        have hAll : AllOcc (ω w) 0 m σ := not_not.1 gO
        have t1 := tri x 0 y u0
        have t2 := tri 0 (s : ℂ) y us
        have h2 : cst E μ (ω w) x y ≤ cst E μ (ω w) x 0 + cst E μ (ω w) 0 (s : ℂ)
            + cst E μ (ω w) (s : ℂ) y := by
          unfold cst
          rw [← add_div, ← add_div]
          exact div_le_div_of_nonneg_right (by linarith) hμ0.le
        have ends : ∀ (o p p' : ℂ), w ∉ Bs o → (nearest (ω w) p).Subsingleton →
            (nearest (ω w) p').Subsingleton → dist p 0 + 4 ≤ m → dist p' 0 + 4 ≤ m →
            dist p o + 2 * σ ≤ 2 * a → dist p' o + 2 * σ ≤ 2 * a → dist p p' ≤ a →
            cst E μ (ω w) p p' ≤ 4 * a := by
          intro o p p' ho sp sp' hp hp' po po' pp
          obtain ⟨u, hu⟩ := (near p).1
          obtain ⟨u', hu'⟩ := (near p').1
          have d1 := nearV w hAll p u hu hp
          have d2 := nearV w hAll p' u' hu' hp'
          have e : cst E μ (ω w) p p' = cst E μ (ω w) u u' := by
            rw [cst_eq w u hu.1 u' hu'.1]
            unfold cst Rate.T
            rw [Set.Subsingleton.eq_singleton_of_mem sp hu,
              Set.Subsingleton.eq_singleton_of_mem sp' hu']
          have h3 := small w o ho u hu.1 u' hu'.1
            (by have := dist_triangle u p o; linarith)
            (by have := dist_triangle u' p' o; linarith)
          have h4 := dist_triangle4 u p p' u'
          rw [dist_comm p' u'] at h4
          rw [hσ] at d1 d2
          rw [e]
          linarith
        have nx : dist x 0 = a := by
          rw [hx, dist_zero_right, Complex.norm_real, norm_neg, norm_of_nonneg a0.le]
        have ns : dist (s : ℂ) 0 = s := by
          rw [dist_zero_right, Complex.norm_real, norm_of_nonneg s0.le]
        have ny : dist y 0 = s + a := by
          rw [hy, dist_zero_right, Complex.norm_real, norm_of_nonneg (by positivity)]
        have sy : dist (s : ℂ) y = a := by
          rw [hy, dist_comm, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real,
            add_sub_cancel_left, norm_of_nonneg a0.le]
        have x0 : dist x 0 ≤ a := nx.le
        have c1 := ends x x 0 gX ux u0 (by rw [nx]; linarith) (by rw [dist_self]; linarith)
          (by rw [dist_self, hσ]; linarith) (by rw [dist_comm, nx, hσ]; linarith) x0
        have c2 := ends y (s : ℂ) y gY us uy (by rw [ns]; linarith) (by rw [ny]; linarith)
          (by rw [sy, hσ]; linarith) (by rw [dist_self, hσ]; linarith) sy.le
        have h3 : (8 + 5 * K) * a ≤ cb / 2 * Q := by
          have h4 : 2 * (8 + 5 * K) ≤ cb * a := by
            rw [div_le_iff₀ hcb] at acb
            linarith
          have h5 := mul_le_mul_of_nonneg_right h4 a0.le
          have h6 := mul_le_mul_of_nonneg_left aQ hcb.le
          have e1 : cb * a * a = cb * a ^ 2 := by ring
          have e2 : 2 * (8 + 5 * K) * a = 2 * ((8 + 5 * K) * a) := by ring
          linarith
        have h7 : cst E μ (ω w) 0 (s : ℂ) ≤ s - cb * Q := hw
        have e : (8 + 5 * K) * a = 8 * a + 5 * K * a := by ring
        change toRight ⟨E, ω w, n, μ, K⟩ 0 ≤ s - cb / 2 * Q
        linarith
      have total : P Bl ≤ P G + P Bad := by
        refine le_trans (measure_mono_ae ?_) (measure_union_le _ _)
        filter_upwards [main'] with w hw
        exact hw
      have h1 := PBl.trans (total.trans (add_le_add le_rfl
        (PBad.trans (ENNReal.ofReal_le_ofReal hbadp))))
      have fin : P G ≠ ∞ := measure_ne_top _ _
      have h2 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨fin, ENNReal.ofReal_ne_top⟩) h1
      rw [ENNReal.toReal_ofReal hpb.le, ENNReal.toReal_add fin ENNReal.ofReal_ne_top,
        ENNReal.toReal_ofReal (by positivity)] at h2
      rw [← ENNReal.ofReal_toReal fin]
      exact ENNReal.ofReal_le_ofReal (by linarith)
    -- the transversal range
    · have H0 : 0 < H := by linarith
      have H2 : 6400 ≤ H ^ 2 := by
        have := pow_le_pow_left₀ (by norm_num) hH 2
        linarith [show (80 : ℝ) ^ 2 = 6400 by norm_num]
      set D : ℝ := 1000 * (1 + μ) * (H ^ 2 + 100) with hD
      have D0 : 0 < D := by positivity
      have DQ : D ^ 2 * Q ≤ s := by
        rw [div_le_iff₀ s0, div_pow, one_pow, one_div_mul_eq_div, le_div_iff₀ (by positivity)]
          at hHθ
        linarith
      have DW : D * W ≤ s := by
        refine (pow_le_pow_iff_left₀ (by positivity) s0.le two_ne_zero).1 ?_
        rw [mul_pow, W2]
        have := mul_le_mul_of_nonneg_left DQ s0.le
        have e1 : D ^ 2 * (s * Q) = s * (D ^ 2 * Q) := by ring
        rw [e1, pow_two s]
        exact this
      have DQW : D * Q ≤ W := by
        refine (pow_le_pow_iff_left₀ (by positivity) W0.le two_ne_zero).1 ?_
        rw [mul_pow, W2]
        have := mul_le_mul_of_nonneg_right DQ Q0.le
        have e1 : D ^ 2 * Q ^ 2 = D ^ 2 * Q * Q := by ring
        rw [e1]
        exact this
      have Dμ : μ * (H ^ 2 / 16 + 2) * 2 ≤ D := by
        have h1 : H ^ 2 / 16 + 2 ≤ H ^ 2 + 100 := by linarith [sq_nonneg H]
        have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 2 * μ by positivity)
        have h3 := mul_le_mul_of_nonneg_right (show 2 * μ ≤ 1000 * (1 + μ) by linarith)
          (show 0 ≤ H ^ 2 + 100 by positivity)
        have e : μ * (H ^ 2 / 16 + 2) * 2 = 2 * μ * (H ^ 2 / 16 + 2) := by ring
        linarith
      have D1000 : 1000 * (H ^ 2 + 100) ≤ D := by
        have := mul_le_mul_of_nonneg_right (show 1000 ≤ 1000 * (1 + μ) by linarith)
          (show 0 ≤ H ^ 2 + 100 by positivity)
        linarith
      have HH : H ≤ H ^ 2 := by
        rw [pow_two]
        exact le_mul_of_one_le_left H0.le (by linarith)
      have HW : 1000 * (H + 10) * W ≤ s := by
        refine le_trans (mul_le_mul_of_nonneg_right ?_ W0.le) DW
        linarith
      have preW : μ * (Q * (H ^ 2 / 16 + 2)) ≤ W / 2 := by
        have h1 := mul_le_mul_of_nonneg_right Dμ Q0.le
        have e : μ * (H ^ 2 / 16 + 2) * 2 * Q = 2 * (μ * (Q * (H ^ 2 / 16 + 2))) := by ring
        linarith
      have H2Q : H ^ 2 * Q ≤ s / 1000 := by
        have h1 := mul_le_mul_of_nonneg_right (show 1000 * H ^ 2 ≤ D ^ 2 by
          have h2 : D ≤ D ^ 2 := by
            rw [pow_two]
            exact le_mul_of_one_le_left D0.le (by linarith [sq_nonneg H])
          linarith) Q0.le
        linarith
      set J : ℤ := ⌈H⌉ with hJ
      have JH : H ≤ J := Int.le_ceil _
      have JH1 : (J : ℝ) ≤ H + 1 := (Int.ceil_lt_add_one H).le
      -- the tubes
      set Ls : ℝ := ((2 * Bi * n : ℕ) : ℝ) with hLsd
      have hLs : Ls = 2 * Bi * s := by
        rw [hLsd]; push_cast; rfl
      have hsLs : s ≤ Ls := by
        rw [hLs]
        exact le_mul_of_one_le_left s0.le (by linarith)
      have hLs1 : 1 ≤ Ls := s11.trans hsLs
      set As : ℝ := Rq q α Ls with hAs
      have hSL : Setting E μ P ω α Ls As := setting_Rq hLs1
      have As0 : 0 < As := Rq_pos (one_pos.trans_le hLs1)
      have Ashi : As ≤ 2 * Cr * Bi * Q := by
        have h1 := hrat s Ls s11 hsLs
        rw [← hAs, ← hQ] at h1
        have e : Ls / s = 2 * Bi := by
          rw [hLs]; field_simp
        rw [e] at h1
        have h2 : (2 * (Bi : ℝ)) ^ (7 / 10 : ℝ) ≤ 2 * Bi := by
          have := rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ 2 * Bi by linarith)
            (show (7 / 10 : ℝ) ≤ 1 by norm_num)
          rwa [rpow_one] at this
        refine h1.trans ?_
        have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hCr.le) Q0.le
        exact this.trans_eq (by ring)
      set σt : ℤ → ℝ := fun j => ‖(⟨s, j * W⟩ : ℂ)‖ with hσt
      set e : ℤ → ℂ := fun j => (⟨s, j * W⟩ : ℂ) / (σt j : ℂ) with he
      set H' : ℝ := H / (10 * cw) with hH'
      have H'0 : 0 ≤ H' := by positivity
      set Tb : ℤ → Set Ω := fun j => {w | ∃ z z' : ℂ,
        dist z 0 ≤ √(σt j * Qs α Ls As (σt j)) ∧
        dist z' (0 + e j * (σt j : ℂ)) ≤ √(σt j * Qs α Ls As (σt j)) ∧
        (nearest (ω w) z).Subsingleton ∧ (nearest (ω w) z').Subsingleton ∧
        ∃ y0 ∈ ω w, Rate.T E (ω w) z y0 + Rate.T E (ω w) y0 z'
            ≤ Rate.T E (ω w) z z' + μ * Qs α Ls As (σt j) ∧
          H' * √(σt j * Qs α Ls As (σt j)) < |((starRingEnd ℂ) (e j) * (y0 - 0)).im|}
        with hTb
      have tube : ∀ j : ℤ, |(j : ℝ)| ≤ H + 1 →
          (s ≤ σt j ∧ σt j ≤ 2 * s) ∧ (Q ≤ Qs α Ls As (σt j)) ∧
          (W ≤ √(σt j * Qs α Ls As (σt j)) ∧ √(σt j * Qs α Ls As (σt j)) ≤ cw * W) ∧
          P (Tb j) ≤ ENNReal.ofReal (Ct * exp (-ct * H' ^ 2)) := by
        intro j hj
        have jW : |(j : ℝ) * W| ≤ s := by
          rw [abs_mul, abs_of_pos W0]
          have := mul_le_mul_of_nonneg_right hj W0.le
          have h2 := mul_le_mul_of_nonneg_right (show H + 1 ≤ 1000 * (H + 10) by linarith) W0.le
          linarith
        have lo : s ≤ σt j :=
          (le_abs_self s).trans (Complex.abs_re_le_norm (⟨s, j * W⟩ : ℂ))
        have hi : σt j ≤ 2 * s := by
          refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
          change |s| + |(j : ℝ) * W| ≤ 2 * s
          rw [abs_of_pos s0]
          linarith
        have σ0 : 0 < σt j := s0.trans_le lo
        have Qlo : Q ≤ Qs α Ls As (σt j) := by
          have h1 : (Ls / s) ^ α * Q ≤ As := by
            have h2 := mul_le_mul_of_nonneg_left (Mq_mono (q := q) (α := α) hsLs)
              (rpow_nonneg (zero_le_one.trans hLs1) α)
            have e1 : (Ls / s) ^ α * Q = Ls ^ α * Mq q α s := by
              rw [hQ]
              unfold Rq
              rw [div_rpow (zero_le_one.trans hLs1) s0.le, div_mul_eq_mul_div,
                mul_left_comm, mul_div_cancel_left₀ _ (rpow_pos_of_pos s0 α).ne']
            rw [e1, hAs]
            exact h2
          have h3 : 1 ≤ (σt j / s) ^ α := one_le_rpow (by rwa [one_le_div s0]) hα.le
          have h4 : (σt j / Ls) ^ α * ((Ls / s) ^ α * Q) = (σt j / s) ^ α * Q := by
            rw [← mul_assoc, ← mul_rpow (div_nonneg σ0.le (zero_le_one.trans hLs1))
              (div_nonneg (zero_le_one.trans hLs1) s0.le)]
            congr 2
            have : Ls ≠ 0 := (one_pos.trans_le hLs1).ne'
            field_simp
          unfold Qs
          refine le_trans (le_mul_of_one_le_left Q0.le h3) ?_
          rw [← h4]
          exact mul_le_mul_of_nonneg_left h1
            (rpow_nonneg (div_nonneg σ0.le (zero_le_one.trans hLs1)) _)
        have Qhi : Qs α Ls As (σt j) ≤ 2 * Cr * Bi * Q := by
          refine le_trans ?_ Ashi
          unfold Qs
          refine mul_le_of_le_one_left As0.le (rpow_le_one (div_nonneg σ0.le
            (zero_le_one.trans hLs1)) ?_ hα.le)
          rw [div_le_one (one_pos.trans_le hLs1), hLs]
          refine hi.trans (mul_le_mul_of_nonneg_right ?_ s0.le)
          linarith
        have Wlo : W ≤ √(σt j * Qs α Ls As (σt j)) := by
          rw [hW]
          exact sqrt_le_sqrt (mul_le_mul lo Qlo Q0.le σ0.le)
        have Whi : √(σt j * Qs α Ls As (σt j)) ≤ cw * W := by
          refine (sqrt_le_left (by positivity)).2 ?_
          have e1 : (cw * W) ^ 2 = (2 * s) * (2 * Cr * Bi * Q) := by
            rw [mul_pow, hcw, sq_sqrt (by positivity), W2]
            ring
          rw [e1]
          exact mul_le_mul hi Qhi (Q0.le.trans Qlo) (by positivity)
        refine ⟨⟨lo, hi⟩, Qlo, ⟨Wlo, Whi⟩, ?_⟩
        have e1 : ‖e j‖ = 1 := by
          rw [he]
          dsimp only
          rw [norm_div, Complex.norm_real, norm_of_nonneg σ0.le]
          exact div_self σ0.ne'
        have W1 : 0 < √(σt j * Qs α Ls As (σt j)) := W0.trans_le Wlo
        have hQσ : Qs α Ls As (σt j) ≤ σt j / 1000000 := by
          rw [le_div_iff₀ (by norm_num)]
          refine (mul_le_mul_of_nonneg_right Qhi (by norm_num)).trans (le_trans ?_ lo)
          refine le_trans ?_ QB
          have e2 : 2 * Cr * Bi * Q * 1000000 = 2000000 * (Cr * Bi * Q) := by ring
          have e3 : (100000000 * Cr * Bi + 1000000) * Q
              = 100000000 * (Cr * Bi * Q) + 1000000 * Q := by ring
          have : 0 ≤ Cr * Bi * Q := by positivity
          rw [e2, e3]
          linarith
        have hHσ : H' ≤ σt j / √(σt j * Qs α Ls As (σt j)) := by
          rw [le_div_iff₀ W1]
          refine (mul_le_mul_of_nonneg_left Whi H'0).trans (le_trans ?_ lo)
          have e2 : H' * (cw * W) = H * W / 10 := by
            rw [hH']; field_simp
          have := mul_le_mul_of_nonneg_right (show H ≤ 1000 * (H + 10) by linarith) W0.le
          have : 0 ≤ H * W := by positivity
          rw [e2]
          linarith
        refine htube Ω P ω hω Ls As hSL 0 (e j) e1 (σt j) (hs6.trans lo) hQσ ?_ H' H'0 hHσ
        have h1 := mul_le_mul hBiB hi σ0.le (by linarith)
        rw [hLs]
        refine h1.trans_eq ?_
        ring
      set Tu : Set Ω := ⋃ j ∈ Finset.Icc (-J) J, Tb j with hTu
      have PTu : P Tu ≤ ENNReal.ofReal (Ct * (1 / (2 * c) + 3) * exp (-c * H ^ 2)) := by
        have each : ∀ j ∈ Finset.Icc (-J) J,
            P (Tb j) ≤ ENNReal.ofReal (Ct * exp (-ct * H' ^ 2)) := by
          intro j hj
          rw [Finset.mem_Icc] at hj
          refine (tube j ?_).2.2.2
          have h1 : (-(J : ℝ)) ≤ j := by exact_mod_cast hj.1
          have h2 : (j : ℝ) ≤ J := by exact_mod_cast hj.2
          exact abs_le.2 ⟨by linarith, by linarith⟩
        refine (measure_biUnion_finset_le _ _).trans ((Finset.sum_le_card_nsmul _ _ _
          each).trans ?_)
        rw [nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        refine ENNReal.ofReal_le_ofReal ?_
        have J0 : 0 ≤ J := Int.ceil_nonneg H0.le
        have card : (((Finset.Icc (-J) J).card : ℕ) : ℝ) ≤ 2 * H + 3 := by
          have h1 : ((Finset.Icc (-J) J).card : ℤ) = 2 * J + 1 := by
            rw [Int.card_Icc, Int.toNat_of_nonneg (by omega)]
            ring
          have h2 : (((Finset.Icc (-J) J).card : ℕ) : ℝ) = 2 * J + 1 := by exact_mod_cast h1
          linarith
        have poly : 2 * H + 3 ≤ (1 / (2 * c) + 3) * exp (c * H ^ 2) := by
          have h1 : 2 * H ≤ 1 / (2 * c) + 2 * (c * H ^ 2) := by
            have h2 : 0 ≤ (2 * c * H - 1) ^ 2 := sq_nonneg _
            have h3 : 2 * H - 2 * (c * H ^ 2) ≤ 1 / (2 * c) := by
              rw [le_div_iff₀ (by positivity)]
              nlinarith
            linarith
          have h4 := add_one_le_exp (c * H ^ 2)
          have h5 : 0 ≤ c * H ^ 2 := mul_nonneg c0.le (sq_nonneg _)
          have h6 : 2 ≤ 1 / (2 * c) + 3 := by
            have : 0 ≤ 1 / (2 * c) := by positivity
            linarith
          have h7 := mul_le_mul_of_nonneg_left h4 (show 0 ≤ 1 / (2 * c) + 3 by positivity)
          have h8 := mul_le_mul_of_nonneg_right h6 h5
          have e1 : (1 / (2 * c) + 3) * (c * H ^ 2 + 1)
              = (1 / (2 * c) + 3) * (c * H ^ 2) + (1 / (2 * c) + 3) := by ring
          linarith
        have gauss : exp (-ct * H' ^ 2) ≤ exp (-c * H ^ 2) * exp (-c * H ^ 2) := by
          rw [← exp_add]
          refine exp_le_exp.2 ?_
          have h1 : c ≤ ct / (400 * cw ^ 2) := min_le_right _ _
          have h2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg H)
          have e1 : ct * H' ^ 2 = 4 * (ct / (400 * cw ^ 2) * H ^ 2) := by
            rw [hH']; field_simp; ring
          have : 0 ≤ c * H ^ 2 := mul_nonneg c0.le (sq_nonneg _)
          rw [neg_mul, neg_mul, e1]
          linarith
        have h9 := mul_le_mul (card.trans poly) (mul_le_mul_of_nonneg_left gauss hCt.le)
          (mul_nonneg hCt.le (exp_pos _).le) (by positivity)
        refine h9.trans_eq ?_
        have ee : exp (c * H ^ 2) * exp (-c * H ^ 2) = 1 := by
          rw [← exp_add, neg_mul, add_neg_cancel, exp_zero]
        calc (1 / (2 * c) + 3) * exp (c * H ^ 2) * (Ct * (exp (-c * H ^ 2) * exp (-c * H ^ 2)))
            = Ct * (1 / (2 * c) + 3) * exp (-c * H ^ 2)
                * (exp (c * H ^ 2) * exp (-c * H ^ 2)) := by ring
          _ = _ := by rw [ee, mul_one]
      -- the other bad events
      set Bm : Set Ω := {w | ENNReal.ofReal (exp (H ^ 2 / 64)) ≤ M w} with hBm
      have PBm : P Bm ≤ ENNReal.ofReal (Cb * S * exp (-c * H ^ 2)) := by
        have h1 := meas_ge_le_lintegral_div Mm (ENNReal.ofReal_pos.2 (exp_pos (H ^ 2 / 64))).ne'
          ENNReal.ofReal_ne_top
        refine h1.trans ((ENNReal.div_le_div_right Mint _).trans ?_)
        rw [← ENNReal.ofReal_div_of_pos (exp_pos _)]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [div_eq_mul_inv, ← exp_neg]
        refine mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) (mul_nonneg hCb.le S0)
        have h2 := mul_le_mul_of_nonneg_right (show c ≤ 1 / 64 from
          (min_le_left _ _).trans (by norm_num)) (sq_nonneg H)
        rw [neg_mul]
        linarith
      set By : Set Ω := {w | ENNReal.ofReal (exp (H ^ 2 / 256)) ≤ ENNReal.ofReal (exp (Y w))}
        with hBy
      have PBy : P By ≤ ENNReal.ofReal (Ce * exp (-c * H ^ 2)) := by
        have h1 := meas_ge_le_lintegral_div (μ := P) Ym.exp.ennreal_ofReal.aemeasurable
          (ENNReal.ofReal_pos.2 (exp_pos (H ^ 2 / 256))).ne' ENNReal.ofReal_ne_top
        refine h1.trans ((ENNReal.div_le_div_right Yint _).trans ?_)
        rw [← ENNReal.ofReal_div_of_pos (exp_pos _)]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [div_eq_mul_inv, ← exp_neg]
        refine mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) hCe.le
        have h2 := mul_le_mul_of_nonneg_right (show c ≤ 1 / 256 from
          (min_le_left _ _).trans (by norm_num)) (sq_nonneg H)
        rw [neg_mul]
        linarith
      set Ev : Set Ω := {w | ∃ y l, Walk ⟨E, ω w, n, μ, K⟩ 0 y l ∧ y.re = n ∧
        cost ⟨E, ω w, n, μ, K⟩ l ≤ toRight ⟨E, ω w, n, μ, K⟩ 0 + 1 ∧
        ∃ z ∈ l, H * √(n * Rq q α n) < |z.im|} with hEv
      have incl : ∀ᵐ w ∂P, w ∈ Ev → w ∈ Bad ∪ Bm ∪ By ∪ Tu := by
        filter_upwards [upper, lower, typ] with w up lo ⟨gp, near, sh, ux, uy, u0, us, tri,
          con, zz⟩ hw
        by_contra hno
        rw [mem_union, mem_union, mem_union, not_or, not_or, not_or] at hno
        obtain ⟨⟨⟨gB, gM⟩, gYY⟩, gT⟩ := hno
        have hup := up gB
        have hlo := lo gB
        rw [hBad, mem_union, mem_union, mem_union, mem_union, not_or, not_or, not_or, not_or] at gB
        obtain ⟨⟨⟨⟨gO, gX⟩, gY⟩, gG⟩, gL⟩ := gB
        have hAll : AllOcc (ω w) 0 m σ := not_not.1 gO
        have v := hval (ω w)
        obtain ⟨y', l, wl, yre, hc', p, pl, pim⟩ := hw
        change H * W < |p.im| at pim
        change y'.re = s at yre
        set F : ℝ := toRight ⟨E, ω w, n, μ, K⟩ 0 with hF
        have Fup : F ≤ s + Q * (H ^ 2 / 64) := by
          have h1 : Y w ≤ H ^ 2 / 256 := by
            by_contra h
            refine gYY ?_
            exact ENNReal.ofReal_le_ofReal (exp_le_exp.2 (le_of_lt (not_le.1 h)))
          have h2 := (le_abs_self _).trans (Yb w)
          have h3 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 2 * Q by positivity)
          have h4 : (5 * K + 2) * a ≤ Q * (H ^ 2 / 128) := by
            have h5 : (5 * K + 2) * a ≤ a * a :=
              mul_le_mul_of_nonneg_right (by linarith) a0.le
            rw [← pow_two] at h5
            have h6 := mul_le_mul_of_nonneg_left (show 1 ≤ H ^ 2 / 128 by linarith) Q0.le
            linarith
          have e1 : (5 * K + 2) * a = 5 * K * a + 2 * a := by ring
          have e2 : 2 * Q * (H ^ 2 / 256) = Q * (H ^ 2 / 128) := by ring
          have e3 : Q * (H ^ 2 / 64) = Q * (H ^ 2 / 128) + Q * (H ^ 2 / 128) := by ring
          rw [hl0] at h2
          linarith
        have Hs : Q * (H ^ 2 / 64) + 1 ≤ s / 4 := by
          have e1 : Q * (H ^ 2 / 64) = H ^ 2 * Q / 64 := by ring
          linarith
        have Mt : M w ≤ ENNReal.ofReal (exp (H ^ 2 / 64)) := (not_le.1 gM).le
        obtain ⟨z, f, pre, core, rest, j, k, w1, w2, ch, hh, hla, strips, zre, fre, zon, fon,
          sum, parts, rz, rf, key⟩ := hlo (H ^ 2 / 64) (Gt w _ Mt) y' l wl yre (by linarith)
        have cpre := cost_nonneg v pre
        have crest := cost_nonneg v rest
        have len0 : 0 ≤ pathLength core / μ := div_nonneg (pathLength_nonneg core) hμ0.le
        -- the walk to the first point on the right face
        have Fle : F ≤ cost ⟨E, ω w, n, μ, K⟩ pre + pathLength core / μ := by
          have wc := walk_of_route v core z f ch strips hh hla
          have c1 : Cheap ⟨E, ω w, n, μ, K⟩ 0 z (cost ⟨E, ω w, n, μ, K⟩ pre) :=
            ⟨⟨_, w1⟩, d_le_cost v w1⟩
          have c2 : Cheap ⟨E, ω w, n, μ, K⟩ z f (pathLength core / μ) :=
            ⟨⟨_, wc.1⟩, (d_le_cost v wc.1).trans_eq wc.2⟩
          have fs : f ∈ strip ⟨E, ω w, n, μ, K⟩ := strips f (List.mem_of_getLast? hla)
          exact (toRight_le v 0 fs fre).trans (c1.trans v c2).2
        have rest1 : cost ⟨E, ω w, n, μ, K⟩ rest ≤ 1 := by linarith
        set g : ℝ := max (|(k : ℝ)| - 1) 0 with hg
        have gg : 0 ≤ g ^ 2 * Q / 8 := by positivity
        have Q1H : 16 * σ + 1 ≤ Q := by rw [hσ]; linarith
        have comb : cost ⟨E, ω w, n, μ, K⟩ pre / 2 + g ^ 2 * Q / 8 ≤ Q * (H ^ 2 / 32 + 1) := by
          have e1 : Q * (H ^ 2 / 32 + 1) = Q * (H ^ 2 / 64) + Q * (H ^ 2 / 64) + Q := by ring
          linarith
        have preb : cost ⟨E, ω w, n, μ, K⟩ pre ≤ Q * (H ^ 2 / 16 + 2) := by
          have e1 : Q * (H ^ 2 / 16 + 2) = 2 * (Q * (H ^ 2 / 32 + 1)) := by ring
          linarith
        have kb : |(k : ℝ)| ≤ H / 2 + 4 := by
          by_contra h
          rw [not_le] at h
          have h1 : H / 2 + 3 < g := lt_of_lt_of_le (by linarith) (le_max_left _ _)
          have h2 := pow_lt_pow_left₀ h1 (by positivity) two_ne_zero
          have h3 : g ^ 2 ≤ H ^ 2 / 4 + 8 := by
            have h4 : g ^ 2 * Q ≤ (H ^ 2 / 4 + 8) * Q := by
              have e1 : Q * (H ^ 2 / 32 + 1) = (H ^ 2 / 4 + 8) * Q / 8 := by ring
              linarith
            exact le_of_mul_le_mul_right h4 Q0
          have e1 : (H / 2 + 3) ^ 2 = H ^ 2 / 4 + 3 * H + 9 := by ring
          linarith
        have dz : dist z 0 ≤ W / 2 := by
          have h1 := dist_le_cost v pre 0 z w1.head w1.last
          change dist 0 z / μ ≤ _ at h1
          rw [div_le_iff₀ hμ0, mul_comm, dist_comm] at h1
          exact (h1.trans (mul_le_mul_of_nonneg_left preb hμ0.le)).trans preW
        have zim : |z.im| ≤ W / 2 := by
          rw [dist_zero_right] at dz
          exact (Complex.abs_im_le_norm z).trans dz
        have fim : |f.im| ≤ 3 / 4 * H * W := by
          have h1 : |(j : ℝ) * W| ≤ W := by
            have := abs_sub_abs_le_abs_sub ((j : ℝ) * W) z.im
            rw [abs_sub_comm] at rz
            linarith
          have h2 : |(k : ℝ) * W| ≤ (H / 2 + 4) * W := by
            rw [abs_mul, abs_of_pos W0]
            exact mul_le_mul_of_nonneg_right kb W0.le
          have e1 : f.im = (f.im - (j + k) * W) + j * W + k * W := by ring
          have h3 : |f.im| ≤ |f.im - (j + k) * W| + |(j : ℝ) * W| + |(k : ℝ) * W| := by
            conv_lhs => rw [e1]
            exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
          have h4 := mul_le_mul_of_nonneg_right (show 1 / 2 + 1 + (H / 2 + 4) ≤ 3 / 4 * H by
            linarith) W0.le
          linarith
        have HWpos : W ≤ H * W := le_mul_of_one_le_left W0.le (by linarith)
        rcases parts p pl with hp | hp | hp
        · have h1 := dist_start_le v w1 hp
          change dist 0 p ≤ μ * _ at h1
          have h2 := (h1.trans (mul_le_mul_of_nonneg_left preb hμ0.le)).trans preW
          rw [dist_zero_left] at h2
          have := (Complex.abs_im_le_norm p).trans h2
          linarith
        swap
        · have h1 := dist_start_le v w2 hp
          change dist f p ≤ μ * _ at h1
          have h2 := h1.trans (mul_le_mul_of_nonneg_left rest1 hμ0.le)
          rw [mul_one, dist_comm, dist_eq_norm] at h2
          have h3 := (Complex.abs_im_le_norm (p - f)).trans h2
          rw [Complex.sub_im] at h3
          have h4 := abs_sub_abs_le_abs_sub p.im f.im
          have h5 : μ ≤ W := aμ.trans aW
          have h6 := mul_le_mul_of_nonneg_right (show 1 ≤ H / 4 by linarith) W0.le
          have e1 : H / 4 * W = H * W - 3 / 4 * H * W := by ring
          linarith
        -- the point is on the middle part
        obtain ⟨i, hi, ei⟩ := List.mem_iff_getElem.1 hp
        set c1 : List ℂ := core.take (i + 1) with hc1
        set c2 : List ℂ := core.drop i with hc2
        have c1l : c1.getLast? = some p := by
          rw [hc1, List.getLast?_take, if_neg (by omega), Nat.add_sub_cancel,
            List.getElem?_eq_getElem hi, ei, Option.some_or]
        have c1h : c1.head? = some z := by
          rw [hc1, List.head?_take, if_neg (by omega), hh]
        have c2h : c2.head? = some p := by
          rw [hc2, List.head?_drop, List.getElem?_eq_getElem hi, ei]
        have c2l : c2.getLast? = some f := by
          rw [hc2, List.getLast?_drop, if_neg (by omega), hla]
        have split : pathLength c1 + pathLength c2 = pathLength core := by
          have e2 : c2 = p :: core.drop (i + 1) := by
            rw [hc2, List.drop_eq_getElem_cons hi, ei]
          rw [e2, ← Rate.pathLength_append c1 (core.drop (i + 1)) p c1l, hc1,
            List.take_append_drop]
        have pon : On E (ω w) p p := by
          rcases i.eq_zero_or_pos with h0 | h0
          · have : p = z := by
              rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega),
                Option.some.injEq] at hh
              rw [← ei, ← hh]
              congr 1
            rw [this]
            exact zon
          · have h1 := ch.getElem (i - 1) (by omega)
            have e2 : core[i - 1 + 1]'(by omega) = p := by
              rw [← ei]
              congr 1
              omega
            rw [e2] at h1
            exact On.right h1
        have dcore : ∀ p' ∈ core, dist p' 0 ≤ 5 / 4 * (μ * s) := by
          intro p' hp'
          have h1 := dist_le_pathLength_of_mem core z p' hh hp'
          have h2 := dist_triangle p' z 0
          rw [dist_comm z p'] at h1
          have h3 : cost ⟨E, ω w, n, μ, K⟩ pre + pathLength core / μ ≤ 5 / 4 * s := by linarith
          have h4 := mul_le_mul_of_nonneg_left h3 hμ0.le
          rw [mul_add, mul_div_cancel₀ _ hμ0.ne'] at h4
          have h5 : dist z 0 ≤ μ * cost ⟨E, ω w, n, μ, K⟩ pre := by
            have h6 := dist_le_cost v pre 0 z w1.head w1.last
            change dist 0 z / μ ≤ _ at h6
            rwa [div_le_iff₀ hμ0, mul_comm, dist_comm] at h6
          have e1 : μ * (5 / 4 * s) = 5 / 4 * (μ * s) := by ring
          linarith
        have e5 : 5 * μ * s = 5 * (μ * s) := by ring
        have near2 : ∀ p' ∈ core, dist p' 0 + 2 ≤ m := fun p' hp' => by
          have := dcore p' hp'
          linarith
        have zc : z ∈ core := List.mem_of_head? hh
        have fc : f ∈ core := List.mem_of_getLast? hla
        obtain ⟨u, w1v, uV, w1V, zu, -, du, dw1, rd1⟩ := walk_vertices (l := c1) gp hE σ10
          hAll (ch.take (i + 1)) c1h c1l pon (near2 z zc) (near2 p hp)
        obtain ⟨w2v, v', w2V, vV, -, vf, dw2, dv, rd2⟩ := walk_vertices (l := c2) gp hE σ10
          hAll (ch.drop i) c2h c2l fon (near2 p hp) (near2 f fc)
        have e4 : 4 * μ * s = 4 * (μ * s) := by ring
        have e3 : 3 * μ * s = 3 * (μ * s) := by ring
        have close : ∀ p0 p' : ℂ, p' ∈ core → dist p0 p' ≤ 8 * σ → dist p0 0 ≤ 3 * μ * s := by
          intro p0 p' hp' h
          have := dist_triangle p0 p' 0
          have := dcore p' hp'
          rw [hσ] at h
          linarith
        have u3 := close u z zc du
        have v3 := close v' f fc dv
        have w13 := close w1v p hp dw1
        have netg : ∀ p0 : ℂ, dist p0 0 ≤ 3 * μ * s →
            ∃ g ∈ sqr N, dist (netpt 0 g) p0 ≤ 2 := by
          intro p0 h
          refine exists_netpt ?_
          rw [← dist_eq_norm]
          have : 1 ≤ μ * s := one_le_mul_of_one_le_of_one_le hμ s11
          linarith
        have gG' : ∀ g ∈ sqr N, w ∉ Bs (netpt 0 g) := fun g hg' h =>
          gG (mem_iUnion₂.2 ⟨g, hg', h⟩)
        -- the two vertices near `p`
        have bridge : routeDist E (ω w) {w1v} {w2v} ≤ μ * (3 * a) := by
          obtain ⟨g0, hg0, near0⟩ := netg w1v w13
          have d12 : dist w1v w2v ≤ 16 * σ := by
            have := dist_triangle w1v p w2v
            rw [dist_comm p w2v] at this
            linarith
          have h1 := small w (netpt 0 g0) (gG' g0 hg0) w1v w1V w2v w2V
            (by rw [dist_comm]; linarith)
            (by
              have := dist_triangle w2v w1v (netpt 0 g0)
              rw [dist_comm w2v w1v, dist_comm w1v (netpt 0 g0)] at this
              rw [hσ] at d12
              linarith)
          rw [cst_eq w w1v w1V w2v w2V, div_le_iff₀ hμ0] at h1
          refine h1.trans ?_
          rw [mul_comm]
          refine mul_le_mul_of_nonneg_left ?_ hμ0.le
          rw [hσ] at d12
          linarith
        -- a shortest route between the two far vertices
        obtain ⟨r, hr', rlen⟩ := sh u v'
        have nu : nearest (ω w) u = {u} := nearest_self uV
        have nv : nearest (ω w) v' = {v'} := nearest_self vV
        rw [nu, nv] at hr' rlen
        have rsh : Shortest E (ω w) u v' r := ⟨hr', fun m' hm' => rlen ▸ routeDist_le hm'⟩
        have imfz : |f.im - z.im| ≤ (3 / 4 * H + 1 / 2) * W := by
          refine (abs_sub _ _).trans ?_
          have e1 : (3 / 4 * H + 1 / 2) * W = 3 / 4 * H * W + W / 2 := by ring
          linarith
        have duv : ‖v' - u - 1 * (s : ℂ)‖ ≤ 16 * σ + (3 / 4 * H + 1 / 2) * W := by
          have e1 : v' - u - 1 * (s : ℂ) = (v' - f) - (u - z) + (f - z - (s : ℂ)) := by ring
          have e2 : f - z - (s : ℂ) = ((f.im - z.im : ℝ) : ℂ) * Complex.I := by
            apply Complex.ext
            · simp [fre, zre, hs]
            · simp
          rw [e1]
          refine (norm_add_le _ _).trans ?_
          have h2 := norm_sub_le (v' - f) (u - z)
          rw [← dist_eq_norm v' f, ← dist_eq_norm u z] at h2
          rw [e2, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
          linarith
        have duv16 : 16 * σ + (3 / 4 * H + 1 / 2) * W ≤ s / 16 := by
          have h1 := mul_le_mul_of_nonneg_right
            (show 16 * (3 / 4 * H + 1 / 2 + 1) ≤ 1000 * (H + 10) by linarith) W0.le
          have e1 : 16 * (3 / 4 * H + 1 / 2 + 1) * W
              = 16 * ((3 / 4 * H + 1 / 2) * W) + 16 * W := by ring
          rw [hσ]
          linarith
        have vu_lo : s - s / 16 ≤ dist v' u := by
          have h1 := norm_sub_norm_le (s : ℂ) (v' - u)
          rw [Complex.norm_real, norm_of_nonneg s0.le,
            norm_sub_rev (s : ℂ) (v' - u), ← dist_eq_norm v' u] at h1
          rw [one_mul] at duv
          linarith
        have R0vu : R0 ≤ dist v' u := by
          rw [hR0]; linarith
        have dirv : ‖udir (v' - u) - 1‖ ≤ 1 / 8 := by
          refine (norm_udir_sub_le (e := 1) norm_one s0).trans ?_
          rw [div_le_iff₀ s0]
          linarith
        obtain ⟨gu, hgu, nearu⟩ := netg u u3
        have uhead : r.head? = some u := by
          obtain ⟨z0, hz0, h⟩ := hr'.head
          rwa [mem_singleton_iff.1 hz0] at h
        have vlast : r.getLast? = some v' := by
          obtain ⟨z0, hz0, h⟩ := hr'.last
          rwa [mem_singleton_iff.1 hz0] at h
        have fwd : ∀ z0 ∈ r, R0 ≤ dist z0 u → dist z0 u / 2 ≤ (z0 - u).re := by
          intro z0 hz0 hzu
          have h1 := hfree R0 R0R1 (ω w) (netpt 0 gu) u v' r uV
            (by rw [dist_comm, hR0]; linarith) rsh (hlow w _ (gG' gu hgu)) R0vu z0 hz0 hzu
          have h2 := norm_sub_le_norm_sub_add_norm_sub (udir (z0 - u)) (udir (v' - u)) 1
          have := le_re_of_udir (a := z0 - u) (e := 1) norm_one (by linarith)
          rwa [map_one, one_mul, ← dist_eq_norm] at this
        set Λ : List ℂ := z :: (r ++ [f]) with hΛ
        have rne : r ≠ [] := by
          rintro rfl
          simp at uhead
        have Λch : Λ.IsChain (On E (ω w)) := by
          rw [hΛ, List.isChain_cons]
          refine ⟨fun b hb => ?_, List.IsChain.append (adjOn w r hr'.mem hr'.chain)
            (List.isChain_singleton _) fun b hb b' hb' => ?_⟩
          · rw [List.head?_append, uhead, Option.some_or] at hb
            obtain rfl := Option.mem_some_iff.1 hb
            exact zu
          · rw [vlast] at hb
            obtain rfl := Option.mem_some_iff.1 hb
            obtain rfl := Option.mem_some_iff.1 hb'
            exact vf
        have Λlen : pathLength Λ = dist z u + pathLength r + dist v' f := by
          have h1 : pathLength (r ++ [f]) = pathLength r + dist v' f := by
            rw [Rate.pathLength_append r [f] v' vlast]
            simp [pathLength]
          have h2 : (r ++ [f]).head? = some u := by
            rw [List.head?_append, uhead, Option.some_or]
          rcases h3 : r ++ [f] with _ | ⟨b, t⟩
          · rw [h3] at h2
            simp at h2
          rw [h3, List.head?_cons, Option.some.injEq] at h2
          rw [hΛ, h3, pathLength, ← h3, h1, h2, add_assoc]
        have Λlast : Λ.getLast? = some f := by
          rw [hΛ, ← List.cons_append, List.getLast?_append, List.getLast?_singleton,
            Option.some_or]
        have rlen' : pathLength r ≤ 5 / 4 * (μ * s) := by
          have h1 := (abs_le.1 (big w gL u uV v' vV (by linarith) (by linarith))).2
          have h2 : cst E μ (ω w) u v' = pathLength r / μ := by
            rw [cst_eq w u uV v' vV, rlen]
          have h3 : dist u v' ≤ s + s / 16 := by
            have h4 := norm_le_norm_add_norm_sub' (v' - u) (1 * (s : ℂ))
            rw [one_mul, Complex.norm_real, norm_of_nonneg s0.le, ← dist_eq_norm,
              dist_comm] at h4
            rw [one_mul] at duv
            linarith
          rw [h2] at h1
          have h5 : pathLength r / μ ≤ 5 / 4 * s := by linarith
          rw [div_le_iff₀ hμ0] at h5
          linarith
        have Λnear : ∀ z0 ∈ Λ, dist z0 0 + 2 ≤ m := by
          intro z0 hz0
          rw [hΛ, List.mem_cons, List.mem_append, List.mem_singleton] at hz0
          rcases hz0 with rfl | hz0 | rfl
          · exact near2 _ zc
          swap
          · exact near2 _ fc
          have h1 := dist_le_pathLength_of_mem r u z0 uhead hz0
          have h2 := dist_triangle z0 u 0
          rw [dist_comm u z0] at h1
          have h3 : dist u 0 ≤ s / 100 := by
            have := dist_triangle u z 0
            rw [hσ] at du
            linarith
          linarith
        have ure : |u.re| ≤ 8 * σ := by
          have h1 := (Complex.abs_re_le_norm (u - z)).trans (dist_eq_norm u z ▸ du)
          rwa [Complex.sub_re, zre, sub_zero] at h1
        have ΛB : ∀ z0 ∈ Λ, z0.re ≤ 0 → dist z0 z ≤ R0 + 8 * σ := by
          intro z0 hz0 h0
          rw [hΛ, List.mem_cons, List.mem_append, List.mem_singleton] at hz0
          rcases hz0 with rfl | hz0 | rfl
          · rw [dist_self, hR0, hσ]; linarith
          swap
          · rw [fre] at h0
            linarith
          have h1 : dist z0 u ≤ R0 := by
            by_contra h
            have h2 := fwd z0 hz0 (le_of_lt (not_le.1 h))
            rw [Complex.sub_re] at h2
            have h3 := (abs_le.1 ure).1
            rw [hσ] at h3
            rw [hR0] at h
            linarith
          have := dist_triangle z0 u z
          linarith
        obtain ⟨f', fs', fre', ch'⟩ := face_walk (K := K) (s := z) hE v nn σ10 hAll Λch rfl
          Λlast zre.le fre.ge zre Λnear ΛB
        have Fle2 : F ≤ cost ⟨E, ω w, n, μ, K⟩ pre
            + (K * (dist z z + (R0 + 8 * σ) + 8 * σ) + pathLength Λ / μ) := by
          have c1' : Cheap ⟨E, ω w, n, μ, K⟩ 0 z (cost ⟨E, ω w, n, μ, K⟩ pre) :=
            ⟨⟨_, w1⟩, d_le_cost v w1⟩
          exact (toRight_le v 0 fs' fre').trans (c1'.trans v ch').2
        have excess : pathLength c1 + pathLength c2
            ≤ pathLength r + 16 * σ + μ * (K * a + 1) := by
          have h1 : K * (dist z z + (R0 + 8 * σ) + 8 * σ) ≤ K * a := by
            refine mul_le_mul_of_nonneg_left ?_ K0.le
            rw [dist_self, hR0, hσ]; linarith
          have h2 : pathLength Λ ≤ pathLength r + 16 * σ := by
            rw [Λlen, dist_comm z u]
            linarith
          have h3 := div_le_div_of_nonneg_right h2 hμ0.le
          have h4 : pathLength core / μ ≤ K * a + (pathLength r + 16 * σ) / μ + 1 := by linarith
          have h5 := mul_le_mul_of_nonneg_left h4 hμ0.le
          rw [mul_div_cancel₀ _ hμ0.ne', mul_add, mul_add, mul_div_cancel₀ _ hμ0.ne'] at h5
          rw [split, mul_add]
          linarith
        have tee : ∀ b b' : ℂ, b ∈ ω w → b' ∈ ω w →
            Rate.T E (ω w) b b' = routeDist E (ω w) {b} {b'} := fun b b' hb hb' => by
          unfold Rate.T
          rw [nearest_self hb, nearest_self hb']
        have through : Rate.T E (ω w) u w1v + Rate.T E (ω w) w1v v'
            ≤ Rate.T E (ω w) u v' + μ * ((K + 5) * a) := by
          have t3 := tri w1v w2v v' (by rw [nearest_self w2V]; exact subsingleton_singleton)
          rw [tee u w1v uV w1V, tee u v' uV vV, ← rlen]
          rw [tee w1v w2v w1V w2V, tee w2v v' w2V vV] at t3
          have h1 : 16 * σ + μ * (K * a + 1) + μ * (3 * a) ≤ μ * ((K + 5) * a) := by
            have h2 : 16 * σ + μ ≤ μ * (2 * a) := by
              have h3 := mul_le_mul_of_nonneg_right hμ a0.le
              rw [hσ]
              have e1 : μ * (2 * a) = μ * a + μ * a := by ring
              have h4 := mul_le_mul_of_nonneg_left (show 1 ≤ a by linarith) hμ0.le
              linarith
            have e1 : μ * ((K + 5) * a) = μ * (K * a) + μ * (3 * a) + μ * (2 * a) := by ring
            have e2 : μ * (K * a + 1) = μ * (K * a) + μ := by ring
            linarith
          linarith
        -- the tube
        set j' : ℤ := round (f.im / W) with hj'
        have rj : |f.im - j' * W| ≤ W / 2 := by
          have h1 := abs_sub_round (f.im / W)
          have e1 : f.im - (j' : ℝ) * W = (f.im / W - j') * W := by
            rw [sub_mul, div_mul_cancel₀ _ W0.ne']
          rw [e1, abs_mul, abs_of_pos W0]
          exact (mul_le_mul_of_nonneg_right h1 W0.le).trans_eq (by ring)
        have j'b : |(j' : ℝ)| ≤ 3 / 4 * H + 1 / 2 := by
          have h1 : |(j' : ℝ) * W| ≤ (3 / 4 * H + 1 / 2) * W := by
            have h2 := abs_sub_abs_le_abs_sub ((j' : ℝ) * W) f.im
            rw [abs_sub_comm] at rj
            have e1 : (3 / 4 * H + 1 / 2) * W = 3 / 4 * H * W + W / 2 := by ring
            linarith
          rw [abs_mul, abs_of_pos W0] at h1
          exact le_of_mul_le_mul_right h1 W0
        have j'H : |(j' : ℝ)| ≤ H + 1 := by linarith
        have j'J : j' ∈ Finset.Icc (-J) J := by
          have h1 := abs_le.1 (show |(j' : ℝ)| ≤ J by linarith)
          rw [Finset.mem_Icc]
          exact ⟨by exact_mod_cast h1.1, by exact_mod_cast h1.2⟩
        obtain ⟨⟨slo, shi⟩, Qlo, ⟨Wlo, Whi⟩, -⟩ := tube j' j'H
        have σ0 : 0 < σt j' := s0.trans_le slo
        have endp : 0 + e j' * (σt j' : ℂ) = ⟨s, j' * W⟩ := by
          rw [zero_add, he]
          exact div_mul_cancel₀ _ (by exact_mod_cast σ0.ne')
        refine gT (mem_iUnion₂.2 ⟨j', j'J, u, v', ?_, ?_, ?_, ?_, w1v, w1V, ?_, ?_⟩)
        · refine le_trans ?_ Wlo
          have := dist_triangle u z 0
          rw [hσ] at du
          linarith
        · rw [endp]
          refine le_trans ?_ Wlo
          have h1 : dist f (⟨s, j' * W⟩ : ℂ) ≤ W / 2 := by
            have e1 : f - (⟨s, j' * W⟩ : ℂ) = ((f.im - j' * W : ℝ) : ℂ) * Complex.I := by
              apply Complex.ext
              · simp [fre, hs]
              · simp
            rw [dist_eq_norm, e1, norm_mul, Complex.norm_I, mul_one, Complex.norm_real]
            exact rj
          have := dist_triangle v' f (⟨s, j' * W⟩ : ℂ)
          rw [hσ] at dv
          linarith
        · rw [nu]; exact subsingleton_singleton
        · rw [nv]; exact subsingleton_singleton
        · refine through.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ hμ0.le))
          refine le_trans ?_ Qlo
          have h1 : (K + 5) * a ≤ a * a := mul_le_mul_of_nonneg_right (by linarith) a0.le
          rw [← pow_two] at h1
          exact h1.trans aQ
        · refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left Whi H'0) ?_
          have e1 : H' * (cw * W) = H * W / 10 := by
            rw [hH']; field_simp
          have e2 : ((starRingEnd ℂ) (e j') * (w1v - 0)).im
              = (s * w1v.im - j' * W * w1v.re) / σt j' := by
            rw [sub_zero, he]
            dsimp only
            rw [map_div₀, Complex.conj_ofReal, div_mul_eq_mul_div, Complex.div_ofReal_im]
            congr 1
            simp [Complex.mul_im]
            ring
          rw [e1, e2, abs_div, abs_of_pos σ0, lt_div_iff₀ σ0]
          have wim : H * W - 8 * σ ≤ |w1v.im| := by
            have h1 := (Complex.abs_im_le_norm (w1v - p)).trans (dist_eq_norm w1v p ▸ dw1)
            rw [Complex.sub_im] at h1
            have h2 := abs_sub_abs_le_abs_sub p.im w1v.im
            rw [abs_sub_comm] at h1
            linarith
          have wre : |w1v.re| ≤ s + 8 * σ := by
            have h1 := (Complex.abs_re_le_norm (w1v - p)).trans (dist_eq_norm w1v p ▸ dw1)
            rw [Complex.sub_re] at h1
            have h2 := abs_sub_abs_le_abs_sub w1v.re p.re
            have h3 := strips p hp
            have h4 : |p.re| ≤ s := by
              rw [abs_of_nonneg h3.1]
              exact h3.2
            linarith
          have t1 : s * (H * W - 8 * σ) ≤ |s * w1v.im| := by
            rw [abs_mul, abs_of_pos s0]
            exact mul_le_mul_of_nonneg_left wim s0.le
          have t2 : |(j' : ℝ) * W * w1v.re| ≤ (3 / 4 * H + 1 / 2) * W * (s + 8 * σ) := by
            rw [abs_mul, abs_mul, abs_of_pos W0]
            exact mul_le_mul (mul_le_mul_of_nonneg_right j'b W0.le) wre (abs_nonneg _)
              (by positivity)
          have t3 := abs_sub_abs_le_abs_sub (s * w1v.im) ((j' : ℝ) * W * w1v.re)
          refine lt_of_lt_of_le ?_ ((sub_le_sub t1 t2).trans t3)
          have t4 : H * W / 10 * σt j' ≤ H * W / 10 * (2 * s) :=
            mul_le_mul_of_nonneg_left shi (by positivity)
          refine lt_of_le_of_lt t4 ?_
          have b1 : 8 * σ ≤ W / 50 := by rw [hσ]; linarith
          have b2 : 8 * σ ≤ s / 1000 := by rw [hσ]; linarith
          have b3 : s * (8 * σ) ≤ s * (W / 50) := mul_le_mul_of_nonneg_left b1 s0.le
          have b4 : (3 / 4 * H + 1 / 2) * W * (s + 8 * σ)
              ≤ (3 / 4 * H + 1 / 2) * W * (s + s / 1000) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          have sW : 0 < s * W := mul_pos s0 W0
          have key2 : H / 5 < H - 1 / 50 - (3 / 4 * H + 1 / 2) * (1001 / 1000) := by linarith
          have b6 := mul_lt_mul_of_pos_left key2 sW
          have e3 : s * (H * W - 8 * σ) = s * (H * W) - s * (8 * σ) := by ring
          have e4 : s * W * (H - 1 / 50 - (3 / 4 * H + 1 / 2) * (1001 / 1000))
              = s * (H * W) - s * (W / 50)
                - (3 / 4 * H + 1 / 2) * W * (s + s / 1000) := by ring
          have e5 : H * W / 10 * (2 * s) = s * W * (H / 5) := by ring
          linarith
      -- the probabilities
      have n1' : 0 ≤ Cb * S * exp (-c * H ^ 2) := mul_nonneg (mul_nonneg hCb.le S0) (exp_pos _).le
      have n2' : 0 ≤ Ce * exp (-c * H ^ 2) := mul_nonneg hCe.le (exp_pos _).le
      have n3' : 0 ≤ Ct * (1 / (2 * c) + 3) * exp (-c * H ^ 2) := by positivity
      have total : P Ev ≤ P (Bad ∪ Bm ∪ By ∪ Tu) := by
        refine measure_mono_ae ?_
        filter_upwards [incl] with w hw
        exact hw
      refine total.trans ((measure_union_le _ _).trans ((add_le_add ((measure_union_le _ _).trans
        (add_le_add ((measure_union_le _ _).trans (add_le_add PBad PBm)) PBy)) PTu).trans ?_))
      rw [← ENNReal.ofReal_add (δ0 s) n1', ← ENNReal.ofReal_add (add_nonneg (δ0 s) n1') n2',
        ← ENNReal.ofReal_add (add_nonneg (add_nonneg (δ0 s) n1') n2') n3']
      refine ENNReal.ofReal_le_ofReal ?_
      have hCC : Cb * S + Ce + Ct * (1 / (2 * c) + 3) ≤ C := by
        refine le_trans ?_ (le_max_right Ca Cc)
        rw [hCc]
        linarith
      have := mul_le_mul_of_nonneg_right hCC (exp_pos (-c * H ^ 2)).le
      rw [add_mul, add_mul] at this
      linarith
  -- large widths
  obtain ⟨s1, hs1⟩ := eventually_atTop.1 main
  set n1 : ℕ := max n2 ⌈s1⌉₊ with hn1
  have large : ∀ n : ℕ, n1 ≤ n → s1 ≤ (n : ℝ) := fun n hn =>
    (Nat.le_ceil s1).trans (by exact_mod_cast (le_max_right _ _).trans hn)
  refine ⟨C, c, pb / 2, cb / 2, lt_of_lt_of_le Ca0 (le_max_left _ _), c0, half_pos hpb,
    half_pos hcb, ⟨n1, fun n hn => ?_⟩, fun H hH ε hε => ?_⟩
  · exact (one n ((le_max_left _ _).trans hn) (hs1 _ (large n hn))).1
  have θ0 : (0 : ℝ) < (1 / (1000 * (1 + μ) * (H ^ 2 + 100))) ^ 2 := by
    have : 0 < 1000 * (1 + μ) * (H ^ 2 + 100) := by positivity
    positivity
  have t1 : ∀ᶠ s : ℝ in atTop, Rq q α s / s ≤ (1 / (1000 * (1 + μ) * (H ^ 2 + 100))) ^ 2 :=
    (tendsto_Rq_div (q := q) (α := α) hα.le (by linarith) hqo).eventually_le_const θ0
  have t2 : ∀ᶠ s : ℝ in atTop, δ s ≤ ε := by
    filter_upwards [δlim.eventually_le_const hε, eventually_ge_atTop (1 : ℝ)] with s h1 h2
    exact (le_mul_of_one_le_left (δ0 s) (one_le_pow₀ h2)).trans h1
  obtain ⟨s2, hs2⟩ := eventually_atTop.1 (t1.and t2)
  refine ⟨max n1 ⌈s2⌉₊, fun n hn => ?_⟩
  have hn' : n1 ≤ n := (le_max_left _ _).trans hn
  have h2 : s2 ≤ (n : ℝ) :=
    (Nat.le_ceil s2).trans (by exact_mod_cast (le_max_right _ _).trans hn)
  obtain ⟨a1, a2⟩ := hs2 _ h2
  refine ((one n ((le_max_left _ _).trans hn') (hs1 _ (large n hn'))).2 H hH a1).trans
    (ENNReal.ofReal_le_ofReal (add_le_add le_rfl a2))

end Ch2
end ProximityRoutesKPZ
