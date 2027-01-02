/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FiniteRangeExclusion.Tasep.MQRKernel
public import Mathlib.Analysis.Complex.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# The two factors of the kernel as integrals over circles

* `F_neg_eq`: the Poisson difference `F (-k) t x` over a circle around `0`.
* `Sbar_eq`: the polynomial `Sbar t k w v'` over a circle around `1`.
-/

@[expose] public section

set_option autoImplicit false

open Finset MeasureTheory Complex
open scoped Nat Real

namespace FiniteRangeExclusion.Tasep

/-- The mean over `[0, 2π]`. -/
noncomputable def avg (f : ℝ → ℂ) : ℂ := (2 * π : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..2 * π, f θ

theorem avg_sub {f g : ℝ → ℂ} (hf : Continuous f) (hg : Continuous g) :
    avg (fun θ => f θ - g θ) = avg f - avg g := by
  unfold avg
  rw [intervalIntegral.integral_sub (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _),
    mul_sub]

theorem avg_const_mul (c : ℂ) (f : ℝ → ℂ) : avg (fun θ => c * f θ) = c * avg f := by
  unfold avg
  rw [intervalIntegral.integral_const_mul]
  ring

theorem avg_const (c : ℂ) : avg (fun _ => c) = c := by
  unfold avg
  rw [intervalIntegral.integral_const, sub_zero, Complex.real_smul]
  have : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  push_cast
  field_simp

theorem continuous_circle (r : ℝ) : Continuous fun θ => circleMap 0 r θ := continuous_circleMap 0 r

theorem circle_ne_zero {r : ℝ} (hr : r ≠ 0) (θ : ℝ) : circleMap 0 r θ ≠ 0 :=
  (circleMap_ne_center hr)

theorem continuous_circle_zpow {r : ℝ} (hr : r ≠ 0) (m : ℤ) :
    Continuous fun θ => circleMap 0 r θ ^ m :=
  (continuous_circle r).zpow₀ m fun θ => Or.inl (circle_ne_zero hr θ)

theorem avg_circle_zpow {r : ℝ} (hr : r ≠ 0) (m : ℤ) :
    avg (fun θ => circleMap 0 r θ ^ m) = if m = 0 then 1 else 0 := by
  split_ifs with h
  · simp only [h, zpow_zero, avg_const]
  have hc : (m : ℂ) * I ≠ 0 := mul_ne_zero (Int.cast_ne_zero.2 h) I_ne_zero
  have e : ∀ θ : ℝ, circleMap 0 r θ ^ m = (r : ℂ) ^ m * cexp ((m : ℂ) * I * θ) := by
    intro θ
    rw [circleMap_zero, mul_zpow, ← Complex.exp_int_mul]
    congr 2
    ring
  have h2 : cexp ((m : ℂ) * I * ((2 * π : ℝ) : ℂ)) = 1 := by
    have : (m : ℂ) * I * ((2 * π : ℝ) : ℂ) = (m : ℂ) * (2 * π * I) := by
      push_cast
      ring
    rw [this]
    exact Complex.exp_int_mul_two_pi_mul_I m
  unfold avg
  simp only [e]
  rw [intervalIntegral.integral_const_mul, integral_exp_mul_complex hc, h2]
  simp

/-- Term by term integration with constant bounds. -/
theorem hasSum_avg {F : ℕ → ℝ → ℂ} {f : ℝ → ℂ} (b : ℕ → ℝ) (hF : ∀ n, Continuous (F n))
    (hb : ∀ n θ, ‖F n θ‖ ≤ b n) (hs : Summable b) (hf : ∀ θ, HasSum (fun n => F n θ) (f θ)) :
    HasSum (fun n => avg (F n)) (avg f) := by
  refine HasSum.mul_left _ ?_
  exact intervalIntegral.hasSum_integral_of_dominated_convergence (fun n _ => b n)
    (fun n => (hF n).aestronglyMeasurable) (fun n => .of_forall fun θ _ => hb n θ)
    (.of_forall fun _ _ => hs) intervalIntegrable_const (.of_forall fun θ _ => hf θ)

theorem hasSum_cexp (z : ℂ) : HasSum (fun n : ℕ => z ^ n / (n ! : ℂ)) (cexp z) := by
  have := NormedSpace.expSeries_div_hasSum_exp z
  rwa [← Complex.exp_eq_exp_ℂ] at this

theorem pois_eq_avg {r : ℝ} (hr : 0 < r) (t : ℝ) (x : ℤ) :
    (pois t x : ℂ) = avg fun θ =>
      circleMap 0 r θ ^ (-x) * cexp (t * (circleMap 0 r θ - 1)) := by
  set w : ℝ → ℂ := fun θ => circleMap 0 r θ with hw
  set G : ℕ → ℝ → ℂ := fun n θ => cexp (-t) * ((t : ℂ) ^ n / n ! * w θ ^ ((n : ℤ) - x)) with hG
  have hw0 : ∀ θ, w θ ≠ 0 := fun θ => circle_ne_zero hr.ne' θ
  have hnorm : ∀ θ, ‖w θ‖ = r := by
    intro θ
    rw [hw]
    exact (norm_circleMap_zero r θ).trans (abs_of_pos hr)
  have h : HasSum (fun n => avg (G n)) (avg fun θ => w θ ^ (-x) * cexp (t * (w θ - 1))) := by
    refine hasSum_avg (fun n => Real.exp (-t) * (|t| ^ n / n ! * (r ^ n * r ^ (-x))))
      (fun n => ?_) (fun n θ => ?_) ?_ (fun θ => ?_)
    · exact continuous_const.mul
        (continuous_const.mul (continuous_circle_zpow hr.ne' _))
    · simp only [hG, norm_mul, norm_div, norm_pow, norm_zpow, hnorm, Complex.norm_natCast,
        Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp, Complex.neg_re, Complex.ofReal_re]
      rw [sub_eq_add_neg, zpow_add₀ hr.ne', zpow_natCast]
    · refine Summable.mul_left _ ?_
      refine ((Real.summable_pow_div_factorial (|t| * r)).mul_right (r ^ (-x))).congr fun n => ?_
      rw [mul_pow]
      ring
    · have h1 := (hasSum_cexp (t * w θ)).mul_left (cexp (-t) * w θ ^ (-x))
      have e : w θ ^ (-x) * cexp (t * (w θ - 1))
          = cexp (-t) * w θ ^ (-x) * cexp (t * w θ) := by
        rw [mul_sub, mul_one, sub_eq_add_neg, Complex.exp_add]
        ring
      rw [e]
      refine h1.congr_fun fun n => ?_
      simp only [hG]
      rw [sub_eq_add_neg, zpow_add₀ (hw0 θ), zpow_natCast, mul_pow]
      ring
  have hterm : ∀ n : ℕ, avg (G n)
      = if (n : ℤ) = x then cexp (-t) * ((t : ℂ) ^ n / n !) else 0 := by
    intro n
    simp only [hG]
    rw [avg_const_mul, avg_const_mul, avg_circle_zpow hr.ne']
    by_cases hn : (n : ℤ) = x
    · rw [if_pos (by omega), if_pos hn, mul_one]
    · rw [if_neg (by omega), if_neg hn, mul_zero, mul_zero]
  refine HasSum.unique ?_ h
  simp only [hterm]
  unfold pois
  split_ifs with hx
  · have e : x = (x.toNat : ℤ) := (Int.toNat_of_nonneg hx).symm
    have h2 := hasSum_single (f := fun n : ℕ =>
        if (n : ℤ) = x then cexp (-t) * ((t : ℂ) ^ n / n !) else 0) x.toNat
      fun n hn => if_neg (by omega)
    rw [if_pos e.symm] at h2
    convert h2 using 1
    push_cast
    ring
  · have : ∀ n : ℕ, (if (n : ℤ) = x then cexp (-t) * ((t : ℂ) ^ n / n !) else 0) = 0 :=
      fun n => if_neg (by omega)
    simp only [this, Complex.ofReal_zero]
    exact hasSum_zero

/-- **The Poisson differences over a circle around `0`.** -/
theorem F_neg_eq {r : ℝ} (hr : 0 < r) (t : ℝ) (k : ℕ) (x : ℤ) :
    (F (-(k : ℤ)) t x : ℂ) = avg fun θ =>
      (circleMap 0 r θ - 1) ^ k * circleMap 0 r θ ^ (-x - k)
        * cexp (t * (circleMap 0 r θ - 1)) := by
  induction k generalizing x with
  | zero =>
    simp only [pow_zero, one_mul, Nat.cast_zero, neg_zero, sub_zero]
    exact pois_eq_avg hr t x
  | succ k ih =>
    have e1 : -((k + 1 : ℕ) : ℤ) = -(k : ℤ) - 1 := by
      push_cast
      ring
    have hc : ∀ m : ℤ, Continuous fun θ => (circleMap 0 r θ - 1) ^ k * circleMap 0 r θ ^ m
        * cexp (t * (circleMap 0 r θ - 1)) := fun m =>
      ((((continuous_circle r).sub continuous_const).pow k).mul
        (continuous_circle_zpow hr.ne' m)).mul
        (continuous_const.mul ((continuous_circle r).sub continuous_const)).cexp
    rw [e1, ← F_sub_F, Complex.ofReal_sub, ih x, ih (x + 1), ← avg_sub (hc _) (hc _)]
    congr 1
    funext θ
    have hw := circle_ne_zero hr.ne' θ
    have e2 : -x - (k : ℤ) = (-x - ((k + 1 : ℕ) : ℤ)) + 1 := by
      push_cast
      ring
    have e3 : -(x + 1) - (k : ℤ) = -x - ((k + 1 : ℕ) : ℤ) := by
      push_cast
      ring
    rw [e3, e2, zpow_add_one₀ hw, pow_succ]
    ring

/-- The circle of radius `ρ` around `1`. -/
noncomputable def around (ρ θ : ℝ) : ℂ := 1 - circleMap 0 ρ θ

section Around

variable {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1)
include h0 h1

omit h1 in
theorem norm_circle_pos (θ : ℝ) : ‖circleMap 0 ρ θ‖ = ρ :=
  (norm_circleMap_zero ρ θ).trans (abs_of_pos h0)

theorem le_norm_around (θ : ℝ) : 1 - ρ ≤ ‖around ρ θ‖ := by
  have := norm_sub_norm_le (1 : ℂ) (circleMap 0 ρ θ)
  rwa [norm_one, norm_circle_pos h0] at this

theorem around_ne_zero (θ : ℝ) : around ρ θ ≠ 0 := by
  rw [← norm_pos_iff]
  exact (sub_pos.2 h1).trans_le (le_norm_around h0 h1 θ)

theorem continuous_around_zpow (m : ℤ) : Continuous fun θ => around ρ θ ^ m :=
  (continuous_const.sub (continuous_circle ρ)).zpow₀ m fun θ => Or.inl (around_ne_zero h0 h1 θ)

/-- The binomial polynomial over a circle around `1`. -/
theorem qb_eq_avg (k : ℕ) (x : ℤ) :
    (qb k x : ℂ) = avg fun θ => around ρ θ ^ (-x - 1) * circleMap 0 ρ θ ^ (-(k : ℤ)) := by
  set I' : ℕ → ℤ → ℂ := fun k x =>
    avg fun θ => around ρ θ ^ (-x - 1) * circleMap 0 ρ θ ^ (-(k : ℤ)) with hI
  have hc : ∀ (k : ℕ) (x : ℤ),
      Continuous fun θ => around ρ θ ^ (-x - 1) * circleMap 0 ρ θ ^ (-(k : ℤ)) :=
    fun k x => (continuous_around_zpow h0 h1 _).mul (continuous_circle_zpow h0.ne' _)
  have hrec : ∀ (k : ℕ) (x : ℤ), I' (k + 1) x - I' (k + 1) (x - 1) = I' k x := by
    intro k x
    simp only [hI]
    rw [← avg_sub (hc _ _) (hc _ _)]
    congr 1
    funext θ
    have hz := around_ne_zero h0 h1 θ
    have hu := circle_ne_zero h0.ne' θ
    have e1 : -(x - 1) - 1 = (-x - 1) + 1 := by ring
    have e2 : -(k : ℤ) = -((k + 1 : ℕ) : ℤ) + 1 := by
      push_cast
      ring
    rw [e1, e2, zpow_add_one₀ hz, zpow_add_one₀ hu, around]
    ring
  have hbd : ∀ k : ℕ, I' (k + 1) (-1) = 0 := by
    intro k
    simp only [hI, neg_neg, sub_self, zpow_zero, one_mul]
    rw [avg_circle_zpow h0.ne', if_neg (by omega)]
  have h00 : ∀ x : ℤ, I' 0 x = 1 := by
    intro x
    simp only [hI, Nat.cast_zero, neg_zero, zpow_zero, mul_one]
    have hd : DiffContOnCl ℂ (fun u : ℂ => (1 - u) ^ (-x - 1)) (Metric.ball 0 |ρ|) := by
      refine DifferentiableOn.diffContOnCl fun u hu => ?_
      have hu' : ‖u‖ ≤ ρ := by
        have := Metric.closure_ball_subset_closedBall hu
        rwa [mem_closedBall_zero_iff, abs_of_pos h0] at this
      have : (1 : ℂ) - u ≠ 0 := by
        intro h
        rw [sub_eq_zero] at h
        rw [← h, norm_one] at hu'
        linarith
      exact ((differentiableAt_id.const_sub 1).zpow (Or.inl this)).differentiableWithinAt
    have h := hd.circleAverage
    simp only [sub_zero, one_zpow] at h
    rw [Real.circleAverage_def, Complex.real_smul] at h
    unfold avg around
    push_cast at h
    exact h
  have hI' : ∀ (k : ℕ) (x : ℤ), I' k x = (qb k x : ℂ) := by
    intro k
    induction k with
    | zero => intro x; rw [h00, qb_zero, Complex.ofReal_one]
    | succ k ih =>
      intro x
      have h := eq_of_nabla_eq_zero (p := fun x => (I' (k + 1) x).re - qb (k + 1) x)
      have h' := eq_of_nabla_eq_zero (p := fun x => (I' (k + 1) x).im)
      have hd : ∀ u : ℤ, I' (k + 1) u - I' (k + 1) (u - 1) = (qb (k + 1) u : ℂ)
          - (qb (k + 1) (u - 1) : ℂ) := by
        intro u
        rw [hrec, ih, ← Complex.ofReal_sub, qb_sub]
      have hre : nabla (fun x => (I' (k + 1) x).re - qb (k + 1) x) = 0 := by
        funext u
        have := congrArg Complex.re (hd u)
        simp only [Complex.sub_re, Complex.ofReal_re] at this
        simp only [nabla_apply, Pi.zero_apply]
        linarith
      have him : nabla (fun x => (I' (k + 1) x).im) = 0 := by
        funext u
        have := congrArg Complex.im (hd u)
        simp only [Complex.sub_im, Complex.ofReal_im, sub_self] at this
        simp only [nabla_apply, Pi.zero_apply]
        exact this
      have e1 := h hre (-1) x
      have e2 := h' him (-1) x
      simp only [hbd, qb_neg_one, Complex.zero_re, Complex.zero_im, sub_zero] at e1 e2
      refine Complex.ext ?_ ?_
      · rw [Complex.ofReal_re]
        linarith
      · rw [Complex.ofReal_im]
        exact e2
  exact (hI' k x).symm

/-- **The polynomial `Sbar` over a circle around `1`.** -/
theorem Sbar_eq (t : ℝ) (k : ℕ) (w v' : ℤ) :
    (Sbar t k w v' : ℂ) = avg fun θ => around ρ θ ^ (-(v' - w) - 1) * circleMap 0 ρ θ ^ (-(k : ℤ))
      * cexp (t * (1 - (around ρ θ)⁻¹)) := by
  set G : ℕ → ℝ → ℂ := fun s θ => (pois (-t) s : ℂ)
    * (around ρ θ ^ (-(v' + s - w) - 1) * circleMap 0 ρ θ ^ (-(k : ℤ))) with hG
  have hr1 : 0 < 1 - ρ := sub_pos.2 h1
  have hpois : ∀ s : ℕ, (pois (-t) s : ℂ) = cexp t * ((-t : ℂ) ^ s / s !) := by
    intro s
    rw [pois_natCast]
    push_cast
    rw [neg_neg]
  have hsplit : ∀ (s : ℕ) θ, around ρ θ ^ (-(v' + s - w) - 1)
      = around ρ θ ^ (-(v' - w) - 1) * ((around ρ θ)⁻¹) ^ s := by
    intro s θ
    have e : -(v' + (s : ℤ) - w) - 1 = (-(v' - w) - 1) + -(s : ℤ) := by ring
    rw [e, zpow_add₀ (around_ne_zero h0 h1 θ), zpow_neg, zpow_natCast, inv_pow]
  set B : ℝ := (1 - ρ)⁻¹ with hB
  have hBpos : 0 ≤ B := inv_nonneg.2 hr1.le
  have hzinv : ∀ θ, ‖(around ρ θ)⁻¹‖ ≤ B := by
    intro θ
    rw [norm_inv]
    exact inv_anti₀ hr1 (le_norm_around h0 h1 θ)
  have hmax : ∀ (m : ℤ) θ, ‖around ρ θ ^ m‖ ≤ max ((1 - ρ) ^ m) ((1 + ρ) ^ m) := by
    intro m θ
    rw [norm_zpow]
    have hlo := le_norm_around h0 h1 θ
    have hhi : ‖around ρ θ‖ ≤ 1 + ρ := by
      have := norm_sub_le (1 : ℂ) (circleMap 0 ρ θ)
      rwa [norm_one, norm_circle_pos h0] at this
    rcases le_total 0 m with hm | hm
    · exact le_max_of_le_right (zpow_le_zpow_left₀ hm (norm_nonneg _) hhi)
    · obtain ⟨n, rfl⟩ : ∃ n : ℕ, m = -(n : ℤ) := ⟨(-m).toNat, by omega⟩
      refine le_max_of_le_left ?_
      rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
      exact inv_anti₀ (pow_pos hr1 _) (pow_le_pow_left₀ hr1.le hlo _)
  set C : ℝ := max ((1 - ρ) ^ (-(v' - w) - 1)) ((1 + ρ) ^ (-(v' - w) - 1)) with hC
  have h : HasSum (fun s => avg (G s)) (avg fun θ => around ρ θ ^ (-(v' - w) - 1)
      * circleMap 0 ρ θ ^ (-(k : ℤ)) * cexp (t * (1 - (around ρ θ)⁻¹))) := by
    refine hasSum_avg (fun s => Real.exp t * (|t| ^ s / s !) * (C * B ^ s * ρ ^ (-(k : ℤ))))
      (fun s => ?_) (fun s θ => ?_) ?_ (fun θ => ?_)
    · exact continuous_const.mul
        ((continuous_around_zpow h0 h1 _).mul (continuous_circle_zpow h0.ne' _))
    · simp only [hG]
      rw [norm_mul, norm_mul, hpois, norm_mul, norm_div, norm_pow, norm_neg,
        Complex.norm_natCast, Complex.norm_exp, Complex.ofReal_re, Complex.norm_real,
        Real.norm_eq_abs, hsplit, norm_mul, norm_pow, norm_zpow (circleMap 0 ρ θ),
        norm_circle_pos h0]
      have h2 := hmax (-(v' - w) - 1) θ
      have h3 := pow_le_pow_left₀ (norm_nonneg _) (hzinv θ) s
      gcongr
    · have := (Real.summable_pow_div_factorial (|t| * B)).mul_left
        (Real.exp t * C * ρ ^ (-(k : ℤ)))
      refine this.congr fun s => ?_
      rw [mul_pow]
      ring
    · have h2 := (hasSum_cexp (-t * (around ρ θ)⁻¹)).mul_left
        (cexp t * (around ρ θ ^ (-(v' - w) - 1) * circleMap 0 ρ θ ^ (-(k : ℤ))))
      have e : around ρ θ ^ (-(v' - w) - 1) * circleMap 0 ρ θ ^ (-(k : ℤ))
            * cexp (t * (1 - (around ρ θ)⁻¹))
          = cexp t * (around ρ θ ^ (-(v' - w) - 1) * circleMap 0 ρ θ ^ (-(k : ℤ)))
            * cexp (-t * (around ρ θ)⁻¹) := by
        have e' : (t : ℂ) * (1 - (around ρ θ)⁻¹) = t + -t * (around ρ θ)⁻¹ := by ring
        rw [e', Complex.exp_add]
        ring
      rw [e]
      refine h2.congr_fun fun s => ?_
      simp only [hG]
      rw [hpois, hsplit, mul_pow]
      ring
  have hterm : ∀ s : ℕ, avg (G s) = ((pois (-t) s * qb k (v' + s - w) : ℝ) : ℂ) := by
    intro s
    simp only [hG]
    rw [avg_const_mul, ← qb_eq_avg h0 h1, Complex.ofReal_mul]
  have hsum : Summable fun s : ℕ => pois (-t) s * qb k (v' + s - w) :=
    summable_Rop (polyDeg_qb k w) (-t) v'
  simp only [hterm] at h
  exact (Complex.hasSum_ofReal.2 hsum.hasSum).unique h

end Around

end FiniteRangeExclusion.Tasep
