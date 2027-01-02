/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import FiniteRangeExclusion.Tasep.Contour
public import FiniteRangeExclusion.Tasep.AiryKernel
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Steepest descent

One integral over a circle gives the scaling limit of both factors of the kernel:
with `δ → 0`, `δ³ t → 2T`, `δ³ p → T/2`, `δ² (t/4 - p) → X` and `δ (t/2 - p + q) → D`,
the integral of `(2 - v)^p v^q e^(t(v-1)/2)` divided by `δ` tends to the contour integral
with the exponent `T w³/3 + X w² - D w`.
-/

@[expose] public section

set_option autoImplicit false

open Filter MeasureTheory Complex
open scoped Topology Real

namespace FiniteRangeExclusion.Tasep

open Airy

/-- The integrand. -/
noncomputable def coreFun (p : ℕ) (q : ℤ) (t r θ : ℝ) : ℂ :=
  (2 - circleMap 0 r θ) ^ p * circleMap 0 r θ ^ q * cexp (t * (circleMap 0 r θ - 1) / 2)

/-- The common integral. -/
noncomputable def core (p : ℕ) (q : ℤ) (t r : ℝ) : ℂ := avg (coreFun p q t r)

theorem F_eq_core {r : ℝ} (hr : 0 < r) (t : ℝ) (k : ℕ) (x : ℤ) :
    (F (-(k : ℤ)) t x : ℂ)
      = (-1) ^ k * (2 : ℂ) ^ x * cexp (-t / 2) * core k (-x - k) t r := by
  rw [F_neg_eq (half_pos hr) t k x, core, ← avg_const_mul]
  congr 1
  funext θ
  have h2 : circleMap 0 (r / 2) θ = circleMap 0 r θ / 2 := by
    simp only [circleMap_zero]
    push_cast
    ring
  rw [h2, coreFun]
  set v := circleMap 0 r θ
  have e1 : (v / 2 - 1) ^ k = (-1) ^ k * (2 - v) ^ k * ((2 : ℂ) ^ k)⁻¹ := by
    rw [← inv_pow, ← mul_pow, ← mul_pow]
    congr 1
    ring
  have e2 : (v / 2) ^ (-x - k) = v ^ (-x - k) * ((2 : ℂ) ^ x * (2 : ℂ) ^ k) := by
    rw [div_zpow, div_eq_mul_inv, ← zpow_neg]
    have : -(-x - (k : ℤ)) = x + k := by ring
    rw [this, zpow_add₀ (two_ne_zero), zpow_natCast]
  have e3 : cexp (t * (v / 2 - 1)) = cexp (-t / 2) * cexp (t * (v - 1) / 2) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  have hk : (2 : ℂ) ^ k ≠ 0 := pow_ne_zero _ two_ne_zero
  rw [e1, e2, e3]
  field_simp

set_option maxHeartbeats 6000000 in
/-- `Sbar` over a circle around `0`. -/
theorem Sbar_eq_zero_circle {r : ℝ} (h0 : 0 < r) (h1 : r < 1) (t : ℝ) (k : ℕ) (w v' : ℤ)
 :
    (Sbar t k w v' : ℂ) = (-1) ^ k * avg fun θ => (1 - circleMap 0 r θ) ^ (v' - w + k)
      * circleMap 0 r θ ^ (-(k : ℤ)) * cexp (t * circleMap 0 r θ) := by
  have hne : ∀ θ, (1 : ℂ) - circleMap 0 r θ ≠ 0 := by
    intro θ h
    rw [sub_eq_zero] at h
    have := congrArg norm h
    rw [norm_one, norm_circleMap_zero, abs_of_pos h0] at this
    linarith
  set J : ℕ → ℤ → ℂ := fun k x => (-1) ^ k * avg fun θ => (1 - circleMap 0 r θ) ^ (x + k)
    * circleMap 0 r θ ^ (-(k : ℤ)) * cexp (t * circleMap 0 r θ) with hJ
  have hc : ∀ (m j : ℤ), Continuous fun θ => (1 - circleMap 0 r θ) ^ m
      * circleMap 0 r θ ^ j * cexp (t * circleMap 0 r θ) := fun m j =>
    (((continuous_const.sub (continuous_circle r)).zpow₀ m fun θ => Or.inl (hne θ)).mul
      (continuous_circle_zpow h0.ne' j)).mul (continuous_const.mul (continuous_circle r)).cexp
  have hrec : ∀ (k : ℕ) (x : ℤ), J (k + 1) x - J (k + 1) (x - 1) = J k x := by
    intro k x
    simp only [hJ]
    rw [← mul_sub, ← avg_sub (hc _ _) (hc _ _), pow_succ, mul_assoc, ← avg_const_mul (-1)]
    congr 2
    funext θ
    have hu := circle_ne_zero h0.ne' θ
    have e1 : x + ((k + 1 : ℕ) : ℤ) = (x + k) + 1 := by
      push_cast
      ring
    have e2 : x - 1 + ((k + 1 : ℕ) : ℤ) = x + k := by
      push_cast
      ring
    have e3 : -(k : ℤ) = -((k + 1 : ℕ) : ℤ) + 1 := by
      push_cast
      ring
    rw [e1, e2, e3, zpow_add_one₀ (hne θ), zpow_add_one₀ hu]
    ring
  have hbd : ∀ k : ℕ, J k (-(k : ℤ)) = (Sbar t k w (w - k) : ℂ) := by
    intro k
    have e1 : J k (-(k : ℤ)) = ((-1) ^ k * (t ^ k / k.factorial : ℝ) : ℂ) := by
      simp only [hJ, neg_add_cancel, zpow_zero, one_mul]
      have h := pois_eq_avg h0 t (k : ℤ)
      have e : (fun θ => circleMap 0 r θ ^ (-(k : ℤ)) * cexp (t * circleMap 0 r θ))
          = fun θ => cexp t * (circleMap 0 r θ ^ (-(k : ℤ))
            * cexp (t * (circleMap 0 r θ - 1))) := by
        funext θ
        rw [mul_left_comm, ← Complex.exp_add]
        congr 2
        ring
      rw [e, avg_const_mul, ← h, pois_natCast]
      have h2 : cexp (t : ℂ) * cexp (-t) = 1 := by
        rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
      push_cast
      rw [← mul_assoc (cexp t), h2, one_mul]
    have e2 : Sbar t k w (w - k) = (-1) ^ k * (t ^ k / k.factorial) := by
      have hterm : ∀ s : ℕ, pois (-t) s * qb k (w - k + s - w)
          = if k ≤ s then pois (-t) s * (s.choose k) else 0 := by
        intro s
        have e : w - (k : ℤ) + s - w = s - k := by ring
        rw [e]
        have hq : ∀ (k s : ℕ), qb k ((s : ℤ) - k) = (s.choose k : ℝ) := by
          intro k s
          unfold qb
          have h1 : ∏ i ∈ Finset.range k, ((((s : ℤ) - k : ℤ) : ℝ) + i + 1)
              = (s.descFactorial k : ℝ) := by
            rw [Nat.descFactorial_eq_prod_range, Nat.cast_prod]
            rw [← Finset.prod_range_reflect (fun i => (((s - i : ℕ)) : ℝ)) k]
            by_cases h : k ≤ s
            · refine Finset.prod_congr rfl fun i hi => ?_
              rw [Finset.mem_range] at hi
              have e : s - (k - 1 - i) = s - k + i + 1 := by omega
              rw [e]
              push_cast [h]
              ring
            · have h2 : ∀ i ∈ Finset.range k, i = k - 1 - s →
                  ((((s : ℤ) - k : ℤ) : ℝ) + i + 1) = 0 := by
                intro i _ hi
                have e : (i : ℤ) = (k : ℤ) - 1 - s := by omega
                have e' : (i : ℝ) = (k : ℝ) - 1 - s := by exact_mod_cast e
                rw [e']
                push_cast
                ring
              have hm : k - 1 - s ∈ Finset.range k := Finset.mem_range.2 (by omega)
              rw [Finset.prod_eq_zero hm (h2 _ hm rfl)]
              refine (Finset.prod_eq_zero (i := 0) (Finset.mem_range.2 (by omega)) ?_).symm
              have : s - (k - 1 - 0) = 0 := by omega
              rw [this, Nat.cast_zero]
          have h2 : ∏ i ∈ Finset.range k, ((i : ℝ) + 1) = (k.factorial : ℝ) := by
            rw [← Finset.prod_range_add_one_eq_factorial, Nat.cast_prod]
            exact Finset.prod_congr rfl fun i _ => by push_cast; ring
          rw [Finset.prod_div_distrib, h1, h2, Nat.descFactorial_eq_factorial_mul_choose,
            Nat.cast_mul, mul_div_cancel_left₀]
          exact_mod_cast k.factorial_ne_zero
        rw [hq]
        split_ifs with h
        · rfl
        · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, mul_zero]
      have hsum : HasSum (fun s : ℕ => pois (-t) s * qb k (w - k + s - w))
          ((-1) ^ k * (t ^ k / k.factorial)) := by
        simp only [hterm]
        have hinj : Function.Injective fun j : ℕ => j + k := add_left_injective k
        refine (hinj.hasSum_iff fun s hs => ?_).1 ?_
        · refine if_neg fun h => hs ⟨s - k, ?_⟩
          simp only
          omega
        have h := (Real.summable_pow_div_factorial (-t)).hasSum
        have hexp : ∑' n : ℕ, (-t) ^ n / (n.factorial : ℝ) = Real.exp (-t) := by
          rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
        rw [hexp] at h
        have h2 := h.mul_left (Real.exp t * ((-t) ^ k / k.factorial))
        have e : Real.exp t * ((-t) ^ k / k.factorial) * Real.exp (-t)
            = (-1) ^ k * (t ^ k / k.factorial) := by
          rw [mul_right_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul, neg_pow,
            mul_div_assoc]
        rw [e] at h2
        refine h2.congr_fun fun j => ?_
        simp only [Function.comp, if_pos (Nat.le_add_left k j)]
        rw [pois_natCast, neg_neg, Nat.cast_choose ℝ (Nat.le_add_left k j), Nat.add_sub_cancel,
          pow_add]
        have h1 : ((j + k).factorial : ℝ) ≠ 0 := by exact_mod_cast (j + k).factorial_ne_zero
        have h3 : (j.factorial : ℝ) ≠ 0 := by exact_mod_cast j.factorial_ne_zero
        have h4 : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
        field_simp
      exact hsum.tsum_eq
    rw [e1, e2]
    push_cast
    ring
  have h00 : ∀ x : ℤ, J 0 x = 1 := by
    intro x
    simp only [hJ, pow_zero, one_mul, Nat.cast_zero, add_zero, neg_zero, zpow_zero, mul_one]
    have hd : DiffContOnCl ℂ (fun u : ℂ => (1 - u) ^ x * cexp (t * u))
        (Metric.ball 0 |r|) := by
      refine DifferentiableOn.diffContOnCl fun u hu => ?_
      have hu' : ‖u‖ ≤ r := by
        have := Metric.closure_ball_subset_closedBall hu
        rwa [mem_closedBall_zero_iff, abs_of_pos h0] at this
      have h1u : (1 : ℂ) - u ≠ 0 := by
        intro h
        rw [sub_eq_zero] at h
        rw [← h, norm_one] at hu'
        linarith
      exact (((differentiableAt_id.const_sub 1).zpow (Or.inl h1u)).mul
        (differentiableAt_id.const_mul (t : ℂ)).cexp).differentiableWithinAt
    have h := hd.circleAverage
    simp only [sub_zero, one_zpow, mul_zero, Complex.exp_zero, mul_one] at h
    rw [Real.circleAverage_def, Complex.real_smul] at h
    unfold avg
    push_cast at h
    exact h
  have hS : ∀ (k : ℕ) (x : ℤ), J k x = (Sbar t k w (w + x) : ℂ) := by
    intro k
    induction k with
    | zero =>
      intro x
      rw [h00 x]
      have : Sbar t 0 w (w + x) = 1 := by
        unfold Sbar Rop
        simp only [qb_zero, mul_one]
        have h := (Real.summable_pow_div_factorial (-t)).hasSum
        have hexp : ∑' n : ℕ, (-t) ^ n / (n.factorial : ℝ) = Real.exp (-t) := by
          rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
        rw [hexp] at h
        have h2 := h.mul_left (Real.exp t)
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h2
        refine (h2.congr_fun fun s => ?_).tsum_eq
        rw [pois_natCast, neg_neg]
      rw [this, Complex.ofReal_one]
    | succ k ih =>
      have hn : ∀ x : ℤ, Sbar t (k + 1) w (w + x) - Sbar t (k + 1) w (w + (x - 1))
          = Sbar t k w (w + x) := by
        intro x
        have h := congrFun (nabla_Rop (polyDeg_qb (k + 1) w) (-t)) (w + x)
        rw [nabla_qb_succ, nabla_apply] at h
        have e : w + (x - 1) = w + x - 1 := by ring
        unfold Sbar
        rw [e]
        exact h
      intro x
      set g : ℤ → ℂ := fun x => J (k + 1) x - (Sbar t (k + 1) w (w + x) : ℂ) with hg
      have hstep : ∀ u, g u = g (u - 1) := by
        intro u
        have h1 := hrec k u
        rw [ih u, ← hn u, Complex.ofReal_sub] at h1
        simp only [hg]
        linear_combination h1
      have hconst : ∀ a b : ℤ, g a = g b := by
        have h1 : ∀ a : ℤ, g a = g 0 := by
          intro a
          induction a using Int.induction_on with
          | zero => rfl
          | succ i ih' => rw [hstep (i + 1), add_sub_cancel_right, ih']
          | pred i ih' => rw [← hstep (-i), ih']
        intro a b
        rw [h1 a, h1 b]
      have h0g : g (-((k + 1 : ℕ) : ℤ)) = 0 := by
        simp only [hg]
        rw [hbd (k + 1), sub_eq_zero]
        rfl
      have := (hconst x _).trans h0g
      exact sub_eq_zero.1 this
  have := hS k (v' - w)
  have e : w + (v' - w) = v' := by ring
  rw [e] at this
  exact this.symm

theorem Sbar_eq_core {r : ℝ} (h0 : 0 < r) (h2 : r < 2) (t : ℝ) (k : ℕ) (w v' : ℤ)
    (hk : 0 ≤ v' - w + k) :
    (Sbar t k w v' : ℂ) = (-1) ^ k * (2 : ℂ) ^ (-(v' - w)) * cexp (t / 2)
      * core (v' - w + k).toNat (-(k : ℤ)) t r := by
  rw [Sbar_eq_zero_circle (half_pos h0) (by linarith) t k w v', core, mul_assoc, mul_assoc,
    ← avg_const_mul, ← avg_const_mul, ← avg_const_mul, ← avg_const_mul]
  refine congrArg avg (funext fun θ => ?_)
  have e0 : circleMap 0 (r / 2) θ = circleMap 0 r θ / 2 := by
    simp only [circleMap_zero]
    push_cast
    ring
  rw [e0, coreFun]
  set v := circleMap 0 r θ
  set n : ℕ := (v' - w + k).toNat with hn
  have hnz : v' - w + k = (n : ℤ) := by omega
  have e1 : (1 - v / 2) ^ (v' - w + k) = (2 - v) ^ n * ((2 : ℂ) ^ n)⁻¹ := by
    rw [hnz, zpow_natCast, ← inv_pow, ← mul_pow]
    congr 1
    ring
  have e2 : (v / 2) ^ (-(k : ℤ)) = v ^ (-(k : ℤ)) * (2 : ℂ) ^ k := by
    rw [div_zpow, div_eq_mul_inv, ← zpow_neg, neg_neg, zpow_natCast]
  have e3 : cexp (t * (v / 2)) = cexp (t / 2) * cexp (t * (v - 1) / 2) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  have e4 : (2 : ℂ) ^ (-(v' - w)) = (2 : ℂ) ^ k * ((2 : ℂ) ^ n)⁻¹ := by
    have : -(v' - w) = (k : ℤ) - n := by omega
    rw [this, zpow_sub₀ two_ne_zero, zpow_natCast, zpow_natCast, div_eq_mul_inv]
  rw [e1, e2, e3, e4]
  ring

/-! ## The limit -/

set_option maxHeartbeats 1600000 in
theorem norm_log_two_sub_exp {η : ℂ} (hη : ‖η‖ ≤ 1 / 8) :
    ‖Complex.log (2 - cexp η) + η + η ^ 2 + η ^ 3‖ ≤ 10 * ‖η‖ ^ 4 := by
  set n := ‖η‖ with hn
  have hn0 : 0 ≤ n := norm_nonneg _
  set p : ℂ := cexp η - 1 with hp
  set a : ℂ := η + η ^ 2 / 2 + η ^ 3 / 6 with ha
  have he : ‖p - a‖ ≤ n ^ 4 := by
    have h := Complex.exp_bound (x := η) (by linarith) (n := 4) (by norm_num)
    have e : cexp η - ∑ m ∈ Finset.range 4, η ^ m / (m.factorial : ℂ) = p - a := by
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, hp, ha, Nat.factorial]
      push_cast
      ring
    rw [e] at h
    refine h.trans (mul_le_of_le_one_right (by positivity) ?_)
    norm_num [Nat.factorial]
  have han : ‖a‖ ≤ 2 * n := by
    have h1 : ‖a‖ ≤ n + n ^ 2 / 2 + n ^ 3 / 6 := by
      refine (norm_add₃_le).trans (le_of_eq ?_)
      simp [hn]
    nlinarith [sq_nonneg n]
  have hpn : ‖p‖ ≤ 2 * n := by
    have h := Complex.norm_exp_sub_one_le (x := η) (by linarith)
    exact h
  have hp4 : ‖p‖ ≤ 1 / 4 := by linarith
  have h2 : (2 : ℂ) - cexp η = 1 + -p := by
    rw [hp]
    ring
  have hlog : ‖Complex.log (1 + -p) - Complex.logTaylor 4 (-p)‖ ≤ 6 * n ^ 4 := by
    have h := Complex.norm_log_sub_logTaylor_le 3 (z := -p) (by rw [norm_neg]; linarith)
    rw [norm_neg] at h
    refine h.trans ?_
    have h3 : (1 - ‖p‖)⁻¹ ≤ 4 / 3 := by
      rw [inv_le_comm₀ (by linarith) (by norm_num)]
      linarith
    have h4 : ‖p‖ ^ 4 ≤ 16 * n ^ 4 := by
      have := pow_le_pow_left₀ (norm_nonneg p) hpn 4
      nlinarith
    have h5 : ‖p‖ ^ 4 * (1 - ‖p‖)⁻¹ ≤ 16 * n ^ 4 * (4 / 3) :=
      mul_le_mul h4 h3 (inv_nonneg.2 (by linarith)) (by positivity)
    have h6 : (((3 : ℕ) : ℝ) + 1) = 4 := by norm_num
    rw [h6]
    have : 0 ≤ n ^ 4 := by positivity
    linarith
  have hT : Complex.logTaylor 4 (-p) = -(p + p ^ 2 / 2 + p ^ 3 / 3) := by
    simp only [Complex.logTaylor, Finset.sum_range_succ, Finset.sum_range_zero]
    push_cast
    ring
  have hdiff : ‖(p + p ^ 2 / 2 + p ^ 3 / 3) - (a + a ^ 2 / 2 + a ^ 3 / 3)‖ ≤ 2 * n ^ 4 := by
    have e : (p + p ^ 2 / 2 + p ^ 3 / 3) - (a + a ^ 2 / 2 + a ^ 3 / 3)
        = (p - a) * (1 + (p + a) / 2 + (p ^ 2 + p * a + a ^ 2) / 3) := by ring
    rw [e, norm_mul]
    have hq : ‖1 + (p + a) / 2 + (p ^ 2 + p * a + a ^ 2) / 3‖ ≤ 2 := by
      have ha4 : ‖a‖ ≤ 1 / 4 := by linarith
      have h1 : ‖(p + a) / 2‖ ≤ 1 / 4 := by
        rw [norm_div, Complex.norm_ofNat]
        have := norm_add_le p a
        linarith
      have h3 : ‖(p ^ 2 + p * a + a ^ 2) / 3‖ ≤ 1 / 4 := by
        rw [norm_div, Complex.norm_ofNat]
        have h4 := norm_add₃_le (a := p ^ 2) (b := p * a) (c := a ^ 2)
        rw [norm_pow, norm_mul, norm_pow] at h4
        nlinarith [norm_nonneg p, norm_nonneg a]
      have := norm_add₃_le (a := (1 : ℂ)) (b := (p + a) / 2) (c := (p ^ 2 + p * a + a ^ 2) / 3)
      rw [norm_one] at this
      linarith
    have := mul_le_mul he hq (norm_nonneg _) (by positivity)
    linarith
  have hpoly : ‖(a + a ^ 2 / 2 + a ^ 3 / 3) - (η + η ^ 2 + η ^ 3)‖ ≤ n ^ 4 := by
    have e : (a + a ^ 2 / 2 + a ^ 3 / 3) - (η + η ^ 2 + η ^ 3)
        = η ^ 4 * (19 / 24 + η / 2 + 2 / 9 * η ^ 2 + 5 / 72 * η ^ 3 + η ^ 4 / 72
          + η ^ 5 / 648) := by
      rw [ha]
      ring
    rw [e, norm_mul, norm_pow, ← hn]
    refine mul_le_of_le_one_right (by positivity) ?_
    have hk : ∀ k : ℕ, k ≠ 0 → n ^ k ≤ 1 / 8 := fun k hk =>
      (pow_le_of_le_one hn0 (by linarith) hk).trans hη
    refine (norm_add_le _ _).trans ?_
    refine le_trans (add_le_add ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
      (add_le_add ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)) le_rfl))
      le_rfl)) le_rfl) ?_
    simp only [norm_mul, norm_div, norm_pow, Complex.norm_ofNat, ← hn]
    have := hk 1 one_ne_zero
    rw [pow_one] at this
    linarith [hk 2 two_ne_zero, hk 3 three_ne_zero, hk 4 four_ne_zero, hk 5 (by norm_num)]
  have e : Complex.log (2 - cexp η) + η + η ^ 2 + η ^ 3
      = (Complex.log (1 + -p) - Complex.logTaylor 4 (-p))
        - ((p + p ^ 2 / 2 + p ^ 3 / 3) - (a + a ^ 2 / 2 + a ^ 3 / 3))
        - ((a + a ^ 2 / 2 + a ^ 3 / 3) - (η + η ^ 2 + η ^ 3)) := by
    rw [h2, hT]
    ring
  rw [e]
  refine (norm_sub_le _ _).trans (le_trans (add_le_add (norm_sub_le _ _) le_rfl) ?_)
  have : 0 ≤ n ^ 4 := by positivity
  linarith

/-- The exponent. -/
noncomputable def expo (p : ℕ) (q : ℤ) (t : ℝ) (η : ℂ) : ℂ :=
  p * Complex.log (2 - cexp η) + q * η + t * (cexp η - 1) / 2

theorem coreFun_eq_cexp (p : ℕ) (q : ℤ) (t : ℝ) {r : ℝ} (hr : 0 < r) (hr2 : r < 2) (θ : ℝ) :
    coreFun p q t r θ = cexp (expo p q t (Real.log r + θ * I)) := by
  have hv : cexp (Real.log r + θ * I) = circleMap 0 r θ := by
    rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hr, circleMap_zero]
  have hne : (2 : ℂ) - circleMap 0 r θ ≠ 0 := by
    intro h
    rw [sub_eq_zero] at h
    have := congrArg norm h
    rw [Complex.norm_ofNat, norm_circleMap_zero, abs_of_pos hr] at this
    linarith
  unfold coreFun expo
  rw [Complex.exp_add, Complex.exp_add, hv, Complex.exp_nat_mul, Complex.exp_log hne,
    Complex.exp_int_mul, hv]

theorem norm_coreFun_le (p : ℕ) (q : ℤ) {t r : ℝ} (hr : 0 < r) (hr2 : r < 2) (θ : ℝ) :
    ‖coreFun p q t r θ‖ ≤ (2 - r) ^ p * r ^ q * Real.exp (t * (r - 1) / 2)
      * Real.exp (-(r * (1 - Real.cos θ) * (t / 2 - 2 * p / (2 - r) ^ 2))) := by
  have h2r : 0 < 2 - r := by linarith
  have hre : (circleMap 0 r θ).re = r * Real.cos θ := by
    rw [circleMap_zero, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
  have hsq : ‖2 - circleMap 0 r θ‖ ^ 2 = (2 - r) ^ 2 + 4 * r * (1 - Real.cos θ) := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    have him : (circleMap 0 r θ).im = r * Real.sin θ := by
      rw [circleMap_zero, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
    simp only [Complex.sub_re, Complex.sub_im, hre, him, Complex.re_ofNat, Complex.im_ofNat]
    linear_combination r ^ 2 * Real.sin_sq_add_cos_sq θ
  set c : ℝ := 2 * r * (1 - Real.cos θ) / (2 - r) ^ 2 with hc
  have hle : ‖2 - circleMap 0 r θ‖ ≤ (2 - r) * Real.exp c := by
    have h1 : ‖2 - circleMap 0 r θ‖ ^ 2 ≤ ((2 - r) * Real.exp c) ^ 2 := by
      have h3 : 1 + 2 * c ≤ Real.exp c ^ 2 := by
        rw [sq, ← Real.exp_add, ← two_mul, add_comm]
        exact Real.add_one_le_exp _
      have h4 : (2 - r) ^ 2 * (1 + 2 * c) = (2 - r) ^ 2 + 4 * r * (1 - Real.cos θ) := by
        rw [hc]
        field_simp
        ring
      rw [hsq, mul_pow, ← h4]
      exact mul_le_mul_of_nonneg_left h3 (sq_nonneg _)
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 h1
  unfold coreFun
  rw [norm_mul, norm_mul, norm_pow, norm_zpow, norm_circleMap_zero, abs_of_pos hr,
    Complex.norm_exp]
  have hexp : (t * (circleMap 0 r θ - 1) / 2 : ℂ).re = t * (r * Real.cos θ - 1) / 2 := by
    rw [Complex.div_ofNat_re, Complex.re_ofReal_mul, Complex.sub_re, hre, Complex.one_re]
  rw [hexp]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (norm_nonneg _) hle p) (zpow_nonneg hr.le q)) (Real.exp_nonneg _)).trans
    (le_of_eq ?_)
  have e : Real.exp (t * (r * Real.cos θ - 1) / 2) * Real.exp (p * c)
      = Real.exp (t * (r - 1) / 2)
        * Real.exp (-(r * (1 - Real.cos θ) * (t / 2 - 2 * p / (2 - r) ^ 2))) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    rw [hc]
    field_simp
    ring
  rw [mul_pow, ← Real.exp_nat_mul]
  linear_combination ((2 - r) ^ p * r ^ q) * e

theorem norm_avg_le {f : ℝ → ℂ} {M : ℝ} (h : ∀ θ, ‖f θ‖ ≤ M) : ‖avg f‖ ≤ M := by
  have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 2 * π) (C := M)
    (f := f) fun θ _ => h θ
  have h2 : (0 : ℝ) < 2 * π := by positivity
  have h3 : ‖(2 * π : ℂ)⁻¹‖ = (2 * π)⁻¹ := by
    rw [norm_inv, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos]
  rw [sub_zero, abs_of_pos h2] at h1
  rw [avg, norm_mul, h3, inv_mul_le_iff₀ h2]
  linarith

/-- The uniform bound: the value of the integrand on the real axis. -/
theorem norm_core_le (p : ℕ) (q : ℤ) {t r : ℝ} (hr : 0 < r) (hr2 : r < 2)
    (hg : 2 * p / (2 - r) ^ 2 ≤ t / 2) :
    ‖core p q t r‖ ≤ (2 - r) ^ p * r ^ q * Real.exp (t * (r - 1) / 2) := by
  have h2 : 0 ≤ 2 - r := by linarith
  refine norm_avg_le fun θ => (norm_coreFun_le p q hr hr2 θ).trans ?_
  refine mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.2 (neg_nonpos.2 ?_))
  exact mul_nonneg (mul_nonneg hr.le (sub_nonneg.2 (Real.cos_le_one θ))) (sub_nonneg.2 hg)

/-- The average over `[-π, π]`, with the variable scaled. -/
theorem core_div_eq (p : ℕ) (q : ℤ) (t r : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    (δ : ℂ)⁻¹ * core p q t r
      = (2 * π : ℂ)⁻¹ * ∫ s in Set.Ioc (-(π / δ)) (π / δ), coreFun p q t r (δ * s) := by
  have hper : Function.Periodic (coreFun p q t r) (2 * π) := by
    intro θ
    unfold coreFun
    rw [periodic_circleMap 0 r θ]
  have h1 : ∫ θ in (0 : ℝ)..2 * π, coreFun p q t r θ
      = ∫ θ in (-π)..π, coreFun p q t r θ := by
    have h := Function.Periodic.intervalIntegral_add_eq hper 0 (-π)
    have e : -π + 2 * π = π := by ring
    rwa [zero_add, e] at h
  have hπ : -(π / δ) ≤ π / δ := by
    have : 0 ≤ π / δ := by positivity
    linarith
  rw [← intervalIntegral.integral_of_le hπ,
    intervalIntegral.integral_comp_mul_left (coreFun p q t r) hδ.ne']
  have e1 : δ * -(π / δ) = -π := by field_simp
  have e2 : δ * (π / δ) = π := by field_simp
  rw [e1, e2, core, avg, h1, Complex.real_smul]
  push_cast
  ring

variable {α : Type*} {l : Filter α}

/-- The hypotheses of the limit. -/
structure Scaling (l : Filter α) (δ : α → ℝ) (p : α → ℕ) (q : α → ℤ) (t : α → ℝ)
    (T X D : ℝ) : Prop where
  pos : ∀ᶠ i in l, 0 < δ i
  zero : Tendsto δ l (𝓝 0)
  time : Tendsto (fun i => δ i ^ 3 * t i) l (𝓝 (2 * T))
  pow : Tendsto (fun i => δ i ^ 3 * p i) l (𝓝 (T / 2))
  two : Tendsto (fun i => δ i ^ 2 * (t i / 4 - p i)) l (𝓝 X)
  one : Tendsto (fun i => δ i * (t i / 2 - p i + q i)) l (𝓝 D)

variable {δ : α → ℝ} {p : α → ℕ} {q : α → ℤ} {t : α → ℝ} {T X D : ℝ}

theorem Scaling.tendsto_ratio (h : Scaling l δ p q t T X D) (c s : ℝ) :
    Tendsto (fun i => (Real.log (1 - c * δ i) + (δ i * s : ℝ) * I) / (δ i : ℂ)) l
      (𝓝 (-c + s * I)) := by
  have hd : HasDerivAt (fun x : ℝ => Real.log (1 - c * x)) (-c) 0 := by
    have h1 : HasDerivAt (fun x : ℝ => 1 - c * x) (-c) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul c).const_sub 1
    simpa using h1.log (by simp)
  have hl : Tendsto (fun i => Real.log (1 - c * δ i) / δ i) l (𝓝 (-c)) := by
    have h2 := hd.tendsto_slope_zero
    have h3 : Tendsto δ l (𝓝[≠] 0) :=
      tendsto_nhdsWithin_iff.2 ⟨h.zero, h.pos.mono fun i hi => hi.ne'⟩
    refine (h2.comp h3).congr fun i => ?_
    simp [div_eq_inv_mul]
  have := (Complex.continuous_ofReal.tendsto _).comp hl
  have h4 := this.add_const ((s : ℂ) * I)
  rw [Complex.ofReal_neg] at h4
  refine h4.congr' (h.pos.mono fun i hi => ?_)
  have : (δ i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hi.ne'
  simp only [Function.comp]
  push_cast
  field_simp

/-- The exponent tends to the cubic. -/
theorem Scaling.tendsto_expo (h : Scaling l δ p q t T X D) (c s : ℝ) :
    Tendsto (fun i => expo (p i) (q i) (t i) (Real.log (1 - c * δ i) + (δ i * s : ℝ) * I)) l
      (𝓝 (phase T X D (c - s * I))) := by
  set η : α → ℂ := fun i => Real.log (1 - c * δ i) + (δ i * s : ℝ) * I with hη
  set ζ : α → ℂ := fun i => η i / (δ i : ℂ) with hζ
  have hζt : Tendsto ζ l (𝓝 (-c + s * I)) := h.tendsto_ratio c s
  have hδc : Tendsto (fun i => (δ i : ℂ)) l (𝓝 0) := by
    have := (Complex.continuous_ofReal.tendsto 0).comp h.zero
    rwa [Complex.ofReal_zero] at this
  have hηζ : ∀ᶠ i in l, η i = δ i * ζ i := h.pos.mono fun i hi => by
    have : (δ i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hi.ne'
    simp only [hζ]
    field_simp
  have hη0 : Tendsto η l (𝓝 0) := by
    have := hδc.mul hζt
    rw [zero_mul] at this
    exact this.congr' (hηζ.mono fun i hi => hi.symm)
  have hsmall : ∀ᶠ i in l, ‖η i‖ ≤ 1 / 8 := by
    have := hη0.norm
    rw [norm_zero] at this
    exact this.eventually_le_const (by norm_num)
  have hn4 : ∀ (a : α → ℝ) (A : ℝ), Tendsto (fun i => δ i ^ 3 * a i) l (𝓝 A) →
      ∀ (e : α → ℂ) (K : ℝ), (∀ᶠ i in l, ‖e i‖ ≤ K * ‖η i‖ ^ 4) →
      Tendsto (fun i => (a i : ℂ) * e i) l (𝓝 0) := by
    intro a A ha e K he
    refine squeeze_zero_norm' (a := fun i => |δ i ^ 3 * a i| * (K * (‖ζ i‖ ^ 4 * δ i))) ?_ ?_
    · filter_upwards [he, hηζ, h.pos] with i hi hz hp
      have e1 : ‖η i‖ = δ i * ‖ζ i‖ := by
        rw [hz, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos hp]
      refine (mul_le_mul_of_nonneg_left hi (abs_nonneg _)).trans (le_of_eq ?_)
      rw [e1]
      ring
    · have := ha.abs.mul (((hζt.norm.pow 4).mul h.zero).const_mul K)
      simpa using this
  have hR1 : Tendsto (fun i => (p i : ℂ)
      * (Complex.log (2 - cexp (η i)) + η i + η i ^ 2 + η i ^ 3)) l (𝓝 0) := by
    have := hn4 (fun i => (p i : ℝ)) _ h.pow
      (fun i => Complex.log (2 - cexp (η i)) + η i + η i ^ 2 + η i ^ 3) 10
      (hsmall.mono fun i hi => norm_log_two_sub_exp hi)
    simpa using this
  have hR2 : Tendsto (fun i => (t i : ℂ)
      * (cexp (η i) - 1 - η i - η i ^ 2 / 2 - η i ^ 3 / 6)) l (𝓝 0) := by
    refine hn4 t _ h.time _ 1 (hsmall.mono fun i hi => ?_)
    have h1 := Complex.exp_bound (x := η i) (by linarith) (n := 4) (by norm_num)
    have e : cexp (η i) - ∑ m ∈ Finset.range 4, η i ^ m / (m.factorial : ℂ)
        = cexp (η i) - 1 - η i - η i ^ 2 / 2 - η i ^ 3 / 6 := by
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
      push_cast
      ring
    rw [e] at h1
    rw [one_mul]
    refine h1.trans (mul_le_of_le_one_right (by positivity) ?_)
    norm_num [Nat.factorial]
  have hc1 := (Complex.continuous_ofReal.tendsto _).comp h.one
  have hc2 := (Complex.continuous_ofReal.tendsto _).comp h.two
  have hc3 : Tendsto (fun i => ((δ i ^ 3 * t i / 12 - δ i ^ 3 * p i : ℝ) : ℂ)) l
      (𝓝 ((2 * T / 12 - T / 2 : ℝ) : ℂ)) :=
    (Complex.continuous_ofReal.tendsto _).comp ((h.time.div_const 12).sub h.pow)
  have hmain := (((hc1.mul hζt).add (hc2.mul (hζt.pow 2))).add (hc3.mul (hζt.pow 3))).add
    (hR1.add (hR2.div_const 2))
  have hlim : (D : ℂ) * (-c + s * I) + (X : ℂ) * (-c + s * I) ^ 2
      + ((2 * T / 12 - T / 2 : ℝ) : ℂ) * (-c + s * I) ^ 3 + (0 + 0 / 2)
      = phase T X D (c - s * I) := by
    unfold phase
    push_cast
    ring
  rw [hlim] at hmain
  refine hmain.congr' (hηζ.mono fun i hi => ?_)
  have e : expo (p i) (q i) (t i) (η i) = expo (p i) (q i) (t i) (δ i * ζ i) := by rw [← hi]
  simp only [Function.comp]
  change _ = expo (p i) (q i) (t i) (η i)
  unfold expo
  rw [hi]
  push_cast
  ring

set_option maxHeartbeats 1600000 in
/-- **Steepest descent.** -/
theorem Scaling.tendsto_core [l.IsCountablyGenerated] (h : Scaling l δ p q t T X D) (hT : 0 < T)
    {c : ℝ} (hc : T ≤ T * c + X) (hc0 : 0 < c) :
    Tendsto (fun i => (δ i : ℂ)⁻¹ * core (p i) (q i) (t i) (1 - c * δ i)) l
      (𝓝 ((2 * π : ℂ)⁻¹ * lineInt T X D c)) := by
  have hcδ : Tendsto (fun i => c * δ i) l (𝓝 0) := by
    simpa using h.zero.const_mul c
  have hhalf : ∀ᶠ i in l, c * δ i ≤ 1 / 2 := hcδ.eventually_le_const (by norm_num)
  set M : ℝ := Real.exp ((phase T X D c).re + 1) with hM
  have hgap : ∀ᶠ i in l, T ≤ δ i ^ 2 * (t i / 2 - 2 * p i / (2 - (1 - c * δ i)) ^ 2) := by
    have h1 : Tendsto (fun i => 2 * (δ i ^ 2 * (t i / 4 - p i))
        + 2 * (δ i ^ 3 * p i) * (c * (2 + c * δ i) / (1 + c * δ i) ^ 2)) l
        (𝓝 (2 * X + 2 * (T / 2) * (c * (2 + 0) / (1 + 0) ^ 2))) :=
      (h.two.const_mul 2).add ((h.pow.const_mul 2).mul
        (((hcδ.const_add 2).const_mul c).div ((hcδ.const_add 1).pow 2) (by norm_num)))
    have h2 : T < 2 * X + 2 * (T / 2) * (c * (2 + 0) / (1 + 0) ^ 2) := by
      have : 2 * (T / 2) * (c * (2 + 0) / (1 + 0) ^ 2) = 2 * (T * c) := by ring
      rw [this]
      linarith
    filter_upwards [h1.eventually_const_le h2, h.pos] with i hi hp
    have hne : 1 + c * δ i ≠ 0 := by
      have : 0 < c * δ i := mul_pos hc0 hp
      positivity
    have e : 2 - (1 - c * δ i) = 1 + c * δ i := by ring
    rw [e]
    refine hi.trans (le_of_eq ?_)
    field_simp
    ring
  have hzero : ∀ᶠ i in l, (expo (p i) (q i) (t i) (Real.log (1 - c * δ i) + (δ i * 0 : ℝ) * I)).re
      ≤ (phase T X D c).re + 1 := by
    have h1 := (Complex.continuous_re.tendsto _).comp (h.tendsto_expo c 0)
    rw [Complex.ofReal_zero, zero_mul, sub_zero] at h1
    exact h1.eventually_le_const (lt_add_one _)
  have hint : ∀ᶠ i in l, ∀ s, ‖Set.indicator (Set.Ioc (-(π / δ i)) (π / δ i))
      (fun s => coreFun (p i) (q i) (t i) (1 - c * δ i) (δ i * s)) s‖
      ≤ M * Real.exp (-(T / π ^ 2) * s ^ 2) := by
    filter_upwards [h.pos, hhalf, hgap, hzero] with i hp h2 hg hz s
    set r : ℝ := 1 - c * δ i with hr
    have hr0 : 1 / 2 ≤ r := by rw [hr]; linarith
    have hr2 : r < 2 := by
      have : 0 < c * δ i := mul_pos hc0 hp
      rw [hr]; linarith
    rw [Set.indicator_apply]
    split_ifs with hs
    swap
    · rw [norm_zero]
      positivity
    have hθ : |δ i * s| ≤ π := by
      rw [abs_mul, abs_of_pos hp]
      have : |s| ≤ π / δ i := abs_le.2 ⟨hs.1.le, hs.2⟩
      rw [le_div_iff₀ hp] at this
      linarith
    have hM0 : (2 - r) ^ (p i) * r ^ (q i) * Real.exp (t i * (r - 1) / 2) ≤ M := by
      have hr0' : 0 < r := by linarith
      have e1 : coreFun (p i) (q i) (t i) r 0
          = (((2 - r) ^ (p i) * r ^ (q i) * Real.exp (t i * (r - 1) / 2) : ℝ) : ℂ) := by
        unfold coreFun
        have : circleMap 0 r 0 = r := by simp [circleMap_zero]
        rw [this]
        push_cast
        ring
      have e2 := coreFun_eq_cexp (p i) (q i) (t i) hr0' hr2 0
      rw [e1] at e2
      have e3 := congrArg norm e2
      rw [Complex.norm_real, Complex.norm_exp, Real.norm_eq_abs] at e3
      have hpos : 0 ≤ (2 - r) ^ (p i) * r ^ (q i) * Real.exp (t i * (r - 1) / 2) := by
        have : 0 ≤ 2 - r := by linarith
        positivity
      rw [abs_of_nonneg hpos] at e3
      rw [e3, hM]
      refine Real.exp_le_exp.2 ?_
      rw [mul_zero] at hz
      exact hz
    refine (norm_coreFun_le (p i) (q i) (by linarith) hr2 _).trans ?_
    refine mul_le_mul hM0 (Real.exp_le_exp.2 ?_) (Real.exp_nonneg _) (Real.exp_nonneg _)
    have hcos := Real.cos_le_one_sub_mul_cos_sq hθ
    have h1 : 2 / π ^ 2 * (δ i * s) ^ 2 ≤ 1 - Real.cos (δ i * s) := by linarith
    set G := t i / 2 - 2 * p i / (2 - r) ^ 2 with hG
    have hG0 : 0 ≤ G := by
      have h3 : 0 ≤ δ i ^ 2 * G := hT.le.trans hg
      exact nonneg_of_mul_nonneg_right h3 (pow_pos hp 2)
    have h4 : T / π ^ 2 * s ^ 2 ≤ r * (1 - Real.cos (δ i * s)) * G := by
      have h5 : 1 / 2 * (2 / π ^ 2 * (δ i * s) ^ 2) * G ≤ r * (1 - Real.cos (δ i * s)) * G := by
        refine mul_le_mul_of_nonneg_right ?_ hG0
        exact mul_le_mul hr0 h1 (by positivity) (by linarith)
      refine le_trans ?_ h5
      have e : 1 / 2 * (2 / π ^ 2 * (δ i * s) ^ 2) * G = (δ i ^ 2 * G) * (s ^ 2 / π ^ 2) := by ring
      have e' : T / π ^ 2 * s ^ 2 = T * (s ^ 2 / π ^ 2) := by ring
      rw [e, e']
      exact mul_le_mul_of_nonneg_right hg (by positivity)
    rw [neg_mul]
    exact neg_le_neg h4
  have hlim : ∀ s : ℝ, Tendsto (fun i => Set.indicator (Set.Ioc (-(π / δ i)) (π / δ i))
      (fun s => coreFun (p i) (q i) (t i) (1 - c * δ i) (δ i * s)) s) l
      (𝓝 (cexp (phase T X D (c - s * I)))) := by
    intro s
    refine ((Complex.continuous_exp.tendsto _).comp (h.tendsto_expo c s)).congr' ?_
    have hbig : ∀ᶠ i in l, δ i * (|s| + 1) ≤ π := by
      have := h.zero.mul_const (|s| + 1)
      rw [zero_mul] at this
      exact this.eventually_le_const Real.pi_pos
    filter_upwards [h.pos, hhalf, hbig] with i hp h2 hb
    have hr0 : 0 < 1 - c * δ i := by linarith
    have hr2 : 1 - c * δ i < 2 := by
      have : 0 < c * δ i := mul_pos hc0 hp
      linarith
    have hs : s ∈ Set.Ioc (-(π / δ i)) (π / δ i) := by
      have h1 : |s| + 1 ≤ π / δ i := by
        rw [le_div_iff₀ hp]
        linarith
      have h3 := abs_le.1 (le_refl |s|)
      exact ⟨by linarith, by linarith⟩
    rw [Set.indicator_of_mem hs, coreFun_eq_cexp _ _ _ hr0 hr2]
    rfl
  have hdct : Tendsto (fun i => ∫ s, Set.indicator (Set.Ioc (-(π / δ i)) (π / δ i))
      (fun s => coreFun (p i) (q i) (t i) (1 - c * δ i) (δ i * s)) s) l
      (𝓝 (∫ s : ℝ, cexp (phase T X D (c - s * I)))) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun s => M * Real.exp (-(T / π ^ 2) * s ^ 2)) (.of_forall fun i => ?_)
      (hint.mono fun i hi => .of_forall hi)
      ((integrable_exp_neg_mul_sq (div_pos hT (pow_pos Real.pi_pos 2))).const_mul M)
      (.of_forall hlim)
    refine (Continuous.aestronglyMeasurable ?_).indicator measurableSet_Ioc
    unfold coreFun
    have hv : Continuous fun s => circleMap 0 (1 - c * δ i) (δ i * s) :=
      (continuous_circle _).comp (continuous_const.mul continuous_id)
    by_cases hr : 1 - c * δ i = 0
    · simp only [hr, circleMap_zero_radius, Function.const_apply]
      exact continuous_const
    · refine (((continuous_const.sub hv).pow _).mul (hv.zpow₀ _ fun s => Or.inl ?_)).mul
        (((continuous_const.mul (hv.sub continuous_const)).div_const _).cexp)
      exact circle_ne_zero hr _
  have hline : ∫ s : ℝ, cexp (phase T X D (c - s * I)) = lineInt T X D c := by
    unfold lineInt
    rw [← integral_neg_eq_self (integrand T X D c)]
    congr 1
    funext s
    unfold integrand
    push_cast
    rw [neg_mul, ← sub_eq_add_neg]
  rw [hline] at hdct
  refine (hdct.const_mul (2 * π : ℂ)⁻¹).congr' (h.pos.mono fun i hp => ?_)
  dsimp only
  rw [core_div_eq _ _ _ _ hp, integral_indicator measurableSet_Ioc]

/-- The limit is the kernel `S`. -/
theorem Scaling.tendsto_core_S [l.IsCountablyGenerated] (h : Scaling l δ p q t T X D)
    (hT : 0 < T) :
    Tendsto (fun i => ((δ i : ℂ)⁻¹ * core (p i) (q i) (t i) (1 - line T X * δ i)).re) l
      (𝓝 (S T X D)) := by
  have hl : line T X = |X| / T + 1 := if_neg hT.ne'
  have hc0 : 0 < line T X := by rw [hl]; positivity
  have hc : T ≤ T * line T X + X := by
    have e : T * line T X = |X| + T := by
      rw [hl]
      field_simp
    have := neg_abs_le X
    linarith
  have h1 := (Complex.continuous_re.tendsto _).comp (h.tendsto_core hT hc hc0)
  have e : ((2 * π : ℂ)⁻¹ * lineInt T X D (line T X)).re = S T X D := by
    have : (2 * π : ℂ)⁻¹ = (((2 * π)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
    rw [this, Complex.re_ofReal_mul, S, div_eq_inv_mul]
  rwa [e] at h1

end FiniteRangeExclusion.Tasep
