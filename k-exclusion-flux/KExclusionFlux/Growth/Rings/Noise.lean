/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import KExclusionFlux.Growth.Rings.Covariance

/-!
# How much noise the clocks make

Finitely many clocks with nonnegative rates ring up to the time `T`.  `gain r f i y` is by how much
a ring of clock `i` in the state `y` raises the mean of `f` after the further time `r`, and
`meanGain q r f i x` is the mean of this at the time `q`, for the start `x`.  By the formula for the
covariance (`integral_influence`):

* `integral_sq_sum_meanGain_le`, `mul_sq_div_le_variance`: the variance of `f` at the time `T` is
  at least the integral over `q` of `(sum of rate * meanGain) ^ 2 / (sum of the rates)`, both sums
  over any set of clocks, which can depend on `q`.  So a few clocks that together raise the mean of
  `f` make much noise.
* `mul_le_variance`: the same with the sum of `rate * meanGain ^ 2` over all clocks.
* `covariance_le_integral`: if a ring of any clock raises `f` and `g` by numbers between zero and
  one, whatever rings later (`UnitRaise`), then the covariance of `f` and `g` lies between zero and
  the integral of the sum of `rate * min (meanGain of f) (meanGain of g)`.  So functions with
  different sources of noise are nearly uncorrelated.
* `semi_cube_mul_nonneg`, `semi_cube_mul_le_integral`: for the third power of the deviation of `f`
  and the deviation of `g` the same holds with the square root of the minimum, and the factor
  `3 * √(mean of (|deviation of f| + 1) ^ 4)`.
* `semi_abs_sq_le`, `semi_abs_pow_four_le`: the second and fourth moment of the deviation of `f`
  from these mixed moments and from the moments of `g - f - a`, for any number `a`.
-/

@[expose] public section

set_option autoImplicit false

open Filter Finset MeasureTheory
open scoped Topology

namespace KExclusionFlux.Growth.Rings

variable {Ω I : Type*} [Fintype I] {R : Rings Ω I} {f g : Ω → ℝ}

/-! ### Sums, and the variance -/

omit [Fintype I] in
theorem tame_sub_const (hf : R.Tame f) (a : ℝ) : R.Tame fun y ↦ f y - a := by
  have h1 := Variance.tame_add hf (tame_const (-a))
  simpa only [← sub_eq_add_neg] using h1

/-- The mean of a finite sum. -/
theorem semi_finsetSum {κ : Type*} (s : Finset κ) {f : κ → Ω → ℝ} (hf : ∀ a ∈ s, R.Tame (f a))
    (t : ℝ) (x : Ω) : R.semi t (fun y ↦ ∑ a ∈ s, f a y) x = ∑ a ∈ s, R.semi t (f a) x := by
  have h : HasSum (fun l : List I ↦ ∑ a ∈ s, R.weight t l * f a (R.run x l))
      (∑ a ∈ s, R.semi t (f a) x) :=
    hasSum_sum fun a ha ↦ ((hf a ha).summable t x).hasSum
  rw [← h.tsum_eq]
  exact tsum_congr fun l ↦ mul_sum _ _ _

/-- The mean of a function times the deviation of another one. -/
theorem semi_mul_sub_mean (hf : R.Tame f) (hg : R.Tame g) (t : ℝ) (x : Ω) :
    R.semi t (fun y ↦ f y * (g y - R.semi t g x)) x =
      R.semi t (fun y ↦ f y * g y) x - R.semi t f x * R.semi t g x := by
  obtain ⟨b, hb⟩ : ∃ b, b = R.semi t g x := ⟨_, rfl⟩
  have e : (fun y ↦ f y * (g y - b)) = fun y ↦ f y * g y + -b * f y := by
    funext y
    ring
  rw [← hb, e, Variance.semi_add_fun (hf.mul hg) (Variance.tame_mul_left hf (-b)),
    Variance.semi_mul_left]
  ring

/-- The mean of the product of two deviations is the covariance. -/
theorem semi_deviations (hf : R.Tame f) (hg : R.Tame g) (t : ℝ) (x : Ω) :
    R.semi t (fun y ↦ (f y - R.semi t f x) * (g y - R.semi t g x)) x =
      R.semi t (fun y ↦ f y * g y) x - R.semi t f x * R.semi t g x := by
  obtain ⟨a, ha⟩ : ∃ a, a = R.semi t f x := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = R.semi t g x := ⟨_, rfl⟩
  have e : (fun y ↦ (f y - a) * (g y - b)) = fun y ↦ f y * (g y - b) + (-a * g y + a * b) := by
    funext y
    ring
  have h1 : R.Tame fun y ↦ -a * g y + a * b :=
    Variance.tame_add (Variance.tame_mul_left hg (-a)) (tame_const (a * b))
  have h2 : R.Tame fun y ↦ f y * (g y - b) := hf.mul (tame_sub_const hg b)
  have h4 : R.semi t (fun y ↦ -a * g y + a * b) x = -a * b + a * b := by
    rw [Variance.semi_add_fun (Variance.tame_mul_left hg (-a)) (tame_const (a * b)),
      Variance.semi_mul_left, semi_const, ← hb]
  rw [← ha, ← hb, e, Variance.semi_add_fun h2 h1, h4, neg_mul, neg_add_cancel, add_zero, hb,
    semi_mul_sub_mean hf hg, ← hb, ← ha]

/-- The square of the mean is at most the mean of the square, for tame functions. -/
theorem sq_semi_le_semi_mul_self (hR : R.Nonneg) {t : ℝ} (ht : 0 ≤ t) (hf : R.Tame f) (x : Ω) :
    R.semi t f x ^ 2 ≤ R.semi t (fun y ↦ f y * f y) x := by
  have h1 := tame_sub_const hf (R.semi t f x)
  have h3 := semi_le_semi hR ht (tame_const 0) (h1.mul h1) (fun y ↦ mul_self_nonneg _) x
  rw [semi_const, semi_deviations hf hf] at h3
  rw [sq]
  linarith

/-! ### What a ring adds to a later mean -/

/-- By how much a ring of clock `i` in the state `y` raises the mean of `f` after the further
time `r`. -/
noncomputable def gain (R : Rings Ω I) (r : ℝ) (f : Ω → ℝ) (i : I) (y : Ω) : ℝ :=
  R.semi r f (R.move i y) - R.semi r f y

/-- The mean of `gain r f i` at the time `q`. -/
noncomputable def meanGain (R : Rings Ω I) (q r : ℝ) (f : Ω → ℝ) (i : I) (x : Ω) : ℝ :=
  R.semi q (R.gain r f i) x

theorem evenlyTame_gain (hf : R.Tame f) (T q : ℝ) (i : I) (x : Ω) :
    R.EvenlyTame (𝓝 q) (fun r ↦ R.gain (T - r) f i) x := by
  have h1 := hf.evenly_semi (eventually_abs_sub_le T q) x
  exact (h1.move i).sub h1

theorem tame_gain (hf : R.Tame f) (r : ℝ) (i : I) : R.Tame (R.gain r f i) := by
  have h1 := EvenlyTame.tame (fun x ↦ evenlyTame_gain hf r 0 i x) (pure_le_nhds 0)
  simpa only [sub_zero] using h1

theorem continuous_meanGain (hf : R.Tame f) (T : ℝ) (i : I) (x : Ω) :
    Continuous fun q ↦ R.meanGain q (T - q) f i x :=
  continuous_iff_continuousAt.2 fun q ↦ tendsto_semi tendsto_id (evenlyTame_gain hf T q i x)
    fun y ↦ ((continuous_semi_sub hf T (R.move i y)).sub (continuous_semi_sub hf T y)).tendsto q

/-- The mean of `influence`, clock by clock. -/
theorem semi_influence (hf : R.Tame f) (hg : R.Tame g) (q r : ℝ) (x : Ω) :
    R.semi q (R.influence (R.semi r f) (R.semi r g)) x =
      ∑ i, R.rate i * R.semi q (fun y ↦ R.gain r f i y * R.gain r g i y) x := by
  have h1 := semi_finsetSum (R := R) univ
    (f := fun i y ↦ R.rate i * (R.gain r f i y * R.gain r g i y))
    (fun i _ ↦ Variance.tame_mul_left ((tame_gain hf r i).mul (tame_gain hg r i)) _) q x
  refine Eq.trans ?_ (h1.trans (sum_congr rfl fun i _ ↦ Variance.semi_mul_left R q _ _ x))
  rfl

theorem continuous_sum_semi_gain (hf : R.Tame f) (hg : R.Tame g) (T : ℝ) (x : Ω) :
    Continuous fun q ↦
      ∑ i, R.rate i * R.semi q (fun y ↦ R.gain (T - q) f i y * R.gain (T - q) g i y) x :=
  (continuous_semi_influence hf hg T x).congr fun q ↦ semi_influence hf hg q (T - q) x

/-- The covariance, clock by clock. -/
theorem integral_sum_semi_gain (hf : R.Tame f) (hg : R.Tame g) (T : ℝ) (x : Ω) :
    ∫ q in (0 : ℝ)..T,
        ∑ i, R.rate i * R.semi q (fun y ↦ R.gain (T - q) f i y * R.gain (T - q) g i y) x =
      R.semi T (fun y ↦ f y * g y) x - R.semi T f x * R.semi T g x := by
  rw [← integral_influence hf hg T x]
  exact intervalIntegral.integral_congr fun q _ ↦ (semi_influence hf hg q (T - q) x).symm

/-! ### A lower bound for the variance -/

/-- At one time: a set of clocks that together raise the mean of `f` makes much noise. -/
theorem sq_sum_meanGain_le (hR : R.Nonneg) (hf : R.Tame f) {q : ℝ} (hq : 0 ≤ q) (r : ℝ)
    (B : Finset I) (x : Ω) :
    (∑ i ∈ B, R.rate i * R.meanGain q r f i x) ^ 2 ≤ (∑ i ∈ B, R.rate i) *
      ∑ i, R.rate i * R.semi q (fun y ↦ R.gain r f i y * R.gain r f i y) x := by
  have h1 : (∑ i ∈ B, R.rate i * R.meanGain q r f i x) ^ 2 ≤
      (∑ i ∈ B, R.rate i) * ∑ i ∈ B, R.rate i * R.meanGain q r f i x ^ 2 :=
    sum_sq_le_sum_mul_sum_of_sq_le_mul B (fun i _ ↦ hR i)
      (fun i _ ↦ mul_nonneg (hR i) (sq_nonneg _)) fun i _ ↦ le_of_eq (by ring)
  have h2 : ∀ i, R.rate i * R.meanGain q r f i x ^ 2 ≤
      R.rate i * R.semi q (fun y ↦ R.gain r f i y * R.gain r f i y) x := fun i ↦
    mul_le_mul_of_nonneg_left (sq_semi_le_semi_mul_self hR hq (tame_gain hf r i) x) (hR i)
  have h3 : ∑ i ∈ B, R.rate i * R.meanGain q r f i x ^ 2 ≤
      ∑ i, R.rate i * R.semi q (fun y ↦ R.gain r f i y * R.gain r f i y) x :=
    (sum_le_sum fun i _ ↦ h2 i).trans (sum_le_sum_of_subset_of_nonneg (subset_univ B)
      fun i _ _ ↦ (mul_nonneg (hR i) (sq_nonneg _)).trans (h2 i))
  exact h1.trans (mul_le_mul_of_nonneg_left h3 (sum_nonneg fun i _ ↦ hR i))

/-- **A lower bound for the variance.**  The set `B q` of clocks can depend on the time `q` in any
way.  But if the integrand is not measurable for this choice, then the integral is zero by
convention, and the bound says nothing.  `mul_sq_div_le_variance` asks for a bound at every time
instead and does not have this problem. -/
theorem integral_sq_sum_meanGain_le (hR : R.Nonneg) (hf : R.Tame f) {T : ℝ} (hT : 0 ≤ T)
    (B : ℝ → Finset I) (x : Ω) :
    ∫ q in (0 : ℝ)..T, (∑ i ∈ B q, R.rate i * R.meanGain q (T - q) f i x) ^ 2 /
        ∑ i ∈ B q, R.rate i ≤
      R.semi T (fun y ↦ (f y - R.semi T f x) * (f y - R.semi T f x)) x := by
  rw [semi_deviations hf hf, ← integral_sum_semi_gain hf hf, intervalIntegral.integral_of_le hT,
    intervalIntegral.integral_of_le hT]
  have hG := (continuous_sum_semi_gain hf hf T x).intervalIntegrable (μ := volume) 0 T
  refine integral_mono_of_nonneg (ae_of_all _ fun q ↦ ?_) hG.1
    (ae_restrict_of_forall_mem measurableSet_Ioc fun q hq ↦ ?_)
  · exact div_nonneg (sq_nonneg _) (sum_nonneg fun i _ ↦ hR i)
  · have h1 := sq_sum_meanGain_le hR hf hq.1.le (T - q) (B q) x
    have h2 : 0 ≤ ∑ i, R.rate i *
        R.semi q (fun y ↦ R.gain (T - q) f i y * R.gain (T - q) f i y) x :=
      sum_nonneg fun i _ ↦ mul_nonneg (hR i)
        ((sq_nonneg _).trans (sq_semi_le_semi_mul_self hR hq.1.le (tame_gain hf (T - q) i) x))
    exact div_le_of_le_mul₀ (sum_nonneg fun i _ ↦ hR i) h2 (h1.trans_eq (mul_comm _ _))

/-- **A lower bound for the variance, with constants.**  At every time there are clocks with rates
that add up to at most `N` and that together raise the mean of `f` at least at the speed `a`. -/
theorem mul_sq_div_le_variance (hR : R.Nonneg) (hf : R.Tame f) {T a N : ℝ} (hT : 0 ≤ T)
    (ha : 0 ≤ a) (hN : 0 < N) {x : Ω}
    (h : ∀ q ∈ Set.Icc 0 T, ∃ B : Finset I, ∑ i ∈ B, R.rate i ≤ N ∧
      a ≤ ∑ i ∈ B, R.rate i * R.meanGain q (T - q) f i x) :
    T * (a ^ 2 / N) ≤ R.semi T (fun y ↦ (f y - R.semi T f x) * (f y - R.semi T f x)) x := by
  have h1 : ∫ _ in (0 : ℝ)..T, a ^ 2 / N ≤ ∫ q in (0 : ℝ)..T,
      ∑ i, R.rate i * R.semi q (fun y ↦ R.gain (T - q) f i y * R.gain (T - q) f i y) x := by
    refine intervalIntegral.integral_mono_on hT (continuous_const.intervalIntegrable 0 T)
      ((continuous_sum_semi_gain hf hf T x).intervalIntegrable 0 T) fun q hq ↦ ?_
    obtain ⟨B, h2, h3⟩ := h q hq
    have h4 := sq_sum_meanGain_le hR hf hq.1 (T - q) B x
    have h5 : 0 ≤ ∑ i, R.rate i *
        R.semi q (fun y ↦ R.gain (T - q) f i y * R.gain (T - q) f i y) x :=
      sum_nonneg fun i _ ↦ mul_nonneg (hR i)
        ((sq_nonneg _).trans (sq_semi_le_semi_mul_self hR hq.1 (tame_gain hf (T - q) i) x))
    exact (div_le_iff₀ hN).2 (((pow_le_pow_left₀ ha h3 2).trans
      (h4.trans (mul_le_mul_of_nonneg_right h2 h5))).trans_eq (mul_comm _ _))
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, integral_sum_semi_gain hf hf] at h1
  rw [semi_deviations hf hf]
  exact h1

/-- **A lower bound for the variance, with squares.**  At every time the squares of the mean gains,
each times its rate, add up to at least `c`. -/
theorem mul_le_variance (hR : R.Nonneg) (hf : R.Tame f) {T c : ℝ} (hT : 0 ≤ T) {x : Ω}
    (h : ∀ q ∈ Set.Icc 0 T, c ≤ ∑ i, R.rate i * R.meanGain q (T - q) f i x ^ 2) :
    T * c ≤ R.semi T (fun y ↦ (f y - R.semi T f x) * (f y - R.semi T f x)) x := by
  have h1 : ∫ _ in (0 : ℝ)..T, c ≤ ∫ q in (0 : ℝ)..T,
      ∑ i, R.rate i * R.semi q (fun y ↦ R.gain (T - q) f i y * R.gain (T - q) f i y) x := by
    refine intervalIntegral.integral_mono_on hT (continuous_const.intervalIntegrable 0 T)
      ((continuous_sum_semi_gain hf hf T x).intervalIntegrable 0 T) fun q hq ↦ ?_
    exact (h q hq).trans (sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
      (sq_semi_le_semi_mul_self hR hq.1 (tame_gain hf (T - q) i) x) (hR i))
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, integral_sum_semi_gain hf hf] at h1
  rw [semi_deviations hf hf]
  exact h1

/-! ### Functions that a ring raises by at most one -/

/-- A ring of any clock at any time raises `f` by a number between zero and one, whatever rings
later. -/
structure UnitRaise (R : Rings Ω I) (f : Ω → ℝ) : Prop where
  /-- no ring lowers `f` later on -/
  le_run : ∀ (i : I) (y : Ω) (l : List I), f (R.run y l) ≤ f (R.run (R.move i y) l)
  /-- no ring raises `f` later on by more than one -/
  run_le : ∀ (i : I) (y : Ω) (l : List I), f (R.run (R.move i y) l) ≤ f (R.run y l) + 1

theorem UnitRaise.gain_nonneg (h : R.UnitRaise f) (hR : R.Nonneg) (hf : R.Tame f) {r : ℝ}
    (hr : 0 ≤ r) (i : I) (y : Ω) : 0 ≤ R.gain r f i y :=
  sub_nonneg.2 (semi_le_semi_of_run hR hr hf hf fun l ↦ h.le_run i y l)

theorem UnitRaise.gain_le_one (h : R.UnitRaise f) (hR : R.Nonneg) (hf : R.Tame f) {r : ℝ}
    (hr : 0 ≤ r) (i : I) (y : Ω) : R.gain r f i y ≤ 1 := by
  have h1 := semi_le_semi_of_run hR hr hf (Variance.tame_add hf (tame_const 1))
    (x := R.move i y) (y := y) fun l ↦ h.run_le i y l
  rw [Variance.semi_add_fun hf (tame_const 1), semi_const] at h1
  exact sub_le_iff_le_add'.2 h1

theorem UnitRaise.meanGain_nonneg (h : R.UnitRaise f) (hR : R.Nonneg) (hf : R.Tame f) {q r : ℝ}
    (hq : 0 ≤ q) (hr : 0 ≤ r) (i : I) (x : Ω) : 0 ≤ R.meanGain q r f i x := by
  have h1 := semi_le_semi hR hq (tame_const 0) (tame_gain hf r i)
    (fun y ↦ h.gain_nonneg hR hf hr i y) x
  rw [semi_const] at h1
  exact h1

theorem UnitRaise.meanGain_le_one (h : R.UnitRaise f) (hR : R.Nonneg) (hf : R.Tame f) {q r : ℝ}
    (hq : 0 ≤ q) (hr : 0 ≤ r) (i : I) (x : Ω) : R.meanGain q r f i x ≤ 1 := by
  have h1 := semi_le_semi hR hq (tame_gain hf r i) (tame_const 1)
    (fun y ↦ h.gain_le_one hR hf hr i y) x
  rw [semi_const] at h1
  exact h1

/-- At one time: what a clock contributes to the covariance lies between zero and the smaller one of
the two mean gains. -/
theorem semi_gain_mul_gain_mem (hR : R.Nonneg) (hf : R.Tame f) (hg : R.Tame g)
    (hf1 : R.UnitRaise f) (hg1 : R.UnitRaise g) {q r : ℝ} (hq : 0 ≤ q) (hr : 0 ≤ r) (i : I)
    (x : Ω) :
    0 ≤ R.semi q (fun y ↦ R.gain r f i y * R.gain r g i y) x ∧
      R.semi q (fun y ↦ R.gain r f i y * R.gain r g i y) x ≤
        min (R.meanGain q r f i x) (R.meanGain q r g i x) := by
  have t := (tame_gain hf r i).mul (tame_gain hg r i)
  have h1 := semi_le_semi hR hq (tame_const 0) t
    (fun y ↦ mul_nonneg (hf1.gain_nonneg hR hf hr i y) (hg1.gain_nonneg hR hg hr i y)) x
  rw [semi_const] at h1
  refine ⟨h1, _root_.le_min ?_ ?_⟩
  · exact semi_le_semi hR hq t (tame_gain hf r i) (fun y ↦
      mul_le_of_le_one_right (hf1.gain_nonneg hR hf hr i y) (hg1.gain_le_one hR hg hr i y)) x
  · exact semi_le_semi hR hq t (tame_gain hg r i) (fun y ↦
      mul_le_of_le_one_left (hg1.gain_nonneg hR hg hr i y) (hf1.gain_le_one hR hf hr i y)) x

theorem continuous_sum_min_meanGain (hf : R.Tame f) (hg : R.Tame g) (T : ℝ) (x : Ω) :
    Continuous fun q ↦
      ∑ i, R.rate i * min (R.meanGain q (T - q) f i x) (R.meanGain q (T - q) g i x) :=
  continuous_finsetSum _ fun i _ ↦
    continuous_const.mul ((continuous_meanGain hf T i x).min (continuous_meanGain hg T i x))

/-- **An upper bound for a covariance.** -/
theorem covariance_le_integral (hR : R.Nonneg) (hf : R.Tame f) (hg : R.Tame g)
    (hf1 : R.UnitRaise f) (hg1 : R.UnitRaise g) {T : ℝ} (hT : 0 ≤ T) (x : Ω) :
    0 ≤ R.semi T (fun y ↦ (f y - R.semi T f x) * (g y - R.semi T g x)) x ∧
      R.semi T (fun y ↦ (f y - R.semi T f x) * (g y - R.semi T g x)) x ≤
        ∫ q in (0 : ℝ)..T,
          ∑ i, R.rate i * min (R.meanGain q (T - q) f i x) (R.meanGain q (T - q) g i x) := by
  have h1 := fun (q : ℝ) (hq : q ∈ Set.Icc 0 T) (i : I) ↦
    semi_gain_mul_gain_mem hR hf hg hf1 hg1 hq.1 (sub_nonneg.2 hq.2) i x
  rw [semi_deviations hf hg, ← integral_sum_semi_gain hf hg]
  constructor
  · exact intervalIntegral.integral_nonneg hT fun q hq ↦
      sum_nonneg fun i _ ↦ mul_nonneg (hR i) (h1 q hq i).1
  · exact intervalIntegral.integral_mono_on hT
      ((continuous_sum_semi_gain hf hg T x).intervalIntegrable 0 T)
      ((continuous_sum_min_meanGain hf hg T x).intervalIntegrable 0 T) fun q hq ↦
        sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (h1 q hq i).2 (hR i)

/-! ### Third powers -/

/-- Third powers keep the order. -/
theorem cube_le_cube {a b : ℝ} (h : a ≤ b) : a ^ 3 ≤ b ^ 3 := by
  have h1 := mul_nonneg (sub_nonneg.2 h)
    (add_nonneg (add_nonneg (sq_nonneg (a + b)) (sq_nonneg a)) (sq_nonneg b))
  nlinarith [h1]

/-- How a third power changes, with a parameter `c` in place of a square root. -/
theorem mul_cube_sub_cube_le {z d p c e : ℝ} (hd0 : 0 ≤ d) (hd1 : d ≤ 1) (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) (hc : 0 < c) (he : p * d ≤ e) :
    p * ((z + d) ^ 3 - z ^ 3) ≤ 3 / 2 * (c * e + c⁻¹ * (|z| + 1) ^ 4) := by
  have h1 : 3 * z ^ 2 + 3 * z * d + d ^ 2 ≤ 3 * (|z| + 1) ^ 2 := by
    have h2 : z * d ≤ |z| * d := mul_le_mul_of_nonneg_right (le_abs_self z) hd0
    have h3 : |z| * d ≤ |z| * 1 := mul_le_mul_of_nonneg_left hd1 (abs_nonneg z)
    have h4 : d ^ 2 ≤ 1 := pow_le_one₀ hd0 hd1
    have h5 : (|z| + 1) ^ 2 = z ^ 2 + 2 * |z| + 1 := by
      rw [← sq_abs z]
      ring
    have h6 := abs_nonneg z
    rw [h5]
    linarith
  have h7 : (z + d) ^ 3 - z ^ 3 ≤ d * (3 * (|z| + 1) ^ 2) := by
    have h8 : (z + d) ^ 3 - z ^ 3 = d * (3 * z ^ 2 + 3 * z * d + d ^ 2) := by ring
    rw [h8]
    exact mul_le_mul_of_nonneg_left h1 hd0
  have hk0 : 0 ≤ p * d := mul_nonneg hp0 hd0
  have hk1 : p * d ≤ 1 := mul_le_one₀ hp1 hd0 hd1
  have h9 : p * ((z + d) ^ 3 - z ^ 3) ≤ 3 * (p * d * (|z| + 1) ^ 2) :=
    (mul_le_mul_of_nonneg_left h7 hp0).trans_eq (by ring)
  have h10 : 2 * (p * d * (|z| + 1) ^ 2) ≤ c * (p * d) ^ 2 + c⁻¹ * (|z| + 1) ^ 4 := by
    have h11 : 0 ≤ (c * (p * d) - (|z| + 1) ^ 2) ^ 2 * c⁻¹ :=
      mul_nonneg (sq_nonneg _) (inv_pos.2 hc).le
    have h12 : c * c⁻¹ = 1 := mul_inv_cancel₀ hc.ne'
    have h13 : (c * (p * d) - (|z| + 1) ^ 2) ^ 2 * c⁻¹ =
        c * (p * d) ^ 2 + c⁻¹ * (|z| + 1) ^ 4 - 2 * (p * d * (|z| + 1) ^ 2) := by
      linear_combination (c * (p * d) ^ 2 - 2 * (p * d * (|z| + 1) ^ 2)) * h12
    rw [h13] at h11
    linarith
  have h14 : (p * d) ^ 2 ≤ e :=
    calc (p * d) ^ 2 = p * d * (p * d) := sq _
      _ ≤ p * d * 1 := mul_le_mul_of_nonneg_left hk1 hk0
      _ = p * d := mul_one _
      _ ≤ e := he
  have h15 := mul_le_mul_of_nonneg_left h14 hc.le
  linarith

/-- The best parameter gives a square root. -/
theorem le_sqrt_mul_sqrt {b p A : ℝ} (hp : 0 ≤ p) (hA : 0 < A)
    (h : ∀ c : ℝ, 0 < c → b ≤ 3 / 2 * (c * p + c⁻¹ * A)) :
    b ≤ 3 * (Real.sqrt A * Real.sqrt p) := by
  rcases hp.eq_or_lt with hp0 | hp0
  · rw [← hp0, Real.sqrt_zero, mul_zero, mul_zero]
    by_contra hb
    have hb' : 0 < b := not_le.1 hb
    have h1 := h (3 * A / b) (by positivity)
    have h2 : (3 * A / b)⁻¹ * A = b / 3 := by
      rw [inv_div, div_mul_eq_mul_div, mul_div_mul_right _ _ hA.ne']
    rw [h2, ← hp0, mul_zero, zero_add] at h1
    linarith
  · have hs : 0 < Real.sqrt p := Real.sqrt_pos.2 hp0
    have ha : 0 < Real.sqrt A := Real.sqrt_pos.2 hA
    have h1 := h (Real.sqrt A / Real.sqrt p) (div_pos ha hs)
    have h2 : Real.sqrt A / Real.sqrt p * p = Real.sqrt A * Real.sqrt p := by
      rw [div_mul_eq_mul_div, div_eq_iff hs.ne', mul_assoc, Real.mul_self_sqrt hp]
    have h3 : (Real.sqrt A / Real.sqrt p)⁻¹ * A = Real.sqrt A * Real.sqrt p := by
      rw [inv_div, div_mul_eq_mul_div, div_eq_iff ha.ne', mul_right_comm,
        Real.mul_self_sqrt hA.le, mul_comm]
    rw [h2, h3] at h1
    linarith

omit [Fintype I] in
theorem tame_cube (hf : R.Tame f) (a : ℝ) : R.Tame fun y ↦ (f y - a) ^ 3 := by
  have h1 := tame_sub_const hf a
  have h2 := h1.mul (h1.mul h1)
  have e : (fun y ↦ (f y - a) * ((f y - a) * (f y - a))) = fun y ↦ (f y - a) ^ 3 := by
    funext y
    ring
  exact (congrArg R.Tame e).mp h2

omit [Fintype I] in
theorem tame_fourth (hf : R.Tame f) (a : ℝ) : R.Tame fun y ↦ (|f y - a| + 1) ^ 4 := by
  have h1 : R.Tame fun y ↦ |f y - a| := by
    intro x
    obtain ⟨C, B, hC, hB, h2⟩ := tame_sub_const hf a x
    exact ⟨C, B, hC, hB, fun l ↦ (abs_abs _).trans_le (h2 l)⟩
  have h3 : R.Tame fun y ↦ |f y - a| + 1 := Variance.tame_add h1 (tame_const 1)
  have h4 := (h3.mul h3).mul (h3.mul h3)
  have e : (fun y ↦ (|f y - a| + 1) * (|f y - a| + 1) * ((|f y - a| + 1) * (|f y - a| + 1))) =
      fun y ↦ (|f y - a| + 1) ^ 4 := by
    funext y
    ring
  exact (congrArg R.Tame e).mp h4

/-- One state: the gain of `(f - a) ^ 3` times a number `p` between zero and one.  Later the ring
raises `f` by `d l`, if the clocks `l` ring, and `p * d l` is at most `e l`. -/
theorem mul_gain_cube_le (hR : R.Nonneg) (hf : R.Tame f) (hf1 : R.UnitRaise f) (a : ℝ) {r : ℝ}
    (hr : 0 ≤ r) (i : I) (y : Ω) {p c E : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hc : 0 < c)
    {e : List I → ℝ} (he : ∀ l, p * (f (R.run (R.move i y) l) - f (R.run y l)) ≤ e l)
    (hE : HasSum (fun l ↦ R.weight r l * e l) E) :
    p * R.gain r (fun y ↦ (f y - a) ^ 3) i y ≤
      3 / 2 * (c * E + c⁻¹ * R.semi r (fun y ↦ (|f y - a| + 1) ^ 4) y) := by
  have h1 := (((tame_cube hf a).summable r (R.move i y)).hasSum.sub
    ((tame_cube hf a).summable r y).hasSum).mul_left p
  have h2 := ((hE.mul_left c).add
    (((tame_fourth hf a).summable r y).hasSum.mul_left c⁻¹)).mul_left (3 / 2)
  have h3 : ∀ l : List I,
      p * (R.weight r l * (f (R.run (R.move i y) l) - a) ^ 3 -
        R.weight r l * (f (R.run y l) - a) ^ 3) ≤
      3 / 2 * (c * (R.weight r l * e l) +
        c⁻¹ * (R.weight r l * (|f (R.run y l) - a| + 1) ^ 4)) := by
    intro l
    have h4 := mul_cube_sub_cube_le (z := f (R.run y l) - a)
      (sub_nonneg.2 (hf1.le_run i y l)) (sub_le_iff_le_add'.2 (hf1.run_le i y l)) hp0 hp1 hc (he l)
    have h5 : f (R.run y l) - a + (f (R.run (R.move i y) l) - f (R.run y l)) =
        f (R.run (R.move i y) l) - a := by ring
    rw [h5] at h4
    calc p * (R.weight r l * (f (R.run (R.move i y) l) - a) ^ 3 -
          R.weight r l * (f (R.run y l) - a) ^ 3)
        = R.weight r l *
            (p * ((f (R.run (R.move i y) l) - a) ^ 3 - (f (R.run y l) - a) ^ 3)) := by ring
      _ ≤ R.weight r l *
            (3 / 2 * (c * e l + c⁻¹ * (|f (R.run y l) - a| + 1) ^ 4)) :=
          mul_le_mul_of_nonneg_left h4 (weight_nonneg hR hr l)
      _ = 3 / 2 * (c * (R.weight r l * e l) +
            c⁻¹ * (R.weight r l * (|f (R.run y l) - a| + 1) ^ 4)) := by ring
  exact hasSum_le h3 h1 h2

/-- At one time, for one clock and one of the two functions: the product of the gains of
`(f - a) ^ 3` and of `g`. -/
theorem semi_gain_cube_mul_gain_le (hR : R.Nonneg) (hf : R.Tame f) (hg : R.Tame g)
    (hf1 : R.UnitRaise f) (hg1 : R.UnitRaise g) (a : ℝ) {q r : ℝ} (hq : 0 ≤ q) (hr : 0 ≤ r)
    (i : I) (x : Ω) :
    R.semi q (fun y ↦ R.gain r (fun y ↦ (f y - a) ^ 3) i y * R.gain r g i y) x ≤
      3 * (Real.sqrt (R.semi (q + r) (fun y ↦ (|f y - a| + 1) ^ 4) x) *
        Real.sqrt (min (R.meanGain q r f i x) (R.meanGain q r g i x))) := by
  have t4 := tame_fourth hf a
  have tp := (tame_gain (tame_cube hf a) r i).mul (tame_gain hg r i)
  have hA : 0 < R.semi (q + r) (fun y ↦ (|f y - a| + 1) ^ 4) x := by
    have h1 := semi_le_semi hR (add_nonneg hq hr) (tame_const 1) t4
      (fun y ↦ one_le_pow₀ (le_add_of_nonneg_left (abs_nonneg _))) x
    rw [semi_const] at h1
    exact zero_lt_one.trans_le h1
  -- both functions in the same way: `k` is `f` or `g`
  have key : ∀ k : Ω → ℝ, R.Tame k → R.UnitRaise k →
      (∀ (c : ℝ) (y : Ω), 0 < c → R.gain r g i y * R.gain r (fun y ↦ (f y - a) ^ 3) i y ≤
        3 / 2 * (c * R.gain r k i y + c⁻¹ * R.semi r (fun y ↦ (|f y - a| + 1) ^ 4) y)) →
      R.semi q (fun y ↦ R.gain r (fun y ↦ (f y - a) ^ 3) i y * R.gain r g i y) x ≤
        3 * (Real.sqrt (R.semi (q + r) (fun y ↦ (|f y - a| + 1) ^ 4) x) *
          Real.sqrt (R.meanGain q r k i x)) := by
    intro k hk hk1 h1
    refine le_sqrt_mul_sqrt (hk1.meanGain_nonneg hR hk hq hr i x) hA fun c hc ↦ ?_
    have t1 := Variance.tame_mul_left (tame_gain hk r i) c
    have t2 := Variance.tame_mul_left (t4.semi r) c⁻¹
    have h2 := semi_le_semi hR hq tp (Variance.tame_mul_left (Variance.tame_add t1 t2) (3 / 2))
      (fun y ↦ (mul_comm _ _).trans_le (h1 c y hc)) x
    rw [Variance.semi_mul_left, Variance.semi_add_fun t1 t2, Variance.semi_mul_left,
      Variance.semi_mul_left, ← congrFun (semi_add t4 q r) x] at h2
    exact h2
  rcases min_choice (R.meanGain q r f i x) (R.meanGain q r g i x) with h1 | h1
  · rw [h1]
    refine key f hf hf1 fun c y hc ↦ ?_
    refine mul_gain_cube_le hR hf hf1 a hr i y (hg1.gain_nonneg hR hg hr i y)
      (hg1.gain_le_one hR hg hr i y) hc
      (e := fun l ↦ f (R.run (R.move i y) l) - f (R.run y l)) (fun l ↦ ?_) ?_
    · exact mul_le_of_le_one_left (sub_nonneg.2 (hf1.le_run i y l)) (hg1.gain_le_one hR hg hr i y)
    · have h2 := (hf.summable r (R.move i y)).hasSum.sub (hf.summable r y).hasSum
      have e : (fun l ↦ R.weight r l * (f (R.run (R.move i y) l) - f (R.run y l))) =
          fun l ↦ R.weight r l * f (R.run (R.move i y) l) - R.weight r l * f (R.run y l) :=
        funext fun l ↦ mul_sub _ _ _
      exact (congrArg (fun F ↦ HasSum F (R.gain r f i y)) e).mpr h2
  · rw [h1]
    refine key g hg hg1 fun c y hc ↦ ?_
    refine mul_gain_cube_le hR hf hf1 a hr i y (hg1.gain_nonneg hR hg hr i y)
      (hg1.gain_le_one hR hg hr i y) hc (e := fun _ ↦ R.gain r g i y) (fun l ↦ ?_) ?_
    · exact mul_le_of_le_one_right (hg1.gain_nonneg hR hg hr i y)
        (sub_le_iff_le_add'.2 (hf1.run_le i y l))
    · have h2 := (hasSum_weight R r).mul_right (R.gain r g i y)
      rw [one_mul] at h2
      exact h2

/-- **The third power of one deviation times another deviation.** -/
theorem semi_cube_mul_le_integral (hR : R.Nonneg) (hf : R.Tame f) (hg : R.Tame g)
    (hf1 : R.UnitRaise f) (hg1 : R.UnitRaise g) {T : ℝ} (hT : 0 ≤ T) (x : Ω) :
    R.semi T (fun y ↦ (f y - R.semi T f x) ^ 3 * (g y - R.semi T g x)) x ≤
      3 * Real.sqrt (R.semi T (fun y ↦ (|f y - R.semi T f x| + 1) ^ 4) x) *
        ∫ q in (0 : ℝ)..T, ∑ i, R.rate i *
          Real.sqrt (min (R.meanGain q (T - q) f i x) (R.meanGain q (T - q) g i x)) := by
  obtain ⟨a, ha⟩ : ∃ a, a = R.semi T f x := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A, A = R.semi T (fun y ↦ (|f y - a| + 1) ^ 4) x := ⟨_, rfl⟩
  have t3 := tame_cube hf a
  rw [← ha, ← hA, semi_mul_sub_mean t3 hg, ← integral_sum_semi_gain t3 hg,
    ← intervalIntegral.integral_const_mul]
  have hc : Continuous fun q ↦ 3 * Real.sqrt A * ∑ i, R.rate i *
      Real.sqrt (min (R.meanGain q (T - q) f i x) (R.meanGain q (T - q) g i x)) :=
    continuous_const.mul (continuous_finsetSum _ fun i _ ↦ continuous_const.mul
      (Real.continuous_sqrt.comp
        ((continuous_meanGain hf T i x).min (continuous_meanGain hg T i x))))
  refine intervalIntegral.integral_mono_on hT
    ((continuous_sum_semi_gain t3 hg T x).intervalIntegrable 0 T)
    (hc.intervalIntegrable 0 T) fun q hq ↦ ?_
  refine (sum_le_sum fun i _ ↦ ?_).trans_eq (mul_sum _ _ _).symm
  have h1 := semi_gain_cube_mul_gain_le hR hf hg hf1 hg1 a hq.1 (sub_nonneg.2 hq.2) i x
  rw [add_sub_cancel, ← hA] at h1
  exact (mul_le_mul_of_nonneg_left h1 (hR i)).trans_eq (by ring)

/-- This mean is not negative. -/
theorem semi_cube_mul_nonneg (hR : R.Nonneg) (hf : R.Tame f) (hg : R.Tame g)
    (hf1 : R.UnitRaise f) (hg1 : R.UnitRaise g) {T : ℝ} (hT : 0 ≤ T) (x : Ω) :
    0 ≤ R.semi T (fun y ↦ (f y - R.semi T f x) ^ 3 * (g y - R.semi T g x)) x := by
  have t3 := tame_cube hf (R.semi T f x)
  rw [semi_mul_sub_mean t3 hg, ← integral_sum_semi_gain t3 hg]
  refine intervalIntegral.integral_nonneg hT fun q hq ↦
    sum_nonneg fun i _ ↦ mul_nonneg (hR i) ?_
  have hr : 0 ≤ T - q := sub_nonneg.2 hq.2
  have h1 : ∀ y, 0 ≤ R.gain (T - q) (fun y ↦ (f y - R.semi T f x) ^ 3) i y := fun y ↦
    sub_nonneg.2 (semi_le_semi_of_run hR hr t3 t3 fun l ↦
      cube_le_cube (sub_le_sub_right (hf1.le_run i y l) _))
  have h2 := semi_le_semi hR hq.1 (tame_const 0)
    ((tame_gain t3 (T - q) i).mul (tame_gain hg (T - q) i))
    (fun y ↦ mul_nonneg (h1 y) (hg1.gain_nonneg hR hg hr i y)) x
  rw [semi_const] at h2
  exact h2

/-! ### Moments of one function from the difference to another one

If `f` and `g` have a small covariance and `g - f` is close to a number `a`, then `f` itself is
close to its mean. -/

theorem abs_pow_four (u : ℝ) : |u| ^ 4 = u ^ 4 :=
  calc |u| ^ 4 = (|u| ^ 2) ^ 2 := by ring
    _ = (u ^ 2) ^ 2 := by rw [sq_abs]
    _ = u ^ 4 := by ring

theorem pow_four_sub_le (u b : ℝ) : (u - b) ^ 4 ≤ 8 * u ^ 4 + 8 * b ^ 4 := by
  have h1 : 0 ≤ (u ^ 2 - b ^ 2) ^ 2 := sq_nonneg _
  have h2 : 0 ≤ (u + b) ^ 2 * (2 * (u ^ 2 + b ^ 2) + (u - b) ^ 2) := by positivity
  have h3 : 8 * u ^ 4 + 8 * b ^ 4 - (u - b) ^ 4 =
      4 * (u ^ 2 - b ^ 2) ^ 2 + (u + b) ^ 2 * (2 * (u ^ 2 + b ^ 2) + (u - b) ^ 2) := by ring
  linarith

theorem add_one_pow_four_le (u : ℝ) : (u + 1) ^ 4 ≤ 8 * u ^ 4 + 8 := by
  have h := pow_four_sub_le u (-1)
  have e1 : u - -1 = u + 1 := by ring
  have e2 : 8 * (-1 : ℝ) ^ 4 = 8 := by norm_num
  rw [e1, e2] at h
  exact h

/-- The fourth power of `p` from `p ^ 3 * q` and from `q - p + b`. -/
theorem pow_four_le (p q b : ℝ) :
    p ^ 4 ≤ 4 * (p ^ 3 * q) + (8 * (q - p + b) ^ 4 + 8 * b ^ 4) := by
  have h1 : 0 ≤ q ^ 2 * (2 * p ^ 2 + (p - (q - p)) ^ 2) := by positivity
  have h2 : 4 * (p ^ 3 * q) + (q - p) ^ 4 - p ^ 4 =
      q ^ 2 * (2 * p ^ 2 + (p - (q - p)) ^ 2) := by ring
  have h3 := pow_four_sub_le (q - p + b) b
  have e : q - p + b - b = q - p := by ring
  rw [e] at h3
  linarith

omit [Fintype I] in
theorem tame_sub (hf : R.Tame f) (hg : R.Tame g) : R.Tame fun y ↦ f y - g y := by
  have h1 := Variance.tame_add hf (Variance.tame_mul_left hg (-1))
  have e : (fun y ↦ f y + -1 * g y) = fun y ↦ f y - g y := by
    funext y
    ring
  exact (congrArg R.Tame e).mp h1

omit [Fintype I] in
theorem tame_abs_pow (hf : R.Tame f) (n : ℕ) : R.Tame fun y ↦ |f y| ^ n := by
  intro x
  obtain ⟨C, B, hC, hB, h1⟩ := hf x
  refine ⟨C ^ n, B ^ n, pow_nonneg hC n, pow_nonneg hB n, fun l ↦ ?_⟩
  have h2 : |(|f (R.run x l)| ^ n)| = |f (R.run x l)| ^ n :=
    abs_of_nonneg (pow_nonneg (abs_nonneg _) n)
  have h3 : (C * B ^ l.length) ^ n = C ^ n * (B ^ n) ^ l.length := by
    rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm n]
  exact h2.trans_le ((pow_le_pow_left₀ (abs_nonneg _) (h1 l) n).trans_eq h3)

/-- The mean of a deviation is zero. -/
theorem semi_deviation (hf : R.Tame f) (t : ℝ) (x : Ω) :
    R.semi t (fun y ↦ f y - R.semi t f x) x = 0 := by
  obtain ⟨a, ha⟩ : ∃ a, a = R.semi t f x := ⟨_, rfl⟩
  have e : (fun y ↦ f y - a) = fun y ↦ f y + -a := funext fun y ↦ sub_eq_add_neg _ _
  rw [← ha, e, Variance.semi_add_fun hf (tame_const (-a)), semi_const, ← ha, add_neg_cancel]

theorem semi_sub_sub (hf : R.Tame f) (hg : R.Tame g) (t a : ℝ) (x : Ω) :
    R.semi t (fun y ↦ g y - f y - a) x = R.semi t g x - R.semi t f x - a := by
  have t1 := Variance.tame_mul_left hf (-1)
  have e : (fun y ↦ g y - f y - a) = fun y ↦ g y + (-1 * f y + -a) := by
    funext y
    ring
  rw [e, Variance.semi_add_fun hg (Variance.tame_add t1 (tame_const (-a))),
    Variance.semi_add_fun t1 (tame_const (-a)), Variance.semi_mul_left, semi_const]
  ring

/-- The fourth power of the mean is at most the mean of the fourth power. -/
theorem pow_four_semi_le (hR : R.Nonneg) {t : ℝ} (ht : 0 ≤ t) (hf : R.Tame f) (x : Ω) :
    R.semi t f x ^ 4 ≤ R.semi t (fun y ↦ |f y| ^ 4) x := by
  have h1 := sq_semi_le_semi_mul_self hR ht hf x
  have h2 := sq_semi_le_semi_mul_self hR ht (hf.mul hf) x
  have e : (fun y ↦ f y * f y * (f y * f y)) = fun y ↦ |f y| ^ 4 := by
    funext y
    rw [abs_pow_four]
    ring
  calc R.semi t f x ^ 4 = (R.semi t f x ^ 2) ^ 2 := by ring
    _ ≤ R.semi t (fun y ↦ f y * f y) x ^ 2 := pow_le_pow_left₀ (sq_nonneg _) h1 2
    _ ≤ R.semi t (fun y ↦ |f y| ^ 4) x :=
      h2.trans_eq (congrArg (fun F ↦ R.semi t F x) e)

/-- **The variance of `f` from a covariance and a difference.** -/
theorem semi_abs_sq_le (hR : R.Nonneg) {t : ℝ} (ht : 0 ≤ t) (hf : R.Tame f) (hg : R.Tame g)
    (a : ℝ) (x : Ω) :
    R.semi t (fun y ↦ |f y - R.semi t f x| ^ 2) x ≤ R.semi t (fun y ↦ |g y - f y - a| ^ 2) x +
      2 * R.semi t (fun y ↦ (f y - R.semi t f x) * (g y - R.semi t g x)) x := by
  have h0 := semi_deviation hf t x
  obtain ⟨m, hm⟩ : ∃ m, m = R.semi t f x := ⟨_, rfl⟩
  obtain ⟨n, hn⟩ : ∃ n, n = R.semi t g x := ⟨_, rfl⟩
  rw [← hm] at h0
  rw [← hm, ← hn]
  have t1 := tame_sub_const hf m
  have t2 := tame_abs_pow (tame_sub_const (tame_sub hg hf) a) 2
  have t3 := Variance.tame_mul_left (t1.mul (tame_sub_const hg n)) 2
  have t4 := Variance.tame_mul_left t1 (2 * (n - m - a))
  have hp : ∀ y, |f y - m| ^ 2 ≤ |g y - f y - a| ^ 2 +
      (2 * ((f y - m) * (g y - n)) + 2 * (n - m - a) * (f y - m)) := by
    intro y
    have h1 := sq_nonneg (g y - m - a)
    have h2 : (g y - f y - a) ^ 2 +
        (2 * ((f y - m) * (g y - n)) + 2 * (n - m - a) * (f y - m)) - (f y - m) ^ 2 =
          (g y - m - a) ^ 2 := by ring
    rw [sq_abs, sq_abs]
    linarith
  have h1 := semi_le_semi hR ht (tame_abs_pow t1 2) (Variance.tame_add t2 (Variance.tame_add t3 t4))
    hp x
  rw [Variance.semi_add_fun t2 (Variance.tame_add t3 t4), Variance.semi_add_fun t3 t4,
    Variance.semi_mul_left, Variance.semi_mul_left, h0, mul_zero, add_zero] at h1
  exact h1

/-- **The fourth moment of `f` from a mixed moment and a difference.** -/
theorem semi_abs_pow_four_le (hR : R.Nonneg) {t : ℝ} (ht : 0 ≤ t) (hf : R.Tame f)
    (hg : R.Tame g) (a : ℝ) (x : Ω) :
    R.semi t (fun y ↦ |f y - R.semi t f x| ^ 4) x ≤
      16 * R.semi t (fun y ↦ |g y - f y - a| ^ 4) x +
        4 * R.semi t (fun y ↦ (f y - R.semi t f x) ^ 3 * (g y - R.semi t g x)) x := by
  have tw := tame_sub_const (tame_sub hg hf) a
  have h0 := pow_four_semi_le hR ht tw x
  rw [semi_sub_sub hf hg] at h0
  obtain ⟨m, hm⟩ : ∃ m, m = R.semi t f x := ⟨_, rfl⟩
  obtain ⟨n, hn⟩ : ∃ n, n = R.semi t g x := ⟨_, rfl⟩
  rw [← hm, ← hn] at h0
  rw [← hm, ← hn]
  have t3 := Variance.tame_mul_left ((tame_cube hf m).mul (tame_sub_const hg n)) 4
  have t4 := Variance.tame_mul_left (tame_abs_pow tw 4) 8
  have t5 := tame_const (R := R) (8 * (n - m - a) ^ 4)
  have hp : ∀ y, |f y - m| ^ 4 ≤ 4 * ((f y - m) ^ 3 * (g y - n)) +
      (8 * |g y - f y - a| ^ 4 + 8 * (n - m - a) ^ 4) := by
    intro y
    have h1 := pow_four_le (f y - m) (g y - n) (n - m - a)
    have e : g y - n - (f y - m) + (n - m - a) = g y - f y - a := by ring
    rw [e] at h1
    rw [abs_pow_four, abs_pow_four]
    exact h1
  have h1 := semi_le_semi hR ht (tame_abs_pow (tame_sub_const hf m) 4)
    (Variance.tame_add t3 (Variance.tame_add t4 t5)) hp x
  rw [Variance.semi_add_fun t3 (Variance.tame_add t4 t5), Variance.semi_add_fun t4 t5,
    Variance.semi_mul_left, Variance.semi_mul_left, semi_const] at h1
  linarith

/-- The factor in `semi_cube_mul_le_integral` from the fourth moment. -/
theorem semi_abs_add_one_pow_four_le (hR : R.Nonneg) {t : ℝ} (ht : 0 ≤ t) (hf : R.Tame f)
    (a : ℝ) (x : Ω) :
    R.semi t (fun y ↦ (|f y - a| + 1) ^ 4) x ≤ 8 * R.semi t (fun y ↦ |f y - a| ^ 4) x + 8 := by
  have t1 := Variance.tame_mul_left (tame_abs_pow (tame_sub_const hf a) 4) 8
  have h1 := semi_le_semi hR ht (tame_fourth hf a) (Variance.tame_add t1 (tame_const 8))
    (fun y ↦ add_one_pow_four_le |f y - a|) x
  rw [Variance.semi_add_fun t1 (tame_const 8), Variance.semi_mul_left, semi_const] at h1
  exact h1

end KExclusionFlux.Growth.Rings
