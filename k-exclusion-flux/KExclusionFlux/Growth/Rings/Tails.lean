/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import KExclusionFlux.Growth.Rings.Covariance

/-!
# Exponential moments under small influences

`SmallRaise f` says: a ring of any clock raises `f` by a number between zero and one, and the sum
over the clocks of the rate times the raise is at most one.  Let the rates be nonnegative, let all
means `semi r f` with `0 ≤ r ≤ T` have this property, and let `m = semi T f x` be the mean of `f` at
the time `T`.  Then the deviation `f - m` at the time `T` has the exponential moments of a centred
Poisson variable with the mean `T`, or smaller ones:

* `semi_exp_le`: the mean of `exp (θ * f)` is at most `exp (θ * m + T * (exp θ - 1 - θ))`, for every
  real number `θ`.
* `semi_abs_pow_le`: if `T ≤ S` and `S ≥ 1`, then the mean of `|f - m| ^ n` is at most
  `2 * e * n ! * √S ^ n`.

The proof differentiates the mean at the time `s` of `exp (θ * semi (T - s) f)`.
-/

@[expose] public section

set_option autoImplicit false

open Filter Set
open scoped Nat Topology

namespace KExclusionFlux.Growth.Rings

variable {Ω I : Type*} [Fintype I] {R : Rings Ω I} {f g : Ω → ℝ}

/-- A ring raises `g` by a number between zero and one, and the mean raise in a unit of time is at
most one. -/
structure SmallRaise (R : Rings Ω I) (g : Ω → ℝ) : Prop where
  /-- no ring lowers `g` -/
  le_move : ∀ i y, g y ≤ g (R.move i y)
  /-- no ring raises `g` by more than one -/
  move_le : ∀ i y, g (R.move i y) ≤ g y + 1
  /-- the sum over the clocks of the rate times the raise is at most one -/
  gen_le : ∀ y, R.gen g y ≤ 1

theorem SmallRaise.abs_run_le (hg : R.SmallRaise g) (l : List I) :
    ∀ x, |g (R.run x l)| ≤ |g x| + l.length := by
  induction l with
  | nil =>
    intro x
    rw [List.length_nil, Nat.cast_zero, add_zero]
    exact le_rfl
  | cons i l ih =>
    intro x
    have h1 : |g (R.run x (i :: l))| ≤ |g (R.move i x)| + l.length := ih (R.move i x)
    have h2 : |g (R.move i x)| ≤ |g x| + 1 := by
      have h3 := hg.le_move i x
      have h4 := hg.move_le i x
      have h5 := abs_le.1 (le_refl |g x|)
      exact abs_le.2 ⟨by linarith [h5.1], by linarith [h5.2]⟩
    rw [List.length_cons, Nat.cast_succ]
    linarith

/-- The exponential function is convex. -/
theorem exp_mul_le (θ : ℝ) {a : ℝ} (h0 : 0 ≤ a) (h1 : a ≤ 1) :
    Real.exp (θ * a) ≤ 1 + a * (Real.exp θ - 1) := by
  have h := convexOn_exp.2 (mem_univ (0 : ℝ)) (mem_univ θ) (sub_nonneg.2 h1) h0
    (sub_add_cancel 1 a)
  rw [smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, mul_zero, zero_add, Real.exp_zero,
    mul_one, mul_comm a θ] at h
  linarith

/-- The generator of an exponential function of `g`. -/
theorem SmallRaise.gen_exp_le (hR : R.Nonneg) (hg : R.SmallRaise g) (θ : ℝ) (y : Ω) :
    R.gen (fun z ↦ Real.exp (θ * g z)) y ≤
      Real.exp (θ * g y) * ((Real.exp θ - 1) * R.gen g y) := by
  rw [gen_apply, gen_apply, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have h1 := exp_mul_le θ (sub_nonneg.2 (hg.le_move i y)) (sub_le_iff_le_add'.2 (hg.move_le i y))
  have h2 : Real.exp (θ * g (R.move i y)) =
      Real.exp (θ * g y) * Real.exp (θ * (g (R.move i y) - g y)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have h3 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (θ * g y)).le
  have h4 : Real.exp (θ * g (R.move i y)) - Real.exp (θ * g y) ≤
      Real.exp (θ * g y) * ((g (R.move i y) - g y) * (Real.exp θ - 1)) := by
    rw [h2]
    linarith
  calc R.rate i * (Real.exp (θ * g (R.move i y)) - Real.exp (θ * g y))
      ≤ R.rate i * (Real.exp (θ * g y) * ((g (R.move i y) - g y) * (Real.exp θ - 1))) :=
        mul_le_mul_of_nonneg_left h4 (hR i)
    _ = Real.exp (θ * g y) * ((Real.exp θ - 1) * (R.rate i * (g (R.move i y) - g y))) := by ring

section Exponential

variable {T : ℝ}

theorem evenlyTame_exp (hf : R.Tame f) (h : ∀ r, 0 ≤ r → r ≤ T → R.SmallRaise (R.semi r f))
    (θ s : ℝ) (x : Ω) :
    R.EvenlyTame (𝓝[Icc 0 T] s) (fun r y ↦ Real.exp (θ * R.semi (T - r) f y)) x := by
  obtain ⟨C, B, hC, hB, h1⟩ := hf.evenly_semi (eventually_abs_sub_le T s) x
  refine ⟨Real.exp (|θ| * C), Real.exp |θ|, (Real.exp_pos _).le, (Real.exp_pos _).le, ?_⟩
  filter_upwards [h1.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with r h2 h3 l
  have h4 : |R.semi (T - r) f x| ≤ C := by
    have h5 := h2 []
    rwa [List.length_nil, pow_zero, mul_one] at h5
  have h5 := (h (T - r) (by linarith [h3.2]) (by linarith [h3.1])).abs_run_le l x
  rw [Real.abs_exp, ← Real.exp_nat_mul, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  calc θ * R.semi (T - r) f (R.run x l) ≤ |θ * R.semi (T - r) f (R.run x l)| := le_abs_self _
    _ = |θ| * |R.semi (T - r) f (R.run x l)| := abs_mul _ _
    _ ≤ |θ| * (C + l.length) :=
      mul_le_mul_of_nonneg_left (h5.trans (add_le_add h4 le_rfl)) (abs_nonneg θ)
    _ = |θ| * C + l.length * |θ| := by ring

/-- **Exponential moments under small influences.** -/
theorem semi_exp_le (hR : R.Nonneg) (hT : 0 ≤ T) (hf : R.Tame f)
    (h : ∀ r, 0 ≤ r → r ≤ T → R.SmallRaise (R.semi r f)) (θ : ℝ) (x : Ω) :
    R.semi T (fun y ↦ Real.exp (θ * f y)) x ≤
      Real.exp (θ * R.semi T f x + T * (Real.exp θ - 1 - θ)) := by
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = Real.exp θ - 1 - θ := ⟨_, rfl⟩
  have hρ0 : 0 ≤ ρ := by
    rw [hρ]
    linarith [Real.add_one_le_exp θ]
  have hev := evenlyTame_exp hf h θ
  have tE : ∀ s ∈ Icc 0 T, R.Tame fun y ↦ Real.exp (θ * R.semi (T - s) f y) := fun s hs ↦
    EvenlyTame.tame (hev s) (pure_le_nhdsWithin hs)
  obtain ⟨mexp, hmexp⟩ : ∃ mexp : ℝ → ℝ,
    mexp = fun s ↦ R.semi s (fun y ↦ Real.exp (θ * R.semi (T - s) f y)) x := ⟨_, rfl⟩
  -- the derivative inside the interval
  have hd : ∀ s ∈ Ioo 0 T, ∃ d, HasDerivAt mexp d s ∧ d ≤ ρ * mexp s := by
    intro s hs
    have hI : 𝓝[Icc 0 T] s = 𝓝 s := nhdsWithin_eq_nhds.2 (Icc_mem_nhds hs.1 hs.2)
    have hs' : s ∈ Icc 0 T := ⟨hs.1.le, hs.2.le⟩
    have h1 : ∀ x, R.EvenlyTame (𝓝 s) (fun r y ↦ Real.exp (θ * R.semi (T - r) f y)) x :=
      fun x ↦ (hev s x).mono hI.ge
    have h2 : ∀ x, R.EvenlyTame (𝓝 s) (fun r ↦ R.gen (R.semi (T - r) f)) x := fun x ↦
      (hf.evenly_semi (eventually_abs_sub_le T s) x).gen
    have h3 : ∀ x, R.EvenlyTame (𝓝 s)
        (fun r y ↦ -θ * (Real.exp (θ * R.semi (T - r) f y) * R.gen (R.semi (T - r) f) y)) x :=
      fun x ↦ ((h1 x).mul (h2 x)).const_mul (-θ)
    have t3 : R.Tame fun y ↦ -θ * (Real.exp (θ * R.semi (T - s) f y) *
        R.gen (R.semi (T - s) f) y) := EvenlyTame.tame h3 (pure_le_nhds s)
    have h4 : ∀ r y, HasDerivAt (fun r ↦ Real.exp (θ * R.semi (T - r) f y))
        (-θ * (Real.exp (θ * R.semi (T - r) f y) * R.gen (R.semi (T - r) f) y)) r := fun r y ↦
      ((hasDerivAt_semi_sub hf T r y).const_mul θ).exp.congr_deriv (by ring)
    have h5 : HasDerivAt mexp (R.semi s (R.gen fun y ↦ Real.exp (θ * R.semi (T - s) f y)) x +
        R.semi s (fun y ↦ -θ * (Real.exp (θ * R.semi (T - s) f y) *
          R.gen (R.semi (T - s) f) y)) x) s := by
      rw [hmexp]
      exact hasDerivAt_semi_moving (v := fun r y ↦ Real.exp (θ * R.semi (T - r) f y))
        (tE s hs') (h3 x) (Eventually.of_forall h4)
    refine ⟨_, h5, ?_⟩
    have h6 : ∀ y, R.gen (fun z ↦ Real.exp (θ * R.semi (T - s) f z)) y +
        -θ * (Real.exp (θ * R.semi (T - s) f y) * R.gen (R.semi (T - s) f) y) ≤
          ρ * Real.exp (θ * R.semi (T - s) f y) := by
      intro y
      have hS := h (T - s) (by linarith [hs.2]) (by linarith [hs.1])
      have h7 := hS.gen_exp_le hR θ y
      have h8 := mul_le_mul_of_nonneg_left (hS.gen_le y)
        (mul_nonneg hρ0 (Real.exp_pos (θ * R.semi (T - s) f y)).le)
      rw [mul_one] at h8
      have h10 : Real.exp (θ * R.semi (T - s) f y) *
          ((Real.exp θ - 1) * R.gen (R.semi (T - s) f) y) +
          -θ * (Real.exp (θ * R.semi (T - s) f y) * R.gen (R.semi (T - s) f) y) =
          ρ * Real.exp (θ * R.semi (T - s) f y) * R.gen (R.semi (T - s) f) y := by
        rw [hρ]
        ring
      linarith
    have h9 := semi_le_semi hR hs.1.le (Variance.tame_add (tE s hs').gen t3)
      (Variance.tame_mul_left (tE s hs') ρ) h6 x
    rw [Variance.semi_add_fun (tE s hs').gen t3] at h9
    rw [hmexp]
    exact h9.trans_eq (Variance.semi_mul_left R s ρ _ x)
  have hc : ContinuousOn mexp (Icc 0 T) := by
    intro s _
    rw [hmexp]
    refine tendsto_semi (tendsto_id.mono_left nhdsWithin_le_nhds) (hev s x) fun y ↦ ?_
    have h1 : Continuous fun r ↦ Real.exp (θ * R.semi (T - r) f y) :=
      Real.continuous_exp.comp (continuous_const.mul (continuous_semi_sub hf T y))
    exact (h1.tendsto s).mono_left nhdsWithin_le_nhds
  -- so `exp (-ρ s) * mexp s` does not increase
  have ha : AntitoneOn (fun s ↦ Real.exp (-ρ * s) * mexp s) (Icc 0 T) := by
    have h1 : ∀ s, HasDerivAt (fun r ↦ Real.exp (-ρ * r)) (Real.exp (-ρ * s) * -ρ) s := fun s ↦
      ((hasDerivAt_id' s).const_mul (-ρ)).exp.congr_deriv (by ring)
    have h2 : Continuous fun r ↦ Real.exp (-ρ * r) := by fun_prop
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 T) (h2.continuousOn.mul hc) ?_ ?_
    · intro s hs
      rw [interior_Icc] at hs
      obtain ⟨d, h2, -⟩ := hd s hs
      exact ((h1 s).mul h2).differentiableAt.differentiableWithinAt
    · intro s hs
      rw [interior_Icc] at hs
      obtain ⟨d, h2, h3⟩ := hd s hs
      have h4 : HasDerivAt (fun s ↦ Real.exp (-ρ * s) * mexp s)
          (Real.exp (-ρ * s) * (d - ρ * mexp s)) s := ((h1 s).mul h2).congr_deriv (by ring)
      rw [h4.deriv]
      have h5 := mul_nonneg (Real.exp_pos (-ρ * s)).le (sub_nonneg.2 h3)
      linarith
  have h1 : Real.exp (-ρ * T) * mexp T ≤ Real.exp (-ρ * 0) * mexp 0 :=
    ha (left_mem_Icc.2 hT) (right_mem_Icc.2 hT) hT
  have h2 : mexp 0 = Real.exp (θ * R.semi T f x) := by
    have t0 := tE 0 (left_mem_Icc.2 hT)
    rw [sub_zero] at t0
    rw [hmexp]
    simp only [sub_zero]
    rw [semi_zero t0]
  have h3 : mexp T = R.semi T (fun y ↦ Real.exp (θ * f y)) x := by
    rw [hmexp]
    simp only [sub_self, semi_zero hf]
  rw [h2, h3, mul_zero, Real.exp_zero, one_mul] at h1
  have h4 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (T * ρ)).le
  rw [← mul_assoc, ← Real.exp_add, ← Real.exp_add] at h4
  have e1 : T * ρ + -ρ * T = 0 := by ring
  rw [e1, Real.exp_zero, one_mul, add_comm (T * ρ)] at h4
  rw [← hρ]
  exact h4

end Exponential

/-! ### Moments -/

omit [Fintype I] in
theorem tame_of_abs_le (hg : R.Tame g) (h : ∀ y, |f y| ≤ g y) : R.Tame f := fun x ↦ by
  obtain ⟨C, B, hC, hB, h1⟩ := hg x
  exact ⟨C, B, hC, hB, fun l ↦ (h _).trans ((le_abs_self _).trans (h1 l))⟩

/-- **Moments under small influences.**  Up to any time `S ≥ 1`, the deviation from the mean has at
most the size of the square root of `S`. -/
theorem semi_abs_pow_le (hR : R.Nonneg) {t S : ℝ} (ht : 0 ≤ t) (htS : t ≤ S) (hS : 1 ≤ S)
    (hf : R.Tame f) (h : ∀ r, 0 ≤ r → r ≤ t → R.SmallRaise (R.semi r f)) (n : ℕ) (x : Ω) :
    R.semi t (fun y ↦ |f y - R.semi t f x| ^ n) x ≤
      2 * Real.exp 1 * (n ! : ℝ) * Real.sqrt S ^ n := by
  obtain ⟨m, hm⟩ : ∃ m, m = R.semi t f x := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = Real.sqrt S := ⟨_, rfl⟩
  have hb1 : 1 ≤ b := by
    rw [hb]
    exact Real.one_le_sqrt.2 hS
  have hb0 : 0 < b := zero_lt_one.trans_le hb1
  have hbS : b ^ 2 = S := by
    rw [hb]
    exact Real.sq_sqrt (ht.trans htS)
  rw [← hm, ← hb]
  -- both exponential moments with the exponent `1 / √S`
  have hE : ∀ θ : ℝ, |θ| = b⁻¹ → R.Tame (fun y ↦ Real.exp (θ * f y)) ∧
      Real.exp (-(θ * m)) * R.semi t (fun y ↦ Real.exp (θ * f y)) x ≤ Real.exp 1 := by
    intro θ hθ
    constructor
    · have h1 := EvenlyTame.tame (evenlyTame_exp hf h θ t)
        (pure_le_nhdsWithin (right_mem_Icc.2 ht))
      simpa only [sub_self, semi_zero hf] using h1
    · have h1 := mul_le_mul_of_nonneg_left (semi_exp_le hR ht hf h θ x)
        (Real.exp_pos (-(θ * m))).le
      refine h1.trans ?_
      rw [← Real.exp_add, ← hm]
      refine Real.exp_le_exp.2 ?_
      have h2 : |θ| ≤ 1 := by
        rw [hθ]
        exact inv_le_one_of_one_le₀ hb1
      have h3 := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le h2)).2
      have h4 : S * θ ^ 2 = 1 := by
        rw [← sq_abs, hθ, ← hbS, ← mul_pow, mul_inv_cancel₀ hb0.ne', one_pow]
      have h5 := (mul_le_mul_of_nonneg_left h3 ht).trans
        (mul_le_mul_of_nonneg_right htS (sq_nonneg θ))
      rw [h4] at h5
      linarith
  obtain ⟨t1, e1⟩ := hE b⁻¹ (abs_of_pos (inv_pos.2 hb0))
  obtain ⟨t2, e2⟩ := hE (-b⁻¹) (by rw [abs_neg, abs_of_pos (inv_pos.2 hb0)])
  have t3 := Variance.tame_mul_left (Variance.tame_add
    (Variance.tame_mul_left t1 (Real.exp (-(b⁻¹ * m))))
    (Variance.tame_mul_left t2 (Real.exp (-(-b⁻¹ * m))))) ((n ! : ℝ) * b ^ n)
  have h1 : ∀ y, |f y - m| ^ n ≤ (n ! : ℝ) * b ^ n *
      (Real.exp (-(b⁻¹ * m)) * Real.exp (b⁻¹ * f y) +
        Real.exp (-(-b⁻¹ * m)) * Real.exp (-b⁻¹ * f y)) := by
    intro y
    have h2 := Real.pow_div_factorial_le_exp (b⁻¹ * |f y - m|) (by positivity) n
    have h3 : Real.exp (b⁻¹ * |f y - m|) ≤ Real.exp (-(b⁻¹ * m)) * Real.exp (b⁻¹ * f y) +
        Real.exp (-(-b⁻¹ * m)) * Real.exp (-b⁻¹ * f y) := by
      rw [← Real.exp_add, ← Real.exp_add]
      rcases abs_cases (f y - m) with ⟨h4, _⟩ | ⟨h4, _⟩
      · have h5 : b⁻¹ * |f y - m| = -(b⁻¹ * m) + b⁻¹ * f y := by
          rw [h4]
          ring
        rw [h5]
        exact le_add_of_nonneg_right (Real.exp_pos _).le
      · have h5 : b⁻¹ * |f y - m| = -(-b⁻¹ * m) + -b⁻¹ * f y := by
          rw [h4]
          ring
        rw [h5]
        exact le_add_of_nonneg_left (Real.exp_pos _).le
    have h6 : (0 : ℝ) < (n ! : ℝ) := Nat.cast_pos.2 (Nat.factorial_pos n)
    have h7 : |f y - m| ^ n = (n ! : ℝ) * b ^ n * ((b⁻¹ * |f y - m|) ^ n / (n ! : ℝ)) := by
      rw [mul_pow, inv_pow]
      field_simp
    rw [h7]
    exact mul_le_mul_of_nonneg_left (h2.trans h3) (by positivity)
  have h2 := semi_le_semi hR ht (tame_of_abs_le t3 fun y ↦ by
    rw [abs_of_nonneg (pow_nonneg (abs_nonneg _) n)]
    exact h1 y) t3 h1 x
  rw [Variance.semi_mul_left, Variance.semi_add_fun
    (Variance.tame_mul_left t1 _) (Variance.tame_mul_left t2 _), Variance.semi_mul_left,
    Variance.semi_mul_left] at h2
  refine h2.trans ?_
  calc (n ! : ℝ) * b ^ n * (Real.exp (-(b⁻¹ * m)) * R.semi t (fun y ↦ Real.exp (b⁻¹ * f y)) x +
        Real.exp (-(-b⁻¹ * m)) * R.semi t (fun y ↦ Real.exp (-b⁻¹ * f y)) x)
      ≤ (n ! : ℝ) * b ^ n * (Real.exp 1 + Real.exp 1) :=
        mul_le_mul_of_nonneg_left (add_le_add e1 e2) (by positivity)
    _ = 2 * Real.exp 1 * (n ! : ℝ) * b ^ n := by ring

end KExclusionFlux.Growth.Rings
