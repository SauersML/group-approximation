/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FiniteRangeExclusion.Growth.Starts.WalkStatement
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
public import Mathlib.Tactic

/-!
# Walks with a small drift: one maximal inequality

If `exp (g * step - κ)` has mean at most one, then the products of these factors along the walk stay
below `exp L` with probability at least `1 - exp (-L)` (`chance_exceeds`).  The proof looks at the
first step.  The statements `StaysAbove`, `StaysBelow` and `MovesLittle` are special cases.
-/

@[expose] public section


set_option autoImplicit false

namespace FiniteRangeExclusion.Growth.Walk

/-! ### The mean over the steps -/

theorem prob_nonneg (q : ℝ) : 0 ≤ prob q :=
  div_nonneg (Real.exp_pos q).le (mul_pos two_pos (Real.cosh_pos q)).le

theorem prob_add (q : ℝ) : prob q + prob (-q) = 1 := by
  have h : 2 * Real.cosh q ≠ 0 := (mul_pos two_pos (Real.cosh_pos q)).ne'
  rw [prob, prob, Real.cosh_neg, ← add_div, div_eq_one_iff_eq h, Real.cosh_eq]
  ring

theorem rise_nil : rise [] = 0 :=
  rfl

theorem rise_true (l : List Bool) : rise (true :: l) = 1 + rise l := by
  simp [rise]

theorem rise_false (l : List Bool) : rise (false :: l) = -1 + rise l := by
  simp [rise]

theorem mean_mono {q : ℝ} {n : ℕ} {F G : List Bool → ℝ} (h : ∀ l, l.length = n → F l ≤ G l) :
    mean q n F ≤ mean q n G := by
  induction n generalizing F G with
  | zero => exact h [] rfl
  | succ n ih =>
    simp only [mean]
    exact add_le_add
      (mul_le_mul_of_nonneg_left (ih fun l hl ↦ h _ (by rw [List.length_cons, hl]))
        (prob_nonneg q))
      (mul_le_mul_of_nonneg_left (ih fun l hl ↦ h _ (by rw [List.length_cons, hl]))
        (prob_nonneg (-q)))

theorem mean_add (q : ℝ) (n : ℕ) (F G : List Bool → ℝ) :
    mean q n (fun l ↦ F l + G l) = mean q n F + mean q n G := by
  induction n generalizing F G with
  | zero => rfl
  | succ n ih =>
    simp only [mean]
    rw [ih fun l ↦ F (true :: l), ih fun l ↦ F (false :: l)]
    ring

theorem mean_const_mul (q : ℝ) (n : ℕ) (c : ℝ) (F : List Bool → ℝ) :
    mean q n (fun l ↦ c * F l) = c * mean q n F := by
  induction n generalizing F with
  | zero => rfl
  | succ n ih =>
    simp only [mean]
    rw [ih fun l ↦ F (true :: l), ih fun l ↦ F (false :: l)]
    ring

theorem mean_const (q : ℝ) (n : ℕ) (c : ℝ) : mean q n (fun _ ↦ c) = c := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [mean]
    rw [ih, ← add_mul, prob_add, one_mul]

theorem mean_sum {ι : Type*} (q : ℝ) (n : ℕ) (s : Finset ι) (F : ι → List Bool → ℝ) :
    mean q n (fun l ↦ ∑ i ∈ s, F i l) = ∑ i ∈ s, mean q n (F i) := by
  induction n generalizing F with
  | zero => rfl
  | succ n ih =>
    simp only [mean]
    rw [ih fun i l ↦ F i (true :: l), ih fun i l ↦ F i (false :: l), Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib]

/-! ### Probabilities -/

theorem ite_le_ite {P P' : Prop} [Decidable P] [Decidable P'] (h : P → P') :
    (if P then (1 : ℝ) else 0) ≤ if P' then 1 else 0 := by
  by_cases h1 : P
  · rw [if_pos h1, if_pos (h h1)]
  · rw [if_neg h1]
    split_ifs
    · exact zero_le_one
    · exact le_rfl

theorem chance_mono {q : ℝ} {n : ℕ} {A B : Set (List Bool)} (h : ∀ l, l.length = n → l ∈ A → l ∈ B) :
    chance q n A ≤ chance q n B := by
  classical
  exact mean_mono fun l hl ↦ ite_le_ite (h l hl)

theorem chance_le_one (q : ℝ) (n : ℕ) (A : Set (List Bool)) : chance q n A ≤ 1 := by
  have h : chance q n A ≤ mean q n fun _ ↦ 1 := mean_mono fun l _ ↦ by
    split_ifs
    · exact le_rfl
    · exact zero_le_one
  rwa [mean_const] at h

theorem chance_nonneg (q : ℝ) (n : ℕ) (A : Set (List Bool)) : 0 ≤ chance q n A := by
  have h : (mean q n fun _ ↦ 0) ≤ chance q n A := mean_mono fun l _ ↦ by
    split_ifs
    · exact zero_le_one
    · exact le_rfl
  rwa [mean_const] at h

theorem chance_le_add {q : ℝ} {n : ℕ} {A B C : Set (List Bool)} (h : ∀ l ∈ A, l ∈ B ∨ l ∈ C) :
    chance q n A ≤ chance q n B + chance q n C := by
  classical
  unfold chance
  rw [← mean_add]
  refine mean_mono fun l _ ↦ ?_
  by_cases hA : l ∈ A
  · rw [if_pos hA]
    rcases h l hA with hB | hC
    · rw [if_pos hB]
      split_ifs <;> norm_num
    · rw [if_pos hC]
      split_ifs <;> norm_num
  · rw [if_neg hA]
    split_ifs <;> norm_num

theorem chance_succ (q : ℝ) (n : ℕ) (A : Set (List Bool)) :
    chance q (n + 1) A =
      prob q * chance q n {l | true :: l ∈ A} + prob (-q) * chance q n {l | false :: l ∈ A} :=
  rfl

/-! ### The maximal inequality -/

/-- If `exp (g * step - κ)` has mean at most one, then `g * height - κ * time` ever reaches `L` with
probability at most `exp (-L)`. -/
theorem chance_exceeds {q g κ : ℝ}
    (h : prob q * Real.exp (g - κ) + prob (-q) * Real.exp (-g - κ) ≤ 1) (n : ℕ) (L : ℝ) :
    chance q n {l | ∃ x ≤ n, L ≤ g * (rise (l.take x) : ℝ) - κ * (x : ℕ)} ≤ Real.exp (-L) := by
  induction n generalizing L with
  | zero =>
    rcases le_or_gt L 0 with hL | hL
    · exact (chance_le_one _ _ _).trans (Real.one_le_exp (by linarith))
    · have h0 : ([] : List Bool) ∉
          {l : List Bool | ∃ x ≤ 0, L ≤ g * (rise (l.take x) : ℝ) - κ * (x : ℕ)} := by
        rintro ⟨x, hx, hl⟩
        obtain rfl : x = 0 := by omega
        rw [List.take_zero, rise_nil, Int.cast_zero, Nat.cast_zero] at hl
        linarith
      unfold chance
      simp only [mean]
      rw [if_neg h0]
      exact (Real.exp_pos _).le
  | succ n ih =>
    rcases le_or_gt L 0 with hL | hL
    · exact (chance_le_one _ _ _).trans (Real.one_le_exp (by linarith))
    · have ht : chance q n {l | true :: l ∈
          {l : List Bool | ∃ x ≤ n + 1, L ≤ g * (rise (l.take x) : ℝ) - κ * (x : ℕ)}} ≤
            Real.exp (-(L - (g - κ))) := by
        refine (chance_mono fun l _ hl ↦ ?_).trans (ih (L - (g - κ)))
        obtain ⟨x, hx, hl⟩ := hl
        cases x with
        | zero =>
          exfalso
          rw [List.take_zero, rise_nil, Int.cast_zero, Nat.cast_zero] at hl
          linarith
        | succ x =>
          refine ⟨x, by omega, ?_⟩
          rw [List.take_succ_cons, rise_true, Int.cast_add, Int.cast_one, Nat.cast_add,
            Nat.cast_one] at hl
          linarith
      have hf : chance q n {l | false :: l ∈
          {l : List Bool | ∃ x ≤ n + 1, L ≤ g * (rise (l.take x) : ℝ) - κ * (x : ℕ)}} ≤
            Real.exp (-(L - (-g - κ))) := by
        refine (chance_mono fun l _ hl ↦ ?_).trans (ih (L - (-g - κ)))
        obtain ⟨x, hx, hl⟩ := hl
        cases x with
        | zero =>
          exfalso
          rw [List.take_zero, rise_nil, Int.cast_zero, Nat.cast_zero] at hl
          linarith
        | succ x =>
          refine ⟨x, by omega, ?_⟩
          rw [List.take_succ_cons, rise_false, Int.cast_add, Int.cast_neg, Int.cast_one,
            Nat.cast_add, Nat.cast_one] at hl
          linarith
      rw [chance_succ]
      calc _ ≤ prob q * Real.exp (-(L - (g - κ))) + prob (-q) * Real.exp (-(L - (-g - κ))) :=
            add_le_add (mul_le_mul_of_nonneg_left ht (prob_nonneg q))
              (mul_le_mul_of_nonneg_left hf (prob_nonneg (-q)))
        _ = Real.exp (-L) * (prob q * Real.exp (g - κ) + prob (-q) * Real.exp (-g - κ)) := by
            rw [show -(L - (g - κ)) = -L + (g - κ) by ring,
              show -(L - (-g - κ)) = -L + (-g - κ) by ring, Real.exp_add, Real.exp_add]
            ring
        _ ≤ Real.exp (-L) * 1 := mul_le_mul_of_nonneg_left h (Real.exp_pos _).le
        _ = Real.exp (-L) := mul_one _

/-! ### The mean of one factor -/

theorem step_mean (q g κ : ℝ) :
    prob q * Real.exp (g - κ) + prob (-q) * Real.exp (-g - κ) =
      Real.exp (-κ) * Real.cosh (q + g) / Real.cosh q := by
  rw [prob, prob, Real.cosh_neg, Real.cosh_eq (q + g), sub_eq_add_neg g κ, sub_eq_add_neg (-g) κ,
    Real.exp_add g, Real.exp_add (-g), neg_add, Real.exp_add q g, Real.exp_add (-q) (-g)]
  ring

theorem sinh_abs_le (x : ℝ) : |Real.sinh x| ≤ |x| * Real.cosh x := by
  rw [Real.abs_sinh, ← Real.cosh_abs x]
  have h0 : 0 ≤ |x| := abs_nonneg x
  have h := Convex.image_sub_le_mul_sub_of_deriv_le (convex_Icc 0 |x|) (f := Real.sinh)
    Real.continuous_sinh.continuousOn Real.differentiable_sinh.differentiableOn
    (C := Real.cosh |x|) (fun y hy ↦ by
      have hy' := interior_subset hy
      rw [Real.deriv_sinh, Real.cosh_le_cosh, abs_abs, abs_of_nonneg hy'.1]
      exact hy'.2) 0 ⟨le_rfl, h0⟩ |x| ⟨h0, le_rfl⟩ h0
  rw [Real.sinh_zero, sub_zero, sub_zero] at h
  linarith

theorem cosh_add_le (q g : ℝ) :
    Real.cosh (q + g) ≤ Real.cosh q * Real.exp (|q| * |g| + g ^ 2 / 2) := by
  have hq := Real.cosh_pos q
  have hg := Real.cosh_pos g
  have h1 : Real.sinh q * Real.sinh g ≤ |q| * Real.cosh q * (|g| * Real.cosh g) := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul (sinh_abs_le q) (sinh_abs_le g) (abs_nonneg _)
      (mul_nonneg (abs_nonneg q) hq.le)
  have h2 : Real.cosh g * (1 + |q| * |g|) ≤ Real.exp (g ^ 2 / 2) * Real.exp (|q| * |g|) := by
    refine mul_le_mul (Real.cosh_le_exp_half_sq g) ?_ (by positivity) (Real.exp_pos _).le
    have := Real.add_one_le_exp (|q| * |g|)
    linarith
  calc Real.cosh (q + g) = Real.cosh q * Real.cosh g + Real.sinh q * Real.sinh g := Real.cosh_add q g
    _ ≤ Real.cosh q * (Real.cosh g * (1 + |q| * |g|)) := by linarith
    _ ≤ Real.cosh q * (Real.exp (g ^ 2 / 2) * Real.exp (|q| * |g|)) :=
        mul_le_mul_of_nonneg_left h2 hq.le
    _ = Real.cosh q * Real.exp (|q| * |g| + g ^ 2 / 2) := by
        rw [Real.exp_add]
        ring

theorem step_mean_le {q g κ : ℝ} (h : |q| * |g| + g ^ 2 / 2 ≤ κ) :
    prob q * Real.exp (g - κ) + prob (-q) * Real.exp (-g - κ) ≤ 1 := by
  rw [step_mean, div_le_one (Real.cosh_pos q)]
  calc Real.exp (-κ) * Real.cosh (q + g) ≤ Real.exp (-κ) * (Real.cosh q * Real.exp κ) := by
        refine mul_le_mul_of_nonneg_left ((cosh_add_le q g).trans ?_) (Real.exp_pos _).le
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 h) (Real.cosh_pos q).le
    _ = Real.cosh q * Real.exp (-κ + κ) := by
        rw [Real.exp_add]
        ring
    _ = Real.cosh q := by rw [neg_add_cancel, Real.exp_zero, mul_one]

theorem one_add_sq_half_le_cosh (y : ℝ) : 1 + y ^ 2 / 2 ≤ Real.cosh y := by
  have h1 : Real.cosh y = 1 + 2 * Real.sinh (y / 2) ^ 2 := by
    have h := Real.cosh_two_mul (y / 2)
    rw [Real.cosh_sq, mul_div_cancel₀ y (two_ne_zero)] at h
    linarith
  have h2 : (y / 2) ^ 2 ≤ Real.sinh (y / 2) ^ 2 := by
    refine sq_le_sq.2 ?_
    rw [Real.abs_sinh]
    exact Real.self_le_sinh_iff.2 (abs_nonneg _)
  rw [h1]
  linarith

/-- The factor for a walk of slope `A + 1` against the line of slope `A`. -/
theorem cosh_drift {A y : ℝ} (hA : 0 ≤ A) (hy : 0 ≤ y) (hy1 : y ≤ 1)
    (h : (A ^ 2 / 2 + A) * y ≤ 1 / 2) :
    Real.exp (A * y ^ 2) * Real.cosh (A * y) ≤ Real.cosh ((A + 1) * y) := by
  set u : ℝ := (A ^ 2 / 2 + A) * y ^ 2 with hu
  have hu0 : 0 ≤ u := by positivity
  have hu1 : u ≤ 1 := by
    have : u = (A ^ 2 / 2 + A) * y * y := by rw [hu]; ring
    rw [this]
    nlinarith
  have hu2 : u ^ 2 ≤ y ^ 2 / 2 := by
    have e : u ^ 2 = ((A ^ 2 / 2 + A) * y) ^ 2 * y ^ 2 := by rw [hu]; ring
    have h0 : 0 ≤ (A ^ 2 / 2 + A) * y := by positivity
    have h1 : ((A ^ 2 / 2 + A) * y) ^ 2 ≤ 1 / 2 := by nlinarith
    rw [e]
    have := mul_le_mul_of_nonneg_right h1 (sq_nonneg y)
    linarith
  have h3 : Real.exp u ≤ 1 + u + u ^ 2 := by
    have := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le (x := u) (by rwa [abs_of_nonneg hu0]))).2
    linarith
  calc Real.exp (A * y ^ 2) * Real.cosh (A * y)
      ≤ Real.exp (A * y ^ 2) * Real.exp ((A * y) ^ 2 / 2) :=
        mul_le_mul_of_nonneg_left (Real.cosh_le_exp_half_sq _) (Real.exp_pos _).le
    _ = Real.exp u := by
        rw [← Real.exp_add, hu]
        congr 1
        ring
    _ ≤ 1 + ((A + 1) * y) ^ 2 / 2 := by
        have e : ((A + 1) * y) ^ 2 / 2 = u + y ^ 2 / 2 := by rw [hu]; ring
        rw [e]
        linarith
    _ ≤ Real.cosh ((A + 1) * y) := one_add_sq_half_le_cosh _

/-! ### The three statements -/

/-- See `StaysAbove`. -/
theorem staysAbove : StaysAbove := by
  intro A hA
  have hE : 0 ≤ A ^ 2 / 2 + A := by positivity
  refine ⟨2 * (A ^ 2 / 2 + A) + 1, by linarith, fun ρ hρ n L ↦ ?_⟩
  have hρ1 : 1 ≤ ρ := by linarith
  have hρ0 : 0 < ρ := by linarith
  have hi : ρ⁻¹ * ρ = 1 := inv_mul_cancel₀ hρ0.ne'
  have hy : 0 ≤ ρ⁻¹ := (inv_pos.2 hρ0).le
  have hy1 : ρ⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hρ1
  have hEy : (A ^ 2 / 2 + A) * ρ⁻¹ ≤ 1 / 2 := by
    rw [← div_eq_mul_inv, div_le_iff₀ hρ0]
    linarith
  have hs : prob ((A + 1) / ρ) * Real.exp (-ρ⁻¹ - -(A * ρ⁻¹ ^ 2)) +
      prob (-((A + 1) / ρ)) * Real.exp (- -ρ⁻¹ - -(A * ρ⁻¹ ^ 2)) ≤ 1 := by
    rw [step_mean, div_le_one (Real.cosh_pos _), neg_neg]
    have e1 : (A + 1) / ρ + -ρ⁻¹ = A * ρ⁻¹ := by
      rw [div_eq_mul_inv]
      ring
    rw [e1, div_eq_mul_inv]
    exact cosh_drift hA hy hy1 hEy
  refine (chance_mono fun l _ hl ↦ ?_).trans (chance_exceeds hs n L)
  obtain ⟨x, hx, hl⟩ := hl
  refine ⟨x, hx, ?_⟩
  have h1 := mul_le_mul_of_nonneg_left hl hy
  have e2 : ρ⁻¹ * (A * (x : ℕ) / ρ - L * ρ) = A * ρ⁻¹ ^ 2 * (x : ℕ) - L := by
    rw [div_eq_mul_inv]
    linear_combination (-L) * hi
  rw [e2] at h1
  linarith

/-- See `StaysBelow`. -/
theorem staysBelow : StaysBelow := by
  intro Q q ρ L n hρ0 hq
  have hi : ρ⁻¹ * ρ = 1 := inv_mul_cancel₀ hρ0.ne'
  have hy : 0 ≤ ρ⁻¹ := (inv_pos.2 hρ0).le
  have hs : |q / ρ| * |ρ⁻¹| + ρ⁻¹ ^ 2 / 2 ≤ (Q + 1) * ρ⁻¹ ^ 2 := by
    rw [abs_div, abs_of_pos hρ0, abs_of_nonneg hy, div_eq_mul_inv |q| ρ]
    have := mul_le_mul_of_nonneg_right hq (sq_nonneg ρ⁻¹)
    have h2 := sq_nonneg ρ⁻¹
    nlinarith
  refine (chance_mono fun l _ hl ↦ ?_).trans (chance_exceeds (step_mean_le hs) n L)
  obtain ⟨x, hx, hl⟩ := hl
  refine ⟨x, hx, ?_⟩
  have h1 := mul_le_mul_of_nonneg_left hl hy
  have e2 : ρ⁻¹ * ((Q + 1) * (x : ℕ) / ρ + L * ρ) = (Q + 1) * ρ⁻¹ ^ 2 * (x : ℕ) + L := by
    rw [div_eq_mul_inv]
    linear_combination L * hi
  rw [e2] at h1
  linarith

/-- See `MovesLittle`. -/
theorem movesLittle : MovesLittle := by
  intro Q q ρ D γ n hρ0 hq hγ
  have hi : ρ⁻¹ * ρ = 1 := inv_mul_cancel₀ hρ0.ne'
  have hy : 0 ≤ ρ⁻¹ := (inv_pos.2 hρ0).le
  have hQ : 0 ≤ Q := (abs_nonneg q).trans hq
  set κ : ℝ := (Q * γ + γ ^ 2 / 2) * ρ⁻¹ ^ 2 with hκ
  have hκ0 : 0 ≤ κ := by positivity
  have hs : ∀ g : ℝ, |g| = γ * ρ⁻¹ → |q / ρ| * |g| + g ^ 2 / 2 ≤ κ := by
    intro g hg
    rw [← sq_abs g, hg, abs_div, abs_of_pos hρ0, hκ, div_eq_mul_inv |q| ρ]
    have h1 := mul_le_mul_of_nonneg_right hq (mul_nonneg hγ (sq_nonneg ρ⁻¹))
    linarith
  have hx' : ∀ x : ℕ, x ≤ n → κ * (x : ℕ) ≤ κ * n := fun x hx ↦
    mul_le_mul_of_nonneg_left (Nat.cast_le.2 hx) hκ0
  have e : Real.exp (n * ((Q * γ + γ ^ 2 / 2) / ρ ^ 2) - γ * D) = Real.exp (-(γ * D - κ * n)) := by
    congr 1
    rw [hκ]
    ring
  have h1 := chance_exceeds (step_mean_le (hs (γ * ρ⁻¹) (abs_of_nonneg (mul_nonneg hγ hy)))) n
    (γ * D - κ * n)
  have h2 := chance_exceeds (step_mean_le (hs (-(γ * ρ⁻¹))
    (by rw [abs_neg, abs_of_nonneg (mul_nonneg hγ hy)]))) n (γ * D - κ * n)
  rw [e, two_mul]
  refine (chance_le_add fun l hl ↦ ?_).trans (add_le_add h1 h2)
  obtain ⟨x, hx, hl⟩ := hl
  have h3 := hx' x hx
  have e3 : γ * ρ⁻¹ * (D * ρ) = γ * D := by linear_combination γ * D * hi
  rcases le_abs.1 hl with h4 | h4
  · left
    refine ⟨x, hx, ?_⟩
    have h5 := mul_le_mul_of_nonneg_left h4 (mul_nonneg hγ hy)
    rw [e3] at h5
    linarith
  · right
    refine ⟨x, hx, ?_⟩
    have h5 := mul_le_mul_of_nonneg_left h4 (mul_nonneg hγ hy)
    rw [e3] at h5
    linarith

end FiniteRangeExclusion.Growth.Walk
