/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FiniteRangeExclusion.Tasep.WalkKernel

/-!
# Tail bounds for the stopped walk

A superharmonic function above the stopped values bounds the expectation. With exponential
functions this gives the decay of the walk expectation for starting points far below the
boundary, without probabilistic maximal inequalities.
-/

@[expose] public section

set_option autoImplicit false

namespace FiniteRangeExclusion.Tasep

/-- Only the values of `B` at the possible points of the first passage matter. -/
theorem walkSum_congr (y : ℕ → ℤ) {B B' : ℕ → ℤ → ℝ} (N j₀ : ℕ)
    (h : ∀ j v, j₀ ≤ j → j < N → y j < v → (0 < j → v < y (j - 1)) → B j v = B' j v) :
    ∀ (n j : ℕ), j₀ ≤ j → j + n ≤ N → ∀ w : ℤ, (0 < j → w < y (j - 1)) →
      walkSum y B n j w = walkSum y B' n j w := by
  intro n
  induction n with
  | zero => intro j _ _ w _; rfl
  | succ n ih =>
    intro j h0 hj w hw'
    rw [walkSum, walkSum]
    split_ifs with hw
    · exact h j w h0 (by omega) hw hw'
    · refine tsum_congr fun s => ?_
      rw [ih (j + 1) (by omega) (by omega) _ fun _ => ?_]
      rw [Nat.add_sub_cancel]
      omega

/-- The walk expectation is linear in the values. -/
theorem walkSum_const_mul (y : ℕ → ℤ) (B : ℕ → ℤ → ℝ) (a : ℝ) :
    ∀ (n j : ℕ) (w : ℤ),
      walkSum y (fun j v => a * B j v) n j w = a * walkSum y B n j w := by
  intro n
  induction n with
  | zero => intro j w; simp [walkSum]
  | succ n ih =>
    intro j w
    rw [walkSum, walkSum]
    split_ifs with hw
    · rfl
    · rw [← tsum_mul_left]
      exact tsum_congr fun s => by rw [ih]; ring

/-- **The majorant principle.** -/
theorem abs_walkSum_le_majorant (y : ℕ → ℤ) (B Φ : ℕ → ℤ → ℝ) (N : ℕ) (hΦ : ∀ j w, 0 ≤ Φ j w)
    (hB : ∀ j v, j < N → y j < v → (0 < j → v < y (j - 1)) → |B j v| ≤ Φ j v)
    (hS : ∀ j w, Summable (fun s : ℕ => (1 / 2 : ℝ) ^ (s + 1) * Φ (j + 1) (w - 1 - s)) ∧
      ∑' s : ℕ, (1 / 2 : ℝ) ^ (s + 1) * Φ (j + 1) (w - 1 - s) ≤ Φ j w) :
    ∀ (n j : ℕ), j + n ≤ N → ∀ w : ℤ, (0 < j → w < y (j - 1)) →
      |walkSum y B n j w| ≤ Φ j w := by
  intro n
  induction n with
  | zero =>
    intro j _ w _
    rw [walkSum, abs_zero]
    exact hΦ j w
  | succ n ih =>
    intro j hj w hw
    rw [walkSum]
    split_ifs with h
    · exact hB j w (by omega) h hw
    have hle : ∀ s : ℕ, ‖(1 / 2 : ℝ) ^ (s + 1) * walkSum y B n (j + 1) (w - 1 - s)‖
        ≤ (1 / 2 : ℝ) ^ (s + 1) * Φ (j + 1) (w - 1 - s) := by
      intro s
      rw [norm_mul, norm_pow, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      refine mul_le_mul_of_nonneg_left (ih (j + 1) (by omega) _ fun _ => ?_) (by positivity)
      rw [Nat.add_sub_cancel]
      omega
    have h2 := tsum_of_norm_bounded (hS j w).1.hasSum hle
    rw [Real.norm_eq_abs] at h2
    exact h2.trans (hS j w).2

/-- The Laplace transform of one step is at most `exp (λ²)`. -/
theorem exp_div_le_exp_sq {a : ℝ} (h0 : 0 ≤ a) (h1 : a ≤ 1) :
    Real.exp a / (2 - Real.exp (-a)) ≤ Real.exp (a ^ 2) := by
  have he : Real.exp (-a) ≤ 1 - a + a ^ 2 / 2 := by
    have h := Real.quadratic_le_exp_of_nonneg h0
    have hp : 0 < 1 + a + a ^ 2 / 2 := by positivity
    rw [Real.exp_neg]
    refine (inv_anti₀ hp h).trans ?_
    rw [inv_le_iff_one_le_mul₀ hp]
    nlinarith [sq_nonneg (a ^ 2)]
  set x : ℝ := a - a ^ 2 / 2 with hx
  have hx0 : 0 ≤ x := by rw [hx]; nlinarith
  have hlog : a - a ^ 2 ≤ Real.log (1 + x) := by
    have h := Real.one_sub_inv_le_log_of_pos (show 0 < 1 + x by linarith)
    refine le_trans ?_ h
    have e : 1 - (1 + x)⁻¹ = x / (1 + x) := by
      have : (1 + x) ≠ 0 := by positivity
      field_simp
      ring
    rw [e, le_div_iff₀ (by linarith)]
    rw [hx]
    nlinarith [pow_nonneg h0 3, pow_nonneg h0 4, mul_nonneg (pow_nonneg h0 3) (sub_nonneg.2 h1)]
  have h2 : 1 + x ≤ 2 - Real.exp (-a) := by rw [hx]; linarith
  have h3 : Real.exp (a - a ^ 2) ≤ 2 - Real.exp (-a) := by
    refine le_trans ?_ h2
    rw [← Real.exp_log (show 0 < 1 + x by linarith)]
    exact Real.exp_le_exp.2 hlog
  rw [div_le_iff₀ ((Real.exp_pos _).trans_le h3)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h3 (Real.exp_nonneg _))
  rw [← Real.exp_add]
  exact Real.exp_le_exp.2 (by linarith)

theorem hasSum_half_pow_exp {a : ℝ} (h0 : 0 ≤ a) :
    HasSum (fun s : ℕ => (1 / 2 : ℝ) ^ (s + 1) * Real.exp (a * (1 - s)))
      (Real.exp a / (2 - Real.exp (-a))) := by
  have hr : Real.exp (-a) / 2 < 1 := by
    have : Real.exp (-a) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    linarith
  have h := (hasSum_geometric_of_lt_one (by positivity) hr).mul_left (Real.exp a / 2)
  have e : Real.exp a / 2 * (1 - Real.exp (-a) / 2)⁻¹
      = Real.exp a / (2 - Real.exp (-a)) := by
    have h2 : (2 - Real.exp (-a)) ≠ 0 := by
      have : Real.exp (-a) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
      intro h3
      linarith
    field_simp
  rw [e] at h
  refine h.congr_fun fun s => ?_
  have : Real.exp (a * (1 - s)) = Real.exp a * Real.exp (-a) ^ s := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    ring
  rw [this, pow_succ, div_pow, one_div_pow]
  ring

/-- **Exponential bound for the walk.** -/
theorem abs_walkSum_le_exp (y : ℕ → ℤ) (B : ℕ → ℤ → ℝ) (N : ℕ) (c : ℤ) {a M : ℝ}
    (h0 : 0 ≤ a) (h1 : a ≤ 1) (hM : 0 ≤ M)
    (hB : ∀ j v, j < N → y j < v → (0 < j → v < y (j - 1)) →
      |B j v| ≤ M * Real.exp (a * (v + 2 * j - c) - a ^ 2 * j))
    (w : ℤ) : |walkSum y B N 0 w| ≤ M * Real.exp (a * (w - c)) := by
  set Φ : ℕ → ℤ → ℝ := fun j v => M * Real.exp (a * (v + 2 * j - c) - a ^ 2 * j) with hΦ
  have h := abs_walkSum_le_majorant y B Φ N (fun j v => mul_nonneg hM (Real.exp_nonneg _)) hB
    (fun j v => ?_) N 0 (by omega) w (fun h => absurd h (lt_irrefl _))
  · simpa [hΦ] using h
  have hs := (hasSum_half_pow_exp h0).mul_left
    (M * Real.exp (a * (v + 2 * j - c) - a ^ 2 * j - a ^ 2))
  have e : ∀ s : ℕ, (1 / 2 : ℝ) ^ (s + 1) * Φ (j + 1) (v - 1 - s)
      = M * Real.exp (a * (v + 2 * j - c) - a ^ 2 * j - a ^ 2)
        * ((1 / 2 : ℝ) ^ (s + 1) * Real.exp (a * (1 - s))) := by
    intro s
    have : a * (((v - 1 - s : ℤ) : ℝ) + 2 * ((j + 1 : ℕ) : ℝ) - c) - a ^ 2 * ((j + 1 : ℕ) : ℝ)
        = (a * (v + 2 * j - c) - a ^ 2 * j - a ^ 2) + a * (1 - s) := by
      push_cast
      ring
    simp only [hΦ]
    rw [this, Real.exp_add]
    ring
  have hs' := hs.congr_fun e
  refine ⟨hs'.summable, ?_⟩
  rw [hs'.tsum_eq]
  refine (mul_le_mul_of_nonneg_left (exp_div_le_exp_sq h0 h1)
    (mul_nonneg hM (Real.exp_nonneg _))).trans_eq ?_
  rw [mul_assoc, ← Real.exp_add, sub_add_cancel]

/-- `a σ - κ σ³ ≤ a √(a/κ)`. -/
theorem linear_sub_cubic_le {a κ σ : ℝ} (ha : 0 ≤ a) (hκ : 0 < κ) (hσ : 0 ≤ σ) :
    a * σ - κ * σ ^ 3 ≤ a * Real.sqrt (a / κ) := by
  rcases le_total σ (Real.sqrt (a / κ)) with h | h
  · have h1 := mul_le_mul_of_nonneg_left h ha
    have h2 : 0 ≤ κ * σ ^ 3 := by positivity
    linarith
  have h1 : a / κ ≤ σ ^ 2 := by
    have := pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2
    rwa [Real.sq_sqrt (div_nonneg ha hκ.le)] at this
  rw [div_le_iff₀ hκ] at h1
  have h2 : a * σ ≤ κ * σ ^ 3 := by
    have := mul_le_mul_of_nonneg_right h1 hσ
    nlinarith
  have h3 : 0 ≤ a * Real.sqrt (a / κ) := mul_nonneg ha (Real.sqrt_nonneg _)
  linarith

/-- **Decay of the walk expectation** when the values decay cubically in the level and the
boundary is bounded below linearly. -/
theorem abs_walkSum_le_of_cubic (y : ℕ → ℤ) (B : ℕ → ℤ → ℝ) (N : ℕ) (c : ℤ)
    {δ μ K κ C : ℝ} (hδ : 0 < δ) (hμ : 0 ≤ μ) (hμδ : μ * δ ≤ 1) (hK : 0 ≤ K) (hκ : 0 < κ)
    (hC : 0 ≤ C)
    (hy : ∀ j < N, -(C * (1 + δ ^ 2 * j)) ≤ δ * (y j + 2 * j - c))
    (hB : ∀ j v, j < N → y j < v → (0 < j → v < y (j - 1)) →
      |B j v| ≤ K * Real.exp (-(κ * (δ ^ 2 * j) ^ 3)))
    (w : ℤ) : |walkSum y B N 0 w| ≤ K * Real.exp (μ * C
      + (μ * C + μ ^ 2) * Real.sqrt ((μ * C + μ ^ 2) / κ) + μ * (δ * (w - c))) := by
  set A := μ * C + μ ^ 2 with hA
  have hA0 : 0 ≤ A := by positivity
  set M := K * Real.exp (μ * C + A * Real.sqrt (A / κ)) with hM
  have h := abs_walkSum_le_exp y B N c (a := μ * δ) (M := M) (mul_nonneg hμ hδ.le) hμδ
    (mul_nonneg hK (Real.exp_nonneg _)) (fun j v hj h1 h2 => ?_) w
  · refine h.trans_eq ?_
    rw [hM, mul_assoc, ← Real.exp_add]
    congr 2
    ring
  refine (hB j v hj h1 h2).trans ?_
  rw [hM, mul_assoc, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hK
  have hσ : 0 ≤ δ ^ 2 * (j : ℝ) := by positivity
  have h3 := linear_sub_cubic_le hA0 hκ hσ
  have h4 : -(C * (1 + δ ^ 2 * j)) ≤ δ * (v + 2 * j - c) := by
    refine (hy j hj).trans (mul_le_mul_of_nonneg_left ?_ hδ.le)
    have : (y j : ℝ) ≤ v := by exact_mod_cast h1.le
    linarith
  have h5 := mul_le_mul_of_nonneg_left h4 hμ
  have e : μ * δ * (v + 2 * j - c) - (μ * δ) ^ 2 * j
      = μ * (δ * (v + 2 * j - c)) - μ ^ 2 * (δ ^ 2 * j) := by ring
  rw [e]
  have e2 : A * (δ ^ 2 * j) = μ * C * (δ ^ 2 * j) + μ ^ 2 * (δ ^ 2 * j) := by
    rw [hA]; ring
  linarith

end FiniteRangeExclusion.Tasep
