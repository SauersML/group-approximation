/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import KExclusionFlux.KExclusion.Price.Joints
public import KExclusionFlux.KExclusion.Price.Slices

/-!
# There is no cone of directions with the same price

`noCone`: for prices that fluctuate, up to small powers, like the square root of the time, the mean
price is not linear on any cone of directions.  The exact assumptions are collected in the
definition of `Cone`.

Suppose that there is a cone `[lo, hi]`.  Take a time `n` and a place `y` for which the excess of
the best way from `0` to `y` is as large as it can be (`Cone.exists_gauged`); its mean square is
`R n ^ 2`.  There are two ways to go around: along `hi` and then along `lo`, or in the opposite
order, both in thin tubes that do not meet.

* A tube along an end of the cone has hardly any excess (`Cone.exists_slices`), and the pieces that
  connect the tubes are short and cost little.  So both ways are upper bounds for the best way, with
  means of about zero.
* The mean excess of the best way is not negative.  So both ways are nearly best ways.
* The two ways use different clocks and are independent.  Two independent numbers that are nearly
  equal are nearly constant.  So the excess is nearly zero, in units of `R n`.

This contradicts the choice of `n` and `y`, because large values of the excess are rare.

The same property of first passage percolation came first, in the two works named below; their
proofs were not checked here.  Two ideas are taken from there: a very long best way along an end of
the cone, which has to keep to its row, and the comparison of the prices of its pieces with
independent ones, because rows that change slowly are few.
OpenAI, *Strict convexity and differentiability of the planar exponential first-passage limit shape*
(24 September 2026), and S. Armstrong and A. Bou-Rabee, *Geodesics and the limit shape in planar
first-passage percolation* (28 November 2026), Part V.
Going around in two ways has relatives in Part V, read in the text of its public repository.
Lemma 4.2 there compares the prices at two neighboring cuts, once along a path near them and once
along paths far ahead, which use other weights; the error has the size of the unit.  Section 9.1
takes two crossings at different heights, whose prices differ with large probability.
What is different here: the excess grows like about the square root of the time, so there is one
scale at which everything can be measured in one unit, and going around once in two ways is enough.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory

namespace KExclusionFlux.KExclusion.Price

variable {a b w lo hi : ℝ} {g : ℝ → ℝ}

/-! ### Numbers -/

/-- **How long to go along each end.** -/
theorem exists_lengths {D v : ℝ} {y : ℤ} {n τ M : ℕ} (hD : 0 < D) (hM : 1 ≤ M) (hMτ : M ≤ τ)
    (hn : 32 * τ ≤ n) (hy : |(y : ℝ) - v * n| ≤ D / 4 * n) : ∃ f₁ f₂ ν : ℕ,
      n = τ + M * f₁ + τ + ν + τ + M * f₂ + τ ∧ 2 * τ ≤ ν ∧ ν ≤ 4 * τ ∧
      n ≤ 8 * (M * f₁) ∧ n ≤ 8 * (M * f₂) ∧
      |(y : ℝ) - v * n - D / 2 * ((M * f₁ : ℕ) - (M * f₂ : ℕ))| ≤ D * M := by
  have m₀ : (0 : ℝ) < M := by exact_mod_cast hM
  have mτ : (M : ℝ) ≤ τ := by exact_mod_cast hMτ
  have nR : 32 * (τ : ℝ) ≤ n := by exact_mod_cast hn
  have hM₂ : (0 : ℝ) < 2 * M := by linarith
  obtain ⟨y₁, y₂⟩ := abs_le.1 hy
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = 2 * ((y : ℝ) - v * n) / D := ⟨_, rfl⟩
  have u₁ : D * u = 2 * ((y : ℝ) - v * n) := by
    rw [hu]
    exact mul_div_cancel₀ _ hD.ne'
  have u₂ : u ≤ n / 2 := le_of_mul_le_mul_left (by linarith : D * u ≤ D * (n / 2)) hD
  have u₃ : -(n / 2) ≤ u := le_of_mul_le_mul_left (by linarith : D * -(n / 2) ≤ D * u) hD
  obtain ⟨f₁, hf₁⟩ : ∃ f : ℕ, f = ⌊((n : ℝ) - 6 * τ + u) / (2 * M)⌋₊ := ⟨_, rfl⟩
  obtain ⟨f₂, hf₂⟩ : ∃ f : ℕ, f = ⌊((n : ℝ) - 6 * τ - u) / (2 * M)⌋₊ := ⟨_, rfl⟩
  have a₁ : (f₁ : ℝ) * (2 * M) ≤ n - 6 * τ + u := by
    rw [← le_div_iff₀ hM₂, hf₁]
    exact Nat.floor_le (div_nonneg (by linarith) hM₂.le)
  have a₂ : (n : ℝ) - 6 * τ + u < (f₁ + 1) * (2 * M) := by
    rw [← div_lt_iff₀ hM₂, hf₁]
    exact Nat.lt_floor_add_one _
  have b₁ : (f₂ : ℝ) * (2 * M) ≤ n - 6 * τ - u := by
    rw [← le_div_iff₀ hM₂, hf₂]
    exact Nat.floor_le (div_nonneg (by linarith) hM₂.le)
  have b₂ : (n : ℝ) - 6 * τ - u < (f₂ + 1) * (2 * M) := by
    rw [← div_lt_iff₀ hM₂, hf₂]
    exact Nat.lt_floor_add_one _
  obtain ⟨n₁, hn₁⟩ : ∃ n₁ : ℕ, n₁ = M * f₁ := ⟨_, rfl⟩
  obtain ⟨n₂, hn₂⟩ : ∃ n₂ : ℕ, n₂ = M * f₂ := ⟨_, rfl⟩
  have e₁ : (n₁ : ℝ) = M * f₁ := by rw [hn₁, Nat.cast_mul]
  have e₂ : (n₂ : ℝ) = M * f₂ := by rw [hn₂, Nat.cast_mul]
  have a₃ : 2 * (n₁ : ℝ) ≤ n - 6 * τ + u := by linarith
  have a₄ : (n : ℝ) - 6 * τ + u < 2 * n₁ + 2 * M := by linarith
  have b₃ : 2 * (n₂ : ℝ) ≤ n - 6 * τ - u := by linarith
  have b₄ : (n : ℝ) - 6 * τ - u < 2 * n₂ + 2 * M := by linarith
  have c₁ : n₁ + n₂ + 6 * τ ≤ n := by
    have h₁ : (n₁ : ℝ) + n₂ + 6 * τ ≤ n := by linarith
    exact_mod_cast h₁
  have c₂ : n ≤ n₁ + n₂ + 8 * τ := by
    have h₁ : (n : ℝ) ≤ n₁ + n₂ + 8 * τ := by linarith
    exact_mod_cast h₁
  refine ⟨f₁, f₂, n - 4 * τ - n₁ - n₂, ?_, by omega, by omega, ?_, ?_, ?_⟩
  · rw [← hn₁, ← hn₂]
    omega
  · rw [← hn₁]
    have h₁ : (n : ℝ) ≤ 8 * n₁ := by linarith
    exact_mod_cast h₁
  · rw [← hn₂]
    have h₁ : (n : ℝ) ≤ 8 * n₂ := by linarith
    exact_mod_cast h₁
  · rw [← hn₁, ← hn₂]
    have h₁ : (y : ℝ) - v * n - D / 2 * ((n₁ : ℝ) - n₂) = D / 2 * (u - (n₁ - n₂)) := by linarith
    have h₂ : |u - ((n₁ : ℝ) - n₂)| ≤ M := abs_le.2 ⟨by linarith, by linarith⟩
    rw [h₁, abs_mul, abs_of_pos (half_pos hD)]
    have h₃ := mul_le_mul_of_nonneg_left h₂ (half_pos hD).le
    have h₄ := mul_pos hD m₀
    linarith

theorem exists_mul_pow_le {C l : ℝ} (hC : 0 ≤ C) (hl : 0 < l) {q : ℕ} (hq : q ≠ 0) :
    ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1 ∧ C * θ ^ q ≤ l := by
  have c₀ : 0 < C + 1 := by linarith
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ = min 1 (l / (C + 1)) := ⟨_, rfl⟩
  have h₀ : 0 < θ := by
    rw [hθ]
    exact lt_min one_pos (div_pos hl c₀)
  have h₁ : θ ≤ 1 := by
    rw [hθ]
    exact min_le_left _ _
  have h₂ : θ * (C + 1) ≤ l := by
    rw [← le_div_iff₀ c₀, hθ]
    exact min_le_right _ _
  have h₃ := mul_le_mul_of_nonneg_left (pow_le_of_le_one h₀.le h₁ hq) hC
  exact ⟨θ, h₀, h₁, by linarith⟩

/-! ### Both ways together -/

/-- **Going around in two ways.**  All numbers are given; what is needed about them is assumed. -/
theorem Cone.integral_abs_le (h : Cone a b w lo hi g) {κ C S s η I l R₁ R₂ : ℝ}
    {ρ P τ n₁ n₂ ν n k : ℕ} {y : ℤ} (hκ : 2 < κ) (hC : 0 ≤ C) (hρ : 1 ≤ ρ) (hP : 2 * ρ ≤ P)
    (hPτ : P ≤ τ) (hτ : 32 * (P : ℝ) ≤ (hi - lo) * τ) (hν : 2 * τ ≤ ν)
    (hn : n = τ + n₁ + τ + ν + τ + n₂ + τ) (hρ₁ : 2 * ρ ≤ n₁) (hρ₂ : 2 * ρ ≤ n₂)
    (hy : |(y : ℝ) - (lo + hi) / 2 * n| ≤ (hi - lo) / 4 * n)
    (hy' : |(y : ℝ) - (lo + hi) / 2 * n - (hi - lo) / 2 * ((n₁ : ℝ) - n₂)| ≤ 2 * P)
    (hl : 64 * (τ : ℝ) ≤ (hi - lo) * n)
    (r₁ : 0 < R₁) (r₂ : R₁ ≤ S) (r₃ : S ≤ 8 * R₁) (r₁' : 0 < R₂) (r₂' : R₂ ≤ S) (r₃' : S ≤ 8 * R₂)
    (dip₁ : ∀ (m : ℕ) (c : ℤ) (u : ℝ), 0 < u →
      blockLaw.real {ω | u * R₁ ≤ dip a b w m n₁ c ω} ≤ C * u ^ (-κ))
    (dip₂ : ∀ (m : ℕ) (c : ℤ) (u : ℝ), 0 < u →
      blockLaw.real {ω | u * R₂ ≤ dip a b w m n₂ c ω} ≤ C * u ^ (-κ))
    (hs : 0 < s) (hη : 0 ≤ η)
    (sl₁ : ∫ ω, clip (8 * s) (-depth a b w hi ρ 0 0 n₁ ω / R₁) ∂blockLaw ≤ η)
    (sl₂ : ∫ ω, clip (8 * s) (-depth a b w lo ρ 0 0 n₂ ω / R₂) ∂blockLaw ≤ η)
    (hl₀ : 0 < l) (hI : 5 * (l + I / l ^ k) ≤ η * S)
    (h₁ : ∀ (t : ℕ) (x c : ℤ), |(c : ℝ) - x - (lo + hi) / 2 * τ| ≤ (hi - lo) / 8 * τ →
      ∫ ω, cellMax (fun u ↦ excess a b w ω t τ x u) c P ^ (k + 1) ∂blockLaw ≤ I)
    (h₂ : ∀ (t : ℕ) (x c : ℤ), |(x : ℝ) - c - (lo + hi) / 2 * τ| ≤ (hi - lo) / 8 * τ →
      ∫ ω, cellMax (fun u ↦ excess a b w ω t τ u x) c P ^ (k + 1) ∂blockLaw ≤ I)
    (h₃ : ∀ (t : ℕ) (x x' : ℤ), |(x' : ℝ) - x - (lo + hi) / 2 * ν| ≤ (hi - lo) / 4 * ν →
      ∫ ω, max (excess a b w ω t ν x x') 0 ^ (k + 1) ∂blockLaw ≤ I)
    (hX : ∫ ω, excess a b w ω 0 n 0 y ^ 2 ∂blockLaw = S ^ 2) :
    ∫ ω, |excess a b w ω 0 n 0 y / S| ∂blockLaw ≤
      14 * (η + (1 + 4 * C / (1 - 2 ^ (2 - κ))) / (2 * s)) +
        10 * ((1 + 4 * C / (1 - 2 ^ (2 - κ))) / s) := by
  have ha := h.a_pos.le
  have hb := h.b_pos.le
  have S₀ : 0 < S := r₁.trans_le r₂
  have hD : 0 < hi - lo := sub_pos.2 h.lo_lt_hi
  have hD₂ : hi - lo ≤ 2 := by linarith [h.neg_one_lt, h.lt_one]
  have ρR : (1 : ℝ) ≤ ρ := by exact_mod_cast hρ
  have PR : 2 * (ρ : ℝ) ≤ P := by exact_mod_cast hP
  have νR : 2 * (τ : ℝ) ≤ ν := by exact_mod_cast hν
  have hn₀ : 1 ≤ n := by omega
  obtain ⟨C₄, hC₄⟩ : ∃ C₄ : ℝ, C₄ = 1 + 4 * C / (1 - 2 ^ (2 - κ)) := ⟨_, rfl⟩
  have C₅ : 1 ≤ C₄ := by
    have q₁ : (2 : ℝ) ^ (2 - κ) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
    have q₂ : 0 ≤ 4 * C / (1 - (2 : ℝ) ^ (2 - κ)) := div_nonneg (by linarith) (by linarith)
    rw [hC₄]
    linarith
  -- the directions of the short pieces
  obtain ⟨p, hp⟩ : ∃ p : ℤ, p = ⌊((lo + hi) / 2 + (hi - lo) / 16) * τ⌋ := ⟨_, rfl⟩
  obtain ⟨p', hp'⟩ : ∃ p : ℤ, p = ⌊((lo + hi) / 2 - (hi - lo) / 16) * τ⌋ := ⟨_, rfl⟩
  obtain ⟨o, ho⟩ : ∃ o : ℤ, o = ⌊(lo + hi) / 2 * τ⌋ := ⟨_, rfl⟩
  have p₁ := Int.floor_le (((lo + hi) / 2 + (hi - lo) / 16) * (τ : ℝ))
  have p₂ := Int.lt_floor_add_one (((lo + hi) / 2 + (hi - lo) / 16) * (τ : ℝ))
  have q₁ := Int.floor_le (((lo + hi) / 2 - (hi - lo) / 16) * (τ : ℝ))
  have q₂ := Int.lt_floor_add_one (((lo + hi) / 2 - (hi - lo) / 16) * (τ : ℝ))
  have o₁ := Int.floor_le ((lo + hi) / 2 * (τ : ℝ))
  have o₂ := Int.lt_floor_add_one ((lo + hi) / 2 * (τ : ℝ))
  rw [← hp] at p₁ p₂
  rw [← hp'] at q₁ q₂
  rw [← ho] at o₁ o₂
  have f₁ := Int.floor_le (hi * (n₁ : ℝ))
  have f₂ := Int.lt_floor_add_one (hi * (n₁ : ℝ))
  have g₁ := Int.floor_le (lo * (n₂ : ℝ))
  have g₂ := Int.lt_floor_add_one (lo * (n₂ : ℝ))
  have kp : |(p : ℝ) - (lo + hi) / 2 * τ| ≤ (hi - lo) / 8 * τ :=
    abs_le.2 ⟨by linarith, by linarith⟩
  have kp' : |(p' : ℝ) - (lo + hi) / 2 * τ| ≤ (hi - lo) / 8 * τ :=
    abs_le.2 ⟨by linarith, by linarith⟩
  have ko : |(o : ℝ) - (lo + hi) / 2 * τ| ≤ (hi - lo) / 8 * τ :=
    abs_le.2 ⟨by linarith, by linarith⟩
  have km : |(y : ℝ) - p - p' - ⌊hi * n₁⌋ - ⌊lo * n₂⌋ - 2 * o - (lo + hi) / 2 * ν| ≤
      (hi - lo) / 4 * ν := by
    have k₁ := mul_le_mul_of_nonneg_left νR hD.le
    obtain ⟨k₂, k₃⟩ := abs_le.1 hy'
    rw [hn] at k₂ k₃
    push_cast at k₂ k₃
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have km' : |(y : ℝ) - p' - p - ⌊lo * n₂⌋ - ⌊hi * n₁⌋ - 2 * o - (lo + hi) / 2 * ν| ≤
      (hi - lo) / 4 * ν := by
    have e : (y : ℝ) - p' - p - ⌊lo * n₂⌋ - ⌊hi * n₁⌋ - 2 * o - (lo + hi) / 2 * ν =
        (y : ℝ) - p - p' - ⌊hi * n₁⌋ - ⌊lo * n₂⌋ - 2 * o - (lo + hi) / 2 * ν := by ring
    rwa [e]
  -- the four tubes
  obtain ⟨T₁, T₁', T₁''⟩ := h.tube_facts hκ hC r₁ r₂ r₃ dip₁ hi hρ (by omega) hρ₁ hs hη sl₁ p τ
  obtain ⟨T₂, T₂', T₂''⟩ := h.tube_facts hκ hC r₁' r₂' r₃' dip₂ lo hρ (by omega) hρ₂ hs hη sl₂
    (y - p' - ⌊lo * n₂⌋) (τ + n₁ + τ + ν + τ)
  obtain ⟨T₃, T₃', T₃''⟩ := h.tube_facts hκ hC r₁' r₂' r₃' dip₂ lo hρ (by omega) hρ₂ hs hη sl₂ p' τ
  obtain ⟨T₄, T₄', T₄''⟩ := h.tube_facts hκ hC r₁ r₂ r₃ dip₁ hi hρ (by omega) hρ₁ hs hη sl₁
    (y - p - ⌊hi * n₁⌋) (τ + n₂ + τ + ν + τ)
  rw [← hC₄] at T₁' T₁'' T₂' T₂'' T₃' T₃'' T₄' T₄'' ⊢
  -- the short pieces
  have J₁ := hasMoments_joints ha hb w P τ n₁ ν n₂ p (p + ⌊hi * n₁⌋) (p + ⌊hi * n₁⌋ + o)
    (y - p' - ⌊lo * n₂⌋ - o) (y - p' - ⌊lo * n₂⌋) (y - p' - ⌊lo * n₂⌋ + ⌊lo * n₂⌋) y
  have J₂ := hasMoments_joints ha hb w P τ n₂ ν n₁ p' (p' + ⌊lo * n₂⌋) (p' + ⌊lo * n₂⌋ + o)
    (y - p - ⌊hi * n₁⌋ - o) (y - p - ⌊hi * n₁⌋) (y - p - ⌊hi * n₁⌋ + ⌊hi * n₁⌋) y
  have E₁ := integral_joints_le (w := w) (n₁ := n₁) (n₂ := n₂) ha hb hl₀ h₁ h₂ h₃ kp kp' ko km
  have E₂ := integral_joints_le (w := w) (n₁ := n₂) (n₂ := n₁) ha hb hl₀ h₁ h₂ h₃ kp' kp ko km'
  have small : 0 ≤ C₄ / (2 * s) := div_nonneg (by linarith) (by linarith)
  -- the two upper bounds
  have W₁ : ∀ ω, excess a b w ω 0 n 0 y / S ≤ -depth a b w hi ρ p τ n₁ ω / S +
      -depth a b w lo ρ (y - p' - ⌊lo * n₂⌋) (τ + n₁ + τ + ν + τ) n₂ ω / S +
      joints a b w P τ n₁ ν n₂ p (p + ⌊hi * n₁⌋) (p + ⌊hi * n₁⌋ + o)
        (y - p' - ⌊lo * n₂⌋ - o) (y - p' - ⌊lo * n₂⌋) (y - p' - ⌊lo * n₂⌋ + ⌊lo * n₂⌋) y ω / S := by
    intro ω
    have k₁ := excess_le_joints ha hb w hi lo hρ hP τ n₁ ν n₂ p (p + ⌊hi * n₁⌋ + o)
      (y - p' - ⌊lo * n₂⌋ - o) (y - p' - ⌊lo * n₂⌋) y ω
    rw [← hn] at k₁
    rw [← add_div, ← add_div]
    exact div_le_div_of_nonneg_right k₁ S₀.le
  have hn' : n = τ + n₂ + τ + ν + τ + n₁ + τ := by omega
  have W₂ : ∀ ω, excess a b w ω 0 n 0 y / S ≤ -depth a b w lo ρ p' τ n₂ ω / S +
      -depth a b w hi ρ (y - p - ⌊hi * n₁⌋) (τ + n₂ + τ + ν + τ) n₁ ω / S +
      joints a b w P τ n₂ ν n₁ p' (p' + ⌊lo * n₂⌋) (p' + ⌊lo * n₂⌋ + o)
        (y - p - ⌊hi * n₁⌋ - o) (y - p - ⌊hi * n₁⌋) (y - p - ⌊hi * n₁⌋ + ⌊hi * n₁⌋) y ω / S := by
    intro ω
    have k₁ := excess_le_joints ha hb w lo hi hρ hP τ n₂ ν n₁ p' (p' + ⌊lo * n₂⌋ + o)
      (y - p - ⌊hi * n₁⌋ - o) (y - p - ⌊hi * n₁⌋) y ω
    rw [← hn'] at k₁
    rw [← add_div, ← add_div]
    exact div_le_div_of_nonneg_right k₁ S₀.le
  -- they are independent
  have ind : IndepFun
      (fun ω ↦ clip s (-depth a b w hi ρ p τ n₁ ω / S) +
        clip s (-depth a b w lo ρ (y - p' - ⌊lo * n₂⌋) (τ + n₁ + τ + ν + τ) n₂ ω / S))
      (fun ω ↦ clip s (-depth a b w lo ρ p' τ n₂ ω / S) +
        clip s (-depth a b w hi ρ (y - p - ⌊hi * n₁⌋) (τ + n₂ + τ + ν + τ) n₁ ω / S))
      blockLaw := by
    refine indepFun_of_disjoint (disjoint_ways (n₁ := n₁) (n₂ := n₂) (ν := ν) (y := y)
      h.lo_lt_hi hD₂ hρ (by linarith) (hP.trans hPτ) hp hp' ?_ ?_)
      ((hasMoments_clip T₁.1 hs.le).add (hasMoments_clip T₂.1 hs.le)).1
      (fun ω ω' hω ↦ clip_depth_congr ω ω' hω)
      ((hasMoments_clip T₃.1 hs.le).add (hasMoments_clip T₄.1 hs.le)).1
      (fun ω ω' hω ↦ clip_depth_congr ω ω' hω)
    · rw [← hn]
      exact hy
    · rw [← hn]
      exact hl
  refine integral_abs_le_of_two_ways hs ((hasMoments_excess ha hb w 0 n 0 y).div_const S)
    T₁ T₂ T₃ T₄ (J₁.div_const S) (J₂.div_const S)
    (fun ω ↦ div_nonneg (joints_nonneg _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ω) S₀.le)
    (fun ω ↦ div_nonneg (joints_nonneg _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ω) S₀.le)
    W₁ W₂ ind ?_ ?_ T₁' T₂' T₃' T₄' T₁'' T₂'' T₃'' T₄'' ?_ ?_
  · rw [integral_div]
    exact div_nonneg ((mul_nonneg (Nat.cast_nonneg n) (h.nonneg _)).trans (h.mean_ge n y hn₀)) S₀.le
  · have e : ∫ ω, (excess a b w ω 0 n 0 y / S) ^ 2 ∂blockLaw = 1 := by
      simp only [div_pow]
      rw [integral_div, hX, div_self (pow_pos S₀ 2).ne']
    exact e.le.trans C₅
  · rw [integral_div]
    exact ((div_le_iff₀ S₀).2 (E₁.trans hI)).trans (le_add_of_nonneg_right small)
  · rw [integral_div]
    exact ((div_le_iff₀ S₀).2 (E₂.trans hI)).trans (le_add_of_nonneg_right small)

/-! ### The end -/

/-- **There is no cone of directions with the same price.** -/
theorem noCone : NoCone := by
  intro a b w lo hi g h
  have ha := h.a_pos.le
  have hb := h.b_pos.le
  have hD : 0 < hi - lo := sub_pos.2 h.lo_lt_hi
  have hD₂ : hi - lo ≤ 2 := by linarith [h.neg_one_lt, h.lt_one]
  obtain ⟨β, ε, hε, hβ, hβ', hgood⟩ := h.exists_gauged
  obtain ⟨κ, C₁, hκ, hC₁, hlow⟩ := h.exists_lower hε hβ hβ'
  -- an order for which the moments are under control
  obtain ⟨r, hr⟩ := exists_nat_gt (1 / (β - ε))
  rw [div_lt_iff₀ hβ] at hr
  have r₀ : 1 ≤ r := by
    by_contra h₁
    have h₂ : r = 0 := by omega
    rw [h₂, Nat.cast_zero, zero_mul] at hr
    exact absurd hr (by norm_num)
  have hr' : 1 < ((2 * r + 2 : ℕ) : ℝ) * (β - ε) := by
    have h₁ : (r : ℝ) ≤ ((2 * r + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : r ≤ 2 * r + 2)
    exact hr.trans_le (mul_le_mul_of_nonneg_right h₁ hβ.le)
  obtain ⟨C₂, hC₂, hup⟩ := h.exists_upper hβ hr'
  obtain ⟨L, B, C₃, hL, -, hB₁, -, hB, hC₃, hcell⟩ := h.exists_cell hβ hr' 0 0
  have L₀ : (4 : ℝ) ≤ L := by exact_mod_cast hL
  have B₀ : (1 : ℝ) ≤ B := by exact_mod_cast hB₁
  -- how small the mean of the size of the excess has to be
  have hC₁₂ : 0 ≤ C₁ + C₂ := by linarith
  obtain ⟨ζ, hζ, hbig⟩ := exists_le_integral_abs hκ hC₁₂ r₀
  obtain ⟨C₄, hC₄⟩ : ∃ C₄ : ℝ, C₄ = 1 + 4 * C₁ / (1 - 2 ^ (2 - κ)) := ⟨_, rfl⟩
  have C₅ : 1 ≤ C₄ := by
    have q₁ : (2 : ℝ) ^ (2 - κ) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
    have q₂ : 0 ≤ 4 * C₁ / (1 - (2 : ℝ) ^ (2 - κ)) := div_nonneg (by linarith) (by linarith)
    rw [hC₄]
    linarith
  have C₆ : 0 < C₄ := one_pos.trans_le C₅
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η = ζ / 56 := ⟨_, rfl⟩
  have η₀ : 0 < η := by
    rw [hη]
    linarith
  -- where to cut off
  obtain ⟨S₁, hS₁⟩ := h.exists_slices hε hβ hβ' h.edge_hi η₀
  obtain ⟨S₂, hS₂⟩ := h.exists_slices hε hβ hβ' h.edge_lo η₀
  obtain ⟨s', hs'⟩ : ∃ s : ℝ, s = max (max S₁ S₂) (544 * C₄ / ζ) := ⟨_, rfl⟩
  have s₁ : S₁ ≤ s' := by
    rw [hs']
    exact (le_max_left _ _).trans (le_max_left _ _)
  have s₂ : S₂ ≤ s' := by
    rw [hs']
    exact (le_max_right _ _).trans (le_max_left _ _)
  have s₃ : 544 * C₄ / ζ ≤ s' := by
    rw [hs']
    exact le_max_right _ _
  have s₀' : 0 < s' := (div_pos (by linarith) hζ).trans_le s₃
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = s' / 8 := ⟨_, rfl⟩
  have hs₈ : s' = 8 * s := by
    rw [hs]
    ring
  have s₀ : 0 < s := by
    rw [hs]
    linarith
  have s₄ : 68 * (C₄ / s) ≤ ζ := by
    rw [div_le_iff₀ hζ, hs₈] at s₃
    rw [← mul_div_assoc, div_le_iff₀ s₀]
    linarith
  obtain ⟨r₁, hr₁, hR₁⟩ := hS₁ s' s₁ s₀'
  obtain ⟨r₂, hr₂, hR₂⟩ := hS₂ s' s₂ s₀'
  -- how short the short pieces have to be
  obtain ⟨l, hl⟩ : ∃ l : ℝ, l = η / 10 := ⟨_, rfl⟩
  have l₀ : 0 < l := by
    rw [hl]
    linarith
  obtain ⟨θ, θ₀, θ₁, hθ⟩ := exists_mul_pow_le (q := 2 * r + 2) (add_nonneg hC₂ hC₃)
    (pow_pos l₀ (2 * r + 2)) (by omega)
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = min (θ ^ (β - ε)⁻¹) ((hi - lo) / 16) := ⟨_, rfl⟩
  have x₀ : 0 < x := by
    rw [hx]
    exact lt_min (Real.rpow_pos_of_pos θ₀ _) (by linarith)
  have x₁ : x ^ (β - ε) ≤ θ := by
    have h₁ : x ≤ θ ^ (β - ε)⁻¹ := by
      rw [hx]
      exact min_le_left _ _
    have h₂ := Real.rpow_le_rpow x₀.le h₁ hβ.le
    rwa [Real.rpow_inv_rpow θ₀.le hβ.ne'] at h₂
  have x₂ : x ≤ (hi - lo) / 16 := by
    rw [hx]
    exact min_le_right _ _
  -- the width of the tubes
  have BL₀ : (0 : ℝ) < 16 * (B * L) := by
    have h₁ : (0 : ℝ) < B * L := mul_pos (by linarith) (by linarith)
    linarith
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = min (min r₁ r₂) (x / (16 * (B * L))) := ⟨_, rfl⟩
  have δ₀ : 0 < δ := by
    rw [hδ]
    exact lt_min (lt_min hr₁ hr₂) (div_pos x₀ BL₀)
  have δ₁ : δ ≤ r₁ := by
    rw [hδ]
    exact (min_le_left _ _).trans (min_le_left _ _)
  have δ₂ : δ ≤ r₂ := by
    rw [hδ]
    exact (min_le_left _ _).trans (min_le_right _ _)
  have δ₃ : δ * (16 * (B * L)) ≤ x := by
    rw [← le_div_iff₀ BL₀, hδ]
    exact min_le_right _ _
  -- the number of pieces of a tube, and their length
  obtain ⟨M₁, hM₁⟩ := hR₁ δ δ₀ δ₁
  obtain ⟨M₂, hM₂⟩ := hR₂ δ δ₀ δ₂
  obtain ⟨M, hM⟩ : ∃ M : ℕ, M = max (max M₁ M₂) 1 := ⟨_, rfl⟩
  have m₁ : M₁ ≤ M := by omega
  have m₂ : M₂ ≤ M := by omega
  have m₀ : 1 ≤ M := by omega
  obtain ⟨F₁, hF₁⟩ := hM₁ M m₁ m₀
  obtain ⟨F₂, hF₂⟩ := hM₂ M m₂ m₀
  -- the time
  obtain ⟨N₁, hN₁⟩ := exists_nat_ge ((M + 1) / δ)
  obtain ⟨n, hn, hn₁, R, hR, y, hy, hX⟩ := hgood (max (8 * (M * (F₁ + F₂ + 1))) N₁)
  have n₁ : 8 * (M * (F₁ + F₂ + 1)) ≤ n := (le_max_left _ _).trans hn
  have n₂ : (M : ℝ) + 1 ≤ δ * n := by
    have h₁ : (N₁ : ℝ) ≤ n := by exact_mod_cast (le_max_right _ _).trans hn
    rw [div_le_iff₀ δ₀] at hN₁
    have h₂ := mul_le_mul_of_nonneg_right h₁ δ₀.le
    linarith
  have n₀ : (0 : ℝ) < n := by exact_mod_cast hn₁
  have M₀ : (1 : ℝ) ≤ M := by exact_mod_cast m₀
  have S₀ : 0 < R n := hR.pos hn₁
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℕ, ρ = ⌈δ * n⌉₊ := ⟨_, rfl⟩
  have ρ₁ : δ * n ≤ ρ := by
    rw [hρ]
    exact Nat.le_ceil _
  have ρ₂ : (ρ : ℝ) ≤ 2 * (δ * n) := by
    have h₁ := Nat.ceil_lt_add_one (mul_pos δ₀ n₀).le
    rw [← hρ] at h₁
    linarith
  have ρ₃ : M ≤ ρ := by
    have h₁ : (M : ℝ) ≤ ρ := by linarith
    exact_mod_cast h₁
  have ρ₀ : 1 ≤ ρ := m₀.trans ρ₃
  -- the short times
  obtain ⟨k, hk₁, hk₂⟩ := exists_nat_pow_near (x := 2 * ρ) (y := L) (by omega) (by omega)
  obtain ⟨P, hP⟩ : ∃ P : ℕ, P = L ^ (k + 1) := ⟨_, rfl⟩
  obtain ⟨τ, hτ⟩ : ∃ τ : ℕ, τ = B * L ^ (k + 1) := ⟨_, rfl⟩
  have hτP : τ = B * P := by rw [hτ, hP]
  have P₁ : P ≤ 2 * ρ * L := by
    rw [hP, pow_succ]
    exact Nat.mul_le_mul_right L hk₁
  rw [← hP] at hk₂
  have P₂ : P ≤ τ := by
    rw [hτP]
    exact Nat.le_mul_of_pos_left P hB₁
  have P₃ : 32 * (P : ℝ) ≤ (hi - lo) * τ := by
    rw [hτP, Nat.cast_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hB (Nat.cast_nonneg P)
  have τ₁ : 4 * (τ : ℝ) ≤ x * n := by
    have h₁ : (P : ℝ) ≤ 2 * ρ * L := by exact_mod_cast P₁
    have h₂ : (τ : ℝ) = B * P := by rw [hτP, Nat.cast_mul]
    have h₃ : (B : ℝ) * P ≤ B * (2 * (2 * (δ * n)) * L) :=
      mul_le_mul_of_nonneg_left (h₁.trans (mul_le_mul_of_nonneg_right (by linarith)
        (by linarith))) (by linarith)
    have h₄ := mul_le_mul_of_nonneg_right δ₃ n₀.le
    rw [h₂]
    linarith
  have τ₂ : 64 * (τ : ℝ) ≤ (hi - lo) * n := by
    have h₁ := mul_le_mul_of_nonneg_right x₂ n₀.le
    linarith
  have τ₃ : 32 * τ ≤ n := by
    have h₁ : 32 * (τ : ℝ) ≤ n := by
      have h₂ := mul_le_mul_of_nonneg_right hD₂ n₀.le
      linarith
    exact_mod_cast h₁
  have τ₀ : 1 ≤ τ := by omega
  -- the lengths of the tubes
  have hy₁ := hy.abs_sub_mul_le n₀.le
  rw [div_mul_cancel₀ _ n₀.ne'] at hy₁
  obtain ⟨f₁, f₂, ν, hn', ν₁, ν₂, l₁, l₂, hy₂⟩ :=
    exists_lengths hD m₀ (by omega : M ≤ τ) τ₃ hy₁
  have long : ∀ f, n ≤ 8 * (M * f) → F₁ + F₂ + 1 ≤ f := fun f hf ↦
    Nat.le_of_mul_le_mul_left (Nat.le_of_mul_le_mul_left (n₁.trans hf) (by norm_num)) m₀
  have F₁' := long f₁ l₁
  have F₂' := long f₂ l₂
  obtain ⟨A₁, hA₁⟩ : ∃ A : ℕ, A = M * f₁ := ⟨_, rfl⟩
  obtain ⟨A₂, hA₂⟩ : ∃ A : ℕ, A = M * f₂ := ⟨_, rfl⟩
  have sl₁ := hF₁ f₁ (by omega) (by omega) R hR ρ
  have sl₂ := hF₂ f₂ (by omega) (by omega) R hR ρ
  rw [← hA₁] at hn' l₁ hy₂ sl₁
  rw [← hA₂] at hn' l₂ hy₂ sl₂
  have shorter : ∀ A : ℕ, A ≤ n → δ * (A : ℝ) ≤ ρ := fun A hA ↦
    (mul_le_mul_of_nonneg_left (by exact_mod_cast hA) δ₀.le).trans ρ₁
  have sl₁' := sl₁ (shorter A₁ (by omega))
  have sl₂' := sl₂ (shorter A₂ (by omega))
  rw [hs₈] at sl₁' sl₂'
  -- the units of the tubes
  have unit : ∀ A : ℕ, 1 ≤ A → n ≤ 8 * A → R n ≤ 8 * R A := by
    intro A hA hA'
    have h₁ : (n : ℝ) ≤ 8 * A := by exact_mod_cast hA'
    refine (hR.le_mul_rpow' hβ.le hε hA hn₁ (by norm_num) h₁).trans
      (mul_le_mul_of_nonneg_right ?_ (hR.pos hA).le)
    have h₂ := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 8) hβ'.le
    rwa [Real.rpow_one] at h₂
  have ρ₄ : 2 * ρ ≤ A₁ := by omega
  have ρ₅ : 2 * ρ ≤ A₂ := by omega
  -- the units of the short times
  have short : ∀ t : ℕ, 1 ≤ t → t ≤ 4 * τ → R t ≤ θ * R n := by
    intro t ht ht'
    have h₁ : (t : ℝ) ≤ 4 * τ := by exact_mod_cast ht'
    exact (hR.le_mul_rpow hβ.le ht (by omega) (h₁.trans τ₁)).trans
      (mul_le_mul_of_nonneg_right x₁ S₀.le)
  obtain ⟨I, hI⟩ : ∃ I : ℝ, I = (C₂ + C₃) * (θ * R n) ^ (2 * r + 2) := ⟨_, rfl⟩
  have power : ∀ t : ℕ, 1 ≤ t → t ≤ 4 * τ → ∀ C : ℝ, 0 ≤ C → C ≤ C₂ + C₃ →
      C * R t ^ (2 * r + 2) ≤ I := by
    intro t ht ht' C hC hC'
    rw [hI]
    exact mul_le_mul hC' (pow_le_pow_left₀ (hR.pos ht).le (short t ht ht') _)
      (pow_nonneg (hR.pos ht).le _) (add_nonneg hC₂ hC₃)
  have I₁ : 5 * (l * R n + I / (l * R n) ^ (2 * r + 1)) ≤ η * R n := by
    have h₁ : 0 < l * R n := mul_pos l₀ S₀
    have h₂ : I / (l * R n) ^ (2 * r + 1) ≤ l * R n := by
      rw [div_le_iff₀ (pow_pos h₁ _), ← pow_succ', hI, mul_pow, mul_pow, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right hθ (pow_pos S₀ _).le
    have h₃ : η = 10 * l := by
      rw [hl]
      ring
    rw [h₃]
    linarith
  have hy₃ : |(y : ℝ) - (lo + hi) / 2 * n - (hi - lo) / 2 * ((A₁ : ℝ) - A₂)| ≤ 2 * P := by
    refine hy₂.trans ?_
    have h₁ : (M : ℝ) ≤ P := by exact_mod_cast (by omega : M ≤ P)
    exact mul_le_mul hD₂ h₁ (Nat.cast_nonneg M) zero_le_two
  -- going around
  have final := h.integral_abs_le (k := 2 * r + 1) hκ (zero_le_one.trans hC₁) ρ₀ hk₂.le P₂ P₃ ν₁ hn'
    ρ₄ ρ₅ hy₁ hy₃ τ₂ (hR.pos (by omega)) (hR.mono hβ.le (by omega) (by omega))
    (unit A₁ (by omega) l₁) (hR.pos (by omega)) (hR.mono hβ.le (by omega) (by omega))
    (unit A₂ (by omega) l₂) ((hlow R hR).2 A₁ (by omega)) ((hlow R hR).2 A₂ (by omega)) s₀ η₀.le
    sl₁' sl₂' (mul_pos l₀ S₀) I₁
    (fun t z c hz ↦ by
      have h₁ := (hcell R hR (k + 1) t z c).1
      rw [← hτ, ← hP] at h₁
      exact (h₁ hz).trans (power τ τ₀ (by omega) C₃ hC₃ (by linarith)))
    (fun t z c hz ↦ by
      have h₁ := (hcell R hR (k + 1) t z c).2
      rw [← hτ, ← hP] at h₁
      exact (h₁ hz).trans (power τ τ₀ (by omega) C₃ hC₃ (by linarith)))
    (fun t z z' hz ↦ ((h.fan_to (hup R hR)).le t ν z z' (by omega) hz).trans
      (power ν (by omega) ν₂ C₂ hC₂ (by linarith))) hX
  -- but the excess is not that small
  have large : ζ ≤ ∫ ω, |excess a b w ω 0 n 0 y / R n| ∂blockLaw := hbig
    (fun ω ↦ excess a b w ω 0 n 0 y / R n)
    ((hasMoments_excess ha hb w 0 n 0 y).div_const _)
    (fun u hu ↦ by
      refine (measureReal_mono fun ω hω ↦ ?_).trans (((hlow R hR).1 n y hn₁ hy u hu).trans
        (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hu.le _)))
      have h₁ : u ≤ max (-(excess a b w ω 0 n 0 y / R n)) 0 := hω
      change u * R n ≤ max (-excess a b w ω 0 n 0 y) 0
      rcases le_max_iff.1 h₁ with h₂ | h₂
      · rw [← neg_div, le_div_iff₀ S₀] at h₂
        exact h₂.trans (le_max_left _ _)
      · exact absurd h₂ (not_le.2 hu))
    (by
      have h₁ := hup R hR n y hn₁ hy
      have hm := (hasMoments_excess ha hb w 0 n 0 y).max_zero
      have h₂ : ∀ ω, max (excess a b w ω 0 n 0 y / R n) 0 ^ (2 * r + 2) ≤
          max (excess a b w ω 0 n 0 y) 0 ^ (2 * r + 2) / R n ^ (2 * r + 2) := by
        intro ω
        rw [← div_pow]
        exact pow_le_pow_left₀ (le_max_right _ _) (max_le
          (div_le_div_of_nonneg_right (le_max_left _ _) S₀.le)
          (div_nonneg (le_max_right _ _) S₀.le)) _
      refine (integral_mono
        (((hasMoments_excess ha hb w 0 n 0 y).div_const _).max_zero.integrable_pow _)
        ((hm.integrable_pow _).div_const _) h₂).trans ?_
      rw [integral_div, div_le_iff₀ (pow_pos S₀ _)]
      exact h₁.trans (mul_le_mul_of_nonneg_right (by linarith) (pow_pos S₀ _).le))
    (by
      simp only [div_pow]
      rw [integral_div, hX, div_self (pow_pos S₀ 2).ne'])
  rw [← hC₄] at final
  have e₁ : C₄ / (2 * s) = C₄ / s / 2 := by rw [div_div, mul_comm s 2]
  rw [e₁, hη] at final
  linarith

end KExclusionFlux.KExclusion.Price
