/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FiniteRangeExclusion.Growth.Exact.OneHeight
public import FiniteRangeExclusion.Growth.Exact.SameLawStatement
public import FiniteRangeExclusion.Growth.Exact.Smooth

/-!
# One rescaled height has the same limit law for every asymmetry: proof

`OneHeightBound`, with `R` of the order `(c * T) ^ (1 / 2)`, bounds the change of the root of the
second moment by `(c * T) ^ (1 / 4)`, up to constants (`scaled_gap`).  That is small against
`T ^ (1 / 3)` if `c` is.  For smooth functions with bounded support the difference of the means is
at most a constant times the difference of the second moments; all bounded continuous functions are
close to such functions, except far out, and there the second moments help.
-/

@[expose] public section

set_option autoImplicit false

open Filter Topology
open scoped BoundedContinuousFunction

namespace FiniteRangeExclusion.Growth.Exact

open Variance

section Line

variable {c T : ℝ} {x z : ℤ}

/-- If two functions are close, then so are their means. -/
theorem abs_lineMean_sub_le {f g w : ℤ → ℝ} (hc : 0 ≤ c) (hT : 0 ≤ T) (hf : Mild f) (hg : Mild g)
    (hw : Mild w) (h : ∀ u, |f u - g u| ≤ w u) :
    |lineMean c T x z f - lineMean c T x z g| ≤ lineMean c T x z w := by
  have h1 := lineMean_mono (x := x) (z := z) hc hT hf (mild_add hg hw) fun u ↦ by
    linarith [(abs_le.1 (h u)).2]
  have h2 := lineMean_mono (x := x) (z := z) hc hT hg (mild_add hf hw) fun u ↦ by
    linarith [(abs_le.1 (h u)).1]
  rw [lineMean_add hc hT hg hw] at h1
  rw [lineMean_add hc hT hf hw] at h2
  exact abs_le.2 ⟨by linarith, by linarith⟩

theorem mild_scaled_sq (T : ℝ) : Mild fun u ↦ scaled T u ^ 2 := by
  have e : (fun u ↦ scaled T u ^ 2) = fun u : ℤ ↦
      (T ^ (-(1 / 3) : ℝ)) ^ 2 * ((u : ℝ) - T / 2) ^ 2 := funext fun u ↦ mul_pow _ _ _
  rw [e]
  exact mild_mul_left (mild_sq _) _

theorem scaledMean_sq (hc : 0 ≤ c) (hT : 0 ≤ T) : scaledMean c T x z (fun y ↦ y ^ 2) =
    (T ^ (-(1 / 3) : ℝ)) ^ 2 * lineMean c T x z fun u ↦ ((u : ℝ) - T / 2) ^ 2 := by
  have e : (fun u ↦ scaled T u ^ 2) = fun u : ℤ ↦
      (T ^ (-(1 / 3) : ℝ)) ^ 2 * ((u : ℝ) - T / 2) ^ 2 := funext fun u ↦ mul_pow _ _ _
  change lineMean c T x z (fun u ↦ scaled T u ^ 2) = _
  rw [e, lineMean_mul_left hc hT (mild_sq _)]

theorem unit_pos (hT : 0 < T) : 0 < T ^ (-(1 / 3) : ℝ) :=
  Real.rpow_pos_of_pos hT _

theorem unit_cube (hT : 0 < T) : (T ^ (-(1 / 3) : ℝ)) ^ 3 * T = 1 := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hT.le]
  have e : (-(1 / 3) : ℝ) * ((3 : ℕ) : ℝ) = -1 := by norm_num
  rw [e, Real.rpow_neg_one]
  exact inv_mul_cancel₀ hT.ne'

/-- How much the root of the rescaled second moment can change. -/
noncomputable def rootGap (c T : ℝ) : ℝ :=
  √(16 * √(c * T ^ (-(1 / 3) : ℝ)) + 8 * (T ^ (-(1 / 3) : ℝ)) ^ 2)

theorem scaled_gap (hc : 0 ≤ c) (hT : 0 < T) (x z : ℤ) :
    √(scaledMean c T x z fun y ↦ y ^ 2) ≤ √(scaledMean 0 T x z fun y ↦ y ^ 2) + rootGap c T := by
  obtain ⟨ε, hε⟩ : ∃ ε, ε = T ^ (-(1 / 3) : ℝ) := ⟨_, rfl⟩
  have ε0 : 0 < ε := by
    rw [hε]
    exact unit_pos hT
  have ε3 : ε ^ 3 * T = 1 := by
    rw [hε]
    exact unit_cube hT
  have q0 : 0 ≤ √(c * T) := Real.sqrt_nonneg _
  have q2 : √(c * T) ^ 2 = c * T := Real.sq_sqrt (mul_nonneg hc hT.le)
  -- the number of sites over which one averages
  obtain ⟨R, hR⟩ : ∃ R : ℕ, R = ⌊√(c * T)⌋₊ + 1 := ⟨_, rfl⟩
  have R1 : (R : ℝ) ≤ √(c * T) + 1 := by
    rw [hR]
    push_cast
    linarith [Nat.floor_le q0]
  have R2 : √(c * T) ≤ R := by
    rw [hR]
    push_cast
    exact (Nat.lt_floor_add_one _).le
  have Rpos : 0 < R := by omega
  have R0 : (0 : ℝ) < R := by exact_mod_cast Rpos
  have h1 := ((linePoint hc hT.le x z).2 (T / 2)).2 R Rpos
  rw [scaledMean_sq hc hT.le, scaledMean_sq le_rfl hT.le, ← hε, Real.sqrt_mul (sq_nonneg ε),
    Real.sqrt_mul (sq_nonneg ε), Real.sqrt_sq ε0.le]
  have h2 := mul_le_mul_of_nonneg_left h1 ε0.le
  have h3 : ε * (2 * √(R : ℝ) + √(4 * c * T / R)) ≤ rootGap c T := by
    rw [rootGap, ← hε]
    refine Real.le_sqrt_of_sq_le ?_
    have a1 := Real.sq_sqrt R0.le
    have a2 : 0 ≤ 4 * c * T / R := by positivity
    have a3 := Real.sq_sqrt a2
    have a4 : 4 * c * T / R ≤ 4 * √(c * T) := by
      rw [div_le_iff₀ R0]
      have h4 := mul_le_mul_of_nonneg_left R2 q0
      have e : √(c * T) * √(c * T) = c * T := by rw [← sq, q2]
      linarith
    have a5 : (2 * √(R : ℝ) + √(4 * c * T / R)) ^ 2 ≤ 16 * √(c * T) + 8 := by
      nlinarith [sq_nonneg (2 * √(R : ℝ) - √(4 * c * T / R))]
    have a6 : ε ^ 2 * √(c * T) = √(c * ε) := by
      have e : c * ε = (ε ^ 2) ^ 2 * (c * T) := by
        have e' : (ε ^ 2) ^ 2 * (c * T) = c * ε * (ε ^ 3 * T) := by ring
        rw [e', ε3, mul_one]
      rw [e, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (sq_nonneg ε)]
    have a7 := mul_le_mul_of_nonneg_left a5 (sq_nonneg ε)
    rw [mul_pow]
    linarith
  linarith

theorem tendsto_unit : Tendsto (fun T : ℝ ↦ T ^ (-(1 / 3) : ℝ)) atTop (𝓝 0) :=
  tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 3)

theorem tendsto_gap {c : ℝ → ℝ} (hc : Tendsto (fun T ↦ c T * T ^ (-(1 / 3) : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun T ↦ rootGap (c T) T) atTop (𝓝 0) := by
  have h := ((hc.sqrt.const_mul 16).add ((tendsto_unit.pow 2).const_mul 8)).sqrt
  have e : √(16 * √(0 : ℝ) + 8 * (0 : ℝ) ^ 2) = 0 := by
    rw [Real.sqrt_zero, mul_zero, zero_add, zero_pow two_ne_zero, mul_zero, Real.sqrt_zero]
  rw [e] at h
  exact h

theorem scaledMean_sq_nonneg (hc : 0 ≤ c) (hT : 0 ≤ T) :
    0 ≤ scaledMean c T x z fun y ↦ y ^ 2 := by
  have h := lineMean_mono (x := x) (z := z) hc hT (mild_const 0) (mild_scaled_sq T) fun u ↦
    sq_nonneg _
  rwa [lineMean_const hc hT] at h

theorem scaledMean_sq_le (hc : 0 ≤ c) (hT : 0 ≤ T) :
    (scaledMean 0 T x z fun y ↦ y ^ 2) ≤ scaledMean c T x z fun y ↦ y ^ 2 := by
  rw [scaledMean_sq hc hT, scaledMean_sq le_rfl hT]
  exact mul_le_mul_of_nonneg_left (lineMean_sq_le hc hT x z _) (sq_nonneg _)

/-- The difference of the second moments. -/
theorem scaledMean_sq_sub_le (hc : 0 ≤ c) (hT : 0 < T) {V : ℝ}
    (hV : (scaledMean 0 T x z fun y ↦ y ^ 2) ≤ V) :
    (scaledMean c T x z fun y ↦ y ^ 2) - (scaledMean 0 T x z fun y ↦ y ^ 2) ≤
      rootGap c T * (2 * √V + rootGap c T) := by
  have h1 := scaled_gap hc hT x z
  have g0 : 0 ≤ rootGap c T := Real.sqrt_nonneg _
  have h2 := scaledMean_sq_nonneg (x := x) (z := z) le_rfl hT.le
  have h3 := Real.sqrt_nonneg (scaledMean 0 T x z fun y ↦ y ^ 2)
  have h4 := (Real.sqrt_le_left (add_nonneg h3 g0)).1 h1
  have h5 := Real.sq_sqrt h2
  have h6 := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hV) g0
  nlinarith [h4, h5, h6]

/-- A smooth function with bounded support. -/
theorem abs_scaledMean_sub_le (hO : BoxOrder) (hc : 0 ≤ c) (hT : 0 < T) {g : ℝ → ℝ} {r M : ℝ}
    (hM : 0 < M) (hr : ∀ y, r ≤ |y| → g y = 0) (h2 : ∀ s ε : ℝ, 0 ≤ ε →
      |g s - g (s + ε) - g (s + 2 * ε) + g (s + 3 * ε)| ≤ 2 * M * ε ^ 2) :
    (Mild fun u ↦ g (scaled T u)) ∧ |scaledMean c T x z g - scaledMean 0 T x z g| ≤
      M / 2 * ((scaledMean c T x z fun y ↦ y ^ 2) - scaledMean 0 T x z fun y ↦ y ^ 2) := by
  have ε0 := unit_pos hT
  have supp : ∀ u : ℤ, ⌈r / T ^ (-(1 / 3) : ℝ) + T / 2⌉ ≤ |u| → g (scaled T u) = 0 := by
    intro u hu
    refine hr _ ?_
    have h3 : r / T ^ (-(1 / 3) : ℝ) + T / 2 ≤ |(u : ℝ)| := by
      have h4 := Int.ceil_le.1 hu
      rwa [Int.cast_abs] at h4
    have h4 := abs_sub_abs_le_abs_sub (u : ℝ) (T / 2)
    rw [abs_of_nonneg (by linarith : 0 ≤ T / 2)] at h4
    have h5 : r / T ^ (-(1 / 3) : ℝ) ≤ |(u : ℝ) - T / 2| := by linarith
    rw [div_le_iff₀ ε0] at h5
    rw [scaled, abs_mul, abs_of_pos ε0]
    linarith
  refine ⟨mild_of_support supp, ?_⟩
  have h3 := oneHeight_of hO hc hT.le x z (by positivity :
    0 < 2 * M * (T ^ (-(1 / 3) : ℝ)) ^ 2) supp (fun u ↦ by
      have e : ∀ n : ℤ, scaled T (u + n) = scaled T u + (n : ℝ) * T ^ (-(1 / 3) : ℝ) := fun n ↦ by
        unfold scaled
        push_cast
        ring
      have e1 := e 1
      have e2 := e 2
      have e3 := e 3
      push_cast at e1 e2 e3
      rw [one_mul] at e1
      rw [e1, e2, e3]
      exact h2 _ _ ε0.le) (T / 2)
  rw [scaledMean_sq hc hT.le, scaledMean_sq le_rfl hT.le]
  refine h3.trans (le_of_eq ?_)
  ring

end Line

/-! ### The result -/

/-- See `SameOneHeight`. -/
theorem sameOneHeight_of (hO : BoxOrder) : SameOneHeight := by
  intro c X Z V hc hcT hV
  obtain ⟨G, hG⟩ : ∃ G : ℝ → ℝ, G = fun T ↦ rootGap (c T) T * (2 * √V + rootGap (c T) T) := ⟨_, rfl⟩
  have tG : Tendsto G atTop (𝓝 0) := by
    have h := (tendsto_gap hcT).mul ((tendsto_gap hcT).const_add (2 * √V))
    rw [zero_mul] at h
    rw [hG]
    exact h
  -- the second moments
  have sq_le : ∀ᶠ T in atTop, (scaledMean (c T) T (X T) (Z T) fun y ↦ y ^ 2) -
      (scaledMean 0 T (X T) (Z T) fun y ↦ y ^ 2) ≤ G T := by
    filter_upwards [hV, eventually_gt_atTop 0] with T h1 h2
    rw [hG]
    exact scaledMean_sq_sub_le (hc T) h2 h1
  refine ⟨squeeze_zero' ?_ sq_le tG, fun φ ↦ ?_⟩
  · filter_upwards [eventually_ge_atTop 0] with T hT
    exact sub_nonneg.2 (scaledMean_sq_le (hc T) hT)
  -- bounded continuous functions
  refine Metric.tendsto_nhds.2 fun ζ hζ ↦ ?_
  have V0 : 0 ≤ |V| := abs_nonneg V
  obtain ⟨η, hη⟩ : ∃ η, η = ζ / (4 * (|V| + 1)) := ⟨_, rfl⟩
  have η0 : 0 < η := by
    rw [hη]
    positivity
  have η1 : η * (|V| + 1) = ζ / 4 := by
    rw [hη]
    field_simp
  obtain ⟨g, r, M, hM, hr, h2, near⟩ := exists_smooth φ η0
  have tG' : ∀ᶠ T in atTop, (M / 2 + η) * G T < ζ / 2 := by
    have h := tG.const_mul (M / 2 + η)
    rw [mul_zero] at h
    exact h.eventually (gt_mem_nhds (by linarith))
  filter_upwards [hV, sq_le, tG', eventually_gt_atTop 0] with T h3 h4 h5 hT
  rw [dist_zero_right, Real.norm_eq_abs]
  obtain ⟨m1, h6⟩ := abs_scaledMean_sub_le (x := X T) (z := Z T) hO (hc T) hT hM hr h2
  have m2 : Mild fun u ↦ φ (scaled T u) :=
    mild_of_growth (norm_nonneg φ) le_rfl fun u ↦ by
      rw [zero_mul, Real.exp_zero, mul_one]
      exact φ.norm_coe_le_norm _
  have m3 := mild_add (mild_const η) (mild_mul_left (mild_scaled_sq T) η)
  have h7 : ∀ a, 0 ≤ a → |scaledMean a T (X T) (Z T) φ - scaledMean a T (X T) (Z T) g| ≤
      η + η * scaledMean a T (X T) (Z T) fun y ↦ y ^ 2 := fun a ha ↦ by
    have h8 := abs_lineMean_sub_le (x := X T) (z := Z T) ha hT.le m2 m1 m3 fun u ↦
      near (scaled T u)
    rw [lineMean_add ha hT.le (mild_const η) (mild_mul_left (mild_scaled_sq T) η),
      lineMean_const ha hT.le, lineMean_mul_left ha hT.le (mild_scaled_sq T)] at h8
    exact h8
  have k1 := abs_le.1 (h7 (c T) (hc T))
  have k2 := abs_le.1 (h7 0 le_rfl)
  have k3 := abs_le.1 h6
  have k4 := mul_le_mul_of_nonneg_left h4 (by linarith : 0 ≤ M / 2)
  have k5 := mul_le_mul_of_nonneg_left h4 η0.le
  have k6 := mul_le_mul_of_nonneg_left (h3.trans (le_abs_self V)) η0.le
  refine abs_lt.2 ⟨?_, ?_⟩ <;> linarith

end FiniteRangeExclusion.Growth.Exact
