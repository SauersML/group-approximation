/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FiniteRangeExclusion.Growth.Exact.SameLaw
public import FiniteRangeExclusion.Growth.GrowthBound.Main
public import FiniteRangeExclusion.Growth.Rings.Main
public import FiniteRangeExclusion.Growth.Squeeze.SizeBound
public import FiniteRangeExclusion.Growth.Variance.MeanHeight

/-!
# Second moments at late times

`h_T(z) - h_0(x)` in equilibrium, for the exclusion process in which minima rise at rate `1 + c` and
maxima fall at rate `c`.

* `lineMean_two_le`: its second moment is at most three times the one for `x = z = 0`, plus
  `3 |x| + 3 |z|`, since the steps stay independent.
* `lineMean_flat_le`: for `x = z = 0` and `c = 0` it is at most of the order `T ^ (2 / 3)`
  (`Variance.growthBound`).
* `exists_late_moments`: for a fixed `c` and late `T` the second moments for `c` and for `0` differ by a
  small part of `T ^ (2 / 3)`, for all sites at a distance of the order `T ^ (2 / 3)`.
* `exists_late_size`: for a fixed `c`, late `T` and large boxes the mean size of `h_T(0) - T / 2` is at
  most `C * T ^ (1 / 3)`, where `C` does not depend on `c`.

Here `T = ρ ^ 3`, so that no roots occur.
-/

@[expose] public section

set_option autoImplicit false

open Finset Filter Topology

namespace FiniteRangeExclusion.Growth.Window

open Rings Variance
open Exact (gapMean lineMean rootGap scaledMean)

section Two

variable {L m : ℕ} {c T : ℝ}

/-- `lineMean_two_le` in a box. -/
theorem gapMean_two_le (hc : 0 ≤ c) (hT : 0 ≤ T) {x z : ℤ} (hx : |x| ≤ (L : ℤ) + 1)
    (hz : |z| ≤ (L : ℤ) + 1) (k : ℝ) :
    gapMean (L + 1) m c T x z (fun u ↦ ((u : ℝ) - k) ^ 2) ≤
      3 * gapMean (L + 1) m c T 0 0 (fun u ↦ ((u : ℝ) - k) ^ 2) +
        (3 * |(z : ℝ)| + 3 * |(x : ℝ)|) := by
  have hp : 0 ≤ 1 + c := by linarith
  have hR : (boxRule (L + 1) m 0 0 (1 + c) c 0).Nonneg := boxRule_nonneg hp hc le_rfl
  obtain ⟨A, hA⟩ : ∃ A : Front → ℝ, ∀ g : Front, A g = ((g 0 : ℝ) - k) ^ 2 := ⟨_, fun _ ↦ rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : Front → ℝ, ∀ g : Front, B g = ((g z : ℝ) - g 0) ^ 2 := ⟨_, fun _ ↦ rfl⟩
  have eA : A = fun g : Front ↦ ((g 0 : ℝ) - k) ^ 2 := funext hA
  have eB : B = fun g : Front ↦ ((g z : ℝ) - g 0) ^ 2 := funext hB
  have tA : (boxRule (L + 1) m 0 0 (1 + c) c 0).Tame A := by
    rw [eA]
    exact Exact.tame_at (f := fun u ↦ ((u : ℝ) - k) ^ 2) (mild_sq k) 0
  have bB : ∀ g : Front, |B g| ≤ (z : ℝ) ^ 2 := by
    intro g
    have h1 := Front.height_bound g z
    have h2 : |g z - g 0| ≤ |z| := abs_le.2 ⟨by linarith [h1.2], h1.1⟩
    have h3 : |(g z : ℝ) - g 0| ≤ |(z : ℝ)| := by exact_mod_cast h2
    rw [hB, abs_of_nonneg (sq_nonneg _)]
    exact sq_le_sq.2 h3
  have tB : (boxRule (L + 1) m 0 0 (1 + c) c 0).Tame B := tame_of_bounded bB
  have h0 : |(0 : ℤ)| ≤ (L : ℤ) + 1 := by
    rw [abs_zero]
    omega
  have shift : ∀ (u : ℤ) (h : Front), B (h.shift u) = B h := by
    intro u h
    rw [hB, hB, Front.shift_apply, Front.shift_apply]
    push_cast
    ring
  -- the steps at time `T` have the law of the start
  have e1 : cornerMean (L + 1) 0 0 ((boxRule (L + 1) m 0 0 (1 + c) c 0).semi T B) = |(z : ℝ)| := by
    rw [flat_semi adjoint_rule hp hc le_rfl hT bB shift, eB, flat_step_sq hz h0, Int.cast_zero,
      sub_zero]
  have e2 : cornerMean (L + 1) 0 0 (fun h ↦ ((h x : ℝ) - h 0) ^ 2) = |(x : ℝ)| := by
    rw [flat_step_sq hx h0, Int.cast_zero, sub_zero]
  have e3 : gapMean (L + 1) m c T 0 0 (fun u ↦ ((u : ℝ) - k) ^ 2) =
      cornerMean (L + 1) 0 0 ((boxRule (L + 1) m 0 0 (1 + c) c 0).semi T A) := by
    refine flat_congr fun h hh ↦ ?_
    change (boxRule (L + 1) m 0 0 (1 + c) c 0).semi T
      (fun g : Front ↦ (((g 0 - h 0 : ℤ) : ℝ) - k) ^ 2) h = _
    rw [eA, hh]
    exact congrArg (fun F ↦ (boxRule (L + 1) m 0 0 (1 + c) c 0).semi T F h) (funext fun g ↦ by
      rw [sub_zero])
  have key : ∀ h : Front, h 0 = 0 → (boxRule (L + 1) m 0 0 (1 + c) c 0).semi T
      (fun g : Front ↦ (((g z - h x : ℤ) : ℝ) - k) ^ 2) h ≤
        3 * (boxRule (L + 1) m 0 0 (1 + c) c 0).semi T A h +
          (3 * (boxRule (L + 1) m 0 0 (1 + c) c 0).semi T B h +
            3 * ((h x : ℝ) - h 0) ^ 2) := by
    intro h hh
    have t1 : (boxRule (L + 1) m 0 0 (1 + c) c 0).Tame
        fun g ↦ 3 * ((h x : ℝ) - h 0) ^ 2 + 3 * B g := tB.affine _ 3
    have t2 : (boxRule (L + 1) m 0 0 (1 + c) c 0).Tame fun g ↦ 0 + 3 * A g := tA.affine 0 3
    have h1 : (boxRule (L + 1) m 0 0 (1 + c) c 0).semi T
        (fun g ↦ (0 + 3 * A g) + (3 * ((h x : ℝ) - h 0) ^ 2 + 3 * B g)) h =
          (0 + 3 * (boxRule (L + 1) m 0 0 (1 + c) c 0).semi T A h) +
            (3 * ((h x : ℝ) - h 0) ^ 2 + 3 * (boxRule (L + 1) m 0 0 (1 + c) c 0).semi T B h) := by
      rw [semi_add_fun t2 t1, semi_affine tA, semi_affine tB]
    have t3 : (boxRule (L + 1) m 0 0 (1 + c) c 0).Tame
        fun g : Front ↦ (((g z - h x : ℤ) : ℝ) - k) ^ 2 := Exact.tame_front_gap (mild_sq k) h
    have le : ∀ g : Front, (((g z - h x : ℤ) : ℝ) - k) ^ 2 ≤
        (0 + 3 * A g) + (3 * ((h x : ℝ) - h 0) ^ 2 + 3 * B g) := by
      intro g
      rw [hA, hB, hh]
      push_cast
      nlinarith [sq_nonneg (((g 0 : ℝ) - k) - ((g z : ℝ) - g 0)),
        sq_nonneg (((g 0 : ℝ) - k) + h x), sq_nonneg (((g z : ℝ) - g 0) + h x)]
    exact (semi_le_semi hR hT t3 (tame_add t2 t1) le h).trans (le_of_eq (h1.trans (by ring)))
  have e4 : cornerMean (L + 1) 0 0 (fun h ↦ 3 * (boxRule (L + 1) m 0 0 (1 + c) c 0).semi T A h +
      (3 * (boxRule (L + 1) m 0 0 (1 + c) c 0).semi T B h + 3 * ((h x : ℝ) - h 0) ^ 2)) =
        3 * cornerMean (L + 1) 0 0 ((boxRule (L + 1) m 0 0 (1 + c) c 0).semi T A) +
          (3 * cornerMean (L + 1) 0 0 ((boxRule (L + 1) m 0 0 (1 + c) c 0).semi T B) +
            3 * cornerMean (L + 1) 0 0 fun h ↦ ((h x : ℝ) - h 0) ^ 2) :=
    (flat_add L _ _).trans (congrArg₂ (· + ·) (flat_mul_left L 3 _)
      ((flat_add L _ _).trans (congrArg₂ (· + ·) (flat_mul_left L 3 _) (flat_mul_left L 3 _))))
  refine (flat_mono key).trans (le_of_eq (e4.trans ?_))
  rw [e1, e2, ← e3]

/-- **Two sites**: the second moment is at most three times the one at a single site, up to the
distances. -/
theorem lineMean_two_le (hc : 0 ≤ c) (hT : 0 ≤ T) (x z : ℤ) (k : ℝ) :
    lineMean c T x z (fun u ↦ ((u : ℝ) - k) ^ 2) ≤
      3 * lineMean c T 0 0 (fun u ↦ ((u : ℝ) - k) ^ 2) + (3 * |(z : ℝ)| + 3 * |(x : ℝ)|) := by
  refine le_of_tendsto_of_tendsto (Exact.tendsto_gapMean (mild_sq k) hc hT 0)
    (((Exact.tendsto_gapMean (mild_sq k) hc hT 0).const_mul 3).add_const _) ?_
  filter_upwards [eventually_ge_atTop (x.natAbs + z.natAbs)] with L hL
  refine gapMean_two_le hc hT ?_ ?_ k
  · rw [Int.abs_eq_natAbs]
    omega
  · rw [Int.abs_eq_natAbs]
    omega

/-- The second moment of the height at the origin is a mean of the difference of two heights. -/
theorem spread_eq_gapMean (k : ℝ) : Variance.spread (L + 1) m c T k =
    gapMean (L + 1) m c T 0 0 fun u ↦ ((u : ℝ) - k) ^ 2 := by
  refine flat_congr fun h hh ↦ ?_
  rw [hh]
  exact congrArg (fun F ↦ (boxRule (L + 1) m 0 0 (1 + c) c 0).semi T F h) (funext fun g ↦ by
    rw [sub_zero])

end Two

/-! ### Powers of the time -/

theorem rpow_third {ρ : ℝ} (hρ : 0 ≤ ρ) : (ρ ^ 3) ^ (1 / 3 : ℝ) = ρ := by
  have e : ((3 : ℕ) : ℝ) * (1 / 3) = 1 := by norm_num
  rw [← Real.rpow_natCast ρ 3, ← Real.rpow_mul hρ, e, Real.rpow_one]

theorem rpow_two_thirds {ρ : ℝ} (hρ : 0 ≤ ρ) : (ρ ^ 3) ^ (2 / 3 : ℝ) = ρ ^ 2 := by
  have e : ((3 : ℕ) : ℝ) * (2 / 3) = ((2 : ℕ) : ℝ) := by norm_num
  rw [← Real.rpow_natCast ρ 3, ← Real.rpow_mul hρ, e, Real.rpow_natCast]

theorem rpow_neg_third {ρ : ℝ} (hρ : 0 ≤ ρ) : (ρ ^ 3) ^ (-(1 / 3) : ℝ) = ρ⁻¹ := by
  rw [Real.rpow_neg (pow_nonneg hρ 3), rpow_third hρ]

/-- The gap of the roots goes to zero for a fixed asymmetry. -/
theorem tendsto_rootGap (c : ℝ) : Tendsto (fun ρ : ℝ ↦ rootGap c (ρ ^ 3)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun T : ℝ ↦ c * T ^ (-(1 / 3) : ℝ)) atTop (𝓝 0) := by
    have h2 := Exact.tendsto_unit.const_mul c
    rwa [mul_zero] at h2
  exact (Exact.tendsto_gap (c := fun _ ↦ c) h1).comp (tendsto_pow_atTop three_ne_zero)

/-- **The growth process**: the second moment at one site is at most of the order `ρ ^ 2`. -/
theorem lineMean_flat_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ ρ : ℝ, 1 ≤ ρ →
    lineMean 0 (ρ ^ 3) 0 0 (fun u ↦ ((u : ℝ) - ρ ^ 3 / 2) ^ 2) ≤ C * ρ ^ 2 := by
  obtain ⟨C, hC, h⟩ := growthBound
  refine ⟨C, hC, fun ρ hρ ↦ ?_⟩
  have h0 : 0 ≤ ρ := zero_le_one.trans hρ
  obtain ⟨N₀, -, h1⟩ := h (ρ ^ 3) (one_le_pow₀ hρ)
  rw [rpow_two_thirds h0] at h1
  refine le_of_tendsto (Exact.tendsto_gapMean (mild_sq (ρ ^ 3 / 2)) le_rfl (pow_nonneg h0 3) 0) ?_
  filter_upwards [eventually_ge_atTop N₀] with L hL
  exact (spread_eq_gapMean (L := L) (m := 0) (ρ ^ 3 / 2)).symm.le.trans (h1 (L + 1) 0 (by omega))

/-- **The second moments for two asymmetries at late times.** -/
theorem exists_late_moments {c : ℝ} (hc : 0 ≤ c) (A : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ ρ₀ : ℝ, 1 ≤ ρ₀ ∧ ∀ ρ ≥ ρ₀, ∀ x z : ℤ, |(x : ℝ)| ≤ A * ρ ^ 2 → |(z : ℝ)| ≤ A * ρ ^ 2 →
      lineMean c (ρ ^ 3) x z (fun u ↦ ((u : ℝ) - ρ ^ 3 / 2) ^ 2) -
        lineMean 0 (ρ ^ 3) x z (fun u ↦ ((u : ℝ) - ρ ^ 3 / 2) ^ 2) ≤ η * ρ ^ 2 := by
  obtain ⟨C, hC, h⟩ := lineMean_flat_le
  obtain ⟨V, hV⟩ : ∃ V, V = 3 * C + (3 * A + 3 * A) := ⟨_, rfl⟩
  have h1 : Tendsto (fun ρ : ℝ ↦ rootGap c (ρ ^ 3) * (2 * √V + rootGap c (ρ ^ 3))) atTop (𝓝 0) := by
    have h2 := (tendsto_rootGap c).mul ((tendsto_rootGap c).const_add (2 * √V))
    rwa [zero_mul] at h2
  obtain ⟨ρ₁, h2⟩ := eventually_atTop.1 (h1.eventually (gt_mem_nhds hη))
  refine ⟨max ρ₁ 1, le_max_right _ _, fun ρ hρ x z hx hz ↦ ?_⟩
  have h3 : 1 ≤ ρ := (le_max_right _ _).trans hρ
  have h0 : 0 < ρ := one_pos.trans_le h3
  have hT : 0 < ρ ^ 3 := pow_pos h0 3
  have hi : ρ⁻¹ ^ 2 * ρ ^ 2 = 1 := by
    rw [← mul_pow, inv_mul_cancel₀ h0.ne', one_pow]
  have e : ∀ a : ℝ, 0 ≤ a → (scaledMean a (ρ ^ 3) x z fun y ↦ y ^ 2) =
      ρ⁻¹ ^ 2 * lineMean a (ρ ^ 3) x z fun u ↦ ((u : ℝ) - ρ ^ 3 / 2) ^ 2 := fun a ha ↦ by
    rw [Exact.scaledMean_sq ha hT.le, rpow_neg_third h0.le]
  have h4 : (scaledMean 0 (ρ ^ 3) x z fun y ↦ y ^ 2) ≤ V := by
    rw [e 0 le_rfl]
    have h5 := lineMean_two_le (le_refl (0 : ℝ)) hT.le x z (ρ ^ 3 / 2)
    have h6 := h ρ h3
    have h7 : lineMean 0 (ρ ^ 3) x z (fun u ↦ ((u : ℝ) - ρ ^ 3 / 2) ^ 2) ≤ V * ρ ^ 2 := by
      rw [hV]
      linarith
    refine (mul_le_mul_of_nonneg_left h7 (sq_nonneg _)).trans (le_of_eq ?_)
    linear_combination V * hi
  have h5 := (Exact.scaledMean_sq_sub_le hc hT h4).trans (h2 ρ ((le_max_left _ _).trans hρ)).le
  rw [e c hc, e 0 le_rfl, ← mul_sub] at h5
  have h6 := mul_le_mul_of_nonneg_right h5 (sq_nonneg ρ)
  refine le_trans (le_of_eq ?_) h6
  linear_combination -(lineMean c (ρ ^ 3) x z (fun u ↦ ((u : ℝ) - ρ ^ 3 / 2) ^ 2) -
    lineMean 0 (ρ ^ 3) x z (fun u ↦ ((u : ℝ) - ρ ^ 3 / 2) ^ 2)) * hi

/-- **The size of the fluctuations at late times.**  The constant is the same for all `c`. -/
theorem exists_late_size : ∃ W : ℝ, 0 ≤ W ∧ ∀ c : ℝ, 0 ≤ c → ∃ ρ₀ : ℝ, 1 ≤ ρ₀ ∧ ∀ ρ ≥ ρ₀, ∀ m : ℕ,
    ∃ N₀ : ℕ, ∀ N ≥ N₀, boxSize N (Growth.grow N m 0 0 c 0) (ρ ^ 3) ≤ W * ρ := by
  obtain ⟨C, hC, h⟩ := lineMean_flat_le
  refine ⟨(C + 3) / 2, by linarith, fun c hc ↦ ?_⟩
  obtain ⟨ρ₀, h1, h2⟩ := exists_late_moments hc 0 one_pos
  refine ⟨ρ₀, h1, fun ρ hρ m ↦ ?_⟩
  have h3 : 1 ≤ ρ := h1.trans hρ
  have h0 : 0 < ρ := one_pos.trans_le h3
  have hT : 0 ≤ ρ ^ 3 := (pow_pos h0 3).le
  have z0 : |((0 : ℤ) : ℝ)| ≤ 0 * ρ ^ 2 := by rw [Int.cast_zero, abs_zero, zero_mul]
  have h4 := h2 ρ hρ 0 0 z0 z0
  have h5 := h ρ h3
  have h6 : lineMean c (ρ ^ 3) 0 0 (fun u ↦ ((u : ℝ) - ρ ^ 3 / 2) ^ 2) < (C + 2) * ρ ^ 2 := by
    have h7 := pow_pos h0 2
    linarith
  obtain ⟨L₀, h7⟩ := eventually_atTop.1 ((Exact.tendsto_gapMean (x := 0) (z := 0)
    (mild_sq (ρ ^ 3 / 2)) hc hT m).eventually (gt_mem_nhds h6))
  refine ⟨L₀ + 1, fun N hN ↦ ?_⟩
  obtain ⟨L, rfl⟩ : ∃ L, N = L + 1 := ⟨N - 1, by omega⟩
  have h8 : Variance.spread (L + 1) m c (ρ ^ 3) (ρ ^ 3 / 2) < (C + 2) * ρ ^ 2 :=
    (spread_eq_gapMean _).le.trans_lt (h7 L (by omega))
  refine (Squeeze.boxSize_le_spread (Nat.succ_pos L) m hc hT h0).trans ?_
  have h9 := mul_le_mul_of_nonneg_left h8.le (by positivity : 0 ≤ 1 / (2 * ρ))
  have h11 : ρ⁻¹ * ρ = 1 := inv_mul_cancel₀ h0.ne'
  have h10 : 1 / (2 * ρ) * ((C + 2) * ρ ^ 2) = (C + 2) / 2 * ρ := by
    linear_combination (C + 2) / 2 * ρ * h11
  rw [h10] at h9
  linarith

end FiniteRangeExclusion.Growth.Window
