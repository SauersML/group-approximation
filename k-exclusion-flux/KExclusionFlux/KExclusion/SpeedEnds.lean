/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import KExclusionFlux.KExclusion.Speed

/-!
# The speed is at most the density of the particles, and of the holes

For a straight start of the slope `u` between `0` and `K` the speed is at most `u` (`speed_le`) and
at most `K - u` (`speed_le_sub`).  So it vanishes at both ends (`speed_zero`, `speed_top`).

*Proof.*  A ring at the place `j` raises the height there by at most the step to the next place, and
by at most `K` minus the step from the last place (`Admissible.gen_height_le`).  Add this up over
`k` neighbouring places.  The steps add up to a difference of two heights, which has the mean
`u * k` up to a constant.  So the `k` heights together rise by at most `u * k + 1` in a unit of
time, and the speed is at most `u + 2 / k`, for every `k`.
-/

@[expose] public section

set_option autoImplicit false

open Filter
open scoped Topology

namespace KExclusionFlux.KExclusion

open Growth Growth.Rings

variable {K u T : ℝ} {s : Finset ℤ} {h g : ℤ → ℝ} {t : ℝ}

/-! ### One place -/

/-- The raise in a unit of time is at most the step to the next place, and at most `K` minus the
step from the last place. -/
theorem Admissible.gen_height_le (hg : Admissible K g) (s : Finset ℤ) (z : ℤ) :
    (box K s).gen (fun g ↦ g z) g ≤ g (z + 1) - g z ∧
      (box K s).gen (fun g ↦ g z) g ≤ K - (g z - g (z - 1)) := by
  rw [gen_height]
  split_ifs
  · exact ⟨by linarith [raised_le_right K z g], by linarith [raised_le_left K z g]⟩
  · have h1 : g z ≤ g (z + 1) := hg.up (by omega : z ≤ z + 1)
    have h2 : K * ((z - 1 : ℤ) : ℝ) - g (z - 1) ≤ K * (z : ℝ) - g z :=
      hg.room (by omega : z - 1 ≤ z)
    rw [Int.cast_sub, Int.cast_one] at h2
    exact ⟨sub_nonneg.2 h1, by linarith⟩

theorem meanRaise_le_right (hh : Admissible K h) (hK : 0 ≤ K) (ht : 0 ≤ t) (s : Finset ℤ) (z : ℤ) :
    meanRaise K s t z h ≤ meanHeight K s t (z + 1) h - meanHeight K s t z h := by
  have h1 : HasSum _ (meanHeight K s t (z + 1) h - meanHeight K s t z h) :=
    ((tame_height K s (z + 1)).summable t h).hasSum.sub ((tame_height K s z).summable t h).hasSum
  refine hasSum_le (fun l ↦ ?_) ((tame_height K s z).gen.summable t h).hasSum h1
  have h2 := mul_le_mul_of_nonneg_left ((hh.run_box hK l).gen_height_le s z).1
    (weight_nonneg (box_nonneg K s) ht l)
  rw [mul_sub] at h2
  exact h2

theorem meanRaise_le_left (hh : Admissible K h) (hK : 0 ≤ K) (ht : 0 ≤ t) (s : Finset ℤ) (z : ℤ) :
    meanRaise K s t z h ≤ K - (meanHeight K s t z h - meanHeight K s t (z - 1) h) := by
  have h0 : HasSum (fun l ↦ (box K s).weight t l * K) (1 * K) :=
    (hasSum_weight (box K s) t).mul_right K
  rw [one_mul] at h0
  have h1 : HasSum _ (K - (meanHeight K s t z h - meanHeight K s t (z - 1) h)) :=
    h0.sub (((tame_height K s z).summable t h).hasSum.sub
      ((tame_height K s (z - 1)).summable t h).hasSum)
  refine hasSum_le (fun l ↦ ?_) ((tame_height K s z).gen.summable t h).hasSum h1
  have h2 := mul_le_mul_of_nonneg_left ((hh.run_box hK l).gen_height_le s z).2
    (weight_nonneg (box_nonneg K s) ht l)
  rw [mul_sub, mul_sub] at h2
  exact h2

/-! ### Many neighbouring places -/

/-- If the heights at `k` neighbouring places together never rise faster than `D`, then `k` times
the speed is hardly larger than `D`. -/
theorem mul_speed_le_of_sum (hu : 0 ≤ u) (huK : u ≤ K) (hT : 0 ≤ T) {k : ℕ} {D : ℝ}
    (hD : ∀ᶠ n : ℕ in atTop, ∀ t ∈ Set.Icc 0 T,
      ∑ j ∈ Finset.range k, meanRaise K (wide n) t j (line u) ≤ D) :
    k * (T * speed K u - 1) ≤ T * D := by
  obtain ⟨n, hn, g⟩ := (hD.and (eventually_good hu huK T k)).exists
  have hd0 : ∀ r, HasDerivAt (fun r ↦ ∑ j ∈ Finset.range k, meanHeight K (wide n) r j (line u))
      (∑ j ∈ Finset.range k, meanRaise K (wide n) r j (line u)) r := fun r ↦
    HasDerivAt.fun_sum fun j _ ↦ hasDerivAt_meanHeight K (wide n) j (line u) r
  have hd : ∀ r, HasDerivAt
      (fun r ↦ ∑ j ∈ Finset.range k, meanHeight K (wide n) r j (line u) - D * r)
      (∑ j ∈ Finset.range k, meanRaise K (wide n) r j (line u) - D * 1) r := fun r ↦
    (hd0 r).sub ((hasDerivAt_id' r).const_mul D)
  have h1 : AntitoneOn
      (fun r ↦ ∑ j ∈ Finset.range k, meanHeight K (wide n) r j (line u) - D * r) (Set.Icc 0 T) :=
    antitoneOn_of_deriv_nonpos (convex_Icc 0 T)
      (fun r _ ↦ (hd r).continuousAt.continuousWithinAt)
      (fun r _ ↦ (hd r).differentiableAt.differentiableWithinAt) fun r hr ↦ by
        rw [(hd r).deriv, mul_one]
        exact sub_nonpos.2 (hn r (interior_subset hr))
  have h2 : ∑ j ∈ Finset.range k, meanHeight K (wide n) T j (line u) - D * T ≤
      ∑ j ∈ Finset.range k, meanHeight K (wide n) 0 j (line u) - D * 0 :=
    h1 (Set.left_mem_Icc.2 hT) (Set.right_mem_Icc.2 hT) hT
  have h3 : ∑ j ∈ Finset.range k, (meanHeight K (wide n) 0 j (line u) + (T * speed K u - 1)) ≤
      ∑ j ∈ Finset.range k, meanHeight K (wide n) T j (line u) := by
    refine Finset.sum_le_sum fun j hj ↦ ?_
    have h4 : meanHeight K (wide n) 0 j (line u) = line u j :=
      congrFun (semi_zero (tame_height K (wide n) j)) (line u)
    have h5 : |(j : ℤ)| ≤ k := by
      rw [abs_of_nonneg (Int.natCast_nonneg j)]
      exact_mod_cast (Finset.mem_range.1 hj).le
    have h6 := g T (Set.right_mem_Icc.2 hT) j h5
    have h7 := mul_speed_le hu huK hT
    have h8 : line u j = u * ((j : ℤ) : ℝ) := rfl
    rw [h4, h8]
    linarith
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h3
  linarith

/-- If this holds with `D = c * k + 1` for every `k`, the speed is at most `c`. -/
theorem speed_le_of_sum (hu : 0 ≤ u) (huK : u ≤ K) {c : ℝ}
    (hc : ∀ (k : ℕ) (T : ℝ), ∀ᶠ n : ℕ in atTop, ∀ t ∈ Set.Icc 0 T,
      ∑ j ∈ Finset.range k, meanRaise K (wide n) t j (line u) ≤ c * k + 1) :
    speed K u ≤ c := by
  by_contra h
  have h1 : 0 < speed K u - c := sub_pos.2 (not_le.1 h)
  obtain ⟨k, hk⟩ := exists_nat_gt (2 / (speed K u - c))
  have h2 : 2 < k * (speed K u - c) := (div_lt_iff₀ h1).1 hk
  have hk0 : (0 : ℝ) < k := (div_pos two_pos h1).trans hk
  have h3 := mul_speed_le_of_sum hu huK hk0.le (hc k k)
  have h4 := le_of_mul_le_mul_left h3 hk0
  linarith

/-- **The speed is at most the density of the particles.** -/
theorem speed_le (hu : 0 ≤ u) (huK : u ≤ K) : speed K u ≤ u := by
  refine speed_le_of_sum hu huK fun k T ↦ ?_
  have hK : 0 ≤ K := hu.trans huK
  have hh := admissible_line hu huK
  filter_upwards [eventually_good hu huK T k] with n g t ht
  have h1 : ∑ j ∈ Finset.range k, meanRaise K (wide n) t j (line u) ≤
      ∑ j ∈ Finset.range k, (meanHeight K (wide n) t ((j + 1 : ℕ) : ℤ) (line u) -
        meanHeight K (wide n) t j (line u)) := by
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [Nat.cast_add, Nat.cast_one]
    exact meanRaise_le_right hh hK ht.1 (wide n) j
  rw [Finset.sum_range_sub fun j : ℕ ↦ meanHeight K (wide n) t (j : ℤ) (line u)] at h1
  have h2 := meanHeight_line_le hu huK ht.1 (wide n) (k : ℤ)
  have h3 := g t ht ((0 : ℕ) : ℤ) (by simp)
  rw [Int.cast_natCast] at h2 h3
  rw [Nat.cast_zero (R := ℝ), mul_zero] at h3
  linarith

/-- **The speed is at most the density of the holes.** -/
theorem speed_le_sub (hu : 0 ≤ u) (huK : u ≤ K) : speed K u ≤ K - u := by
  refine speed_le_of_sum hu huK fun k T ↦ ?_
  have hK : 0 ≤ K := hu.trans huK
  have hh := admissible_line hu huK
  filter_upwards [eventually_good hu huK T (k + 1)] with n g t ht
  have h1 : ∑ j ∈ Finset.range k, meanRaise K (wide n) t j (line u) ≤
      ∑ j ∈ Finset.range k, (K - (meanHeight K (wide n) t (((j + 1 : ℕ) : ℤ) - 1) (line u) -
        meanHeight K (wide n) t ((j : ℤ) - 1) (line u))) := by
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have h2 : ((j + 1 : ℕ) : ℤ) - 1 = j := by omega
    rw [h2]
    exact meanRaise_le_left hh hK ht.1 (wide n) j
  rw [Finset.sum_sub_distrib,
    Finset.sum_range_sub fun j : ℕ ↦ meanHeight K (wide n) t ((j : ℤ) - 1) (line u),
    Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h1
  have h2 := meanHeight_line_le hu huK ht.1 (wide n) (((0 : ℕ) : ℤ) - 1)
  have h3 := g t ht ((k : ℤ) - 1) (abs_le.2 ⟨by omega, by omega⟩)
  have h4 : ((((0 : ℕ) : ℤ) - 1 : ℤ) : ℝ) = -1 := by
    rw [Nat.cast_zero, zero_sub, Int.cast_neg, Int.cast_one]
  have h5 : (((k : ℤ) - 1 : ℤ) : ℝ) = (k : ℝ) - 1 := by
    rw [Int.cast_sub, Int.cast_one, Int.cast_natCast]
  rw [h4] at h2
  rw [h5] at h3
  linarith

theorem speed_zero (hK : 0 ≤ K) : speed K 0 = 0 :=
  le_antisymm (speed_le le_rfl hK) (speed_nonneg le_rfl hK)

theorem speed_top (hK : 0 ≤ K) : speed K K = 0 :=
  le_antisymm ((speed_le_sub hK le_rfl).trans (sub_self K).le) (speed_nonneg hK le_rfl)

end KExclusionFlux.KExclusion
