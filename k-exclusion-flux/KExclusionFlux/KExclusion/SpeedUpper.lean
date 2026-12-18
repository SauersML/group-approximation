/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import KExclusionFlux.KExclusion.Speed
public import KExclusionFlux.KExclusion.Influence
public import KExclusionFlux.KExclusion.Tails

/-!
# How far the mean rise can lie above the speed

At the time `T = x ^ 60` the mean rise from a straight start is at most
`T * speed K u + C * x ^ 31` (`exists_lineMean_le`), so the difference is hardly larger than the
square root of `T`.  The constant is uniform for slopes that are at least `d` away from `0` and `K`.

*Proof.*  Compare the times `T` and `2 * T` (`exists_double`).  At the time `T` the heights lie
above the straight line at its mean height up to about `√T`, for all places that matter at once.
This follows from high moments (`semi_abs_height_pow_le`).  So they lie above the smaller one of two
straight lines with slopes a little below and above `u`, lowered by about `√T`.  Rings commute with
minima, so after the time `T` once more the height is at least the smaller one of the heights from
these two lines.  This gives `2 * m T ≤ m (2 * T) + C * x ^ 31`.  Now add up over `T, 2 T, 4 T, …`.

The exponents are chosen such that all powers are powers of `x` with whole exponents.
-/

@[expose] public section

set_option autoImplicit false

open Filter
open scoped Nat Topology

namespace KExclusionFlux.KExclusion

open Growth Growth.Rings

variable {K u : ℝ} {s : Finset ℤ}

/-! ### The minimum of two starts -/

/-- The mean height from the minimum of two starts is hardly smaller than the smaller one of the two
mean heights. -/
theorem le_meanHeight_inf {p q : ℤ → ℝ} (hp : Admissible K p) (hq : Admissible K q) (hK : 0 ≤ K)
    (z : ℤ) {T : ℝ} (hT : 1 ≤ T) :
    min (meanHeight K s T z p) (meanHeight K s T z q) - 4 * Real.exp 1 * √T ≤
      meanHeight K s T z (p ⊓ q) := by
  have hT0 : 0 ≤ T := zero_le_one.trans hT
  obtain ⟨a, ha⟩ : ∃ a, a = meanHeight K s T z p := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = meanHeight K s T z q := ⟨_, rfl⟩
  have h1 := semi_abs_height_pow_le hp hK s z hT0 le_rfl hT 1
  have h2 := semi_abs_height_pow_le hq hK s z hT0 le_rfl hT 1
  rw [Nat.factorial_one, Nat.cast_one, mul_one, pow_one] at h1 h2
  rw [← ha] at h1
  rw [← hb] at h2
  rw [← ha, ← hb]
  have h3 := ((hasSum_weight (box K s) T).mul_right (min a b)).sub
    (((tame_height_pow K s z a 1).summable T p).hasSum.add
      ((tame_height_pow K s z b 1).summable T q).hasSum)
  have h4 : 1 * min a b - ((box K s).semi T (fun g ↦ |g z - a| ^ 1) p +
      (box K s).semi T (fun g ↦ |g z - b| ^ 1) q) ≤ meanHeight K s T z (p ⊓ q) := by
    refine hasSum_le (fun l ↦ ?_) h3 ((tame_height K s z).summable T (p ⊓ q)).hasSum
    have h5 : (box K s).run (p ⊓ q) l z = (box K s).run p l z ⊓ (box K s).run q l z := by
      rw [run_box, run_box, run_box, after_min, Pi.inf_apply]
    have h6 : min a b - (|(box K s).run p l z - a| ^ 1 + |(box K s).run q l z - b| ^ 1) ≤
        (box K s).run (p ⊓ q) l z := by
      rw [h5, pow_one, pow_one]
      have e1 := neg_abs_le ((box K s).run p l z - a)
      have e2 := neg_abs_le ((box K s).run q l z - b)
      have e3 := abs_nonneg ((box K s).run p l z - a)
      have e4 := abs_nonneg ((box K s).run q l z - b)
      refine le_inf ?_ ?_
      · linarith [min_le_left a b]
      · linarith [min_le_right a b]
    have h7 := mul_le_mul_of_nonneg_left h6 (weight_nonneg (box_nonneg K s) hT0 l)
    change (box K s).weight T l * min a b - ((box K s).weight T l *
      |(box K s).run p l z - a| ^ 1 + (box K s).weight T l * |(box K s).run q l z - b| ^ 1) ≤
        (box K s).weight T l * (box K s).run (p ⊓ q) l z
    refine (le_of_eq ?_).trans h7
    ring
  linarith

/-! ### Twice the time -/

theorem le_add_pow_div {x a : ℝ} (hx : 0 ≤ x) (ha : 0 < a) (r : ℕ) :
    x ≤ a + x ^ (r + 1) / a ^ r := by
  rcases le_total x a with h | h
  · have h1 := div_nonneg (pow_nonneg hx (r + 1)) (pow_nonneg ha.le r)
    linarith
  · have h1 : x * a ^ r ≤ x ^ (r + 1) := by
      rw [pow_succ']
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha.le h r) hx
    have h2 := (le_div_iff₀ (pow_pos ha r)).2 h1
    linarith

theorem line_inf_le (lam : ℝ) (y : ℤ) :
    (line (u - lam) ⊓ line (u + lam)) y ≤ u * y - lam * |(y : ℝ)| := by
  rcases le_total 0 (y : ℝ) with hy | hy
  · rw [abs_of_nonneg hy]
    refine (inf_le_left : line (u - lam) y ⊓ line (u + lam) y ≤ _).trans (le_of_eq ?_)
    unfold line
    ring
  · rw [abs_of_nonpos hy]
    refine (inf_le_right : line (u - lam) y ⊓ line (u + lam) y ≤ _).trans (le_of_eq ?_)
    unfold line
    ring

/-- One box and two stretches of the same length.  On the places in `W` the mean heights at the time
`T` are at least those of the line with the slope `u` through `m - 1`.  On the other places the two
lines with the slopes `u - lam` and `u + lam`, raised by `m`, lie below the start. -/
theorem double_box {T a lam m : ℝ} {W : Finset ℤ} (hK : 0 ≤ K) (h0 : 0 ≤ u) (hu : u ≤ K)
    (hT : 1 ≤ T) (ha : 0 < a) (hl : 0 ≤ lam) (r : ℕ)
    (hW : ∀ y ∈ W, u * y + m - 1 ≤ meanHeight K s T y (line u))
    (hW' : ∀ y : ℤ, y ∉ W → m ≤ lam * |(y : ℝ)|) :
    meanHeight K s T 0 (line (u - lam) ⊓ line (u + lam)) + m - (a + 1) -
        W.card * (2 * Real.exp 1 * ((r + 1)! : ℝ) * √T ^ (r + 1)) / a ^ r ≤
      meanHeight K s (T + T) 0 (line u) := by
  have hT0 : 0 ≤ T := zero_le_one.trans hT
  have hh := admissible_line h0 hu
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = meanHeight K s T 0 (line (u - lam) ⊓ line (u + lam)) := ⟨_, rfl⟩
  obtain ⟨μ, hμ⟩ : ∃ μ : ℤ → ℝ, μ = fun y ↦ meanHeight K s T y (line u) := ⟨_, rfl⟩
  have hμy : ∀ y, meanHeight K s T y (line u) = μ y := fun y ↦ by rw [hμ]
  simp only [hμy] at hW
  rw [← hκ]
  -- the height at the time `2 T` from any state that can be reached at the time `T`
  have h1 : ∀ l : List s, κ + m - (a + 1) -
      (∑ y ∈ W, |(box K s).run (line u) l y - μ y| ^ (r + 1)) / a ^ r ≤
        meanHeight K s T 0 ((box K s).run (line u) l) := by
    intro l
    have hg : line u ≤ (box K s).run (line u) l := by
      rw [run_box]
      exact Admissible.after_le_after hK (List.nil_sublist _) le_rfl hh
    obtain ⟨g, hgg⟩ : ∃ g, g = (box K s).run (line u) l := ⟨_, rfl⟩
    rw [← hgg] at hg ⊢
    obtain ⟨S, hS⟩ : ∃ S, S = (∑ y ∈ W, |g y - μ y| ^ (r + 1)) / a ^ r := ⟨_, rfl⟩
    have hS0 : 0 ≤ S := by
      rw [hS]
      exact div_nonneg (Finset.sum_nonneg fun y _ ↦ pow_nonneg (abs_nonneg _) _)
        (pow_nonneg ha.le r)
    rw [← hS]
    have h2 : (fun y ↦ (line (u - lam) ⊓ line (u + lam)) y + (m - (a + 1) - S)) ≤ g := by
      intro y
      change (line (u - lam) ⊓ line (u + lam)) y + (m - (a + 1) - S) ≤ g y
      have h3 := line_inf_le (u := u) lam y
      by_cases hy : y ∈ W
      · have h4 := hW y hy
        have h5 := neg_abs_le (g y - μ y)
        have h6 := le_add_pow_div (abs_nonneg (g y - μ y)) ha r
        have h7 : |g y - μ y| ^ (r + 1) / a ^ r ≤ S := by
          rw [hS]
          exact div_le_div_of_nonneg_right (Finset.single_le_sum
            (f := fun y ↦ |g y - μ y| ^ (r + 1)) (fun y _ ↦ pow_nonneg (abs_nonneg _) _) hy)
            (pow_nonneg ha.le r)
        have h8 := mul_nonneg hl (abs_nonneg (y : ℝ))
        linarith
      · have h4 := hW' y hy
        have h5 : u * y ≤ g y := hg y
        linarith
    have h3 := meanHeight_mono (K := K) (s := s) hT0 0 h2
    rw [meanHeight_add_const, ← hκ] at h3
    linarith
  -- the mean over these states
  have h2 : HasSum (fun l ↦ (box K s).weight T l * (κ + m - (a + 1)) -
      (∑ y ∈ W, (box K s).weight T l * |(box K s).run (line u) l y - μ y| ^ (r + 1)) / a ^ r)
      (1 * (κ + m - (a + 1)) -
        (∑ y ∈ W, (box K s).semi T (fun g ↦ |g y - μ y| ^ (r + 1)) (line u)) / a ^ r) :=
    ((hasSum_weight (box K s) T).mul_right _).sub ((hasSum_sum fun y _ ↦
      ((tame_height_pow K s y (μ y) (r + 1)).summable T (line u)).hasSum).div_const _)
  have h3 : HasSum (fun l ↦ (box K s).weight T l *
      meanHeight K s T 0 ((box K s).run (line u) l)) (meanHeight K s (T + T) 0 (line u)) := by
    have h4 := (((tame_height K s 0).semi T).summable T (line u)).hasSum
    have h5 := congrFun (semi_add (tame_height K s 0) T T) (line u)
    change meanHeight K s (T + T) 0 (line u) = _ at h5
    rw [h5]
    exact h4
  have h4 : 1 * (κ + m - (a + 1)) -
      (∑ y ∈ W, (box K s).semi T (fun g ↦ |g y - μ y| ^ (r + 1)) (line u)) / a ^ r ≤
        meanHeight K s (T + T) 0 (line u) := by
    refine hasSum_le (fun l ↦ ?_) h2 h3
    have h5 := mul_le_mul_of_nonneg_left (h1 l) (weight_nonneg (box_nonneg K s) hT0 l)
    refine (le_of_eq ?_).trans h5
    rw [← Finset.mul_sum]
    ring
  have h5 : ∑ y ∈ W, (box K s).semi T (fun g ↦ |g y - μ y| ^ (r + 1)) (line u) ≤
      W.card * (2 * Real.exp 1 * ((r + 1)! : ℝ) * √T ^ (r + 1)) := by
    refine (Finset.sum_le_card_nsmul W _ (2 * Real.exp 1 * ((r + 1)! : ℝ) * √T ^ (r + 1))
      fun y _ ↦ ?_).trans_eq (nsmul_eq_mul _ _)
    have h6 := semi_abs_height_pow_le hh hK s y hT0 le_rfl hT (r + 1)
    rwa [hμy] at h6
  have h6 := div_le_div_of_nonneg_right h5 (pow_nonneg ha.le r)
  linarith

theorem sqrt_pow_sixty {x : ℝ} (hx : 0 ≤ x) : √(x ^ 60) = x ^ 30 := by
  have h1 : x ^ 60 = (x ^ 30) ^ 2 := by ring
  rw [h1, Real.sqrt_sq (pow_nonneg hx 30)]

theorem mem_wide_iff_abs {n : ℕ} {y : ℤ} : y ∈ wide n ↔ |y| ≤ n :=
  mem_wide.trans abs_le.symm

/-- **Twice the time.**  For slopes away from `0` and `K` the mean rise up to the time `2 * x ^ 60`
is at least twice the one up to the time `x ^ 60`, up to `C * x ^ 31`. -/
theorem exists_double {d : ℝ} (hd : 0 < d) : ∃ C : ℝ, 0 ≤ C ∧ ∀ u, d ≤ u → u ≤ K - d →
    ∀ x : ℝ, 1 ≤ x → 2 * lineMean K (x ^ 60) u ≤ lineMean K (2 * x ^ 60) u + C * x ^ 31 := by
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = 2 * Real.exp 1 * ((89 + 1)! : ℝ) := ⟨_, rfl⟩
  have hc0 : 0 ≤ c := by
    rw [hc]
    positivity
  refine ⟨4 + 4 * Real.exp 1 + (4 / d + 3) * c, by positivity, fun u h1 h2 x hx ↦ ?_⟩
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  have hu0 : 0 ≤ u := hd.le.trans h1
  have hK : 0 ≤ K := by linarith
  have huK : u ≤ K := by linarith
  have hT : 1 ≤ x ^ 60 := one_le_pow₀ hx
  have hT0 : 0 ≤ x ^ 60 := zero_le_one.trans hT
  have hx30 : 1 ≤ x ^ 30 := one_le_pow₀ hx
  have hx31 : x ^ 30 ≤ x ^ 31 := pow_le_pow_right₀ hx (by norm_num)
  have hx90 : 1 ≤ x ^ 90 := one_le_pow₀ hx
  -- the other two slopes
  obtain ⟨lam, hlam⟩ : ∃ lam, lam = d / (2 * x ^ 30) := ⟨_, rfl⟩
  have hl0 : 0 < lam := by
    rw [hlam]
    positivity
  have hld : lam ≤ d := by
    rw [hlam]
    exact div_le_self hd.le (by linarith)
  have hx30' : 2 * x ^ 30 * d ≠ 0 := by positivity
  have hlT : lam * x ^ 60 / d = x ^ 30 / 2 := by
    rw [hlam, div_mul_eq_mul_div, div_div, div_eq_div_iff hx30' two_ne_zero]
    ring
  -- the places that matter
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = ⌈2 * x ^ 90 / d⌉₊ := ⟨_, rfl⟩
  have hN1 : 2 * x ^ 90 / d ≤ N := by
    rw [hN]
    exact Nat.le_ceil _
  have hN2 : (N : ℝ) ≤ 2 * x ^ 90 / d + 1 := by
    rw [hN]
    exact (Nat.ceil_lt_add_one (by positivity)).le
  have hlN : x ^ 60 ≤ lam * N := by
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hN1 hl0.le)
    rw [hlam, div_mul_div_comm, eq_div_iff hx30']
    ring
  have hcard : ((wide N).card : ℝ) ≤ (4 / d + 3) * x ^ 90 := by
    have e1 : (wide N).card = 2 * N + 1 := by
      rw [wide, Int.card_Icc]
      omega
    have e2 : (4 / d + 3) * x ^ 90 = 2 * (2 * x ^ 90 / d) + 3 * x ^ 90 := by ring
    rw [e1, e2]
    push_cast
    linarith
  -- a large box
  obtain ⟨n, g1, g2, g3⟩ := ((eventually_good hu0 huK (x ^ 60) N).and
    ((eventually_good (by linarith : 0 ≤ u - lam) (by linarith : u - lam ≤ K) (x ^ 60) N).and
      (eventually_good (by linarith : 0 ≤ u + lam) (by linarith : u + lam ≤ K) (x ^ 60) N))).exists
  have ht : x ^ 60 ∈ Set.Icc 0 (x ^ 60) := ⟨hT0, le_rfl⟩
  have hm := lineMean_mem hu0 huK hT0
  have h3 := double_box (K := K) (s := wide n) (W := wide N) (m := lineMean K (x ^ 60) u) hK hu0 huK
    hT (pow_pos hx0 31) hl0.le 89
    (fun y hy ↦ g1 (x ^ 60) ht y (mem_wide_iff_abs.1 hy))
    (fun y hy ↦ by
      have h3 : (N : ℤ) ≤ |y| := (not_le.1 fun h ↦ hy (mem_wide_iff_abs.2 h)).le
      have h4 : (N : ℝ) ≤ |(y : ℝ)| := by exact_mod_cast h3
      exact hm.2.trans (hlN.trans (mul_le_mul_of_nonneg_left h4 hl0.le)))
  rw [← hc] at h3
  -- the two lines
  have h4 := le_meanHeight_inf (K := K) (s := wide n)
    (admissible_line (by linarith : 0 ≤ u - lam) (by linarith : u - lam ≤ K))
    (admissible_line (by linarith : 0 ≤ u + lam) (by linarith : u + lam ≤ K)) hK 0 hT
  have h5 := lineMean_sub_le hd h1 h2 hl0.le hld hT0
  have hz : |(0 : ℤ)| ≤ (N : ℤ) := by
    rw [abs_zero]
    exact Int.natCast_nonneg N
  have h6 := g2 (x ^ 60) ht 0 hz
  have h7 := g3 (x ^ 60) ht 0 hz
  rw [Int.cast_zero, mul_zero, zero_add] at h6 h7
  have h8 : lineMean K (x ^ 60) u - x ^ 30 / 2 - 1 ≤
      min (meanHeight K (wide n) (x ^ 60) 0 (line (u - lam)))
        (meanHeight K (wide n) (x ^ 60) 0 (line (u + lam))) := by
    rw [hlT] at h5
    exact le_min (by linarith [h5.1]) (by linarith [h5.2])
  -- the error from the places
  have h9 : ((wide N).card : ℝ) * (c * √(x ^ 60) ^ (89 + 1)) / (x ^ 31) ^ 89 ≤
      (4 / d + 3) * c * x ^ 31 := by
    rw [sqrt_pow_sixty hx0.le, div_le_iff₀ (pow_pos (pow_pos hx0 31) 89)]
    refine (mul_le_mul_of_nonneg_right hcard (by positivity)).trans (le_of_eq ?_)
    ring
  have h10 := meanHeight_line_le hu0 huK (add_nonneg hT0 hT0) (wide n) 0
  rw [Int.cast_zero, mul_zero, zero_add] at h10
  rw [sqrt_pow_sixty hx0.le] at h4
  have h11 : x ^ 60 + x ^ 60 = 2 * x ^ 60 := by ring
  rw [h11] at h3 h10
  have h12 : 4 * Real.exp 1 * x ^ 30 ≤ 4 * Real.exp 1 * x ^ 31 :=
    mul_le_mul_of_nonneg_left hx31 (by positivity)
  have h13 : (4 + 4 * Real.exp 1 + (4 / d + 3) * c) * x ^ 31 =
      4 * x ^ 31 + 4 * Real.exp 1 * x ^ 31 + (4 / d + 3) * c * x ^ 31 := by ring
  rw [h13]
  linarith

/-! ### All later times -/

theorem exists_root_two : ∃ β : ℝ, 1 ≤ β ∧ β ^ 60 = 2 ∧ β ^ 31 < 2 := by
  have h1 : ((2 : ℝ) ^ (((60 : ℕ) : ℝ)⁻¹)) ^ 60 = 2 :=
    Real.rpow_inv_natCast_pow zero_le_two (by norm_num)
  obtain ⟨β, hβ⟩ : ∃ β : ℝ, β = (2 : ℝ) ^ (((60 : ℕ) : ℝ)⁻¹) := ⟨_, rfl⟩
  have h2 : 0 ≤ β := by
    rw [hβ]
    positivity
  rw [← hβ] at h1
  have h3 : 1 < β := by
    by_contra h
    have h4 := pow_le_one₀ (n := 60) h2 (not_lt.1 h)
    rw [h1] at h4
    linarith
  refine ⟨β, h3.le, h1, ?_⟩
  rw [← h1]
  exact pow_lt_pow_right₀ h3 (by norm_num)

/-- **The mean rise is hardly larger than the one of the constant speed.** -/
theorem exists_lineMean_le {d : ℝ} (hd : 0 < d) : ∃ C : ℝ, 0 ≤ C ∧ ∀ u, d ≤ u → u ≤ K - d →
    ∀ x : ℝ, 1 ≤ x → lineMean K (x ^ 60) u ≤ x ^ 60 * speed K u + C * x ^ 31 := by
  obtain ⟨C₀, hC₀, h1⟩ := exists_double (K := K) hd
  obtain ⟨β, hβ1, hβ2, hβ3⟩ := exists_root_two
  have hβ4 : 0 < 2 - β ^ 31 := sub_pos.2 hβ3
  obtain ⟨C, hC⟩ : ∃ C, C = C₀ / (2 - β ^ 31) := ⟨_, rfl⟩
  have hC1 : C * (2 - β ^ 31) = C₀ := by
    rw [hC]
    exact div_mul_cancel₀ C₀ hβ4.ne'
  refine ⟨C, by rw [hC]; exact div_nonneg hC₀ hβ4.le, fun u h2 h3 x hx ↦ ?_⟩
  have hu0 : 0 ≤ u := hd.le.trans h2
  have huK : u ≤ K := by linarith
  -- after `j` steps the rest is the difference at the time `2 ^ j * T`, divided by `2 ^ j`
  have h4 : ∀ (j : ℕ) (x : ℝ), 1 ≤ x → lineMean K (x ^ 60) u - x ^ 60 * speed K u ≤ C * x ^ 31 +
      (lineMean K (2 ^ j * x ^ 60) u - 2 ^ j * x ^ 60 * speed K u) / 2 ^ j := by
    intro j
    induction j with
    | zero =>
      intro x hx
      have h5 : 0 ≤ C * x ^ 31 := by
        rw [hC]
        exact mul_nonneg (div_nonneg hC₀ hβ4.le) (pow_nonneg (zero_le_one.trans hx) 31)
      rw [pow_zero, one_mul, div_one]
      linarith
    | succ j ih =>
      intro x hx
      have h5 := h1 u h2 h3 x hx
      have h6 := ih (β * x) (one_le_mul_of_one_le_of_one_le hβ1 hx)
      have h7 : (β * x) ^ 60 = 2 * x ^ 60 := by rw [mul_pow, hβ2]
      have h8 : (β * x) ^ 31 = β ^ 31 * x ^ 31 := mul_pow _ _ _
      have h9 : (2 : ℝ) ^ j * (2 * x ^ 60) = 2 ^ (j + 1) * x ^ 60 := by ring
      rw [h7, h8, h9] at h6
      have h10 : (lineMean K (2 ^ (j + 1) * x ^ 60) u - 2 ^ (j + 1) * x ^ 60 * speed K u) /
          2 ^ (j + 1) = (lineMean K (2 ^ (j + 1) * x ^ 60) u -
            2 ^ (j + 1) * x ^ 60 * speed K u) / 2 ^ j / 2 := by
        rw [div_div, ← pow_succ]
      rw [h10]
      have h11 : C * x ^ 31 = (C₀ * x ^ 31 + C * (β ^ 31 * x ^ 31)) / 2 := by
        rw [← hC1]
        ring
      rw [h11]
      linarith
  -- and this tends to zero
  have hT : 0 < x ^ 60 := pow_pos (zero_lt_one.trans_le hx) 60
  have h5 : Tendsto (fun j : ℕ ↦ C * x ^ 31 +
      (lineMean K (2 ^ j * x ^ 60) u - 2 ^ j * x ^ 60 * speed K u) / 2 ^ j) atTop
      (𝓝 (C * x ^ 31)) := by
    have h6 := (tendsto_lineMean_div hu0 huK).comp
      ((tendsto_pow_atTop_atTop_of_one_lt (one_lt_two (α := ℝ))).atTop_mul_const hT)
    have h7 := (((h6.sub_const (speed K u)).const_mul (x ^ 60)).const_add (C * x ^ 31))
    rw [sub_self, mul_zero, add_zero] at h7
    refine h7.congr fun j ↦ ?_
    have h8 : (2 : ℝ) ^ j ≠ 0 := pow_ne_zero j two_ne_zero
    have h9 : x ^ 60 ≠ 0 := hT.ne'
    change C * x ^ 31 + x ^ 60 * (lineMean K (2 ^ j * x ^ 60) u / (2 ^ j * x ^ 60) - speed K u) =
      C * x ^ 31 + (lineMean K (2 ^ j * x ^ 60) u - 2 ^ j * x ^ 60 * speed K u) / 2 ^ j
    refine congrArg (C * x ^ 31 + ·) ((eq_div_iff h8).2 ?_)
    calc x ^ 60 * (lineMean K (2 ^ j * x ^ 60) u / (2 ^ j * x ^ 60) - speed K u) * 2 ^ j =
          lineMean K (2 ^ j * x ^ 60) u / (2 ^ j * x ^ 60) * (2 ^ j * x ^ 60) -
            2 ^ j * x ^ 60 * speed K u := by ring
      _ = lineMean K (2 ^ j * x ^ 60) u - 2 ^ j * x ^ 60 * speed K u := by
          rw [div_mul_cancel₀ _ (mul_ne_zero h8 h9)]
  have h6 := ge_of_tendsto' h5 fun j ↦ h4 j x hx
  linarith

end KExclusionFlux.KExclusion
