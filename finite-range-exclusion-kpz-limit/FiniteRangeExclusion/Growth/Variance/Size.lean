/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FiniteRangeExclusion.Growth.Variance.MeanHeight
public import FiniteRangeExclusion.Growth.Variance.Mix

/-!
# The size of the fluctuations is a value of `J`

Take for the two functions in `J` the indicators that the height at the site `0` is at least `0` at
the beginning and at least `T / 2` at the end.  Group the starts by their height `2 * u ≥ 0` at the
site `0`.  Then `-J` is the mean over the flat start of the number of `u ≥ 0` with
`h_T(0) + 2 * u < T / 2`.  This number is half of the positive part of `T / 2 - h_T(0)`, rounded up.
The mean of `h_T(0)` is `T / 2`, so the mean of the positive part is half of the mean of the absolute
value.  This is `size_from_j`.
-/

@[expose] public section

set_option autoImplicit false

open Finset

namespace FiniteRangeExclusion.Growth

open Corner Rings Variance

/-- Rounding up. -/
theorem toNat_ceil_bounds (r : ℝ) :
    (|r| + r) / 2 ≤ ((⌈r⌉.toNat : ℕ) : ℝ) ∧ ((⌈r⌉.toNat : ℕ) : ℝ) ≤ (|r| + r) / 2 + 1 := by
  rcases le_or_gt 0 r with h | h
  · have h1 : ((⌈r⌉.toNat : ℕ) : ℤ) = ⌈r⌉ := Int.toNat_of_nonneg (Int.ceil_nonneg h)
    have h2 : ((⌈r⌉.toNat : ℕ) : ℝ) = (⌈r⌉ : ℝ) := by rw [← Int.cast_natCast, h1]
    have h3 := Int.le_ceil r
    have h4 := Int.ceil_lt_add_one r
    rw [h2, abs_of_nonneg h]
    constructor <;> linarith
  · have h1 : ⌈r⌉ ≤ 0 := Int.ceil_le.2 (by rw [Int.cast_zero]; exact h.le)
    rw [Int.toNat_of_nonpos h1, abs_of_neg h, Nat.cast_zero]
    constructor <;> linarith

/-- The number of `u ≥ 0` with `v + 2 * u < z`. -/
theorem hasSum_count (v z : ℝ) : HasSum (fun u : ℤ ↦ if 0 ≤ u ∧ v + 2 * u < z then (1 : ℝ) else 0)
    ((⌈(z - v) / 2⌉.toNat : ℕ) : ℝ) := by
  have e : (fun u : ℤ ↦ if 0 ≤ u ∧ v + 2 * u < z then (1 : ℝ) else 0) =
      fun u : ℤ ↦ if u ∈ Ico 0 ⌈(z - v) / 2⌉ then (1 : ℝ) else 0 := by
    funext u
    refine if_congr ?_ rfl rfl
    rw [mem_Ico, Int.lt_ceil, lt_div_iff₀ two_pos]
    constructor
    · exact fun h ↦ ⟨h.1, by linarith [h.2]⟩
    · exact fun h ↦ ⟨h.1, by linarith [h.2]⟩
  have h1 : HasSum (fun u : ℤ ↦ if u ∈ Ico 0 ⌈(z - v) / 2⌉ then (1 : ℝ) else 0)
      (∑ u ∈ Ico 0 ⌈(z - v) / 2⌉, if u ∈ Ico 0 ⌈(z - v) / 2⌉ then (1 : ℝ) else 0) :=
    hasSum_sum_of_ne_finset_zero fun u hu ↦ if_neg hu
  rw [sum_ite_mem, inter_self, sum_const, Int.card_Ico, sub_zero, nsmul_eq_mul, mul_one] at h1
  rw [e]
  exact h1

/-- **The size of the fluctuations is a value of `J`**, up to an additive constant. -/
theorem size_from_j (hA : AdjointRule) : SizeFromJ := by
  intro N m c k T hN hc hk hT
  obtain ⟨L, rfl⟩ : ∃ L, N = L + 1 := ⟨N - 1, by omega⟩
  have hc1 : 0 ≤ 1 + c := by linarith
  have hR := boxRule_nonneg (N := L + 1) (m := m) (a := 0) (b := 0) hc1 hc hk
  obtain ⟨low, hlow⟩ : ∃ low : Front → ℝ, low = fun y : Front ↦ if (y 0 : ℝ) < T / 2 then 1 else 0 :=
    ⟨_, rfl⟩
  obtain ⟨cnt, hcnt⟩ : ∃ cnt : Front → ℝ, cnt = fun y : Front ↦ ((⌈(T / 2 - y 0) / 2⌉.toNat : ℕ) : ℝ) :=
    ⟨_, rfl⟩
  have low1 : ∀ y, 0 ≤ low y ∧ low y ≤ 1 := by
    intro y
    simp only [hlow]
    split_ifs <;> norm_num
  have tlow : (boxRule (L + 1) m 0 0 (1 + c) c k).Tame low := tame_of_bounded (M := 1) fun y ↦
    abs_le.2 ⟨by linarith [(low1 y).1], (low1 y).2⟩
  have cnt1 : ∀ y, T / 8 + 1 * (1 / 4 * |(y 0 : ℝ) - T / 2| + -(1 / 4) * (y 0 : ℝ)) ≤ cnt y ∧
      cnt y ≤ T / 8 + 1 + 1 * (1 / 4 * |(y 0 : ℝ) - T / 2| + -(1 / 4) * (y 0 : ℝ)) := by
    intro y
    have h1 := toNat_ceil_bounds ((T / 2 - y 0) / 2)
    have h2 : |(T / 2 - (y 0 : ℝ)) / 2| = |(y 0 : ℝ) - T / 2| / 2 := by
      rw [abs_div, abs_two, abs_sub_comm]
    rw [h2] at h1
    simp only [hcnt]
    constructor
    · linarith [h1.1]
    · linarith [h1.2]
  have tX := tame_height (N := L + 1) (m := m) (a := 0) (b := 0) (p := 1 + c) (q := c) (k := k)
  have dev1 : ∀ y : Front, |(y 0 : ℝ) - T / 2| ≤ |(y 0 : ℝ)| + T / 2 := by
    intro y
    have h1 := abs_sub_le_add (y 0 : ℝ) (T / 2)
    rwa [abs_of_nonneg (by linarith : 0 ≤ T / 2)] at h1
  have tdev : (boxRule (L + 1) m 0 0 (1 + c) c k).Tame fun y : Front ↦ |(y 0 : ℝ) - T / 2| := by
    refine tame_linear (C := 1 + T / 2) (by linarith) fun y ↦ ?_
    have h1 := mul_nonneg (by linarith : 0 ≤ T / 2) (abs_nonneg (y 0 : ℝ))
    rw [abs_abs]
    linarith [dev1 y]
  have tcnt : (boxRule (L + 1) m 0 0 (1 + c) c k).Tame cnt := by
    refine tame_linear (C := 1 + T) (by linarith) fun y ↦ ?_
    have h0 : 0 ≤ cnt y := by
      rw [hcnt]
      exact Nat.cast_nonneg _
    have h1 := mul_nonneg hT (abs_nonneg (y 0 : ℝ))
    rw [abs_of_nonneg h0]
    linarith [(cnt1 y).2, dev1 y, neg_abs_le (y 0 : ℝ), abs_nonneg (y 0 : ℝ)]
  -- the sum over all starts, grouped by the height at the origin
  have hS : HasSum (fun h : Front ↦ boxWeight (L + 1) 0 0 h *
      (if 0 ≤ h 0 then (boxRule (L + 1) m 0 0 (1 + c) c k).semi T low h else 0))
      (cornerMean (L + 1) 0 0 ((boxRule (L + 1) m 0 0 (1 + c) c k).semi T cnt)) := by
    refine hasSum_fronts (fun h ↦ ?_) (flat_hasSum fun x hx ↦ ?_)
    · split_ifs
      · exact (semi_mem hR hT low1 h).1
      · exact le_rfl
    · have h1 : HasSum (fun u : ℤ ↦ (boxRule (L + 1) m 0 0 (1 + c) c k).semi T
          (fun y : Front ↦ if 0 ≤ u ∧ (y 0 : ℝ) + 2 * u < T / 2 then (1 : ℝ) else 0) x)
          ((boxRule (L + 1) m 0 0 (1 + c) c k).semi T cnt x) := by
        refine hasSum_semi_index hR hT (fun u y ↦ ?_) (fun y ↦ ?_) (fun u ↦ ?_) tcnt x
        · split_ifs <;> norm_num
        · rw [hcnt]
          exact hasSum_count (y 0 : ℝ) (T / 2)
        · refine tame_of_bounded (M := 1) fun y ↦ ?_
          split_ifs <;> norm_num
      have e : (fun u : ℤ ↦ if 0 ≤ (x.shift u) 0 then
          (boxRule (L + 1) m 0 0 (1 + c) c k).semi T low (x.shift u) else 0) =
          fun u : ℤ ↦ (boxRule (L + 1) m 0 0 (1 + c) c k).semi T
            (fun y : Front ↦ if 0 ≤ u ∧ (y 0 : ℝ) + 2 * u < T / 2 then (1 : ℝ) else 0) x := by
        funext u
        have h2 : (x.shift u) 0 = 2 * u := by
          rw [Front.shift_apply, hx, zero_add]
        by_cases hu : 0 ≤ u
        · have e1 : (fun y : Front ↦ low (y.shift u)) =
              fun y : Front ↦ if 0 ≤ u ∧ (y 0 : ℝ) + 2 * u < T / 2 then (1 : ℝ) else 0 := by
            funext y
            simp only [hlow]
            have e2 : (((y.shift u) 0 : ℤ) : ℝ) = (y 0 : ℝ) + 2 * u := by
              rw [Front.shift_apply]
              push_cast
              ring
            rw [e2]
            exact if_congr ⟨fun h ↦ ⟨hu, h⟩, fun h ↦ h.2⟩ rfl rfl
          rw [if_pos (by omega), semi_boxRule_shift, e1]
        · have e1 : (fun y : Front ↦ if 0 ≤ u ∧ (y 0 : ℝ) + 2 * u < T / 2 then (1 : ℝ) else 0) =
              fun _ ↦ 0 := funext fun y ↦ if_neg fun h ↦ hu h.1
          rw [if_neg (by omega), e1, semi_const]
      exact (congrArg (fun F ↦ HasSum F
        ((boxRule (L + 1) m 0 0 (1 + c) c k).semi T cnt x)) e).mpr h1
  -- `J` is minus this sum
  have hJ : boxJ (L + 1) 0 0 (grow (L + 1) m 0 0 c k) [(above 0, T)] (above (T / 2)) =
      -cornerMean (L + 1) 0 0 ((boxRule (L + 1) m 0 0 (1 + c) c k).semi T cnt) := by
    have e1 : above (T / 2) = fun y ↦ 1 + -1 * low y := by
      funext y
      simp only [hlow, above]
      by_cases h : T / 2 ≤ (y 0 : ℝ)
      · rw [if_pos h, if_neg (not_lt.2 h)]
        ring
      · rw [if_neg h, if_pos (not_le.1 h)]
        ring
    have e2 : ∀ h : Front, boxWeight (L + 1) 0 0 h *
        (above 0 h * (boxRule (L + 1) m 0 0 (1 + c) c k).semi T (above (T / 2)) h - isUp h) =
        -(boxWeight (L + 1) 0 0 h *
          (if 0 ≤ h 0 then (boxRule (L + 1) m 0 0 (1 + c) c k).semi T low h else 0)) := by
      intro h
      rw [e1, semi_affine tlow 1 (-1) T h, above, isUp]
      by_cases h0 : 0 ≤ h 0
      · have h1 : (0 : ℝ) ≤ (h 0 : ℝ) := by exact_mod_cast h0
        rw [if_pos h1, if_pos h0, if_pos h0]
        ring
      · have h1 : ¬ (0 : ℝ) ≤ (h 0 : ℝ) := fun h1 ↦ h0 (by exact_mod_cast h1)
        rw [if_neg h1, if_neg h0, if_neg h0]
        ring
    exact (tsum_congr e2).trans hS.neg.tsum_eq
  -- the mean of the count
  have line : ∀ (d : ℝ), cornerMean (L + 1) 0 0 ((boxRule (L + 1) m 0 0 (1 + c) c k).semi T
      fun y : Front ↦ d + 1 * (1 / 4 * |(y 0 : ℝ) - T / 2| + -(1 / 4) * (y 0 : ℝ))) =
      d + boxSize (L + 1) (grow (L + 1) m 0 0 c k) T / 4 - T / 8 := by
    intro d
    have t1 := tame_mul_left tdev (1 / 4)
    have t2 := tame_mul_left tX (-(1 / 4))
    have e : (boxRule (L + 1) m 0 0 (1 + c) c k).semi T
        (fun y : Front ↦ d + 1 * (1 / 4 * |(y 0 : ℝ) - T / 2| + -(1 / 4) * (y 0 : ℝ))) =
        fun x ↦ d + (1 / 4 * (boxRule (L + 1) m 0 0 (1 + c) c k).semi T
          (fun y : Front ↦ |(y 0 : ℝ) - T / 2|) x + -(1 / 4) *
            (boxRule (L + 1) m 0 0 (1 + c) c k).semi T (fun y : Front ↦ (y 0 : ℝ)) x) := by
      funext x
      rw [semi_affine (tame_add t1 t2) d 1 T x, semi_add_fun t1 t2, semi_mul_left, semi_mul_left,
        one_mul]
    have hm := flat_mean_height (L := L) (m := m) hA hc1 hc hk hT
    have hs : cornerMean (L + 1) 0 0 ((boxRule (L + 1) m 0 0 (1 + c) c k).semi T
        fun y : Front ↦ |(y 0 : ℝ) - T / 2|) = boxSize (L + 1) (grow (L + 1) m 0 0 c k) T := rfl
    rw [e, flat_add L (fun _ ↦ d) fun x ↦ 1 / 4 * (boxRule (L + 1) m 0 0 (1 + c) c k).semi T
          (fun y : Front ↦ |(y 0 : ℝ) - T / 2|) x + -(1 / 4) *
            (boxRule (L + 1) m 0 0 (1 + c) c k).semi T (fun y : Front ↦ (y 0 : ℝ)) x,
      flat_add L (fun x ↦ 1 / 4 * (boxRule (L + 1) m 0 0 (1 + c) c k).semi T
          (fun y : Front ↦ |(y 0 : ℝ) - T / 2|) x) fun x ↦ -(1 / 4) *
            (boxRule (L + 1) m 0 0 (1 + c) c k).semi T (fun y : Front ↦ (y 0 : ℝ)) x,
      flat_const, flat_mul_left, flat_mul_left, hm, hs]
    ring
  have tl : ∀ d : ℝ, (boxRule (L + 1) m 0 0 (1 + c) c k).Tame fun y : Front ↦
      d + 1 * (1 / 4 * |(y 0 : ℝ) - T / 2| + -(1 / 4) * (y 0 : ℝ)) := fun d ↦
    Tame.affine (tame_add (tame_mul_left tdev (1 / 4)) (tame_mul_left tX (-(1 / 4)))) d 1
  have lo := flat_mono (L := L) fun x _ ↦ semi_le_semi hR hT (tl (T / 8)) tcnt (fun y ↦ (cnt1 y).1) x
  have hi := flat_mono (L := L) fun x _ ↦
    semi_le_semi hR hT tcnt (tl (T / 8 + 1)) (fun y ↦ (cnt1 y).2) x
  have lo' := (line (T / 8)).symm.le.trans lo
  have hi' := hi.trans (line (T / 8 + 1)).le
  rw [hJ]
  constructor <;> linarith

end FiniteRangeExclusion.Growth
