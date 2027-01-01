/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FiniteRangeExclusion.Growth.Loops.Statement
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Laws on the integers with mean zero, and loops

A nonnegative law of finite range with mean zero is a combination, with nonnegative weights, of laws
on two points `u > 0 > -w` with mean zero, and each of these is a loop through different places.

The weight of the pair `(u, w)` is `gcd u w * q u * q (-w) / D`, where `D` is the mean of the positive
part of `q`.  With `u = g a`, `w = g b` and `g` the greatest common divisor, the loop is `g` times the
walk `k ↦ k a` modulo `a + b`: adding `a` modulo `a + b` is `+a` or `-b`.

The decomposition of mean-zero laws into loops is due to L. Xu and S. R. S. Varadhan.
-/

@[expose] public section

set_option autoImplicit false

open Finset

namespace FiniteRangeExclusion.Growth.Loops

/-! ### The two halves of a law -/

theorem sum_single_pos (f : ℤ → ℝ) (r : ℕ) (hf : ∀ v, f v ≠ 0 → v.natAbs ≤ r) (v : ℤ) :
    (∑ u ∈ Icc 1 r, Finsupp.single (u : ℤ) (f u)) v = if 0 < v then f v else 0 := by
  rw [Finsupp.finsetSum_apply]
  simp only [Finsupp.single_apply]
  by_cases hv : 0 < v
  · rw [if_pos hv]
    obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hv.le
    rw [sum_eq_single n]
    · exact if_pos rfl
    · intro b _ hb
      exact if_neg (by omega)
    · intro h
      rw [if_pos rfl]
      by_contra hne
      have h1 := hf _ hne
      exact h (mem_Icc.2 ⟨by omega, by omega⟩)
  · rw [if_neg hv]
    refine sum_eq_zero fun u hu ↦ if_neg ?_
    have h1 := (mem_Icc.1 hu).1
    omega

theorem sum_single_neg (f : ℤ → ℝ) (r : ℕ) (hf : ∀ v, f v ≠ 0 → v.natAbs ≤ r) (v : ℤ) :
    (∑ w ∈ Icc 1 r, Finsupp.single (-(w : ℤ)) (f (-(w : ℤ)))) v = if v < 0 then f v else 0 := by
  rw [Finsupp.finsetSum_apply]
  simp only [Finsupp.single_apply]
  by_cases hv : v < 0
  · rw [if_pos hv]
    obtain ⟨n, rfl⟩ : ∃ n : ℕ, v = -(n : ℤ) := ⟨v.natAbs, by omega⟩
    rw [sum_eq_single n]
    · exact if_pos rfl
    · intro b _ hb
      exact if_neg (by omega)
    · intro h
      rw [if_pos rfl]
      by_contra hne
      have h1 := hf _ hne
      exact h (mem_Icc.2 ⟨by omega, by omega⟩)
  · rw [if_neg hv]
    refine sum_eq_zero fun u hu ↦ if_neg ?_
    have h1 := (mem_Icc.1 hu).1
    omega

/-- A law is its value at `0`, its positive half and its negative half. -/
theorem law_split (q : ℤ →₀ ℝ) (r : ℕ) (hr : ∀ v, q v ≠ 0 → v.natAbs ≤ r) :
    q = Finsupp.single 0 (q 0) + (∑ u ∈ Icc 1 r, Finsupp.single (u : ℤ) (q u) +
      ∑ w ∈ Icc 1 r, Finsupp.single (-(w : ℤ)) (q (-(w : ℤ)))) := by
  ext v
  rw [Finsupp.add_apply, Finsupp.add_apply, sum_single_pos q r hr, sum_single_neg q r hr,
    Finsupp.single_apply]
  by_cases h0 : v = (0 : ℤ)
  · subst h0
    simp
  · rw [if_neg h0]
    by_cases h1 : 0 < v
    · rw [if_pos h1, if_neg (show ¬ v < 0 by omega), zero_add, add_zero]
    · rw [if_neg h1, if_pos (show v < 0 by omega), zero_add, zero_add]

/-- A law has finite range. -/
theorem exists_range (q : ℤ →₀ ℝ) : ∃ r : ℕ, ∀ v, q v ≠ 0 → v.natAbs ≤ r :=
  ⟨q.support.sup Int.natAbs, fun _ hv ↦
    le_sup (f := Int.natAbs) (Finsupp.mem_support_iff.2 hv)⟩

/-- Sums over a law, written with its two halves. -/
theorem sum_smul_split {M : Type*} [AddCommGroup M] [Module ℝ M] (q : ℤ →₀ ℝ) (r : ℕ)
    (hr : ∀ v, q v ≠ 0 → v.natAbs ≤ r) (A : ℤ → M) :
    Finsupp.linearCombination ℝ A q = q 0 • A 0 + (∑ u ∈ Icc 1 r, q u • A u +
      ∑ w ∈ Icc 1 r, q (-(w : ℤ)) • A (-(w : ℤ))) := by
  refine (congrArg (Finsupp.linearCombination ℝ A) (law_split q r hr)).trans ?_
  simp only [map_add, map_sum, Finsupp.linearCombination_single]

/-- The drift is linear in the law. -/
theorem drift_eq (q : ℤ →₀ ℝ) :
    drift q = Finsupp.linearCombination ℝ (fun v : ℤ ↦ (v : ℝ)) q := by
  rw [Finsupp.linearCombination_apply]
  rfl

/-! ### Two-point laws -/

theorem gcd_mul_div_left (u w : ℕ) : u.gcd w * (u / u.gcd w) = u :=
  Nat.mul_div_cancel' (Nat.gcd_dvd_left u w)

theorem gcd_mul_div_right (u w : ℕ) : u.gcd w * (w / u.gcd w) = w :=
  Nat.mul_div_cancel' (Nat.gcd_dvd_right u w)

theorem twoPointLaws : Statement.TwoPointLaws := by
  intro q hq hm
  obtain ⟨r, hr⟩ := exists_range q
  obtain ⟨D, hD⟩ : ∃ D : ℝ, ∑ u ∈ Icc 1 r, q (u : ℤ) * (u : ℝ) = D := ⟨_, rfl⟩
  have hD' : ∑ w ∈ Icc 1 r, q (-(w : ℤ)) * (w : ℝ) = D := by
    have h := sum_smul_split q r hr fun v : ℤ ↦ (v : ℝ)
    rw [← drift_eq, hm] at h
    simp only [smul_eq_mul, Int.cast_zero, mul_zero, zero_add, Int.cast_neg, Int.cast_natCast,
      mul_neg, sum_neg_distrib] at h
    rw [hD] at h
    linarith
  have hz : D = 0 → ∀ u ∈ Icc 1 r, q (u : ℤ) = 0 := by
    intro h u hu
    have h1 : q (u : ℤ) * (u : ℝ) ≤ 0 := by
      rw [← h, ← hD]
      exact single_le_sum (f := fun u : ℕ ↦ q (u : ℤ) * (u : ℝ))
        (fun v _ ↦ mul_nonneg (hq _) (Nat.cast_nonneg v)) hu
    have h2 : (0 : ℝ) < u := Nat.cast_pos.2 (mem_Icc.1 hu).1
    have h3 : q (u : ℤ) ≤ 0 := by
      by_contra h4
      exact absurd h1 (not_le.2 (mul_pos (not_le.1 h4) h2))
    exact le_antisymm h3 (hq _)
  have hz' : D = 0 → ∀ w ∈ Icc 1 r, q (-(w : ℤ)) = 0 := by
    intro h u hu
    have h1 : q (-(u : ℤ)) * (u : ℝ) ≤ 0 := by
      rw [← h, ← hD']
      exact single_le_sum (f := fun u : ℕ ↦ q (-(u : ℤ)) * (u : ℝ))
        (fun v _ ↦ mul_nonneg (hq _) (Nat.cast_nonneg v)) hu
    have h2 : (0 : ℝ) < u := Nat.cast_pos.2 (mem_Icc.1 hu).1
    have h3 : q (-(u : ℤ)) ≤ 0 := by
      by_contra h4
      exact absurd h1 (not_le.2 (mul_pos (not_le.1 h4) h2))
    exact le_antisymm h3 (hq _)
  have hD0 : 0 ≤ D := by
    rw [← hD]
    exact sum_nonneg fun v _ ↦ mul_nonneg (hq _) (Nat.cast_nonneg v)
  obtain ⟨c, hc⟩ : ∃ c : ℕ → ℕ → ℝ, ∀ u w,
      c u w = (u.gcd w : ℝ) * (q (u : ℤ) * q (-(w : ℤ))) / D := ⟨_, fun _ _ ↦ rfl⟩
  have key : ∀ u ∈ Icc 1 r, ∑ w ∈ Icc 1 r, c u w * ((w / u.gcd w : ℕ) : ℝ) = q (u : ℤ) := by
    intro u hu
    have e : ∀ w ∈ Icc 1 r, c u w * ((w / u.gcd w : ℕ) : ℝ) =
        q (u : ℤ) / D * (q (-(w : ℤ)) * (w : ℝ)) := by
      intro w _
      have h1 : (u.gcd w : ℝ) * ((w / u.gcd w : ℕ) : ℝ) = (w : ℝ) := by
        rw [← Nat.cast_mul, gcd_mul_div_right]
      calc c u w * ((w / u.gcd w : ℕ) : ℝ)
          = q (u : ℤ) / D * (q (-(w : ℤ)) * ((u.gcd w : ℝ) * ((w / u.gcd w : ℕ) : ℝ))) := by
            rw [hc]
            ring
        _ = q (u : ℤ) / D * (q (-(w : ℤ)) * (w : ℝ)) := by rw [h1]
    rw [sum_congr rfl e, ← mul_sum, hD']
    by_cases h : D = 0
    · rw [hz h u hu, zero_div, zero_mul]
    · exact div_mul_cancel₀ _ h
  have key' : ∀ w ∈ Icc 1 r, ∑ u ∈ Icc 1 r, c u w * ((u / u.gcd w : ℕ) : ℝ) = q (-(w : ℤ)) := by
    intro w hw
    have e : ∀ u ∈ Icc 1 r, c u w * ((u / u.gcd w : ℕ) : ℝ) =
        q (-(w : ℤ)) / D * (q (u : ℤ) * (u : ℝ)) := by
      intro u _
      have h1 : (u.gcd w : ℝ) * ((u / u.gcd w : ℕ) : ℝ) = (u : ℝ) := by
        rw [← Nat.cast_mul, gcd_mul_div_left]
      calc c u w * ((u / u.gcd w : ℕ) : ℝ)
          = q (-(w : ℤ)) / D * (q (u : ℤ) * ((u.gcd w : ℝ) * ((u / u.gcd w : ℕ) : ℝ))) := by
            rw [hc]
            ring
        _ = q (-(w : ℤ)) / D * (q (u : ℤ) * (u : ℝ)) := by rw [h1]
    rw [sum_congr rfl e, ← mul_sum, hD]
    by_cases h : D = 0
    · rw [hz' h w hw, zero_div, zero_mul]
    · exact div_mul_cancel₀ _ h
  refine ⟨r, c, fun u w ↦ ?_, ?_⟩
  · rw [hc]
    exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (hq _) (hq _))) hD0
  have h1 : ∀ u ∈ Icc 1 r, Finsupp.single (u : ℤ) (q (u : ℤ)) =
      ∑ w ∈ Icc 1 r, Finsupp.single (u : ℤ) (c u w * ((w / u.gcd w : ℕ) : ℝ)) := by
    intro u hu
    rw [← Finsupp.single_finsetSum, key u hu]
  have h2 : ∀ w ∈ Icc 1 r, Finsupp.single (-(w : ℤ)) (q (-(w : ℤ))) =
      ∑ u ∈ Icc 1 r, Finsupp.single (-(w : ℤ)) (c u w * ((u / u.gcd w : ℕ) : ℝ)) := by
    intro w hw
    rw [← Finsupp.single_finsetSum, key' w hw]
  refine (law_split q r hr).trans ?_
  rw [sum_congr rfl h1, (sum_congr rfl h2).trans sum_comm, ← sum_add_distrib]
  refine congrArg (fun z ↦ Finsupp.single (0 : ℤ) (q 0) + z) (sum_congr rfl fun u _ ↦ ?_)
  rw [← sum_add_distrib]
  refine sum_congr rfl fun w _ ↦ ?_
  rw [twoPoint, smul_add, Finsupp.smul_single, Finsupp.smul_single, smul_eq_mul, smul_eq_mul]

/-- Sums over a law with mean zero, written with its two-point laws. -/
theorem sum_smul_twoPoint {M : Type*} [AddCommGroup M] [Module ℝ M] {q : ℤ →₀ ℝ} {r : ℕ}
    {c : ℕ → ℕ → ℝ}
    (h : q = Finsupp.single 0 (q 0) + ∑ u ∈ Icc 1 r, ∑ w ∈ Icc 1 r, c u w • twoPoint u w)
    (A : ℤ → M) :
    Finsupp.linearCombination ℝ A q = q 0 • A 0 + ∑ u ∈ Icc 1 r, ∑ w ∈ Icc 1 r,
      c u w • (((w / u.gcd w : ℕ) : ℝ) • A u + ((u / u.gcd w : ℕ) : ℝ) • A (-(w : ℤ))) := by
  refine (congrArg (Finsupp.linearCombination ℝ A) h).trans ?_
  simp only [map_add, map_sum, map_smul, twoPoint, Finsupp.linearCombination_single]

/-! ### Loops -/

/-- Adding `a` modulo `a + b` is `+a` or `-b`. -/
theorem add_mod_step (a b m : ℕ) (ha : 0 < a) (hb : 0 < b) :
    (m + a) % (a + b) = if m % (a + b) < b then m % (a + b) + a else m % (a + b) - b := by
  rw [← Nat.mod_add_mod m (a + b) a]
  have h1 : m % (a + b) < a + b := Nat.mod_lt _ (by omega)
  generalize m % (a + b) = z at h1 ⊢
  by_cases h : z < b
  · rw [if_pos h]
    exact Nat.mod_eq_of_lt (by omega)
  · rw [if_neg h, show z + a = (z - b) + (a + b) by omega, Nat.add_mod_right]
    exact Nat.mod_eq_of_lt (by omega)

variable {u w : ℕ}

theorem gcd_pos (hu : 0 < u) : 0 < u.gcd w :=
  Nat.gcd_pos_of_pos_left w hu

theorem div_gcd_pos_left (hu : 0 < u) : 0 < u / u.gcd w := by
  refine Nat.pos_of_ne_zero fun h ↦ ?_
  have h1 := gcd_mul_div_left u w
  rw [h, mul_zero] at h1
  omega

theorem div_gcd_pos_right (hw : 0 < w) : 0 < w / u.gcd w := by
  refine Nat.pos_of_ne_zero fun h ↦ ?_
  have h1 := gcd_mul_div_right u w
  rw [h, mul_zero] at h1
  omega

/-- The next step of the loop. -/
theorem loopPos_succ (hu : 0 < u) (hw : 0 < w) (k : ℕ) :
    (k * (u / u.gcd w) % loopLen u w < w / u.gcd w ∧ loopPos u w (k + 1) = loopPos u w k + u) ∨
      (¬ k * (u / u.gcd w) % loopLen u w < w / u.gcd w ∧
        loopPos u w (k + 1) + w = loopPos u w k) := by
  have hA := gcd_mul_div_left u w
  have hB := gcd_mul_div_right u w
  have hs := add_mod_step (u / u.gcd w) (w / u.gcd w) (k * (u / u.gcd w)) (div_gcd_pos_left hu)
    (div_gcd_pos_right hw)
  have e : (k + 1) * (u / u.gcd w) = k * (u / u.gcd w) + u / u.gcd w := by ring
  have h0 : loopPos u w (k + 1) = u.gcd w * (if k * (u / u.gcd w) % loopLen u w < w / u.gcd w then
      k * (u / u.gcd w) % loopLen u w + u / u.gcd w
      else k * (u / u.gcd w) % loopLen u w - w / u.gcd w) := by
    unfold loopPos
    rw [e]
    exact congrArg (u.gcd w * ·) hs
  have h1 : loopPos u w k = u.gcd w * (k * (u / u.gcd w) % loopLen u w) := rfl
  by_cases h : k * (u / u.gcd w) % loopLen u w < w / u.gcd w
  · refine Or.inl ⟨h, ?_⟩
    rw [h0, if_pos h, h1, mul_add, hA]
  · refine Or.inr ⟨h, ?_⟩
    rw [h0, if_neg h, h1]
    have h2 := not_lt.1 h
    generalize k * (u / u.gcd w) % loopLen u w = z at h2 ⊢
    calc u.gcd w * (z - w / u.gcd w) + w
        = u.gcd w * (z - w / u.gcd w) + u.gcd w * (w / u.gcd w) := by rw [hB]
      _ = u.gcd w * (z - w / u.gcd w + w / u.gcd w) := (mul_add _ _ _).symm
      _ = u.gcd w * z := by rw [Nat.sub_add_cancel h2]

theorem loopPos_zero (u w : ℕ) : loopPos u w 0 = 0 := by
  unfold loopPos
  rw [zero_mul, Nat.zero_mod, mul_zero]

theorem loopPos_loopLen (u w : ℕ) : loopPos u w (loopLen u w) = 0 := by
  unfold loopPos
  rw [Nat.mul_mod_right, mul_zero]

theorem loopLen_pos (hu : 0 < u) : 0 < loopLen u w :=
  Nat.add_pos_left (div_gcd_pos_left hu) _

theorem loopPos_lt (hu : 0 < u) (k : ℕ) : loopPos u w k < u + w := by
  calc loopPos u w k < u.gcd w * loopLen u w :=
        mul_lt_mul_of_pos_left (Nat.mod_lt _ (loopLen_pos hu)) (gcd_pos hu)
    _ = u + w := by
        unfold loopLen
        rw [mul_add, gcd_mul_div_left, gcd_mul_div_right]

/-- The remainders of the multiples of `u / g` are different in one round. -/
theorem residue_injOn (hu : 0 < u) :
    Set.InjOn (fun k ↦ k * (u / u.gcd w) % loopLen u w) (Set.Iio (loopLen u w)) := by
  intro k hk l hl h
  have h1 : Nat.gcd (loopLen u w) (u / u.gcd w) = 1 :=
    Nat.coprime_self_add_left.2 (Nat.coprime_div_gcd_div_gcd (gcd_pos hu)).symm
  have h2 : k ≡ l [MOD loopLen u w] := Nat.ModEq.cancel_right_of_coprime h1 h
  exact Nat.ModEq.eq_of_lt_of_lt h2 hk hl

theorem loopPos_injOn (hu : 0 < u) :
    Set.InjOn (loopPos u w) (Set.Iio (loopLen u w)) := by
  intro k hk l hl h
  exact residue_injOn hu hk hl (Nat.eq_of_mul_eq_mul_left (gcd_pos hu) h)

/-- One round of the loop has `w / g` steps `+u` and `u / g` steps `-w`. -/
theorem sum_loop {M : Type*} [AddCommMonoid M] (hu : 0 < u) (hw : 0 < w) (f : ℤ → M) :
    ∑ k ∈ range (loopLen u w), f ((loopPos u w (k + 1) : ℤ) - (loopPos u w k : ℤ)) =
      (w / u.gcd w) • f u + (u / u.gcd w) • f (-(w : ℤ)) := by
  have hinj : Set.InjOn (fun k ↦ k * (u / u.gcd w) % loopLen u w)
      (range (loopLen u w) : Set ℕ) := by
    rw [coe_range]
    exact residue_injOn hu
  have himg : (range (loopLen u w)).image (fun k ↦ k * (u / u.gcd w) % loopLen u w) =
      range (loopLen u w) := by
    refine eq_of_subset_of_card_le (image_subset_iff.2 fun k _ ↦ ?_)
      (card_image_of_injOn hinj).ge
    exact mem_range.2 (Nat.mod_lt _ (loopLen_pos hu))
  have h1 : ∀ k ∈ range (loopLen u w), f ((loopPos u w (k + 1) : ℤ) - (loopPos u w k : ℤ)) =
      if k * (u / u.gcd w) % loopLen u w < w / u.gcd w then f u else f (-(w : ℤ)) := by
    intro k _
    rcases loopPos_succ hu hw k with ⟨h, h'⟩ | ⟨h, h'⟩
    · have e : (loopPos u w (k + 1) : ℤ) - (loopPos u w k : ℤ) = u := by omega
      rw [e, if_pos h]
    · have e : (loopPos u w (k + 1) : ℤ) - (loopPos u w k : ℤ) = -(w : ℤ) := by omega
      rw [e, if_neg h]
  have h2 : ∑ k ∈ range (loopLen u w),
      (if k * (u / u.gcd w) % loopLen u w < w / u.gcd w then f u else f (-(w : ℤ))) =
      ∑ z ∈ range (loopLen u w), if z < w / u.gcd w then f u else f (-(w : ℤ)) := by
    have h3 := sum_image (f := fun z ↦ if z < w / u.gcd w then f u else f (-(w : ℤ))) hinj
    rw [himg] at h3
    exact h3.symm
  have h4 : ∀ z ∈ range (w / u.gcd w),
      (if z < w / u.gcd w then f u else f (-(w : ℤ))) = f u :=
    fun z hz ↦ if_pos (mem_range.1 hz)
  have h5 : ∀ z ∈ range (u / u.gcd w),
      (if w / u.gcd w + z < w / u.gcd w then f u else f (-(w : ℤ))) = f (-(w : ℤ)) :=
    fun z _ ↦ if_neg (by omega)
  rw [sum_congr rfl h1, h2, show loopLen u w = w / u.gcd w + u / u.gcd w from add_comm _ _,
    sum_range_add, sum_congr rfl h4, sum_congr rfl h5, sum_const, sum_const, card_range, card_range]

theorem loopOfPlaces : Statement.LoopOfPlaces := by
  intro u w hu hw
  refine ⟨loopPos_zero u w, loopPos_loopLen u w, loopPos_injOn hu, loopPos_lt hu, fun k ↦ ?_, ?_, ?_⟩
  · rcases loopPos_succ hu hw k with h | h
    · exact Or.inl h.2
    · exact Or.inr h.2
  · calc #{k ∈ range (loopLen u w) | loopPos u w (k + 1) = loopPos u w k + u}
        = ∑ k ∈ range (loopLen u w),
            if (loopPos u w (k + 1) : ℤ) - (loopPos u w k : ℤ) = u then 1 else 0 := by
          rw [card_filter]
          refine sum_congr rfl fun k _ ↦ if_congr ?_ rfl rfl
          constructor <;> intro h <;> omega
      _ = (w / u.gcd w) • (if (u : ℤ) = u then 1 else 0) +
            (u / u.gcd w) • (if -(w : ℤ) = u then 1 else 0) :=
          sum_loop hu hw fun v : ℤ ↦ if v = u then (1 : ℕ) else 0
      _ = w / u.gcd w := by
          rw [if_pos rfl, if_neg (show ¬ -(w : ℤ) = u by omega), smul_eq_mul, mul_one, smul_zero,
            add_zero]
  · calc #{k ∈ range (loopLen u w) | loopPos u w (k + 1) + w = loopPos u w k}
        = ∑ k ∈ range (loopLen u w),
            if (loopPos u w (k + 1) : ℤ) - (loopPos u w k : ℤ) = -(w : ℤ) then 1 else 0 := by
          rw [card_filter]
          refine sum_congr rfl fun k _ ↦ if_congr ?_ rfl rfl
          constructor <;> intro h <;> omega
      _ = (w / u.gcd w) • (if (u : ℤ) = -(w : ℤ) then 1 else 0) +
            (u / u.gcd w) • (if -(w : ℤ) = -(w : ℤ) then 1 else 0) :=
          sum_loop hu hw fun v : ℤ ↦ if v = -(w : ℤ) then (1 : ℕ) else 0
      _ = u / u.gcd w := by
          rw [if_neg (show ¬ (u : ℤ) = -(w : ℤ) by omega), if_pos rfl, smul_zero, zero_add,
            smul_eq_mul, mul_one]

end FiniteRangeExclusion.Growth.Loops
