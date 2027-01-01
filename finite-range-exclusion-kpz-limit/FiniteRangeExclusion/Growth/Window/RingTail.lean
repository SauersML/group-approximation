/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FiniteRangeExclusion.Growth.Rings.Rising
public import FiniteRangeExclusion.Growth.Window.FlowNear
public import FiniteRangeExclusion.Growth.Window.LineTests

/-!
# High starts, on a ring and in a box

Let `G` be a function of the heights with values in `[0, 1]` and `1 - G f ≤ B * exp (-f 0)`.  Up to a fixed
time the mean of `G` has the same property, with a larger constant that does not depend on the size:
on a ring (`exists_ring_tail`) and in a box (`exists_box_tail`).  So starts with a large height at `0`
count little in sums over all starts, uniformly in the size.

The reason is that the generator multiplies the function `exp (-h 0)` by a bounded factor at most.
Growth raises heights and makes it smaller, and only boundedly many windows contain the site `0`.
-/

@[expose] public section

set_option autoImplicit false

open Finset Matrix

namespace FiniteRangeExclusion.Growth.Window

open Sign (flow)

variable {N m : ℕ}

/-! ### The moves of the ring at the site `0` -/

/-- Growth raises heights. -/
theorem le_jumpPath_one (i : ZMod N) (h : RingHeight N) (j : ZMod N) :
    h.1 j ≤ (jumpPath i 1 h).1 j := by
  by_cases e : Allowed i 1 h ∧ Loops.IsHeight (Loops.hop i 1 h.1)
  · rw [jumpPath_pos e]
    change h.1 j ≤ Loops.hop i 1 h.1 j
    have e2 : ¬ ∃ k ∈ range (-(1 : ℤ)).toNat, j = i - (k : ZMod N) := by
      rintro ⟨k, hk, -⟩
      have h1 := mem_range.1 hk
      omega
    rw [Loops.hop_apply, if_neg e2, sub_zero]
    split_ifs <;> omega
  · have e1 : jumpPath i 1 h = h := dif_neg e
    rw [e1]

/-- The starts of the windows that contain the site `0`. -/
noncomputable def nearStarts (N m : ℕ) : Finset (ZMod N) :=
  (range (m + 1)).image fun r : ℕ ↦ (0 : ZMod N) - (r : ZMod N)

variable [NeZero N]

/-- A path put into any other window does not change the height at `0`. -/
theorem insertPath_zero {x : ZMod N} (hx : x ∉ nearStarts N m) (s : Steps m) (h : RingHeight N) :
    (insertPath x s h).1 0 = h.1 0 := by
  by_cases e : SameEnds (stepsAt m x h) s ∧ Loops.IsHeight (Loops.put x s h.1)
  · have e1 : insertPath x s h = ⟨Loops.put x s h.1, e.2⟩ := dif_pos e
    rw [e1]
    refine Loops.put_of_ge s h.1 (not_lt.1 fun hv ↦ hx ?_)
    exact mem_image.2 ⟨((0 : ZMod N) - x).val, mem_range.2 hv,
      (eq_sub_of_add_eq (Loops.add_val_sub x (0 : ZMod N))).symm⟩
  · have e1 : insertPath x s h = h := dif_neg e
    rw [e1]

theorem exp_neg_le {a b c : ℤ} (h : |b - a| ≤ c) :
    Real.exp (-(b : ℝ)) ≤ Real.exp (c : ℝ) * Real.exp (-(a : ℝ)) := by
  have h1 : ((|b - a| : ℤ) : ℝ) ≤ c := Int.cast_le.2 h
  rw [Int.cast_abs, Int.cast_sub] at h1
  rw [← Real.exp_add]
  exact Real.exp_le_exp.2 (by linarith [(abs_le.1 h1).1])

theorem meanMat_le_one (s t : Steps m) : meanMat m s t ≤ 1 := by
  rw [← (orderMove_mean m).row_sum s]
  exact single_le_sum (f := fun t ↦ meanMat m s t) (fun t _ ↦ (orderMove_mean m).nonneg s t)
    (mem_univ t)

/-- One move changes `exp (-h 0)` by a bounded factor at most. -/
theorem exp_move_le (k : ℝ)
    (e : (ZMod N × (Finsupp.single (1 : ℤ) (1 : ℝ)).support) ⊕ (ZMod N × Steps m × Steps m))
    (h : RingHeight N) :
    Real.exp (-((((meanRings N m k).move e h).1 0 : ℤ) : ℝ)) ≤
      Real.exp ((2 * (m + 1) : ℤ) : ℝ) * Real.exp (-((h.1 0 : ℤ) : ℝ)) := by
  rcases e with e | e
  · refine exp_neg_le ((abs_jumpPath_sub_le e.1 e.2.1 h 0).trans ?_)
    omega
  · exact exp_neg_le (abs_move_window_sub_le (k • (meanMat m - 1)) e h 0)

theorem tame_exp (k : ℝ) :
    (meanRings N m k).Tame fun h : RingHeight N ↦ Real.exp (-((h.1 0 : ℤ) : ℝ)) :=
  Rings.tame_of_move (Real.exp_pos ((2 * (m + 1) : ℤ) : ℝ)).le fun e h ↦ by
    rw [Real.abs_exp, Real.abs_exp]
    exact exp_move_le k e h

/-- The number of moves of windows that contain the site `0`. -/
theorem card_near_le : #{e : ZMod N × Steps m × Steps m | e.1 ∈ nearStarts N m} ≤
    (m + 1) * Fintype.card (Steps m × Steps m) := by
  have h1 : ({e : ZMod N × Steps m × Steps m | e.1 ∈ nearStarts N m} : Finset _) ⊆
      nearStarts N m ×ˢ (univ : Finset (Steps m × Steps m)) :=
    fun e he ↦ mem_product.2 ⟨(mem_filter.1 he).2, mem_univ _⟩
  refine (card_le_card h1).trans ?_
  rw [card_product, card_univ]
  refine Nat.mul_le_mul_right _ (card_image_le.trans ?_)
  rw [card_range]

/-- **The generator on `exp (-h 0)`**: the constant does not depend on the ring. -/
theorem gen_exp_le {k : ℝ} (hk : 0 ≤ k) (h : RingHeight N) :
    (meanRings N m k).gen (fun h : RingHeight N ↦ Real.exp (-((h.1 0 : ℤ) : ℝ))) h ≤
      ((m + 1) * Fintype.card (Steps m × Steps m) : ℕ) *
        (k * Real.exp ((2 * (m + 1) : ℤ) : ℝ)) * Real.exp (-((h.1 0 : ℤ) : ℝ)) := by
  obtain ⟨f, hf⟩ : ∃ f : RingHeight N → ℝ, ∀ h, f h = Real.exp (-((h.1 0 : ℤ) : ℝ)) :=
    ⟨_, fun _ ↦ rfl⟩
  have f0 : ∀ h, 0 ≤ f h := fun h ↦ by
    rw [hf]
    exact (Real.exp_pos _).le
  have e0 : (fun h : RingHeight N ↦ Real.exp (-((h.1 0 : ℤ) : ℝ))) = f := funext fun h ↦ (hf h).symm
  rw [e0, ← hf]
  have low : ∑ e : ZMod N × (Finsupp.single (1 : ℤ) (1 : ℝ)).support,
      Finsupp.single (1 : ℤ) (1 : ℝ) e.2.1 * (f (jumpPath e.1 e.2.1 h) - f h) ≤ 0 := by
    refine sum_nonpos fun e _ ↦ mul_nonpos_of_nonneg_of_nonpos (single_nonneg _) ?_
    have hv : (e.2.1 : ℤ) = 1 := mem_singleton.1 (Finsupp.support_single_subset e.2.2)
    rw [hv, hf, hf]
    have h2 : ((h.1 0 : ℤ) : ℝ) ≤ (((jumpPath e.1 1 h).1 0 : ℤ) : ℝ) :=
      Int.cast_le.2 (le_jumpPath_one e.1 h 0)
    exact sub_nonpos.2 (Real.exp_le_exp.2 (neg_le_neg h2))
  have high : ∑ e : ZMod N × Steps m × Steps m, (windowRings N (k • (meanMat m - 1))).rate e *
      (f ((windowRings N (k • (meanMat m - 1))).move e h) - f h) ≤
        ((m + 1) * Fintype.card (Steps m × Steps m) : ℕ) *
          (k * (Real.exp ((2 * (m + 1) : ℤ) : ℝ) * f h)) := by
    refine sum_le_of_card (fun e ↦ e.1 ∈ nearStarts N m)
      (mul_nonneg hk (mul_nonneg (Real.exp_pos _).le (f0 h))) card_near_le (fun e _ ↦ ?_) fun e he ↦ ?_
    · have r0 : 0 ≤ (windowRings N (k • (meanMat m - 1))).rate e :=
        meanRings_nonneg (N := N) (m := m) hk (Sum.inr e)
      have r1 : (windowRings N (k • (meanMat m - 1))).rate e ≤ k := by
        change (if e.2.1 = e.2.2 then 0 else (k • (meanMat m - 1)) e.2.1 e.2.2) ≤ k
        split_ifs with hs
        · exact hk
        · rw [Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply_ne hs, sub_zero, smul_eq_mul]
          exact mul_le_of_le_one_right hk (meanMat_le_one _ _)
      have r2 : f ((windowRings N (k • (meanMat m - 1))).move e h) ≤
          Real.exp ((2 * (m + 1) : ℤ) : ℝ) * f h := by
        rw [hf, hf]
        exact exp_neg_le (abs_move_window_sub_le _ e h 0)
      refine (mul_le_mul_of_nonneg_left ((sub_le_self _ (f0 h)).trans r2) r0).trans ?_
      exact mul_le_mul_of_nonneg_right r1 (mul_nonneg (Real.exp_pos _).le (f0 h))
    · have r3 : ((windowRings N (k • (meanMat m - 1))).move e h).1 0 = h.1 0 := by
        by_cases e1 : stepsAt m e.1 h = e.2.1
        · have e2 : (windowRings N (k • (meanMat m - 1))).move e h = insertPath e.1 e.2.2 h := if_pos e1
          rw [e2]
          exact insertPath_zero he _ _
        · have e2 : (windowRings N (k • (meanMat m - 1))).move e h = h := if_neg e1
          rw [e2]
      rw [hf, hf, r3, sub_self, mul_zero]
  have total : (meanRings N m k).gen f h =
      ∑ e : ZMod N × (Finsupp.single (1 : ℤ) (1 : ℝ)).support,
        Finsupp.single (1 : ℤ) (1 : ℝ) e.2.1 * (f (jumpPath e.1 e.2.1 h) - f h) +
      ∑ e : ZMod N × Steps m × Steps m, (windowRings N (k • (meanMat m - 1))).rate e *
        (f ((windowRings N (k • (meanMat m - 1))).move e h) - f h) :=
    ((meanRings N m k).gen_apply f h).trans (Fintype.sum_sum_type _)
  rw [total]
  refine (add_le_add low high).trans (le_of_eq ?_)
  ring

/-- **High starts on a ring**, uniformly in the ring, up to a fixed time. -/
theorem exists_ring_tail (m : ℕ) {k : ℝ} (hk : 0 ≤ k) (T : ℝ) {B : ℝ} (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ) [NeZero N], m + 1 < N → 2 < N → ∀ G : Front → ℝ, (∀ f, |G f| ≤ 1) →
      (∀ f, 1 - G f ≤ B * Real.exp (-((f 0 : ℤ) : ℝ))) → ∀ t, 0 ≤ t → t ≤ T → ∀ h : RingHeight N,
        1 - flow (grow N + k • total N (meanMat m - 1)) t (fun h ↦ G (unroll h)) h ≤
          C * Real.exp (-((h.1 0 : ℤ) : ℝ)) := by
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = ((m + 1) * Fintype.card (Steps m × Steps m) : ℕ) *
    (k * Real.exp ((2 * (m + 1) : ℤ) : ℝ)) := ⟨_, rfl⟩
  have hA0 : 0 ≤ A := by
    rw [hA]
    positivity
  refine ⟨B * Real.exp (A * T), by positivity, fun N _ hN hN' G hG1 hG t ht htT h ↦ ?_⟩
  have tG : (meanRings N m k).Tame fun h ↦ G (unroll h) := Rings.tame_of_bounded fun h ↦ hG1 (unroll h)
  have tE := tame_exp (N := N) (m := m) k
  have R0 := meanRings_nonneg (N := N) (m := m) hk
  have h1 := Rings.semi_le_semi R0 ht (tG.affine 1 (-1)) (tE.affine 0 B) (fun h ↦ by
    have h2 := hG (unroll h)
    rw [unroll_zero] at h2
    linarith) h
  rw [Rings.semi_affine tG, Rings.semi_affine tE] at h1
  have h3 := Rings.semi_le_exp_mul R0 tE hA0 (fun h ↦ by
    rw [hA]
    exact gen_exp_le hk h) ht h
  have h4 : Real.exp (A * t) ≤ Real.exp (A * T) :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left htT hA0)
  have h5 := mul_le_mul_of_nonneg_left
    (h3.trans (mul_le_mul_of_nonneg_right h4 (Real.exp_pos (-((h.1 0 : ℤ) : ℝ))).le)) hB
  rw [← gen_meanRings hN hN', Sign.flow_gen tG]
  linarith

/-! ### The box -/

/-- The functions in `LocalClimb` are close to `0` for low heights at `0` and close to `1` for large ones. -/
theorem LocalClimb.rising {S : Finset ℤ} {D : ℕ} {F : Front → ℝ} (hF : LocalClimb S D F) :
    Rising (Real.exp D) F where
  mono := hF.mono
  nonneg := hF.nonneg
  le_one := hF.le_one
  low f := by
    by_cases h : f 0 < -(D : ℤ)
    · rw [hF.low f h]
      positivity
    · have h1 : ((-(D : ℤ) : ℤ) : ℝ) ≤ ((f 0 : ℤ) : ℝ) := Int.cast_le.2 (not_lt.1 h)
      rw [Int.cast_neg, Int.cast_natCast] at h1
      rw [← Real.exp_add]
      exact (hF.le_one f).trans (Real.one_le_exp (by linarith))
  high f := by
    by_cases h : (D : ℤ) < f 0
    · rw [hF.high f h, sub_self]
      positivity
    · have h1 : ((f 0 : ℤ) : ℝ) ≤ (((D : ℕ) : ℤ) : ℝ) := Int.cast_le.2 (not_lt.1 h)
      rw [Int.cast_natCast] at h1
      rw [← Real.exp_add]
      exact (sub_le_self _ (hF.nonneg f)).trans (Real.one_le_exp (by linarith))

/-- **High starts in a box**, uniformly in the box, up to a fixed time. -/
theorem exists_box_tail (m : ℕ) {k : ℝ} (hk : 0 ≤ k) (T : ℝ) (D : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ) (S : Finset ℤ) (G : Front → ℝ), LocalClimb S D G → ∀ t, 0 ≤ t → t ≤ T →
      ∀ f : Front, 1 - (boxRule N m 0 0 1 0 k).semi t G f ≤ C * Real.exp (-((f 0 : ℤ) : ℝ)) := by
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = (6 + m) * (1 + k) * Real.exp (2 * m + 2) := ⟨_, rfl⟩
  have hA0 : 0 ≤ A := by
    rw [hA]
    positivity
  refine ⟨|Real.exp D| * Real.exp (A * T), by positivity, fun N S G hG t ht htT f ↦ ?_⟩
  have h1 := (hG.rising.semi (N := N) (m := m) (a := 0) (b := 0) (p := 1) (q := 0) (k := k) (r := 1 + k)
    zero_le_one (by linarith) le_rfl (by linarith) hk (by linarith) ht).high f
  rw [← hA] at h1
  refine h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _))
    (Real.exp_pos _).le)
  exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left htT hA0)

end FiniteRangeExclusion.Growth.Window
