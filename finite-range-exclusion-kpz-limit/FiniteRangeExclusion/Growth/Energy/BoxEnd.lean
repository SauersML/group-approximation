/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import FiniteRangeExclusion.Growth.Corner.BoxStatement
public import FiniteRangeExclusion.Growth.Energy.BoxStatement
public import FiniteRangeExclusion.Growth.Energy.BoxRule

/-!
# What the energy costs in equilibrium

`flat_end_values` is the statement `FlatEndValues` of the frame.  Let `G` be a test function of the
heights at the sites in `A`, of width `K`, centred at the height `T / 2`.  After the time `T` its
variance is at most `1 + K + ∑ √|x| + boxSize`, the last term being the mean size of the fluctuations
of the same rule (`end_le`).  The three parts come from `costFlat`: the width, the displacement at the
site `0`, and the differences of the heights in `A`, whose mean does not change in time.

For the backward function the centres are exchanged, and the displacement of the reversed rule has
the same mean size as that of the rule itself (`reversal`).
-/

@[expose] public section

set_option autoImplicit false

open Finset
open scoped ENNReal

namespace FiniteRangeExclusion.Growth

variable {N m : ℕ} {a b p q k : ℝ}

/-! ### Means over the starts with height `0` -/

theorem start_iff (h : Front) : (h 0 = 0 ∨ h 0 = 1) ↔ h 0 = 0 := by
  constructor
  · rintro (e | e)
    · exact e
    · have h1 := Int.even_iff.1 h.2.1
      omega
  · exact Or.inl

theorem summable_starts (N : ℕ) (a b : ℝ) (f : Front → ℝ) :
    Summable fun h : Front ↦ if h 0 = 0 then boxWeight N a b h * f h else 0 := by
  refine summable_of_ne_finset_zero (s := (finite_starts N).toFinset) fun h hh ↦ ?_
  by_cases h0 : h 0 = 0
  · have h1 : ¬ Tidy N h := fun h1 ↦ hh ((finite_starts N).mem_toFinset.2 ⟨h1, h0⟩)
    rw [if_pos h0, Front.boxWeight_of_not_tidy h1, zero_mul]
  · exact if_neg h0

theorem cornerMean_nonneg {f : Front → ℝ} (hf : ∀ h, 0 ≤ f h) : 0 ≤ cornerMean N a b f := by
  refine tsum_nonneg fun h ↦ ?_
  split_ifs
  · exact mul_nonneg (Front.boxWeight_nonneg N a b h) (hf h)
  · exact le_rfl

theorem cornerMean_sum (N : ℕ) (a b : ℝ) (A : Finset ℤ) (f : ℤ → Front → ℝ) :
    cornerMean N a b (fun h ↦ ∑ x ∈ A, f x h) = ∑ x ∈ A, cornerMean N a b (f x) := by
  unfold cornerMean
  rw [← Summable.tsum_finsetSum fun x _ ↦ summable_starts N a b (f x)]
  refine tsum_congr fun h ↦ ?_
  by_cases h0 : h 0 = 0
  · simp only [if_pos h0, mul_sum]
  · simp only [if_neg h0, sum_const_zero]

theorem startMean_box {f : Front → ℝ} (hf : ∀ h, 0 ≤ f h) :
    Energy.startMean (boxWeight N a b) (fun h ↦ h 0) f = ENNReal.ofReal (cornerMean N a b f) := by
  have h1 : ∀ h : Front, 0 ≤ if h 0 = 0 then boxWeight N a b h * f h else 0 := fun h ↦ by
    split_ifs
    · exact mul_nonneg (Front.boxWeight_nonneg N a b h) (hf h)
    · exact le_rfl
  unfold Energy.startMean cornerMean
  rw [ENNReal.ofReal_tsum_of_nonneg h1 (summable_starts N a b f)]
  refine tsum_congr fun h ↦ ?_
  by_cases h0 : h 0 = 0
  · rw [if_pos (Or.inl h0), if_pos h0]
  · rw [if_neg fun e ↦ h0 ((start_iff h).1 e), if_neg h0, ENNReal.ofReal_zero]

/-- The mean over the starts and the rings of a function that depends on the end only, if the start
has the height `0`. -/
theorem pathMean_box {I : Type*} [Fintype I] {R : Rings Front I} (hR : R.Nonneg) {T : ℝ}
    (hT : 0 ≤ T) {f : Front → ℝ} (hf : R.Tame f) (f0 : ∀ h, 0 ≤ f h) {φ : Front → Front → ℝ}
    (h : ∀ x y : Front, x 0 = 0 → φ x y = f y) :
    Energy.pathMean R (boxWeight N a b) (fun h ↦ h 0) T φ =
      ENNReal.ofReal (cornerMean N a b (R.semi T f)) := by
  rw [← startMean_box (Energy.semi_nonneg hR hT f0)]
  unfold Energy.pathMean Energy.startMean
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun x ↦ ?_
  by_cases hx : x 0 = 0 ∨ x 0 = 1
  · have hx0 := (start_iff x).1 hx
    have s1 := (hf.summable T x).hasSum.mul_left (boxWeight N a b x)
    have e : boxWeight N a b x * R.semi T f x =
        ∑' l : List I, boxWeight N a b x * (R.weight T l * f (R.run x l)) := s1.tsum_eq.symm
    simp only [if_pos hx]
    rw [e, ENNReal.ofReal_tsum_of_nonneg (fun l ↦ mul_nonneg (Front.boxWeight_nonneg N a b x)
      (mul_nonneg (Rings.weight_nonneg hR hT l) (f0 _))) s1.summable]
    refine tsum_congr fun l ↦ ?_
    rw [h x _ hx0, mul_assoc]
  · simp only [if_neg hx, tsum_zero]

/-- The distance of the height at `0` from a number grows at most exponentially. -/
theorem tame_abs_height (N m : ℕ) (a b p q k c : ℝ) :
    (boxRule N m a b p q k).Tame fun h ↦ |(h 0 : ℝ) - c| := by
  have h1 : (boxRule N m a b p q k).Tame fun h ↦ 1 + |(h 0 : ℝ) - c| := by
    refine Rings.tame_of_move (B := 2 * m + 3) (by positivity) fun i h ↦ ?_
    have h2 := move_zero_bound (a := a) (b := b) (p := p) (q := q) (k := k) i h
    obtain ⟨g, hg⟩ : ∃ g, g = (boxRule N m a b p q k).move i h := ⟨_, rfl⟩
    rw [← hg] at h2 ⊢
    have h4 : (g 0 : ℝ) - h 0 ≤ 2 * m + 2 := by exact_mod_cast h2.1
    have h5 : (h 0 : ℝ) - g 0 ≤ 2 * m + 2 := by exact_mod_cast h2.2
    have h3 : |(g 0 : ℝ) - h 0| ≤ 2 * m + 2 := abs_le.2 ⟨by linarith, h4⟩
    have h6 : |(g 0 : ℝ) - c| ≤ |(g 0 : ℝ) - h 0| + |(h 0 : ℝ) - c| := abs_sub_le _ _ _
    have h7 := abs_nonneg ((h 0 : ℝ) - c)
    have h8 := abs_nonneg ((g 0 : ℝ) - c)
    have h9 : 0 ≤ 1 + |(h 0 : ℝ) - c| := by linarith
    have h10 : 0 ≤ 1 + |(g 0 : ℝ) - c| := by linarith
    show |(1 + |(g 0 : ℝ) - c|)| ≤ (2 * m + 3) * |(1 + |(h 0 : ℝ) - c|)|
    rw [abs_of_nonneg h9, abs_of_nonneg h10]
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) m) h7]
  have h2 := h1.affine (-1) 1
  have e : (fun h : Front ↦ -1 + 1 * (1 + |(h 0 : ℝ) - c|)) = fun h ↦ |(h 0 : ℝ) - c| :=
    funext fun h ↦ by ring
  rw [e] at h2
  exact h2

/-! ### The end value -/

theorem cornerRate_flat (p q : ℝ) : (p - q) * cornerRate 0 0 = 0 := by
  rw [cornerRate, sub_self, zero_div, mul_zero]

/-- The mean of the differences of the heights stays the same. -/
theorem pathMean_differences (hN : 0 < N) (hp : 0 ≤ p) (hq : 0 ≤ q) (hk : 0 ≤ k) {T : ℝ}
    (hT : 0 ≤ T) (A : Finset ℤ) :
    Energy.pathMean (boxRule N m 0 0 p q k) (boxWeight N 0 0) (fun h ↦ h 0) T
        (fun _ y ↦ ∑ x ∈ A, |(y x : ℝ) - y 0|) =
      ENNReal.ofReal (∑ x ∈ A, cornerMean N 0 0 fun h ↦ |(h x : ℝ) - h 0|) := by
  have hg := growsAt_boxRule (m := m) (a := 0) (b := 0) (k := k) hN hp hq hk
  have hL := lifts_boxRule N m 0 0 p q k
  have f0 : ∀ h : Front, 0 ≤ ∑ x ∈ A, |(h x : ℝ) - h 0| := fun h ↦
    sum_nonneg fun x _ ↦ abs_nonneg _
  have h1 := Energy.exactMoments (h := fun h : Front ↦ h 0) hg (hL.height 0) hL.weight hL.move
    (fun h ↦ ∑ x ∈ A, |(h x : ℝ) - h 0|) f0 (fun h ↦ by
      rw [sub_self, mul_zero, Real.exp_zero, one_mul]
      refine sum_congr rfl fun x _ ↦ ?_
      rw [raise_apply, raise_apply]
      congr 1
      push_cast
      ring) T hT
  rw [cornerRate_flat, zero_mul, Real.exp_zero, ENNReal.ofReal_one, one_mul] at h1
  refine h1.trans ((startMean_box f0).trans ?_)
  rw [cornerMean_sum]

/-- **The end value for one rule**, with the mean size `W` of the displacement at the site `0`. -/
theorem end_le (hO : CornerMeanOne) (hS : StepsSpread) (hN : 0 < N) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hk : 0 ≤ k) {T K z z₀ W : ℝ} (hT : 0 ≤ T) (hK : 0 ≤ K) {A : Finset ℤ}
    (hA : ∀ x ∈ A, |x| ≤ N) {G : Front → ℝ} (hG : IsTest A z K G) (hW0 : 0 ≤ W)
    (hW : Energy.pathMean (boxRule N m 0 0 p q k) (boxWeight N 0 0) (fun h ↦ h 0) T
      (fun x y ↦ |(y 0 : ℝ) - x 0 - (z - z₀)|) = ENNReal.ofReal W) :
    ∑' h, boxWeight N 0 0 h *
        ((boxRule N m 0 0 p q k).semi T G h * (1 - (boxRule N m 0 0 p q k).semi T G h)) ≤
      1 + K + ∑ x ∈ A, √|(x : ℝ)| + W := by
  have hR := boxRule_nonneg (N := N) (m := m) (a := 0) (b := 0) hp hq hk
  have hμ := Front.boxWeight_nonneg N 0 0
  have hL := lifts_boxRule N m 0 0 p q k
  rw [sub_self] at hL
  have hG1 : ∀ h, 0 ≤ G h ∧ G h ≤ 1 := fun h ↦ ⟨hG.nonneg h, hG.le_one h⟩
  have hV := Rings.semi_mem hR hT hG1
  have hr : 0 ≤ ∑ x ∈ A, √|(x : ℝ)| := sum_nonneg fun x _ ↦ Real.sqrt_nonneg _
  -- the mean of `1` over the starts
  have m1 : Energy.startMean (boxWeight N 0 0) (fun h ↦ h 0) (fun _ ↦ 1) = 1 := by
    have e : cornerMean N 0 0 (fun _ ↦ 1) = 1 := by
      unfold cornerMean
      simp only [mul_one]
      exact (hO N 0 0 hN).tsum_eq
    rw [startMean_box fun _ ↦ zero_le_one, e, ENNReal.ofReal_one]
  -- the mean of the differences of the heights
  have m2 : Energy.pathMean (boxRule N m 0 0 p q k) (boxWeight N 0 0) (fun h ↦ h 0) T
      (fun _ y ↦ ∑ x ∈ A, |(y x : ℝ) - y 0|) ≤ ENNReal.ofReal (∑ x ∈ A, √|(x : ℝ)|) := by
    rw [pathMean_differences hN hp hq hk hT A]
    exact ENNReal.ofReal_le_ofReal (sum_le_sum fun x hx ↦ hS N x hN (hA x hx))
  have h1 : Energy.cost (boxRule N m 0 0 p q k) (boxWeight N 0 0)
      (Energy.above (fun h : Front ↦ h 0) z₀) T G ≤
      ENNReal.ofReal (1 + K) * Energy.startMean (boxWeight N 0 0) (fun h ↦ h 0) (fun _ ↦ 1) +
        Energy.pathMean (boxRule N m 0 0 p q k) (boxWeight N 0 0) (fun h ↦ h 0) T
          (fun x y ↦ |(y 0 : ℝ) - x 0 - (z - z₀)|) +
        Energy.pathMean (boxRule N m 0 0 p q k) (boxWeight N 0 0) (fun h ↦ h 0) T
          (fun _ y ↦ ∑ x ∈ A, |(y x : ℝ) - y 0|) :=
    Energy.costFlat hR hμ hL 0 A z z₀ K G (fun h ↦ ∑ x ∈ A, |(h x : ℝ) - h 0|) hK
      ⟨hG1, hG.one, hG.zero⟩ (fun h ↦ sum_nonneg fun x _ ↦ abs_nonneg _)
      (fun h x hx ↦ single_le_sum (f := fun x ↦ |(h x : ℝ) - h 0|)
        (fun y _ ↦ abs_nonneg _) hx) T hT
  have h2 := (Energy.mass_sub_sq_le hR hμ (Energy.above_mem (fun h : Front ↦ h 0) z₀) hT hG1).trans
    h1
  rw [m1, mul_one, hW] at h2
  have h3 := h2.trans (add_le_add le_rfl m2)
  rw [← ENNReal.ofReal_add (by linarith) hW0, ← ENNReal.ofReal_add (by linarith) hr] at h3
  have e : ∑' h, boxWeight N 0 0 h *
      ((boxRule N m 0 0 p q k).semi T G h * (1 - (boxRule N m 0 0 p q k).semi T G h)) =
      (Energy.mass (boxWeight N 0 0) fun h ↦ (boxRule N m 0 0 p q k).semi T G h -
        (boxRule N m 0 0 p q k).semi T G h ^ 2).toReal := by
    unfold Energy.mass
    rw [ENNReal.tsum_toReal_eq fun _ ↦ ENNReal.ofReal_ne_top]
    refine tsum_congr fun h ↦ ?_
    have e1 : (boxRule N m 0 0 p q k).semi T G h - (boxRule N m 0 0 p q k).semi T G h ^ 2 =
        (boxRule N m 0 0 p q k).semi T G h * (1 - (boxRule N m 0 0 p q k).semi T G h) := by ring
    beta_reduce
    rw [e1, ENNReal.toReal_ofReal
      (mul_nonneg (hμ h) (mul_nonneg (hV h).1 (sub_nonneg.2 (hV h).2)))]
  have h4 : 1 + K + W + ∑ x ∈ A, √|(x : ℝ)| = 1 + K + ∑ x ∈ A, √|(x : ℝ)| + W := by ring
  rw [e, ← h4]
  exact ENNReal.toReal_le_of_le_ofReal (by linarith) h3

/-- The mean size of the displacement of the rule. -/
theorem pathMean_forward (hp : 0 ≤ p) (hq : 0 ≤ q) (hk : 0 ≤ k) {T : ℝ} (hT : 0 ≤ T) :
    Energy.pathMean (boxRule N m 0 0 p q k) (boxWeight N 0 0) (fun h ↦ h 0) T
      (fun x y ↦ |(y 0 : ℝ) - x 0 - T / 2|) =
      ENNReal.ofReal (boxSize N (boxRule N m 0 0 p q k) T) :=
  pathMean_box (boxRule_nonneg hp hq hk) hT (tame_abs_height N m 0 0 p q k (T / 2))
    (fun _ ↦ abs_nonneg _) fun x y hx ↦ by rw [hx, Int.cast_zero, sub_zero]

/-- The reversed rule has a displacement of the same mean size, downwards. -/
theorem pathMean_backward (hN : 0 < N) (hp : 0 ≤ p) (hq : 0 ≤ q) (hk : 0 ≤ k) {T : ℝ}
    (hT : 0 ≤ T) :
    Energy.pathMean (boxRule N m 0 0 q p k) (boxWeight N 0 0) (fun h ↦ h 0) T
      (fun x y ↦ |(y 0 : ℝ) - x 0 - (0 - T / 2)|) =
      ENNReal.ofReal (boxSize N (boxRule N m 0 0 p q k) T) := by
  have hL := lifts_boxRule N m 0 0 p q k
  have h1 := Energy.reversal (h := fun h : Front ↦ h 0) (boxRule_nonneg hp hq hk) (boxRule_nonneg hq hp hk)
    (Front.boxWeight_nonneg N 0 0) (hL.height 0) hL.weight hL.move
    (isReverse_boxRule hN m 0 0 p q k) (fun x y ↦ |(y 0 : ℝ) - x 0 - T / 2|)
    (fun _ _ ↦ abs_nonneg _) (fun x y ↦ by
      rw [sub_self, mul_zero, Real.exp_zero, one_mul, raise_apply, raise_apply]
      congr 1
      push_cast
      ring) T hT
  rw [cornerRate_flat, zero_mul, Real.exp_zero, ENNReal.ofReal_one, one_mul] at h1
  have e : (fun x y : Front ↦ |(y 0 : ℝ) - x 0 - (0 - T / 2)|) =
      fun x y ↦ |(x 0 : ℝ) - y 0 - T / 2| := by
    funext x y
    rw [← abs_neg]
    congr 1
    ring
  rw [e, ← pathMean_forward hp hq hk hT]
  exact h1.symm

/-- **What the energy costs in equilibrium**, forwards and backwards in time. -/
theorem flat_end_values (hO : CornerMeanOne) (hS : StepsSpread) : FlatEndValues := by
  refine ⟨1, zero_le_one, fun m c k T K A hc hk hT hK _ ↦
    ⟨1 + ∑ x ∈ A, x.natAbs, fun N hN F G hF hG ↦ ?_⟩⟩
  have hN0 : 0 < N := by omega
  have hc' : 0 ≤ 1 + c := by linarith
  have hA : ∀ x ∈ A, |x| ≤ N := by
    intro x hx
    have h1 : x.natAbs ≤ ∑ x ∈ A, x.natAbs :=
      single_le_sum (f := fun x : ℤ ↦ x.natAbs) (fun _ _ ↦ Nat.zero_le _) hx
    have h2 : x.natAbs ≤ N := by omega
    rw [Int.abs_eq_natAbs]
    exact_mod_cast h2
  have hB : 0 ≤ boxSize N (grow N m 0 0 c k) T :=
    cornerMean_nonneg (Energy.semi_nonneg (boxRule_nonneg hc' hc hk) hT fun _ ↦ abs_nonneg _)
  rw [one_mul]
  constructor
  · refine end_le hO hS hN0 hc' hc hk hT hK hA hG (z₀ := 0) hB ?_
    rw [sub_zero]
    exact pathMean_forward hc' hc hk hT
  · exact end_le hO hS hN0 hc hc' hk hT hK hA hF (z₀ := T / 2) hB
      (pathMean_backward hN0 hc' hc hk hT)

end FiniteRangeExclusion.Growth
