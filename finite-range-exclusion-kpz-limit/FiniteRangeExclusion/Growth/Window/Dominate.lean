/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FiniteRangeExclusion.Growth.Window.Compared
public import FiniteRangeExclusion.Growth.Window.RingAct
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Pi.Interval

/-!
# The comparison (2.1), summed over all heights and windows

`dominated_holds`: for increasing functions `F`, `G` on the heights of a ring, where `F` is bounded and
`G` differs from the reference function by something summable, the form of a balanced matrix `V` is at
most a constant times the form of the strong move.

In each window this is the comparison for a class of paths (`compared_holds`), and a sum over all
heights is the sum of the means over the classes.  The sums converge: a local move changes the
reference function only at the finitely many height functions whose height at `0` is small.
-/

@[expose] public section

set_option autoImplicit false

open Finset Matrix

namespace FiniteRangeExclusion.Growth.Window

open Sign (Op Bdd Dual)

variable {N m : ℕ}

/-! ### Balanced matrices -/

theorem balanced_strong_sub_one (m : ℕ) : Balanced (strong m - 1) := by
  have h1 : ∀ s, ∑ t, (strong m - 1) s t = 0 := by
    intro s
    have e : ∀ t, (strong m - 1) s t = strong m s t - (1 : Matrix (Steps m) (Steps m) ℝ) s t :=
      fun t ↦ rfl
    rw [Finset.sum_congr rfl fun t _ ↦ e t, Finset.sum_sub_distrib, strong_row_sum,
      Finset.sum_eq_single s (fun t _ ht ↦ Matrix.one_apply_ne ht.symm)
        fun h ↦ absurd (mem_univ s) h, Matrix.one_apply_eq, sub_self]
  have h2 : (strong m - 1)ᵀ = strong m - 1 := by
    rw [Matrix.transpose_sub, strong_transpose, Matrix.transpose_one]
  refine ⟨fun s t h ↦ ?_, h1, fun t ↦ ?_⟩
  · by_contra h3
    have h4 : s ≠ t := fun e ↦ h3 (by rw [e]; exact SameEnds.refl t)
    refine h ?_
    rw [Matrix.sub_apply, strong_eq_zero h3, Matrix.one_apply_ne h4, sub_zero]
  · have h3 := h1 t
    rw [← h2] at h3
    exact h3

theorem Balanced.transpose {V : Matrix (Steps m) (Steps m) ℝ} (hV : Balanced V) : Balanced Vᵀ :=
  ⟨fun s t h ↦ (hV.sameEnds t s h).symm, hV.col_sum, hV.row_sum⟩

/-! ### Local moves and the reference function -/

theorem abs_height_le (s : Steps m) (k : ℕ) : |height s k| ≤ m + 1 := by
  rw [height_eq]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have h1 : ∀ i ∈ (univ : Finset (Fin (m + 1))), |if (i : ℕ) < k then inc (s i) else 0| ≤ 1 := by
    intro i _
    by_cases h : (i : ℕ) < k
    · rw [if_pos h]
      rcases inc_cases (s i) with ⟨_, a⟩ | ⟨_, a⟩ <;> rw [a] <;> decide
    · rw [if_neg h]
      decide
  refine (Finset.sum_le_sum h1).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_succ]

variable [NeZero N]

/-- Inserting a path changes no height by more than `2 (m + 1)`. -/
theorem abs_insertPath_sub_le (x : ZMod N) (s : Steps m) (h : RingHeight N) (j : ZMod N) :
    |(insertPath x s h).1 j - h.1 j| ≤ 2 * (m + 1) := by
  have h0 : (0 : ℤ) ≤ m := Int.natCast_nonneg m
  by_cases e : SameEnds (stepsAt m x h) s ∧ Loops.IsHeight (Loops.put x s h.1)
  swap
  · have e1 : insertPath x s h = h := dif_neg e
    rw [e1, sub_self, abs_zero]
    linarith
  have e1 : insertPath x s h = ⟨Loops.put x s h.1, e.2⟩ := dif_pos e
  rw [e1]
  change |Loops.put x s h.1 j - h.1 j| ≤ 2 * ((m : ℤ) + 1)
  by_cases hj : (j - x).val < m + 1
  · have h1 := height_site (m := m) h x hj.le
    rw [Loops.add_val_sub] at h1
    have h2 : Loops.put x s h.1 j = h.1 x + height s (j - x).val := Loops.put_of_lt s h.1 hj
    have h3 := abs_le.1 (abs_height_le s (j - x).val)
    have h4 := abs_le.1 (abs_height_le (stepsAt m x h) (j - x).val)
    rw [h2, h1]
    exact abs_le.2 ⟨by linarith [h3.1, h4.2], by linarith [h3.2, h4.1]⟩
  · rw [Loops.put_of_ge s h.1 (not_lt.1 hj), sub_self, abs_zero]
    linarith

/-- Heights on the ring stay close to the height at `0`. -/
theorem abs_sub_zero_le (h : RingHeight N) (j : ZMod N) : |h.1 j - h.1 0| ≤ N + 1 := by
  have h1 := height_site (m := (j - 0).val) h 0 (Nat.le_succ _)
  rw [Loops.add_val_sub] at h1
  have h2 := abs_height_le (stepsAt (j - 0).val 0 h) (j - 0).val
  have h3 : ((j - 0).val : ℤ) ≤ N := Int.ofNat_le.2 (ZMod.val_lt _).le
  rw [h1, add_sub_cancel_left]
  exact h2.trans (by linarith)

/-- Only finitely many height functions have a height at `0` in a bounded range. -/
theorem finite_heights (D : ℤ) : {h : RingHeight N | |h.1 0| ≤ D}.Finite := by
  have h1 : (Set.Icc (fun _ ↦ -(D + (N + 1))) fun _ ↦ D + (N + 1) : Set (ZMod N → ℤ)).Finite := by
    classical
    exact Set.finite_Icc _ _
  refine (h1.preimage (f := fun h : RingHeight N ↦ h.1) Subtype.val_injective.injOn).subset ?_
  intro h hh
  have h2 := abs_le.1 (show |h.1 0| ≤ D from hh)
  refine ⟨fun j ↦ ?_, fun j ↦ ?_⟩
  · have h3 := abs_le.1 (abs_sub_zero_le h j)
    change -(D + (N + 1)) ≤ h.1 j
    linarith [h3.1, h2.1]
  · have h3 := abs_le.1 (abs_sub_zero_le h j)
    change h.1 j ≤ D + (N + 1)
    linarith [h3.2, h2.2]

/-- A local move changes the reference function at finitely many height functions only. -/
theorem summable_act_front {K : Matrix (Steps m) (Steps m) ℝ} (h0 : ∀ s, ∑ t, K s t = 0)
    (x : ZMod N) :
    Summable fun h ↦ act K x front h := by
  have hm : (0 : ℤ) ≤ m := Int.natCast_nonneg m
  have h1 : (Function.support fun h : RingHeight N ↦ act K x front h) ⊆
      {h : RingHeight N | |h.1 0| ≤ 2 * (m + 1)} := by
    intro h hh
    by_contra h2
    have h3 : 2 * ((m : ℤ) + 1) < |h.1 0| := not_le.1 h2
    refine hh ?_
    have key : ∀ s, K (stepsAt m x h) s * front (insertPath x s h) =
        K (stepsAt m x h) s * front h := by
      intro s
      have h5 := abs_le.1 (abs_insertPath_sub_le x s h 0)
      congr 1
      rcases lt_abs.1 h3 with h6 | h6
      · have h7 : 0 ≤ h.1 0 := by linarith
        have h8 : 0 ≤ (insertPath x s h).1 0 := by linarith [h5.1]
        exact (if_pos h8).trans (if_pos h7).symm
      · have h7 : ¬ 0 ≤ h.1 0 := by
          intro h9
          linarith
        have h8 : ¬ 0 ≤ (insertPath x s h).1 0 := by
          intro h9
          linarith [h5.2]
        exact (if_neg h8).trans (if_neg h7).symm
    change ∑ s, K (stepsAt m x h) s * front (insertPath x s h) = 0
    rw [Finset.sum_congr rfl fun s _ ↦ key s, ← Finset.sum_mul, h0, zero_mul]
  exact summable_of_hasFiniteSupport ((finite_heights _).subset h1)

/-- So a local move sends functions near the reference function to summable functions. -/
theorem summable_act (hN : m + 1 < N) {K : Matrix (Steps m) (Steps m) ℝ}
    (hK : ∀ s t, K s t ≠ 0 → SameEnds s t) (h0 : ∀ s, ∑ t, K s t = 0) (x : ZMod N)
    {G : RingHeight N → ℝ} (hG : Summable fun h ↦ G h - front h) :
    Summable fun h ↦ act K x G h := by
  have h1 := (tsum_act hN hK x (g := fun _ ↦ 1) ⟨1, fun _ ↦ le_of_eq abs_one⟩ hG).1
  have h2 := h1.add (summable_act_front h0 x)
  refine h2.congr fun h ↦ ?_
  have e : act K x G = act K x (fun h ↦ G h - front h) + act K x front := by
    rw [← map_add]
    congr 1
    funext g
    exact (sub_add_cancel _ _).symm
  rw [e, one_mul]
  rfl

omit [NeZero N] in
theorem summable_bdd {F f : RingHeight N → ℝ} (hF : Bdd F) (hf : Summable f) :
    Summable fun h ↦ F h * f h := by
  obtain ⟨M, hM⟩ := hF
  refine Summable.of_norm_bounded (hf.abs.mul_left M) fun h ↦ ?_
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_right (hM h) (abs_nonneg _)

/-! ### The comparison -/

/-- The comparison in one window, summed over all heights. -/
theorem dominated_act (hN : m + 1 < N) {V : Matrix (Steps m) (Steps m) ℝ} (hV : Balanced V) {C : ℝ}
    (hC : ∀ (o : Steps m) (F G : Steps m → ℝ), IncreasingOn o F → IncreasingOn o G →
      |classMean o fun s ↦ F s * (V *ᵥ G) s| ≤
        C * -classMean o fun s ↦ F s * ((strong m - 1) *ᵥ G) s)
    (x : ZMod N) {F G : RingHeight N → ℝ} (hF : Bdd F) (hF' : Monotone F) (hG' : Monotone G)
    (hG : Summable fun h ↦ G h - front h) :
    |∑' h, F h * act V x G h| ≤ C * -∑' h, F h * act (strong m - 1) x G h := by
  have hB := balanced_strong_sub_one m
  have key : ∀ K : Matrix (Steps m) (Steps m) ℝ, Balanced K →
      (Summable fun h ↦ classMean (stepsAt m x h) fun s ↦
        F (insertPath x s h) * (K *ᵥ fun t ↦ G (insertPath x t h)) s) ∧
      ∑' h, classMean (stepsAt m x h) (fun s ↦
        F (insertPath x s h) * (K *ᵥ fun t ↦ G (insertPath x t h)) s) = ∑' h, F h * act K x G h := by
    intro K hK
    have h1 := tsum_classMean hN x
      (summable_bdd hF (summable_act hN hK.sameEnds hK.row_sum x hG))
    have e : ∀ h, classMean (stepsAt m x h) (fun s ↦
        F (insertPath x s h) * act K x G (insertPath x s h)) = classMean (stepsAt m x h) fun s ↦
          F (insertPath x s h) * (K *ᵥ fun t ↦ G (insertPath x t h)) s := fun h ↦
      classMean_congr fun s hs ↦ by rw [act_insertPath hN hK.sameEnds G hs]
    simp only [e] at h1
    exact h1
  obtain ⟨v1, v2⟩ := key V hV
  obtain ⟨b1, b2⟩ := key (strong m - 1) hB
  rw [← v2, ← b2, ← tsum_neg, ← tsum_mul_left]
  refine (norm_tsum_le_tsum_norm v1.norm).trans ?_
  refine v1.norm.tsum_le_tsum (fun h ↦ ?_) (b1.neg.mul_left C)
  exact hC (stepsAt m x h) (fun s ↦ F (insertPath x s h)) (fun s ↦ G (insertPath x s h))
    (increasingOn_insertPath hN hF' x h) (increasingOn_insertPath hN hG' x h)

theorem total_apply (K : Matrix (Steps m) (Steps m) ℝ) (G : RingHeight N → ℝ) (h : RingHeight N) :
    total N K G h = ∑ x : ZMod N, act K x G h := by
  rw [total, LinearMap.sum_apply, Finset.sum_apply]

theorem summable_total (hN : m + 1 < N) {K : Matrix (Steps m) (Steps m) ℝ}
    (hK : ∀ s t, K s t ≠ 0 → SameEnds s t) (h0 : ∀ s, ∑ t, K s t = 0)
    {G : RingHeight N → ℝ} (hG : Summable fun h ↦ G h - front h) :
    Summable fun h ↦ total N K G h := by
  simp only [total_apply]
  exact summable_sum fun x _ ↦ summable_act hN hK h0 x hG

/-- The form of the sum over all windows is the sum of the forms. -/
theorem tsum_mul_total (hN : m + 1 < N) {K : Matrix (Steps m) (Steps m) ℝ}
    (hK : ∀ s t, K s t ≠ 0 → SameEnds s t) (h0 : ∀ s, ∑ t, K s t = 0) {F G : RingHeight N → ℝ}
    (hF : Bdd F) (hG : Summable fun h ↦ G h - front h) :
    ∑' h, F h * total N K G h = ∑ x : ZMod N, ∑' h, F h * act K x G h := by
  have h1 : ∀ x ∈ (univ : Finset (ZMod N)), Summable fun h ↦ F h * act K x G h := fun x _ ↦
    summable_bdd hF (summable_act hN hK h0 x hG)
  rw [← Summable.tsum_finsetSum h1]
  refine tsum_congr fun h ↦ ?_
  rw [total_apply, Finset.mul_sum]

/-- **(2.1), summed**, see `Statement.dominated`. -/
theorem dominated_holds : Statement.dominated := by
  intro m V hV
  obtain ⟨C, hC, h1⟩ := compared_holds m V hV
  refine ⟨C, hC, ?_⟩
  intro N _ hN F G hF hF' hG' hG
  have hB := balanced_strong_sub_one m
  rw [tsum_mul_total hN hV.sameEnds hV.row_sum hF hG,
    tsum_mul_total hN hB.sameEnds hB.row_sum hF hG, ← Finset.sum_neg_distrib, Finset.mul_sum]
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun x _ ↦ dominated_act hN hV h1 x hF hF' hG' hG)

end FiniteRangeExclusion.Growth.Window
