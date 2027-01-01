/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FiniteRangeExclusion.Growth.Analytic.Mean
public import FiniteRangeExclusion.Growth.Window.Pairs

/-!
# Growth on a ring with and without window moves, at several times

On a ring let every local minimum rise at rate one.  Add window moves at rate `M`: each window takes a
uniform path with the same ends.  For increasing functions with values in `[0, 1]` this lowers the
quantity `J`, by at most the sum over all pairs of these functions of the same difference for the pair
alone (`J_sub_mean_le`).  So for several times and places it is enough to know two at once.

This is `LosesLess.J_sub_le` for these two rules.  What has to be known of them is that they and their
adjoints keep order and the bound `1`, and that the form of the window moves is not positive on increasing
functions (`sum_mean_sub_one_nonpos`), which is the inequality of C. Fortuin, P. Kasteleyn and J. Ginibre
(1971) in each class of paths.
-/

@[expose] public section

set_option autoImplicit false

open Finset Matrix
open scoped Nat

namespace FiniteRangeExclusion.Growth.Window

open Sign (Op Bdd Dual Factor J flow)

/-! ### Rules that do not move the constants -/

section Const

variable {X : Type*} {ν : X → ℝ} {A A' : Op X}

theorem flow_one (h1 : A' 1 = 0) (t : ℝ) : flow A' t (1 : X → ℝ) = 1 := by
  funext h
  change ∑' n : ℕ, t ^ n / n ! * (A' ^ n) (1 : X → ℝ) h = 1
  refine (tsum_eq_single 0 fun n hn ↦ ?_).trans ?_
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    rw [Nat.succ_eq_add_one, pow_succ (A'), Module.End.mul_apply, h1, map_zero, Pi.zero_apply,
      mul_zero]
  · rw [pow_zero, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_mul, Module.End.one_apply,
      Pi.one_apply]

/-- A rule that keeps signs and does not move the constants keeps the bound `1`. -/
theorem flow_le_one [Preorder X] (hA : Dual ν A A') (hk : Sign.KeepsOrder A') (h1 : A' 1 = 0) {t : ℝ}
    (ht : 0 ≤ t) {G : X → ℝ} (hG : Bdd G) (hG1 : ∀ h, G h ≤ 1) (h : X) : flow A' t G h ≤ 1 := by
  have b1 : Bdd (1 : X → ℝ) := ⟨1, fun _ ↦ le_of_eq abs_one⟩
  have b2 : Bdd (1 - G) := by
    obtain ⟨M, hM⟩ := hG
    refine ⟨1 + M, fun x ↦ ?_⟩
    have h2 := abs_le.1 (hM x)
    change |1 - G x| ≤ 1 + M
    rw [abs_le]
    constructor <;> linarith
  have h2 := hk.nonneg t ht (1 - G) b2 (fun x ↦ sub_nonneg.2 (hG1 x)) h
  rw [flow_sub hA b1 hG, flow_one h1] at h2
  exact sub_nonneg.1 h2

end Const

/-! ### The form of the window moves -/

variable {N m : ℕ}

/-- **On increasing functions the uniform mean over a class loses something.** -/
theorem sum_mean_sub_one_nonpos {o : Steps m} {F G : Steps m → ℝ} (hF : IncreasingOn o F)
    (hG : IncreasingOn o G) : ∑ s with SameEnds o s, F s * ((meanMat m - 1) *ᵥ G) s ≤ 0 := by
  have h := cov_class_nonneg hF hG
  have e : ∑ s with SameEnds o s, F s * ((meanMat m - 1) *ᵥ G) s =
      -∑ s with SameEnds o s, F s * (G s - classMean o G) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply, meanMat_mulVec,
      classMean_base (mem_filter.1 hs).2]
    ring
  rw [e]
  exact neg_nonpos.2 h

/-! ### The two rules on the ring -/

section Ring

variable [NeZero N] {K : Matrix (Steps m) (Steps m) ℝ} {M : ℝ}

theorem total_one {K : Matrix (Steps m) (Steps m) ℝ} (h0 : ∀ s, ∑ t, K s t = 0) :
    total N K 1 = 0 := by
  funext h
  rw [total_apply]
  refine Finset.sum_eq_zero fun x _ ↦ ?_
  change ∑ s, K (stepsAt m x h) s * (1 : ℝ) = 0
  rw [← Finset.sum_mul, h0, zero_mul]

/-- The rule with the windows moving does not move the constants. -/
theorem moves_one (f : Steps 1 → Steps 1) (hK : OrderMove K) (M : ℝ) :
    (total N (jumpTo f) + M • total N (K - 1)) 1 = 0 := by
  rw [LinearMap.add_apply, LinearMap.smul_apply, total_one (jumpTo_row_sum f),
    total_one ((orderMove_one m).balanced_sub hK).row_sum, smul_zero, add_zero]

/-- The adjoint of the falling rule is the growing one. -/
theorem dual_sink_moves (hN : m + 1 < N) (hN' : 2 < N) (hK : OrderMove K) (M : ℝ) :
    Dual (fun _ : RingHeight N ↦ 1) (sink N + M • total N (K - 1))
      (grow N + M • total N (K - 1)) := by
  have h1 : Dual (fun _ : RingHeight N ↦ 1) (sink N) (grow N) := by
    have h := dual_total (N := N) (K := (jumpTo raise)ᵀ) hN'
      fun s t h ↦ (jumpTo_sameEnds sameEnds_raise t s h).symm
    rw [total_raise_transpose hN', Matrix.transpose_transpose] at h
    exact h
  have h2 := dual_total (N := N) hN ((orderMove_one m).balanced_sub hK).sameEnds
  rw [Matrix.transpose_sub, hK.symm, Matrix.transpose_one] at h2
  exact h1.add (h2.smul M)

/-- **Growth on a ring against growth with moves in all windows**, for any moves that keep order and
have a form that is not positive on increasing functions. -/
theorem losesLess_moves (hN : m + 1 < N) (hN' : 2 < N) (hK : OrderMove K)
    (hle : ∀ (o : Steps m) (F G : Steps m → ℝ), IncreasingOn o F → IncreasingOn o G →
      ∑ s with SameEnds o s, F s * ((K - 1) *ᵥ G) s ≤ 0) (hM : 0 ≤ M) :
    LosesLess (fun _ : RingHeight N ↦ 1) front (grow N) (sink N) (grow N + M • total N (K - 1))
      (sink N + M • total N (K - 1)) := by
  have o1 : Sign.KeepsOrder (grow N) := by
    have h := keepsOrder_moves (M := 0) hN hN' sameEnds_raise below_raise hK le_rfl
    rw [zero_smul, add_zero] at h
    exact h
  have o2 : Sign.KeepsOrder (sink N + M • total N (K - 1)) :=
    keepsOrder_moves hN hN' sameEnds_lower below_lower hK hM
  have d1 : Dual (fun _ : RingHeight N ↦ 1) (sink N) (grow N) := by
    have h := dual_sink_moves hN hN' hK 0
    rw [zero_smul, add_zero, add_zero] at h
    exact h
  have c1 : grow N 1 = 0 := total_one (jumpTo_row_sum raise)
  refine ⟨?_, dual_moves hN hN' hK M, ?_, summable_moves hN hN' hK M, o1, o2,
    fun t ht G hG h1 ↦ flow_le_one d1 o1 c1 ht hG h1,
    fun t ht G hG h1 ↦ flow_le_one (dual_moves hN hN' hK M) o2 (moves_one lower hK M) ht hG h1,
    fun F G hF hG hs ↦ ?_⟩
  · have h := dual_moves hN hN' hK 0
    rw [zero_smul, add_zero, add_zero] at h
    exact h
  · have h := summable_moves hN hN' hK 0
    rw [zero_smul, add_zero] at h
    exact h
  · have h0 : Summable fun h ↦ G h - front h := by
      simpa only [one_mul] using hs
    have h1 := tsum_total_nonpos hN ((orderMove_one m).balanced_sub hK) hle hF.1 hF.2.1 hG.2.1 h0
    have e : ∀ h, (1 : ℝ) * (F h * (grow N G h - (grow N + M • total N (K - 1)) G h)) =
        -M * (F h * total N (K - 1) G h) := fun h ↦ by
      rw [moves_apply]
      ring
    rw [tsum_congr e, tsum_mul_left]
    linarith [mul_nonneg hM (neg_nonneg.2 h1)]

/-- Growth on a ring against growth with uniform paths in all windows. -/
theorem losesLess_mean (hN : m + 1 < N) (hN' : 2 < N) (hM : 0 ≤ M) :
    LosesLess (fun _ : RingHeight N ↦ 1) front (grow N) (sink N)
      (grow N + M • total N (meanMat m - 1)) (sink N + M • total N (meanMat m - 1)) :=
  losesLess_moves hN hN' (orderMove_mean m) (fun _ _ _ hF hG ↦ sum_mean_sub_one_nonpos hF hG) hM

/-- **At several times the window moves lower `J` by at most the sum over all pairs of functions of
what they lower for the pair.** -/
theorem J_sub_mean_le (hN : m + 1 < N) (hN' : 2 < N) (hM : 0 ≤ M)
    {l : List ((RingHeight N → ℝ) × ℝ)} (hl : l ≠ []) {G : RingHeight N → ℝ}
    (hG : Level (fun _ ↦ 1) front G)
    (h : ∀ p ∈ l, Level (fun _ ↦ 1) front p.1 ∧ Factor (fun _ ↦ 1) front p.1 ∧ 0 ≤ p.2) :
    J (fun _ ↦ 1) front (grow N) l G -
        J (fun _ ↦ 1) front (grow N + M • total N (meanMat m - 1)) l G ≤
      pairLoss (fun _ ↦ 1) (grow N) (grow N + M • total N (meanMat m - 1)) G l :=
  (losesLess_mean hN hN' hM).J_sub_le hG hl h

end Ring

end FiniteRangeExclusion.Growth.Window
