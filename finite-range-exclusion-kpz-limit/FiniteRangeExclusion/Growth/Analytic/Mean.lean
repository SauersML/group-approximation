/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FiniteRangeExclusion.Growth.Window.RuleEnergy
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# The strong move lies between no move and the uniform mean over the class

The strong move runs the flips in a window for one unit of time.  The window move takes a uniform
path with the same ends instead.  `strong_between`: on a ring, for increasing test functions and a
rate `M ≥ 0`, the quantity `J` for growth with strong moves is at least the one for growth with
window moves at the same rate, and at most the one for growth alone.

All of it comes from one fact.  Inside a class of paths with the same ends the entries of the strong
move are at least some `γ > 0`, so after `n` strong moves a function differs from its mean over the
class by at most `(1 - γ) ^ n` times a constant (`tendsto_strongIter`).  Each strong move keeps
order, so the mean does (`keepsOrder_meanMat`).  In each step the mean of `F * G` falls, if `F` and
`G` are increasing, so in the limit two increasing functions have a nonnegative covariance in the
class (`cov_class_nonneg`).  This is the inequality of C. Fortuin, P. Kasteleyn and J. Ginibre
(1971) for these classes; the proof by a dynamics that keeps order is standard as well.
-/

@[expose] public section

set_option autoImplicit false

open Finset Matrix Topology

namespace FiniteRangeExclusion.Growth.Window

open Sign (Op Bdd Dual J)

variable {N m : ℕ}

/-! ### Many strong moves -/

/-- The function after `n` strong moves. -/
noncomputable def strongIter : ℕ → (Steps m → ℝ) → Steps m → ℝ
  | 0, φ => φ
  | n + 1, φ => strong m *ᵥ strongIter n φ

theorem dominated_strong {a b : ℤ} {s t : Steps m} {φ ψ : Steps m → ℝ}
    (h : Dominated a s b t φ ψ) : Dominated a s b t (strong m *ᵥ φ) (strong m *ᵥ ψ) :=
  fun _ _ h1 h2 h3 ↦ strong_mono h3 fun _ _ h4 h5 h6 ↦ h _ _ (h1.trans h4) (h2.trans h5) h6

theorem dominated_strongIter {a b : ℤ} {s t : Steps m} {φ ψ : Steps m → ℝ}
    (h : Dominated a s b t φ ψ) (n : ℕ) :
    Dominated a s b t (strongIter n φ) (strongIter n ψ) := by
  induction n with
  | zero => exact h
  | succ n ih => exact dominated_strong ih

theorem increasingOn_strong {o : Steps m} {G : Steps m → ℝ} (hG : IncreasingOn o G) :
    IncreasingOn o (strong m *ᵥ G) :=
  fun _ _ hs ht h ↦ strong_mono h (dominated_self hG hs ht)

theorem increasingOn_strongIter {o : Steps m} {G : Steps m → ℝ} (hG : IncreasingOn o G) (n : ℕ) :
    IncreasingOn o (strongIter n G) := by
  induction n with
  | zero => exact hG
  | succ n ih => exact increasingOn_strong ih

/-! ### The mean over a class -/

theorem one_le_card_class (o : Steps m) : (1 : ℝ) ≤ (#{s : Steps m | SameEnds o s} : ℝ) :=
  Nat.one_le_cast.2 (Finset.card_pos.2 ⟨o, mem_filter.2 ⟨mem_univ o, SameEnds.refl o⟩⟩)

/-- The mean depends on the class only. -/
theorem classMean_base {o s : Steps m} (h : SameEnds o s) (G : Steps m → ℝ) :
    classMean s G = classMean o G := by
  have e : (univ.filter fun u : Steps m ↦ SameEnds s u) =
      univ.filter fun u : Steps m ↦ SameEnds o u :=
    Finset.filter_congr fun u _ ↦ ⟨fun h1 ↦ h.trans h1, fun h1 ↦ h.symm.trans h1⟩
  rw [classMean, classMean, e]

theorem sum_sub_classMean (o : Steps m) (G : Steps m → ℝ) :
    ∑ s with SameEnds o s, (G s - classMean o G) = 0 := by
  have h : (#{s : Steps m | SameEnds o s} : ℝ) ≠ 0 := by
    have h1 := one_le_card_class o
    intro h2
    rw [h2] at h1
    exact absurd h1 (not_le.2 zero_lt_one)
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, classMean, mul_div_cancel₀ _ h,
    sub_self]

/-- The strong move does not change the mean over a class. -/
theorem classMean_strong (o : Steps m) (G : Steps m → ℝ) :
    classMean o (strong m *ᵥ G) = classMean o G := by
  have hB := balanced_strong_sub_one m
  have h : ∑ s with SameEnds o s, ((strong m - 1) *ᵥ G) s = 0 := by
    change ∑ s with SameEnds o s, ∑ t, (strong m - 1) s t * G t = 0
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun t _ ↦ ?_
    have h1 : ∑ s with SameEnds o s, (strong m - 1) s t = 0 :=
      sum_class_col (v := fun s t ↦ (strong m - 1) s t) hB.sameEnds hB.col_sum o t
    rw [← Finset.sum_mul, h1, zero_mul]
  have e : ∀ s, ((strong m - 1) *ᵥ G) s = (strong m *ᵥ G) s - G s := fun s ↦ by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply]
  rw [Finset.sum_congr rfl fun s _ ↦ e s, Finset.sum_sub_distrib] at h
  rw [classMean, classMean, sub_eq_zero.1 h]

theorem classMean_strongIter (o : Steps m) (G : Steps m → ℝ) (n : ℕ) :
    classMean o (strongIter n G) = classMean o G := by
  induction n with
  | zero => rfl
  | succ n ih => exact (classMean_strong o (strongIter n G)).trans ih

/-! ### Many strong moves give the mean -/

/-- Inside the classes the entries of the strong move have a positive lower bound. -/
theorem exists_gap (m : ℕ) : ∃ γ : ℝ, 0 < γ ∧ γ ≤ 1 ∧
    ∀ s t : Steps m, SameEnds s t → γ ≤ strong m s t := by
  obtain ⟨L, hL⟩ := exists_wordBound m
  refine ⟨gapConst m L, gapConst_pos m L, ?_, fun s t h ↦ gapConst_le_strong hL h⟩
  obtain ⟨s⟩ : Nonempty (Steps m) := ⟨fun _ ↦ true⟩
  exact (gapConst_le_strong hL (SameEnds.refl s)).trans ((Finset.single_le_sum
    (f := fun t ↦ strong m s t) (fun t _ ↦ strong_nonneg s t) (mem_univ s)).trans_eq
      (strong_row_sum s))

/-- One strong move brings a function nearer to its mean over the class. -/
theorem abs_strong_sub_le {γ : ℝ} (h0 : 0 < γ)
    (hγ : ∀ s t : Steps m, SameEnds s t → γ ≤ strong m s t) {o : Steps m} {G : Steps m → ℝ}
    {A D : ℝ} (hA : ∑ t with SameEnds o t, (G t - A) = 0)
    (hD : ∀ t, SameEnds o t → |G t - A| ≤ D) {s : Steps m} (hs : SameEnds o s) :
    |(strong m *ᵥ G) s - A| ≤ (1 - γ) * D := by
  have hout : ∀ f : Steps m → ℝ, ∑ t with SameEnds o t, strong m s t * f t =
      ∑ t, strong m s t * f t := by
    intro f
    refine Finset.sum_subset (Finset.filter_subset _ _) fun t _ ht ↦ ?_
    rw [strong_eq_zero fun h ↦ ht (mem_filter.2 ⟨mem_univ t, hs.trans h⟩), zero_mul]
  have h1 : ∑ t with SameEnds o t, strong m s t * (G t - A) = (strong m *ᵥ G) s - A := by
    have e1 : ∑ t, strong m s t * (G t - A) = ∑ t, strong m s t * G t - A := by
      rw [Finset.sum_congr rfl fun t _ ↦ mul_sub (strong m s t) (G t) A, Finset.sum_sub_distrib,
        ← Finset.sum_mul, strong_row_sum, one_mul]
    exact (hout fun t ↦ G t - A).trans e1
  have h2 : ∑ t with SameEnds o t, strong m s t = 1 := by
    have h3 := hout fun _ ↦ 1
    simp only [mul_one] at h3
    rw [h3, strong_row_sum]
  -- a multiple of the sum over the class may be taken away
  have e : (strong m *ᵥ G) s - A = ∑ t with SameEnds o t, (strong m s t - γ) * (G t - A) := by
    rw [Finset.sum_congr rfl fun t _ ↦ sub_mul (strong m s t) γ (G t - A), Finset.sum_sub_distrib,
      h1, ← Finset.mul_sum, hA, mul_zero, sub_zero]
  have hD0 : 0 ≤ D := (abs_nonneg _).trans (hD o (SameEnds.refl o))
  have h4 : γ ≤ (#{t : Steps m | SameEnds o t} : ℝ) * γ := by
    have h5 := mul_le_mul_of_nonneg_right (one_le_card_class o) h0.le
    rwa [one_mul] at h5
  rw [e]
  calc |∑ t with SameEnds o t, (strong m s t - γ) * (G t - A)|
      ≤ ∑ t with SameEnds o t, (strong m s t - γ) * D := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun t ht ↦ ?_)
        have h5 := (mem_filter.1 ht).2
        have h6 : 0 ≤ strong m s t - γ := sub_nonneg.2 (hγ s t (hs.symm.trans h5))
        rw [abs_mul, abs_of_nonneg h6]
        exact mul_le_mul_of_nonneg_left (hD t h5) h6
    _ = (1 - (#{t : Steps m | SameEnds o t} : ℝ) * γ) * D := by
        rw [← Finset.sum_mul, Finset.sum_sub_distrib, h2, Finset.sum_const, nsmul_eq_mul]
    _ ≤ (1 - γ) * D := mul_le_mul_of_nonneg_right (by linarith) hD0

theorem abs_strongIter_sub_le {γ : ℝ} (h0 : 0 < γ)
    (hγ : ∀ s t : Steps m, SameEnds s t → γ ≤ strong m s t) {o : Steps m} {G : Steps m → ℝ} {D : ℝ}
    (hD : ∀ t, SameEnds o t → |G t - classMean o G| ≤ D) (n : ℕ) :
    ∀ s, SameEnds o s → |strongIter n G s - classMean o G| ≤ (1 - γ) ^ n * D := by
  induction n with
  | zero =>
    intro s hs
    rw [pow_zero, one_mul]
    exact hD s hs
  | succ n ih =>
    intro s hs
    have h1 : ∑ t with SameEnds o t, (strongIter n G t - classMean o G) = 0 := by
      have h2 := sum_sub_classMean o (strongIter n G)
      rwa [classMean_strongIter] at h2
    rw [pow_succ', mul_assoc]
    exact abs_strong_sub_le h0 hγ h1 ih hs

/-- **After many strong moves a function is close to its mean over the class.** -/
theorem tendsto_strongIter (G : Steps m → ℝ) {o s : Steps m} (hs : SameEnds o s) :
    Filter.Tendsto (fun n ↦ strongIter n G s) Filter.atTop (𝓝 (classMean o G)) := by
  obtain ⟨γ, h0, h1, hγ⟩ := exists_gap m
  obtain ⟨D, hD⟩ : ∃ D : ℝ, ∀ t, |G t - classMean o G| ≤ D :=
    ⟨∑ t, |G t - classMean o G|, fun t ↦ Finset.single_le_sum
      (f := fun t ↦ |G t - classMean o G|) (fun _ _ ↦ abs_nonneg _) (mem_univ t)⟩
  have h2 : Filter.Tendsto (fun n : ℕ ↦ (1 - γ) ^ n * D) Filter.atTop (𝓝 0) := by
    have h3 := (tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.2 h1)
      (sub_lt_self 1 h0)).mul_const D
    rwa [zero_mul] at h3
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun n ↦ norm_nonneg _) (fun n ↦ ?_) h2)
  rw [Real.norm_eq_abs]
  exact abs_strongIter_sub_le h0 hγ (fun t _ ↦ hD t) n s hs

/-- **The uniform mean over a class keeps order**, also between two different classes. -/
theorem keepsOrder_meanMat (m : ℕ) : KeepsOrder (meanMat m) := by
  intro a b s t φ ψ _ hst _ _ hd
  rw [meanMat_mulVec, meanMat_mulVec]
  exact le_of_tendsto_of_tendsto' (tendsto_strongIter φ (SameEnds.refl s))
    (tendsto_strongIter ψ (SameEnds.refl t)) fun n ↦
      dominated_strongIter hd n s t (SameEnds.refl s) (SameEnds.refl t) hst

/-! ### Covariances -/

theorem sum_loss_nonneg {o : Steps m} {F G : Steps m → ℝ} (hF : IncreasingOn o F)
    (hG : IncreasingOn o G) : 0 ≤ ∑ s with SameEnds o s, F s * (G s - (strong m *ᵥ G) s) :=
  hasSum_le (fun n ↦ mul_nonneg (mul_nonneg (Real.exp_pos _).le (inv_nonneg.2 (Nat.cast_nonneg _)))
    (loss_nonneg hF hG n)) hasSum_zero (hasSum_loss o F G)

/-- **Increasing functions have a nonnegative covariance in a class.** -/
theorem cov_class_nonneg {o : Steps m} {F G : Steps m → ℝ} (hF : IncreasingOn o F)
    (hG : IncreasingOn o G) : 0 ≤ ∑ s with SameEnds o s, F s * (G s - classMean o G) := by
  have h1 : ∀ n, 0 ≤ ∑ s with SameEnds o s, F s * (G s - strongIter n G s) := by
    intro n
    induction n with
    | zero =>
      refine le_of_eq (Eq.symm (Finset.sum_eq_zero fun s _ ↦ ?_))
      change F s * (G s - G s) = 0
      rw [sub_self, mul_zero]
    | succ n ih =>
      have h := add_nonneg ih (sum_loss_nonneg hF (increasingOn_strongIter hG n))
      rw [← Finset.sum_add_distrib] at h
      refine h.trans (le_of_eq (Finset.sum_congr rfl fun s _ ↦ ?_))
      change F s * (G s - strongIter n G s) +
          F s * (strongIter n G s - (strong m *ᵥ strongIter n G) s) =
        F s * (G s - (strong m *ᵥ strongIter n G) s)
      ring
  have h2 : Filter.Tendsto (fun n ↦ ∑ s with SameEnds o s, F s * (G s - strongIter n G s))
      Filter.atTop (𝓝 (∑ s with SameEnds o s, F s * (G s - classMean o G))) :=
    tendsto_finsetSum _ fun s hs ↦
      (tendsto_const_nhds.sub (tendsto_strongIter G (mem_filter.1 hs).2)).const_mul (F s)
  exact ge_of_tendsto' h2 h1

/-- On increasing functions the uniform mean loses at least as much as the strong move. -/
theorem sum_mean_sub_strong_nonpos {o : Steps m} {F G : Steps m → ℝ} (hF : IncreasingOn o F)
    (hG : IncreasingOn o G) :
    ∑ s with SameEnds o s, F s * ((meanMat m - strong m) *ᵥ G) s ≤ 0 := by
  have h := cov_class_nonneg hF (increasingOn_strong hG)
  rw [classMean_strong] at h
  have e : ∑ s with SameEnds o s, F s * ((meanMat m - strong m) *ᵥ G) s =
      -∑ s with SameEnds o s, F s * ((strong m *ᵥ G) s - classMean o G) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    rw [Matrix.sub_mulVec, Pi.sub_apply, meanMat_mulVec, classMean_base (mem_filter.1 hs).2]
    ring
  rw [e]
  exact neg_nonpos.2 h

/-- On increasing functions the strong move loses something. -/
theorem sum_strong_sub_one_nonpos {o : Steps m} {F G : Steps m → ℝ} (hF : IncreasingOn o F)
    (hG : IncreasingOn o G) : ∑ s with SameEnds o s, F s * ((strong m - 1) *ᵥ G) s ≤ 0 := by
  have e : ∑ s with SameEnds o s, F s * ((strong m - 1) *ᵥ G) s =
      -∑ s with SameEnds o s, F s * (G s - (strong m *ᵥ G) s) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply]
    ring
  rw [e]
  exact neg_nonpos.2 (sum_loss_nonneg hF hG)

/-! ### Moves that keep order -/

/-- A symmetric matrix of probabilities that keeps order and connects only paths with the same
ends. -/
structure OrderMove (K : Matrix (Steps m) (Steps m) ℝ) : Prop where
  nonneg : ∀ s t, 0 ≤ K s t
  sameEnds : ∀ s t, K s t ≠ 0 → SameEnds s t
  row_sum : ∀ s, ∑ t, K s t = 1
  symm : Kᵀ = K
  order : KeepsOrder K

theorem orderMove_one (m : ℕ) : OrderMove (1 : Matrix (Steps m) (Steps m) ℝ) where
  nonneg s t := by
    rw [Matrix.one_apply]
    split_ifs
    · exact zero_le_one
    · exact le_rfl
  sameEnds s t h := by
    by_contra h1
    exact h (Matrix.one_apply_ne fun e ↦ h1 (e ▸ SameEnds.refl s))
  row_sum s := by
    rw [Finset.sum_eq_single s (fun t _ ht ↦ Matrix.one_apply_ne ht.symm)
      fun h ↦ absurd (mem_univ s) h, Matrix.one_apply_eq]
  symm := Matrix.transpose_one
  order := by
    intro a b s t φ ψ _ hst _ _ hd
    rw [Matrix.one_mulVec, Matrix.one_mulVec]
    exact hd s t (SameEnds.refl s) (SameEnds.refl t) hst

theorem orderMove_strong (m : ℕ) : OrderMove (strong m) where
  nonneg := strong_nonneg
  sameEnds s t h := by
    by_contra h1
    exact h (strong_eq_zero h1)
  row_sum := strong_row_sum
  symm := strong_transpose m
  order := by
    intro a b s t φ ψ _ hst _ _ hd
    exact strong_mono hst hd

theorem orderMove_mean (m : ℕ) : OrderMove (meanMat m) where
  nonneg s t := by
    change (0 : ℝ) ≤ if SameEnds s t then (#{u : Steps m | SameEnds s u} : ℝ)⁻¹ else 0
    split_ifs
    · exact inv_nonneg.2 (Nat.cast_nonneg _)
    · exact le_rfl
  sameEnds s t h := by
    by_contra h1
    exact h (if_neg h1)
  row_sum s := by
    have h : ∑ t, meanMat m s t * 1 = 1 :=
      (meanMat_mulVec (fun _ ↦ (1 : ℝ)) s).trans (classMean_one s)
    simpa only [mul_one] using h
  symm := meanMat_transpose m
  order := keepsOrder_meanMat m

/-- The difference of two such moves is a perturbation. -/
theorem OrderMove.balanced_sub {K K' : Matrix (Steps m) (Steps m) ℝ} (hK : OrderMove K)
    (hK' : OrderMove K') : Balanced (K' - K) := by
  have h1 : ∀ s, ∑ t, (K' - K) s t = 0 := by
    intro s
    have e : ∀ t, (K' - K) s t = K' s t - K s t := fun t ↦ rfl
    rw [Finset.sum_congr rfl fun t _ ↦ e t, Finset.sum_sub_distrib, hK.row_sum, hK'.row_sum,
      sub_self]
  have h2 : (K' - K)ᵀ = K' - K := by
    rw [Matrix.transpose_sub, hK.symm, hK'.symm]
  refine ⟨fun s t h ↦ ?_, h1, fun t ↦ ?_⟩
  · by_contra h3
    have h4 : K' s t = 0 := by
      by_contra h5
      exact h3 (hK'.sameEnds s t h5)
    have h5 : K s t = 0 := by
      by_contra h6
      exact h3 (hK.sameEnds s t h6)
    refine h ?_
    rw [Matrix.sub_apply, h4, h5, sub_zero]
  · have h3 := h1 t
    rw [← h2] at h3
    exact h3

/-! ### Two moves on the ring -/

section Ring

variable [NeZero N]

theorem moves_apply (K : Matrix (Steps m) (Steps m) ℝ) (M : ℝ) (G : RingHeight N → ℝ)
    (h : RingHeight N) :
    (grow N + M • total N K) G h = grow N G h + M * total N K G h :=
  rfl

/-- One map of the paths at rate one and one move at rate `M` in each window keep order. -/
theorem keepsOrder_moves (hN : m + 1 < N) (hN' : 2 < N) {f : Steps 1 → Steps 1}
    (h1 : ∀ s, SameEnds s (f s))
    (h2 : ∀ (a b : ℤ) (s t : Steps 1), Below a s b t → Below a (f s) b (f t))
    {K : Matrix (Steps m) (Steps m) ℝ} (hK : OrderMove K) {M : ℝ} (hM : 0 ≤ M) :
    Sign.KeepsOrder (total N (jumpTo f) + M • total N (K - 1)) := by
  let A : ZMod N ⊕ ZMod N → Op (RingHeight N) :=
    Sum.elim (fun x ↦ act (mapMat f) x) fun x ↦ act K x
  let r : ZMod N ⊕ ZMod N → ℝ := Sum.elim (fun _ ↦ 1) fun _ ↦ M
  have hr : ∀ i ∈ (univ : Finset (ZMod N ⊕ ZMod N)), 0 ≤ r i := by
    rintro (x | x) _
    · exact zero_le_one
    · exact hM
  have hA : ∀ i ∈ (univ : Finset (ZMod N ⊕ ZMod N)), OrderOp 1 (A i) := by
    rintro (x | x) _
    · exact orderOp_act hN' (keepsOrder_mapMat h1 h2) (mapMat_nonneg f) (mapMat_row_sum f) x
    · exact orderOp_act hN hK.order hK.nonneg hK.row_sum x
  have h7 := keepsOrder_of_sum univ hr hA
  have e : ∑ i : ZMod N ⊕ ZMod N, r i • (A i - 1) =
      total N (jumpTo f) + M • total N (K - 1) := by
    rw [Fintype.sum_sum_type]
    congr 1
    · refine Finset.sum_congr rfl fun x _ ↦ ?_
      change (1 : ℝ) • (act (mapMat f) x - 1) = act (jumpTo f) x
      rw [one_smul, act_jumpTo hN']
    · rw [total, Finset.smul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      change M • (act K x - 1) = M • act (K - 1) x
      rw [act_sub, act_one hN]
  rw [← e]
  exact h7

theorem dual_moves (hN : m + 1 < N) (hN' : 2 < N) {K : Matrix (Steps m) (Steps m) ℝ}
    (hK : OrderMove K) (M : ℝ) : Dual (fun _ : RingHeight N ↦ 1) (grow N + M • total N (K - 1))
      (sink N + M • total N (K - 1)) := by
  have h1 : Dual (fun _ : RingHeight N ↦ 1) (grow N) (sink N) := by
    rw [← total_raise_transpose hN']
    exact dual_total hN' (jumpTo_sameEnds sameEnds_raise)
  have h2 := dual_total (N := N) hN ((orderMove_one m).balanced_sub hK).sameEnds
  rw [Matrix.transpose_sub, hK.symm, Matrix.transpose_one] at h2
  exact h1.add (h2.smul M)

theorem summable_moves (hN : m + 1 < N) (hN' : 2 < N) {K : Matrix (Steps m) (Steps m) ℝ}
    (hK : OrderMove K) (M : ℝ) :
    Summable fun h ↦ (1 : ℝ) * (grow N + M • total N (K - 1)) front h := by
  have h0 : Summable fun h : RingHeight N ↦ front h - front h := by
    simp only [sub_self]
    exact summable_zero
  have hB := (orderMove_one m).balanced_sub hK
  have h1 : Summable fun h ↦ grow N front h :=
    summable_total hN' (jumpTo_sameEnds sameEnds_raise) (jumpTo_row_sum raise) h0
  have h2 := summable_total (N := N) hN hB.sameEnds hB.row_sum h0
  refine (h1.add (h2.mul_left M)).congr fun h ↦ ?_
  rw [one_mul, moves_apply]

/-- A form that is not positive in each class is not positive on the ring. -/
theorem tsum_total_nonpos (hN : m + 1 < N) {W : Matrix (Steps m) (Steps m) ℝ} (hW : Balanced W)
    (hle : ∀ (o : Steps m) (F G : Steps m → ℝ), IncreasingOn o F → IncreasingOn o G →
      ∑ s with SameEnds o s, F s * (W *ᵥ G) s ≤ 0)
    {F G : RingHeight N → ℝ} (hF : Bdd F) (hF' : Monotone F) (hG' : Monotone G)
    (hG : Summable fun h ↦ G h - front h) : ∑' h, F h * total N W G h ≤ 0 := by
  rw [tsum_mul_total hN hW.sameEnds hW.row_sum hF hG]
  refine Finset.sum_nonpos fun x _ ↦ ?_
  have h2 : ∑' h, classMean (stepsAt m x h) (fun s ↦
      F (insertPath x s h) * act W x G (insertPath x s h)) = ∑' h, F h * act W x G h :=
    (tsum_classMean hN x (summable_bdd hF (summable_act hN hW.sameEnds hW.row_sum x hG))).2
  rw [← h2]
  refine tsum_nonpos fun h ↦ ?_
  have e : classMean (stepsAt m x h) (fun s ↦
      F (insertPath x s h) * act W x G (insertPath x s h)) = classMean (stepsAt m x h) fun s ↦
        F (insertPath x s h) * (W *ᵥ fun t ↦ G (insertPath x t h)) s :=
    classMean_congr fun s hs ↦ by rw [act_insertPath hN hW.sameEnds G hs]
  rw [e, classMean]
  exact div_nonpos_of_nonpos_of_nonneg (hle _ _ _ (increasingOn_insertPath hN hF' x h)
    (increasingOn_insertPath hN hG' x h)) (Nat.cast_nonneg _)

/-- **A move that loses more in each class makes `J` smaller.** -/
theorem J_moves_le (hN : m + 1 < N) (hN' : 2 < N) {K K' : Matrix (Steps m) (Steps m) ℝ}
    (hK : OrderMove K) (hK' : OrderMove K')
    (hle : ∀ (o : Steps m) (F G : Steps m → ℝ), IncreasingOn o F → IncreasingOn o G →
      ∑ s with SameEnds o s, F s * ((K' - K) *ᵥ G) s ≤ 0) {M : ℝ} (hM : 0 ≤ M)
    {l : List ((RingHeight N → ℝ) × ℝ)} {G : RingHeight N → ℝ} (hl : Tests l G) :
    J (fun _ ↦ 1) front (grow N + M • total N (K' - 1)) l G ≤
      J (fun _ ↦ 1) front (grow N + M • total N (K - 1)) l G := by
  refine J_le_J (dual_moves hN hN' hK M) (dual_moves hN hN' hK' M) (summable_moves hN hN' hK M)
    (summable_moves hN hN' hK' M) (keepsOrder_moves hN hN' sameEnds_raise below_raise hK hM)
    (keepsOrder_moves hN hN' sameEnds_lower below_lower hK' hM) ?_
    (fun p hp ↦ ⟨hl.factor p hp, ⟨(hl.factor p hp).1, hl.mono p hp, hl.nonneg p hp⟩, hl.time p hp⟩)
    ⟨hl.bdd_last, hl.mono_last, hl.nonneg_last⟩ ?_
  · intro F G hF hG hGa
    have hGa' : Summable fun h ↦ G h - front h := by
      simpa only [one_mul] using hGa
    have h1 := tsum_total_nonpos hN (hK.balanced_sub hK') hle hF.1 hF.2.1 hG.2.1 hGa'
    have e : ∑' h, (1 : ℝ) * (F h * ((grow N + M • total N (K - 1)) G h -
        (grow N + M • total N (K' - 1)) G h)) = M * -∑' h, F h * total N (K' - K) G h := by
      rw [← tsum_neg, ← tsum_mul_left]
      refine tsum_congr fun h ↦ ?_
      rw [moves_apply, moves_apply, ← sub_sub_sub_cancel_right K' K 1, total_sub (K' - 1) (K - 1),
        LinearMap.sub_apply, Pi.sub_apply]
      ring
    rw [e]
    exact mul_nonneg hM (neg_nonneg.2 h1)
  · simpa only [one_mul] using hl.near_last

/-- **The strong move lies between no move and the uniform mean over the class.**  For increasing
test functions, at one time or several, `J` for growth with strong moves at rate `M` is at least the
value for growth with window moves at the same rate, and at most the value for growth alone. -/
theorem strong_between (hN : m + 1 < N) (hN' : 2 < N) {M : ℝ} (hM : 0 ≤ M)
    {l : List ((RingHeight N → ℝ) × ℝ)} {G : RingHeight N → ℝ} (hl : Tests l G) :
    J (fun _ ↦ 1) front (grow N + M • total N (meanMat m - 1)) l G ≤
        J (fun _ ↦ 1) front (grow N + M • total N (strong m - 1)) l G ∧
      J (fun _ ↦ 1) front (grow N + M • total N (strong m - 1)) l G ≤
        J (fun _ ↦ 1) front (grow N) l G := by
  refine ⟨J_moves_le hN hN' (orderMove_strong m) (orderMove_mean m)
    (fun _ _ _ hF hG ↦ sum_mean_sub_strong_nonpos hF hG) hM hl, ?_⟩
  have h := J_moves_le hN hN' (orderMove_one m) (orderMove_strong m)
    (fun _ _ _ hF hG ↦ sum_strong_sub_one_nonpos hF hG) hM hl
  rwa [total_sub (1 : Matrix (Steps m) (Steps m) ℝ) 1, sub_self, smul_zero, add_zero] at h

end Ring

end FiniteRangeExclusion.Growth.Window
