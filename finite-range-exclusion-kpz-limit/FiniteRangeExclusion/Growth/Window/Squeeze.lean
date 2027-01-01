/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FiniteRangeExclusion.Growth.Window.Between
public import FiniteRangeExclusion.Growth.Window.Dominate
public import FiniteRangeExclusion.Growth.Sign.Derivative

/-!
# Order of the perturbed rule, and the squeeze (4.1)

`ordered_holds`: the rule in which minima rise at rate one and every window makes the strong move at
rate `M` still keeps order after a perturbation `k V` with `|k| ≤ k₀ M`, and so does its adjoint.  The
strong move and the perturbation together are one order preserving map in each window.

`squeezed_holds`: so `J` for this rule lies between its values for the two rules without `V` in which
the rate `M` is changed by `C |k|`.  There is no derivative in `k` and no path in the plane of the two
rates: the two rules are compared directly, by the order and the inequality (2.1).
-/

@[expose] public section

set_option autoImplicit false

open Finset Matrix

namespace FiniteRangeExclusion.Growth.Window

open Sign (Op Bdd Dual Factor J)

variable {N m : ℕ}

/-! ### Maps of paths as matrices -/

/-- The matrix of a map of the paths. -/
def mapMat (f : Steps m → Steps m) : Matrix (Steps m) (Steps m) ℝ :=
  Matrix.of fun s t ↦ if f s = t then 1 else 0

theorem mapMat_mulVec (f : Steps m → Steps m) (φ : Steps m → ℝ) (s : Steps m) :
    (mapMat f *ᵥ φ) s = φ (f s) := by
  change ∑ t, (if f s = t then (1 : ℝ) else 0) * φ t = φ (f s)
  rw [Finset.sum_eq_single (f s)]
  · rw [if_pos rfl, one_mul]
  · intro t _ ht
    rw [if_neg ht.symm, zero_mul]
  · intro h
    exact absurd (mem_univ _) h

theorem jumpTo_eq (f : Steps m → Steps m) : jumpTo f = mapMat f - 1 := by
  ext s t
  change (if f s = t then (1 : ℝ) else 0) - (if s = t then 1 else 0) =
    (if f s = t then (1 : ℝ) else 0) - (1 : Matrix (Steps m) (Steps m) ℝ) s t
  rw [Matrix.one_apply]

theorem mapMat_nonneg (f : Steps m → Steps m) (s t : Steps m) : 0 ≤ mapMat f s t := by
  change (0 : ℝ) ≤ if f s = t then 1 else 0
  split_ifs
  · exact zero_le_one
  · exact le_rfl

theorem mapMat_row_sum (f : Steps m → Steps m) (s : Steps m) : ∑ t, mapMat f s t = 1 := by
  have h := mapMat_mulVec f (fun _ ↦ 1) s
  have e : (mapMat f *ᵥ fun _ ↦ (1 : ℝ)) s = ∑ t, mapMat f s t * 1 := rfl
  rw [e] at h
  simpa only [mul_one] using h

/-- A map of the paths that respects the order of all paths keeps order. -/
theorem keepsOrder_mapMat {f : Steps m → Steps m} (h1 : ∀ s, SameEnds s (f s))
    (h2 : ∀ (a b : ℤ) (s t : Steps m), Below a s b t → Below a (f s) b (f t)) :
    KeepsOrder (mapMat f) := by
  intro a b s t φ ψ _ hst _ _ hd
  rw [mapMat_mulVec, mapMat_mulVec]
  exact hd _ _ (h1 s) (h1 t) (h2 a b s t hst)

theorem raise_eq (s : Steps 1) : raise s = hit (0, true) s :=
  (hit_true 0 s).symm

theorem lower_eq (s : Steps 1) : lower s = hit (0, false) s :=
  (hit_false 0 s).symm

/-! ### Order of the rules -/

section Order

variable [NeZero N]

theorem act_jumpTo (hN : m + 1 < N) (f : Steps m → Steps m) (x : ZMod N) :
    act (jumpTo f) x = act (mapMat f) x - 1 := by
  rw [jumpTo_eq, act_sub, act_one hN]

/-- **Order of the rule with one map and a perturbed strong move in each window.** -/
theorem keepsOrder_rule (hN : m + 1 < N) (hN' : 2 < N) {f : Steps 1 → Steps 1}
    (h1 : ∀ s, SameEnds s (f s))
    (h2 : ∀ (a b : ℤ) (s t : Steps 1), Below a s b t → Below a (f s) b (f t))
    {V : Matrix (Steps m) (Steps m) ℝ} (hV : Balanced V) {k₀ : ℝ} (hk₀ : 0 < k₀)
    (h3 : ∀ k : ℝ, |k| ≤ k₀ → KeepsOrder (strong m + k • V) ∧ ∀ s t, 0 ≤ (strong m + k • V) s t)
    {M k : ℝ} (hk : |k| ≤ k₀ * M) :
    Sign.KeepsOrder (total N (jumpTo f) + M • total N (strong m - 1) + k • total N V) := by
  have hM : 0 ≤ M := by
    by_contra h
    exact absurd ((abs_nonneg k).trans hk) (not_le.2 (mul_neg_of_pos_of_neg hk₀ (not_le.1 h)))
  -- the perturbation is a fixed small multiple of the strong move
  obtain ⟨κ, hκ, hκ'⟩ : ∃ κ : ℝ, |κ| ≤ k₀ ∧ M * κ = k := by
    rcases hM.eq_or_lt with h | h
    · rw [← h, mul_zero] at hk
      refine ⟨0, by rw [abs_zero]; exact hk₀.le, ?_⟩
      rw [mul_zero]
      exact (abs_eq_zero.1 (le_antisymm hk (abs_nonneg k))).symm
    · refine ⟨k / M, ?_, mul_div_cancel₀ k h.ne'⟩
      rw [abs_div, abs_of_pos h]
      exact (div_le_iff₀ h).2 hk
  obtain ⟨h4, h5⟩ := h3 κ hκ
  have h6 : ∀ s, ∑ t, (strong m + κ • V) s t = 1 := by
    intro s
    have e : ∀ t, (strong m + κ • V) s t = strong m s t + κ * V s t := fun t ↦ rfl
    rw [Finset.sum_congr rfl fun t _ ↦ e t, Finset.sum_add_distrib, ← Finset.mul_sum, hV.row_sum,
      mul_zero, add_zero, strong_row_sum]
  let A : ZMod N ⊕ ZMod N → Op (RingHeight N) :=
    Sum.elim (fun x ↦ act (mapMat f) x) fun x ↦ act (strong m + κ • V) x
  let r : ZMod N ⊕ ZMod N → ℝ := Sum.elim (fun _ ↦ 1) fun _ ↦ M
  have hr : ∀ i ∈ (univ : Finset (ZMod N ⊕ ZMod N)), 0 ≤ r i := by
    rintro (x | x) _
    · exact zero_le_one
    · exact hM
  have hA : ∀ i ∈ (univ : Finset (ZMod N ⊕ ZMod N)), OrderOp 1 (A i) := by
    rintro (x | x) _
    · exact orderOp_act hN' (keepsOrder_mapMat h1 h2) (mapMat_nonneg f) (mapMat_row_sum f) x
    · exact orderOp_act hN h4 h5 h6 x
  have h7 := keepsOrder_of_sum univ hr hA
  have e : ∑ i : ZMod N ⊕ ZMod N, r i • (A i - 1) =
      total N (jumpTo f) + M • total N (strong m - 1) + k • total N V := by
    rw [Fintype.sum_sum_type, add_assoc]
    congr 1
    · refine Finset.sum_congr rfl fun x _ ↦ ?_
      change (1 : ℝ) • (act (mapMat f) x - 1) = act (jumpTo f) x
      rw [one_smul, act_jumpTo hN']
    · rw [total, total, Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      change M • (act (strong m + κ • V) x - 1) = M • act (strong m - 1) x + k • act V x
      rw [act_add, act_smul, act_sub, act_one hN, ← hκ', mul_smul, ← smul_add]
      congr 1
      abel
  rw [← e]
  exact h7

/-! ### Adjoints -/

/-- A number for a step: one if it goes up. -/
def upNum (b : Bool) : ℝ := if b then 1 else 0

/-- The transposed matrix of raising and the matrix of lowering differ on the diagonal only. -/
theorem jumpTo_raise_transpose (s t : Steps 1) :
    (jumpTo raise)ᵀ s t = jumpTo lower s t + if s = t then upNum (s 0) - upNum (s 1) else 0 := by
  have key : ∀ s t : Steps 1, ((if raise t = s then 1 else 0) - if t = s then 1 else 0 : ℤ) =
      ((if lower s = t then 1 else 0) - if s = t then 1 else 0) +
        if s = t then (if s 0 then 1 else 0) - (if s 1 then 1 else 0) else 0 := by
    decide
  have h := key s t
  change ((if raise t = s then 1 else 0) - if t = s then 1 else 0 : ℝ) =
    ((if lower s = t then 1 else 0) - if s = t then 1 else 0) +
      if s = t then (if s 0 then 1 else 0) - (if s 1 then 1 else 0) else 0
  exact_mod_cast h

/-- On the ring there are as many minima as maxima, so the adjoint of growing is sinking. -/
theorem total_raise_transpose (hN : 2 < N) : total N (jumpTo raise)ᵀ = sink N := by
  refine LinearMap.ext fun F ↦ funext fun h ↦ ?_
  rw [sink, total_apply, total_apply]
  have h1 : ∀ x : ZMod N, act (jumpTo raise)ᵀ x F h = act (jumpTo lower) x F h +
      (upNum (decide (Loops.Up h.1 (x + ((0 : ℕ) : ZMod N)))) -
        upNum (decide (Loops.Up h.1 (x + ((1 : ℕ) : ZMod N))))) * F h := by
    intro x
    change ∑ s, (jumpTo raise)ᵀ (stepsAt 1 x h) s * F (insertPath x s h) =
      ∑ s, jumpTo lower (stepsAt 1 x h) s * F (insertPath x s h) +
        (upNum (stepsAt 1 x h 0) - upNum (stepsAt 1 x h 1)) * F h
    have h2 : ∑ s, (if stepsAt 1 x h = s then
        upNum (stepsAt 1 x h 0) - upNum (stepsAt 1 x h 1) else 0) * F (insertPath x s h) =
          (upNum (stepsAt 1 x h 0) - upNum (stepsAt 1 x h 1)) * F h := by
      rw [Finset.sum_eq_single (stepsAt 1 x h)]
      · rw [if_pos rfl, insertPath_self hN]
      · intro s _ hs
        rw [if_neg hs.symm, zero_mul]
      · intro h3
        exact absurd (mem_univ _) h3
    rw [← h2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [jumpTo_raise_transpose, add_mul]
  have h2 : ∀ c : ZMod N, ∑ x : ZMod N, upNum (decide (Loops.Up h.1 (x + c))) =
      ∑ x : ZMod N, upNum (decide (Loops.Up h.1 x)) := fun c ↦
    Equiv.sum_comp (Equiv.addRight c) fun x ↦ upNum (decide (Loops.Up h.1 x))
  rw [Finset.sum_congr rfl fun x _ ↦ h1 x, Finset.sum_add_distrib, ← Finset.sum_mul,
    Finset.sum_sub_distrib, h2, h2, sub_self, zero_mul, add_zero]

theorem dual_total (hN : m + 1 < N) {K : Matrix (Steps m) (Steps m) ℝ}
    (hK : ∀ s t, K s t ≠ 0 → SameEnds s t) :
    Dual (fun _ : RingHeight N ↦ 1) (total N K) (total N Kᵀ) :=
  Dual.sum' univ fun x ↦ dual_act hN hK x

theorem jumpTo_sameEnds {f : Steps m → Steps m} (h1 : ∀ s, SameEnds s (f s)) (s t : Steps m)
    (h : jumpTo f s t ≠ 0) : SameEnds s t := by
  by_contra h2
  have h3 : f s ≠ t := fun e ↦ h2 (e ▸ h1 s)
  have h4 : s ≠ t := fun e ↦ h2 (e ▸ SameEnds.refl s)
  refine h ?_
  change (if f s = t then (1 : ℝ) else 0) - (if s = t then 1 else 0) = 0
  rw [if_neg h3, if_neg h4, sub_zero]

theorem jumpTo_row_sum (f : Steps m → Steps m) (s : Steps m) : ∑ t, jumpTo f s t = 0 := by
  have e : ∀ t, jumpTo f s t = mapMat f s t - (1 : Matrix (Steps m) (Steps m) ℝ) s t := by
    intro t
    rw [jumpTo_eq]
    rfl
  rw [Finset.sum_congr rfl fun t _ ↦ e t, Finset.sum_sub_distrib, mapMat_row_sum,
    Finset.sum_eq_single s (fun t _ ht ↦ Matrix.one_apply_ne ht.symm)
      fun h ↦ absurd (mem_univ s) h, Matrix.one_apply_eq, sub_self]

theorem sameEnds_raise (s : Steps 1) : SameEnds s (raise s) := by
  rw [raise_eq]
  exact sameEnds_hit _ s

theorem sameEnds_lower (s : Steps 1) : SameEnds s (lower s) := by
  rw [lower_eq]
  exact sameEnds_hit _ s

theorem below_raise (a b : ℤ) (s t : Steps 1) (h : Below a s b t) :
    Below a (raise s) b (raise t) := by
  rw [raise_eq, raise_eq]
  exact below_hit h _

theorem below_lower (a b : ℤ) (s t : Steps 1) (h : Below a s b t) :
    Below a (lower s) b (lower t) := by
  rw [lower_eq, lower_eq]
  exact below_hit h _

/-- The perturbed rule and its adjoint. -/
theorem dual_perturbed (hN : m + 1 < N) (hN' : 2 < N) {V : Matrix (Steps m) (Steps m) ℝ}
    (hV : Balanced V) (M k : ℝ) :
    Dual (fun _ : RingHeight N ↦ 1) (perturbed N V M k) (perturbedAdjoint N V M k) := by
  have h1 : Dual (fun _ : RingHeight N ↦ 1) (grow N) (sink N) := by
    rw [← total_raise_transpose hN']
    exact dual_total hN' (jumpTo_sameEnds sameEnds_raise)
  have h2 := dual_total (N := N) hN (balanced_strong_sub_one m).sameEnds
  rw [Matrix.transpose_sub, strong_transpose, Matrix.transpose_one] at h2
  exact (h1.add (h2.smul M)).add ((dual_total hN hV.sameEnds).smul k)

/-- **Lemma 3 on the ring**, see `Statement.ordered`. -/
theorem ordered_holds : Statement.ordered := by
  intro m V hV
  obtain ⟨k₁, h1, h2⟩ := keepsOrder_holds m V hV
  obtain ⟨k₂, h3, h4⟩ := keepsOrder_holds m Vᵀ hV.transpose
  refine ⟨min k₁ k₂, lt_min h1 h3, ?_⟩
  intro N _ hN hN' M k hk
  refine ⟨dual_perturbed hN hN' hV M k, ?_, ?_⟩
  · exact keepsOrder_rule hN hN' sameEnds_raise below_raise hV (lt_min h1 h3)
      (fun k hk ↦ h2 k (hk.trans (min_le_left _ _))) hk
  · exact keepsOrder_rule hN hN' sameEnds_lower below_lower hV.transpose (lt_min h1 h3)
      (fun k hk ↦ h4 k (hk.trans (min_le_right _ _))) hk

/-! ### The squeeze -/

theorem perturbed_apply (V : Matrix (Steps m) (Steps m) ℝ) (M k : ℝ) (G : RingHeight N → ℝ)
    (h : RingHeight N) : perturbed N V M k G h =
      grow N G h + M * total N (strong m - 1) G h + k * total N V G h :=
  rfl

theorem summable_perturbed (hN : m + 1 < N) (hN' : 2 < N) {V : Matrix (Steps m) (Steps m) ℝ}
    (hV : Balanced V) (M k : ℝ) : Summable fun h ↦ (1 : ℝ) * perturbed N V M k front h := by
  have h0 : Summable fun h : RingHeight N ↦ front h - front h := by
    simp only [sub_self]
    exact summable_zero
  have hB := balanced_strong_sub_one m
  have h1 : Summable fun h ↦ grow N front h :=
    summable_total hN' (jumpTo_sameEnds sameEnds_raise) (jumpTo_row_sum raise) h0
  have h2 := summable_total (N := N) hN hB.sameEnds hB.row_sum h0
  have h3 := summable_total (N := N) hN hV.sameEnds hV.row_sum h0
  refine ((h1.add (h2.mul_left M)).add (h3.mul_left k)).congr fun h ↦ ?_
  rw [one_mul, perturbed_apply]

/-- **Less of the strong move and another perturbation make `J` larger**, if the change of the
perturbation is small against the change of the strong move. -/
theorem J_perturbed_le (hN : m + 1 < N) (hN' : 2 < N) {V : Matrix (Steps m) (Steps m) ℝ}
    (hV : Balanced V) {C : ℝ}
    (hC : ∀ F G : RingHeight N → ℝ, Bdd F → Monotone F → Monotone G →
      (Summable fun h ↦ G h - front h) →
        |∑' h, F h * total N V G h| ≤ C * -∑' h, F h * total N (strong m - 1) G h) (hC0 : 0 < C)
    {M₁ M₂ k₁ k₂ : ℝ} (o₁ : Sign.KeepsOrder (perturbed N V M₁ k₁))
    (o₂ : Sign.KeepsOrder (perturbedAdjoint N V M₂ k₂)) (h12 : C * |k₁ - k₂| ≤ M₂ - M₁)
    {l : List ((RingHeight N → ℝ) × ℝ)} {G : RingHeight N → ℝ} (hl : Tests l G) :
    J (fun _ ↦ 1) front (perturbed N V M₂ k₂) l G ≤
      J (fun _ ↦ 1) front (perturbed N V M₁ k₁) l G := by
  have hB := balanced_strong_sub_one m
  refine J_le_J (dual_perturbed hN hN' hV M₁ k₁) (dual_perturbed hN hN' hV M₂ k₂)
    (summable_perturbed hN hN' hV M₁ k₁) (summable_perturbed hN hN' hV M₂ k₂) o₁ o₂ ?_
    (fun p hp ↦ ⟨hl.factor p hp, ⟨(hl.factor p hp).1, hl.mono p hp, hl.nonneg p hp⟩, hl.time p hp⟩)
    ⟨hl.bdd_last, hl.mono_last, hl.nonneg_last⟩ ?_
  · intro F G hF hG hGa
    have hGa' : Summable fun h ↦ G h - front h := by
      simpa only [one_mul] using hGa
    have s1 := summable_bdd hF.1 (summable_total hN hB.sameEnds hB.row_sum hGa')
    have s2 := summable_bdd hF.1 (summable_total hN hV.sameEnds hV.row_sum hGa')
    have h1 := hC F G hF.1 hF.2.1 hG.2.1 hGa'
    obtain ⟨b, hb⟩ : ∃ b : ℝ, b = -∑' h, F h * total N (strong m - 1) G h := ⟨_, rfl⟩
    obtain ⟨v, hv⟩ : ∃ v : ℝ, v = ∑' h, F h * total N V G h := ⟨_, rfl⟩
    rw [← hb, ← hv] at h1
    have e : ∑' h, (1 : ℝ) * (F h * (perturbed N V M₁ k₁ G h - perturbed N V M₂ k₂ G h)) =
        (M₂ - M₁) * b + (k₁ - k₂) * v := by
      rw [hb, hv, ← tsum_neg, ← tsum_mul_left, ← tsum_mul_left,
        ← (s1.neg.mul_left (M₂ - M₁)).tsum_add (s2.mul_left (k₁ - k₂))]
      refine tsum_congr fun h ↦ ?_
      rw [perturbed_apply, perturbed_apply]
      ring
    rw [e]
    have h2 : |(k₁ - k₂) * v| ≤ |k₁ - k₂| * (C * b) := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
    have h3 := neg_abs_le ((k₁ - k₂) * v)
    have hb0 : 0 ≤ b := by
      by_contra h4
      exact absurd ((abs_nonneg _).trans h1) (not_le.2 (mul_neg_of_pos_of_neg hC0 (not_le.1 h4)))
    have h4 := mul_le_mul_of_nonneg_right h12 hb0
    linarith
  · simpa only [one_mul] using hl.near_last

/-- **The squeeze (4.1)**, see `Statement.squeezed`. -/
theorem squeezed_holds : Statement.squeezed := by
  intro m V hV
  obtain ⟨C, hC, h1⟩ := dominated_holds m V hV
  obtain ⟨k₀, hk₀, h2⟩ := ordered_holds m V hV
  refine ⟨C, k₀, hC, hk₀, ?_⟩
  intro N _ hN hN' M k hk hk' l G hl
  have h3 : 0 ≤ C * |k| := mul_nonneg hC.le (abs_nonneg k)
  have h4 : ∀ M' : ℝ, 0 ≤ M' → |(0 : ℝ)| ≤ k₀ * M' := fun M' hM' ↦ by
    rw [abs_zero]
    exact mul_nonneg hk₀.le hM'
  have h5 := h2 N hN hN' M k hk
  have h6 := h2 N hN hN' (M + C * |k|) 0 (h4 _ (by linarith))
  have h7 := h2 N hN hN' (M - C * |k|) 0 (h4 _ (by linarith))
  constructor
  · refine J_perturbed_le hN hN' hV (h1 N hN) hC h5.2.1 h6.2.2 ?_ hl
    rw [sub_zero]
    linarith
  · refine J_perturbed_le hN hN' hV (h1 N hN) hC h7.2.1 h5.2.2 ?_ hl
    rw [zero_sub, abs_neg]
    linarith

end Order

end FiniteRangeExclusion.Growth.Window
