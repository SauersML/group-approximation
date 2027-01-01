/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FiniteRangeExclusion.Growth.Window.Squeeze
public import Mathlib.Analysis.Real.Sqrt

/-!
# A balanced perturbation is bounded by the energy of the flips

`changed_holds`: for a balanced matrix `V` and every square summable complex function `G` on the
heights of a ring, the form `∑ conj (G h) * (V G) h`, summed over all windows, is at most a constant
times the sum of `|G (flip h) - G h| ^ 2` over all flips in all windows.  The constant depends on the
window only.

In one class of paths: both factors may be replaced by their differences to a fixed path, any two paths
of a class are joined by a bounded number of flips, and each difference over a flip is at most the
square root of the energy of the class.
-/

@[expose] public section

set_option autoImplicit false

open Finset Matrix

namespace FiniteRangeExclusion.Growth.Window

variable {N m : ℕ}

/-! ### In one class -/

/-- The energy of the flips at a path. -/
noncomputable def flipEnergy (φ : Steps m → ℂ) (s : Steps m) : ℝ :=
  ∑ j : Fin m, ‖φ (flip j s) - φ s‖ ^ 2

theorem flipEnergy_nonneg (φ : Steps m → ℂ) (s : Steps m) : 0 ≤ flipEnergy φ s :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- **The form of a perturbation in one class is at most a constant times the energy.** -/
theorem norm_form_le {L : ℕ} (hL : WordBound m L) {V : Matrix (Steps m) (Steps m) ℝ}
    (hV : Balanced V) (o : Steps m) (φ : Steps m → ℂ) :
    ‖classMean o fun s ↦ (starRingEnd ℂ) (φ s) * ∑ t, (V s t : ℂ) * φ t‖ ≤
      mass V * ((L : ℝ) * L) * Fintype.card (Steps m) * classMean o (flipEnergy φ) := by
  obtain ⟨S, hS⟩ : ∃ S : ℝ, S = ∑ s with SameEnds o s, flipEnergy φ s := ⟨_, rfl⟩
  have hS0 : 0 ≤ S := by
    rw [hS]
    exact Finset.sum_nonneg fun s _ ↦ flipEnergy_nonneg φ s
  have h1 : ∀ (w : Steps m) (j : Fin m), SameEnds o w → ‖φ (flip j w) - φ w‖ ≤ √S := by
    intro w j hw
    have h2 : ‖φ (flip j w) - φ w‖ ^ 2 ≤ flipEnergy φ w :=
      Finset.single_le_sum (f := fun j ↦ ‖φ (flip j w) - φ w‖ ^ 2) (fun _ _ ↦ sq_nonneg _)
        (mem_univ j)
    have h3 : flipEnergy φ w ≤ S := by
      rw [hS]
      exact Finset.single_le_sum (f := flipEnergy φ) (fun s _ ↦ flipEnergy_nonneg φ s)
        (mem_filter.2 ⟨mem_univ w, hw⟩)
    exact (le_abs_self _).trans (Real.abs_le_sqrt (h2.trans h3))
  have h2 : ∀ s t, SameEnds o s → SameEnds o t → ‖φ s - φ t‖ ≤ L * √S := by
    intro s t hs ht
    obtain ⟨u, h3, h4⟩ := hL.connect (ht.symm.trans hs)
    have h5 := norm_run_sub_le (Real.sqrt_nonneg S) h1 u ht
    rw [h4] at h5
    exact h5.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 h3) (Real.sqrt_nonneg S))
  have h3 : ∀ s t, SameEnds o s → SameEnds o t →
      ‖(starRingEnd ℂ) (φ s) - (starRingEnd ℂ) (φ t)‖ ≤ L * √S := by
    intro s t hs ht
    rw [← map_sub, RCLike.norm_conj]
    exact h2 s t hs ht
  have h4 := norm_classMean_le (v := fun s t ↦ (V s t : ℂ))
    (fun s t h ↦ hV.sameEnds s t fun e ↦ h (by
      change ((V s t : ℝ) : ℂ) = 0
      rw [e, Complex.ofReal_zero]))
    (fun s ↦ by
      change ∑ t, ((V s t : ℝ) : ℂ) = 0
      rw [← Complex.ofReal_sum, hV.row_sum, Complex.ofReal_zero])
    (fun t ↦ by
      change ∑ s, ((V s t : ℝ) : ℂ) = 0
      rw [← Complex.ofReal_sum, hV.col_sum, Complex.ofReal_zero]) o
    (F := fun s ↦ (starRingEnd ℂ) (φ s)) h3 h2
  have e1 : ∑ s, ∑ t, ‖((V s t : ℝ) : ℂ)‖ = mass V :=
    Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun t _ ↦ Complex.norm_real _
  have e2 : (L : ℝ) * √S * (L * √S) = L * L * S := by
    have h5 := Real.mul_self_sqrt hS0
    calc (L : ℝ) * √S * (L * √S) = L * L * (√S * √S) := by ring
      _ = L * L * S := by rw [h5]
  rw [e1, e2] at h4
  -- the sum over the class is at most the number of all paths times the mean
  have h5 : (0 : ℝ) < (#{s : Steps m | SameEnds o s} : ℝ) :=
    Nat.cast_pos.2 (Finset.card_pos.2 ⟨o, mem_filter.2 ⟨mem_univ o, SameEnds.refl o⟩⟩)
  have h6 : S ≤ Fintype.card (Steps m) * classMean o (flipEnergy φ) := by
    have h7 : classMean o (flipEnergy φ) = S / (#{s : Steps m | SameEnds o s} : ℝ) := by
      rw [hS]
      rfl
    have h8 : (#{s : Steps m | SameEnds o s} : ℝ) ≤ Fintype.card (Steps m) :=
      Nat.cast_le.2 (Finset.card_le_univ _)
    calc S = (#{s : Steps m | SameEnds o s} : ℝ) * classMean o (flipEnergy φ) := by
          rw [h7, mul_div_cancel₀ S h5.ne']
      _ ≤ Fintype.card (Steps m) * classMean o (flipEnergy φ) := by
          refine mul_le_mul_of_nonneg_right h8 ?_
          rw [h7]
          exact div_nonneg hS0 h5.le
  refine h4.trans ?_
  have h7 : 0 ≤ mass V * ((L : ℝ) * L) :=
    mul_nonneg (mass_nonneg V) (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  calc mass V * ((L : ℝ) * L * S) = mass V * ((L : ℝ) * L) * S := by ring
    _ ≤ mass V * ((L : ℝ) * L) * (Fintype.card (Steps m) * classMean o (flipEnergy φ)) :=
        mul_le_mul_of_nonneg_left h6 h7
    _ = mass V * ((L : ℝ) * L) * Fintype.card (Steps m) * classMean o (flipEnergy φ) := by ring

/-! ### On the ring -/

section Ring

variable [NeZero N]

/-- A matrix in the window acts on complex functions. -/
noncomputable def actC (K : Matrix (Steps m) (Steps m) ℝ) (x : ZMod N) (G : RingHeight N → ℂ)
    (h : RingHeight N) : ℂ :=
  ∑ s, (K (stepsAt m x h) s : ℂ) * G (insertPath x s h)

theorem actC_insertPath (hN : m + 1 < N) {K : Matrix (Steps m) (Steps m) ℝ}
    (hK : ∀ s t, K s t ≠ 0 → SameEnds s t) (G : RingHeight N → ℂ) {x : ZMod N} {s : Steps m}
    {h : RingHeight N} (e : SameEnds (stepsAt m x h) s) :
    actC K x G (insertPath x s h) = ∑ t, (K s t : ℂ) * G (insertPath x t h) := by
  rw [actC, stepsAt_insertPath hN e]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  by_cases h1 : K s t = 0
  · rw [h1, Complex.ofReal_zero, zero_mul, zero_mul]
  · rw [insertPath_insertPath hN e (hK s t h1)]

/-- The sum over all heights is the sum of the means over the classes, for complex functions. -/
theorem tsum_classMean_complex (hN : m + 1 < N) (x : ZMod N) {f : RingHeight N → ℂ}
    (hf : Summable f) :
    (Summable fun h ↦ classMean (stepsAt m x h) fun s ↦ f (insertPath x s h)) ∧
      ∑' h, classMean (stepsAt m x h) (fun s ↦ f (insertPath x s h)) = ∑' h, f h := by
  have h1 := tsum_classMean hN x (Complex.reCLM.summable hf)
  have h2 := tsum_classMean hN x (Complex.imCLM.summable hf)
  have e1 : ∀ h, (classMean (stepsAt m x h) fun s ↦ f (insertPath x s h)).re =
      classMean (stepsAt m x h) fun s ↦ (f (insertPath x s h)).re := by
    intro h
    rw [classMean, classMean, ← Complex.ofReal_natCast, Complex.div_ofReal_re, Complex.re_sum]
  have e2 : ∀ h, (classMean (stepsAt m x h) fun s ↦ f (insertPath x s h)).im =
      classMean (stepsAt m x h) fun s ↦ (f (insertPath x s h)).im := by
    intro h
    rw [classMean, classMean, ← Complex.ofReal_natCast, Complex.div_ofReal_im, Complex.im_sum]
  have h3 : HasSum (fun h ↦ classMean (stepsAt m x h) fun s ↦ f (insertPath x s h))
      (∑' h, f h) := by
    rw [Complex.hasSum_iff]
    constructor
    · simp only [e1]
      have h4 := h1.1.hasSum
      rw [h1.2] at h4
      rw [Complex.re_tsum hf]
      exact h4
    · simp only [e2]
      have h4 := h2.1.hasSum
      rw [h2.2] at h4
      rw [Complex.im_tsum hf]
      exact h4
  exact ⟨h3.summable, h3.tsum_eq⟩

/-- The value at the new height, squared and summed over all heights, is finite. -/
theorem summable_act_sq (hN : m + 1 < N) {K : Matrix (Steps m) (Steps m) ℝ}
    (hK : ∀ s t, K s t ≠ 0 → SameEnds s t) (x : ZMod N) {G : RingHeight N → ℂ}
    (hG : Summable fun h ↦ ‖G h‖ ^ 2) : Summable fun h ↦ act K x (fun h ↦ ‖G h‖ ^ 2) h := by
  have h1 := (tsum_act hN hK x (g := fun _ ↦ 1) ⟨1, fun _ ↦ le_of_eq abs_one⟩ hG).1
  simpa only [one_mul] using h1

theorem summable_form (hN : m + 1 < N) {V : Matrix (Steps m) (Steps m) ℝ} (hV : Balanced V)
    (x : ZMod N) {G : RingHeight N → ℂ} (hG : Summable fun h ↦ ‖G h‖ ^ 2) :
    Summable fun h ↦ (starRingEnd ℂ) (G h) * actC V x G h := by
  have hK : ∀ s t, (V.map fun r ↦ |r|) s t ≠ 0 → SameEnds s t := fun s t h ↦
    hV.sameEnds s t fun h2 ↦ h (by rw [Matrix.map_apply, h2, abs_zero])
  have h1 := (hG.mul_left (mass V)).add (summable_act_sq hN hK x hG)
  refine Summable.of_norm_bounded h1 fun h ↦ ?_
  rw [norm_mul, RCLike.norm_conj]
  have h2 : ‖actC V x G h‖ ≤ ∑ s, |V (stepsAt m x h) s| * ‖G (insertPath x s h)‖ := by
    refine norm_sum_le_of_le _ fun s _ ↦ ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have h3 : ∀ s, ‖G h‖ * (|V (stepsAt m x h) s| * ‖G (insertPath x s h)‖) ≤
      |V (stepsAt m x h) s| * ‖G h‖ ^ 2 + |V (stepsAt m x h) s| * ‖G (insertPath x s h)‖ ^ 2 := by
    intro s
    have h4 : ‖G h‖ * ‖G (insertPath x s h)‖ ≤ ‖G h‖ ^ 2 + ‖G (insertPath x s h)‖ ^ 2 := by
      nlinarith [sq_nonneg (‖G h‖ - ‖G (insertPath x s h)‖), sq_nonneg ‖G h‖,
        sq_nonneg ‖G (insertPath x s h)‖]
    have h5 := mul_le_mul_of_nonneg_left h4 (abs_nonneg (V (stepsAt m x h) s))
    linarith
  calc ‖G h‖ * ‖actC V x G h‖
      ≤ ‖G h‖ * ∑ s, |V (stepsAt m x h) s| * ‖G (insertPath x s h)‖ :=
        mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
    _ ≤ ∑ s, (|V (stepsAt m x h) s| * ‖G h‖ ^ 2 +
          |V (stepsAt m x h) s| * ‖G (insertPath x s h)‖ ^ 2) := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun s _ ↦ h3 s
    _ = (∑ s, |V (stepsAt m x h) s|) * ‖G h‖ ^ 2 +
          act (V.map fun r ↦ |r|) x (fun h ↦ ‖G h‖ ^ 2) h := by
        rw [Finset.sum_add_distrib, Finset.sum_mul]
        rfl
    _ ≤ mass V * ‖G h‖ ^ 2 + act (V.map fun r ↦ |r|) x (fun h ↦ ‖G h‖ ^ 2) h :=
        add_le_add (mul_le_mul_of_nonneg_right (row_le_mass V _) (sq_nonneg _)) le_rfl

/-- The energy of the flips in the window at `x`. -/
noncomputable def windowEnergy (m : ℕ) (x : ZMod N) (G : RingHeight N → ℂ) (h : RingHeight N) : ℝ :=
  ∑ j : Fin m, ‖G (insertPath x (flip j (stepsAt m x h)) h) - G h‖ ^ 2

theorem windowEnergy_insertPath (hN : m + 1 < N) (G : RingHeight N → ℂ) {x : ZMod N} {s : Steps m}
    {h : RingHeight N} (e : SameEnds (stepsAt m x h) s) :
    windowEnergy m x G (insertPath x s h) = flipEnergy (fun s ↦ G (insertPath x s h)) s := by
  rw [windowEnergy, stepsAt_insertPath hN e]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [insertPath_insertPath hN e (sameEnds_flip j s)]

theorem mapMat_sameEnds {f : Steps m → Steps m} (h1 : ∀ s, SameEnds s (f s)) (s t : Steps m)
    (h : mapMat f s t ≠ 0) : SameEnds s t := by
  by_contra h2
  have h3 : f s ≠ t := fun e ↦ h2 (e ▸ h1 s)
  exact h (if_neg h3)

theorem summable_windowEnergy (hN : m + 1 < N) (x : ZMod N) {G : RingHeight N → ℂ}
    (hG : Summable fun h ↦ ‖G h‖ ^ 2) : Summable fun h ↦ windowEnergy m x G h := by
  refine summable_sum fun j _ ↦ ?_
  have h1 := summable_act_sq hN (mapMat_sameEnds (sameEnds_flip j)) x hG
  refine Summable.of_nonneg_of_le (fun h ↦ sq_nonneg _) (fun h ↦ ?_)
    ((h1.mul_left 2).add (hG.mul_left 2))
  have e : act (mapMat (flip j)) x (fun h ↦ ‖G h‖ ^ 2) h =
      ‖G (insertPath x (flip j (stepsAt m x h)) h)‖ ^ 2 :=
    mapMat_mulVec (flip j) (fun s ↦ ‖G (insertPath x s h)‖ ^ 2) (stepsAt m x h)
  rw [e]
  obtain ⟨p, hp⟩ : ∃ p : ℝ, p = ‖G (insertPath x (flip j (stepsAt m x h)) h)‖ := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = ‖G h‖ := ⟨_, rfl⟩
  have h2 := norm_sub_le (G (insertPath x (flip j (stepsAt m x h)) h)) (G h)
  have h3 := pow_le_pow_left₀ (norm_nonneg _) h2 2
  rw [← hp, ← hq] at h3 ⊢
  refine h3.trans ?_
  nlinarith [sq_nonneg (p - q)]

/-- **The perturbation in one window, summed over all heights.** -/
theorem norm_tsum_form_le {L : ℕ} (hL : WordBound m L) (hN : m + 1 < N)
    {V : Matrix (Steps m) (Steps m) ℝ} (hV : Balanced V) (x : ZMod N) {G : RingHeight N → ℂ}
    (hG : Summable fun h ↦ ‖G h‖ ^ 2) :
    ‖∑' h, (starRingEnd ℂ) (G h) * actC V x G h‖ ≤
      mass V * ((L : ℝ) * L) * Fintype.card (Steps m) * ∑' h, windowEnergy m x G h := by
  have h1 := tsum_classMean_complex hN x (summable_form hN hV x hG)
  have h2 := tsum_classMean hN x (summable_windowEnergy hN x hG)
  have e1 : ∀ h, classMean (stepsAt m x h) (fun s ↦
      (starRingEnd ℂ) (G (insertPath x s h)) * actC V x G (insertPath x s h)) =
      classMean (stepsAt m x h) fun s ↦ (starRingEnd ℂ) (G (insertPath x s h)) *
        ∑ t, (V s t : ℂ) * G (insertPath x t h) := by
    intro h
    rw [classMean, classMean]
    congr 1
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    rw [actC_insertPath hN hV.sameEnds G (mem_filter.1 hs).2]
  have e2 : ∀ h, classMean (stepsAt m x h) (fun s ↦ windowEnergy m x G (insertPath x s h)) =
      classMean (stepsAt m x h) (flipEnergy fun s ↦ G (insertPath x s h)) := fun h ↦
    classMean_congr fun s hs ↦ windowEnergy_insertPath hN G hs
  simp only [e1] at h1
  simp only [e2] at h2
  rw [← h1.2, ← h2.2, ← tsum_mul_left]
  exact tsum_of_norm_bounded (h2.1.mul_left _).hasSum fun h ↦
    norm_form_le hL hV (stepsAt m x h) fun s ↦ G (insertPath x s h)

/-- **The perturbation is bounded by the energy of the flips**, see `Statement.changed`. -/
theorem changed_holds : Statement.changed := by
  intro m V hV
  obtain ⟨L, hL⟩ := exists_wordBound m
  refine ⟨mass V * ((L : ℝ) * L) * Fintype.card (Steps m),
    mul_nonneg (mul_nonneg (mass_nonneg V) (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))
      (Nat.cast_nonneg _), ?_⟩
  intro N _ hN G hG
  have e1 : ∀ h, (starRingEnd ℂ) (G h) *
      ∑ x : ZMod N, ∑ s, (V (stepsAt m x h) s : ℂ) * G (insertPath x s h) =
        ∑ x : ZMod N, (starRingEnd ℂ) (G h) * actC V x G h := fun h ↦ Finset.mul_sum _ _ _
  have e2 : ∀ h, ∑ x : ZMod N, ∑ j : Fin m,
      ‖G (insertPath x (flip j (stepsAt m x h)) h) - G h‖ ^ 2 =
        ∑ x : ZMod N, windowEnergy m x G h := fun h ↦ rfl
  simp only [e1, e2]
  rw [Summable.tsum_finsetSum fun x _ ↦ summable_form hN hV x hG,
    Summable.tsum_finsetSum fun x _ ↦ summable_windowEnergy hN x hG, Finset.mul_sum]
  exact norm_sum_le_of_le _ fun x _ ↦ norm_tsum_form_le hL hN hV x hG

end Ring

end FiniteRangeExclusion.Growth.Window
