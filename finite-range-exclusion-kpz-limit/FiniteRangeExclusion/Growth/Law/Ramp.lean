/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FiniteRangeExclusion.Growth.Law.Statement
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Normed.Group.Bounded
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# A smooth function with compact support is a multiple of a difference of two test functions

Let `f` be a Lipschitz function of finitely many heights that vanishes as soon as one of them has
absolute value at least `R`.  The mean of the heights, each of them first moved into `[-R, R]`,
grows at least as fast as a small multiple of `f` can fall.  So this mean, and the mean plus the
small multiple of `f`, are both increasing, and their difference is the multiple of `f`.
-/

@[expose] public section


set_option autoImplicit false

open Metric Set
open scoped ContDiff NNReal

namespace FiniteRangeExclusion.Growth.Law

/-- The number `t` moved into `[-R, R]`. -/
def clip (R t : ℝ) : ℝ :=
  max (-R) (min R t)

lemma clip_mono (R : ℝ) : Monotone (clip R) :=
  fun _ _ h ↦ max_le_max le_rfl (min_le_min le_rfl h)

lemma abs_clip_sub_clip_le (R s t : ℝ) : |clip R s - clip R t| ≤ |s - t| := by
  have h := ((LipschitzWith.id (α := ℝ)).const_min R).const_max (-R)
  have h' := h.dist_le_mul s t
  rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq] at h'
  exact h'

lemma clip_of_abs_le {R t : ℝ} (h : |t| ≤ R) : clip R t = t := by
  rw [clip, min_eq_right (abs_le.1 h).2, max_eq_right (abs_le.1 h).1]

lemma clip_of_le {R t : ℝ} (hR : 0 ≤ R) (h : R ≤ t) : clip R t = R := by
  rw [clip, min_eq_left h, max_eq_right (by linarith)]

lemma clip_of_ge {R t : ℝ} (hR : 0 ≤ R) (h : t ≤ -R) : clip R t = -R := by
  rw [clip, min_eq_right (by linarith), max_eq_left h]

variable {S : Type} [Fintype S]

/-- The mean of the clipped heights, on the scale from `0` to `1`, plus a multiple of `g`. -/
noncomputable def ramp (R : ℝ) (g : (S → ℝ) → ℝ) (z : S → ℝ) : ℝ :=
  (∑ s, (clip R (z s) + R) + g z) / (2 * R * Fintype.card S)

/-- A function that vanishes when one of the heights is large sees only the clipped heights. -/
lemma eq_clip {R : ℝ} (hR : 0 < R) {g : (S → ℝ) → ℝ}
    (h0 : ∀ z, (∃ s, R ≤ |z s|) → g z = 0) (z : S → ℝ) : g z = g fun s ↦ clip R (z s) := by
  by_cases h : ∃ s, R ≤ |z s|
  · obtain ⟨s, hs⟩ := h
    have hs' : R ≤ |clip R (z s)| := by
      rcases le_abs.1 hs with h | h
      · rw [clip_of_le hR.le h]
        exact le_abs_self R
      · rw [clip_of_ge hR.le (by linarith), abs_neg]
        exact le_abs_self R
    exact (h0 z ⟨s, hs⟩).trans (h0 (fun s ↦ clip R (z s)) ⟨s, hs'⟩).symm
  · have h' : ∀ s, |z s| ≤ R := fun s ↦ le_of_lt (not_le.1 fun hs ↦ h ⟨s, hs⟩)
    exact congrArg g (funext fun s ↦ (clip_of_abs_le (h' s)).symm)

variable [Nonempty S]

lemma ramp_mono {R : ℝ} (hR : 0 < R) {g : (S → ℝ) → ℝ} (hg : LipschitzWith 1 g)
    (h0 : ∀ z, (∃ s, R ≤ |z s|) → g z = 0) : Monotone (ramp R g) := by
  intro z z' hz
  have hn : ∀ s, 0 ≤ clip R (z' s) - clip R (z s) := fun s ↦ sub_nonneg.2 (clip_mono R (hz s))
  have hd : dist (fun s ↦ clip R (z s)) (fun s ↦ clip R (z' s)) ≤
      ∑ s, (clip R (z' s) - clip R (z s)) := by
    refine (dist_pi_le_iff (Finset.sum_nonneg fun s _ ↦ hn s)).2 fun s ↦ ?_
    have h1 : dist (clip R (z s)) (clip R (z' s)) = clip R (z' s) - clip R (z s) := by
      rw [dist_comm, Real.dist_eq, abs_of_nonneg (hn s)]
    exact h1.le.trans (Finset.single_le_sum (f := fun s ↦ clip R (z' s) - clip R (z s))
      (fun s _ ↦ hn s) (Finset.mem_univ s))
  have hL := hg.dist_le_mul (fun s ↦ clip R (z s)) (fun s ↦ clip R (z' s))
  rw [NNReal.coe_one, one_mul, Real.dist_eq, ← eq_clip hR h0 z, ← eq_clip hR h0 z'] at hL
  rw [Finset.sum_sub_distrib] at hd
  have h2 := (le_abs_self (g z - g z')).trans (hL.trans hd)
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  linarith

lemma ramp_eq_one {R : ℝ} (hR : 0 < R) {g : (S → ℝ) → ℝ}
    (h0 : ∀ z, (∃ s, R ≤ |z s|) → g z = 0) (z : S → ℝ) (hz : ∀ s, R ≤ z s) : ramp R g z = 1 := by
  obtain ⟨s₀⟩ := ‹Nonempty S›
  have h1 : g z = 0 := h0 z ⟨s₀, (hz s₀).trans (le_abs_self _)⟩
  have h2 : ∀ s, clip R (z s) = R := fun s ↦ clip_of_le hR.le (hz s)
  have hn : (0 : ℝ) < Fintype.card S := by exact_mod_cast Fintype.card_pos_iff.2 ⟨s₀⟩
  have hD : (0 : ℝ) < 2 * R * Fintype.card S := by positivity
  rw [ramp, div_eq_one_iff_eq hD.ne', h1]
  simp only [h2, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

lemma ramp_eq_zero {R : ℝ} (hR : 0 < R) {g : (S → ℝ) → ℝ}
    (h0 : ∀ z, (∃ s, R ≤ |z s|) → g z = 0) (z : S → ℝ) (hz : ∀ s, z s ≤ -R) : ramp R g z = 0 := by
  obtain ⟨s₀⟩ := ‹Nonempty S›
  have h1 : g z = 0 := h0 z ⟨s₀, le_abs.2 (Or.inr (by linarith [hz s₀]))⟩
  have h2 : ∀ s, clip R (z s) + R = 0 := fun s ↦ by rw [clip_of_ge hR.le (hz s), neg_add_cancel]
  rw [ramp, h1]
  simp only [h2, Finset.sum_const_zero, add_zero, zero_div]

lemma ramp_lipschitz {R : ℝ} (hR : 0 < R) {g : (S → ℝ) → ℝ} (hg : LipschitzWith 1 g) :
    ∃ L : ℝ≥0, LipschitzWith L (ramp R g) := by
  have hn : (0 : ℝ) < Fintype.card S := by exact_mod_cast Fintype.card_pos
  have hD : (0 : ℝ) < 2 * R * Fintype.card S := by positivity
  refine ⟨_, LipschitzWith.of_dist_le' (K := (Fintype.card S + 1) / (2 * R * Fintype.card S))
    fun z z' ↦ ?_⟩
  have e : ramp R g z - ramp R g z' =
      (∑ s, (clip R (z s) - clip R (z' s)) + (g z - g z')) / (2 * R * Fintype.card S) := by
    simp only [ramp, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    ring
  have h1 : |∑ s, (clip R (z s) - clip R (z' s))| ≤ Fintype.card S * dist z z' := by
    calc |∑ s, (clip R (z s) - clip R (z' s))|
        ≤ ∑ s, |clip R (z s) - clip R (z' s)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _s : S, dist z z' := by
          refine Finset.sum_le_sum fun s _ ↦ (abs_clip_sub_clip_le R (z s) (z' s)).trans ?_
          rw [← Real.dist_eq]
          exact dist_le_pi_dist z z' s
      _ = Fintype.card S * dist z z' := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h2 : |g z - g z'| ≤ dist z z' := by
    have := hg.dist_le_mul z z'
    rwa [NNReal.coe_one, one_mul, Real.dist_eq] at this
  rw [Real.dist_eq, e, abs_div, abs_of_pos hD, div_mul_eq_mul_div]
  refine div_le_div_of_nonneg_right ((abs_add_le _ _).trans ?_) hD.le
  linarith

/-- The mean of the clipped heights plus a function with Lipschitz constant `1`. -/
lemma isTest_ramp {R : ℝ} (hR : 0 < R) {g : (S → ℝ) → ℝ} (hg : LipschitzWith 1 g)
    (h0 : ∀ z, (∃ s, R ≤ |z s|) → g z = 0) : IsTest (ramp R g) where
  mono := ramp_mono hR hg h0
  nonneg z := by
    have h := ramp_mono hR hg h0 (show (fun s ↦ min (z s) (-R)) ≤ z from fun s ↦ min_le_left _ _)
    rwa [ramp_eq_zero hR h0 _ fun s ↦ min_le_right _ _] at h
  le_one z := by
    have h := ramp_mono hR hg h0 (show z ≤ (fun s ↦ max (z s) R) from fun s ↦ le_max_left _ _)
    rwa [ramp_eq_one hR h0 _ fun s ↦ le_max_right _ _] at h
  lipschitz := ramp_lipschitz hR hg
  ends := ⟨R, ramp_eq_one hR h0, ramp_eq_zero hR h0⟩

/-- A Lipschitz function with compact support is a multiple of a difference of two increasing test
functions. -/
theorem exists_tests_of_lipschitz {f : (S → ℝ) → ℝ} {L : ℝ≥0} (hL : LipschitzWith L f)
    (hs : HasCompactSupport f) :
    ∃ (c : ℝ) (F₁ F₀ : (S → ℝ) → ℝ), 0 < c ∧ F₁ ∈ tests S ∧ F₀ ∈ tests S ∧
      ∀ z, f z = c * (F₁ z - F₀ z) := by
  obtain ⟨R₀, hR₀⟩ := (HasCompactSupport.isCompact hs).isBounded.subset_closedBall 0
  obtain ⟨R, hR, hRR⟩ : ∃ R : ℝ, 0 < R ∧ R₀ < R :=
    ⟨max R₀ 0 + 1, by linarith [le_max_right R₀ 0], by linarith [le_max_left R₀ 0]⟩
  obtain ⟨M, hM, hLM⟩ : ∃ M : ℝ, 0 < M ∧ (L : ℝ) ≤ M := ⟨L + 1, by positivity, by linarith⟩
  have hf0 : ∀ z, (∃ s, R ≤ |z s|) → f z = 0 := by
    rintro z ⟨s, hs⟩
    refine image_eq_zero_of_notMem_tsupport fun hz ↦ ?_
    have h1 : dist (z s) ((0 : S → ℝ) s) ≤ R₀ :=
      (dist_le_pi_dist z 0 s).trans (mem_closedBall.1 (hR₀ hz))
    rw [Pi.zero_apply, Real.dist_eq, sub_zero] at h1
    linarith
  have hg : LipschitzWith 1 fun z ↦ f z / M := by
    refine LipschitzWith.of_dist_le_mul fun z z' ↦ ?_
    have h1 := hL.dist_le_mul z z'
    rw [Real.dist_eq] at h1
    rw [Real.dist_eq, ← sub_div, abs_div, abs_of_pos hM, NNReal.coe_one, one_mul, div_le_iff₀ hM]
    calc |f z - f z'| ≤ L * dist z z' := h1
      _ ≤ M * dist z z' := mul_le_mul_of_nonneg_right hLM dist_nonneg
      _ = dist z z' * M := mul_comm _ _
  have hn : (0 : ℝ) < Fintype.card S := by exact_mod_cast Fintype.card_pos
  refine ⟨2 * R * Fintype.card S * M, ramp R fun z ↦ f z / M, ramp R fun _ ↦ 0,
    by positivity, isTest_ramp hR hg fun z hz ↦ by simp only [hf0 z hz, zero_div],
    isTest_ramp hR (LipschitzWith.const' 0) fun _ _ ↦ rfl, fun z ↦ ?_⟩
  have e : ramp R (fun z ↦ f z / M) z - ramp R (fun _ ↦ 0) z =
      f z / M / (2 * R * Fintype.card S) := by
    simp only [ramp]
    ring
  rw [e]
  field_simp

/-- A smooth function with compact support is a multiple of a difference of two increasing test
functions. -/
theorem exists_tests_of_bump {f : (S → ℝ) → ℝ} (hf : f ∈ bumps S) :
    ∃ (c : ℝ) (F₁ F₀ : (S → ℝ) → ℝ), 0 < c ∧ F₁ ∈ tests S ∧ F₀ ∈ tests S ∧
      ∀ z, f z = c * (F₁ z - F₀ z) := by
  obtain ⟨L, hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hf.2 hf.1 (by simp)
  exact exists_tests_of_lipschitz hL hf.2

end FiniteRangeExclusion.Growth.Law
