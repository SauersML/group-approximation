/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import KExclusionFlux.Growth.Rings.Moving
public import KExclusionFlux.KExclusion.Means

/-!
# Mixtures of starts, and means after two stretches of time

After any list of rings the height at a place `z` is a concave function of the start.  More is
true: at every start it is touched from above by a function of the form `g ↦ g y + c`, the height at
one single place plus a constant (`exists_touch`).  For one ring this is so because the new height
is the smallest of three such functions.

So Jensen's inequality for these functions needs nothing but the linearity of the mean
(`hasSum_after_le`): the mean height from a random start is at most the height from the mean start.
Applied to the state at the time `S` as the random start this gives (`meanHeight_add_le`)

`meanHeight K s (S + T) z h ≤ meanHeight K s T z (fun x ↦ meanHeight K s S x h)`.
-/

@[expose] public section

set_option autoImplicit false

namespace KExclusionFlux.KExclusion

open Growth Growth.Rings

/-! ### The touching functions -/

theorem exists_touch_ring (K : ℝ) (i : ℤ) (h : ℤ → ℝ) (x : ℤ) :
    ∃ (y : ℤ) (c : ℝ), ringAt K i h x = h y + c ∧ ∀ g : ℤ → ℝ, ringAt K i g x ≤ g y + c := by
  rcases eq_or_ne x i with rfl | hx
  · have h0 : ∀ g : ℤ → ℝ, ringAt K x g x = raised K x g := fun g ↦ ringAt_same K x g
    have e : raised K x h = min (h x + 1) (min (h (x + 1)) (h (x - 1) + K)) := rfl
    rcases min_choice (h x + 1) (min (h (x + 1)) (h (x - 1) + K)) with h1 | h1
    · exact ⟨x, 1, (h0 h).trans (e.trans h1), fun g ↦ (h0 g).trans_le (raised_le_self K x g)⟩
    · rcases min_choice (h (x + 1)) (h (x - 1) + K) with h2 | h2
      · exact ⟨x + 1, 0, (h0 h).trans (e.trans (h1.trans (h2.trans (add_zero _).symm))),
          fun g ↦ (h0 g).trans_le ((raised_le_right K x g).trans (add_zero _).ge)⟩
      · exact ⟨x - 1, K, (h0 h).trans (e.trans (h1.trans h2)),
          fun g ↦ (h0 g).trans_le (raised_le_left K x g)⟩
  · exact ⟨x, 0, (ringAt_of_ne K hx h).trans (add_zero _).symm,
      fun g ↦ (ringAt_of_ne K hx g).trans_le (add_zero _).ge⟩

/-- **At every start the height after some rings is touched from above by one height plus a
constant.** -/
theorem exists_touch (K : ℝ) (l : List ℤ) (h : ℤ → ℝ) (z : ℤ) :
    ∃ (y : ℤ) (c : ℝ), after K l h z = h y + c ∧ ∀ g : ℤ → ℝ, after K l g z ≤ g y + c := by
  induction l generalizing h with
  | nil => exact ⟨z, 0, (add_zero (h z)).symm, fun g ↦ (add_zero (g z)).ge⟩
  | cons i l ih =>
    obtain ⟨y, c, h1, h2⟩ := ih (ringAt K i h)
    obtain ⟨y', c', h3, h4⟩ := exists_touch_ring K i h y
    refine ⟨y', c' + c, ?_, fun g ↦ ?_⟩
    · rw [after_cons, h1, h3, add_assoc]
    · rw [after_cons]
      linarith [h2 (ringAt K i g), h4 g]

/-- **Jensen's inequality for the rings.**  The starts `g a` have the probabilities `w a`, and `m`
is the mean start. -/
theorem hasSum_after_le {ι : Type*} {w : ι → ℝ} (hw : ∀ a, 0 ≤ w a) (hw1 : HasSum w 1)
    {g : ι → ℤ → ℝ} {m : ℤ → ℝ} (hm : ∀ x, HasSum (fun a ↦ w a * g a x) (m x)) {K : ℝ}
    {l : List ℤ} {z : ℤ} {c : ℝ} (hc : HasSum (fun a ↦ w a * after K l (g a) z) c) :
    c ≤ after K l m z := by
  obtain ⟨y, b, h1, h2⟩ := exists_touch K l m z
  have h3 : HasSum (fun a ↦ w a * (g a y + b)) (m y + b) := by
    have h4 := (hm y).add (hw1.mul_right b)
    rw [one_mul] at h4
    exact h4.congr_fun fun a ↦ mul_add (w a) (g a y) b
  rw [h1]
  exact hasSum_le (fun a ↦ mul_le_mul_of_nonneg_left (h2 (g a)) (hw a)) hc h3

/-! ### Two stretches of time -/

theorem summable_weight_pow {Ω I : Type*} [Fintype I] (R : Rings Ω I) (t : ℝ) {B : ℝ}
    (hB : 0 ≤ B) : Summable fun l : List I ↦ |R.weight t l| * B ^ l.length := by
  refine Summable.of_nonneg_of_le (fun l ↦ mul_nonneg (abs_nonneg _) (pow_nonneg hB _)) (fun l ↦ ?_)
    (R.summable_bound (T := |t|) (C := 1) (abs_nonneg t) zero_le_one hB)
  rw [one_mul]
  exact mul_le_mul_of_nonneg_right (R.abs_weight_le (le_refl |t|) l) (pow_nonneg hB _)

variable {K : ℝ} {s : Finset ℤ}

/-- The height at a place after further rings is a tame function of the state. -/
theorem tame_run (K : ℝ) (s : Finset ℤ) (l' : List s) (z : ℤ) :
    (box K s).Tame fun g ↦ (box K s).run g l' z := by
  intro h
  obtain ⟨C, B, hC, hB, hb⟩ := tame_height K s z h
  refine ⟨C * B ^ l'.length, B, mul_nonneg hC (pow_nonneg hB _), hB, fun l ↦ ?_⟩
  have h1 := hb (l ++ l')
  rw [run_append, List.length_append, pow_add] at h1
  refine h1.trans (le_of_eq ?_)
  ring

/-- **The mean after `S + T` is at most the mean after `T` from the mean after `S`.** -/
theorem meanHeight_add_le {S T : ℝ} (hS : 0 ≤ S) (hT : 0 ≤ T) (z : ℤ) (h : ℤ → ℝ) :
    meanHeight K s (S + T) z h ≤ meanHeight K s T z fun x ↦ meanHeight K s S x h := by
  obtain ⟨C, B, -, hB, hb⟩ := tame_height K s z h
  obtain ⟨F, hF⟩ : ∃ F : List s × List s → ℝ, F = fun p : List s × List s ↦
    (box K s).weight S p.1 * ((box K s).weight T p.2 *
      (box K s).run ((box K s).run h p.1) p.2 z) := ⟨_, rfl⟩
  have hFx : ∀ l l', F (l, l') = (box K s).weight S l * ((box K s).weight T l' *
      (box K s).run ((box K s).run h l) l' z) := fun l l' ↦ by rw [hF]
  -- the double sum over the rings of the first and of the second stretch
  have h1 : Summable F := by
    have h2 := ((summable_weight_pow (box K s) S hB).mul_of_nonneg
      (summable_weight_pow (box K s) T hB)
      (fun _ ↦ mul_nonneg (abs_nonneg _) (pow_nonneg hB _))
      (fun _ ↦ mul_nonneg (abs_nonneg _) (pow_nonneg hB _))).mul_left C
    refine Summable.of_norm_bounded h2 fun p ↦ ?_
    obtain ⟨l, l'⟩ := p
    have h3 : |(box K s).run ((box K s).run h l) l' z| ≤ C * B ^ (l.length + l'.length) := by
      have h4 := hb (l ++ l')
      rwa [run_append, List.length_append] at h4
    rw [hFx, Real.norm_eq_abs, abs_mul, abs_mul]
    calc |(box K s).weight S l| * (|(box K s).weight T l'| *
          |(box K s).run ((box K s).run h l) l' z|)
        ≤ |(box K s).weight S l| * (|(box K s).weight T l'| *
          (C * B ^ (l.length + l'.length))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 (abs_nonneg _)) (abs_nonneg _)
      _ = C * (|(box K s).weight S l| * B ^ l.length *
          (|(box K s).weight T l'| * B ^ l'.length)) := by
          rw [pow_add]
          ring
  -- first the second stretch, then the first one
  have h2 : HasSum F (meanHeight K s (S + T) z h) := by
    have h3 : HasSum (fun l ↦ (box K s).weight S l * meanHeight K s T z ((box K s).run h l))
        (∑' p, F p) := by
      refine h1.hasSum.prod_fiberwise fun l ↦ ?_
      have h4 := ((tame_height K s z).summable T ((box K s).run h l)).hasSum.mul_left
        ((box K s).weight S l)
      exact h4.congr_fun fun l' ↦ hFx l l'
    have h4 : (∑' p, F p) = meanHeight K s (S + T) z h := by
      have h5 := congrFun (semi_add (tame_height K s z) S T) h
      exact h3.tsum_eq.symm.trans h5.symm
    rw [← h4]
    exact h1.hasSum
  -- first the first stretch, then the second one
  have h3 : HasSum (fun l' ↦ (box K s).weight T l' *
      (box K s).semi S (fun g ↦ (box K s).run g l' z) h) (meanHeight K s (S + T) z h) := by
    have h4 := (Equiv.hasSum_iff (Equiv.prodComm (List s) (List s))).2 h2
    refine HasSum.prod_fiberwise h4 fun l' ↦ ?_
    have h5 := ((tame_run K s l' z).summable S h).hasSum.mul_left ((box K s).weight T l')
    refine h5.congr_fun fun l ↦ ?_
    change F (l, l') = (box K s).weight T l' * ((box K s).weight S l *
      (box K s).run ((box K s).run h l) l' z)
    rw [hFx]
    ring
  refine hasSum_le (fun l' ↦ ?_) h3
    ((tame_height K s z).summable T fun x ↦ meanHeight K s S x h).hasSum
  refine mul_le_mul_of_nonneg_left ?_ (weight_nonneg (box_nonneg K s) hT l')
  have h4 := ((tame_run K s l' z).summable S h).hasSum
  change (box K s).semi S (fun g ↦ (box K s).run g l' z) h ≤
    (box K s).run (fun x ↦ meanHeight K s S x h) l' z
  rw [run_box]
  refine hasSum_after_le (weight_nonneg (box_nonneg K s) hS) (hasSum_weight (box K s) S)
    (g := fun l ↦ (box K s).run h l) (m := fun x ↦ meanHeight K s S x h)
    (fun x ↦ ((tame_height K s x).summable S h).hasSum) ?_
  refine h4.congr_fun fun l ↦ ?_
  rw [run_box K s l']

end KExclusionFlux.KExclusion
