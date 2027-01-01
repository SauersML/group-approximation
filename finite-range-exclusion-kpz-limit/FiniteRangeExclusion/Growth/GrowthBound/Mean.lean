/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FiniteRangeExclusion.Growth.Variance.Close
public import FiniteRangeExclusion.Growth.Variance.Coin

/-!
# The mean over a start with independent steps

The window has the sites `0, ..., 2 * M`, the origin is `M`.  `riseMean M q r R T F` is the mean of
`F (rise)`, where the rise is the height at the origin at time `T` minus the height there at the
start.  The steps of the start are independent; on the left of the origin a step goes up with
probability `q`, on its right with probability `r`.

* `Steady`: what is used of a rule.  Both `frozen` and `opened` have it.
* `riseMean_mono`, `riseMean_add`, `riseMean_mul_left`, `riseMean_const`: the mean is linear and
  keeps order.  Only values `F u` with `u ≥ 0` matter, because heights never fall.
* `riseMean_opened_le`, `riseMean_frozen_le`: moving or resting ends of the window differ by the
  small number `err M T` of `Close.lean`.
-/

@[expose] public section

set_option autoImplicit false

open Finset

namespace FiniteRangeExclusion.Growth.Variance

open Rings

theorem Mild.shift {F : ℤ → ℝ} (hF : Mild F) (c : ℤ) : Mild fun u ↦ F (u - c) := by
  obtain ⟨a, b, ha, h⟩ := hF
  refine ⟨a * Real.exp (b * |(c : ℝ)|), b, by positivity, fun u K hK h1 h2 ↦ ?_⟩
  have h3 := neg_abs_le c
  have h4 := le_abs_self c
  have h5 := h (u - c) (K + |c|) (add_nonneg hK (abs_nonneg c)) (by linarith) (by linarith)
  refine h5.trans (le_of_eq ?_)
  have e : b * ((K + |c| : ℤ) : ℝ) = b * |(c : ℝ)| + b * K := by
    push_cast
    ring
  rw [e, Real.exp_add, mul_assoc]

theorem mild_const (c : ℝ) : Mild fun _ ↦ c := by
  refine ⟨|c|, 0, abs_nonneg c, fun u K _ _ _ ↦ ?_⟩
  rw [zero_mul, Real.exp_zero, mul_one]

theorem Mild.mul_left {F : ℤ → ℝ} (hF : Mild F) (c : ℝ) : Mild fun u ↦ c * F u := by
  obtain ⟨a, b, ha, h⟩ := hF
  refine ⟨|c| * a, b, by positivity, fun u K hK h1 h2 ↦ ?_⟩
  rw [abs_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h u K hK h1 h2) (abs_nonneg c)

theorem Mild.add {F G : ℤ → ℝ} (hF : Mild F) (hG : Mild G) : Mild fun u ↦ F u + G u := by
  obtain ⟨a, b, ha, h⟩ := hF
  obtain ⟨a', b', ha', h'⟩ := hG
  refine ⟨a + a', max b b', by positivity, fun u K hK h1 h2 ↦ ?_⟩
  have hK' : (0 : ℝ) ≤ K := Int.cast_nonneg hK
  have h3 : a * Real.exp (b * K) ≤ a * Real.exp (max b b' * K) :=
    mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (le_max_left _ _) hK')) ha
  have h4 : a' * Real.exp (b' * K) ≤ a' * Real.exp (max b b' * K) :=
    mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (le_max_right _ _) hK')) ha'
  refine (abs_add_le _ _).trans ?_
  rw [add_mul]
  exact add_le_add ((h u K hK h1 h2).trans h3) ((h' u K hK h1 h2).trans h4)

/-- What is used of a rule: no rate is negative, functions of the height at the origin are tame, and
this height never falls. -/
structure Steady {I : Type*} (M : ℕ) (R : Rings (ℕ → ℤ) I) : Prop where
  nonneg : R.Nonneg
  tame : ∀ F, Mild F → R.Tame fun h ↦ F (h M)
  up : ∀ (h : ℕ → ℤ) (k : List I), Slow (2 * M) h → h M ≤ R.run h k M

theorem Steady.tame_shift {I : Type*} {M : ℕ} {R : Rings (ℕ → ℤ) I} (hR : Steady M R) {F : ℤ → ℝ}
    (hF : Mild F) (c : ℤ) : R.Tame fun h ↦ F (h M - c) :=
  hR.tame (fun u ↦ F (u - c)) (hF.shift c)

theorem steady_frozen (M : ℕ) : Steady M (frozen (2 * M)) where
  nonneg := fun _ ↦ zero_le_one
  tame := fun F hF ↦ tame_frozen (F := F) hF (by omega)
  up := fun h k hh ↦ by
    have h1 : ∀ (i : Fin (2 * M - 1)) (h : ℕ → ℤ), Slow (2 * M) h →
        Slow (2 * M) ((frozen (2 * M)).move i h) ∧ ∀ x, h x ≤ (frozen (2 * M)).move i h x := by
      intro i h hh
      have hi : (i : ℕ) + 1 < 2 * M := by
        have := i.isLt
        omega
      exact ⟨slow_raise hi hh, le_raise hi hh⟩
    exact (slow_run h1 k h hh).2 M

theorem steady_opened {M : ℕ} (hM : 0 < M) {l r : ℝ} (hl : 0 ≤ l) (hr : 0 ≤ r) :
    Steady M (opened (2 * M) l r) where
  nonneg := nonneg_opened hl hr
  tame := fun F hF ↦ tame_opened (F := F) (by omega) hF (by omega)
  up := fun h k hh ↦
    (slow_run (R := opened (2 * M) l r) (fun i _ hh ↦ slow_opened (by omega) i hh) k h hh).2 M

section Mean

variable {I : Type*} [Fintype I]

/-- The mean of `F (rise of the height at the origin up to time T)` for the rule `R`.  The steps of
the start are independent, up with probability `q` left of the origin and `r` right of it. -/
noncomputable def riseMean (M : ℕ) (q r : ℝ) (R : Rings (ℕ → ℤ) I) (T : ℝ) (F : ℤ → ℝ) : ℝ :=
  coin (split M q r) (2 * M) fun A ↦ R.semi T (fun h ↦ F (h M - path A M)) (path A)

variable {M : ℕ} {q r T : ℝ} {R : Rings (ℕ → ℤ) I} {F G : ℤ → ℝ}

theorem riseMean_mono (hR : Steady M R) (hq : 0 ≤ q ∧ q ≤ 1) (hr : 0 ≤ r ∧ r ≤ 1) (hT : 0 ≤ T)
    (hF : Mild F) (hG : Mild G) (h : ∀ u : ℤ, 0 ≤ u → F u ≤ G u) :
    riseMean M q r R T F ≤ riseMean M q r R T G := by
  refine coin_mono (fun k _ ↦ split_mem hq hr k) fun A _ ↦ ?_
  refine semi_le_semi_of_run hR.nonneg hT (hR.tame_shift hF _) (hR.tame_shift hG _) fun k ↦ ?_
  exact h _ (sub_nonneg.2 (hR.up (path A) k (slow_path _ A)))

theorem riseMean_add (hR : Steady M R) (hF : Mild F) (hG : Mild G) :
    riseMean M q r R T (fun u ↦ F u + G u) = riseMean M q r R T F + riseMean M q r R T G := by
  unfold riseMean
  rw [← coin_add]
  exact congrArg (coin (split M q r) (2 * M)) (funext fun A ↦
    semi_add_fun (hR.tame_shift hF (path A M)) (hR.tame_shift hG (path A M)) T (path A))

theorem riseMean_mul_left (M : ℕ) (q r : ℝ) (R : Rings (ℕ → ℤ) I) (T c : ℝ) (F : ℤ → ℝ) :
    riseMean M q r R T (fun u ↦ c * F u) = c * riseMean M q r R T F := by
  unfold riseMean
  rw [← coin_mul_left]
  exact congrArg (coin (split M q r) (2 * M)) (funext fun A ↦
    semi_mul_left R T c (fun h ↦ F (h M - path A M)) (path A))

theorem riseMean_const (M : ℕ) (q r : ℝ) (R : Rings (ℕ → ℤ) I) (T c : ℝ) :
    riseMean M q r R T (fun _ ↦ c) = c := by
  have e : riseMean M q r R T (fun _ ↦ c) = coin (split M q r) (2 * M) fun _ ↦ c :=
    congrArg (coin (split M q r) (2 * M)) (funext fun A ↦ semi_const R T c (path A))
  rw [e, coin_const]

end Mean

section Ends

variable {M : ℕ} {q r l l' T : ℝ} {F G : ℤ → ℝ}

/-- The rule with moving ends, compared with the one with resting ends. -/
theorem riseMean_opened_le (hM : 0 < M) (hl : 0 ≤ l ∧ l ≤ 1) (hl' : 0 ≤ l' ∧ l' ≤ 1)
    (hq : 0 ≤ q ∧ q ≤ 1) (hr : 0 ≤ r ∧ r ≤ 1) (hT : 0 ≤ T) (hF : Mild F) (hG : Mild G) {c : ℝ}
    (hc : 0 ≤ c)
    (h : ∀ u v : ℤ, 0 ≤ u → 0 ≤ v → F u ≤ G v + c * (((u - v) ^ 2 : ℤ) : ℝ)) :
    riseMean M q r (opened (2 * M) l l') T F ≤
      riseMean M q r (frozen (2 * M)) T G + c * err M T := by
  have h1 : riseMean M q r (opened (2 * M) l l') T F ≤ coin (split M q r) (2 * M) fun A ↦
      (frozen (2 * M)).semi T (fun h ↦ G (h M - path A M)) (path A) + c * err M T := by
    refine coin_mono (fun k _ ↦ split_mem hq hr k) fun A _ ↦ ?_
    refine opened_le_frozen (F := fun u ↦ F (u - path A M)) (G := fun u ↦ G (u - path A M)) hM hl
      hl' (hF.shift _) (hG.shift _) hc hT (slow_path _ A) fun u v hu hv ↦ ?_
    have h2 := h (u - path A M) (v - path A M) (sub_nonneg.2 hu) (sub_nonneg.2 hv)
    rw [sub_sub_sub_cancel_right] at h2
    exact h2
  rw [coin_add, coin_const] at h1
  exact h1

/-- The rule with resting ends, compared with the one with moving ends. -/
theorem riseMean_frozen_le (hM : 0 < M) (hl : 0 ≤ l ∧ l ≤ 1) (hl' : 0 ≤ l' ∧ l' ≤ 1)
    (hq : 0 ≤ q ∧ q ≤ 1) (hr : 0 ≤ r ∧ r ≤ 1) (hT : 0 ≤ T) (hF : Mild F) (hG : Mild G) {c : ℝ}
    (hc : 0 ≤ c)
    (h : ∀ u v : ℤ, 0 ≤ u → 0 ≤ v → F u ≤ G v + c * (((v - u) ^ 2 : ℤ) : ℝ)) :
    riseMean M q r (frozen (2 * M)) T F ≤
      riseMean M q r (opened (2 * M) l l') T G + c * err M T := by
  have h1 : riseMean M q r (frozen (2 * M)) T F ≤ coin (split M q r) (2 * M) fun A ↦
      (opened (2 * M) l l').semi T (fun h ↦ G (h M - path A M)) (path A) + c * err M T := by
    refine coin_mono (fun k _ ↦ split_mem hq hr k) fun A _ ↦ ?_
    refine frozen_le_opened (F := fun u ↦ F (u - path A M)) (G := fun u ↦ G (u - path A M)) hM hl
      hl' (hF.shift _) (hG.shift _) hc hT (slow_path _ A) fun u v hu hv ↦ ?_
    have h2 := h (u - path A M) (v - path A M) (sub_nonneg.2 hu) (sub_nonneg.2 hv)
    rw [sub_sub_sub_cancel_right] at h2
    exact h2
  rw [coin_add, coin_const] at h1
  exact h1

/-- For increasing functions the rule with resting ends gives less, without any error. -/
theorem riseMean_frozen_le_of_mono (hM : 0 < M) (hl : 0 ≤ l) (hl' : 0 ≤ l') (hq : 0 ≤ q ∧ q ≤ 1)
    (hr : 0 ≤ r ∧ r ≤ 1) (hT : 0 ≤ T) (hF : Mild F) (hm : Monotone F) :
    riseMean M q r (frozen (2 * M)) T F ≤ riseMean M q r (opened (2 * M) l l') T F := by
  refine coin_mono (fun k _ ↦ split_mem hq hr k) fun A _ ↦ ?_
  exact frozen_le_opened_of_mono (F := fun u ↦ F (u - path A M)) (by omega) hl hl' (hF.shift _)
    (fun u v huv ↦ hm (sub_le_sub_right huv _)) (by omega) hT (slow_path _ A)

end Ends

end FiniteRangeExclusion.Growth.Variance
