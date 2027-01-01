/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FiniteRangeExclusion.Bridge.Chain
public import FiniteRangeExclusion.Bridge.Positions

/-!
# The product along one realisation

Almost surely `walk` is the product of the functions of the states at the cumulative times
(`walk_eq_prodAt`).
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace FiniteRangeExclusion.Bridge

variable {n : ℕ} {X : Type*} [Countable X] (a : Fin (n + 1) → ℝ) (move : Fin (n + 1) → X → X)

/-- After a history there is almost surely another one. -/
theorem ae_exists_hist_rest {d₁ d₂ : ℝ} (h1 : 0 ≤ d₁) (h2 : 0 ≤ d₂) :
    ∀ᵐ ω ∂(waitLaw n), ∀ l : List (Fin (n + 1)), Hist d₁ l ω →
      ∃ l₂ : List (Fin (n + 1)), Hist d₂ l₂ (rest d₁ l ω) := by
  rw [ae_all_iff]
  intro l
  set B : Set (Waits n) := (⋃ l₂ : List (Fin (n + 1)), {ω | Hist d₂ l₂ ω})ᶜ with hB
  have Bm : MeasurableSet B :=
    (MeasurableSet.iUnion fun l₂ => measurableSet_histAt d₂ l₂).compl
  have B0 : waitLaw n B = 0 := by
    have := ae_exists_hist (n := n) h2
    rw [ae_iff] at this
    have e : B = {ω : Waits n | ¬ ∃ l : List (Fin (n + 1)), Hist d₂ l ω} := by
      ext ω; simp [hB]
    rw [e]
    exact this
  have h := lintegral_hist l h1 (g := fun _ => 1) (G := B.indicator 1)
    (measurable_const : MarkMeasurable l.length fun _ => 1) (measurable_const.indicator Bm)
  rw [lintegral_indicator_one Bm, B0, mul_zero] at h
  have hm : Measurable fun ω : Waits n => rest d₁ l ω :=
    (measurable_rest l).comp (measurable_prodMk_left (x := d₁))
  have hf : Measurable ({ω | Hist d₁ l ω}.indicator
      (fun ω => (1 : ℝ≥0∞) * B.indicator (1 : Waits n → ℝ≥0∞) (rest d₁ l ω))) :=
    (measurable_const.mul ((measurable_const.indicator Bm).comp hm)).indicator
      (measurableSet_histAt d₁ l)
  rw [lintegral_eq_zero_iff hf] at h
  filter_upwards [h] with ω hω hl
  rw [indicator_of_mem (show ω ∈ {ω | Hist d₁ l ω} from hl), one_mul] at hω
  by_contra hc
  have : rest d₁ l ω ∈ B := by
    rw [hB, mem_compl_iff, mem_iUnion]
    exact hc
  rw [indicator_of_mem this] at hω
  exact one_ne_zero hω

/-- **The flow property.** -/
theorem ae_stateAt_add {d₁ d₂ : ℝ} (h1 : 0 ≤ d₁) (h2 : 0 ≤ d₂) (x : X) :
    ∀ᵐ ω ∂(waitLaw n),
      stateAt a move (d₁ + d₂) x ω =
          stateAt a move d₂ (stateAt a move d₁ x ω) (restAt d₁ ω) ∧
        restAt (d₁ + d₂) ω = restAt d₂ (restAt (n := n) d₁ ω) := by
  filter_upwards [ae_exists_hist (n := n) h1, ae_exists_hist_rest (n := n) h1 h2]
    with ω ⟨l₁, hl₁⟩ hr
  obtain ⟨l₂, hl₂⟩ := hr l₁ hl₁
  obtain ⟨H, hrun, hrest⟩ := hist_append a move h2 hl₁ hl₂
  have rest_eq : ∀ {d : ℝ} {l : List (Fin (n + 1))} {ω : Waits n}, Hist d l ω →
      restAt d ω = rest d l ω := by
    intro d l ω h
    have e : ∃ l : List (Fin (n + 1)), Hist d l ω := ⟨l, h⟩
    unfold restAt
    rw [dif_pos e, hist_unique e.choose_spec h]
  have e1 := rest_eq hl₁
  refine ⟨?_, ?_⟩
  · rw [stateAt_eq a move H, hrun, e1, stateAt_eq a move hl₂, stateAt_eq a move hl₁]
  · rw [rest_eq H, hrest, e1, rest_eq hl₂]

/-- The product of the functions of the states at the times `s + d₁`, `s + d₁ + d₂`, … -/
noncomputable def prodAt (β : ℝ) (x : X) : List (ℝ × (X → ℝ)) → ℝ → Waits n → ℝ≥0∞
  | [], _, _ => 1
  | p :: l, s, ω =>
    ENNReal.ofReal (p.2 (stateAt a move (β * (s + p.1)) x ω)) * prodAt β x l (s + p.1) ω

theorem ae_walk_shift {β : ℝ} (hβ : 0 ≤ β) (x : X) (l : List (ℝ × (X → ℝ)))
    (hl : ∀ p ∈ l, 0 ≤ p.1) {s : ℝ} (hs : 0 ≤ s) :
    ∀ᵐ ω ∂(waitLaw n),
      walk a move β 1 l (stateAt a move (β * s) x ω) (restAt (β * s) ω) =
        prodAt a move β x l s ω := by
  induction l generalizing s with
  | nil => exact ae_of_all _ fun ω => by simp [walk, prodAt]
  | cons p l ih =>
    obtain ⟨d, f⟩ := p
    have hd : 0 ≤ d := hl (d, f) (List.mem_cons_self ..)
    have hl' := fun q hq => hl q (List.mem_cons_of_mem (d, f) hq)
    filter_upwards [ih hl' (add_nonneg hs hd),
      ae_stateAt_add a move (mul_nonneg hβ hs) (mul_nonneg hβ hd) x] with ω h1 h2
    rw [← mul_add] at h2
    simp only [walk, prodAt]
    rw [← h2.1, ← h2.2, h1]

/-- **`walk` is the product along the realisation.** -/
theorem ae_walk_eq_prodAt {β : ℝ} (hβ : 0 ≤ β) (x : X) (l : List (ℝ × (X → ℝ)))
    (hl : ∀ p ∈ l, 0 ≤ p.1) :
    ∀ᵐ ω ∂(waitLaw n), walk a move β 1 l x ω = prodAt a move β x l 0 ω := by
  have h0 : ∀ᵐ ω ∂(waitLaw n), stateAt a move 0 x ω = x ∧ restAt (n := n) 0 ω = ω := by
    filter_upwards [ae_positive (n := n)] with ω h
    have hh : Hist 0 [] ω := fun k => h k 0
    have e : ∃ l : List (Fin (n + 1)), Hist 0 l ω := ⟨[], hh⟩
    refine ⟨by rw [stateAt_eq a move hh]; rfl, ?_⟩
    unfold restAt
    rw [dif_pos e, hist_unique e.choose_spec hh]
    funext k m
    cases m with
    | zero => exact Prod.ext (sub_zero _) rfl
    | succ m => rfl
  filter_upwards [h0, ae_walk_shift a move hβ x l hl le_rfl] with ω h h'
  rwa [mul_zero, h.1, h.2] at h'

end FiniteRangeExclusion.Bridge
