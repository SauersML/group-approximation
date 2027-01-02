/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FiniteRangeExclusion.General.Chain
public import FiniteRangeExclusion.Bridge.Walk

/-!
# The product along one realisation

Almost surely `walk` is the product of the functions of the states at the cumulative times
(`walk_eq_prodAt`).
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace FiniteRangeExclusion.Bridge.Dep

variable {n : ℕ} {X Q : Type*} [Countable X] [Fintype Q] [DecidableEq Q]
  (a : Fin (n + 1) → Q → ℝ) (move : Fin (n + 1) → X → X) (pat : Fin (n + 1) → X → Q)

/-- **The flow property.** -/
theorem ae_stateAt_add {d₁ d₂ : ℝ} (h1 : 0 ≤ d₁) (h2 : 0 ≤ d₂) (x : X) :
    ∀ᵐ ω ∂(waitLaw n),
      stateAt a move pat (d₁ + d₂) x ω =
          stateAt a move pat d₂ (stateAt a move pat d₁ x ω) (restAt d₁ ω) ∧
        restAt (d₁ + d₂) ω = restAt d₂ (restAt (n := n) d₁ ω) := by
  filter_upwards [ae_exists_hist (n := n) h1, ae_exists_hist_rest (n := n) h1 h2]
    with ω ⟨l₁, hl₁⟩ hr
  obtain ⟨l₂, hl₂⟩ := hr l₁ hl₁
  obtain ⟨H, hrun, hrest⟩ := hist_append a move pat h2 hl₁ hl₂
  have rest_eq : ∀ {d : ℝ} {l : List (Fin (n + 1))} {ω : Waits n}, Hist d l ω →
      restAt d ω = rest d l ω := by
    intro d l ω h
    have e : ∃ l : List (Fin (n + 1)), Hist d l ω := ⟨l, h⟩
    unfold restAt
    rw [dif_pos e, hist_unique e.choose_spec h]
  have e1 := rest_eq hl₁
  refine ⟨?_, ?_⟩
  · rw [stateAt_eq a move pat H, hrun, e1, stateAt_eq a move pat hl₂, stateAt_eq a move pat hl₁]
  · rw [rest_eq H, hrest, e1, rest_eq hl₂]

/-- The product of the functions of the states at the times `s + d₁`, `s + d₁ + d₂`, … -/
noncomputable def prodAt (β : ℝ) (x : X) : List (ℝ × (X → ℝ)) → ℝ → Waits n → ℝ≥0∞
  | [], _, _ => 1
  | p :: l, s, ω =>
    ENNReal.ofReal (p.2 (stateAt a move pat (β * (s + p.1)) x ω)) * prodAt β x l (s + p.1) ω

theorem ae_walk_shift {β : ℝ} (hβ : 0 ≤ β) (x : X) (l : List (ℝ × (X → ℝ)))
    (hl : ∀ p ∈ l, 0 ≤ p.1) {s : ℝ} (hs : 0 ≤ s) :
    ∀ᵐ ω ∂(waitLaw n),
      walk a move pat β 1 l (stateAt a move pat (β * s) x ω) (restAt (β * s) ω) =
        prodAt a move pat β x l s ω := by
  induction l generalizing s with
  | nil => exact ae_of_all _ fun ω => by simp [walk, prodAt]
  | cons p l ih =>
    obtain ⟨d, f⟩ := p
    have hd : 0 ≤ d := hl (d, f) (List.mem_cons_self ..)
    have hl' := fun q hq => hl q (List.mem_cons_of_mem (d, f) hq)
    filter_upwards [ih hl' (add_nonneg hs hd),
      ae_stateAt_add a move pat (mul_nonneg hβ hs) (mul_nonneg hβ hd) x] with ω h1 h2
    rw [← mul_add] at h2
    simp only [walk, prodAt]
    rw [← h2.1, ← h2.2, h1]

/-- **`walk` is the product along the realisation.** -/
theorem ae_walk_eq_prodAt {β : ℝ} (hβ : 0 ≤ β) (x : X) (l : List (ℝ × (X → ℝ)))
    (hl : ∀ p ∈ l, 0 ≤ p.1) :
    ∀ᵐ ω ∂(waitLaw n), walk a move pat β 1 l x ω = prodAt a move pat β x l 0 ω := by
  have h0 : ∀ᵐ ω ∂(waitLaw n), stateAt a move pat 0 x ω = x ∧ restAt (n := n) 0 ω = ω := by
    filter_upwards [ae_positive (n := n)] with ω h
    have hh : Hist 0 [] ω := fun k => h k 0
    have e : ∃ l : List (Fin (n + 1)), Hist 0 l ω := ⟨[], hh⟩
    refine ⟨by rw [stateAt_eq a move pat hh]; rfl, ?_⟩
    unfold restAt
    rw [dif_pos e, hist_unique e.choose_spec hh]
    funext k m
    cases m with
    | zero => exact Prod.ext (sub_zero _) rfl
    | succ m => rfl
  filter_upwards [h0, ae_walk_shift a move pat hβ x l hl le_rfl] with ω h h'
  rwa [mul_zero, h.1, h.2] at h'

omit [Countable X] [Fintype Q] [DecidableEq Q] in
theorem foldl_positions (l : List (Fin (n + 1))) (ω : Waits n) (x : X) :
    (positions l).foldl (fun y q => step a move pat q.1 (ω q.1 q.2).2 y) x =
      runW a move pat l (marks l ω) x := by
  induction l generalizing ω x with
  | nil => rfl
  | cons k l ih =>
    simp only [positions, marks, runW, List.foldl_cons, List.foldl_map]
    rw [← ih]
    congr 1
    funext y q
    have hm : (ω (bump k q).1 (bump k q).2).2 = (after k ω q.1 q.2).2 := by
      obtain ⟨j, m⟩ := q
      unfold bump
      by_cases h : j = k
      · subst h
        simp only [if_true, after_self]
      · simp only [if_neg h, after_other h]
        cases m <;> rfl
    rw [hm]
    rfl

end FiniteRangeExclusion.Bridge.Dep
