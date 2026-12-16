/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import LocallyIndicableNonsofic.CovSet
public import LocallyIndicableNonsofic.Minimax

/-!
# Picking a side

In one of the two orientations a good list scores at most half the bill against every good list
of the opposite half.
-/

@[expose] public section


namespace LocallyIndicableNonsofic

open Matrix
open scoped ComplexOrder

set_option linter.unusedSectionVars false

noncomputable section

variable {d : ℕ}

open Classical in
/-- the score as a function of two covariances, through a chosen representative of the first -/
def covScore (C Δ : Matrix (Vx d) (Vx d) ℂ) : ℝ :=
  if h : C ∈ fullSet d then
    letI := (fullSet_rep h).choose_spec.choose
    sc (fullSet_rep h).choose_spec.choose_spec.choose
      (fullSet_rep h).choose_spec.choose_spec.choose_spec.choose Δ
  else 0

theorem covScore_spec {C : Matrix (Vx d) (Vx d) ℂ} (h : C ∈ fullSet d) :
    ∃ (μ : Type) (_ : Fintype μ) (v : μ → Mat d) (a : μ → ℝ),
      IsOrth v a ∧ cov v = C ∧ ∀ Δ, covScore C Δ = sc v a Δ := by
  letI := (fullSet_rep h).choose_spec.choose
  refine ⟨_, (fullSet_rep h).choose_spec.choose, _, _,
    (fullSet_rep h).choose_spec.choose_spec.choose_spec.choose_spec.1,
    (fullSet_rep h).choose_spec.choose_spec.choose_spec.choose_spec.2, fun Δ => ?_⟩
  exact (dite_eq_left h : covScore C Δ = _)

theorem pick_side {σ : Type*} [Fintype σ] (g : Bool → σ → UMat d) {α : ℝ} (hα : 0 ≤ α) :
    ∃ s : Bool, ∃ (ι : Type) (_ : Fintype ι) (v : ι → Mat d) (a : ι → ℝ),
      IsOrth v a ∧ Good (g s) α v ∧
      ∀ {μ : Type} [Fintype μ] (D : μ → Mat d), Good (g (!s)) α D → sc v a (cov D) ≤ d / 2 := by
  have hrec : ∀ C ∈ fullSet d, ∀ D ∈ fullSet d, covScore C D + covScore D C = d := by
    intro C hC D hD
    obtain ⟨μ, _, v, a, hv, hvC, hsv⟩ := covScore_spec hC
    obtain ⟨ν, _, w, b, hw, hwD, hsw⟩ := covScore_spec hD
    rw [hsv, hsw, ← hwD, ← hvC]
    exact sc_recip hv hw
  have hconc : ∀ C ∈ fullSet d, ConcaveOn ℝ (fullSet d) (covScore C) := by
    intro C hC
    obtain ⟨μ, _, v, a, hv, -, hsv⟩ := covScore_spec hC
    have e : covScore C = sc v a := funext hsv
    rw [e]
    exact (score_concave hv.pos).subset (fun Δ hΔ => hΔ.1) (fullSet_convex d)
  have husc : ∀ C ∈ fullSet d, UpperSemicontinuousOn (covScore C) (fullSet d) := by
    intro C hC
    obtain ⟨μ, _, v, a, hv, -, hsv⟩ := covScore_spec hC
    have e : covScore C = sc v a := funext hsv
    rw [e]
    exact (score_usc hv.pos).mono fun Δ hΔ => hΔ.1
  have hwin : ∀ s : Bool, (∃ C ∈ covSet (g s) α, ∀ D ∈ covSet (g (!s)) α, covScore C D ≤ (d : ℝ) / 2) →
      ∃ (ι : Type) (_ : Fintype ι) (v : ι → Mat d) (a : ι → ℝ), IsOrth v a ∧ Good (g s) α v ∧
      ∀ {μ : Type} [Fintype μ] (D : μ → Mat d), Good (g (!s)) α D → sc v a (cov D) ≤ d / 2 := by
    rintro s ⟨C, hC, hCD⟩
    obtain ⟨ι, hι, v, a, hv, hvC, hsv⟩ := covScore_spec hC.1
    refine ⟨ι, hι, v, a, hv, (good_iff hα).2 (by rw [hvC]; exact hC), fun D hD => ?_⟩
    rw [← hsv]
    exact hCD _ ((good_iff hα).1 hD)
  rcases pick_side_abstract (P := fullSet d) (K := covSet (g true) α) (K' := covSet (g false) α)
    (f := covScore) (n := (d : ℝ)) (fun C hC => hC.1) (fun C hC => hC.1)
    (covSet_convex _ _) (covSet_compact _ _) (covSet_nonempty _ hα)
    (covSet_convex _ _) (covSet_compact _ _) (covSet_nonempty _ hα) hrec hconc husc with h | h
  · exact ⟨true, hwin true h⟩
  · exact ⟨false, hwin false h⟩

end

end LocallyIndicableNonsofic
