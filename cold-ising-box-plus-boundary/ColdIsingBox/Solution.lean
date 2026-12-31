/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ColdIsingBox.Challenge
public import ColdIsingBox.Link
public import ColdIsingBox.Mixing.Step
public import ColdIsingBox.Stepped.Stage
public import ColdIsingBox.Stepped.Groups
public import ColdIsingBox.Words.Shuffle
public import ColdIsingBox.Words.Defects
public import ColdIsingBox.Words.TrueWeight
public import ColdIsingBox.Stepped.Law

/-!
# What is proved of the theorem in `ColdIsingBox/Challenge.lean`

The statement is proved under hypotheses about the stages of the descent, which are not proved
here. See `PROGRESS.md`.

* `plus_boundary_mixing_three_of_stair`: in dimension three, given only the weak Poincaré
  inequalities in the box with a staircase ground state (`ColdIsing.Stepped.StairRelaxes`).
* `plus_boundary_mixing_three_of_halfStep`: in dimension three, given only the weak Poincaré
  inequalities in the stepped box with at most half of the side plus
  (`ColdIsing.Mixing.HalfStepRelaxes`).
* `plus_boundary_mixing_three_of_step`: in dimension three, given only the weak Poincaré
  inequalities of the stages whose boundary condition has a step (`ColdIsing.Mixing.StepRelaxes`).
* `plus_boundary_mixing_three_of_descent`: in dimension three, given only the weak Poincaré
  inequalities of the descent (`ColdIsing.Mixing.DescentRelaxes 1`, Proposition 2 of the paper).
* `plus_boundary_mixing_of_coreInputs`: in every dimension, given these and the closeness of the
  equilibria at the wrapped resets (`ColdIsing.Mixing.CoreInputs`, the rest of Lemma 1).
-/

@[expose] public section

set_option autoImplicit false

namespace ColdIsingBox

/-- The theorem of the Challenge, given the chain of equilibria. -/
theorem plus_boundary_mixing_of_hasChain (d : ℕ) (hd : 3 ≤ d)
    (h : ColdIsing.Mixing.HasChain d) :
    PlusBoundaryMixing d := by
  obtain ⟨b₀, c, h'⟩ := ColdIsing.Mixing.mixes_of_hasChain (by omega) h
  refine ⟨b₀, c, fun b hb ↦ ?_⟩
  obtain ⟨L₀, h''⟩ := h' b hb
  refine ⟨L₀, fun L hL σ t ht ↦ ?_⟩
  have h1 := h'' L hL σ t ht
  have e1 : ColdIsing.Stages.dyn b (ColdIsing.PlusStart.frozen (ColdIsing.Frame.cube d L)) =
      glauber (weight b plus (cube d L)) := by
    rw [weight_eq, glauber_eq]
    rfl
  have e2 : ColdIsing.Stages.law b (ColdIsing.PlusStart.frozen (ColdIsing.Frame.cube d L)) =
      gibbs (weight b plus (cube d L)) := by
    rw [weight_eq, gibbs_eq]
    rfl
  rw [e1, e2] at h1
  exact h1

/-- The theorem of the Challenge, given Proposition 2 (for the descent) and Lemma 1 (resets) of the
paper. -/
theorem plus_boundary_mixing_of_paperInputs (n : ℕ) (hn : 1 ≤ n)
    (h : ColdIsing.Mixing.PaperInputs n) :
    PlusBoundaryMixing (n + 2) :=
  plus_boundary_mixing_of_hasChain (n + 2) (by omega)
    (ColdIsing.Mixing.hasChain_of_paperInputs h)

/-- The theorem of the Challenge, given Proposition 2 and the wrapped resets. -/
theorem plus_boundary_mixing_of_coreInputs (n : ℕ) (hn : 1 ≤ n)
    (h : ColdIsing.Mixing.CoreInputs n) :
    PlusBoundaryMixing (n + 2) :=
  plus_boundary_mixing_of_paperInputs n hn (ColdIsing.Mixing.paperInputs_of_core hn h)

/-- **Dimension three**: the theorem of the Challenge, given Proposition 2 of the paper only. -/
theorem plus_boundary_mixing_three_of_descent (h : ColdIsing.Mixing.DescentRelaxes 1) :
    PlusBoundaryMixing 3 :=
  plus_boundary_mixing_of_coreInputs 1 le_rfl (ColdIsing.Mixing.coreInputs_one h)

/-- **Dimension three**: the theorem of the Challenge, given the stages with a step only. -/
theorem plus_boundary_mixing_three_of_step (h : ColdIsing.Mixing.StepRelaxes) :
    PlusBoundaryMixing 3 :=
  plus_boundary_mixing_three_of_descent (ColdIsing.Mixing.descentRelaxes_of_step h)

/-- **Dimension three**: the theorem of the Challenge, given the stepped box for `i ≤ 2 L`. -/
theorem plus_boundary_mixing_three_of_halfStep (h : ColdIsing.Mixing.HalfStepRelaxes) :
    PlusBoundaryMixing 3 :=
  plus_boundary_mixing_three_of_step (ColdIsing.Mixing.stepRelaxes_of_half h)

/-- **Dimension three**: the theorem of the Challenge, given the box with a staircase. -/
theorem plus_boundary_mixing_three_of_stair (h : ColdIsing.Stepped.StairRelaxes) :
    PlusBoundaryMixing 3 :=
  plus_boundary_mixing_three_of_halfStep (ColdIsing.Stepped.halfStepRelaxes_of_stair h)

end ColdIsingBox
