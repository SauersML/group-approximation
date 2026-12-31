/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ColdIsingBox.Link
public import ColdIsingBox.Mixing.Reduction

/-!
# What is proved of the theorem in `ColdIsingBox/Challenge.lean`

`plus_boundary_mixing_of_hasChain` is the statement of the Challenge under the hypothesis
`ColdIsing.Mixing.HasChain d`, which is not yet proved. See `PROGRESS.md`.
-/

@[expose] public section

set_option autoImplicit false

namespace ColdIsingBox

/-- The theorem of the Challenge, given the chain of equilibria. -/
theorem plus_boundary_mixing_of_hasChain (d : ℕ) (hd : 3 ≤ d)
    (h : ColdIsing.Mixing.HasChain d) :
    ∃ b₀ c : ℝ, ∀ b : ℝ, b₀ ≤ b → ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L →
      ∀ (σ : cube d L → Bool) (t : ℝ), (L : ℝ) ^ (c * b) ≤ t →
        tvDist (lawAt (weight b plus (cube d L)) σ t) (gibbs (weight b plus (cube d L))) ≤
          1 / 4 := by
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

end ColdIsingBox
