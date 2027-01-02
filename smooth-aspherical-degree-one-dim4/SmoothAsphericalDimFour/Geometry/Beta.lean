/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import SmoothAsphericalDimFour.Geometry.Height

/-!
# `W = h⁻¹(0)` and the map `β = flow 1`

`WW` is the part of `Θ` where `h = 0`.  The flow for the time `1` maps it to itself, with the flow for
the time `-1` as inverse, and keeps the small `g`.  `Θ` is the union of the flow lines through `WW`.
-/

@[expose] public section

open Set
open scoped BigOperators

noncomputable section

namespace SmoothAsphericalDimFour.Geometry

namespace PlaneData

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable [Fintype X] [DecidableEq X] (D : PlaneData E X)
variable {ε R ν t δ : ℝ}

namespace TubeSystem

variable {D} (T : D.TubeSystem ε R ν t δ) {r : ℝ}

/-- The fibre `h = 0`. -/
def WW (r : ℝ) (n : X → X → ℤ) : Set E := {p | p ∈ D.Theta ε R ν t δ r ∧ T.height r n p = 0}

theorem flow_mem_WW (hr0 : 0 < r) (hr : 2 * r ≤ T.ρ) {n : X → X → ℤ} {p : E}
    (hp : p ∈ T.WW r n) {s : ℤ} : T.flow r s p ∈ T.WW r n := by
  refine ⟨T.flow_mem_Theta hr0 (by linarith) hp.1 s, ?_⟩
  rw [T.height_flow hr0 hr hp.1, hp.2, zero_add]
  exact (AddCircle.coe_eq_zero_iff 1).2 ⟨s, by simp⟩

theorem flow_neg_flow (hr0 : 0 < r) (hr : r ≤ T.ρ) {p : E} (hp : p ∈ D.PP ε R ν t δ) (s : ℝ) :
    T.flow r (-s) (T.flow r s p) = p := by
  rw [T.flow_add hr0 hr hp, add_neg_cancel, T.flow_zero hr hp]

/-- **`β` is a bijection of `W`.** -/
theorem bijOn_flow_one (hr0 : 0 < r) (hr : 2 * r ≤ T.ρ) (n : X → X → ℤ) :
    BijOn (T.flow r 1) (T.WW r n) (T.WW r n) := by
  have hr1 : r ≤ T.ρ := by linarith
  have f1 : ∀ p ∈ T.WW r n, T.flow r 1 p ∈ T.WW r n := fun p hp => by
    have := T.flow_mem_WW hr0 hr hp (s := 1)
    rwa [Int.cast_one] at this
  have f2 : ∀ p ∈ T.WW r n, T.flow r (-1) p ∈ T.WW r n := fun p hp => by
    have := T.flow_mem_WW hr0 hr hp (s := -1)
    rwa [Int.cast_neg, Int.cast_one] at this
  refine InvOn.bijOn (f' := T.flow r (-1)) ⟨fun p hp => ?_, fun p hp => ?_⟩ f1 f2
  · exact T.flow_neg_flow hr0 hr1 hp.1.1 1
  · have := T.flow_neg_flow hr0 hr1 hp.1.1 (-1)
    rwa [neg_neg] at this

/-- Every point of `Θ` is on a flow line through `W`. -/
theorem exists_flow_mem_WW (hr0 : 0 < r) (hr : 2 * r ≤ T.ρ) (n : X → X → ℤ) {p : E}
    (hp : p ∈ D.Theta ε R ν t δ r) : ∃ s : ℝ, ∃ w ∈ T.WW r n, T.flow r s w = p := by
  have hr1 : r ≤ T.ρ := by linarith
  obtain ⟨s, hs⟩ : ∃ s : ℝ, (s : AddCircle (1 : ℝ)) = T.height r n p :=
    QuotientAddGroup.mk_surjective (T.height r n p)
  refine ⟨s, T.flow r (-s) p, ⟨T.flow_mem_Theta hr0 hr1 hp _, ?_⟩, ?_⟩
  · rw [T.height_flow hr0 hr hp, ← hs, AddCircle.coe_neg, add_neg_cancel]
  · have := T.flow_neg_flow hr0 hr1 hp.1 (-s)
    rwa [neg_neg] at this

end TubeSystem

end PlaneData

end SmoothAsphericalDimFour.Geometry
