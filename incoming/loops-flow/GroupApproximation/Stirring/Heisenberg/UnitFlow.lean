import GroupApproximation.Stirring.Heisenberg.FlowCongestion

/-!
# A decaying unit flow around the obstacles

This is Proposition 6.2 of OpenAI, *Spontaneous magnetization in the quantum Heisenberg ferromagnet*
(2026), with one slot at each site.  Its proof is theirs too: `connected_envelope` (the flow, for a
bound on the component sizes seen from the source) and `regular_component_envelope` (a regular anchor
gives that bound), both from their Lean library.  This file only puts the two together.

How to read the statement, for sites `Fin d → ℤ` with the supremum distance `dist`:

* `Z` is a finite set of blocked sites.  `latticeGraph Zᶜ` is the nearest-neighbour graph on the sites
  that are not blocked, and a flow is a real function on its darts, that is, on its directed edges.
* `UnitFlow J y` says that `∑ₜ J t * (g t.fst - g t.snd) = g y` for each function `g` with finite
  support.  So `J` has divergence one at `y` and zero at every other site: one unit flows from `y` to
  infinity.
* `Regular Z x R M ν` is Definition 5.3: each ball of radius `M` around a site of the ball of radius
  `11 * R` around the anchor `x` has fewer than `2 * d` blocked sites; and for each blocked site `z`
  outside the ball of radius `10 * R` the component of `z` (steps of length at most `8`) stays within
  distance `(1 + dist z x) ^ ν` of `z`.

The bound is in terms of the distance from `y` to the first end of the directed edge.  This is at least
the distance to the edge, so the bound is at least as strong as (6.4).  The constants `M₀` and `B` depend
only on `d` and `ν`: not on the obstacles, the anchor, the scale `R` or the source `y`.  No largeness of
`R` is needed.
-/

set_option autoImplicit false

namespace OAI

noncomputable section

open scoped Classical

namespace Heisenberg.Flow

open Heisenberg.Geometry Heisenberg.LatticeComponents Heisenberg.LatticeRegular
open Heisenberg.RoutedFlow

/-- **Proposition 6.2.**  Let `x` be a regular anchor, and let `y` be a site that is not blocked, at
distance at most `R` from `x`.  Then there is a unit flow from `y` to infinity along the edges between
sites that are not blocked, and its value on an edge at distance `h` from `y` is at most
`B * (1 + h) ^ (-(d - 1 - d * ν))`. -/
theorem unit_flow_around_obstacles (d : ℕ) (ν : ℝ) (hd : 2 ≤ d) (hν0 : 0 ≤ ν) (hν1 : ν < 1)
    (hq : (d : ℝ) * ν ≤ d - 1) :
    ∃ (M₀ : ℕ) (B : ℝ), 0 ≤ B ∧
      ∀ (Z : Set (Site d)) (x y : Site d) (R M : ℕ), Z.Finite → M₀ ≤ M →
        Regular Z x R M ν → y ∈ Ball R x → y ∉ Z →
        ∃ J : (latticeGraph Zᶜ).Dart → ℝ,
          (graphNetwork (latticeGraph Zᶜ) (lattice_neighbor_finite Zᶜ)).UnitFlow J y ∧
          ∀ t, |J t| ≤ B * (1 + dist t.fst y) ^ (-((d : ℝ) - 1 - d * ν)) := by
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
  have hk : 1 ≤ k := by omega
  have hcast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
  have hexp : ((k : ℝ) + 1) * ν - k =
      -(((k + 1 : ℕ) : ℝ) - 1 - ((k + 1 : ℕ) : ℝ) * ν) := by
    rw [hcast]
    ring
  rw [hcast] at hq
  obtain ⟨M₁, B, hB, h⟩ := connected_envelope hk ν (16 * ((k + 1 : ℕ) : ℝ) + 2) hν0 hν1
    (by linarith) (by positivity)
  refine ⟨max M₁ (8 * (2 * (k + 1))), B, hB, ?_⟩
  intro Z x y R M hZ hM hreg hy hyZ
  have hM₁ : M₁ ≤ M := (le_max_left _ _).trans hM
  have hcount : ((ballFinset (k + 1) M₁ y).filter (· ∈ Z)).card < 2 * (k + 1) := by
    refine lt_of_le_of_lt (Finset.card_le_card ?_)
      (hreg.1 y (ball_mono (by omega : (R : ℤ) ≤ ((11 * R : ℕ) : ℤ)) x hy))
    intro z hz
    obtain ⟨hzB, hzZ⟩ := Finset.mem_filter.mp hz
    refine Finset.mem_filter.mpr ⟨(mem_ballFinset ..).mpr ?_, hzZ⟩
    exact ball_mono (by exact_mod_cast hM₁ : (M₁ : ℤ) ≤ (M : ℤ)) y ((mem_ballFinset ..).mp hzB)
  have hcomp := regular_component_envelope (by omega) Z hZ x y R M
    ((le_max_right _ _).trans hM) ν hν0 hν1 hy hreg
  obtain ⟨J, hJ, hbound⟩ := h Z hZ y hyZ hcount hcomp
  refine ⟨J, hJ, fun t ↦ ?_⟩
  rw [← hexp]
  exact hbound t

end Heisenberg.Flow

end

end OAI
