/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import MixingDiameter.Solution

/-!
# Tests of the definitions

The definitions of the shared block are tried on small graphs where the answer is known: a complete
graph is transitive and a path with three vertices is not. On two vertices joined by an edge the
lazy walk is uniformly distributed after one step, and its mixing time is `1`. Nothing here is part
of the compared statements.
-/

set_option autoImplicit false

namespace MixingDiameter

/-! ### `IsTransitive` -/

/-- A complete graph is transitive. -/
example (V : Type) [DecidableEq V] : IsTransitive (⊤ : SimpleGraph V) := fun x y =>
  ⟨⟨Equiv.swap x y, fun {_ _} => (Equiv.swap x y).injective.ne_iff⟩, Equiv.swap_apply_left x y⟩

/-- A path with three vertices is not transitive: the vertex in the middle has two neighbours. -/
example : ¬IsTransitive (SimpleGraph.pathGraph 3) := by
  intro h
  obtain ⟨φ, hφ⟩ := h 0 1
  have h2 : φ.symm 1 = 0 := by
    rw [← hφ]
    exact RelIso.symm_apply_apply φ 0
  have key : ∀ v : Fin 3, (SimpleGraph.pathGraph 3).Adj 1 v → φ.symm v = 1 := by
    intro v hv
    have h1 : (SimpleGraph.pathGraph 3).Adj (φ.symm 1) (φ.symm v) :=
      (SimpleGraph.Iso.map_adj_iff φ.symm).mpr hv
    rw [h2, SimpleGraph.pathGraph_adj] at h1
    rcases h1 with h1 | h1
    · exact Fin.ext h1.symm
    · exact absurd h1 (Nat.succ_ne_zero _)
  have h3 := key 0 (SimpleGraph.pathGraph_adj.mpr (Or.inr rfl))
  have h4 := key 2 (SimpleGraph.pathGraph_adj.mpr (Or.inl rfl))
  exact absurd (φ.symm.injective (h3.trans h4.symm)) (by decide)

/-! ### `totalVariation` -/

/-- The distance of a distribution from itself is zero. -/
example (μ : Bool → ℝ) : totalVariation μ μ = 0 := by
  unfold totalVariation
  simp only [sub_self, abs_zero, ciSup_const]

/-- The distance of the two point masses on two points is at least one. -/
example : 1 ≤ totalVariation (fun b : Bool => if b then 1 else 0) fun b => if b then 0 else 1 := by
  refine le_trans ?_ (le_ciSup (Finite.bddAbove_range fun A : Finset Bool =>
    |∑ b ∈ A, (if b then (1 : ℝ) else 0) - ∑ b ∈ A, (if b then (0 : ℝ) else 1)|) {true})
  simp

/-! ### The walk on two vertices joined by an edge -/

/-- The graph with two vertices and one edge. -/
abbrev edge : SimpleGraph Bool := ⊤

theorem degree_edge (x : Bool) [Fintype (edge.neighborSet x)] : edge.degree x = 1 := by
  refine Eq.trans ?_ ((SimpleGraph.complete_graph_degree (V := Bool) x).trans (by simp))
  exact congrArg (fun i => @SimpleGraph.degree Bool edge x i) (Subsingleton.elim _ _)

/-- The vertex degree is `1`, and no other number. -/
example : HasDegree edge 1 ∧ ¬HasDegree edge 2 :=
  ⟨fun x => degree_edge x, fun h => absurd ((degree_edge true).symm.trans (h true)) (by decide)⟩

/-- Both vertices have the probability `1/2` in the stationary distribution. -/
theorem stationary_edge (x : Bool) : stationary edge x = 1 / 2 := by
  rw [stationary_eq Nat.one_pos (fun y => degree_edge y) x, Fintype.card_bool, Nat.cast_ofNat]

/-- After one step the walk is at each vertex with the probability `1/2`. -/
theorem lazyWalk_edge (x y : Bool) : lazyWalk edge x y = 1 / 2 := by
  rw [lazyWalk_apply]
  unfold simpleWalk
  rw [degree_edge]
  by_cases h : x = y
  · have h' : ¬edge.Adj x y := fun h1 => (SimpleGraph.top_adj x y).mp h1 h
    rw [ite_eq_left h, ite_eq_right h']
    norm_num
  · have h' : edge.Adj x y := (SimpleGraph.top_adj x y).mpr h
    rw [ite_eq_right h, ite_eq_left h']
    norm_num

/-- After one step the mean squared distance from the starting point is `1/2`. -/
example (x : Bool) : meanSquareDistance edge 1 x = 1 / 2 := by
  have h : ∀ y, x ≠ y → edge.dist x y = 1 := fun y hy =>
    SimpleGraph.dist_eq_one_iff_adj.mpr ((SimpleGraph.top_adj x y).mpr hy)
  unfold meanSquareDistance
  simp only [pow_one, lazyWalk_edge]
  rw [Fintype.sum_bool]
  cases x
  · rw [SimpleGraph.dist_self, h true (by decide)]
    norm_num
  · rw [SimpleGraph.dist_self, h false (by decide)]
    norm_num

/-- At the time `1` the walk is stationary. -/
theorem distance_edge_one : distance edge 1 ≤ 1 / 4 := by
  unfold distance totalVariation
  refine ciSup_le fun x => ciSup_le fun A => ?_
  simp only [pow_one, lazyWalk_edge, stationary_edge, sub_self, abs_zero]
  norm_num

/-- At the time `0` it is not. -/
theorem distance_edge_zero : ¬distance edge 0 ≤ 1 / 4 := by
  intro h
  have h1 := abs_le_of_distance_le h true {true}
  have h2 : ind {true} true = 1 := by
    unfold ind
    exact ite_eq_left (Finset.mem_singleton_self true)
  rw [pow_zero, Matrix.one_mulVec, h2, Finset.sum_singleton, stationary_edge] at h1
  linarith [(abs_le.mp h1).2]

/-- **The mixing time of this walk is `1`.** -/
example : mixingTime edge (1 / 4) = 1 := by
  have h1 : (1 : ℕ) ∈ {t : ℕ | distance edge t ≤ 1 / 4} := distance_edge_one
  unfold mixingTime
  refine le_antisymm (Nat.sInf_le h1) (Nat.one_le_iff_ne_zero.mpr fun h => ?_)
  rcases Nat.sInf_eq_zero.mp h with h2 | h2
  · exact distance_edge_zero h2
  · exact Set.eq_empty_iff_forall_notMem.mp h2 1 h1

end MixingDiameter
