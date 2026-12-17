/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import DegreeOneSelfMap.Construction.ConvexUnion

/-!
# Unions of convex sets that meet in the same way

Let `Q j` and `Q' j` be two finite families of closed convex sets in normed spaces, with the same
index set.  Suppose that there are maps `ω` and `ω'` between the two spaces, *continuous or not*,
with `ω (Q j) ⊆ Q' j` and `ω' (Q' j) ⊆ Q j` for all `j`.  Then the two unions are homotopy
equivalent (`nonempty_homotopyEquiv_of_maps`).

Such maps exist as soon as the same subfamilies have common points.  So the homotopy type of the
union depends only on which of the sets meet; this is a version of the nerve theorem that does not
speak of the nerve.

The proof.  Choose one point in each nonempty intersection.  Every point `x` of the union gives
weights on the chosen points, which are continuous in `x` and vanish unless the chosen point lies in
every `Q j` that contains `x` (`ConvexUnion.weight`).  Take the mean of the images under `ω` with
these weights.  It depends continuously on `x`, and it lies in `Q' j` for every `j` with `x ∈ Q j`.
Going forth and back we never leave a `Q j` that contains `x`, so a straight line leads back to `x`.
-/

@[expose] public section

set_option autoImplicit false

namespace DegreeOneSelfMap.Construction

open ContinuousMap ConvexUnion

variable {J T T' : Type}

/-- A mean with nonnegative weights lies in a convex set if all points with positive weight do. -/
theorem centerMass_mem_of_pos {V : Type} [Fintype V] [AddCommGroup T] [Module ℝ T] {K : Set T}
    (hK : Convex ℝ K) {y : V → ℝ} {z : V → T} (h0 : ∀ v, 0 ≤ y v) (hy : 0 < ∑ v, y v)
    (h : ∀ v, 0 < y v → z v ∈ K) : Finset.univ.centerMass y z ∈ K := by
  classical
  have hfilter := Finset.centerMass_filter_ne_zero (t := Finset.univ) (w := y) (z := z)
  have hpos : ∀ v ∈ Finset.univ.filter fun v ↦ y v ≠ 0, 0 < y v := fun v hv ↦
    lt_of_le_of_ne (h0 v) (Ne.symm (Finset.mem_filter.mp hv).2)
  rw [← hfilter]
  refine hK.centerMass_mem (fun v _ ↦ h0 v) ?_ fun v hv ↦ h v (hpos v hv)
  rw [Finset.sum_filter_ne_zero]
  exact hy

variable [NormedAddCommGroup T] [NormedAddCommGroup T'] {Q : J → Set T} {Q' : J → Set T'}

/-- A map that respects the pieces can be replaced by a continuous one. -/
theorem exists_continuous_of_map [Fintype J] [NormedSpace ℝ T'] (hc : ∀ j, IsClosed (Q j))
    (hne : ∀ j, (Q j).Nonempty) (hx' : ∀ j, Convex ℝ (Q' j)) (ω : T → T')
    (h : ∀ j, ∀ x ∈ Q j, ω x ∈ Q' j) :
    ∃ f : C((⋃ j, Q j : Set T), T'), ∀ x j, x.1 ∈ Q j → f x ∈ Q' j := by
  have hy : ∀ x : (⋃ j, Q j : Set T), IsPoint (weight (Q := Q) x.1) := fun x ↦
    isPoint_weight hc hne x.2
  have hsum : ∀ x : (⋃ j, Q j : Set T), 0 < ∑ v, weight (Q := Q) x.1 v := fun x ↦
    sum_pos_of_ne_zero (hy x).nonneg (hy x).ne_zero
  have hv : ∀ v, Continuous fun x : (⋃ j, Q j : Set T) ↦ weight (Q := Q) x.1 v := fun v ↦
    (continuous_apply v).comp (continuous_weight.comp continuous_subtypeVal)
  refine ⟨⟨fun x ↦ Finset.univ.centerMass (weight (Q := Q) x.1) fun v ↦ ω v.pt, ?_⟩, ?_⟩
  · exact ((continuous_finsetSum _ fun v _ ↦ hv v).inv₀ fun x ↦ (hsum x).ne').smul
      (continuous_finsetSum _ fun v _ ↦ (hv v).smul continuous_const)
  · intro x j hxj
    exact centerMass_mem_of_pos (hx' j) (hy x).nonneg (hsum x) fun v hpos ↦
      h j _ (pt_mem_of_weight_pos hxj hpos)

/-- The result for families of nonempty sets. -/
theorem nonempty_homotopyEquiv_of_nonempty [Fintype J] [NormedSpace ℝ T] [NormedSpace ℝ T']
    (hc : ∀ j, IsClosed (Q j)) (hc' : ∀ j, IsClosed (Q' j)) (hx : ∀ j, Convex ℝ (Q j))
    (hx' : ∀ j, Convex ℝ (Q' j)) (hne : ∀ j, (Q j).Nonempty) (ω : T → T') (ω' : T' → T)
    (h : ∀ j, ∀ x ∈ Q j, ω x ∈ Q' j) (h' : ∀ j, ∀ y ∈ Q' j, ω' y ∈ Q j) :
    Nonempty ((⋃ j, Q j : Set T) ≃ₕ (⋃ j, Q' j : Set T')) := by
  have hne' : ∀ j, (Q' j).Nonempty := fun j ↦ ⟨_, h j _ (hne j).some_mem⟩
  obtain ⟨f, hf⟩ := exists_continuous_of_map hc hne hx' ω h
  obtain ⟨g, hg⟩ := exists_continuous_of_map hc' hne' hx ω' h'
  have hfU : ∀ x, f x ∈ ⋃ j, Q' j := fun x ↦ by
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp x.2
    exact Set.mem_iUnion.mpr ⟨j, hf x j hj⟩
  have hgU : ∀ y, g y ∈ ⋃ j, Q j := fun y ↦ by
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp y.2
    exact Set.mem_iUnion.mpr ⟨j, hg y j hj⟩
  let F : C((⋃ j, Q j : Set T), (⋃ j, Q' j : Set T')) :=
    ⟨fun x ↦ ⟨f x, hfU x⟩, f.continuous.subtype_mk _⟩
  let G : C((⋃ j, Q' j : Set T'), (⋃ j, Q j : Set T)) :=
    ⟨fun y ↦ ⟨g y, hgU y⟩, g.continuous.subtype_mk _⟩
  refine ⟨⟨F, G, homotopic_of_segment _ _ fun x τ ↦ ?_, homotopic_of_segment _ _ fun y τ ↦ ?_⟩⟩
  · obtain ⟨j, hj⟩ := Set.mem_iUnion.mp x.2
    exact Set.mem_iUnion.mpr
      ⟨j, segment_mem_of_convex (hx j) (hg (F x) j (hf x j hj)) hj τ⟩
  · obtain ⟨j, hj⟩ := Set.mem_iUnion.mp y.2
    exact Set.mem_iUnion.mpr
      ⟨j, segment_mem_of_convex (hx' j) (hf (G y) j (hg y j hj)) hj τ⟩

/-- **Two finite unions of closed convex sets with the same index set are homotopy equivalent if
there are maps in both directions, continuous or not, that respect the pieces.** -/
theorem nonempty_homotopyEquiv_of_maps [Finite J] [NormedSpace ℝ T] [NormedSpace ℝ T']
    (Q : J → Set T) (Q' : J → Set T') (hc : ∀ j, IsClosed (Q j)) (hc' : ∀ j, IsClosed (Q' j))
    (hx : ∀ j, Convex ℝ (Q j)) (hx' : ∀ j, Convex ℝ (Q' j)) (ω : T → T') (ω' : T' → T)
    (h : ∀ j, ∀ x ∈ Q j, ω x ∈ Q' j) (h' : ∀ j, ∀ y ∈ Q' j, ω' y ∈ Q j) :
    Nonempty ((⋃ j, Q j : Set T) ≃ₕ (⋃ j, Q' j : Set T')) := by
  have : Fintype {j // (Q j).Nonempty} := Fintype.ofFinite _
  -- empty pieces do not matter
  have hU : ⋃ j, Q j = ⋃ j : {j // (Q j).Nonempty}, Q j := by
    ext x
    constructor
    · intro hxU
      obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hxU
      exact Set.mem_iUnion.mpr ⟨⟨j, x, hj⟩, hj⟩
    · intro hxU
      obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hxU
      exact Set.mem_iUnion.mpr ⟨j.1, hj⟩
  have hU' : ⋃ j, Q' j = ⋃ j : {j // (Q j).Nonempty}, Q' j := by
    ext y
    constructor
    · intro hyU
      obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hyU
      exact Set.mem_iUnion.mpr ⟨⟨j, ω' y, h' j y hj⟩, hj⟩
    · intro hyU
      obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hyU
      exact Set.mem_iUnion.mpr ⟨j.1, hj⟩
  rw [hU, hU']
  exact nonempty_homotopyEquiv_of_nonempty (Q := fun j : {j // (Q j).Nonempty} ↦ Q j)
    (Q' := fun j : {j // (Q j).Nonempty} ↦ Q' j) (fun j ↦ hc j) (fun j ↦ hc' j) (fun j ↦ hx j)
    (fun j ↦ hx' j) (fun j ↦ j.2) ω ω' (fun j ↦ h j) fun j ↦ h' j

end DegreeOneSelfMap.Construction
