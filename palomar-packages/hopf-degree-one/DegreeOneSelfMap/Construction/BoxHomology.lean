/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import DegreeOneSelfMap.Construction.Degree

/-!
# Finite unions of open boxes have no homology from the dimension on

Let `U ⊆ ℝⁿ`, `n ≥ 2`, be a finite union of open boxes.  Then `H_i(U; ℤ) = 0` for all `i ≥ n`, for
any number of boxes (`isZero_homology_iUnion_openBox`).

Take a closed ball `B ⊇ U` of the maximum norm.  A point of `B` lies outside `U` if and only if for
each box it lies beyond one of the `2n` sides, so `B ∖ U` is a finite union of compact convex sets,
one for each choice of sides (`sdiff_iUnion_openBox`).  The complement of such a union has no
homology from degree `n` on, by `isZero_homology_compl_iUnion`.  This complement is the disjoint
union of the open sets `U` and `ℝⁿ ∖ B`, and `U` is a retract of it: send `ℝⁿ ∖ B` to one point of
`U` (`isZero_homology_of_sdiff_eq_iUnion`).
-/

@[expose] public section

set_option autoImplicit false

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace DegreeOneSelfMap.Construction

open CategoryTheory CategoryTheory.Limits

/-! ## 1. A retract of the complement -/

section Retract

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Let `U` be open and `B ⊇ U` closed in a space of dimension `k + 1`, `k ≥ 1`.  If `B ∖ U` is a
finite union of compact convex sets, then `U` has no homology from degree `k + 1` on. -/
theorem isZero_homology_of_sdiff_eq_iUnion {k : ℕ} (hk : 1 ≤ k) (hE : Module.finrank ℝ E = k + 1)
    {U B : Set E} (hU : IsOpen U) (hB : IsClosed B) (hUB : U ⊆ B) {κ : Type} [Finite κ]
    {C : κ → Set E} (hC : ∀ c, IsCompact (C c)) (hV : ∀ c, Convex ℝ (C c))
    (h : B \ U = ⋃ c, C c) {i : ℕ} (hi : k + 1 ≤ i) : IsZero (Homology i ↥U) := by
  classical
  rcases U.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · exact isZero_homology_of_convex convex_empty (by omega)
  have hsub : U ⊆ (⋃ c, C c)ᶜ := fun x hx hx' ↦ ((Set.ext_iff.1 h x).2 hx').2 hx
  -- in the complement, `U` is open and closed
  have he : {y : ↥((⋃ c, C c)ᶜ) | (y : E) ∈ U} = {y : ↥((⋃ c, C c)ᶜ) | (y : E) ∈ B} := by
    ext y
    constructor
    · intro hy
      exact hUB hy
    · intro hy
      by_contra hyU
      exact y.2 ((Set.ext_iff.1 h (y : E)).1 ⟨hy, hyU⟩)
  have hopen : IsOpen {y : ↥((⋃ c, C c)ᶜ) | (y : E) ∈ U} := hU.preimage continuous_subtypeVal
  have hclosed : IsClosed {y : ↥((⋃ c, C c)ᶜ) | (y : E) ∈ U} := by
    rw [he]
    exact hB.preimage continuous_subtypeVal
  have hclopen : IsClopen {y : ↥((⋃ c, C c)ᶜ) | (y : E) ∈ U} := ⟨hclosed, hopen⟩
  have hcont : Continuous fun y : ↥((⋃ c, C c)ᶜ) ↦ if (y : E) ∈ U then (y : E) else x₀ := by
    refine Continuous.if (fun y hy ↦ ?_) continuous_subtypeVal continuous_const
    rw [isClopen_iff_frontier_eq_empty.1 hclopen] at hy
    exact (Set.notMem_empty y hy).elim
  have hmem : ∀ y : ↥((⋃ c, C c)ᶜ), (if (y : E) ∈ U then (y : E) else x₀) ∈ U := by
    intro y
    by_cases hy : (y : E) ∈ U
    · rw [ite_eq_left hy]
      exact hy
    · rw [ite_eq_right hy]
      exact hx₀
  let r : C(↥((⋃ c, C c)ᶜ), ↥U) := ⟨fun y ↦ ⟨_, hmem y⟩, hcont.subtype_mk hmem⟩
  let s : C(↥U, ↥((⋃ c, C c)ᶜ)) := ⟨Set.inclusion hsub, continuous_inclusion hsub⟩
  have hrs : r.comp s = ContinuousMap.id ↥U := by
    refine ContinuousMap.ext fun x ↦ Subtype.ext ?_
    show (if (x : E) ∈ U then (x : E) else x₀) = (x : E)
    exact ite_eq_left x.2
  exact isZero_of_factor s r (homotopic_of_eq hrs) (isZero_homology_compl_iUnion hk hE hC hV hi)

end Retract

/-! ## 2. The sides of a box -/

section Sides

variable {ι : Type}

/-- One of the `2n` closed half-spaces whose union is the complement of the open box
`∏ a, (l a, u a)`. -/
def boxSide (l u : ι → ℝ) : ι ⊕ ι → Set (ι → ℝ)
  | .inl a => {x | x a ≤ l a}
  | .inr a => {x | u a ≤ x a}

theorem isClosed_boxSide (l u : ι → ℝ) (s : ι ⊕ ι) : IsClosed (boxSide l u s) := by
  rcases s with a | a
  · show IsClosed {x : ι → ℝ | x a ≤ l a}
    exact isClosed_le (continuous_apply a) continuous_const
  · show IsClosed {x : ι → ℝ | u a ≤ x a}
    exact isClosed_le continuous_const (continuous_apply a)

theorem convex_boxSide (l u : ι → ℝ) (s : ι ⊕ ι) : Convex ℝ (boxSide l u s) := by
  have hlin : ∀ a : ι, IsLinearMap ℝ fun x : ι → ℝ ↦ x a := fun a ↦
    ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
  rcases s with a | a
  · show Convex ℝ {x : ι → ℝ | x a ≤ l a}
    exact convex_halfSpace_le (hlin a) (l a)
  · show Convex ℝ {x : ι → ℝ | u a ≤ x a}
    exact convex_halfSpace_ge (hlin a) (u a)

/-- A point is outside an open box if and only if it is beyond one of the sides. -/
theorem notMem_openBox_iff (l u x : ι → ℝ) :
    x ∉ Set.pi Set.univ (fun a ↦ Set.Ioo (l a) (u a)) ↔ ∃ s, x ∈ boxSide l u s := by
  constructor
  · intro hx
    by_contra hs
    refine hx fun a _ ↦ ⟨?_, ?_⟩
    · exact not_le.1 fun h ↦ hs ⟨Sum.inl a, h⟩
    · exact not_le.1 fun h ↦ hs ⟨Sum.inr a, h⟩
  · rintro ⟨a | a, h⟩ hx
    · have h' : x a ≤ l a := h
      exact absurd (hx a (Set.mem_univ a)).1 (not_lt.2 h')
    · have h' : u a ≤ x a := h
      exact absurd (hx a (Set.mem_univ a)).2 (not_lt.2 h')

/-- What a union of open boxes leaves of a set `B`: one piece for each choice of sides. -/
theorem sdiff_iUnion_openBox {J : Type} (l u : J → ι → ℝ) (B : Set (ι → ℝ)) :
    B \ (⋃ j, Set.pi Set.univ fun a ↦ Set.Ioo (l j a) (u j a)) =
      ⋃ c : J → ι ⊕ ι, B ∩ ⋂ j, boxSide (l j) (u j) (c j) := by
  ext x
  constructor
  · rintro ⟨hxB, hx⟩
    have h : ∀ j, ∃ s, x ∈ boxSide (l j) (u j) s := fun j ↦
      (notMem_openBox_iff (l j) (u j) x).1 fun hj ↦ hx (Set.mem_iUnion.2 ⟨j, hj⟩)
    choose c hc using h
    exact Set.mem_iUnion.2 ⟨c, hxB, Set.mem_iInter.2 hc⟩
  · intro hx
    obtain ⟨c, hxB, hc⟩ := Set.mem_iUnion.1 hx
    refine ⟨hxB, fun hU ↦ ?_⟩
    obtain ⟨j, hj⟩ := Set.mem_iUnion.1 hU
    exact (notMem_openBox_iff (l j) (u j) x).2 ⟨c j, Set.mem_iInter.1 hc j⟩ hj

end Sides

/-! ## 3. Unions of open boxes -/

/-- A finite union of open boxes is bounded. -/
theorem isBounded_iUnion_openBox {ι J : Type} [Fintype ι] [Finite J] (l u : J → ι → ℝ) :
    Bornology.IsBounded (⋃ j, Set.pi Set.univ fun a ↦ Set.Ioo (l j a) (u j a)) := by
  refine Bornology.isBounded_iUnion.2 fun j ↦ ?_
  have hc : IsCompact (Set.Icc (l j) (u j)) := isCompact_Icc
  refine hc.isBounded.subset fun x hx ↦ ⟨fun a ↦ ?_, fun a ↦ ?_⟩
  · exact (hx a (Set.mem_univ a)).1.le
  · exact (hx a (Set.mem_univ a)).2.le

/-- **A finite union of open boxes in `ℝⁿ`, `n ≥ 2`, has no homology from degree `n` on.**  The
number of boxes does not matter, and boxes may be empty. -/
theorem isZero_homology_iUnion_openBox {ι J : Type} [Fintype ι] [Fintype J] (l u : J → ι → ℝ)
    {i : ℕ} (hi : Fintype.card ι ≤ i) (h2 : 2 ≤ Fintype.card ι) :
    IsZero (Homology i ↥(⋃ j, Set.pi Set.univ fun a ↦ Set.Ioo (l j a) (u j a))) := by
  obtain ⟨k, hk⟩ : ∃ k, Fintype.card ι = k + 1 := ⟨Fintype.card ι - 1, by omega⟩
  have hk₁ : 1 ≤ k := by omega
  have hki : k + 1 ≤ i := by omega
  have hE : Module.finrank ℝ (ι → ℝ) = k + 1 := (Module.finrank_fintype_fun_eq_card ℝ).trans hk
  obtain ⟨ρ, hρ⟩ := (isBounded_iUnion_openBox l u).subset_closedBall (0 : ι → ℝ)
  have hopen : IsOpen (⋃ j, Set.pi Set.univ fun a ↦ Set.Ioo (l j a) (u j a)) :=
    isOpen_iUnion fun j ↦ isOpen_set_pi Set.finite_univ fun a _ ↦ isOpen_Ioo
  have hC : ∀ c : J → ι ⊕ ι, IsCompact
      (Metric.closedBall (0 : ι → ℝ) ρ ∩ ⋂ j, boxSide (l j) (u j) (c j)) := fun c ↦
    (isCompact_closedBall (0 : ι → ℝ) ρ).inter_right
      (isClosed_iInter fun j ↦ isClosed_boxSide (l j) (u j) (c j))
  have hV : ∀ c : J → ι ⊕ ι, Convex ℝ
      (Metric.closedBall (0 : ι → ℝ) ρ ∩ ⋂ j, boxSide (l j) (u j) (c j)) := fun c ↦
    (convex_closedBall (0 : ι → ℝ) ρ).inter
      (convex_iInter fun j ↦ convex_boxSide (l j) (u j) (c j))
  exact isZero_homology_of_sdiff_eq_iUnion hk₁ hE hopen Metric.isClosed_closedBall hρ hC hV
    (sdiff_iUnion_openBox l u _) hki

end DegreeOneSelfMap.Construction
