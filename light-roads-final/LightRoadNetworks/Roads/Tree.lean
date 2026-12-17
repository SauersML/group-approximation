/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LightRoadNetworks.Roads.FinalStatement
public import LightRoadNetworks.Report
/-!
# A shortest connected graph on a finite set of points

Among the finite sets of pairs of points of `P` that connect `P` take one of least total length. It is at most as long as
every spanning tree. None of its edges is strictly the longest side of a triangle whose third corner is in `P`: otherwise one
could replace this edge by one of the two other sides. The union of its edges, as segments, is connected and contains `P`.
-/

@[expose] public section

open Set SimpleGraph

namespace LightRoadNetworks

section Graph

variable {V : Type*} {G H : SimpleGraph V}

#report in /-- If the ends of each edge of `G` are joined in `H`, then points that are joined in `G` are joined in `H`. -/
theorem reachable_of_adj (h : ∀ x y, G.Adj x y → H.Reachable x y) {x y : V} (p : G.Walk x y) : H.Reachable x y := by
  induction p with
  | nil => exact Reachable.refl _
  | cons e p ih => exact (h _ _ e).trans ih

#report in /-- Without the edge from `a` to `b`, each point is still joined to `a` or to `b`. -/
theorem reachable_or {a b : V} (hH : ∀ x y, G.Adj x y → s(x, y) ≠ s(a, b) → H.Reachable x y) {v t : V}
    (p : G.Walk v t) (ht : H.Reachable t a ∨ H.Reachable t b) : H.Reachable v a ∨ H.Reachable v b := by
  induction p with
  | nil => exact ht
  | @cons x y z h p ih =>
    by_cases e : s(x, y) = s(a, b)
    · rcases Sym2.eq_iff.1 e with ⟨h1, -⟩ | ⟨h1, -⟩
      · rw [h1]
        exact Or.inl (Reachable.refl _)
      · rw [h1]
        exact Or.inr (Reachable.refl _)
    · exact (ih ht).imp (hH x y h e).trans (hH x y h e).trans

variable [DecidableEq V]

#report in /-- Replace the edge from `a` to `b` by the edge from `v` to `b`, if `v` is still joined to `a`. -/
theorem exists_shorter_graph_aux (W : Sym2 V → ℝ) (hW : ∀ e, 0 ≤ W e) (S : Finset (Sym2 V))
    (hS : (fromEdgeSet (S : Set (Sym2 V))).Connected) {a b v : V} (hab : s(a, b) ∈ S) (h : W s(v, b) < W s(a, b))
    (hv : (fromEdgeSet ((S.erase s(a, b) : Finset (Sym2 V)) : Set (Sym2 V))).Reachable v a) :
    ∃ S' : Finset (Sym2 V), (fromEdgeSet (S' : Set (Sym2 V))).Connected ∧ ∑ e ∈ S', W e < ∑ e ∈ S, W e := by
  refine ⟨insert s(v, b) (S.erase s(a, b)), ?_, ?_⟩
  · have hle : fromEdgeSet ((S.erase s(a, b) : Finset (Sym2 V)) : Set (Sym2 V)) ≤
        fromEdgeSet ((insert s(v, b) (S.erase s(a, b)) : Finset (Sym2 V)) : Set (Sym2 V)) :=
      fromEdgeSet_mono (Finset.coe_subset.2 (Finset.subset_insert _ _))
    have h1 : (fromEdgeSet ((insert s(v, b) (S.erase s(a, b)) : Finset (Sym2 V)) : Set (Sym2 V))).Reachable a b := by
      refine (hv.mono hle).symm.trans ?_
      by_cases hvb : v = b
      · subst hvb
        exact Reachable.refl _
      · exact Adj.reachable ((fromEdgeSet_adj _).2 ⟨Finset.mem_coe.2 (Finset.mem_insert_self _ _), hvb⟩)
    have h2 : ∀ x y, (fromEdgeSet (S : Set (Sym2 V))).Adj x y →
        (fromEdgeSet ((insert s(v, b) (S.erase s(a, b)) : Finset (Sym2 V)) : Set (Sym2 V))).Reachable x y := by
      intro x y hxy
      obtain ⟨h3, h4⟩ := (fromEdgeSet_adj _).1 hxy
      by_cases e : s(x, y) = s(a, b)
      · rcases Sym2.eq_iff.1 e with ⟨h5, h6⟩ | ⟨h5, h6⟩
        · rw [h5, h6]
          exact h1
        · rw [h5, h6]
          exact h1.symm
      · refine Adj.reachable ((fromEdgeSet_adj _).2 ⟨Finset.mem_coe.2 ?_, h4⟩)
        exact Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨e, Finset.mem_coe.1 h3⟩)
    have hne : Nonempty V := ⟨a⟩
    exact ⟨fun x y ↦ (hS.preconnected x y).elim fun p ↦ reachable_of_adj h2 p⟩
  · have h1 := Finset.add_sum_erase S W hab
    have h2 : ∑ e ∈ insert s(v, b) (S.erase s(a, b)), W e ≤ W s(v, b) + ∑ e ∈ S.erase s(a, b), W e := by
      by_cases hm : s(v, b) ∈ S.erase s(a, b)
      · rw [Finset.insert_eq_of_mem hm]
        linarith [hW s(v, b)]
      · rw [Finset.sum_insert hm]
    linarith

#report in /-- An edge that is strictly the longest side of a triangle can be replaced so that the total length gets smaller. -/
theorem exists_shorter_graph (W : Sym2 V → ℝ) (hW : ∀ e, 0 ≤ W e) (S : Finset (Sym2 V))
    (hS : (fromEdgeSet (S : Set (Sym2 V))).Connected) {a b v : V} (hab : s(a, b) ∈ S) (h1 : W s(a, v) < W s(a, b))
    (h2 : W s(v, b) < W s(a, b)) :
    ∃ S' : Finset (Sym2 V), (fromEdgeSet (S' : Set (Sym2 V))).Connected ∧ ∑ e ∈ S', W e < ∑ e ∈ S, W e := by
  have h3 : ∀ x y, (fromEdgeSet (S : Set (Sym2 V))).Adj x y → s(x, y) ≠ s(a, b) →
      (fromEdgeSet ((S.erase s(a, b) : Finset (Sym2 V)) : Set (Sym2 V))).Reachable x y := by
    intro x y hxy e
    obtain ⟨h4, h5⟩ := (fromEdgeSet_adj _).1 hxy
    exact Adj.reachable ((fromEdgeSet_adj _).2 ⟨Finset.mem_coe.2 (Finset.mem_erase.2 ⟨e, Finset.mem_coe.1 h4⟩), h5⟩)
  obtain ⟨p⟩ := hS.preconnected v a
  rcases reachable_or h3 p (Or.inl (Reachable.refl _)) with h | h
  · exact exists_shorter_graph_aux W hW S hS hab h2 h
  · have hab' : s(b, a) ∈ S := by
      rw [Sym2.eq_swap]
      exact hab
    refine exists_shorter_graph_aux W hW S hS (a := b) (b := a) (v := v) hab' ?_ ?_
    · rw [Sym2.eq_swap (a := v) (b := a), Sym2.eq_swap (a := b) (b := a)]
      exact h1
    · rw [Sym2.eq_swap (a := b) (b := a)]
      exact h

end Graph

variable {d : ℕ}

#report in theorem edgeLength_mk (a b : EuclideanSpace ℝ (Fin d)) : edgeLength s(a, b) = dist a b := rfl

#report in theorem edgeLength_nonneg (e : Sym2 (EuclideanSpace ℝ (Fin d))) : 0 ≤ edgeLength e := by
  induction e with
  | _ a b =>
    rw [edgeLength_mk]
    exact dist_nonneg

#report in /-- **A shortest connected graph on `P`**, as a list of segments. -/
theorem exists_segments (P : Finset (EuclideanSpace ℝ (Fin d))) (hP : P.Nontrivial) :
    ∃ (n : ℕ) (a b : Fin n → EuclideanSpace ℝ (Fin d)), (∀ i, a i ∈ P) ∧ (∀ i, b i ∈ P) ∧
      (P : Set (EuclideanSpace ℝ (Fin d))) ⊆ ⋃ i, segment ℝ (a i) (b i) ∧
      IsPreconnected (⋃ i, segment ℝ (a i) (b i)) ∧
      (∀ i, ∀ v ∈ P, dist (a i) (b i) ≤ max (dist (a i) v) (dist v (b i))) ∧
      ∑ i, dist (a i) (b i) ≤ mstLength P := by
  classical
  have hne : Nonempty P := ⟨⟨_, hP.nonempty.choose_spec⟩⟩
  let W : Sym2 P → ℝ := fun e ↦ edgeLength (Sym2.map Subtype.val e)
  have hW : ∀ e, 0 ≤ W e := fun e ↦ edgeLength_nonneg _
  have hWmk : ∀ x y : P, W s(x, y) = dist x.1 y.1 := fun x y ↦ rfl
  -- a shortest one
  obtain ⟨S, hS, hmin⟩ := Finset.exists_min_image
    ((Finset.univ : Finset (Finset (Sym2 P))).filter fun S : Finset (Sym2 P) ↦
      (fromEdgeSet (S : Set (Sym2 P))).Connected)
    (fun S : Finset (Sym2 P) ↦ ∑ e ∈ S, W e) ⟨Finset.univ, Finset.mem_filter.2 ⟨Finset.mem_univ _, by
      rw [Finset.coe_univ, fromEdgeSet_univ]
      exact connected_top⟩⟩
  have hSc := (Finset.mem_filter.1 hS).2
  have hmin' : ∀ S' : Finset (Sym2 P), (fromEdgeSet (S' : Set (Sym2 P))).Connected → ∑ e ∈ S, W e ≤ ∑ e ∈ S', W e :=
    fun S' h ↦ hmin S' (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
  have hlen : ∑ e ∈ S, W e ≤ mstLength P := by
    refine le_csInf ?_ ?_
    · obtain ⟨T, -, hT⟩ := (connected_top (V := P)).exists_isTree_le
      exact ⟨_, T, hT, rfl⟩
    · rintro l ⟨T, hT, rfl⟩
      rw [finsum_mem_eq_finite_toFinset_sum _ T.edgeSet.toFinite]
      refine hmin' _ ?_
      rw [Set.Finite.coe_toFinset, fromEdgeSet_edgeSet]
      exact hT.connected
  -- names for the ends of the edges
  have hends : ∀ e : Sym2 P, ∃ x y : P, e = s(x, y) := fun e ↦ by
    induction e with
    | _ x y => exact ⟨x, y, rfl⟩
  choose x y hxy using hends
  let e : Fin S.card ≃ S := S.equivFin.symm
  let a : Fin S.card → EuclideanSpace ℝ (Fin d) := fun i ↦ (x (e i).1).1
  let b : Fin S.card → EuclideanSpace ℝ (Fin d) := fun i ↦ (y (e i).1).1
  have hseg : ∀ p q : P, (fromEdgeSet (S : Set (Sym2 P))).Adj p q →
      ∃ i, p.1 ∈ segment ℝ (a i) (b i) ∧ q.1 ∈ segment ℝ (a i) (b i) := by
    intro p q hpq
    have h1 : s(p, q) ∈ S := Finset.mem_coe.1 ((fromEdgeSet_adj _).1 hpq).1
    refine ⟨e.symm ⟨s(p, q), h1⟩, ?_⟩
    have h2 : (e (e.symm ⟨s(p, q), h1⟩)).1 = s(p, q) := by rw [Equiv.apply_symm_apply]
    have h3 : s(p, q) = s(x s(p, q), y s(p, q)) := hxy s(p, q)
    change p.1 ∈ segment ℝ (x (e (e.symm ⟨s(p, q), h1⟩)).1).1 (y (e (e.symm ⟨s(p, q), h1⟩)).1).1 ∧
      q.1 ∈ segment ℝ (x (e (e.symm ⟨s(p, q), h1⟩)).1).1 (y (e (e.symm ⟨s(p, q), h1⟩)).1).1
    rw [h2]
    rcases Sym2.eq_iff.1 h3 with ⟨h4, h5⟩ | ⟨h4, h5⟩
    · rw [← h4, ← h5]
      exact ⟨left_mem_segment ℝ _ _, right_mem_segment ℝ _ _⟩
    · rw [← h4, ← h5]
      exact ⟨right_mem_segment ℝ _ _, left_mem_segment ℝ _ _⟩
  have hsub : ∀ i, segment ℝ (a i) (b i) ⊆ ⋃ i, segment ℝ (a i) (b i) :=
    fun i ↦ subset_iUnion (fun i ↦ segment ℝ (a i) (b i)) i
  have hPΓ : ∀ p : P, p.1 ∈ ⋃ i, segment ℝ (a i) (b i) := by
    intro p
    obtain ⟨q, hq, hqp⟩ := hP.exists_ne p.1
    obtain ⟨w⟩ := hSc.preconnected p ⟨q, hq⟩
    cases w with
    | nil => exact absurd rfl hqp
    | cons h w =>
      obtain ⟨i, hi, -⟩ := hseg _ _ h
      exact hsub i hi
  have hjoin : ∀ p q : P, (fromEdgeSet (S : Set (Sym2 P))).Walk p q → JoinedIn (⋃ i, segment ℝ (a i) (b i)) p.1 q.1 := by
    intro p q w
    induction w with
    | nil => exact JoinedIn.refl (hPΓ _)
    | cons h w ih =>
      obtain ⟨i, hi, hi'⟩ := hseg _ _ h
      exact ((((convex_segment (a i) (b i)).isPathConnected ⟨_, hi⟩).joinedIn _ hi _ hi').mono (hsub i)).trans ih
  refine ⟨S.card, a, b, fun i ↦ (x (e i).1).2, fun i ↦ (y (e i).1).2, fun p hp ↦ hPΓ ⟨p, hp⟩, ?_, ?_, ?_⟩
  · obtain ⟨p₀⟩ := hne
    refine (IsPathConnected.isConnected ⟨p₀.1, hPΓ p₀, fun z hz ↦ ?_⟩).isPreconnected
    obtain ⟨i, hi⟩ := mem_iUnion.1 hz
    obtain ⟨w⟩ := hSc.preconnected p₀ (x (e i).1)
    exact (hjoin _ _ w).trans ((((convex_segment (a i) (b i)).isPathConnected ⟨_, hi⟩).joinedIn _
      (left_mem_segment ℝ _ _) _ hi).mono (hsub i))
  · intro i v hv
    by_contra hcon
    rw [not_le, max_lt_iff] at hcon
    have h1 : s(x (e i).1, y (e i).1) ∈ S := by
      rw [← hxy (e i).1]
      exact (e i).2
    obtain ⟨S', h2, h3⟩ := exists_shorter_graph W hW S hSc (v := ⟨v, hv⟩) h1
      (by rw [hWmk, hWmk]; exact hcon.1) (by rw [hWmk, hWmk]; exact hcon.2)
    exact absurd (hmin' S' h2) (not_le.2 h3)
  · refine le_trans (le_of_eq ?_) hlen
    have h1 : ∀ i, dist (a i) (b i) = W (e i).1 := by
      intro i
      have h2 := hxy (e i).1
      calc dist (a i) (b i) = W s(x (e i).1, y (e i).1) := (hWmk _ _).symm
        _ = W (e i).1 := by rw [← h2]
    rw [Finset.sum_congr rfl fun i _ ↦ h1 i, Equiv.sum_comp e fun z : S ↦ W z.1]
    exact Finset.sum_coe_sort S W

end LightRoadNetworks
