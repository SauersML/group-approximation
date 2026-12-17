/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LightRoadNetworks.Solution

/-!
# Tests of the definitions

Each definition is tried on small examples where the answer is known, also on examples where it fails. Nothing here is part of
the theorem.
-/

set_option autoImplicit false

open SimpleGraph

namespace LightRoadNetworks

variable {d : ℕ} {a b c e : EuclideanSpace ℝ (Fin d)}

/-- The length of a segment is the distance of its end points. -/
example : edgeLength s(a, b) = dist a b := edgeLength_mk a b

/-- A segment with different end points has positive length. -/
example (h : a ≠ b) : 0 < edgeLength s(a, b) := by
  rw [edgeLength_mk]
  exact dist_pos.2 h

/-- If all spanning trees of `P` have the same length, then this is `mstLength P`. -/
theorem mstLength_eq {P : Finset (EuclideanSpace ℝ (Fin d))} (hP : P.Nonempty) {l : ℝ}
    (h : ∀ T : SimpleGraph P, T.IsTree → ∑ᶠ e ∈ T.edgeSet, edgeLength (Sym2.map Subtype.val e) = l) : mstLength P = l := by
  obtain ⟨p, hp⟩ := hP
  haveI : Nonempty P := ⟨⟨p, hp⟩⟩
  obtain ⟨T, -, hT⟩ := (connected_top (V := P)).exists_isTree_le
  have h1 : {l : ℝ | ∃ T : SimpleGraph P, T.IsTree ∧ l = ∑ᶠ e ∈ T.edgeSet, edgeLength (Sym2.map Subtype.val e)} = {l} := by
    refine Set.eq_singleton_iff_nonempty_unique_mem.2 ⟨⟨_, T, hT, rfl⟩, ?_⟩
    rintro l' ⟨T', hT', rfl⟩
    exact h T' hT'
  rw [mstLength, h1, csInf_singleton]

/-- The spanning tree of one point has length `0`. -/
example : mstLength {a} = 0 := by
  refine mstLength_eq (Finset.singleton_nonempty a) fun T _ ↦ ?_
  have h1 : T.edgeSet = ∅ := by
    refine Set.eq_empty_iff_forall_notMem.2 fun e ↦ ?_
    induction e using Sym2.ind with
    | _ x y =>
      intro h
      refine ((mem_edgeSet (G := T)).1 h).ne (Subtype.ext ?_)
      rw [Finset.mem_singleton.1 x.2, Finset.mem_singleton.1 y.2]
  rw [h1, finsum_mem_empty]

open Classical in
/-- The only spanning tree of two points is the segment between them. -/
theorem mstLength_pair (hab : a ≠ b) : mstLength {a, b} = dist a b := by
  refine mstLength_eq (Finset.insert_nonempty a {b}) fun T hT ↦ ?_
  obtain ⟨u, hu⟩ : ∃ u : ({a, b} : Finset (EuclideanSpace ℝ (Fin d))), u.1 = a := ⟨⟨a, Finset.mem_insert_self a {b}⟩, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v : ({a, b} : Finset (EuclideanSpace ℝ (Fin d))), v.1 = b :=
    ⟨⟨b, Finset.mem_insert_of_mem (Finset.mem_singleton_self b)⟩, rfl⟩
  have huv : ∀ x : ({a, b} : Finset (EuclideanSpace ℝ (Fin d))), x = u ∨ x = v := by
    intro x
    rcases Finset.mem_insert.1 x.2 with h | h
    · exact Or.inl (Subtype.ext (h.trans hu.symm))
    · exact Or.inr (Subtype.ext ((Finset.mem_singleton.1 h).trans hv.symm))
  have hne : u ≠ v := fun h ↦ hab (hu.symm.trans ((congrArg Subtype.val h).trans hv))
  have hadj : T.Adj u v := by
    haveI : Nontrivial ({a, b} : Finset (EuclideanSpace ℝ (Fin d))) := ⟨u, v, hne⟩
    obtain ⟨w, hw⟩ := hT.connected.preconnected.exists_adj_of_nontrivial u
    rcases huv w with h | h
    · exact absurd h.symm hw.ne
    · rwa [h] at hw
  have h1 : T.edgeSet = {s(u, v)} := by
    refine Set.eq_singleton_iff_unique_mem.2 ⟨(mem_edgeSet (G := T)).2 hadj, fun e ↦ ?_⟩
    induction e using Sym2.ind with
    | _ x y =>
      intro h
      have hxy := ((mem_edgeSet (G := T)).1 h).ne
      rcases huv x with hx | hx <;> rcases huv y with hy | hy
      · exact absurd (hx.trans hy.symm) hxy
      · rw [hx, hy]
      · rw [hx, hy]
        exact Sym2.eq_swap
      · exact absurd (hx.trans hy.symm) hxy
  rw [h1, finsum_mem_singleton, Sym2.map_mk, edgeLength_mk, hu, hv]

open Classical in
/-- So the length of a shortest spanning tree is not always `0`. -/
example (hab : a ≠ b) : mstLength {a, b} ≠ 0 := by
  rw [mstLength_pair hab]
  exact (dist_pos.2 hab).ne'

open Classical in
/-- The segment between two points is a Steiner spanner of them, for every `ε ≥ 0`. -/
example {ε : ℝ} (hε : 0 ≤ ε) : IsSteinerSpanner {a, b} {s(a, b)} ε := by
  have key : HasWay {s(a, b)} a b (dist a b) := HasWay.edge (Finset.mem_singleton_self _)
  have h1 : ∀ x y : EuclideanSpace ℝ (Fin d), dist x y ≤ (1 + ε) * dist x y := fun x y ↦
    le_mul_of_one_le_left dist_nonneg (le_add_of_nonneg_right hε)
  have h2 : ∀ x : EuclideanSpace ℝ (Fin d), (0 : ℝ) ≤ (1 + ε) * dist x x := fun x ↦
    dist_nonneg.trans (h1 x x)
  intro x hx y hy
  rcases Finset.mem_insert.1 hx with hx | hx <;> rcases Finset.mem_insert.1 hy with hy | hy
  · rw [hx, hy]
    exact (HasWay.refl _ a).le (h2 a)
  · rw [hx, Finset.mem_singleton.1 hy]
    exact key.le (h1 a b)
  · rw [Finset.mem_singleton.1 hx, hy, _root_.dist_comm]
    exact key.symm.le (h1 a b)
  · rw [Finset.mem_singleton.1 hx, Finset.mem_singleton.1 hy]
    exact (HasWay.refl _ b).le (h2 b)

open Classical in
/-- The empty network is not a Steiner spanner of two different points. -/
example (hab : a ≠ b) (ε : ℝ) : ¬ IsSteinerSpanner {a, b} ∅ ε := by
  intro h
  obtain ⟨w, -⟩ := h a (Finset.mem_insert_self a {b}) b (Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
  have h1 := Walk.adj_snd (p := w) (Walk.not_nil_of_ne hab)
  rw [fromEdgeSet_adj, Finset.mem_coe] at h1
  exact Finset.notMem_empty _ h1.1

open Classical in
/-- One cannot change from one segment to another where they cross: two segments without a common end point, the first one from
`a` to `c` and the second one from `b` to `e`, do not join `a` and `b`, wherever these four points lie. -/
example (hba : b ≠ a) (hbc : b ≠ c) (hea : e ≠ a) (hec : e ≠ c) (ε : ℝ) :
    ¬ IsSteinerSpanner {a, b} {s(a, c), s(b, e)} ε := by
  intro h
  obtain ⟨w, -⟩ := h a (Finset.mem_insert_self a {b}) b (Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
  have key : ∀ {x y : EuclideanSpace ℝ (Fin d)}, (fromEdgeSet (({s(a, c), s(b, e)} :
      Finset (Sym2 (EuclideanSpace ℝ (Fin d)))) : Set (Sym2 (EuclideanSpace ℝ (Fin d))))).Walk x y →
      (x = a ∨ x = c) → (y = a ∨ y = c) := by
    intro x y w
    induction w with
    | nil => exact id
    | cons hxy _ ih =>
      intro hx
      refine ih ?_
      rw [fromEdgeSet_adj, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff, Sym2.eq_iff] at hxy
      rcases hxy.1 with (⟨-, h2⟩ | ⟨-, h2⟩) | (⟨h1, -⟩ | ⟨h1, -⟩)
      · exact Or.inr h2
      · exact Or.inl h2
      · exact (hx.elim (fun h3 ↦ hba (h1.symm.trans h3)) fun h3 ↦ hbc (h1.symm.trans h3)).elim
      · exact (hx.elim (fun h3 ↦ hea (h1.symm.trans h3)) fun h3 ↦ hec (h1.symm.trans h3)).elim
  rcases key w (Or.inl rfl) with h1 | h1
  · exact hba h1
  · exact hbc h1

end LightRoadNetworks
